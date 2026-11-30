//! Slab container parsing (SLIR-v3 sections 1-4, 2LTT-SILICON-B section 1), driver & `R_N`.
use crate::lvl::Lvl;
use crate::nbe::{Chk, Imp};
use crate::{Err, ItemInfo, R, Receipt, SlabRead, TraceRow, blake3, infer, wire};
use alloc::rc::Rc;
use alloc::vec::Vec;

fn e(code: u16, item: u32, node: u32) -> Err {
    Err::new(code, item, node)
}
pub(crate) fn rd(b: &[u8], o: usize, n: usize) -> u64 {
    b[o..o + n].iter().rev().fold(0, |a, &x| a << 8 | x as u64)
}
fn nz(b: &[u8]) -> bool {
    b.iter().any(|&x| x != 0)
}
const MAXN: u64 = 1 << 24;

struct DeclItem {
    kind: u8,
    ua: u16,
    caps: u64,
    ax: u64,
    doff: usize,
    dlen: usize,
    nc: u32,
    tr: u32,
    br: u32,
}

struct Tab([usize; 5], Vec<DeclItem>, Vec<u64>, u64, u64);

/// Verify a slab; on success returns the `R_N` receipt.
pub fn verify<S: SlabRead + ?Sized>(s: &S, nonce: &[u8; 16]) -> R<Receipt> {
    verify_traced(s, nonce, None).0
}

/// Like [`verify`], optionally recording up to `max` VM steps of item `k` (`trace = (k, max)`).
pub fn verify_traced<S: SlabRead + ?Sized>(
    s: &S,
    nonce: &[u8; 16],
    tr: Option<(u32, u64)>,
) -> (R<Receipt>, Vec<TraceRow>) {
    let mut c = Chk::new();
    (run(s, nonce, tr, &mut c), core::mem::take(&mut c.rows))
}

fn run<S: SlabRead + ?Sized>(
    s: &S,
    nonce: &[u8; 16],
    tr: Option<(u32, u64)>,
    c: &mut Chk,
) -> R<Receipt> {
    let flen = s.len();
    ret_if!(flen < 64, Err(e(103, 0, 0)));
    let mut head = alloc::vec![0u8; flen.min(4096) as usize];
    s.read_exact_at(0, &mut head).map_err(|_| e(104, 0, 0))?;
    let h = &head;
    let (scaps, zl, mc, tc) = (
        rd(h, 16, 8),
        rd(h, 24, 4),
        rd(h, 28, 4) as u32,
        rd(h, 32, 2) as u16,
    );
    ret_if!(h[..8] != *b"SLAB\x03\x01\x00\x00", Err(e(201, 0, 0)));
    ret_if!(rd(h, 8, 4) != 0x301, Err(e(202, 0, 0)));
    ret_if!(rd(h, 12, 4) != 0, Err(e(203, 0, 0)));
    ret_if!((scaps & !1u64) != 0, Err(e(204, 0, 0)));
    ret_if!(
        zl < 4096 || zl & 4095 != 0 || zl > 1 << 25 || flen < zl,
        Err(e(205, 0, 0))
    );
    ret_if!(mc == 0 || mc > 1 << 20, Err(e(206, 0, 0)));
    ret_if!(tc == 0 || tc > 64, Err(e(207, 0, 0)));
    ret_if!(nz(&h[34..64]), Err(e(208, 0, 0)));
    let mut z = alloc::vec![0u8; zl as usize];
    z[..4096].copy_from_slice(&head[..4096]);
    s.read_exact_at(4096, &mut z[4096..])
        .map_err(|_| e(104, 0, 0))?;
    let merkle = blake3::derive("SLIR3:SLAB", &z);
    let t = parse_tables(&z, mc, tc, scaps)?;
    c.words = Rc::new(t.2.clone());
    check_imports(&z, c, &t)?;
    let mut r = blake3::derive_parts(
        "SLIR3:MAC",
        &[
            nonce,
            &0x301u32.to_le_bytes(),
            &scaps.to_le_bytes(),
            &merkle,
        ],
    );
    let info = check_items(&z, c, &t, &mut r, tr)?;
    Ok(Receipt {
        rn: r,
        merkle,
        items: mc,
        vm_steps: c.vm,
        info,
    })
}

fn parse_tables(z: &[u8], mc: u32, tc: u16, scaps: u64) -> R<Tab> {
    let (zl, dir_end) = (z.len() as u64, 64 + 16 * tc as u64);
    ret_if!(dir_end > zl, Err(e(301, 0, 0)));
    let (mut ent, mut prev_end) = (Vec::<(u16, u64, u64)>::new(), (dir_end + 63) & !63);
    for i in 0..tc as usize {
        let (b, ie) = (64 + 16 * i, i as u32);
        let w = |o, n| rd(z, b + o, n);
        let (tag, fl, off, len) = (w(0, 2) as u16, w(2, 2), w(4, 4), w(8, 4));
        ret_if!(fl != 1 || w(12, 4) != 0, Err(e(302, ie, 0)));
        ret_if!(!(1..=7).contains(&tag), Err(e(303, ie, tag as u32)));
        ret_if!(
            ent.last().is_some_and(|l| tag <= l.0),
            Err(e(304, ie, tag as u32))
        );
        ret_if!(
            off & 63 != 0 || off < prev_end || off + len > zl,
            Err(e(305, ie, 0))
        );
        prev_end = (off + len + 63) & !63;
        ent.push((tag, off, len));
    }
    let mut cur = dir_end;
    for &(_, off, len) in &ent {
        ret_if!(nz(&z[cur as usize..off as usize]), Err(e(306, 0, 0)));
        cur = off + len;
    }
    ret_if!(nz(&z[cur as usize..]), Err(e(306, 0, 0)));
    let find = |t: u16| {
        ent.iter()
            .find(|x| x.0 == t)
            .map(|x| (x.1 as usize, x.2 as usize))
    };
    let cnt = |t: u16| find(t).filter(|x| x.1 >= 4).map_or(0, |x| rd(z, x.0, 4));
    bail!((Some(t6), Some(t7)) = (find(6), find(7)), Err(e(307, 0, 0)));
    ret_if!(cnt(1) > 0 && find(4).is_none(), Err(e(307, 0, 0)));
    for (i, &(tag, off, len)) in ent.iter().enumerate() {
        let st = if tag == 2 { 128 } else { 64 };
        let bad = match tag {
            1..=3 => len < 8 || rd(z, off as usize + 4, 4) != 0 || len != 8 + st * cnt(tag),
            4 => cnt(1) == 0 && len != 0,
            5 => len % 8 != 0,
            6 => len != 64 * mc as u64,
            _ => false,
        };
        ret_if!(bad, Err(e(308, i as u32, 0)));
    }
    ret_if!(cnt(2) != 0 || cnt(3) != 0, Err(e(309, 0, 0)));
    let (mut items, mut exp, mut total) = (Vec::new(), 0u64, 0u64);
    for k in 0..mc as usize {
        let (b, u) = (t6.0 + 64 * k, k as u32);
        let w = |o, n| rd(z, b + o, n);
        let (kf, ua, mcaps, max) = (w(0, 4), w(4, 2) as u16, w(8, 8), w(16, 8));
        let (doff, dlen) = (w(24, 4), w(28, 4));
        let (nc, tr, br) = (w(32, 4) as u32, w(36, 4) as u32, w(40, 4) as u32);
        ret_if!(
            kf > 1 || ua > 64 || w(6, 2) != 0 || (mcaps & !scaps) != 0,
            Err(e(310, u, 0))
        );
        ret_if!(
            (max & 1) != 0 && ((scaps | mcaps) & 1) != 0,
            Err(e(312, u, 0))
        );
        ret_if!(max != 0, Err(e(310, u, 0)));
        ret_if!(
            doff != exp || dlen < 1 || doff + dlen > t7.1 as u64,
            Err(e(310, u, 0))
        );
        ret_if!(
            nc < 1 || nc as u64 > MAXN || tr >= nc || br >= nc || nz(&z[b + 44..b + 64]),
            Err(e(310, u, 0))
        );
        exp = doff + dlen;
        total += nc as u64;
        items.push(DeclItem {
            kind: kf as u8,
            ua,
            caps: mcaps,
            ax: max,
            doff: doff as usize,
            dlen: dlen as usize,
            nc,
            tr,
            br,
        });
    }
    ret_if!(exp != t7.1 as u64, Err(e(310, mc - 1, 0)));
    let ni = cnt(1);
    ret_if!(ni > 65536 || total > MAXN, Err(e(311, 0, 0)));
    let words = find(5).map_or(Vec::new(), |(o, l)| {
        (0..l / 8).map(|i| rd(z, o + 8 * i, 8)).collect()
    });
    let (t1, t4) = (find(1).map_or(0, |x| x.0), find(4).unwrap_or((0, 0)));
    Ok(Tab(
        [t1, ni as usize, t4.0, t4.1, t7.0],
        items,
        words,
        total,
        scaps,
    ))
}

fn kind_cid(kind: u8, caps: u64, ax: u64, ar: u16, ty: &[u8; 32], body: &[u8; 32]) -> [u8; 32] {
    let (ctx, b) = if kind == 1 {
        ("SLIR3:DEF", &body[..])
    } else {
        ("SLIR3:THM", &[][..])
    };
    blake3::derive_parts(
        ctx,
        &[
            &caps.to_le_bytes(),
            &ax.to_le_bytes(),
            &ar.to_le_bytes(),
            ty,
            b,
        ],
    )
}

/// Import monotonicity and rank lower bound; `Err((code, node))` on violation or overflow.
fn check_imp_refs(
    fr: &wire::Frame,
    imps: &[Imp],
    cur_caps: u64,
    cur_ax: u64,
    is_imp: bool,
) -> Result<u32, (u16, u32)> {
    let mut lb = 0u32;
    for (i, n) in fr.nodes.iter().enumerate() {
        let p = (n.op == 2).then_some(n.p);
        let ks = (0..wire::node_arity(n))
            .map(|j| fr.kid(n, j))
            .filter(|r| r & 3 == 1)
            .map(|r| r >> 2);
        for j in p.into_iter().chain(ks) {
            let im = &imps[j as usize];
            if (im.caps & !cur_caps) != 0 || (im.ax & !cur_ax) != 0 {
                return Err((if is_imp { 405 } else { 515 }, i as u32));
            }
            lb = lb.max(if im.def {
                im.max_rank
            } else {
                im.max_rank
                    .checked_add(1)
                    .ok_or((if is_imp { 406 } else { 515 }, i as u32))?
            });
        }
    }
    Ok(lb)
}

fn check_imports(z: &[u8], c: &mut Chk, t: &Tab) -> R<()> {
    let (mut ars, mut cids, mut exp, mut slab) = (Vec::new(), Vec::new(), 0u64, t.3);
    let ([t1, ni, t4o, t4l, _], wlen, scaps) = (t.0, c.words.len() as u64, t.4);
    for i in 0..ni {
        let (b, ie) = (t1 + 8 + 64 * i, i as u32);
        let w = |o, n| rd(z, b + o, n);
        let (icaps, iax, mr, ar, kf, off, len) = (
            w(32, 8),
            w(40, 8),
            w(48, 4) as u32,
            w(52, 2) as u16,
            w(54, 2),
            w(56, 4),
            w(60, 4),
        );
        ret_if!(kf & 3 > 1 || kf & !7 != 0 || ar > 64, Err(e(401, ie, 0)));
        ret_if!(
            (iax & 1) != 0 && ((scaps | icaps) & 1) != 0,
            Err(e(409, ie, 0))
        );
        ret_if!((icaps & !scaps) != 0 || iax != 0, Err(e(402, ie, 0)));
        ret_if!(
            off != exp || off + len > t4l as u64 || (i == ni - 1 && off + len != t4l as u64),
            Err(e(403, ie, 0))
        );
        exp = off + len;
        let def = kf & 3 == 1;
        let hl = if def { 12 } else { 8 };
        let sl = &z[t4o + off as usize..t4o + (off + len) as usize];
        ret_if!(sl.len() < hl, Err(e(404, ie, 0)));
        let (nc, tr, br) = (
            rd(sl, 0, 4) as u32,
            rd(sl, 4, 4) as u32,
            if def { rd(sl, 8, 4) as u32 } else { 0 },
        );
        slab += nc as u64;
        ret_if!(
            nc < 1 || tr >= nc || (def && br >= nc) || slab > MAXN,
            Err(e(404, ie, 0))
        );
        let roots: &[u32] = if def { &[tr, br] } else { &[tr] };
        let mut fr = wire::decode(&sl[hl..], nc, roots, &wire::Ctx(&ars, ie, wlen, ar, icaps))
            .map_err(|(_, n)| e(404, ie, n))?;
        let lb = check_imp_refs(&fr, &c.imps, icaps, iax, true)
            .map_err(|(code, n)| e(code, ie, if code == 405 { n } else { 0 }))?;
        ret_if!(mr < lb, Err(e(406, ie, 0)));
        let hs = wire::canon(&fr, &cids, &c.words);
        let z32 = [0u8; 32];
        let cid = kind_cid(
            def as u8,
            icaps,
            iax,
            ar,
            &hs[tr as usize],
            if def { &hs[br as usize] } else { &z32 },
        );
        ret_if!(cid != z[b..b + 32], Err(e(407, ie, 0)));
        (fr.tr, fr.br) = (tr << 2, br << 2);
        c.frames.push(Rc::new(fr));
        c.imps.push(Imp {
            cid,
            def,
            ar,
            tr: tr << 2,
            br: br << 2,
            max_rank: mr,
            caps: icaps,
            ax: iax,
        });
        ars.push(ar);
        cids.push(cid);
        check_def(c, ie, ar, def, true)?;
    }
    Ok(())
}

/// Typecheck frame `f`: its type is a sort and (if `body`) its body fits the type.
fn check_def(c: &mut Chk, f: u32, ar: u16, body: bool, imp: bool) -> R<()> {
    c.reset();
    let (tr, br) = (c.frames[f as usize].tr, c.frames[f as usize].br);
    c.cur = (if imp { f } else { f - c.imps.len() as u32 }, 0);
    let lv = Rc::new((0..ar).map(Lvl::param).collect::<Vec<_>>());
    let cx = infer::Cx {
        f,
        tenv: 0,
        venv: 0,
        ienv: 0,
        lv: lv.clone(),
        under_bot: false,
    };
    let mut step = || -> R<()> {
        let t = c.infer(&cx, tr)?;
        c.sort_of(t, 602)?;
        if body {
            let (ty, bt) = (c.eval(f, tr, 0, 0, &lv)?, c.infer(&cx, br)?);
            c.check_le(0, bt, ty)?;
        }
        Ok(())
    };
    step().map_err(|x| {
        if imp && x.code < 800 {
            e(408, f, x.node)
        } else {
            x
        }
    })
}

fn check_items(
    z: &[u8],
    c: &mut Chk,
    t: &Tab,
    r: &mut [u8; 32],
    tr: Option<(u32, u64)>,
) -> R<Vec<ItemInfo>> {
    let ni = t.0[1] as u32;
    let ars: Vec<u16> = c.imps.iter().map(|i| i.ar).collect();
    let cids: Vec<[u8; 32]> = c.imps.iter().map(|i| i.cid).collect();
    let mut ranks = Vec::new();
    for (k, m) in t.1.iter().enumerate() {
        let sl = &z[t.0[4] + m.doff..t.0[4] + m.doff + m.dlen];
        let wctx = wire::Ctx(&ars, ni, c.words.len() as u64, m.ua, m.caps);
        let mut fr =
            wire::decode(sl, m.nc, &[m.tr, m.br], &wctx).map_err(|(x, n)| e(x, k as u32, n))?;
        let rk = check_imp_refs(&fr, &c.imps, m.caps, m.ax, false)
            .map_err(|(x, n)| e(x, k as u32, n))?;
        ranks.push(rk);
        (fr.tr, fr.br) = (m.tr << 2, m.br << 2);
        c.frames.push(Rc::new(fr));
    }
    let mut info = Vec::new();
    for (k, m) in t.1.iter().enumerate() {
        let f = ni + k as u32;
        c.trace = tr.filter(|x| x.0 == k as u32);
        check_def(c, f, m.ua, true, false)?;
        let lv = Rc::new((0..m.ua).map(Lvl::param).collect::<Vec<_>>());
        let vs = c.vm_summary(f, &lv)?;
        let fr = c.frames[f as usize].clone();
        let hs = wire::canon(&fr, &cids, &c.words);
        let cid = kind_cid(
            m.kind,
            m.caps,
            m.ax,
            m.ua,
            &hs[m.tr as usize],
            &hs[m.br as usize],
        );
        let (kb, rk, nb, vb) = (
            (k as u32).to_le_bytes(),
            ranks[k].to_le_bytes(),
            m.nc.to_le_bytes(),
            vs.to_le_bytes(),
        );
        *r = blake3::derive_parts(
            "SLIR3:MAC",
            &[
                r,
                &kb,
                &[m.kind, 0, 0, 0],
                &cid,
                &rk,
                &m.caps.to_le_bytes(),
                &m.ax.to_le_bytes(),
                &nb,
                &vb,
            ],
        );
        info.push(ItemInfo {
            kind: m.kind,
            cid,
            rank: ranks[k],
            caps: m.caps,
            ax: m.ax,
            node_count: m.nc,
            vm_summary: vs,
        });
    }
    Ok(info)
}
