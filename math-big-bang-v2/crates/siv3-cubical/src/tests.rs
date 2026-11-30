//! Unit, cubical, HIT, IM, and negative-exploit tests executed under `cargo +nightly miri test --lib`.
use crate::iface::{FaceCube, FaceVal, IVal};
use crate::lvl::Lvl;
use crate::wire;
use crate::{Err, blake3, verify};
use alloc::vec;
use alloc::vec::Vec;

const CAP_CUBICAL: u64 = 1;
const AX_LEM: u64 = 1;
const NONCE: [u8; 16] = [0xA5; 16];

// Inline primitive TermRefs
const EMPTY: u32 = 7;
const UNIT: u32 = 11;
const TT: u32 = 15;
const BOOL: u32 = 19;
const FALSE: u32 = 23;
const TRUE: u32 = 27;
const NAT: u32 = 31;
const ZERO: u32 = 35;
const WORD: u32 = 39;
const SLICE: u32 = 43;
const VMS: u32 = 47;

fn var(k: u32) -> u32 {
    ((256 + k) << 2) | 3
}
fn loc(i: u32) -> u32 {
    i << 2
}
fn uleb(mut v: u32) -> Vec<u8> {
    let mut o = Vec::new();
    loop {
        let b = (v & 0x7f) as u8;
        v >>= 7;
        if v == 0 {
            o.push(b);
            return o;
        }
        o.push(b | 0x80);
    }
}

struct TinyDag {
    buf: Vec<u8>,
    n: u32,
}

impl TinyDag {
    fn new() -> Self {
        Self {
            buf: Vec::new(),
            n: 0,
        }
    }
    fn node(&mut self, op: u8, pay: &[u8], kids: &[u32]) -> u32 {
        self.buf.push(op);
        self.buf.extend_from_slice(pay);
        for &k in kids {
            self.buf.extend_from_slice(&uleb(k));
        }
        let r = loc(self.n);
        self.n += 1;
        r
    }
    fn n(&mut self, op: u8, kids: &[u32]) -> u32 {
        self.node(op, &[], kids)
    }
    fn sort(&mut self, s: u8, c: u32) -> u32 {
        let mut p = vec![s];
        p.extend_from_slice(&uleb(c));
        p.push(0);
        self.node(3, &p, &[])
    }
    fn ivar(&mut self, d: u32) -> u32 {
        self.node(0x82, &uleb(d), &[])
    }
    fn sys(&mut self, ty: u32, br: &[(u32, u32)]) -> u32 {
        let mut kids = vec![ty];
        for &(p, t) in br {
            kids.push(p);
            kids.push(t);
        }
        self.node(0x8C, &[br.len() as u8], &kids)
    }
}

fn mini_slab(caps: u64, mcaps: u64, ax: u64, kind: u8, d: &TinyDag, tr: u32, br: u32) -> Vec<u8> {
    mini_slab_words(caps, mcaps, ax, kind, d, tr, br, &[])
}

fn mini_slab_words(
    caps: u64,
    mcaps: u64,
    ax: u64,
    kind: u8,
    d: &TinyDag,
    tr: u32,
    br: u32,
    words: &[u64],
) -> Vec<u8> {
    let has_w = !words.is_empty();
    let tc = if has_w { 3u16 } else { 2u16 };
    let t5_off = 128usize;
    let t6_off = if has_w {
        (t5_off + words.len() * 8 + 63) & !63
    } else {
        128
    };
    let t7_off = (t6_off + 64 + 63) & !63;
    let total = ((t7_off + d.buf.len() + 4095) & !4095).max(4096);
    let mut b = vec![0u8; total];
    b[0..8].copy_from_slice(&[0x53, 0x4C, 0x41, 0x42, 3, 1, 0, 0]);
    b[8..12].copy_from_slice(&0x301u32.to_le_bytes());
    b[16..24].copy_from_slice(&caps.to_le_bytes());
    b[24..28].copy_from_slice(&(total as u32).to_le_bytes());
    b[28..32].copy_from_slice(&1u32.to_le_bytes());
    b[32..34].copy_from_slice(&tc.to_le_bytes());
    let mut idx = 0usize;
    if has_w {
        let o = 64 + 16 * idx;
        b[o..o + 2].copy_from_slice(&5u16.to_le_bytes());
        b[o + 2..o + 4].copy_from_slice(&1u16.to_le_bytes());
        b[o + 4..o + 8].copy_from_slice(&(t5_off as u32).to_le_bytes());
        b[o + 8..o + 12].copy_from_slice(&((words.len() * 8) as u32).to_le_bytes());
        idx += 1;
        for (i, &w) in words.iter().enumerate() {
            b[t5_off + 8 * i..t5_off + 8 * (i + 1)].copy_from_slice(&w.to_le_bytes());
        }
    }
    let mut put_dir = |tag: u16, off: usize, len: usize| {
        let o = 64 + 16 * idx;
        b[o..o + 2].copy_from_slice(&tag.to_le_bytes());
        b[o + 2..o + 4].copy_from_slice(&1u16.to_le_bytes());
        b[o + 4..o + 8].copy_from_slice(&(off as u32).to_le_bytes());
        b[o + 8..o + 12].copy_from_slice(&(len as u32).to_le_bytes());
        idx += 1;
    };
    put_dir(6, t6_off, 64);
    put_dir(7, t7_off, d.buf.len());
    b[t6_off..t6_off + 4].copy_from_slice(&(kind as u32).to_le_bytes());
    b[t6_off + 8..t6_off + 16].copy_from_slice(&mcaps.to_le_bytes());
    b[t6_off + 16..t6_off + 24].copy_from_slice(&ax.to_le_bytes());
    b[t6_off + 28..t6_off + 32].copy_from_slice(&(d.buf.len() as u32).to_le_bytes());
    b[t6_off + 32..t6_off + 36].copy_from_slice(&d.n.to_le_bytes());
    b[t6_off + 36..t6_off + 40].copy_from_slice(&(tr >> 2).to_le_bytes());
    b[t6_off + 40..t6_off + 44].copy_from_slice(&(br >> 2).to_le_bytes());
    b[t7_off..t7_off + d.buf.len()].copy_from_slice(&d.buf);
    b
}

#[test]
fn ival_and_face_dnf_laws() {
    let i0 = IVal::zero();
    let i1 = IVal::one();
    let x = IVal::atom(0);
    let y = IVal::atom(1);
    let nx = x.irev().unwrap();
    assert_eq!(nx, IVal::neg_atom(0));
    assert_eq!(nx.irev().unwrap(), x);
    assert_eq!(i0.imin(&x).unwrap(), i0);
    assert_eq!(i1.imax(&x).unwrap(), i1);
    // Absorption: x /\ (x \/ y) == x, x \/ (x /\ y) == x
    let xy_or = x.imax(&y).unwrap();
    let xy_and = x.imin(&y).unwrap();
    assert_eq!(x.imin(&xy_or).unwrap(), x);
    assert_eq!(x.imax(&xy_and).unwrap(), x);
    // Free De Morgan: x /\ ~x != 0 and x \/ ~x != 1
    assert_ne!(x.imin(&nx).unwrap(), i0);
    assert_ne!(x.imax(&nx).unwrap(), i1);
    // Face contradiction drop: (i=0) /\ (i=1) == FBot
    let f_x0 = FaceVal::eq0(&x).unwrap();
    let f_x1 = FaceVal::eq1(&x).unwrap();
    assert!(f_x0.and(&f_x1).unwrap().is_bot());
    assert!(!f_x0.or(&f_x1).unwrap().is_top());
    // Substitution cube acts cleanly + forall_dim preserves unconstrained atoms
    let fx0_y1 = f_x0.and(&FaceVal::eq1(&y).unwrap()).unwrap();
    assert!(fx0_y1.forall_dim(0).is_bot());
    let fy1 = FaceVal::eq1(&y).unwrap();
    assert_eq!(fx0_y1.or(&fy1).unwrap().forall_dim(0), fy1);
    assert_eq!(
        f_x0.act_cube(FaceCube { zero: 1, one: 0 }).unwrap(),
        FaceVal::top()
    );
    assert_eq!(IVal::atom(32), i0);
    // Exceeding 64 clauses hits ERR BUDGET 802
    let mut many = IVal::zero();
    for a in 0..32u32 {
        let term = IVal::atom(a).imin(&IVal::neg_atom((a + 1) % 32)).unwrap();
        if let Err(code) = many.imax(&term) {
            assert_eq!(code, 802);
            return;
        }
        many = many.imax(&term).unwrap();
        let term2 = IVal::atom(a).imin(&IVal::neg_atom((a + 2) % 32)).unwrap();
        if let Err(code) = many.imax(&term2) {
            assert_eq!(code, 802);
            return;
        }
        many = many.imax(&term2).unwrap();
        let term3 = IVal::atom(a).imin(&IVal::neg_atom((a + 3) % 32)).unwrap();
        if let Err(code) = many.imax(&term3) {
            assert_eq!(code, 802);
            return;
        }
        many = many.imax(&term3).unwrap();
    }
    panic!("expected 802 overflow");
}

#[test]
fn miri_lvl_and_blake3() {
    let a = Lvl::k(65534);
    assert!(a.succ().is_none());
    let b = Lvl::param(0).max(&Lvl::k(2));
    assert_eq!(b.c, 2);
    assert_eq!(blake3::hash(b"").len(), 32);
}

#[test]
fn miri_cubical_roundtrip_and_exploits() {
    // 1. Positive Path + hcomp + OP_SYS
    let mut d = TinyDag::new();
    let iv_outer = d.ivar(1); // outer plam dimension inside hcomp's u_tube
    let eq0_in = d.n(0x88, &[iv_outer]);
    let eq1_in = d.n(0x89, &[iv_outer]);
    let sys_t = d.sys(BOOL, &[(eq0_in, TRUE), (eq1_in, TRUE)]);
    let iv_phi = d.ivar(0); // hcomp face outside u_tube
    let eq0_phi = d.n(0x88, &[iv_phi]);
    let eq1_phi = d.n(0x89, &[iv_phi]);
    let f_or = d.n(0x8B, &[eq0_phi, eq1_phi]);
    let hc = d.n(0x91, &[BOOL, f_or, sys_t, TRUE]);
    let path_hc = d.n(0x8D, &[BOOL, TRUE, TRUE]);
    let pl_hc = d.n(0x8E, &[BOOL, hc]);
    let slab = mini_slab(CAP_CUBICAL, CAP_CUBICAL, 0, 0, &d, path_hc, pl_hc);
    let r = verify(&slab[..], &NONCE).unwrap();
    assert_eq!(r.vm_steps, 0);

    // 1b. Regular transp (F1) check
    let mut dtr = TinyDag::new();
    let tr_f1 = dtr.n(0x87, &[]);
    let tr_body = dtr.n(0x90, &[BOOL, tr_f1, TRUE]);
    let tr_ty = dtr.n(0x15, &[]);
    let slab_tr = mini_slab(CAP_CUBICAL, CAP_CUBICAL, 0, 0, &dtr, tr_ty, tr_body);
    assert!(verify(&slab_tr[..], &NONCE).is_ok());

    // 2. SilVM-0 inside plam stays symbolic (ictx_len == 1, vm_steps == 0)
    let mut dv = TinyDag::new();
    let prog = dv.node(0x33, &[0, 2], &[]); // halt
    let inp = dv.node(0x33, &[2, 0], &[]);
    let z0 = dv.node(0x31, &0u64.to_le_bytes(), &[]);
    let mut st_args = vec![z0, z0];
    for _ in 0..16 {
        st_args.push(z0);
    }
    st_args.push(inp);
    let st0 = dv.n(0x35, &st_args);
    let gas = dv.node(0x31, &1u64.to_le_bytes(), &[]);
    let ex = dv.n(0x52, &[prog, inp, st0, gas]);
    let r0 = dv.node(0x38, &[0], &[ex]);
    let pl = dv.n(0x8E, &[WORD, r0]);
    let ty_w = dv.n(0x8D, &[WORD, z0, z0]);
    let slab_vm = mini_slab_words(
        CAP_CUBICAL,
        CAP_CUBICAL,
        0,
        0,
        &dv,
        ty_w,
        pl,
        &[0xFF00_0000_0000_0000, 0],
    );
    let rv = verify(&slab_vm[..], &NONCE).unwrap();
    assert_eq!(rv.vm_steps, 0);
    assert_eq!(rv.info[0].vm_summary, 0);

    // 3. Key exploits under Miri:
    // 204 unsupported cap
    let mut ds = TinyDag::new();
    let d_bool = ds.n(0x15, &[]);
    let d_true = ds.n(0x17, &[]);
    let bad_cap = mini_slab(2, 0, 0, 0, &ds, d_bool, d_true);
    assert_eq!(
        verify(&bad_cap[..], &NONCE).unwrap_err(),
        Err::new(204, 0, 0)
    );
    // 312 AX_LEM + CAP_CUBICAL_I conflict
    let bad_lem = mini_slab(CAP_CUBICAL, CAP_CUBICAL, AX_LEM, 0, &ds, d_bool, d_true);
    assert_eq!(
        verify(&bad_lem[..], &NONCE).unwrap_err(),
        Err::new(312, 0, 0)
    );
    // 516 caps=0 using Module-B opcode
    let bad_c0 = mini_slab(0, 0, 0, 0, &d, path_hc, pl_hc);
    assert_eq!(verify(&bad_c0[..], &NONCE).unwrap_err().code, 516);
    // 517 unbound IVAR escaping root
    let mut de = TinyDag::new();
    let de_u = de.n(0x13, &[]);
    let esc = de.ivar(0);
    let s_esc = mini_slab(CAP_CUBICAL, CAP_CUBICAL, 0, 0, &de, de_u, esc);
    assert_eq!(verify(&s_esc[..], &NONCE).unwrap_err().code, 517);
    // 611 interval escape into body_root
    let mut d611 = TinyDag::new();
    let b611 = d611.n(0x15, &[]);
    let i0_node = d611.n(0x80, &[]);
    let s611 = mini_slab(CAP_CUBICAL, CAP_CUBICAL, 0, 0, &d611, b611, i0_node);
    assert_eq!(verify(&s611[..], &NONCE).unwrap_err().code, 611);
    // 614 OP_SYS non-coverage
    let mut d614 = TinyDag::new();
    let d_f0 = d614.n(0x86, &[]);
    let d_sys = d614.sys(BOOL, &[(d_f0, TRUE)]);
    let p_sys = d614.n(0x8E, &[BOOL, d_sys]);
    let t614 = d614.n(0x8D, &[BOOL, TRUE, TRUE]);
    let s614 = mini_slab(CAP_CUBICAL, CAP_CUBICAL, 0, 0, &d614, t614, p_sys);
    assert_eq!(verify(&s614[..], &NONCE).unwrap_err().code, 614);
    // 702 OP_SYS overlap disagreement
    let mut d702 = TinyDag::new();
    let s_f1 = d702.n(0x87, &[]);
    let sys_bad = d702.sys(BOOL, &[(s_f1, TRUE), (s_f1, FALSE)]);
    let pl_bad = d702.n(0x8E, &[BOOL, sys_bad]);
    let t702 = d702.n(0x8D, &[BOOL, TRUE, TRUE]);
    let s702 = mini_slab(CAP_CUBICAL, CAP_CUBICAL, 0, 0, &d702, t702, pl_bad);
    assert_eq!(verify(&s702[..], &NONCE).unwrap_err().code, 702);
    // 703 hcomp cap mismatch
    let mut d703 = TinyDag::new();
    let b703 = d703.n(0x15, &[]);
    let f1_703 = d703.n(0x87, &[]);
    let hc_bad = d703.n(0x91, &[BOOL, f1_703, FALSE, TRUE]);
    let s703 = mini_slab(CAP_CUBICAL, CAP_CUBICAL, 0, 0, &d703, b703, hc_bad);
    assert_eq!(verify(&s703[..], &NONCE).unwrap_err().code, 703);
    // 620 Glue level mismatch
    let mut d620 = TinyDag::new();
    let mut lift_pay = uleb(0);
    lift_pay.push(0);
    lift_pay.extend_from_slice(&uleb(1));
    lift_pay.push(0);
    let lifted = d620.node(0x0B, &lift_pay, &[BOOL]);
    let f0_620 = d620.n(0x86, &[]);
    let gl = d620.n(0x92, &[BOOL, f0_620, lifted, UNIT]);
    let s1_620 = d620.sort(0, 1);
    let s620 = mini_slab(CAP_CUBICAL, CAP_CUBICAL, 0, 0, &d620, s1_620, gl);
    assert_eq!(verify(&s620[..], &NONCE).unwrap_err().code, 620);
    // Wire canon check sanity
    let mut dw = TinyDag::new();
    let v0 = dw.ivar(0);
    let q0 = dw.n(0x88, &[v0]);
    let q1 = dw.n(0x89, &[v0]);
    let sys_w = dw.sys(BOOL, &[(q0, TRUE), (q1, TRUE)]);
    let plw = dw.n(0x8E, &[BOOL, sys_w]);
    let dec = wire::decode(
        &dw.buf,
        dw.n,
        &[plw >> 2, plw >> 2],
        &wire::Ctx(&[], 0, 0, 0, CAP_CUBICAL),
    )
    .unwrap();
    let hs = wire::canon(&dec, &[], &[]);
    assert_eq!(hs.len(), dw.n as usize);
    let _ = (var(0), EMPTY, TT, FALSE, NAT, ZERO, SLICE, VMS);
}
