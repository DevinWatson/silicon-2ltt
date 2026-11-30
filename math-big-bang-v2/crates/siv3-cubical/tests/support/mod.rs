//! Independent clean-room Zone-A `.slab` test builder (SLIR-v3, 2LTT-SILICON-A & 2LTT-SILICON-B).
#![allow(dead_code)]

use core::cell::RefCell;
use siv3_cubical::blake3;
use siv3_cubical::{Receipt, verify};

pub type KErr = siv3_cubical::Err;

pub const NONCE: [u8; 16] = [
    0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff,
];

pub const CAP_CUBICAL_I: u64 = 1;
pub const AX_LEM: u64 = 1;

// Inline primitive TermRefs (`11`-tag)
pub const EMPTY: u32 = 7;
pub const UNIT: u32 = 11;
pub const TT: u32 = 15;
pub const BOOL: u32 = 19;
pub const FALSE: u32 = 23;
pub const TRUE: u32 = 27;
pub const NAT: u32 = 31;
pub const ZERO: u32 = 35;
pub const WORD64: u32 = 39;
pub const WSLICE: u32 = 43;
pub const VMSTATE: u32 = 47;

pub fn var(k: u32) -> u32 {
    ((256 + k) << 2) | 3
}
pub fn imp(i: u32) -> u32 {
    (i << 2) | 1
}
pub fn loc(i: u32) -> u32 {
    i << 2
}

// Module-A opcodes
pub const OP_VAR: u8 = 0x01;
pub const OP_CONST: u8 = 0x02;
pub const OP_SORT: u8 = 0x03;
pub const OP_PI: u8 = 0x04;
pub const OP_LAM: u8 = 0x05;
pub const OP_APP: u8 = 0x06;
pub const OP_SIGMA: u8 = 0x07;
pub const OP_PAIR: u8 = 0x08;
pub const OP_FST: u8 = 0x09;
pub const OP_SND: u8 = 0x0A;
pub const OP_LIFT: u8 = 0x0B;
pub const OP_LIFT_INTRO: u8 = 0x0C;
pub const OP_LOWER: u8 = 0x0D;
pub const OP_EMPTY_REC: u8 = 0x12;
pub const OP_BOOL_REC: u8 = 0x18;
pub const OP_SUCC: u8 = 0x1B;
pub const OP_NAT_REC: u8 = 0x1C;
pub const OP_IW: u8 = 0x20;
pub const OP_SUP: u8 = 0x21;
pub const OP_IW_REC: u8 = 0x22;
pub const OP_IDF: u8 = 0x28;
pub const OP_REFL_F: u8 = 0x29;
pub const OP_J_F: u8 = 0x2A;
pub const OP_EQS: u8 = 0x2B;
pub const OP_REFL_S: u8 = 0x2C;
pub const OP_J_S: u8 = 0x2D;
pub const OP_K_S: u8 = 0x2E;
pub const OP_MK_VM_STATE: u8 = 0x35;
pub const OP_VM_REG: u8 = 0x38;
pub const OP_W64_LIT: u8 = 0x31;
pub const OP_SLICE_LIT: u8 = 0x33;
pub const OP_ADD_LO: u8 = 0x3A;
pub const OP_SILVM_STEP: u8 = 0x51;
pub const OP_SILVM_EXEC: u8 = 0x52;

// Module-B cubical + HIT + IM opcodes (`0x80..0xAD`)
pub const OP_I0: u8 = 0x80;
pub const OP_I1: u8 = 0x81;
pub const OP_IVAR: u8 = 0x82;
pub const OP_IMIN: u8 = 0x83;
pub const OP_IMAX: u8 = 0x84;
pub const OP_IREV: u8 = 0x85;
pub const OP_F0: u8 = 0x86;
pub const OP_F1: u8 = 0x87;
pub const OP_FEQ0: u8 = 0x88;
pub const OP_FEQ1: u8 = 0x89;
pub const OP_FAND: u8 = 0x8A;
pub const OP_FOR: u8 = 0x8B;
pub const OP_SYS: u8 = 0x8C;
pub const OP_PATH: u8 = 0x8D;
pub const OP_PLAM: u8 = 0x8E;
pub const OP_PAPP: u8 = 0x8F;
pub const OP_TRANSP: u8 = 0x90;
pub const OP_HCOMP: u8 = 0x91;
pub const OP_GLUE: u8 = 0x92;
pub const OP_GLUE_INTRO: u8 = 0x93;
pub const OP_UNGLUE: u8 = 0x94;
pub const OP_IDF_BOX: u8 = 0x95;
pub const OP_IDF_UNBOX: u8 = 0x96;
pub const OP_PUSHOUT: u8 = 0x98;
pub const OP_PO_INL: u8 = 0x99;
pub const OP_PO_INR: u8 = 0x9A;
pub const OP_PO_PUSH: u8 = 0x9B;
pub const OP_PO_REC: u8 = 0x9C;
pub const OP_SETQUOT: u8 = 0xA0;
pub const OP_QMK: u8 = 0xA1;
pub const OP_QEQ: u8 = 0xA2;
pub const OP_QTRUNC: u8 = 0xA3;
pub const OP_SETQUOT_REC: u8 = 0xA4;
pub const OP_PROPTRUNC: u8 = 0xA5;
pub const OP_TMK: u8 = 0xA6;
pub const OP_TSQUASH: u8 = 0xA7;
pub const OP_PROPTRUNC_REC: u8 = 0xA8;
pub const OP_IM: u8 = 0xA9;
pub const OP_IM_HEAD: u8 = 0xAA;
pub const OP_IM_TAIL: u8 = 0xAB;
pub const OP_IM_COREC: u8 = 0xAC;
pub const OP_IM_BISIM: u8 = 0xAD;

pub fn derive(ctx: &str, data: &[u8]) -> [u8; 32] {
    blake3::derive(ctx, data)
}
pub fn k_node() -> [u8; 32] {
    derive("SLIR3:NODE", b"")
}
pub fn merkle_of(zone_a: &[u8]) -> [u8; 32] {
    derive("SLIR3:SLAB", zone_a)
}
pub fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

pub fn uleb(mut v: u32) -> Vec<u8> {
    let mut o = vec![];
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

#[derive(Clone, Debug)]
pub struct L {
    pub c: u32,
    pub t: Vec<(u32, u32)>,
}
pub fn lc(c: u32) -> L {
    L { c, t: vec![] }
}
pub fn lp(p: u32, o: u32) -> L {
    L {
        c: 0,
        t: vec![(p, o)],
    }
}
impl L {
    pub fn wire(&self) -> Vec<u8> {
        let mut o = uleb(self.c);
        o.extend(uleb(self.t.len() as u32));
        for &(p, off) in &self.t {
            o.extend(uleb(p));
            o.extend(uleb(off));
        }
        o
    }
    pub fn hash(&self) -> Vec<u8> {
        let mut o = self.c.to_le_bytes().to_vec();
        o.extend((self.t.len() as u16).to_le_bytes());
        for &(p, off) in &self.t {
            o.extend((p as u16).to_le_bytes());
            o.extend(off.to_le_bytes());
        }
        o
    }
}

#[derive(Clone, Debug)]
pub struct ImpMeta {
    pub cid: [u8; 32],
    pub kind: u8,
    pub max_rank: u32,
    pub ua: u16,
    pub caps: u64,
    pub ax: u64,
}

#[derive(Clone)]
pub struct DagInner {
    pub frame: Vec<u8>,
    pub hashes: Vec<[u8; 32]>,
    pub imps: Vec<ImpMeta>,
    pub refs: Vec<usize>,
}

#[derive(Clone)]
pub struct Dag(pub RefCell<DagInner>);

fn nhash(tag: u8, pay: &[u8], kids: &[[u8; 32]]) -> [u8; 32] {
    let mut m = vec![tag];
    m.extend_from_slice(pay);
    for k in kids {
        m.extend_from_slice(k);
    }
    blake3::keyed(&k_node(), &m)
}

impl DagInner {
    fn href(&mut self, raw: u32) -> [u8; 32] {
        let v = raw >> 2;
        match raw & 3 {
            0 => self.hashes[v as usize],
            1 => {
                self.refs.push(v as usize);
                let mut p = self.imps[v as usize].cid.to_vec();
                p.extend(0u16.to_le_bytes());
                nhash(2, &p, &[])
            }
            3 if v >= 256 => nhash(1, &(v - 256).to_le_bytes(), &[]),
            3 => {
                let tag = match v {
                    1 => 0x11,
                    2 => 0x13,
                    3 => 0x14,
                    4 => 0x15,
                    5 => 0x16,
                    6 => 0x17,
                    7 => 0x19,
                    8 => 0x1A,
                    9 => 0x30,
                    10 => 0x32,
                    11 => 0x34,
                    _ => panic!("bad inline"),
                };
                nhash(tag, &[], &[])
            }
            _ => panic!("cut ref"),
        }
    }
    fn lower_bound(&self) -> u32 {
        let mut lb = 0u32;
        let mut seen = self.refs.clone();
        seen.sort();
        seen.dedup();
        for r in seen {
            let m = &self.imps[r];
            let v = if m.kind == 0 {
                m.max_rank.saturating_add(1)
            } else {
                m.max_rank
            };
            lb = lb.max(v);
        }
        lb
    }
}

impl Dag {
    pub fn new(imps: &[ImpMeta]) -> Dag {
        Dag(RefCell::new(DagInner {
            frame: vec![],
            hashes: vec![],
            imps: imps.to_vec(),
            refs: vec![],
        }))
    }
    pub fn len(&self) -> u32 {
        self.0.borrow().hashes.len() as u32
    }
    pub fn node(&self, op: u8, wire: &[u8], hpay: &[u8], kids: &[u32]) -> u32 {
        let mut s = self.0.borrow_mut();
        let hs: Vec<[u8; 32]> = kids.iter().map(|&k| s.href(k)).collect();
        s.frame.push(op);
        s.frame.extend_from_slice(wire);
        for &k in kids {
            s.frame.extend(uleb(k));
        }
        s.hashes.push(nhash(op, hpay, &hs));
        loc(s.hashes.len() as u32 - 1)
    }
    pub fn n(&self, op: u8, kids: &[u32]) -> u32 {
        self.node(op, &[], &[], kids)
    }
    pub fn raw(&self, bytes: &[u8]) -> u32 {
        let mut s = self.0.borrow_mut();
        s.frame.extend_from_slice(bytes);
        s.hashes.push([0xEE; 32]);
        loc(s.hashes.len() as u32 - 1)
    }
    pub fn var(&self, k: u32) -> u32 {
        self.node(OP_VAR, &uleb(k), &k.to_le_bytes(), &[])
    }
    pub fn konst(&self, i: u32, ls: &[L]) -> u32 {
        let mut w = uleb(i);
        w.extend(uleb(ls.len() as u32));
        for l in ls {
            w.extend(l.wire());
        }
        let h = {
            let mut s = self.0.borrow_mut();
            s.refs.push(i as usize);
            let mut h = s.imps[i as usize].cid.to_vec();
            h.extend((ls.len() as u16).to_le_bytes());
            for l in ls {
                h.extend(l.hash());
            }
            h
        };
        self.node(OP_CONST, &w, &h, &[])
    }
    pub fn sort(&self, st: u8, l: &L) -> u32 {
        let mut w = vec![st];
        w.extend(l.wire());
        let mut h = vec![st];
        h.extend(l.hash());
        self.node(OP_SORT, &w, &h, &[])
    }
    pub fn sort_f0(&self) -> u32 {
        self.sort(0, &lc(0))
    }
    pub fn sort_s0(&self) -> u32 {
        self.sort(1, &lc(0))
    }
    pub fn lift(&self, u: &L, v: &L, a: u32) -> u32 {
        let mut w = u.wire();
        w.extend(v.wire());
        let mut h = u.hash();
        h.extend(v.hash());
        self.node(OP_LIFT, &w, &h, &[a])
    }
    pub fn lift_intro(&self, u: &L, v: &L, a: u32, x: u32) -> u32 {
        let mut w = u.wire();
        w.extend(v.wire());
        let mut h = u.hash();
        h.extend(v.hash());
        self.node(OP_LIFT_INTRO, &w, &h, &[a, x])
    }
    pub fn pi(&self, a: u32, b: u32) -> u32 {
        self.n(OP_PI, &[a, b])
    }
    pub fn lam(&self, a: u32, b: u32) -> u32 {
        self.n(OP_LAM, &[a, b])
    }
    pub fn lams(&self, doms: &[u32], mut body: u32) -> u32 {
        for &a in doms.iter().rev() {
            body = self.lam(a, body);
        }
        body
    }
    pub fn pis(&self, doms: &[u32], mut cod: u32) -> u32 {
        for &a in doms.iter().rev() {
            cod = self.pi(a, cod);
        }
        cod
    }
    pub fn app(&self, f: u32, a: u32) -> u32 {
        self.n(OP_APP, &[f, a])
    }
    pub fn apps(&self, mut f: u32, args: &[u32]) -> u32 {
        for &a in args {
            f = self.app(f, a);
        }
        f
    }
    pub fn sigma(&self, a: u32, b: u32) -> u32 {
        self.n(OP_SIGMA, &[a, b])
    }
    pub fn pair(&self, ty: u32, a: u32, b: u32) -> u32 {
        self.n(OP_PAIR, &[ty, a, b])
    }
    pub fn fst(&self, p: u32) -> u32 {
        self.n(OP_FST, &[p])
    }
    pub fn snd(&self, p: u32) -> u32 {
        self.n(OP_SND, &[p])
    }
    pub fn w64(&self, v: u64) -> u32 {
        self.node(OP_W64_LIT, &v.to_le_bytes(), &v.to_le_bytes(), &[])
    }
    pub fn slice_lit(&self, off: u32, len: u32, words: &[u64]) -> u32 {
        let mut w = uleb(off);
        w.extend(uleb(len));
        let mut h = len.to_le_bytes().to_vec();
        for x in words {
            h.extend(x.to_le_bytes());
        }
        self.node(OP_SLICE_LIT, &w, &h, &[])
    }
    pub fn leaf(&self, op: u8) -> u32 {
        self.n(op, &[])
    }
    pub fn i0(&self) -> u32 {
        self.leaf(OP_I0)
    }
    pub fn i1(&self) -> u32 {
        self.leaf(OP_I1)
    }
    pub fn ivar(&self, dim: u32) -> u32 {
        self.node(OP_IVAR, &uleb(dim), &dim.to_le_bytes(), &[])
    }
    pub fn imin(&self, a: u32, b: u32) -> u32 {
        self.n(OP_IMIN, &[a, b])
    }
    pub fn imax(&self, a: u32, b: u32) -> u32 {
        self.n(OP_IMAX, &[a, b])
    }
    pub fn irev(&self, a: u32) -> u32 {
        self.n(OP_IREV, &[a])
    }
    pub fn f0(&self) -> u32 {
        self.leaf(OP_F0)
    }
    pub fn f1(&self) -> u32 {
        self.leaf(OP_F1)
    }
    pub fn feq0(&self, r: u32) -> u32 {
        self.n(OP_FEQ0, &[r])
    }
    pub fn feq1(&self, r: u32) -> u32 {
        self.n(OP_FEQ1, &[r])
    }
    pub fn fand(&self, a: u32, b: u32) -> u32 {
        self.n(OP_FAND, &[a, b])
    }
    pub fn for_(&self, a: u32, b: u32) -> u32 {
        self.n(OP_FOR, &[a, b])
    }
    pub fn sys(&self, ty: u32, branches: &[(u32, u32)]) -> u32 {
        let m = branches.len() as u8;
        let mut kids = vec![ty];
        for &(phi, t) in branches {
            kids.push(phi);
            kids.push(t);
        }
        self.node(OP_SYS, &[m], &[m], &kids)
    }
    pub fn path(&self, a_line: u32, a0: u32, a1: u32) -> u32 {
        self.n(OP_PATH, &[a_line, a0, a1])
    }
    pub fn const_path(&self, ty: u32, a0: u32, a1: u32) -> u32 {
        self.path(ty, a0, a1)
    }
    pub fn plam(&self, a_line: u32, body: u32) -> u32 {
        self.n(OP_PLAM, &[a_line, body])
    }
    pub fn refl_path(&self, ty: u32, x: u32) -> u32 {
        self.plam(ty, x)
    }
    pub fn papp(&self, p: u32, r: u32) -> u32 {
        self.n(OP_PAPP, &[p, r])
    }
    pub fn transp(&self, a_line: u32, phi: u32, u0: u32) -> u32 {
        self.n(OP_TRANSP, &[a_line, phi, u0])
    }
    pub fn hcomp(&self, a: u32, phi: u32, u_tube: u32, u0: u32) -> u32 {
        self.n(OP_HCOMP, &[a, phi, u_tube, u0])
    }
    pub fn glue(&self, a: u32, phi: u32, t: u32, e: u32) -> u32 {
        self.n(OP_GLUE, &[a, phi, t, e])
    }
    pub fn glue_intro(&self, a: u32, phi: u32, t: u32, e: u32, vt: u32, va: u32) -> u32 {
        self.n(OP_GLUE_INTRO, &[a, phi, t, e, vt, va])
    }
    pub fn unglue(&self, g: u32) -> u32 {
        self.n(OP_UNGLUE, &[g])
    }
    pub fn idf_box(&self, a: u32, x: u32, y: u32, phi: u32, p: u32) -> u32 {
        self.n(OP_IDF_BOX, &[a, x, y, phi, p])
    }
    pub fn idf_unbox(&self, q: u32) -> u32 {
        self.n(OP_IDF_UNBOX, &[q])
    }
    pub fn is_prop(&self, x: u32) -> u32 {
        let p = self.const_path(x, var(1), var(0));
        self.pis(&[x, x], p)
    }
    pub fn is_set(&self, x: u32) -> u32 {
        let pxy = self.const_path(x, var(1), var(0));
        let ppq = self.const_path(pxy, var(1), var(0));
        self.pi(x, self.pi(x, self.pi(pxy, self.pi(pxy, ppq))))
    }
    pub fn equiv_ty(&self, t: u32, a: u32) -> u32 {
        let f_arr = self.pi(t, a);
        let fib_x = |f_idx: u32, a_idx: u32, t_idx: u32| -> u32 {
            let fx = self.app(var(f_idx), var(t_idx));
            let p = self.const_path(a, fx, var(a_idx));
            self.sigma(t, p)
        };
        let fib0 = fib_x(2, 1, 0);
        let fib1 = fib_x(3, 2, 0);
        let fib_cp = fib_x(4, 3, 0);
        let cp = self.const_path(fib_cp, var(1), var(0));
        let ctr = self.sigma(fib0, self.pi(fib1, cp));
        let snd_sig = self.pi(a, ctr);
        self.sigma(f_arr, snd_sig)
    }
    pub fn id_equiv(&self, x: u32) -> u32 {
        let ety = self.equiv_ty(x, x);
        let id_fn = self.lam(x, var(0));
        let fib_x = {
            let p = self.const_path(x, var(0), var(1));
            self.sigma(x, p)
        };
        let pair_ty = {
            let fib_c = {
                let p = self.const_path(x, var(0), var(2));
                self.sigma(x, p)
            };
            let fib_cp = {
                let p = self.const_path(x, var(0), var(3));
                self.sigma(x, p)
            };
            let p = self.const_path(fib_cp, var(1), var(0));
            self.sigma(fib_x, self.pi(fib_c, p))
        };
        let center_p = self.refl_path(x, var(0));
        let center = self.pair(fib_x, var(0), center_p);
        let fib_snd = self.snd(var(0));
        let r0 = self.ivar(0);
        let r_rev0 = self.irev(r0);
        let fst_fib = self.papp(fib_snd, r_rev0);
        let r1 = self.ivar(1);
        let k0 = self.ivar(0);
        let r1_rev_k0 = self.imax(self.irev(r1), k0);
        let snd_inner = self.papp(fib_snd, r1_rev_k0);
        let snd_fib = self.plam(x, snd_inner);
        let fib_a2 = {
            let p = self.const_path(x, var(0), var(2));
            self.sigma(x, p)
        };
        let body_pair = self.pair(fib_a2, fst_fib, snd_fib);
        let contr_path = self.plam(fib_a2, body_pair);
        let contr = self.lam(fib_x, contr_path);
        let a_pair = self.pair(pair_ty, center, contr);
        let second = self.lam(x, a_pair);
        self.pair(ety, id_fn, second)
    }

    fn ensure_root(&self, r: u32) -> u32 {
        if (r & 3) == 0 {
            return r >> 2;
        }
        assert_eq!(r & 3, 3, "root must be local or inline primitive");
        let op = match r >> 2 {
            1 => 0x11,
            2 => 0x13,
            3 => 0x14,
            4 => 0x15,
            5 => 0x16,
            6 => 0x17,
            7 => 0x19,
            8 => 0x1A,
            9 => 0x30,
            10 => 0x32,
            11 => 0x34,
            _ => panic!("bad inline root"),
        };
        self.n(op, &[]) >> 2
    }
    pub fn item(&self, kind: u8, caps: u64, ax: u64, ua: u16, ty: u32, body: u32) -> Item {
        let (t, b) = (self.ensure_root(ty), self.ensure_root(body));
        let s = self.0.borrow();
        let cid = cid_of(
            kind,
            caps,
            ax,
            ua,
            &s.hashes[t as usize],
            &s.hashes[b as usize],
        );
        Item {
            kind,
            ua,
            caps,
            ax,
            node_count: s.hashes.len() as u32,
            type_root: t,
            body_root: b,
            cid,
            rank: s.lower_bound(),
            kind_flags: kind as u32,
            pad0: 0,
            reserved: [0; 20],
            frame: s.frame.clone(),
        }
    }
    pub fn thm(&self, ua: u16, ty: u32, body: u32) -> Item {
        self.item(0, 0, 0, ua, ty, body)
    }
    pub fn def(&self, ua: u16, ty: u32, body: u32) -> Item {
        self.item(1, 0, 0, ua, ty, body)
    }
    pub fn thm_c(&self, caps: u64, ua: u16, ty: u32, body: u32) -> Item {
        self.item(0, caps, 0, ua, ty, body)
    }
    pub fn def_c(&self, caps: u64, ua: u16, ty: u32, body: u32) -> Item {
        self.item(1, caps, 0, ua, ty, body)
    }
    pub fn into_imp(
        &self,
        kind: u8,
        caps: u64,
        ax: u64,
        ua: u16,
        ty: u32,
        body: Option<u32>,
    ) -> Imp {
        let t = self.ensure_root(ty);
        let b = body.map(|x| self.ensure_root(x));
        let s = self.0.borrow();
        let nc = s.hashes.len() as u32;
        let bh = b.map(|b| s.hashes[b as usize]);
        let cid = match bh {
            Some(h) => cid_of(1, caps, ax, ua, &s.hashes[t as usize], &h),
            None => cid_of(0, caps, ax, ua, &s.hashes[t as usize], &[0; 32]),
        };
        let mut ast = nc.to_le_bytes().to_vec();
        ast.extend(t.to_le_bytes());
        if let Some(b) = b {
            ast.extend(b.to_le_bytes());
        }
        ast.extend_from_slice(&s.frame);
        Imp {
            cid,
            caps,
            ax,
            max_rank: s.lower_bound(),
            ua,
            kind_flags: kind as u16,
            ast,
            kind,
            node_count: nc,
        }
    }
}

pub fn cid_of(kind: u8, caps: u64, ax: u64, ua: u16, th: &[u8; 32], bh: &[u8; 32]) -> [u8; 32] {
    let mut p = caps.to_le_bytes().to_vec();
    p.extend(ax.to_le_bytes());
    p.extend(ua.to_le_bytes());
    p.extend_from_slice(th);
    if kind == 1 {
        p.extend_from_slice(bh);
        derive("SLIR3:DEF", &p)
    } else {
        derive("SLIR3:THM", &p)
    }
}

#[derive(Clone, Debug)]
pub struct Imp {
    pub cid: [u8; 32],
    pub caps: u64,
    pub ax: u64,
    pub max_rank: u32,
    pub ua: u16,
    pub kind_flags: u16,
    pub ast: Vec<u8>,
    pub kind: u8,
    pub node_count: u32,
}
impl Imp {
    pub fn meta(&self) -> ImpMeta {
        ImpMeta {
            cid: self.cid,
            kind: self.kind,
            max_rank: self.max_rank,
            ua: self.ua,
            caps: self.caps,
            ax: self.ax,
        }
    }
}
pub fn metas(v: &[Imp]) -> Vec<ImpMeta> {
    v.iter().map(|i| i.meta()).collect()
}

#[derive(Clone, Debug)]
pub struct Item {
    pub kind: u8,
    pub ua: u16,
    pub caps: u64,
    pub ax: u64,
    pub node_count: u32,
    pub type_root: u32,
    pub body_root: u32,
    pub cid: [u8; 32],
    pub rank: u32,
    pub kind_flags: u32,
    pub pad0: u16,
    pub reserved: [u8; 20],
    pub frame: Vec<u8>,
}

#[derive(Clone, Debug)]
pub struct Slab {
    pub proto: u32,
    pub flags: u32,
    pub caps: u64,
    pub pad: [u8; 30],
    pub imports: Vec<Imp>,
    pub items: Vec<Item>,
    pub words: Vec<u64>,
    pub force_words: bool,
    pub extra: Vec<(u16, u16, Vec<u8>)>,
    pub drop_tags: Vec<u16>,
    pub zone_b: Vec<u8>,
}

#[derive(Clone, Debug, Default)]
pub struct Layout {
    pub tlv: Vec<(u16, u32, u32)>,
    pub zone_a_len: u32,
}
impl Layout {
    pub fn off(&self, tag: u16) -> usize {
        self.tlv.iter().find(|t| t.0 == tag).unwrap().1 as usize
    }
    pub fn len(&self, tag: u16) -> usize {
        self.tlv.iter().find(|t| t.0 == tag).unwrap().2 as usize
    }
    pub fn item_entry(&self, k: usize) -> usize {
        self.off(6) + 64 * k
    }
    pub fn imp_entry(&self, i: usize) -> usize {
        self.off(1) + 8 + 64 * i
    }
}

pub fn align64(x: usize) -> usize {
    (x + 63) & !63
}

impl Slab {
    pub fn new(items: Vec<Item>) -> Slab {
        Slab {
            proto: 0x301,
            flags: 0,
            caps: 0,
            pad: [0; 30],
            imports: vec![],
            items,
            words: vec![],
            force_words: false,
            extra: vec![],
            drop_tags: vec![],
            zone_b: vec![],
        }
    }
    pub fn cubical(items: Vec<Item>) -> Slab {
        let mut s = Slab::new(items);
        s.caps = CAP_CUBICAL_I;
        s
    }
    pub fn with_imports(caps: u64, imports: Vec<Imp>, items: Vec<Item>) -> Slab {
        let mut s = Slab::new(items);
        s.caps = caps;
        s.imports = imports;
        s
    }
    pub fn build(&self) -> (Vec<u8>, Layout) {
        let mut tl: Vec<(u16, u16, Vec<u8>)> = vec![];
        if !self.imports.is_empty() {
            let mut t = (self.imports.len() as u32).to_le_bytes().to_vec();
            t.extend(0u32.to_le_bytes());
            let mut arena = vec![];
            for i in &self.imports {
                t.extend_from_slice(&i.cid);
                t.extend(i.caps.to_le_bytes());
                t.extend(i.ax.to_le_bytes());
                t.extend(i.max_rank.to_le_bytes());
                t.extend(i.ua.to_le_bytes());
                t.extend(i.kind_flags.to_le_bytes());
                t.extend((arena.len() as u32).to_le_bytes());
                t.extend((i.ast.len() as u32).to_le_bytes());
                arena.extend_from_slice(&i.ast);
            }
            tl.push((1, 1, t));
            tl.push((4, 1, arena));
        }
        if !self.words.is_empty() || self.force_words {
            tl.push((
                5,
                1,
                self.words.iter().flat_map(|w| w.to_le_bytes()).collect(),
            ));
        }
        let (mut mt, mut arena) = (vec![], vec![]);
        for m in &self.items {
            mt.extend(m.kind_flags.to_le_bytes());
            mt.extend(m.ua.to_le_bytes());
            mt.extend(m.pad0.to_le_bytes());
            mt.extend(m.caps.to_le_bytes());
            mt.extend(m.ax.to_le_bytes());
            mt.extend((arena.len() as u32).to_le_bytes());
            mt.extend((m.frame.len() as u32).to_le_bytes());
            mt.extend(m.node_count.to_le_bytes());
            mt.extend(m.type_root.to_le_bytes());
            mt.extend(m.body_root.to_le_bytes());
            mt.extend_from_slice(&m.reserved);
            arena.extend_from_slice(&m.frame);
        }
        tl.push((6, 1, mt));
        tl.push((7, 1, arena));
        for e in &self.extra {
            tl.retain(|t| t.0 != e.0);
            tl.push(e.clone());
        }
        tl.retain(|t| !self.drop_tags.contains(&t.0));
        tl.sort_by_key(|t| t.0);
        assemble(self, &tl)
    }
    pub fn bytes(&self) -> Vec<u8> {
        self.build().0
    }
}

pub fn assemble(s: &Slab, tl: &[(u16, u16, Vec<u8>)]) -> (Vec<u8>, Layout) {
    let n = tl.len();
    let mut pos = align64(64 + 16 * n);
    let mut offs = vec![];
    for t in tl {
        offs.push(pos);
        pos = align64(pos + t.2.len());
    }
    let end = tl
        .iter()
        .zip(&offs)
        .map(|(t, o)| o + t.2.len())
        .max()
        .unwrap_or(0)
        .max(64 + 16 * n);
    let zlen = ((end + 4095) & !4095).max(4096);
    let mut b = vec![0u8; zlen];
    b[0..8].copy_from_slice(&[0x53, 0x4C, 0x41, 0x42, 3, 1, 0, 0]);
    b[8..12].copy_from_slice(&s.proto.to_le_bytes());
    b[12..16].copy_from_slice(&s.flags.to_le_bytes());
    b[16..24].copy_from_slice(&s.caps.to_le_bytes());
    b[24..28].copy_from_slice(&(zlen as u32).to_le_bytes());
    b[28..32].copy_from_slice(&(s.items.len() as u32).to_le_bytes());
    b[32..34].copy_from_slice(&(n as u16).to_le_bytes());
    b[34..64].copy_from_slice(&s.pad);
    let mut lay = Layout {
        tlv: vec![],
        zone_a_len: zlen as u32,
    };
    for (i, (t, o)) in tl.iter().zip(&offs).enumerate() {
        let d = 64 + 16 * i;
        b[d..d + 2].copy_from_slice(&t.0.to_le_bytes());
        b[d + 2..d + 4].copy_from_slice(&t.1.to_le_bytes());
        b[d + 4..d + 8].copy_from_slice(&(*o as u32).to_le_bytes());
        b[d + 8..d + 12].copy_from_slice(&(t.2.len() as u32).to_le_bytes());
        b[*o..*o + t.2.len()].copy_from_slice(&t.2);
        lay.tlv.push((t.0, *o as u32, t.2.len() as u32));
    }
    b.extend_from_slice(&s.zone_b);
    (b, lay)
}

pub fn set16(b: &mut [u8], off: usize, v: u16) {
    b[off..off + 2].copy_from_slice(&v.to_le_bytes());
}
pub fn set32(b: &mut [u8], off: usize, v: u32) {
    b[off..off + 4].copy_from_slice(&v.to_le_bytes());
}
pub fn set64(b: &mut [u8], off: usize, v: u64) {
    b[off..off + 8].copy_from_slice(&v.to_le_bytes());
}

pub fn check(b: &[u8]) -> Receipt {
    let b2 = b.to_vec();
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(move || verify(&b2[..], &NONCE))
        .unwrap()
        .join()
        .unwrap()
        .unwrap_or_else(|e| panic!("unexpected reject: {e:?}"))
}

pub fn check_in_proc(b: &[u8]) -> Receipt {
    verify(b, &NONCE).unwrap_or_else(|e| panic!("unexpected reject: {e:?}"))
}

pub fn reject(b: &[u8]) -> KErr {
    let b2 = b.to_vec();
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(move || verify(&b2[..], &NONCE))
        .unwrap()
        .join()
        .unwrap()
        .unwrap_err()
}

pub fn assert_err(b: &[u8], code: u16, item: u32, node: u32) {
    let e = reject(b);
    assert_eq!((e.code, e.item, e.node), (code, item, node), "got {e:?}");
}

pub fn assert_err_code(b: &[u8], code: u16) {
    let e = reject(b);
    assert_eq!(e.code, code, "expected {code}, got {e:?}");
}
