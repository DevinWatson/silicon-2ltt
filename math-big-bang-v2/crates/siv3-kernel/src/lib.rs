//! Checker B: independent clean-room Module-A kernel (SLIR-v3 / 2LTT-SILICON-A).
#![no_std]
#![forbid(unsafe_code)]
extern crate alloc;

macro_rules! ret_if {
    ($c:expr, $v:expr) => {
        if $c {
            return $v;
        }
    };
}
macro_rules! bail {
    ($p:pat = $e:expr, $v:expr) => {
        let $p = $e else { return $v };
    };
}
macro_rules! need {
    ($s:ident, $c:expr, $code:expr) => {
        ret_if!($c, Err($s.err($code)))
    };
}
macro_rules! rec_op {
    ($s:ident, $b:block) => {{
        $s.step()?;
        $s.enter()?;
        let r = (|| -> crate::R<_> { $b })();
        $s.leave();
        r
    }};
}

mod ax;
pub mod blake3;
mod conv;
mod infer;
pub mod lvl;
mod nbe;
mod slab;
mod tm;
mod vm;
mod wire;

use alloc::vec::Vec;
pub use slab::{verify, verify_traced};

/// Checker error: numeric code (phase = `code / 100`), item and node index.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Err {
    pub code: u16,
    pub item: u32,
    pub node: u32,
}

impl Err {
    pub fn new(code: u16, item: u32, node: u32) -> Err {
        Err { code, item, node }
    }
    pub fn phase(&self) -> &'static str {
        [
            "", "IO", "HDR", "TLV", "IMPORT", "DAG", "INFER", "CONV", "BUDGET",
        ][self.code as usize / 100]
    }
    /// Process exit code: 1 reject, 2 budget, 3 IO.
    pub fn exit(&self) -> i32 {
        match self.code / 100 {
            1 => 3,
            8 => 2,
            _ => 1,
        }
    }
}

pub type R<T> = Result<T, Err>;

/// Single-pass slab source (each byte is requested at most once).
pub trait SlabRead {
    fn len(&self) -> u64;
    fn read_exact_at(&self, off: u64, buf: &mut [u8]) -> Result<(), ()>;
    fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

impl SlabRead for [u8] {
    fn len(&self) -> u64 {
        <[u8]>::len(self) as u64
    }
    fn read_exact_at(&self, off: u64, buf: &mut [u8]) -> Result<(), ()> {
        let s = self.get(off as usize..off as usize + buf.len()).ok_or(())?;
        buf.copy_from_slice(s);
        Ok(())
    }
}

#[derive(Clone, Debug)]
pub struct ItemInfo {
    pub kind: u8,
    pub cid: [u8; 32],
    pub rank: u32,
    pub node_count: u32,
    pub vm_summary: u64,
}

#[derive(Clone, Debug)]
pub struct Receipt {
    pub rn: [u8; 32],
    pub merkle: [u8; 32],
    pub items: u32,
    pub vm_steps: u64,
    pub info: Vec<ItemInfo>,
}

/// One executed `SilVM-0` instruction, recorded for `siv3 inspect --trace-vm`.
#[derive(Clone, Debug)]
pub struct TraceRow {
    pub node: u32,
    pub pc: u64,
    pub status: u64,
    pub op: u8,
    pub regs: [u64; 16],
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lvl::Lvl;
    use crate::nbe::{Chk, IWv, V, ZERO};
    use crate::wire::{Frame, Node};
    use alloc::rc::Rc;

    #[test]
    fn lvl_merge_and_order() {
        let a = Lvl {
            c: 0,
            t: alloc::vec![(0, 1), (2, 0)],
        };
        let b = Lvl {
            c: 0,
            t: alloc::vec![(1, 2)],
        };
        let exp = Lvl {
            c: 0,
            t: alloc::vec![(0, 1), (1, 2), (2, 0)],
        };
        assert_eq!(a.max(&b), exp);
        assert_eq!(b.max(&a), exp);
    }

    #[test]
    fn tm_head_ops_and_level_expr() {
        assert!(
            tm::compile("[] (pair Nat Nat zero zero)")
                .nodes
                .iter()
                .any(|n| n.op == 8)
        );
        assert!(
            tm::compile("[p s x] (iwrec p s x)")
                .nodes
                .iter()
                .any(|n| n.op == 0x22)
        );
        assert!(
            tm::compile("[] (refls Nat zero)")
                .nodes
                .iter()
                .any(|n| n.op == 0x2C)
        );
        assert!(
            tm::compile("[] (liftintro 0 1 Nat zero)")
                .nodes
                .iter()
                .any(|n| n.op == 0x0C)
        );
        let f = tm::compile("[] (sort F (max 5 (+ u0 2)))");
        assert_eq!(
            f.lvls[0],
            Lvl {
                c: 5,
                t: alloc::vec![(0, 2)]
            }
        );
    }

    #[test]
    fn infer_pi_strict_sort_stage() {
        let mut c = Chk::new();
        let fr = Frame {
            nodes: alloc::vec![Node::new(3, 1, 0, 0, 0, 0), Node::new(4, 0, 0, 0, 0, 0)],
            kids: alloc::vec![0, 0],
            lvls: alloc::vec![Lvl::k(0)],
            mfv: alloc::vec![0, 0],
            ..Frame::default()
        };
        c.frames.push(Rc::new(fr));
        let ty = c
            .infer(&infer::Cx(0, 0, 0, Rc::new(Vec::new())), 4)
            .unwrap();
        assert!(matches!(c.v(ty), Some(V::Sort(1, ref l)) if *l == Lvl::k(1)));
    }

    #[test]
    fn nbe_counters_and_ax_prim() {
        let mut c = Chk::new();
        c.nbe = 1;
        c.step().unwrap();
        assert_eq!(c.nbe, 2);
        c.ar = (1 << 22) - 1;
        assert!(c.mk(V::Sl(Rc::new(alloc::vec![0]))).is_ok());
        assert_eq!(c.ar, (1 << 22) - 1);
        c.ar = 1;
        let _ = c.mk(V::Succ(ZERO)).unwrap();
        assert_eq!(c.ar, 2);
        c.ar = 1;
        let _ = c.cons(0, ZERO).unwrap();
        assert_eq!(c.ar, 2);
        let s = c.nvar(nbe::VMS, 0).unwrap();
        let r = c.prim(0x56, 0, &[s]).unwrap();
        assert!(matches!(c.v(r), Some(V::Neu(_, _))));
    }

    #[test]
    fn conv_neutral_sigs_and_sup() {
        let mut c = Chk::new();
        let x = c.nvar(nbe::WORD, 0).unwrap();
        let s = c.nvar(nbe::SLICE, 1).unwrap();
        let (w1, w2) = (nbe::Val::W(1), nbe::Val::W(2));
        for (op, a, b) in [
            (0x3B, alloc::vec![x, w1, w1], alloc::vec![x, w2, w1]),
            (0x3E, alloc::vec![x, w1], alloc::vec![x, w2]),
            (0x42, alloc::vec![x], alloc::vec![x]),
            (0x4D, alloc::vec![s], alloc::vec![s]),
        ] {
            let v1 = c.alu(op, &a).unwrap();
            let v2 = c.alu(op, &b).unwrap();
            assert!(c.conv(2, nbe::WORD, v1, v1).unwrap());
            if a != b {
                assert!(!c.conv(2, nbe::WORD, v1, v2).unwrap());
            }
        }
        let a_ty = c.tm("[] (lam (_ Unit) Bool)", &[], &[]).unwrap();
        let kf = c
            .tm("[] (lam (_ Unit) (lam (_ Bool) zero))", &[], &[])
            .unwrap();
        let rf = c
            .tm(
                "[] (lam (_ Unit) (lam (_ Bool) (lam (_ Nat) tt)))",
                &[],
                &[],
            )
            .unwrap();
        let hi = c
            .tm("[] (lam (_ Unit) (lam (_ Bool) false))", &[], &[])
            .unwrap();
        let bf = c
            .tm("[] (lam (_ Unit) (lam (_ Bool) Empty))", &[], &[])
            .unwrap();
        let ri = c
            .tm(
                "[] (lam (_ Unit) (lam (_ Bool) (lam (_ Empty) tt)))",
                &[],
                &[],
            )
            .unwrap();
        let iw = c
            .mk(V::Iw(Rc::new(IWv(
                [nbe::UNIT, a_ty, kf, rf, hi, bf, ri, nbe::TT],
                1,
                Lvl::k(0),
                Lvl::k(0),
            ))))
            .unwrap();
        let eq = c.mk(V::Id(true, nbe::UNIT, nbe::TT, nbe::TT)).unwrap();
        let lft = c.mk(V::Lift(Lvl::k(0), Lvl::k(0), eq)).unwrap();
        let rf1 = c.mk(V::Refl(true)).unwrap();
        let li = c.mk(V::Li(rf1)).unwrap();
        let li2 = c.nvar(lft, 5).unwrap();
        let s1 = c.mk(V::Sup(iw, nbe::FALSE, li, li)).unwrap();
        let s2 = c.mk(V::Sup(iw, nbe::TRUE, li, li)).unwrap();
        let s3 = c.mk(V::Sup(iw, nbe::FALSE, li2, li)).unwrap();
        let s4 = c.mk(V::Sup(iw, nbe::FALSE, li, li2)).unwrap();
        assert!(c.conv(0, iw, s1, s1).unwrap());
        assert!(!c.conv(0, iw, s1, s2).unwrap());
        assert!(!c.conv(0, iw, s1, s3).unwrap());
        assert!(!c.conv(0, iw, s1, s4).unwrap());
    }
}
