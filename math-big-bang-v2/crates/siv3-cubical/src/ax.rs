//! The 30 primitive `IdF`/`EqS` laws (`OP_AX_*`, 2LTT-SILICON-A section 8.5) as typed templates.
use crate::R;
use crate::nbe::*;

const BS: &str =
    "(pi (x Word64) (pi (_ (idf Bool (#49 x 0) false)) (pi (_ (app P (#44 x 1))) (app P x))))";
const NZ: &str = "(idf Bool (#49 g 0) false)";
const NS: &str = "(pi (k Nat) (pi (_ (app P k)) (app P (succ k))))";
macro_rules! hl {
    ($l:literal, $h:literal) => {
        concat!(
            "(#46 (#43 (#",
            $h,
            " (#44 a 1) b) 1) (#44 (#",
            $l,
            " (#44 a 1) b) 63))"
        )
    };
}
macro_rules! sh {
    ($l:literal) => {
        concat!("(#43 (#", $l, " (#44 a 1) b) 1)")
    };
}

pub const BINSTEP: &str = concat!(
    "[P] ",
    "(pi (x Word64) (pi (_ (idf Bool (#49 x 0) false)) (pi (_ (app P (#44 x 1))) (app P x))))"
);
type Row = (u8, &'static str, &'static [&'static str], &'static str);
const BIT: &[&str] = &["W", "W", "W"];
const SSM: &[&str] = &["S", "S", "M", "W", NZ];

#[rustfmt::skip]
const AX: [Row; 30] = [
    (0x53, "P base step g nz", &["(pi (_ Word64) (sort F 0))", "(app P 0)", BS, "W", NZ], "(idf (app P g) (#4C P base step g) (app step g nz (#4C P base step (#44 g 1))))"),
    (0x54, "P base step g nz", &["(pi (_ Word64) (sort S 0))", "(app P 0)", BS, "W", NZ], "(eqs (app P g) (#4C P base step g) (app step g nz (#4C P base step (#44 g 1))))"),
    (0x55, "prog inp st g nz", SSM, "(app (lam (s2 VMState) (idf VMState (#52 prog inp st g) (boolrec (lam (_ Bool) VMState) s2 (#51 prog inp s2) (#4B g 0)))) (#52 prog inp (#52 prog inp st (#44 g 1)) (#44 g 1)))"),
    (0x56, "s", &["M"], "(idf VMState (#35 (#36 s) (#37 s) (reg 0 s) (reg 1 s) (reg 2 s) (reg 3 s) (reg 4 s) (reg 5 s) (reg 6 s) (reg 7 s) (reg 8 s) (reg 9 s) (reg 10 s) (reg 11 s) (reg 12 s) (reg 13 s) (reg 14 s) (reg 15 s) (#39 s)) s)"),
    (0x57, "a b h", &["W", "W", "(pi (k Word64) (pi (_ (idf Bool (#4A k 64) true)) (idf Bool (#4B a k) (#4B b k))))"], "(idf Word64 a b)"),
    (0x58, "s i v", &["S", "W", "W"], "(idf Word64 (#4D (#4F s i v)) (#4D s))"),
    (0x59, "s i v h", &["S", "W", "W", "(idf Bool (#4A i (#4D s)) true)"], "(idf Word64 (#4E (#4F s i v) i) v)"),
    (0x5A, "s i j v h", &["S", "W", "W", "W", "(idf Bool (#49 i j) false)"], "(idf Word64 (#4E (#4F s i v) j) (#4E s j))"),
    (0x5B, "s i h", &["S", "W", "(idf Bool (#4A i (#4D s)) false)"], "(idf Word64 (#4E s i) 0)"),
    (0x5C, "s i v h", &["S", "W", "W", "(idf Bool (#4A i (#4D s)) false)"], "(idf WordSlice (#4F s i v) s)"),
    (0x5D, "n", &["W"], "(idf Word64 (#4D (#50 n)) (boolrec (lam (_ Bool) Word64) 2097152 n (#4A n 2097152)))"),
    (0x5E, "n i", &["W", "W"], "(idf Word64 (#4E (#50 n) i) 0)"),
    (0x5F, "a b k", BIT, "(idf Bool (#4B (#45 a b) k) (boolrec (lam (_ Bool) Bool) false (#4B b k) (#4B a k)))"),
    (0x60, "a b k", BIT, "(idf Bool (#4B (#46 a b) k) (boolrec (lam (_ Bool) Bool) (#4B b k) true (#4B a k)))"),
    (0x61, "a b k", BIT, "(idf Bool (#4B (#47 a b) k) (boolrec (lam (_ Bool) Bool) (#4B b k) (boolrec (lam (_ Bool) Bool) true false (#4B b k)) (#4B a k)))"),
    (0x62, "a b k", BIT, "(idf Bool (#4B (#43 a b) k) (boolrec (lam (_ Bool) Bool) false (boolrec (lam (_ Bool) Bool) (#4B a (#3C k b 0)) false (#4A k b)) (#4A k 64)))"),
    (0x63, "a b k", BIT, "(idf Bool (#4B (#44 a b) k) (boolrec (lam (_ Bool) Bool) false (boolrec (lam (_ Bool) Bool) false (#4B a (#3A k b 0)) (#4A b 64)) (#4A k 64)))"),
    (0x64, "a b c", BIT, "(idf Word64 (#48 a b c) (boolrec (lam (_ Bool) Word64) b c (#49 a 0)))"),
    (0x65, "a", &["W"], "(idf Bool (#49 a a) true)"),
    (0x66, "a b h", &["W", "W", "(idf Bool (#49 a b) true)"], "(idf Word64 a b)"),
    (0x67, "a b", &["W", "W"], "(idf Bool (#4A a b) (boolrec (lam (_ Bool) Bool) (boolrec (lam (_ Bool) Bool) false (boolrec (lam (_ Bool) Bool) (#4B b 0) false (#4B a 0)) (#49 (#44 a 1) (#44 b 1))) true (#4A (#44 a 1) (#44 b 1))))"),
    (0x68, "a", &["W"], "(idf Word64 (#42 a) (boolrec (lam (_ Bool) Word64) (#3C (#42 (#44 a 1)) 1 0) 64 (#49 a 0)))"),
    (0x69, "a b c", BIT, "(idf Word64 (#3A a b c) (#46 (#43 (#3A (#44 a 1) (#44 b 1) (#46 (#45 (#45 a 1) (#45 b 1)) (#45 (#45 c 1) (#47 (#45 a 1) (#45 b 1))))) 1) (#47 (#47 (#45 a 1) (#45 b 1)) (#45 c 1))))"),
    (0x6A, "a b c", BIT, "(idf Word64 (#3B a b c) (#44 (#3A (#44 a 1) (#44 b 1) (#46 (#45 (#45 a 1) (#45 b 1)) (#45 (#45 c 1) (#47 (#45 a 1) (#45 b 1))))) 63))"),
    (0x6B, "a b c", BIT, "(idf Word64 (#3C a b c) (#3A a (#47 b 18446744073709551615) (#47 (#45 c 1) 1)))"),
    (0x6C, "a b c", BIT, "(idf Word64 (#3D a b c) (#47 (#3B a (#47 b 18446744073709551615) (#47 (#45 c 1) 1)) 1))"),
    (0x6D, "a b", &["W", "W"], concat!("(idf Word64 (#3E a b) (boolrec (lam (_ Bool) Word64) (#3A ", sh!("3E"), " (#48 (#45 a 1) b 0) 0) 0 (#49 a 0)))")),
    (0x6E, "a b", &["W", "W"], concat!("(idf Word64 (#3F a b) (boolrec (lam (_ Bool) Word64) (#3A ", hl!("3E", "3F"), " (#3B ", sh!("3E"), " (#48 (#45 a 1) b 0) 0) 0) 0 (#49 a 0)))")),
    (0x6F, "a b", &["W", "W"], concat!("(idf Word64 (#40 a b) (boolrec (lam (_ Bool) Word64) (#47 ", sh!("40"), " (#48 (#45 a 1) b 0)) 0 (#49 a 0)))")),
    (0x70, "a b", &["W", "W"], concat!("(idf Word64 (#41 a b) (boolrec (lam (_ Bool) Word64) ", hl!("40", "41"), " 0 (#49 a 0)))")),
];

#[rustfmt::skip]
const NT: [(u8, &str, &[&str]); 13] = [
    (9, "p", &["H"]),
    (10, "p", &["H"]),
    (0x0D, "e", &["H"]),
    (0x12, "P e", &["(pi (_ Empty) (sort S 0))", "H"]),
    (0x18, "P f t b", &["(pi (_ Bool) (sort S 0))", "(app P false)", "(app P true)", "H"]),
    (0x1C, "P z s n", &["(pi (_ Nat) (sort S 0))", "(app P zero)", NS, "H"]),
    (0x22, "I A kf rf hi B ri P st w", &[crate::tm::PTY_B, crate::tm::STEP_B, "H"]),
    (0x2A, "A a P d y p", &["-", "-", "(pi (y A) (pi (_ (idf A a y)) (sort S 0)))", "(app (app P a) (#29 A a))", "-", "H"]),
    (0x2D, "A a P d y p", &["-", "-", "(pi (y A) (pi (_ (eqs A a y)) (sort S 0)))", "(app (app P a) (refls A a))", "-", "H"]),
    (0x2E, "A a P d e", &["-", "-", "(pi (_ (eqs A a a)) (sort S 0))", "(app P (refls A a))", "H"]),
    (0x4C, "P base step g", &["(pi (_ Word64) (sort S 0))", "(app P 0)", BS, "H"]),
    (0xF0, "I A kf rf hi B ri W P st r n c", &["(sort S 0)", crate::tm::PTY_B, crate::tm::STEP_B, "(pi (_ Nat) I)", "H", crate::tm::CF_RN_B]),
    (0xF1, "I A kf rf hi B ri W P st i a h c", &["(sort S 0)", crate::tm::PTY_B, crate::tm::STEP_B, "I", "(app A i)", "H", crate::tm::CI_IA_B]),
];

/// Argument names and type templates of a neutral head with typed arguments (`None`: ALU-like).
pub fn rows(op: u8) -> Option<(&'static str, &'static [&'static str])> {
    if let Some(r) = AX.iter().find(|r| r.0 == op) {
        return Some((r.1, r.2));
    }
    NT.iter().find(|r| r.0 == op).map(|n| (n.1, n.2))
}

pub fn ax_arity(op: u8) -> usize {
    rows(op).map_or(0, |r| r.1.len())
}

impl Chk {
    pub fn ax_ty(&mut self, op: u8, vals: &[Val]) -> R<Val> {
        let r = AX.iter().find(|r| r.0 == op).unwrap_or(&AX[0]);
        self.tm(&alloc::format!("[{}] {}", r.1, r.3), vals, &[])
    }
}
