//! Tiny s-expression template compiler used to instantiate the frozen dependent types of the
//! `IW`, recursor and axiom rules by evaluation (never trusted input).
use crate::lvl::Lvl;
use crate::wire::{Frame, Node};
use alloc::string::String;
use alloc::vec::Vec;

struct P<'a>(&'a [u8], usize, Vec<&'a str>, Frame);

const PRIMS: &str = "Empty Unit tt Bool false true Nat zero Word64 WordSlice VMState";
fn head_op(h: &str) -> u8 {
    match h {
        "fst" => 9,
        "snd" => 10,
        "pair" => 8,
        "succ" => 0x1B,
        "natrec" => 0x1C,
        "boolrec" => 0x18,
        "sup" => 0x21,
        "iwrec" => 0x22,
        "idf" => 0x28,
        "eqs" => 0x2B,
        "refls" => 0x2C,
        "sort" => 3,
        "iw" => 0x20,
        "reg" => 0x38,
        "lift" => 0x0B,
        "liftintro" => 0x0C,
        _ => h
            .strip_prefix('#')
            .and_then(|x| u8::from_str_radix(x, 16).ok())
            .unwrap_or(0),
    }
}
fn nu<T: core::str::FromStr + Default>(s: &str) -> T {
    s.parse().unwrap_or_default()
}

impl<'a> P<'a> {
    fn peek(&mut self) -> u8 {
        while self.0.get(self.1) == Some(&b' ') {
            self.1 += 1;
        }
        self.0.get(self.1).copied().unwrap_or(b')')
    }
    fn eat(&mut self, c: u8) {
        self.1 += (self.peek() == c) as usize;
    }
    fn tok(&mut self) -> &'a str {
        self.peek();
        let st = self.1;
        while self.0.get(self.1).is_some_and(|c| !b" ()]".contains(c)) {
            self.1 += 1;
        }
        core::str::from_utf8(&self.0[st..self.1]).unwrap_or("")
    }
    fn mk(&mut self, op: u8, p: u32, kids: &[u32], lv: &[Lvl], w: u64) -> u32 {
        let (ks, ls) = (self.3.kids.len() as u32, self.3.lvls.len() as u32);
        self.3.kids.extend_from_slice(kids);
        self.3.lvls.extend_from_slice(lv);
        self.3.nodes.push(Node::new(op, p, 0, ks, ls, w));
        (self.3.nodes.len() as u32 - 1) << 2
    }
    fn level(&mut self) -> Lvl {
        if self.peek() == b'(' {
            self.1 += 1;
            let (h, a) = (self.tok(), self.level());
            let r = if h == "max" {
                a.max(&self.level())
            } else {
                a.add(nu(self.tok())).unwrap_or_default()
            };
            self.eat(b')');
            return r;
        }
        let t = self.tok();
        t.strip_prefix('u')
            .map_or_else(|| Lvl::k(nu(t)), |n| Lvl::param(nu(n)))
    }
    fn term(&mut self) -> u32 {
        if self.peek() != b'(' {
            let t = self.tok();
            if let Some(i) = PRIMS.split(' ').position(|x| x == t) {
                return ((i as u32 + 1) << 2) | 3;
            }
            if t.as_bytes()[0].is_ascii_digit() {
                return self.mk(0x31, 0, &[], &[], nu(t));
            }
            let pos = self.2.iter().rposition(|x| *x == t).unwrap_or(0);
            return ((256 + (self.2.len() - 1 - pos) as u32) << 2) | 3;
        }
        self.1 += 1;
        let h = self.tok();
        let r = match h {
            "pi" | "lam" | "sigma" => {
                self.eat(b'(');
                let (name, d) = (self.tok(), self.term());
                self.eat(b')');
                self.2.push(name);
                let b = self.term();
                self.2.pop();
                let op = if h == "pi" {
                    4
                } else if h == "lam" {
                    5
                } else {
                    7
                };
                self.mk(op, 0, &[d, b], &[], 0)
            }
            "app" => {
                let mut f = self.term();
                while self.peek() != b')' {
                    let a = self.term();
                    f = self.mk(6, 0, &[f, a], &[], 0);
                }
                f
            }
            _ => {
                let op = head_op(h);
                let p = if h == "reg" {
                    nu(self.tok())
                } else if h == "sort" || h == "iw" {
                    (self.tok() == "S") as u32
                } else {
                    0
                };
                let lv = if h == "sort" {
                    alloc::vec![self.level()]
                } else if h.starts_with("lift") {
                    alloc::vec![self.level(), self.level()]
                } else {
                    Vec::new()
                };
                let mut k = Vec::new();
                while self.peek() != b')' {
                    k.push(self.term());
                }
                self.mk(op, p, &k, &lv, 0)
            }
        };
        self.eat(b')');
        r
    }
}

/// Compile `"[names] term"` into a frame whose `tr` is the root reference.
pub fn compile(src: &str) -> Frame {
    let mut p = P(src.as_bytes(), 0, Vec::new(), Frame::default());
    p.eat(b'[');
    while p.peek() != b']' {
        let t = p.tok();
        p.2.push(t);
    }
    p.eat(b']');
    p.3.tr = p.term();
    p.3
}

/// Replace the stage and `IW` macros of a template.
pub fn sub(src: &str, s: u8) -> String {
    let (st, un) = if s == 0 {
        ("F", "Unit")
    } else {
        ("S", "(eqs Unit tt tt)")
    };
    let w = alloc::format!("iw {st} I A kf rf hi B ri");
    let u = |k: &str| alloc::format!("(lift 0 u{k} {un})");
    src.replace("{W}", &w)
        .replace("{s}", st)
        .replace("{U0}", &u("0"))
        .replace("{U1}", &u("1"))
        .replace("{U2}", &u("2"))
}

pub(crate) const PTY_B: &str = "(pi (i I) (pi (_ ({W} i)) (sort S 0)))";
pub(crate) const CF_RN_B: &str = "(natrec (lam (_ Nat) (sort {s} u0)) {U0} (lam (m Nat) (lam (acc (sort {s} u0)) (sigma (_ ({W} (app r m))) acc))) n)";
pub(crate) const CI_IA_B: &str = "(boolrec (lam (_ Bool) (sort {s} u0)) {U0} (pi (b (app B i a)) ({W} (app ri i a b))) (app hi i a))";
pub(crate) const STEP_B: &str = "(pi (i I) (pi (a (app A i)) (pi (cf (natrec (lam (_ Nat) (sort {s} u0)) {U0} (lam (m Nat) (lam (acc (sort {s} u0)) (sigma (_ ({W} (app (app rf i a) m))) acc))) (app kf i a))) (pi (ci (boolrec (lam (_ Bool) (sort {s} u0)) {U0} (pi (b (app B i a)) ({W} (app ri i a b))) (app hi i a))) (pi (_ (app (natrec (lam (m Nat) (pi (_ (natrec (lam (_ Nat) (sort {s} u0)) {U0} (lam (m Nat) (lam (acc (sort {s} u0)) (sigma (_ ({W} (app (app rf i a) m))) acc))) m)) (sort {s} u1))) (lam (_ {U0}) {U1}) (lam (m Nat) (lam (ih (pi (_ (natrec (lam (_ Nat) (sort {s} u0)) {U0} (lam (m Nat) (lam (acc (sort {s} u0)) (sigma (_ ({W} (app (app rf i a) m))) acc))) m)) (sort {s} u1))) (lam (c (natrec (lam (_ Nat) (sort {s} u0)) {U0} (lam (m Nat) (lam (acc (sort {s} u0)) (sigma (_ ({W} (app (app rf i a) m))) acc))) (succ m))) (sigma (_ (app P (app (app rf i a) m) (fst c))) (app ih (snd c)))))) (app kf i a)) cf)) (pi (_ (app (boolrec (lam (b0 Bool) (pi (_ (boolrec (lam (_ Bool) (sort {s} u0)) {U0} (pi (b (app B i a)) ({W} (app ri i a b))) b0)) (sort {s} u2))) (lam (_ {U0}) {U2}) (lam (f (pi (b (app B i a)) ({W} (app ri i a b)))) (pi (b (app B i a)) (app P (app ri i a b) (app f b)))) (app hi i a)) ci)) (app P i (sup ({W} i) a cf ci))))))))";
pub const CHIH: &str = "[I A kf rf hi B ri P r n c] (app (natrec (lam (m Nat) (pi (_ (natrec (lam (_ Nat) (sort {s} u0)) {U0} (lam (m Nat) (lam (acc (sort {s} u0)) (sigma (_ ({W} (app r m))) acc))) m)) (sort {s} u1))) (lam (_ {U0}) {U1}) (lam (m Nat) (lam (ih (pi (_ (natrec (lam (_ Nat) (sort {s} u0)) {U0} (lam (m Nat) (lam (acc (sort {s} u0)) (sigma (_ ({W} (app r m))) acc))) m)) (sort {s} u1))) (lam (c (natrec (lam (_ Nat) (sort {s} u0)) {U0} (lam (m Nat) (lam (acc (sort {s} u0)) (sigma (_ ({W} (app r m))) acc))) (succ m))) (sigma (_ (app P (app r m) (fst c))) (app ih (snd c)))))) n) c)";
pub const IHI: &str = "[I A kf rf hi B ri P i a c] (app (boolrec (lam (b0 Bool) (pi (_ (boolrec (lam (_ Bool) (sort {s} u0)) {U0} (pi (b (app B i a)) ({W} (app ri i a b))) b0)) (sort {s} u2))) (lam (_ {U0}) {U2}) (lam (f (pi (b (app B i a)) ({W} (app ri i a b)))) (pi (b (app B i a)) (app P (app ri i a b) (app f b)))) (app hi i a)) c)";
pub const CF_IA: &str = "[I A kf rf hi B ri i a] (natrec (lam (_ Nat) (sort {s} u0)) {U0} (lam (m Nat) (lam (acc (sort {s} u0)) (sigma (_ ({W} (app (app rf i a) m))) acc))) (app kf i a))";
pub const CI_IA: &str = "[I A kf rf hi B ri i a] (boolrec (lam (_ Bool) (sort {s} u0)) {U0} (pi (b (app B i a)) ({W} (app ri i a b))) (app hi i a))";
pub const STEP: &str = "[I A kf rf hi B ri P] (pi (i I) (pi (a (app A i)) (pi (cf (natrec (lam (_ Nat) (sort {s} u0)) {U0} (lam (m Nat) (lam (acc (sort {s} u0)) (sigma (_ ({W} (app (app rf i a) m))) acc))) (app kf i a))) (pi (ci (boolrec (lam (_ Bool) (sort {s} u0)) {U0} (pi (b (app B i a)) ({W} (app ri i a b))) (app hi i a))) (pi (_ (app (natrec (lam (m Nat) (pi (_ (natrec (lam (_ Nat) (sort {s} u0)) {U0} (lam (m Nat) (lam (acc (sort {s} u0)) (sigma (_ ({W} (app (app rf i a) m))) acc))) m)) (sort {s} u1))) (lam (_ {U0}) {U1}) (lam (m Nat) (lam (ih (pi (_ (natrec (lam (_ Nat) (sort {s} u0)) {U0} (lam (m Nat) (lam (acc (sort {s} u0)) (sigma (_ ({W} (app (app rf i a) m))) acc))) m)) (sort {s} u1))) (lam (c (natrec (lam (_ Nat) (sort {s} u0)) {U0} (lam (m Nat) (lam (acc (sort {s} u0)) (sigma (_ ({W} (app (app rf i a) m))) acc))) (succ m))) (sigma (_ (app P (app (app rf i a) m) (fst c))) (app ih (snd c)))))) (app kf i a)) cf)) (pi (_ (app (boolrec (lam (b0 Bool) (pi (_ (boolrec (lam (_ Bool) (sort {s} u0)) {U0} (pi (b (app B i a)) ({W} (app ri i a b))) b0)) (sort {s} u2))) (lam (_ {U0}) {U2}) (lam (f (pi (b (app B i a)) ({W} (app ri i a b)))) (pi (b (app B i a)) (app P (app ri i a b) (app f b)))) (app hi i a)) ci)) (app P i (sup ({W} i) a cf ci))))))))";
