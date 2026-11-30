//! Type-directed `conv` and `conv_neutral` (2LTT-SILICON-A section 9).
use crate::R;
use crate::ax::rows;
use crate::nbe::*;
use crate::tm;
use alloc::format;
use alloc::vec::Vec;

pub fn sig(op: u8) -> &'static str {
    match op {
        0x3A..=0x3D | 0x48 => "WWW",
        0x3E..=0x41 | 0x43..=0x47 | 0x49..=0x4B => "WW",
        0x42 | 0x50 => "W",
        0x4D => "S",
        0x4E => "SW",
        0x4F => "SWW",
        0x36..=0x39 => "M",
        0x51 => "SSM",
        0x52 => "SSMW",
        _ => "WWWWWWWWWWWWWWWWWWS",
    }
}

pub fn sty(c: char) -> Val {
    [VMS, WORD, SLICE][[(c == 'W') as usize, 2][(c == 'S') as usize]]
}

pub const NATSTEP: &str = "[P] (pi (k Nat) (pi (_ (app P k)) (app P (succ k))))";
pub const IWT: [&str; 7] = [
    "",
    "[I] (pi (_ I) (sort S 0))",
    "[I A] (pi (i I) (pi (_ (app A i)) Nat))",
    "[I A] (pi (i I) (pi (_ (app A i)) (pi (_ Nat) I)))",
    "[I A] (pi (i I) (pi (_ (app A i)) Bool))",
    "[I A] (pi (i I) (pi (_ (app A i)) (sort S 0)))",
    "[I A B] (pi (i I) (pi (a (app A i)) (pi (_ (app B i a)) I)))",
];

impl Chk {
    pub fn iw_ty(&mut self, k: usize, p: &[Val; 8]) -> R<Val> {
        match k {
            0 => Ok(self.s0),
            7 => Ok(p[0]),
            1 => self.tm(IWT[1], &[p[0]], &[]),
            2..=5 => self.tm(IWT[k], &[p[0], p[1]], &[]),
            _ => self.tm(IWT[6], &[p[0], p[1], p[5]], &[]),
        }
    }
    pub fn conv(&mut self, l: u32, ty: Val, a: Val, b: Val) -> R<bool> {
        rec_op!(self, {
            let wt = self.whnf(ty)?;
            ret_if!(wt == UNIT, Ok(true));
            match self.v(wt) {
                Some(V::Pi(d, c)) => {
                    let x = self.nvar(d, l)?;
                    let (t, fa, fb) =
                        (self.apply_clo(&c, x)?, self.apply(a, x)?, self.apply(b, x)?);
                    return self.conv(l + 1, t, fa, fb);
                }
                Some(V::Sigma(d, c)) => {
                    let (f1, f2) = (self.proj(9, a)?, self.proj(9, b)?);
                    ret_if!(!self.conv(l, d, f1, f2)?, Ok(false));
                    let (t, s1, s2) = (
                        self.apply_clo(&c, f1)?,
                        self.proj(10, a)?,
                        self.proj(10, b)?,
                    );
                    return self.conv(l, t, s1, s2);
                }
                Some(V::Lift(_, _, t)) => {
                    let (x, y) = (self.proj(0x0D, a)?, self.proj(0x0D, b)?);
                    return self.conv(l, t, x, y);
                }
                _ => {}
            }
            match (self.v(a), self.v(b)) {
                (Some(V::Def(i1, l1, s1)), Some(V::Def(i2, l2, s2))) => {
                    let eq = i1 == i2 && s1.len() == s2.len() && l1 == l2;
                    ret_if!(eq && self.def_eq(l, i1, &l1, &s1, &s2)?, Ok(true));
                    let (ua, ub) = (
                        if i1 >= i2 { self.unfold(a)? } else { a },
                        if i2 >= i1 { self.unfold(b)? } else { b },
                    );
                    self.conv(l, ty, ua, ub)
                }
                (Some(V::Def(..)), _) | (_, Some(V::Def(..))) => {
                    let (ua, ub) = (self.unfold(a)?, self.unfold(b)?);
                    self.conv(l, ty, ua, ub)
                }
                _ => self.conv_s(l, wt, a, b),
            }
        })
    }
    fn def_eq(&mut self, l: u32, i: u32, lv: &Lv, s1: &[Val], s2: &[Val]) -> R<bool> {
        let mut cur = self.eval(i, self.imps[i as usize].3, 0, lv)?;
        for j in 0..s1.len() {
            let Some(V::Pi(d, c)) = self.whnf_v(cur)? else {
                return Ok(false);
            };
            ret_if!(!self.conv(l, d, s1[j], s2[j])?, Ok(false));
            cur = self.apply_clo(&c, s1[j])?;
        }
        Ok(true)
    }
    fn conv_s(&mut self, l: u32, wt: Val, a: Val, b: Val) -> R<bool> {
        bail!((Val::B(_), Val::B(_)) = (a, b), Ok(a == b));
        let s0 = self.s0;
        match (self.v(a), self.v(b)) {
            (Some(V::Sort(s1, u1)), Some(V::Sort(s2, u2))) => Ok(s1 == s2 && u1 == u2),
            (Some(V::Pi(d1, c1)), Some(V::Pi(d2, c2)))
            | (Some(V::Sigma(d1, c1)), Some(V::Sigma(d2, c2))) => {
                ret_if!(!self.conv(l, s0, d1, d2)?, Ok(false));
                let x = self.nvar(d1, l)?;
                let (r1, r2) = (self.apply_clo(&c1, x)?, self.apply_clo(&c2, x)?);
                self.conv(l + 1, s0, r1, r2)
            }
            (Some(V::Lift(u1, v1, a1)), Some(V::Lift(u2, v2, a2))) => {
                ret_if!(u1 != u2 || u1.max(&v1) != u2.max(&v2), Ok(false));
                let t = self.mk(V::Sort(1, u1))?;
                self.conv(l, t, a1, a2)
            }
            (Some(V::Succ(x)), Some(V::Succ(y))) => self.conv(l, NAT, x, y),
            (Some(V::Iw(m1)), Some(V::Iw(m2))) => {
                ret_if!(m1.1 != m2.1, Ok(false));
                for k in 0..8 {
                    let t = self.iw_ty(k, &m1.0)?;
                    ret_if!(!self.conv(l, t, m1.0[k], m2.0[k])?, Ok(false));
                }
                Ok(true)
            }
            (Some(V::Sup(_, a1, f1, i1)), Some(V::Sup(_, a2, f2, i2))) => {
                bail!(Some(V::Iw(m)) = self.v(wt), Ok(false));
                let (at, tf, ti) = (
                    self.apply(m.0[1], m.0[7])?,
                    self.iw_tm(&m, tm::CF_IA, &[m.0[7], a1], &[m.2.clone()])?,
                    self.iw_tm(&m, tm::CI_IA, &[m.0[7], a1], &[m.2.clone()])?,
                );
                Ok(self.conv(l, at, a1, a2)?
                    && self.conv(l, tf, f1, f2)?
                    && self.conv(l, ti, i1, i2)?)
            }
            (Some(V::Id(s1, t1, a1, b1)), Some(V::Id(s2, t2, a2, b2))) => {
                let u = if s1 { s0 } else { self.f0 };
                Ok(s1 == s2
                    && self.conv(l, u, t1, t2)?
                    && self.conv(l, t1, a1, a2)?
                    && self.conv(l, t1, b1, b2)?)
            }
            (Some(V::Refl(s1)), Some(V::Refl(s2))) => Ok(s1 == s2),
            (Some(V::Sl(x)), Some(V::Sl(y))) => Ok(x == y),
            (Some(V::Mk(x)), Some(V::Mk(y))) => {
                for k in 0..19 {
                    ret_if!(
                        !self.conv(l, if k == 18 { SLICE } else { WORD }, x[k], y[k])?,
                        Ok(false)
                    );
                }
                Ok(true)
            }
            (Some(V::Neu(..)), Some(V::Neu(..))) => self.conv_ne(l, a, b),
            _ => Ok(false),
        }
    }
    /// Type of argument `j` of neutral `op` (template row from the type tables).
    pub fn arg_ty(
        &mut self,
        op: u8,
        j: usize,
        pre: &[Val],
        vals: &[Val],
        ls: &[crate::lvl::Lvl],
        s: u8,
    ) -> R<Val> {
        let (nm, tys) = rows(op).unwrap_or(("", &[]));
        let t = match tys.get(j).copied() {
            Some("W") | None => return Ok(WORD),
            Some("S") => return Ok(SLICE),
            Some("M") => return Ok(VMS),
            Some(t) => t,
        };
        let names: Vec<&str> = nm.split(' ').take(pre.len() + j).collect();
        self.tm(
            &tm::sub(&format!("[{}] {t}", names.join(" ")), s),
            &[pre, &vals[..j]].concat(),
            ls,
        )
    }
    fn conv_ne(&mut self, l: u32, a: Val, b: Val) -> R<bool> {
        rec_op!(self, {
            let (Some(V::Neu(_, na)), Some(V::Neu(_, nb))) = (self.v(a), self.v(b)) else {
                return Ok(false);
            };
            let (Some(V::Ne(x)), Some(V::Ne(y))) = (self.v(na), self.v(nb)) else {
                return Ok(false);
            };
            ret_if!(
                x.0 != y.0 || x.1 != y.1 || x.2 != y.2 || x.3.len() != y.3.len(),
                Ok(false)
            );
            let (p, q, op) = (&x.3, &y.3, x.0);
            if op == 6 {
                bail!(Some(V::Neu(ft, _)) = self.v(p[0]), Ok(false));
                bail!(Some(V::Pi(d, _)) = self.whnf_v(ft)?, Ok(false));
                return Ok(self.conv_ne(l, p[0], q[0])? && self.conv(l, d, p[1], q[1])?);
            }
            ret_if!(matches!(op, 1 | 2), Ok(true));
            let Some((nm, tys)) = rows(op) else {
                for (j, c) in sig(op).chars().enumerate().take(p.len()) {
                    ret_if!(!self.conv(l, sty(c), p[j], q[j])?, Ok(false));
                }
                return Ok(true);
            };
            let iw = match op {
                0x22 => match self.v(p[2]) {
                    Some(V::Neu(wt, _)) => self.whnf_v(wt)?,
                    _ => None,
                },
                0xF0 | 0xF1 => self.v(p[0]),
                _ => None,
            };
            let (mut pre, mut ls, mut s) = (Vec::new(), Vec::new(), 0);
            if let Some(V::Iw(m)) = iw {
                let w = x.2[0].clone();
                (pre, ls, s) = (
                    m.0[..7].to_vec(),
                    alloc::vec![m.2.clone(), w.clone(), m.3.max(&w)],
                    m.1,
                );
            } else if nm.starts_with("I ") {
                return Ok(false);
            }
            for h in [true, false] {
                for j in 0..p.len() {
                    let t = tys.get(j).copied().unwrap_or("W");
                    if (t == "H") != h || t == "-" {
                        continue;
                    }
                    let ok = if h {
                        self.conv_ne(l, p[j], q[j])?
                    } else {
                        let ty = self.arg_ty(op, j, &pre, p, &ls, s)?;
                        self.conv(l, ty, p[j], q[j])?
                    };
                    ret_if!(!ok, Ok(false));
                }
            }
            if (0x53..=0x70).contains(&op) {
                self.ax_ty(op, p)?;
            }
            Ok(true)
        })
    }
}
