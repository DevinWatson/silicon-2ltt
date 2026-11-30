//! `infer` (2LTT-SILICON-A sections 4-8) producing semantic types.
use crate::R;
use crate::ax::{BINSTEP, ax_arity};
use crate::conv::{IWT, NATSTEP, sig, sty};
use crate::lvl::Lvl;
use crate::nbe::*;
use crate::tm;
use crate::wire::{Frame, Node, arity, prim_op};
use alloc::rc::Rc;
use alloc::vec::Vec;

pub struct Cx(pub u32, pub u32, pub u32, pub Lv);

impl Chk {
    pub fn infer(&mut self, cx: &Cx, raw: u32) -> R<Val> {
        self.step()?;
        self.enter()?;
        let (v, fr, prev) = (raw >> 2, self.frame(cx.0), self.cur.1);
        let r = match raw & 3 {
            1 => self.eval(v, self.imps[v as usize].3, 0, &Rc::new(Vec::new())),
            0 => {
                self.cur.1 = v;
                let n = &fr.nodes[v as usize];
                if fr.mfv[v as usize] != 0 {
                    self.infer_n(cx, &fr, n, v)
                } else if let Some(&t) = self.memo.get(&(cx.0, v)) {
                    Ok(t)
                } else {
                    let t = self.infer_n(&Cx(cx.0, 0, 0, cx.3.clone()), &fr, n, v)?;
                    self.memo.insert((cx.0, v), t);
                    Ok(t)
                }
            }
            _ if v >= 256 => {
                need!(self, v - 256 >= self.elen(cx.1), 610);
                Ok(self.lookup(cx.1, v - 256))
            }
            _ => self.infer_prim(prim_op(v)),
        };
        self.leave();
        if r.is_ok() {
            self.cur.1 = prev;
        }
        r
    }
    fn infer_prim(&mut self, op: u8) -> R<Val> {
        Ok(match op {
            0x14 => UNIT,
            0x16 | 0x17 => BOOL,
            0x1A => NAT,
            0x31 => WORD,
            0x33 => SLICE,
            _ => self.mk(V::Sort(0, Lvl::k(0)))?,
        })
    }
    pub fn sort_of(&mut self, t: Val, code: u16) -> R<(u8, Lvl)> {
        match self.whnf_v(t)? {
            Some(V::Sort(s, u)) => Ok((s, u)),
            _ => Err(self.err(code)),
        }
    }
    pub fn check_le(&mut self, l: u32, t1: Val, t2: Val) -> R<()> {
        let (w1, w2) = (self.whnf(t1)?, self.whnf(t2)?);
        match (self.vr(w1), self.vr(w2)) {
            (Some(V::Sort(0, u)), Some(V::Sort(1, v))) => Ok(need!(self, u != v, 701)),
            (Some(V::Sort(1, _)), Some(V::Sort(0, _))) => Err(self.err(607)),
            _ => Ok(need!(self, !self.conv(l, self.s0, w1, w2)?, 701)),
        }
    }
    fn bind(&mut self, cx: &Cx, d: Val) -> R<Cx> {
        let x = self.nvar(d, self.elen(cx.1))?;
        Ok(Cx(
            cx.0,
            self.cons(cx.1, d)?,
            self.cons(cx.2, x)?,
            cx.3.clone(),
        ))
    }
    fn as_pi(&mut self, t: Val, code: u16) -> R<(Val, Clo)> {
        bail!(Some(V::Pi(d, c)) = self.whnf_v(t)?, Err(self.err(code)));
        Ok((d, c))
    }
    fn pidc(&mut self, t: Val, l: u32, dom: Option<Val>, code: u16) -> R<(Val, Val)> {
        let (d, c) = self.as_pi(t, code)?;
        if let Some(e) = dom {
            need!(self, !self.conv(l, self.s0, d, e)?, 701);
        }
        let x = self.nvar(d, l)?;
        let r = self.apply_clo(&c, x)?;
        Ok((x, self.whnf(r)?))
    }
    fn motive(&mut self, cx: &Cx, raw: u32, dom: Val) -> R<Val> {
        let pt = self.infer(cx, raw)?;
        let (_, r) = self.pidc(pt, self.elen(cx.1), Some(dom), 603)?;
        self.sort_of(r, 609)?;
        self.ev(cx, raw)
    }
    fn ev(&mut self, cx: &Cx, raw: u32) -> R<Val> {
        self.eval(cx.0, raw, cx.2, &cx.3)
    }
    fn ev_w(&mut self, cx: &Cx, raw: u32) -> R<Val> {
        let v = self.ev(cx, raw)?;
        self.whnf(v)
    }
    fn chk(&mut self, cx: &Cx, raw: u32, ty: Val) -> R<()> {
        let t = self.infer(cx, raw)?;
        self.check_le(self.elen(cx.1), t, ty)
    }
    fn isort(&mut self, cx: &Cx, raw: u32, code: u16) -> R<(u8, Lvl)> {
        let t = self.infer(cx, raw)?;
        self.sort_of(t, code)
    }
    fn lvl(&self, cx: &Cx, fr: &Frame, n: &Node, j: usize) -> R<Lvl> {
        self.sub_lvl(&fr.lvls[n.ls as usize + j], &cx.3)
    }
    fn infer_n(&mut self, cx: &Cx, fr: &Frame, n: &Node, id: u32) -> R<Val> {
        let k = |j: usize| fr.kid(n, j);
        let (l, op) = (self.elen(cx.1), n.op);
        match op {
            0x01 => {
                need!(self, n.p >= l, 610);
                Ok(self.lookup(cx.1, n.p))
            }
            0x02 => {
                let ls: R<Vec<Lvl>> = (0..n.q as usize).map(|j| self.lvl(cx, fr, n, j)).collect();
                self.eval(n.p, self.imps[n.p as usize].3, 0, &Rc::new(ls?))
            }
            0x03 => {
                let u = self.lvl(cx, fr, n, 0)?.succ().ok_or(self.err(601))?;
                self.mk(V::Sort(n.p as u8, u))
            }
            0x04 | 0x05 | 0x07 => {
                let (s1, u1) = self.isort(cx, k(0), 602)?;
                let d = self.ev(cx, k(0))?;
                let c2 = self.bind(cx, d)?;
                if op == 5 {
                    self.infer(&c2, k(1))?;
                    self.mk(V::Pi(d, Clo(cx.0, k(1), cx.2, cx.1, d, true, cx.3.clone())))
                } else {
                    let (s2, u2) = self.isort(&c2, k(1), 602)?;
                    self.mk(V::Sort(s1 | s2, u1.max(&u2)))
                }
            }
            0x06 => {
                let ft = self.infer(cx, k(0))?;
                let (a, c) = self.as_pi(ft, 603)?;
                self.chk(cx, k(1), a)?;
                let av = self.ev(cx, k(1))?;
                self.apply_clo(&c, av)
            }
            0x08 => {
                self.isort(cx, k(0), 602)?;
                let sv = self.ev_w(cx, k(0))?;
                bail!(Some(V::Sigma(a, c)) = self.v(sv), Err(self.err(604)));
                self.chk(cx, k(1), a)?;
                let f = self.ev(cx, k(1))?;
                let bt = self.apply_clo(&c, f)?;
                self.chk(cx, k(2), bt)?;
                Ok(sv)
            }
            0x09 | 0x0A => {
                let t = self.infer(cx, k(0))?;
                bail!(Some(V::Sigma(a, c)) = self.whnf_v(t)?, Err(self.err(604)));
                ret_if!(op == 9, Ok(a));
                let p = self.ev(cx, k(0))?;
                let f = self.proj(9, p)?;
                self.apply_clo(&c, f)
            }
            0x0B | 0x0C => {
                let (s, u1) = self.isort(cx, k(0), 602)?;
                let (u, v) = (self.lvl(cx, fr, n, 0)?, self.lvl(cx, fr, n, 1)?);
                need!(self, u1 != u, 608);
                ret_if!(op == 0x0B, self.mk(V::Sort(s, u1.max(&v))));
                let a = self.ev(cx, k(0))?;
                self.chk(cx, k(1), a)?;
                self.mk(V::Lift(u1, v, a))
            }
            0x0D => {
                let t = self.infer(cx, k(0))?;
                bail!(Some(V::Lift(_, _, a)) = self.whnf_v(t)?, Err(self.err(605)));
                Ok(a)
            }
            0x11 | 0x13..=0x17 | 0x19 | 0x1A | 0x30..=0x34 => self.infer_prim(op),
            0x12 | 0x18 | 0x1C | 0x4C => {
                let dom = match op {
                    0x12 => EMPTY,
                    0x18 => BOOL,
                    0x1C => NAT,
                    _ => WORD,
                };
                let pv = self.motive(cx, k(0), dom)?;
                if op != 0x12 {
                    let z = if op == 0x18 {
                        FALSE
                    } else if op == 0x1C {
                        ZERO
                    } else {
                        Val::W(0)
                    };
                    let t1 = self.apply(pv, z)?;
                    self.chk(cx, k(1), t1)?;
                    let t2 = if op == 0x18 {
                        self.apply(pv, TRUE)?
                    } else {
                        self.tm(if op == 0x1C { NATSTEP } else { BINSTEP }, &[pv], &[])?
                    };
                    self.chk(cx, k(2), t2)?;
                }
                let i = if op == 0x12 { 1 } else { 3 };
                self.chk(cx, k(i), dom)?;
                let s = self.ev(cx, k(i))?;
                self.apply(pv, s)
            }
            0x1B => self.chk(cx, k(0), NAT).map(|_| NAT),
            0x20 => self.infer_iw(cx, fr, n, id),
            0x21 => {
                self.isort(cx, k(0), 602)?;
                let w = self.ev_w(cx, k(0))?;
                bail!(Some(V::Iw(m)) = self.v(w), Err(self.err(606)));
                let at = self.apply(m.0[1], m.0[7])?;
                self.chk(cx, k(1), at)?;
                let a = self.ev(cx, k(1))?;
                for (j, src) in [(2, tm::CF_IA), (3, tm::CI_IA)] {
                    let t = self.iw_tm(&m, src, &[m.0[7], a], &[m.2.clone()])?;
                    self.chk(cx, k(j), t)?;
                }
                Ok(w)
            }
            0x22 => {
                let wt = self.infer(cx, k(2))?;
                bail!(Some(V::Iw(m)) = self.whnf_v(wt)?, Err(self.err(606)));
                let pt = self.infer(cx, k(0))?;
                let (x1, t1) = self.pidc(pt, l, Some(m.0[0]), 603)?;
                let mut m2 = (*m).clone();
                m2.0[7] = x1;
                let wx = self.mk(V::Iw(Rc::new(m2)))?;
                let (_, r) = self.pidc(t1, l + 1, Some(wx), 609)?;
                let (sp, wl) = self.sort_of(r, 609)?;
                need!(self, sp != m.1, 607);
                let pv = self.ev(cx, k(0))?;
                self.iwl.insert((cx.0, id), (wl.clone(), Lvl::k(0)));
                let ls = [m.2.clone(), wl.clone(), m.3.max(&wl)];
                let st = self.iw_tm(&m, tm::STEP, &[pv], &ls)?;
                self.chk(cx, k(1), st)?;
                let wv = self.ev(cx, k(2))?;
                self.app_n(pv, &[m.0[7], wv])
            }
            0x28..=0x2E => self.infer_eq(cx, fr, n),
            0x53..=0x70 => {
                let mut vals: Vec<Val> = Vec::new();
                for j in 0..ax_arity(op) {
                    if j == 0 && matches!(op, 0x53 | 0x54) {
                        let pt = self.infer(cx, k(0))?;
                        let (_, r) = self.pidc(pt, l, Some(WORD), 603)?;
                        need!(self, self.sort_of(r, 609)?.0 != (op == 0x54) as u8, 607);
                    } else {
                        let t = self.arg_ty(op, j, &[], &vals, &[], 0)?;
                        self.chk(cx, k(j), t)?;
                    }
                    vals.push(self.ev(cx, k(j))?);
                }
                self.ax_ty(op, &vals)
            }
            _ => {
                for (j, c) in sig(op).chars().enumerate().take(arity(op).unwrap_or(0)) {
                    self.chk(cx, k(j), sty(c))?;
                }
                Ok(match op {
                    0x49..=0x4B => BOOL,
                    0x4F | 0x50 | 0x39 => SLICE,
                    0x35 | 0x51 | 0x52 => VMS,
                    _ => WORD,
                })
            }
        }
    }
    fn infer_iw(&mut self, cx: &Cx, fr: &Frame, n: &Node, id: u32) -> R<Val> {
        let k = |j: usize| fr.kid(n, j);
        let (l, s) = (self.elen(cx.1), n.p as u8);
        let (si, _) = self.isort(cx, k(0), 602)?;
        let iv = self.ev(cx, k(0))?;
        let at = self.infer(cx, k(1))?;
        let (_, r) = self.pidc(at, l, Some(iv), 603)?;
        let (sa, ua) = self.sort_of(r, 602)?;
        need!(self, s == 0 && (si | sa) != 0, 607);
        let av = self.ev(cx, k(1))?;
        for j in 2..5 {
            let ty = self.tm(IWT[j], &[iv, av], &[])?;
            self.chk(cx, k(j), ty)?;
        }
        let bt = self.infer(cx, k(5))?;
        let (x1, t1) = self.pidc(bt, l, Some(iv), 603)?;
        let ax = self.apply(av, x1)?;
        let (_, r) = self.pidc(t1, l + 1, Some(ax), 603)?;
        let (sb, ub) = self.sort_of(r, 602)?;
        need!(self, s == 0 && sb != 0, 607);
        let bv = self.ev(cx, k(5))?;
        let ty = self.tm(IWT[6], &[iv, av, bv], &[])?;
        self.chk(cx, k(6), ty)?;
        self.chk(cx, k(7), iv)?;
        self.iwl.insert((cx.0, id), (ua.clone(), ub.clone()));
        self.mk(V::Sort(s, ua.max(&ub)))
    }
    fn infer_eq(&mut self, cx: &Cx, fr: &Frame, n: &Node) -> R<Val> {
        let k = |j: usize| fr.kid(n, j);
        let (op, l, st) = (n.op, self.elen(cx.1), matches!(n.op, 0x2B..=0x2E));
        let (s, u) = self.isort(cx, k(0), 602)?;
        need!(self, !st && s != 0, 607);
        let av = self.ev(cx, k(0))?;
        self.chk(cx, k(1), av)?;
        ret_if!(
            matches!(op, 0x28 | 0x2B),
            self.chk(cx, k(2), av)
                .and_then(|_| self.mk(V::Sort(st as u8, u)))
        );
        let a = self.ev(cx, k(1))?;
        ret_if!(matches!(op, 0x29 | 0x2C), self.mk(V::Id(st, av, a, a)));
        let (ks, pt) = (op == 0x2E, self.infer(cx, k(2))?);
        let r = if ks {
            let e = self.mk(V::Id(true, av, a, a))?;
            self.pidc(pt, l, Some(e), 609)?.1
        } else {
            let (x, t1) = self.pidc(pt, l, Some(av), 603)?;
            let e = self.mk(V::Id(st, av, a, x))?;
            self.pidc(t1, l + 1, Some(e), 609)?.1
        };
        need!(self, self.sort_of(r, 609)?.0 != st as u8, 607);
        let (pv, rf) = (self.ev(cx, k(2))?, self.mk(V::Refl(st))?);
        let d0 = if ks {
            self.apply(pv, rf)?
        } else {
            self.app_n(pv, &[a, rf])?
        };
        self.chk(cx, k(3), d0)?;
        let y = if ks {
            a
        } else {
            self.chk(cx, k(4), av)?;
            self.ev(cx, k(4))?
        };
        let e = self.mk(V::Id(st, av, a, y))?;
        let pk = k(4 + !ks as usize);
        self.chk(cx, pk, e)?;
        let p = self.ev(cx, pk)?;
        if ks {
            self.apply(pv, p)
        } else {
            self.app_n(pv, &[y, p])
        }
    }
}
