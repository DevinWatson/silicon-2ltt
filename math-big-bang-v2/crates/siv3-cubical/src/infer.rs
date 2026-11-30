//! Module A + Module B type inference (`infer`, `infer_n`, `infer_b`) with strict 2LTT
//! stratification and cube-split face checking (`2LTT-SILICON-A`, `2LTT-SILICON-B` sections 4-7).
use crate::R;
use crate::ax::{BINSTEP, ax_arity};
use crate::conv::{IWT, NATSTEP, sig, sty};
use crate::iface::{FaceVal, IVal};
use crate::lvl::Lvl;
use crate::nbe::*;
use crate::tm;
use crate::wire::{Frame, Node, node_arity, prim_op};
use alloc::rc::Rc;
use alloc::vec::Vec;

pub struct Cx {
    pub f: u32,
    pub tenv: u32,
    pub venv: u32,
    pub ienv: u32,
    pub lv: Lv,
    pub under_bot: bool,
}

impl Chk {
    fn no_escape(&mut self, t: Val) -> R<Val> {
        let wt = self.whnf(t)?;
        need!(self, matches!(wt, ITYPE | FTYPE), 611);
        Ok(wt)
    }

    pub fn infer(&mut self, cx: &Cx, raw: u32) -> R<Val> {
        self.step()?;
        self.enter()?;
        let old_ictx = self.ictx;
        if cx.ienv != 0 {
            self.ictx = self.ictx.max(self.ilen(cx.ienv));
        }
        let (v, fr, prev) = (raw >> 2, self.frame(cx.f), self.cur.1);
        let r = match raw & 3 {
            1 => self.eval(v, self.imps[v as usize].tr, 0, 0, &Rc::new(Vec::new())),
            0 => {
                self.cur.1 = v;
                let n = &fr.nodes[v as usize];
                let closed = fr.mfv[v as usize] == 0
                    && fr.mfiv[v as usize] == 0
                    && self.ictx == 0
                    && !cx.under_bot;
                if !closed {
                    self.infer_n(cx, &fr, n, v)
                } else if let Some(&t) = self.memo.get(&(cx.f, v)) {
                    Ok(t)
                } else {
                    let clean = Cx {
                        f: cx.f,
                        tenv: 0,
                        venv: 0,
                        ienv: 0,
                        lv: cx.lv.clone(),
                        under_bot: false,
                    };
                    let t = self.infer_n(&clean, &fr, n, v)?;
                    self.memo.insert((cx.f, v), t);
                    Ok(t)
                }
            }
            _ if v >= 256 => {
                let idx = v - 256;
                if idx >= self.elen(cx.tenv) {
                    Err(self.err(610))
                } else {
                    Ok(self.lookup(cx.tenv, idx))
                }
            }
            _ => self.infer_prim(prim_op(v)),
        };
        self.leave();
        self.ictx = old_ictx;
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
        let wt = self.no_escape(t)?;
        match self.v(wt) {
            Some(V::Sort(s, u)) => Ok((s, u)),
            _ => Err(self.err(code)),
        }
    }

    pub fn check_le(&mut self, l: u32, t1: Val, t2: Val) -> R<()> {
        let (w1, w2) = (self.whnf(t1)?, self.whnf(t2)?);
        need!(
            self,
            matches!(w1, ITYPE | FTYPE) || matches!(w2, ITYPE | FTYPE),
            611
        );
        match (self.vr(w1), self.vr(w2)) {
            (Some(V::Sort(0, u)), Some(V::Sort(1, v))) => Ok(need!(self, u != v, 701)),
            (Some(V::Sort(1, _)), Some(V::Sort(0, _))) => Err(self.err(607)),
            _ => Ok(need!(self, !self.conv(l, self.s0, w1, w2)?, 701)),
        }
    }

    fn bind(&mut self, cx: &Cx, d: Val) -> R<Cx> {
        let x = self.nvar(d, self.elen(cx.tenv))?;
        Ok(Cx {
            f: cx.f,
            tenv: self.cons(cx.tenv, d)?,
            venv: self.cons(cx.venv, x)?,
            ienv: cx.ienv,
            lv: cx.lv.clone(),
            under_bot: cx.under_bot,
        })
    }

    fn with_infer_dim<T>(&mut self, cx: &Cx, f: impl FnOnce(&mut Self, &Cx, Val) -> R<T>) -> R<T> {
        let lvl = self.ilen(cx.ienv);
        need!(self, lvl >= 32 || self.ictx >= 32, 612);
        let i_at = self.mk_i(IVal::atom(lvl))?;
        let ienv2 = self.icons(cx.ienv, i_at)?;
        let old_ictx = self.ictx;
        self.ictx = self.ictx.max(lvl + 1);
        let cx_i = Cx {
            f: cx.f,
            tenv: cx.tenv,
            venv: cx.venv,
            ienv: ienv2,
            lv: cx.lv.clone(),
            under_bot: cx.under_bot,
        };
        let res = f(self, &cx_i, i_at);
        self.ictx = old_ictx;
        res
    }

    fn with_face_ty(
        &mut self,
        cx: &Cx,
        phi: &FaceVal,
        ty: Val,
        mut f: impl FnMut(&mut Self, &Cx, Val) -> R<()>,
    ) -> R<()> {
        if cx.under_bot || phi.is_bot() {
            let cx_b = Cx {
                f: cx.f,
                tenv: cx.tenv,
                venv: cx.venv,
                ienv: cx.ienv,
                lv: cx.lv.clone(),
                under_bot: true,
            };
            return f(self, &cx_b, ty);
        }
        if phi.is_top() {
            return f(self, cx, ty);
        }
        for &c in &phi.0 {
            let tenv_c = self.act_env(cx.tenv, c)?;
            let venv_c = self.act_env(cx.venv, c)?;
            let ienv_c = self.act_ienv(cx.ienv, c)?;
            let ty_c = self.act_val(ty, c)?;
            let cx_c = Cx {
                f: cx.f,
                tenv: tenv_c,
                venv: venv_c,
                ienv: ienv_c,
                lv: cx.lv.clone(),
                under_bot: false,
            };
            f(self, &cx_c, ty_c)?;
        }
        Ok(())
    }

    fn as_pi(&mut self, t: Val, code: u16) -> R<(Val, Clo)> {
        let wt = self.no_escape(t)?;
        bail!(Some(V::Pi(d, c)) = self.v(wt), Err(self.err(code)));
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
        let (_, r) = self.pidc(pt, self.elen(cx.tenv), Some(dom), 603)?;
        self.sort_of(r, 609)?;
        self.ev(cx, raw)
    }

    fn ev(&mut self, cx: &Cx, raw: u32) -> R<Val> {
        self.eval(cx.f, raw, cx.venv, cx.ienv, &cx.lv)
    }

    fn ev_w(&mut self, cx: &Cx, raw: u32) -> R<Val> {
        let v = self.ev(cx, raw)?;
        self.whnf(v)
    }

    fn chk(&mut self, cx: &Cx, raw: u32, ty: Val) -> R<()> {
        let t = self.infer(cx, raw)?;
        self.check_le(self.elen(cx.tenv), t, ty)
    }

    fn isort(&mut self, cx: &Cx, raw: u32, code: u16) -> R<(u8, Lvl)> {
        let t = self.infer(cx, raw)?;
        self.sort_of(t, code)
    }

    fn isort_f(&mut self, cx: &Cx, raw: u32, code: u16) -> R<Lvl> {
        let (s, u) = self.isort(cx, raw, code)?;
        need!(self, s != 0, 607);
        Ok(u)
    }

    fn inf_interval(&mut self, cx: &Cx, raw: u32) -> R<()> {
        let t = self.infer(cx, raw)?;
        need!(self, self.whnf(t)? != ITYPE, 612);
        Ok(())
    }

    fn inf_face(&mut self, cx: &Cx, raw: u32) -> R<()> {
        let t = self.infer(cx, raw)?;
        need!(self, self.whnf(t)? != FTYPE, 613);
        Ok(())
    }

    fn lvl(&self, cx: &Cx, fr: &Frame, n: &Node, j: usize) -> R<Lvl> {
        self.sub_lvl(&fr.lvls[n.ls as usize + j], &cx.lv)
    }

    fn infer_n(&mut self, cx: &Cx, fr: &Frame, n: &Node, id: u32) -> R<Val> {
        if n.op >= 0x80 {
            return self.infer_b(cx, fr, n);
        }
        let k = |j: usize| fr.kid(n, j);
        let (l, op) = (self.elen(cx.tenv), n.op);
        match op {
            0x01 => {
                need!(self, n.p >= l, 610);
                Ok(self.lookup(cx.tenv, n.p))
            }
            0x02 => {
                let ls: R<Vec<Lvl>> = (0..n.q as usize).map(|j| self.lvl(cx, fr, n, j)).collect();
                self.eval(n.p, self.imps[n.p as usize].tr, 0, 0, &Rc::new(ls?))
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
                    let bty = self.infer(&c2, k(1))?;
                    self.no_escape(bty)?;
                    self.mk(V::Pi(
                        d,
                        Clo::Ast {
                            f: cx.f,
                            node: k(1),
                            venv: cx.venv,
                            tenv: cx.tenv,
                            ienv: cx.ienv,
                            dval: d,
                            lam_cod: true,
                            under_bot: cx.under_bot,
                            lv: cx.lv.clone(),
                        },
                    ))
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
                let raw_t = self.infer(cx, k(0))?;
                let t = self.no_escape(raw_t)?;
                bail!(Some(V::Sigma(a, c)) = self.v(t), Err(self.err(604)));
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
                let raw_t = self.infer(cx, k(0))?;
                let t = self.no_escape(raw_t)?;
                bail!(Some(V::Lift(_, _, a)) = self.v(t), Err(self.err(605)));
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
                let raw_wt = self.infer(cx, k(2))?;
                let wt = self.no_escape(raw_wt)?;
                bail!(Some(V::Iw(m)) = self.v(wt), Err(self.err(606)));
                let pt = self.infer(cx, k(0))?;
                let (x1, t1) = self.pidc(pt, l, Some(m.0[0]), 603)?;
                let mut m2 = (*m).clone();
                m2.0[7] = x1;
                let wx = self.mk(V::Iw(Rc::new(m2)))?;
                let (_, r) = self.pidc(t1, l + 1, Some(wx), 609)?;
                let (sp, wl) = self.sort_of(r, 609)?;
                need!(self, sp != m.1, 607);
                let pv = self.ev(cx, k(0))?;
                self.iwl.insert((cx.f, id), (wl.clone(), Lvl::k(0)));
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
                for (j, c) in sig(op).chars().enumerate().take(node_arity(n)) {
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
        let (l, s) = (self.elen(cx.tenv), n.p as u8);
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
        self.iwl.insert((cx.f, id), (ua.clone(), ub.clone()));
        self.mk(V::Sort(s, ua.max(&ub)))
    }

    fn infer_eq(&mut self, cx: &Cx, fr: &Frame, n: &Node) -> R<Val> {
        let k = |j: usize| fr.kid(n, j);
        let (op, l, st) = (n.op, self.elen(cx.tenv), matches!(n.op, 0x2B..=0x2E));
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
        let (pv, rf) = (self.ev(cx, k(2))?, self.mk(V::Refl(st, a))?);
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

    fn check_glue_parts(
        &mut self,
        cx: &Cx,
        a_n: u32,
        phi_n: u32,
        t_n: u32,
        e_n: u32,
    ) -> R<(Lvl, Val, FaceVal)> {
        let ua = self.isort_f(cx, a_n, 602)?;
        let a_v = self.ev(cx, a_n)?;
        self.inf_face(cx, phi_n)?;
        let phi_v = self.ev(cx, phi_n)?;
        let pv = self.ev_f(phi_v)?;
        self.with_face_ty(cx, &pv, a_v, |this, cx_c, a_c| {
            let ut = this.isort_f(cx_c, t_n, 602)?;
            need!(this, ua != ut, 620);
            let t_v = this.ev(cx_c, t_n)?;
            let eq_ty = this.mk_equiv_ty(t_v, a_c)?;
            this.chk(cx_c, e_n, eq_ty)
        })?;
        Ok((ua, a_v, pv))
    }

    fn infer_b(&mut self, cx: &Cx, fr: &Frame, n: &Node) -> R<Val> {
        let k = |j: usize| fr.kid(n, j);
        let (l, op) = (self.elen(cx.tenv), n.op);
        match op {
            0x80 | 0x81 => Ok(ITYPE),
            0x82 => {
                need!(self, n.p >= self.ilen(cx.ienv), 517);
                Ok(ITYPE)
            }
            0x83 | 0x84 => {
                self.inf_interval(cx, k(0))?;
                self.inf_interval(cx, k(1))?;
                Ok(ITYPE)
            }
            0x85 | 0x88 | 0x89 => {
                self.inf_interval(cx, k(0))?;
                Ok(if op == 0x85 { ITYPE } else { FTYPE })
            }
            0x86 | 0x87 => Ok(FTYPE),
            0x8A | 0x8B => {
                self.inf_face(cx, k(0))?;
                self.inf_face(cx, k(1))?;
                Ok(FTYPE)
            }
            0x8C => {
                self.isort_f(cx, k(0), 602)?;
                let a_v = self.ev(cx, k(0))?;
                let m = n.p as usize;
                let mut pvs = Vec::with_capacity(m);
                let mut cov = FaceVal::bot();
                for j in 0..m {
                    self.inf_face(cx, k(1 + 2 * j))?;
                    let fv_v = self.ev(cx, k(1 + 2 * j))?;
                    let fv = self.ev_f(fv_v)?;
                    cov = cov.or(&fv).map_err(|c| self.err(c))?;
                    pvs.push(fv);
                }
                need!(self, !cx.under_bot && !cov.is_top(), 614);
                for (j, fv) in pvs.iter().enumerate() {
                    self.with_face_ty(cx, fv, a_v, |this, cx_c, a_c| {
                        this.chk(cx_c, k(2 + 2 * j), a_c)
                    })?;
                }
                if !cx.under_bot {
                    for j in 0..m {
                        for j2 in (j + 1)..m {
                            let ov = pvs[j].and(&pvs[j2]).map_err(|c| self.err(c))?;
                            for &c in &ov.0 {
                                let venv_c = self.act_env(cx.venv, c)?;
                                let ienv_c = self.act_ienv(cx.ienv, c)?;
                                let a_c = self.act_val(a_v, c)?;
                                let v1 = self.eval(cx.f, k(2 + 2 * j), venv_c, ienv_c, &cx.lv)?;
                                let v2 = self.eval(cx.f, k(2 + 2 * j2), venv_c, ienv_c, &cx.lv)?;
                                need!(self, !self.conv(l, a_c, v1, v2)?, 702);
                            }
                        }
                    }
                }
                Ok(a_v)
            }
            0x8D => {
                let u = self.with_infer_dim(cx, |this, cx_i, _| this.isort_f(cx_i, k(0), 602))?;
                let a_clo = self.mk_iclo_ast(cx.f, k(0), cx.venv, cx.ienv, &cx.lv)?;
                let t0 = self.apply_iclo(a_clo, IZERO)?;
                self.chk(cx, k(1), t0)?;
                let t1 = self.apply_iclo(a_clo, IONE)?;
                self.chk(cx, k(2), t1)?;
                self.mk(V::Sort(0, u))
            }
            0x8E => {
                self.with_infer_dim(cx, |this, cx_i, _| {
                    this.isort_f(cx_i, k(0), 602)?;
                    let a_v = this.ev(cx_i, k(0))?;
                    this.chk(cx_i, k(1), a_v)
                })?;
                let a_clo = self.mk_iclo_ast(cx.f, k(0), cx.venv, cx.ienv, &cx.lv)?;
                let b_clo = self.mk_iclo_ast(cx.f, k(1), cx.venv, cx.ienv, &cx.lv)?;
                let b0 = self.apply_iclo(b_clo, IZERO)?;
                let b1 = self.apply_iclo(b_clo, IONE)?;
                self.mk(V::Path(a_clo, b0, b1))
            }
            0x8F => {
                let raw_pt = self.infer(cx, k(0))?;
                let pt = self.no_escape(raw_pt)?;
                bail!(Some(V::Path(a_clo, _, _)) = self.v(pt), Err(self.err(615)));
                self.inf_interval(cx, k(1))?;
                let rv = self.ev(cx, k(1))?;
                self.apply_iclo(a_clo, rv)
            }
            0x90 => {
                self.with_infer_dim(cx, |this, cx_i, _| this.isort_f(cx_i, k(0), 602))?;
                let a_clo = self.mk_iclo_ast(cx.f, k(0), cx.venv, cx.ienv, &cx.lv)?;
                self.inf_face(cx, k(1))?;
                let phi_v = self.ev(cx, k(1))?;
                let pv = self.ev_f(phi_v)?;
                if !cx.under_bot {
                    for &c in &pv.0 {
                        let ac = self.act_val(a_clo, c)?;
                        self.with_dim(|this, i_at| {
                            let ai = this.apply_iclo(ac, i_at)?;
                            let a0 = this.apply_iclo(ac, IZERO)?;
                            need!(this, !this.conv(l, this.s0, ai, a0)?, 703);
                            Ok(())
                        })?;
                    }
                }
                let ty0 = self.apply_iclo(a_clo, IZERO)?;
                self.chk(cx, k(2), ty0)?;
                self.apply_iclo(a_clo, IONE)
            }
            0x91 => {
                self.isort_f(cx, k(0), 602)?;
                let a_v = self.ev(cx, k(0))?;
                self.inf_face(cx, k(1))?;
                let phi_v = self.ev(cx, k(1))?;
                let pv = self.ev_f(phi_v)?;
                self.with_face_ty(cx, &pv, a_v, |this, cx_c, a_c| {
                    this.with_infer_dim(cx_c, |this, cx_i, _| this.chk(cx_i, k(2), a_c))
                })?;
                self.chk(cx, k(3), a_v)?;
                if !cx.under_bot && !pv.is_bot() {
                    let u_clo = self.mk_iclo_ast(cx.f, k(2), cx.venv, cx.ienv, &cx.lv)?;
                    let u0_raw = self.ev(cx, k(3))?;
                    for &c in &pv.0 {
                        let a_c = self.act_val(a_v, c)?;
                        let u_clo_c = self.act_val(u_clo, c)?;
                        let uc0 = self.apply_iclo(u_clo_c, IZERO)?;
                        let u0_c = self.act_val(u0_raw, c)?;
                        need!(self, !self.conv(l, a_c, uc0, u0_c)?, 703);
                    }
                }
                Ok(a_v)
            }
            0x92 => {
                let (ua, _, _) = self.check_glue_parts(cx, k(0), k(1), k(2), k(3))?;
                self.mk(V::Sort(0, ua))
            }
            0x93 => {
                let (_, a_v, pv) = self.check_glue_parts(cx, k(0), k(1), k(2), k(3))?;
                self.with_face_ty(cx, &pv, a_v, |this, cx_c, _| {
                    let t_v = this.ev(cx_c, k(2))?;
                    this.chk(cx_c, k(4), t_v)
                })?;
                self.chk(cx, k(5), a_v)?;
                if !cx.under_bot && !pv.is_bot() {
                    let rhs_raw = self.ev(cx, k(5))?;
                    for &c in &pv.0 {
                        let venv_c = self.act_env(cx.venv, c)?;
                        let ienv_c = self.act_ienv(cx.ienv, c)?;
                        let a_c = self.act_val(a_v, c)?;
                        let e_c = self.eval(cx.f, k(3), venv_c, ienv_c, &cx.lv)?;
                        let f_c = self.proj(9, e_c)?;
                        let t_c = self.eval(cx.f, k(4), venv_c, ienv_c, &cx.lv)?;
                        let lhs = self.apply(f_c, t_c)?;
                        let rhs = self.act_val(rhs_raw, c)?;
                        need!(self, !self.conv(l, a_c, lhs, rhs)?, 703);
                    }
                }
                let t_thk = self.mk_thk_ast(cx.f, k(2), cx.venv, cx.ienv, &cx.lv)?;
                let e_thk = self.mk_thk_ast(cx.f, k(3), cx.venv, cx.ienv, &cx.lv)?;
                self.do_glue_ty(a_v, pv, t_thk, e_thk, false)
            }
            0x94 => {
                let raw_gt = self.infer(cx, k(0))?;
                let gt = self.no_escape(raw_gt)?;
                bail!(Some(V::Glue(a_ty, ..)) = self.v(gt), Err(self.err(615)));
                Ok(a_ty)
            }
            0x95 => {
                self.isort_f(cx, k(0), 602)?;
                let a_v = self.ev(cx, k(0))?;
                self.chk(cx, k(1), a_v)?;
                self.chk(cx, k(2), a_v)?;
                let (av, bv) = (self.ev(cx, k(1))?, self.ev(cx, k(2))?);
                self.inf_face(cx, k(3))?;
                let phi_v = self.ev(cx, k(3))?;
                let pv = self.ev_f(phi_v)?;
                let pty = self.mk_const_path(a_v, av, bv)?;
                self.chk(cx, k(4), pty)?;
                if !cx.under_bot && !pv.is_bot() {
                    let p_v = self.ev(cx, k(4))?;
                    self.with_dim(|this, i_at| {
                        let pi = this.do_papp(p_v, i_at)?;
                        need!(
                            this,
                            !this.conv_under_face(l, false, &pv, a_v, pi, av)?,
                            703
                        );
                        Ok(())
                    })?;
                }
                self.mk(V::Id(false, a_v, av, bv))
            }
            0x96 => {
                let raw_qt = self.infer(cx, k(0))?;
                let qt = self.no_escape(raw_qt)?;
                bail!(
                    Some(V::Id(false, a_v, av, bv)) = self.v(qt),
                    Err(self.err(615))
                );
                self.mk_const_path(a_v, av, bv)
            }
            0x98 => {
                let ua = self.isort_f(cx, k(0), 602)?;
                let ub = self.isort_f(cx, k(1), 602)?;
                let uc = self.isort_f(cx, k(2), 602)?;
                let (va, vb, vc) = (self.ev(cx, k(0))?, self.ev(cx, k(1))?, self.ev(cx, k(2))?);
                let fa_ty = self.tm("[C A] (pi (_ C) A)", &[vc, va], &[])?;
                let fb_ty = self.tm("[C B] (pi (_ C) B)", &[vc, vb], &[])?;
                self.chk(cx, k(3), fa_ty)?;
                self.chk(cx, k(4), fb_ty)?;
                self.mk(V::Sort(0, ua.max(&ub).max(&uc)))
            }
            0x99 | 0x9A | 0x9B => {
                self.isort_f(cx, k(0), 602)?;
                let p_ty = self.ev_w(cx, k(0))?;
                bail!(
                    Some(V::Pushout(ca, cb, cc, ..)) = self.v(p_ty),
                    Err(self.err(616))
                );
                match op {
                    0x99 => self.chk(cx, k(1), ca)?,
                    0x9A => self.chk(cx, k(1), cb)?,
                    _ => {
                        self.chk(cx, k(1), cc)?;
                        self.inf_interval(cx, k(2))?;
                    }
                }
                Ok(p_ty)
            }
            0x9C => {
                let raw_xt = self.infer(cx, k(4))?;
                let xt = self.no_escape(raw_xt)?;
                bail!(
                    Some(V::Pushout(ca, cb, cc, cf, cg)) = self.v(xt),
                    Err(self.err(616))
                );
                let pt = self.infer(cx, k(0))?;
                let (_, r) = self.pidc(pt, l, Some(xt), 603)?;
                need!(self, self.sort_of(r, 609)?.0 != 0, 607);
                let pv = self.ev(cx, k(0))?;
                let (_, fl_ty, fr_ty, _) =
                    self.po_rec_tys(xt, ca, cb, cc, cf, cg, pv, ZERO, ZERO)?;
                self.chk(cx, k(1), fl_ty)?;
                self.chk(cx, k(2), fr_ty)?;
                let (flv, frv) = (self.ev(cx, k(1))?, self.ev(cx, k(2))?);
                let (_, _, _, fp_ty) = self.po_rec_tys(xt, ca, cb, cc, cf, cg, pv, flv, frv)?;
                self.chk(cx, k(3), fp_ty)?;
                let xv = self.ev(cx, k(4))?;
                self.apply(pv, xv)
            }
            0xA0 => {
                let ua = self.isort_f(cx, k(0), 602)?;
                let va = self.ev(cx, k(0))?;
                let rt = self.infer(cx, k(1))?;
                let (_, t1) = self.pidc(rt, l, Some(va), 603)?;
                let (_, r_cod) = self.pidc(t1, l + 1, Some(va), 603)?;
                let (sr, ur) = self.sort_of(r_cod, 602)?;
                need!(self, sr != 0, 607);
                self.mk(V::Sort(0, ua.max(&ur)))
            }
            0xA1..=0xA3 => {
                self.isort_f(cx, k(0), 602)?;
                let q_ty = self.ev_w(cx, k(0))?;
                bail!(Some(V::SetQuot(qa, qr)) = self.v(q_ty), Err(self.err(617)));
                match op {
                    0xA1 => self.chk(cx, k(1), qa)?,
                    0xA2 => {
                        self.chk(cx, k(1), qa)?;
                        self.chk(cx, k(2), qa)?;
                        let (av, bv) = (self.ev(cx, k(1))?, self.ev(cx, k(2))?);
                        let rel_ty = self.app_n(qr, &[av, bv])?;
                        self.chk(cx, k(3), rel_ty)?;
                        self.inf_interval(cx, k(4))?;
                    }
                    _ => {
                        self.chk(cx, k(1), q_ty)?;
                        self.chk(cx, k(2), q_ty)?;
                        let (xv, yv) = (self.ev(cx, k(1))?, self.ev(cx, k(2))?);
                        let pty = self.mk_const_path(q_ty, xv, yv)?;
                        self.chk(cx, k(3), pty)?;
                        self.chk(cx, k(4), pty)?;
                        self.inf_interval(cx, k(5))?;
                        self.inf_interval(cx, k(6))?;
                    }
                }
                Ok(q_ty)
            }
            0xA4 => {
                let raw_xt = self.infer(cx, k(4))?;
                let xt = self.no_escape(raw_xt)?;
                bail!(Some(V::SetQuot(qa, qr)) = self.v(xt), Err(self.err(617)));
                let pt = self.infer(cx, k(0))?;
                let (_, r) = self.pidc(pt, l, Some(xt), 603)?;
                need!(self, self.sort_of(r, 609)?.0 != 0, 607);
                let pv = self.ev(cx, k(0))?;
                let (_, is_set_ty, f_ty, _) = self.sq_rec_tys(xt, qa, qr, pv, ZERO)?;
                self.chk(cx, k(1), is_set_ty)?;
                self.chk(cx, k(2), f_ty)?;
                let fv = self.ev(cx, k(2))?;
                let (_, _, _, feq_ty) = self.sq_rec_tys(xt, qa, qr, pv, fv)?;
                self.chk(cx, k(3), feq_ty)?;
                let xv = self.ev(cx, k(4))?;
                self.apply(pv, xv)
            }
            0xA5 => {
                let ua = self.isort_f(cx, k(0), 602)?;
                self.mk(V::Sort(0, ua))
            }
            0xA6 | 0xA7 => {
                self.isort_f(cx, k(0), 602)?;
                let t_ty = self.ev_w(cx, k(0))?;
                bail!(Some(V::PropTrunc(pa)) = self.v(t_ty), Err(self.err(618)));
                if op == 0xA6 {
                    self.chk(cx, k(1), pa)?;
                } else {
                    self.chk(cx, k(1), t_ty)?;
                    self.chk(cx, k(2), t_ty)?;
                    self.inf_interval(cx, k(3))?;
                }
                Ok(t_ty)
            }
            0xA8 => {
                let raw_xt = self.infer(cx, k(3))?;
                let xt = self.no_escape(raw_xt)?;
                bail!(Some(V::PropTrunc(pa)) = self.v(xt), Err(self.err(618)));
                let pt = self.infer(cx, k(0))?;
                let (_, r) = self.pidc(pt, l, Some(xt), 603)?;
                need!(self, self.sort_of(r, 609)?.0 != 0, 607);
                let pv = self.ev(cx, k(0))?;
                let (_, is_prop_ty, f_ty) = self.pt_rec_tys(xt, pa, pv)?;
                self.chk(cx, k(1), is_prop_ty)?;
                self.chk(cx, k(2), f_ty)?;
                let xv = self.ev(cx, k(3))?;
                self.apply(pv, xv)
            }
            0xA9 => {
                self.isort_f(cx, k(0), 602)?;
                let iv = self.ev(cx, k(0))?;
                let at = self.infer(cx, k(1))?;
                let (_, ra) = self.pidc(at, l, Some(iv), 603)?;
                let (sa, ua) = self.sort_of(ra, 602)?;
                need!(self, sa != 0, 607);
                let av = self.ev(cx, k(1))?;
                let bt = self.infer(cx, k(2))?;
                let (x1, t1) = self.pidc(bt, l, Some(iv), 603)?;
                let ax = self.apply(av, x1)?;
                let (_, rb) = self.pidc(t1, l + 1, Some(ax), 603)?;
                let (sb, ub) = self.sort_of(rb, 602)?;
                need!(self, sb != 0, 607);
                let bv = self.ev(cx, k(2))?;
                let rt = self.tm(
                    "[I A B] (pi (i I) (pi (a (app A i)) (pi (_ (app (app B i) a)) I)))",
                    &[iv, av, bv],
                    &[],
                )?;
                self.chk(cx, k(3), rt)?;
                self.chk(cx, k(4), iv)?;
                self.mk(V::Sort(0, ua.max(&ub)))
            }
            0xAA | 0xAB => {
                let raw_xt = self.infer(cx, k(0))?;
                let xt = self.no_escape(raw_xt)?;
                bail!(
                    Some(V::IM(i_ty, a, b, r, idx)) = self.v(xt),
                    Err(self.err(619))
                );
                if op == 0xAA {
                    return self.apply(a, idx);
                }
                let xv = self.ev(cx, k(0))?;
                let hx = self.do_im_head(xv)?;
                let dom = self.app_n(b, &[idx, hx])?;
                let lv = Self::mk_empty_lv();
                let cod =
                    self.mk_bclo(BClo::IMTailCod, alloc::vec![i_ty, a, b, r, idx, hx], &lv)?;
                let Some(V::Lam(c)) = self.v(cod) else {
                    return self.bad();
                };
                self.mk(V::Pi(dom, c))
            }
            0xAC => {
                self.isort_f(cx, k(0), 602)?;
                let im_ty = self.ev_w(cx, k(0))?;
                bail!(
                    Some(V::IM(i_ty, a, b, r, idx)) = self.v(im_ty),
                    Err(self.err(619))
                );
                let st = self.infer(cx, k(1))?;
                let (_, sr) = self.pidc(st, l, Some(i_ty), 603)?;
                need!(self, self.sort_of(sr, 602)?.0 != 0, 607);
                let sv = self.ev(cx, k(1))?;
                let hs_ty = self.tm(
                    "[I S A] (pi (i I) (pi (_ (app S i)) (app A i)))",
                    &[i_ty, sv, a],
                    &[],
                )?;
                self.chk(cx, k(2), hs_ty)?;
                let hsv = self.ev(cx, k(2))?;
                let ts_ty = self.tm(
                    "[I S B r hs] (pi (i I) (pi (s (app S i)) (pi (b (app (app B i) (app (app hs i) s))) (app S (app (app (app r i) (app (app hs i) s)) b)))))",
                    &[i_ty, sv, b, r, hsv],
                    &[],
                )?;
                self.chk(cx, k(3), ts_ty)?;
                let seed_ty = self.apply(sv, idx)?;
                self.chk(cx, k(4), seed_ty)?;
                Ok(im_ty)
            }
            0xAD => {
                self.isort_f(cx, k(0), 602)?;
                let im_ty = self.ev_w(cx, k(0))?;
                bail!(
                    Some(V::IM(i_ty, a, b, r, idx)) = self.v(im_ty),
                    Err(self.err(619))
                );
                let rt = self.infer(cx, k(1))?;
                let (i1, t1) = self.pidc(rt, l, Some(i_ty), 603)?;
                let im_i1 = self.mk(V::IM(i_ty, a, b, r, i1))?;
                let (_, t2) = self.pidc(t1, l + 1, Some(im_i1), 603)?;
                let (_, r_cod) = self.pidc(t2, l + 2, Some(im_i1), 603)?;
                need!(self, self.sort_of(r_cod, 602)?.0 != 0, 607);
                let rel_v = self.ev(cx, k(1))?;
                let (_, bh_ty, _) = self.im_bisim_tys(i_ty, a, b, r, rel_v, ZERO)?;
                self.chk(cx, k(2), bh_ty)?;
                let bh_v = self.ev(cx, k(2))?;
                let (_, _, bt_ty) = self.im_bisim_tys(i_ty, a, b, r, rel_v, bh_v)?;
                self.chk(cx, k(3), bt_ty)?;
                self.chk(cx, k(4), im_ty)?;
                self.chk(cx, k(5), im_ty)?;
                let (xv, yv) = (self.ev(cx, k(4))?, self.ev(cx, k(5))?);
                let r_ty = self.app_n(rel_v, &[idx, xv, yv])?;
                self.chk(cx, k(6), r_ty)?;
                self.mk_const_path(im_ty, xv, yv)
            }
            _ => self.bad(),
        }
    }
}
