//! Type-directed conversion (`conv`, `conv_neutral`, `conv_under_face`) for Modules A & B.
use crate::R;
use crate::ax::rows;
use crate::iface::FaceVal;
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
    pub fn with_dim<T>(&mut self, f: impl FnOnce(&mut Self, Val) -> R<T>) -> R<T> {
        need!(self, self.ictx >= 32, 612);
        let lvl = self.ictx;
        let i_at = self.mk_i(crate::iface::IVal::atom(lvl))?;
        self.ictx = lvl + 1;
        let res = f(self, i_at);
        self.ictx = lvl;
        res
    }

    pub fn iw_ty(&mut self, k: usize, p: &[Val; 8]) -> R<Val> {
        match k {
            0 => Ok(self.s0),
            7 => Ok(p[0]),
            1 => self.tm(IWT[1], &[p[0]], &[]),
            2..=5 => self.tm(IWT[k], &[p[0], p[1]], &[]),
            _ => self.tm(IWT[6], &[p[0], p[1], p[5]], &[]),
        }
    }

    pub fn conv_under_face(
        &mut self,
        l: u32,
        under_bot: bool,
        phi: &FaceVal,
        ty_thk: Val,
        v1: Val,
        v2: Val,
    ) -> R<bool> {
        if under_bot || phi.is_bot() {
            return Ok(true);
        }
        if phi.is_top() {
            let ty = self.force_thk(ty_thk)?;
            return self.conv(l, ty, v1, v2);
        }
        for &c in &phi.0 {
            let tv = self.act_val(ty_thk, c)?;
            let tc = self.force_thk(tv)?;
            let a1 = self.act_val(v1, c)?;
            let a2 = self.act_val(v2, c)?;
            ret_if!(!self.conv(l, tc, a1, a2)?, Ok(false));
        }
        Ok(true)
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
                Some(V::Path(a_clo, _, _)) => {
                    return self.with_dim(|this, i_at| {
                        let ty_i = this.apply_iclo(a_clo, i_at)?;
                        let pa = this.do_papp(a, i_at)?;
                        let pb = this.do_papp(b, i_at)?;
                        this.conv(l, ty_i, pa, pb)
                    });
                }
                Some(V::Glue(a_ty, phi, t_thk, _)) => {
                    let ua = self.do_unglue(a)?;
                    let ub = self.do_unglue(b)?;
                    ret_if!(!self.conv(l, a_ty, ua, ub)?, Ok(false));
                    return self.conv_under_face(l, false, &phi, t_thk, a, b);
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
        let mut cur = self.eval(i, self.imps[i as usize].tr, 0, 0, lv)?;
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
        if wt == ITYPE {
            return Ok(self.ev_i(a)? == self.ev_i(b)?);
        }
        if wt == FTYPE {
            return Ok(self.ev_f(a)? == self.ev_f(b)?);
        }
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
            (Some(V::Refl(s1, _)), Some(V::Refl(s2, _))) => Ok(s1 == s2),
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
            (Some(V::I(i1)), Some(V::I(i2))) => Ok(i1 == i2),
            (Some(V::F(f1)), Some(V::F(f2))) => Ok(f1 == f2),
            (Some(V::Path(a1, x1, y1)), Some(V::Path(a2, x2, y2))) => {
                let eq_a = self.with_dim(|this, i_at| {
                    let t1 = this.apply_iclo(a1, i_at)?;
                    let t2 = this.apply_iclo(a2, i_at)?;
                    this.conv(l, s0, t1, t2)
                })?;
                ret_if!(!eq_a, Ok(false));
                let t0 = self.apply_iclo(a1, IZERO)?;
                let t1 = self.apply_iclo(a1, IONE)?;
                Ok(self.conv(l, t0, x1, x2)? && self.conv(l, t1, y1, y2)?)
            }
            (Some(V::Glue(a1, p1, t1, e1)), Some(V::Glue(a2, p2, t2, e2))) => {
                ret_if!(p1 != p2 || !self.conv(l, s0, a1, a2)?, Ok(false));
                if p1.is_bot() {
                    return Ok(true);
                }
                for &c in &p1.0 {
                    let t1_a = self.act_val(t1, c)?;
                    let t1c = self.force_thk(t1_a)?;
                    let t2_a = self.act_val(t2, c)?;
                    let t2c = self.force_thk(t2_a)?;
                    ret_if!(!self.conv(l, s0, t1c, t2c)?, Ok(false));
                    let a1c = self.act_val(a1, c)?;
                    let eq_ty = self.mk_equiv_ty(t1c, a1c)?;
                    let e1_a = self.act_val(e1, c)?;
                    let e1c = self.force_thk(e1_a)?;
                    let e2_a = self.act_val(e2, c)?;
                    let e2c = self.force_thk(e2_a)?;
                    ret_if!(!self.conv(l, eq_ty, e1c, e2c)?, Ok(false));
                }
                Ok(true)
            }
            (Some(V::IdBox(a1, x1, y1, p1, path1)), Some(V::IdBox(_, _, _, p2, path2))) => {
                ret_if!(p1 != p2, Ok(false));
                let (ty, x, y) = match self.v(wt) {
                    Some(V::Id(false, ty, x, y)) => (ty, x, y),
                    _ => (a1, x1, y1),
                };
                let pty = self.mk_const_path(ty, x, y)?;
                self.conv(l, pty, path1, path2)
            }
            (Some(V::Pushout(a1, b1, c1, f1, g1)), Some(V::Pushout(a2, b2, c2, f2, g2))) => {
                ret_if!(
                    !(self.conv(l, s0, a1, a2)?
                        && self.conv(l, s0, b1, b2)?
                        && self.conv(l, s0, c1, c2)?),
                    Ok(false)
                );
                let ca = self.tm("[C A] (pi (_ C) A)", &[c1, a1], &[])?;
                let cb = self.tm("[C B] (pi (_ C) B)", &[c1, b1], &[])?;
                Ok(self.conv(l, ca, f1, f2)? && self.conv(l, cb, g1, g2)?)
            }
            (Some(V::PoInl(_, x1)), Some(V::PoInl(_, x2))) => {
                bail!(Some(V::Pushout(a, _, _, _, _)) = self.v(wt), Ok(false));
                self.conv(l, a, x1, x2)
            }
            (Some(V::PoInr(_, x1)), Some(V::PoInr(_, x2))) => {
                bail!(Some(V::Pushout(_, b, _, _, _)) = self.v(wt), Ok(false));
                self.conv(l, b, x1, x2)
            }
            (Some(V::PoPush(_, c1, r1)), Some(V::PoPush(_, c2, r2))) => {
                bail!(Some(V::Pushout(_, _, c, _, _)) = self.v(wt), Ok(false));
                Ok(self.ev_i(r1)? == self.ev_i(r2)? && self.conv(l, c, c1, c2)?)
            }
            (Some(V::SetQuot(a1, r1)), Some(V::SetQuot(a2, r2))) => {
                ret_if!(!self.conv(l, s0, a1, a2)?, Ok(false));
                let rt = self.tm("[A] (pi (_ A) (pi (_ A) (sort F 0)))", &[a1], &[])?;
                self.conv(l, rt, r1, r2)
            }
            (Some(V::QMk(_, a1)), Some(V::QMk(_, a2))) => {
                bail!(Some(V::SetQuot(a, _)) = self.v(wt), Ok(false));
                self.conv(l, a, a1, a2)
            }
            (Some(V::QEq(_, a1, b1, rel1, r1)), Some(V::QEq(_, a2, b2, rel2, r2))) => {
                bail!(Some(V::SetQuot(a, rel)) = self.v(wt), Ok(false));
                ret_if!(self.ev_i(r1)? != self.ev_i(r2)?, Ok(false));
                ret_if!(
                    !self.conv(l, a, a1, a2)? || !self.conv(l, a, b1, b2)?,
                    Ok(false)
                );
                let rty = self.app_n(rel, &[a1, b1])?;
                self.conv(l, rty, rel1, rel2)
            }
            (
                Some(V::QTrunc(_, x1, y1, p1, q1, r1, s1)),
                Some(V::QTrunc(_, x2, y2, p2, q2, r2, s2)),
            ) => {
                ret_if!(
                    self.ev_i(r1)? != self.ev_i(r2)? || self.ev_i(s1)? != self.ev_i(s2)?,
                    Ok(false)
                );
                ret_if!(
                    !self.conv(l, wt, x1, x2)? || !self.conv(l, wt, y1, y2)?,
                    Ok(false)
                );
                let pty = self.mk_const_path(wt, x1, y1)?;
                Ok(self.conv(l, pty, p1, p2)? && self.conv(l, pty, q1, q2)?)
            }
            (Some(V::PropTrunc(a1)), Some(V::PropTrunc(a2))) => self.conv(l, s0, a1, a2),
            (Some(V::TMk(_, a1)), Some(V::TMk(_, a2))) => {
                bail!(Some(V::PropTrunc(a)) = self.v(wt), Ok(false));
                self.conv(l, a, a1, a2)
            }
            (Some(V::TSquash(_, x1, y1, r1)), Some(V::TSquash(_, x2, y2, r2))) => {
                Ok(self.ev_i(r1)? == self.ev_i(r2)?
                    && self.conv(l, wt, x1, x2)?
                    && self.conv(l, wt, y1, y2)?)
            }
            (Some(V::IM(i1, a1, b1, r1, idx1)), Some(V::IM(i2, a2, b2, r2, idx2))) => {
                ret_if!(!self.conv(l, s0, i1, i2)?, Ok(false));
                let at = self.tm("[I] (pi (_ I) (sort F 0))", &[i1], &[])?;
                ret_if!(!self.conv(l, at, a1, a2)?, Ok(false));
                let bt = self.tm(
                    "[I A] (pi (i I) (pi (_ (app A i)) (sort F 0)))",
                    &[i1, a1],
                    &[],
                )?;
                ret_if!(!self.conv(l, bt, b1, b2)?, Ok(false));
                let rt = self.tm(
                    "[I A B] (pi (i I) (pi (a (app A i)) (pi (_ (app (app B i) a)) I)))",
                    &[i1, a1, b1],
                    &[],
                )?;
                Ok(self.conv(l, rt, r1, r2)? && self.conv(l, i1, idx1, idx2)?)
            }
            (
                Some(V::IMCorec(im1, sv1, hs1, ts1, sd1)),
                Some(V::IMCorec(_, sv2, hs2, ts2, sd2)),
            ) => {
                let im_ty = if matches!(self.v(wt), Some(V::IM(..))) {
                    wt
                } else {
                    im1
                };
                let Some(V::IM(i_ty, a, b, r, idx)) = self.v(im_ty) else {
                    return Ok(false);
                };
                let s_ty = self.tm("[I] (pi (_ I) (sort F 0))", &[i_ty], &[])?;
                ret_if!(!self.conv(l, s_ty, sv1, sv2)?, Ok(false));
                let hs_ty = self.tm(
                    "[I S A] (pi (i I) (pi (_ (app S i)) (app A i)))",
                    &[i_ty, sv1, a],
                    &[],
                )?;
                ret_if!(!self.conv(l, hs_ty, hs1, hs2)?, Ok(false));
                let ts_ty = self.tm(
                    "[I S B r hs] (pi (i I) (pi (s (app S i)) (pi (b (app (app B i) (app (app hs i) s))) (app S (app (app (app r i) (app (app hs i) s)) b)))))",
                    &[i_ty, sv1, b, r, hs1],
                    &[],
                )?;
                ret_if!(!self.conv(l, ts_ty, ts1, ts2)?, Ok(false));
                let sd_ty = self.apply(sv1, idx)?;
                self.conv(l, sd_ty, sd1, sd2)
            }
            (
                Some(V::IMBisim(im1, rel1, bh1, bt1, x1, y1, rxy1, k1)),
                Some(V::IMBisim(im2, rel2, bh2, bt2, x2, y2, rxy2, k2)),
            ) => {
                ret_if!(self.ev_i(k1)? != self.ev_i(k2)?, Ok(false));
                ret_if!(!self.conv(l, s0, im1, im2)?, Ok(false));
                let im_v = self.whnf(im1)?;
                let Some(V::IM(i_ty, a, b, r, idx)) = self.v(im_v) else {
                    return Ok(false);
                };
                let (rel_ty, bh_ty, bt_ty) = self.im_bisim_tys(i_ty, a, b, r, rel1, bh1)?;
                ret_if!(
                    !self.conv(l, rel_ty, rel1, rel2)?
                        || !self.conv(l, bh_ty, bh1, bh2)?
                        || !self.conv(l, bt_ty, bt1, bt2)?
                        || !self.conv(l, im_v, x1, x2)?
                        || !self.conv(l, im_v, y1, y2)?,
                    Ok(false)
                );
                let r_ty = self.app_n(rel1, &[idx, x1, y1])?;
                self.conv(l, r_ty, rxy1, rxy2)
            }
            (Some(V::HComp(ty1, phi1, u1, b1)), Some(V::HComp(ty2, phi2, u2, b2))) => {
                self.conv_hcomp(l, ty1, &phi1, u1, b1, ty2, &phi2, u2, b2)
            }
            (Some(V::TranspIM(im1, phi1, x1)), Some(V::TranspIM(im2, phi2, x2))) => Ok(self
                .conv_transp_im(l, im1, &phi1, x1, im2, &phi2, x2)?
                .is_some()),
            (Some(V::Sys(_, br1)), Some(V::Sys(_, br2))) => self.conv_sys(l, wt, &br1, &br2),
            (Some(V::Neu(..)), Some(V::Neu(..))) => Ok(self.conv_ne(l, a, b)?.is_some()),
            _ => Ok(false),
        }
    }

    fn conv_hcomp(
        &mut self,
        l: u32,
        ty1: Val,
        phi1: &FaceVal,
        u1: Val,
        b1: Val,
        ty2: Val,
        phi2: &FaceVal,
        u2: Val,
        b2: Val,
    ) -> R<bool> {
        ret_if!(phi1 != phi2, Ok(false));
        ret_if!(!self.conv(l, self.s0, ty1, ty2)?, Ok(false));
        ret_if!(!self.conv(l, ty1, b1, b2)?, Ok(false));
        self.with_dim(|this, i_at| {
            let u1i = this.apply_iclo(u1, i_at)?;
            let u2i = this.apply_iclo(u2, i_at)?;
            this.conv_under_face(l, false, phi1, ty1, u1i, u2i)
        })
    }

    fn conv_transp_im(
        &mut self,
        l: u32,
        im1: Val,
        phi1: &FaceVal,
        x1: Val,
        im2: Val,
        phi2: &FaceVal,
        x2: Val,
    ) -> R<Option<Val>> {
        ret_if!(phi1 != phi2, Ok(None));
        let eq_im = self.with_dim(|this, i_at| {
            let a1 = this.apply_iclo(im1, i_at)?;
            let a2 = this.apply_iclo(im2, i_at)?;
            this.conv(l, this.s0, a1, a2)
        })?;
        ret_if!(!eq_im, Ok(None));
        let ty0 = self.apply_iclo(im1, IZERO)?;
        ret_if!(!self.conv(l, ty0, x1, x2)?, Ok(None));
        let ty1_r = self.apply_iclo(im1, IONE)?;
        let ty1 = self.whnf(ty1_r)?;
        Ok(Some(ty1))
    }

    fn conv_sys(
        &mut self,
        l: u32,
        ty: Val,
        br1: &[(FaceVal, Val)],
        br2: &[(FaceVal, Val)],
    ) -> R<bool> {
        let mut u1 = FaceVal::bot();
        for (f, _) in br1 {
            u1 = u1.or(f).map_err(|c| self.err(c))?;
        }
        let mut u2 = FaceVal::bot();
        for (f, _) in br2 {
            u2 = u2.or(f).map_err(|c| self.err(c))?;
        }
        ret_if!(u1 != u2, Ok(false));
        if u1.is_bot() {
            return Ok(true);
        }
        for (f1, t1) in br1 {
            for (f2, t2) in br2 {
                let ov = f1.and(f2).map_err(|c| self.err(c))?;
                for &c in &ov.0 {
                    let t1_a = self.act_val(*t1, c)?;
                    let v1 = self.force_thk(t1_a)?;
                    let t2_a = self.act_val(*t2, c)?;
                    let v2 = self.force_thk(t2_a)?;
                    let tc = self.act_val(ty, c)?;
                    ret_if!(!self.conv(l, tc, v1, v2)?, Ok(false));
                }
            }
        }
        Ok(true)
    }

    pub fn scrut_ty(&self, v: Val) -> Option<Val> {
        match self.v(v) {
            Some(V::Neu(t, _)) | Some(V::HComp(t, ..)) | Some(V::Sys(t, _)) => Some(t),
            _ => None,
        }
    }

    /// Compare neutral, partial (`V::Sys`), or stuck `V::HComp` / `V::TranspIM` scrutinees.
    pub fn conv_scrut(&mut self, l: u32, a: Val, b: Val) -> R<Option<Val>> {
        match (self.v(a), self.v(b)) {
            (Some(V::Neu(..)), Some(V::Neu(..))) => self.conv_ne(l, a, b),
            (Some(V::HComp(ty1, phi1, u1, b1)), Some(V::HComp(ty2, phi2, u2, b2))) => {
                if self.conv_hcomp(l, ty1, &phi1, u1, b1, ty2, &phi2, u2, b2)? {
                    Ok(Some(ty1))
                } else {
                    Ok(None)
                }
            }
            (Some(V::Sys(ty1, br1)), Some(V::Sys(ty2, br2))) => {
                if self.conv(l, self.s0, ty1, ty2)? && self.conv_sys(l, ty1, &br1, &br2)? {
                    Ok(Some(ty1))
                } else {
                    Ok(None)
                }
            }
            (Some(V::TranspIM(im1, phi1, x1)), Some(V::TranspIM(im2, phi2, x2))) => {
                self.conv_transp_im(l, im1, &phi1, x1, im2, &phi2, x2)
            }
            _ => Ok(None),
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

    pub fn po_rec_tys(
        &mut self,
        p_ty: Val,
        a: Val,
        b: Val,
        c: Val,
        f: Val,
        g: Val,
        p: Val,
        fl: Val,
        fr: Val,
    ) -> R<(Val, Val, Val, Val)> {
        let m_ty = self.tm("[P] (pi (_ P) (sort F 0))", &[p_ty], &[])?;
        let fl_ty = self.tm("[P A Q] (pi (a A) (app Q (#99 P a)))", &[p_ty, a, p], &[])?;
        let fr_ty = self.tm("[P B Q] (pi (b B) (app Q (#9A P b)))", &[p_ty, b, p], &[])?;
        let fp_ty = self.tm(
            "[P C f g Q fl fr] (pi (c C) (path (i. (app Q (#9B P c i))) (app fl (app f c)) (app fr (app g c))))",
            &[p_ty, c, f, g, p, fl, fr],
            &[],
        )?;
        Ok((m_ty, fl_ty, fr_ty, fp_ty))
    }

    pub fn sq_rec_tys(
        &mut self,
        q_ty: Val,
        a: Val,
        r: Val,
        p: Val,
        f: Val,
    ) -> R<(Val, Val, Val, Val)> {
        let m_ty = self.tm("[Q] (pi (_ Q) (sort F 0))", &[q_ty], &[])?;
        let is_set_ty = self.mk_is_set(q_ty, p)?;
        let f_ty = self.tm("[Q A P] (pi (a A) (app P (#A1 Q a)))", &[q_ty, a, p], &[])?;
        let feq_ty = self.tm(
            "[Q A R P f] (pi (a A) (pi (b A) (pi (rel (app (app R a) b)) (path (i. (app P (#A2 Q a b rel i))) (app f a) (app f b)))))",
            &[q_ty, a, r, p, f],
            &[],
        )?;
        Ok((m_ty, is_set_ty, f_ty, feq_ty))
    }

    pub fn pt_rec_tys(&mut self, t_ty: Val, a: Val, p: Val) -> R<(Val, Val, Val)> {
        let m_ty = self.tm("[T] (pi (_ T) (sort F 0))", &[t_ty], &[])?;
        let is_prop_ty = self.mk_is_prop(t_ty, p)?;
        let f_ty = self.tm("[T A P] (pi (a A) (app P (#A6 T a)))", &[t_ty, a, p], &[])?;
        Ok((m_ty, is_prop_ty, f_ty))
    }

    pub fn im_bisim_tys(
        &mut self,
        i_ty: Val,
        a: Val,
        b: Val,
        r: Val,
        rel: Val,
        bh: Val,
    ) -> R<(Val, Val, Val)> {
        let lv = Self::mk_empty_lv();
        let rel_cod = self.mk_bclo(BClo::ImRelCod, alloc::vec![i_ty, a, b, r], &lv)?;
        let Some(V::Lam(rel_c)) = self.v(rel_cod) else {
            return self.bad();
        };
        let rel_ty = self.mk(V::Pi(i_ty, rel_c))?;
        let bh_cod = self.mk_bclo(BClo::ImBhCod1, alloc::vec![i_ty, a, b, r, rel], &lv)?;
        let Some(V::Lam(bh_c)) = self.v(bh_cod) else {
            return self.bad();
        };
        let bh_ty = self.mk(V::Pi(i_ty, bh_c))?;
        let bt_cod = self.mk_bclo(BClo::ImBtCod1, alloc::vec![i_ty, a, b, r, rel, bh], &lv)?;
        let Some(V::Lam(bt_c)) = self.v(bt_cod) else {
            return self.bad();
        };
        let bt_ty = self.mk(V::Pi(i_ty, bt_c))?;
        Ok((rel_ty, bh_ty, bt_ty))
    }

    fn conv_ne(&mut self, l: u32, a: Val, b: Val) -> R<Option<Val>> {
        rec_op!(self, {
            let (Some(V::Neu(ta, na)), Some(V::Neu(_, nb))) = (self.v(a), self.v(b)) else {
                return Ok(None);
            };
            let (Some(V::Ne(x)), Some(V::Ne(y))) = (self.v(na), self.v(nb)) else {
                return Ok(None);
            };
            ret_if!(
                x.0 != y.0 || x.1 != y.1 || x.2 != y.2 || x.3.len() != y.3.len(),
                Ok(None)
            );
            let (p, q, op) = (&x.3, &y.3, x.0);
            if op == 6 {
                bail!(Some(ft) = self.conv_scrut(l, p[0], q[0])?, Ok(None));
                bail!(Some(V::Pi(d, _)) = self.whnf_v(ft)?, Ok(None));
                ret_if!(!self.conv(l, d, p[1], q[1])?, Ok(None));
                return Ok(Some(ta));
            }
            ret_if!(matches!(op, 1 | 2), Ok(Some(ta)));
            match op {
                0x8F => {
                    bail!(Some(pt) = self.conv_scrut(l, p[0], q[0])?, Ok(None));
                    bail!(Some(V::Path(..)) = self.whnf_v(pt)?, Ok(None));
                    ret_if!(self.ev_i(p[1])? != self.ev_i(q[1])?, Ok(None));
                    return Ok(Some(ta));
                }
                0x90 => {
                    ret_if!(self.ev_f(p[1])? != self.ev_f(q[1])?, Ok(None));
                    let eq_f = self.with_dim(|this, i_at| {
                        let a1 = this.apply_iclo(p[0], i_at)?;
                        let a2 = this.apply_iclo(q[0], i_at)?;
                        this.conv(l, this.s0, a1, a2)
                    })?;
                    ret_if!(!eq_f, Ok(None));
                    let ty0 = self.apply_iclo(p[0], IZERO)?;
                    ret_if!(!self.conv(l, ty0, p[2], q[2])?, Ok(None));
                    return Ok(Some(ta));
                }
                0x94 | 0x96 | 0xAA | 0xAB => {
                    bail!(Some(_) = self.conv_scrut(l, p[0], q[0])?, Ok(None));
                    return Ok(Some(ta));
                }
                0x9C => {
                    bail!(Some(pt) = self.conv_scrut(l, p[4], q[4])?, Ok(None));
                    bail!(
                        Some(V::Pushout(ca, cb, cc, cf, cg)) = self.whnf_v(pt)?,
                        Ok(None)
                    );
                    let (mt, flt, frt, fpt) =
                        self.po_rec_tys(pt, ca, cb, cc, cf, cg, p[0], p[1], p[2])?;
                    ret_if!(
                        !self.conv(l, mt, p[0], q[0])?
                            || !self.conv(l, flt, p[1], q[1])?
                            || !self.conv(l, frt, p[2], q[2])?
                            || !self.conv(l, fpt, p[3], q[3])?,
                        Ok(None)
                    );
                    return Ok(Some(ta));
                }
                0xA4 => {
                    bail!(Some(qt) = self.conv_scrut(l, p[4], q[4])?, Ok(None));
                    bail!(Some(V::SetQuot(qa, qr)) = self.whnf_v(qt)?, Ok(None));
                    let (mt, ist, ft, feqt) = self.sq_rec_tys(qt, qa, qr, p[0], p[2])?;
                    ret_if!(
                        !self.conv(l, mt, p[0], q[0])?
                            || !self.conv(l, ist, p[1], q[1])?
                            || !self.conv(l, ft, p[2], q[2])?
                            || !self.conv(l, feqt, p[3], q[3])?,
                        Ok(None)
                    );
                    return Ok(Some(ta));
                }
                0xA8 => {
                    bail!(Some(tt) = self.conv_scrut(l, p[3], q[3])?, Ok(None));
                    bail!(Some(V::PropTrunc(pa)) = self.whnf_v(tt)?, Ok(None));
                    let (mt, ipt, ft) = self.pt_rec_tys(tt, pa, p[0])?;
                    ret_if!(
                        !self.conv(l, mt, p[0], q[0])?
                            || !self.conv(l, ipt, p[1], q[1])?
                            || !self.conv(l, ft, p[2], q[2])?,
                        Ok(None)
                    );
                    return Ok(Some(ta));
                }
                _ => {}
            }
            let Some((nm, tys)) = rows(op) else {
                for (j, c) in sig(op).chars().enumerate().take(p.len()) {
                    ret_if!(!self.conv(l, sty(c), p[j], q[j])?, Ok(None));
                }
                return Ok(Some(ta));
            };
            let iw = match op {
                0x22 => self
                    .scrut_ty(p[2])
                    .map(|wt| self.whnf_v(wt))
                    .transpose()?
                    .flatten(),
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
                return Ok(None);
            }
            for h in [true, false] {
                for j in 0..p.len() {
                    let t = tys.get(j).copied().unwrap_or("W");
                    if (t == "H") != h || t == "-" {
                        continue;
                    }
                    let ok = if h {
                        self.conv_scrut(l, p[j], q[j])?.is_some()
                    } else {
                        let ty = self.arg_ty(op, j, &pre, p, &ls, s)?;
                        self.conv(l, ty, p[j], q[j])?
                    };
                    ret_if!(!ok, Ok(None));
                }
            }
            if (0x53..=0x70).contains(&op) {
                self.ax_ty(op, p)?;
            }
            Ok(Some(ta))
        })
    }
}
