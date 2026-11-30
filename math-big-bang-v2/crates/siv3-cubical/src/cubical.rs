//! CHM cubical computation: `Path`, `papp`, `transp`, `hcomp`, `Glue`, Swan `IdF <-> Path`.
use crate::R;
use crate::iface::{FaceVal, IVal};
use crate::nbe::*;
use alloc::rc::Rc;
use alloc::vec::Vec;

impl Chk {
    pub fn do_papp(&mut self, p: Val, r: Val) -> R<Val> {
        rec_op!(self, {
            let rg = core::mem::replace(&mut self.raw_glue, false);
            let p = self.whnf(p)?;
            if r == IZERO || r == IONE {
                match self.v(p) {
                    Some(V::PLam(b_clo)) => {
                        self.raw_glue = rg;
                        let res = self.apply_iclo(b_clo, r);
                        self.raw_glue = false;
                        return res;
                    }
                    Some(V::IMBisimPath(_, _, _, _, x, y, _)) => {
                        return Ok(if r == IZERO { x } else { y });
                    }
                    Some(V::Neu(ty, _)) | Some(V::Sys(ty, _)) => {
                        if let Some(V::Path(_, a0, a1)) = self.whnf_v(ty)? {
                            return Ok(if r == IZERO { a0 } else { a1 });
                        }
                        return self.bad();
                    }
                    _ => return self.bad(),
                }
            }
            match self.v(p) {
                Some(V::PLam(b_clo)) => {
                    self.raw_glue = rg;
                    let res = self.apply_iclo(b_clo, r);
                    self.raw_glue = false;
                    res
                }
                Some(V::IMBisimPath(im, rel, bh, bt, x, y, rxy)) => {
                    self.do_im_bisim_at(im, rel, bh, bt, x, y, rxy, r)
                }
                Some(V::Neu(ty, _)) | Some(V::Sys(ty, _)) => {
                    let Some(V::Path(a_clo, _, _)) = self.whnf_v(ty)? else {
                        return self.bad();
                    };
                    self.raw_glue = rg;
                    let rt = self.apply_iclo(a_clo, r)?;
                    self.raw_glue = false;
                    self.neu(rt, 0x8F, &[p, r])
                }
                _ => self.bad(),
            }
        })
    }

    pub fn hfill(&mut self, ty: Val, phi: FaceVal, u_clo: Val, u0: Val, r: Val) -> R<Val> {
        let lv = Self::mk_empty_lv();
        let pf = self.mk_f(phi.clone())?;
        let r_eq0 = FaceVal::eq0(&self.ev_i(r)?).map_err(|c| self.err(c))?;
        let face = phi.or(&r_eq0).map_err(|c| self.err(c))?;
        let tube = self.mk_biclo(BIClo::HFillTube, alloc::vec![pf, u_clo, u0, r], &lv)?;
        self.do_hcomp(ty, face, tube, u0)
    }

    pub fn comp(
        &mut self,
        a_clo: Val,
        phi_const: FaceVal,
        phi_sys: FaceVal,
        u_clo: Val,
        u0: Val,
    ) -> R<Val> {
        let rg = core::mem::replace(&mut self.raw_glue, false);
        let lv = Self::mk_empty_lv();
        let a1 = self.apply_iclo(a_clo, IONE)?;
        let pf_const = self.mk_f(phi_const.clone())?;
        let tube = self.mk_biclo(BIClo::CompSys, alloc::vec![a_clo, pf_const, u_clo], &lv)?;
        let cap = self.do_transp(a_clo, phi_const, u0)?;
        self.raw_glue = rg;
        let res = self.do_hcomp(a1, phi_sys, tube, cap);
        self.raw_glue = false;
        res
    }

    pub fn mk_sys2(&mut self, ty: Val, f0: FaceVal, t0: Val, f1: FaceVal, t1: Val) -> R<Val> {
        if f0.is_top() {
            return self.force_thk(t0);
        }
        if f1.is_top() {
            return self.force_thk(t1);
        }
        let mut br = Vec::new();
        if !f0.is_bot() {
            br.push((f0, t0));
        }
        if !f1.is_bot() {
            br.push((f1, t1));
        }
        self.mk(V::Sys(ty, Rc::new(br)))
    }

    pub fn mk_sys_many(&mut self, ty: Val, items: Vec<(FaceVal, Val)>) -> R<Val> {
        let mut br = Vec::new();
        for (f, thk) in items {
            if f.is_top() {
                return self.force_thk(thk);
            }
            if !f.is_bot() {
                br.push((f, thk));
            }
        }
        self.mk(V::Sys(ty, Rc::new(br)))
    }

    pub fn do_transp(&mut self, a_clo: Val, phi: FaceVal, u0: Val) -> R<Val> {
        rec_op!(self, {
            if phi.is_top() {
                return Ok(u0);
            }
            let rg = core::mem::replace(&mut self.raw_glue, false);
            need!(self, self.ictx >= 32, 612);
            let lvl = self.ictx;
            let i_at = self.mk_i(IVal::atom(lvl))?;
            self.ictx = lvl + 1;
            let a_i_res = self.apply_iclo_raw_glue(a_clo, i_at);
            self.ictx = lvl;
            let a_i = a_i_res?;
            let lv = Self::mk_empty_lv();
            let pf = self.mk_f(phi.clone())?;
            if matches!(a_i, EMPTY | UNIT | BOOL | NAT | WORD | SLICE | VMS)
                || matches!(self.vr(a_i), Some(V::Sort(0, _)))
            {
                return Ok(u0);
            }
            match self.v(a_i) {
                Some(V::Pi(_, _)) => self.mk_bclo(BClo::TranspPi, alloc::vec![a_clo, pf, u0], &lv),
                Some(V::Sigma(_, _)) => {
                    let fst_u0 = self.proj(9, u0)?;
                    let snd_u0 = self.proj(10, u0)?;
                    let d_clo =
                        self.mk_biclo(BIClo::TranspSigmaDom, alloc::vec![a_clo, IONE], &lv)?;
                    let a_fill_1 = self.do_transp(d_clo, phi.clone(), fst_u0)?;
                    let cod_clo =
                        self.mk_biclo(BIClo::TranspSigmaCod, alloc::vec![a_clo, pf, fst_u0], &lv)?;
                    let snd_1 = self.do_transp(cod_clo, phi, snd_u0)?;
                    self.mk(V::Pair(a_fill_1, snd_1))
                }
                Some(V::Lift(_, _, _)) => {
                    let b_clo = self.mk_biclo(BIClo::TranspLift, alloc::vec![a_clo], &lv)?;
                    let low = self.proj(0x0D, u0)?;
                    let inner = self.do_transp(b_clo, phi, low)?;
                    self.mk(V::Li(inner))
                }
                Some(V::Path(_, _, _)) => {
                    let body =
                        self.mk_biclo(BIClo::TranspPathLam, alloc::vec![a_clo, pf, u0], &lv)?;
                    self.mk(V::PLam(body))
                }
                Some(V::Glue(_, phi_i, _, _)) => {
                    let phi_all = phi_i.forall_dim(lvl);
                    let g_clo = self.mk(V::IClo(IClo::BindDim(a_i, lvl)))?;
                    self.transp_glue(g_clo, phi, phi_all, u0)
                }
                Some(V::Id(false, _, _, _)) => {
                    let wu0 = self.whnf(u0)?;
                    let (psi0, p0) = match self.v(wu0) {
                        Some(V::Refl(false, a0)) => {
                            let rp_c = self.mk_iclo_const(a0)?;
                            (FaceVal::top(), self.mk(V::PLam(rp_c))?)
                        }
                        Some(V::IdBox(_, _, _, psi0, p0)) => (psi0, p0),
                        Some(V::Neu(..)) | Some(V::HComp(..)) | Some(V::Sys(..)) => {
                            let a1 = self.apply_iclo(a_clo, IONE)?;
                            return self.neu(a1, 0x90, &[a_clo, pf, wu0]);
                        }
                        _ => return self.bad(),
                    };
                    let a1_r = self.apply_iclo(a_clo, IONE)?;
                    let a_clo1 = self.whnf(a1_r)?;
                    let Some(V::Id(false, a1, x1, y1)) = self.v(a_clo1) else {
                        return self.bad();
                    };
                    let p_line = self.mk_biclo(BIClo::IdTranspLine, alloc::vec![a_clo], &lv)?;
                    let p1 = self.do_transp(p_line, phi.clone(), p0)?;
                    let res_phi = phi.and(&psi0).map_err(|c| self.err(c))?;
                    self.do_id_box(a1, x1, y1, res_phi, p1)
                }
                Some(V::Iw(..)) => self.transp_iw(a_clo, phi, u0),
                Some(V::Pushout(..)) => self.do_po_transp(a_clo, phi, u0),
                Some(V::SetQuot(..)) => self.do_sq_transp(a_clo, phi, u0),
                Some(V::PropTrunc(..)) => self.do_pt_transp(a_clo, phi, u0),
                Some(V::IM(..)) => self.mk(V::TranspIM(a_clo, phi, u0)),
                Some(V::Neu(..)) => {
                    self.raw_glue = rg;
                    let a1 = self.apply_iclo(a_clo, IONE)?;
                    self.raw_glue = false;
                    let wu0 = self.whnf(u0)?;
                    self.neu(a1, 0x90, &[a_clo, pf, wu0])
                }
                _ => self.bad(),
            }
        })
    }

    fn transp_iw(&mut self, a_clo: Val, phi: FaceVal, u0: Val) -> R<Val> {
        let wu0 = self.whnf(u0)?;
        let lv = Self::mk_empty_lv();
        let pf = self.mk_f(phi.clone())?;
        match self.v(wu0) {
            Some(V::Sup(_, a0, cf0, ci0)) => {
                let a1_dom = self.mk_biclo(BIClo::IWADom, alloc::vec![a_clo], &lv)?;
                let a1 = self.do_transp(a1_dom, phi.clone(), a0)?;
                let chfin_line = self.mk_biclo(BIClo::IWChFin, alloc::vec![a_clo, pf, a0], &lv)?;
                let cf1 = self.do_transp(chfin_line, phi.clone(), cf0)?;
                let chinf_line = self.mk_biclo(BIClo::IWChInf, alloc::vec![a_clo, pf, a0], &lv)?;
                let ci1 = self.do_transp(chinf_line, phi, ci0)?;
                let iw1_r = self.apply_iclo(a_clo, IONE)?;
                let iw1 = self.whnf(iw1_r)?;
                self.mk(V::Sup(iw1, a1, cf1, ci1))
            }
            Some(V::HComp(_, psi, u_tube, b0)) => {
                let iw1_r = self.apply_iclo(a_clo, IONE)?;
                let iw1 = self.whnf(iw1_r)?;
                let tu = self.mk_biclo(BIClo::IWTranspU, alloc::vec![a_clo, pf, u_tube], &lv)?;
                let tb0 = self.do_transp(a_clo, phi, b0)?;
                self.do_hcomp(iw1, psi, tu, tb0)
            }
            Some(V::Neu(..)) | Some(V::Sys(..)) => {
                let iw1 = self.apply_iclo(a_clo, IONE)?;
                self.neu(iw1, 0x90, &[a_clo, pf, wu0])
            }
            _ => self.bad(),
        }
    }

    pub fn extract_glue(&mut self, a_clo: Val, r: Val) -> R<(Val, FaceVal, Val, Val)> {
        let g = self.apply_iclo_raw_glue(a_clo, r)?;
        match self.v(g) {
            Some(V::Glue(a, phi, t_thk, e_thk)) => Ok((a, phi, t_thk, e_thk)),
            _ => {
                let t_thk = self.mk_thk_val(g)?;
                let e = self.mk_id_equiv(g)?;
                let e_thk = self.mk_thk_val(e)?;
                Ok((g, FaceVal::top(), t_thk, e_thk))
            }
        }
    }

    fn transp_glue(&mut self, a_clo: Val, psi: FaceVal, phi_all: FaceVal, u0: Val) -> R<Val> {
        let lv = Self::mk_empty_lv();
        if phi_all.is_top() {
            let t_clo = self.mk_biclo(BIClo::GlueT, alloc::vec![a_clo], &lv)?;
            return self.do_transp(t_clo, psi, u0);
        }
        let (_, phi0, _, e0_thk) = self.extract_glue(a_clo, IZERO)?;
        let a0 = if phi0.is_top() {
            let e0 = self.force_thk(e0_thk)?;
            let f0 = self.proj(9, e0)?;
            self.apply(f0, u0)?
        } else {
            self.do_unglue(u0)?
        };
        let a_line = self.mk_biclo(BIClo::GlueA, alloc::vec![a_clo], &lv)?;
        let a1 = self.do_transp(a_line, psi.clone(), a0)?;
        let pf_psi = self.mk_f(psi.clone())?;
        let pf_all = self.mk_f(phi_all.clone())?;
        let a1_face = psi.or(&phi_all).map_err(|c| self.err(c))?;
        let a1_tube = self.mk_biclo(
            BIClo::GlueTranspA1Tube,
            alloc::vec![a_clo, pf_psi, pf_all, a0, u0],
            &lv,
        )?;
        let (a1_ty, phi1, t1_thk, e1_thk) = self.extract_glue(a_clo, IONE)?;
        let a1_prime = self.do_hcomp(a1_ty, a1_face, a1_tube, a1)?;
        let pf_phi1 = self.mk_f(phi1.clone())?;
        let (t1_thk_res, alpha_thk) = if phi1.is_top() {
            let (t1, alpha) = self.glue_transp_fiber(
                a_clo,
                e1_thk,
                psi.clone(),
                phi_all.clone(),
                u0,
                a0,
                a1_prime,
            )?;
            (self.mk_thk_val(t1)?, self.mk_thk_val(alpha)?)
        } else {
            (
                self.mk_bthk(
                    BThk::GlueTranspT1,
                    alloc::vec![a_clo, e1_thk, pf_psi, pf_all, u0, a0, a1_prime],
                    &lv,
                )?,
                self.mk_bthk(
                    BThk::GlueTranspAlpha,
                    alloc::vec![a_clo, e1_thk, pf_psi, pf_all, u0, a0, a1_prime],
                    &lv,
                )?,
            )
        };
        let a2_face = phi1.or(&psi).map_err(|c| self.err(c))?;
        let a2_tube = self.mk_biclo(
            BIClo::GlueTranspA2Tube,
            alloc::vec![pf_phi1, alpha_thk, pf_psi, a0],
            &lv,
        )?;
        let a1_double = self.do_hcomp(a1_ty, a2_face, a2_tube, a1_prime)?;
        self.do_glue_intro(a1_ty, phi1, t1_thk, e1_thk, t1_thk_res, a1_double)
    }

    #[allow(clippy::too_many_arguments)]
    fn glue_transp_fiber(
        &mut self,
        a_clo: Val,
        e1_thk: Val,
        psi: FaceVal,
        phi_all: FaceVal,
        u0: Val,
        a0: Val,
        a1_prime: Val,
    ) -> R<(Val, Val)> {
        let lv = Self::mk_empty_lv();
        let e1 = self.force_thk(e1_thk)?;
        let f1 = self.proj(9, e1)?;
        let snd_e1 = self.proj(10, e1)?;
        let cf = self.apply(snd_e1, a1_prime)?;
        let center = self.proj(9, cf)?;
        let contr = self.proj(10, cf)?;
        let (a1_ty, _, t1_ty, _) = self.extract_glue(a_clo, IONE)?;
        let t1_ty_v = self.force_thk(t1_ty)?;
        let fib_ty = self.tm(
            "[T A f a] (sigma (t T) (path (_. A) (app f t) a))",
            &[t1_ty_v, a1_ty, f1, a1_prime],
            &[],
        )?;
        let pf_psi = self.mk_f(psi.clone())?;
        let pf_all = self.mk_f(phi_all.clone())?;
        let face = psi.or(&phi_all).map_err(|c| self.err(c))?;
        let tube = self.mk_biclo(
            BIClo::GlueTranspFib,
            alloc::vec![contr, fib_ty, pf_psi, pf_all, u0, a0, a_clo, f1],
            &lv,
        )?;
        let res = self.do_hcomp(fib_ty, face, tube, center)?;
        Ok((self.proj(9, res)?, self.proj(10, res)?))
    }

    pub fn do_hcomp(&mut self, ty: Val, phi: FaceVal, u_clo: Val, u0: Val) -> R<Val> {
        rec_op!(self, {
            if phi.is_top() {
                return self.apply_iclo(u_clo, IONE);
            }
            let rg = core::mem::replace(&mut self.raw_glue, false);
            let wty = self.whnf(ty)?;
            if wty == UNIT {
                return Ok(TT);
            }
            let lv = Self::mk_empty_lv();
            let pf = self.mk_f(phi.clone())?;
            match wty {
                EMPTY | BOOL | NAT | WORD | SLICE | VMS => {
                    if phi.is_bot() {
                        Ok(u0)
                    } else {
                        self.mk(V::HComp(wty, phi, u_clo, u0))
                    }
                }
                _ => match self.v(wty) {
                    Some(V::Pi(_, c)) => {
                        let lam_c = self.mk(V::Lam(c))?;
                        self.mk_bclo(BClo::HCompPi, alloc::vec![lam_c, pf, u_clo, u0], &lv)
                    }
                    Some(V::Sigma(d, c)) => {
                        let fst_u0 = self.proj(9, u0)?;
                        let snd_u0 = self.proj(10, u0)?;
                        let fst_tube =
                            self.mk_biclo(BIClo::TranspSigmaDom, alloc::vec![u_clo], &lv)?;
                        let a_fill_1 = self.do_hcomp(d, phi.clone(), fst_tube, fst_u0)?;
                        let lam_c = self.mk(V::Lam(c))?;
                        let cod_clo = self.mk_biclo(
                            BIClo::HCompSigmaCod,
                            alloc::vec![lam_c, d, pf, fst_tube, fst_u0],
                            &lv,
                        )?;
                        let snd_tube =
                            self.mk_biclo(BIClo::HCompSigmaSnd, alloc::vec![u_clo], &lv)?;
                        let snd_1 = self.comp(cod_clo, FaceVal::bot(), phi, snd_tube, snd_u0)?;
                        self.mk(V::Pair(a_fill_1, snd_1))
                    }
                    Some(V::Lift(_, _, b)) => {
                        let low_clo = self.mk_biclo(BIClo::HCompLower, alloc::vec![u_clo], &lv)?;
                        let low_u0 = self.proj(0x0D, u0)?;
                        let res = self.do_hcomp(b, phi, low_clo, low_u0)?;
                        self.mk(V::Li(res))
                    }
                    Some(V::Path(b_line, b0, b1)) => {
                        let lam_body = self.mk_biclo(
                            BIClo::HCompPathLam,
                            alloc::vec![b_line, pf, u_clo, u0, b0, b1],
                            &lv,
                        )?;
                        self.mk(V::PLam(lam_body))
                    }
                    Some(V::Sort(0, _)) => {
                        let t_thk = self.mk_bthk(BThk::HCompSortU1, alloc::vec![u_clo], &lv)?;
                        let e_thk = self.mk_bthk(BThk::HCompSortEquiv, alloc::vec![u_clo], &lv)?;
                        self.do_glue_ty(u0, phi, t_thk, e_thk, rg)
                    }
                    Some(V::Glue(a_g, phi_g, t_g, e_g)) => {
                        self.hcomp_glue(a_g, phi_g, t_g, e_g, phi, u_clo, u0)
                    }
                    Some(V::Id(false, a_id, x_id, y_id)) => {
                        self.hcomp_idf(wty, a_id, x_id, y_id, phi, u_clo, u0)
                    }
                    Some(V::Iw(..))
                    | Some(V::Pushout(..))
                    | Some(V::SetQuot(..))
                    | Some(V::PropTrunc(..))
                    | Some(V::IM(..))
                    | Some(V::Neu(..)) => self.mk(V::HComp(wty, phi, u_clo, u0)),
                    _ => self.bad(),
                },
            }
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn hcomp_glue(
        &mut self,
        a_g: Val,
        phi_g: FaceVal,
        t_g: Val,
        e_g: Val,
        psi: FaceVal,
        u_clo: Val,
        u0: Val,
    ) -> R<Val> {
        let lv = Self::mk_empty_lv();
        let pf_psi = self.mk_f(psi.clone())?;
        let pf_phi = self.mk_f(phi_g.clone())?;
        let t1_thk = if phi_g.is_top() {
            let t_ty = self.force_thk(t_g)?;
            let t1 = self.do_hcomp(t_ty, psi.clone(), u_clo, u0)?;
            self.mk_thk_val(t1)?
        } else {
            self.mk_bthk(BThk::GlueHCompT1, alloc::vec![t_g, pf_psi, u_clo, u0], &lv)?
        };
        let a_face = phi_g.or(&psi).map_err(|c| self.err(c))?;
        let a_tube = self.mk_biclo(
            BIClo::GlueHCompATube,
            alloc::vec![pf_phi, t_g, e_g, pf_psi, u_clo, u0],
            &lv,
        )?;
        let a_u0 = self.do_unglue(u0)?;
        let a1 = self.do_hcomp(a_g, a_face, a_tube, a_u0)?;
        self.do_glue_intro(a_g, phi_g, t_g, e_g, t1_thk, a1)
    }

    #[allow(clippy::too_many_arguments)]
    fn hcomp_idf(
        &mut self,
        wty: Val,
        a_id: Val,
        x_id: Val,
        y_id: Val,
        phi: FaceVal,
        u_clo: Val,
        u0: Val,
    ) -> R<Val> {
        let lv = Self::mk_empty_lv();
        let u1_raw = if phi.is_bot() {
            None
        } else {
            Some(self.apply_iclo(u_clo, IONE)?)
        };
        let mut psi_res = FaceVal::bot();
        if let Some(u1) = u1_raw {
            for &cube in &phi.0 {
                let u1_c = self.act_val(u1, cube)?;
                let wu1_c = self.whnf(u1_c)?;
                let psi_c = match self.v(wu1_c) {
                    Some(V::Refl(false, _)) => FaceVal::top(),
                    Some(V::IdBox(_, _, _, psi_c, _)) => psi_c,
                    _ => return self.mk(V::HComp(wty, phi, u_clo, u0)),
                };
                let c_face = FaceVal(alloc::vec![cube]);
                let conj = c_face.and(&psi_c).map_err(|c| self.err(c))?;
                psi_res = psi_res.or(&conj).map_err(|c| self.err(c))?;
            }
        }
        let path_ty = self.mk_const_path(a_id, x_id, y_id)?;
        let unbox_clo = self.mk_biclo(BIClo::IdHCompUnbox, alloc::vec![u_clo], &lv)?;
        let unbox_u0 = self.do_id_unbox(u0)?;
        let p_res = self.do_hcomp(path_ty, phi, unbox_clo, unbox_u0)?;
        self.do_id_box(a_id, x_id, y_id, psi_res, p_res)
    }

    pub fn do_glue_ty(
        &mut self,
        a_ty: Val,
        phi: FaceVal,
        t_thk: Val,
        e_thk: Val,
        rg: bool,
    ) -> R<Val> {
        rec_op!(self, {
            if !rg && phi.is_top() {
                self.force_thk(t_thk)
            } else {
                self.mk(V::Glue(a_ty, phi, t_thk, e_thk))
            }
        })
    }

    pub fn do_glue_intro(
        &mut self,
        a_ty: Val,
        phi: FaceVal,
        t_thk: Val,
        e_thk: Val,
        vt_thk: Val,
        a_val: Val,
    ) -> R<Val> {
        rec_op!(self, {
            if phi.is_top() {
                self.force_thk(vt_thk)
            } else {
                self.mk(V::GlueIntro(a_ty, phi, t_thk, e_thk, vt_thk, a_val))
            }
        })
    }

    pub fn do_unglue(&mut self, g: Val) -> R<Val> {
        rec_op!(self, {
            let wg = self.whnf(g)?;
            match self.v(wg) {
                Some(V::GlueIntro(_, _, _, _, _, a_val)) => Ok(a_val),
                Some(V::Neu(ty, _)) | Some(V::Sys(ty, _)) => {
                    let Some(V::Glue(a_ty, phi, _, e_thk)) = self.whnf_v(ty)? else {
                        return self.bad();
                    };
                    if phi.is_top() {
                        let e = self.force_thk(e_thk)?;
                        let f = self.proj(9, e)?;
                        self.apply(f, wg)
                    } else {
                        let pf = self.mk_f(phi)?;
                        self.neu(a_ty, 0x94, &[wg, pf, e_thk])
                    }
                }
                _ => self.bad(),
            }
        })
    }

    pub fn do_id_box(&mut self, a: Val, x: Val, y: Val, phi: FaceVal, p: Val) -> R<Val> {
        rec_op!(self, {
            if phi.is_top() {
                self.mk(V::Refl(false, x))
            } else {
                self.mk(V::IdBox(a, x, y, phi, p))
            }
        })
    }

    pub fn do_id_unbox(&mut self, q: Val) -> R<Val> {
        rec_op!(self, {
            let wq = self.whnf(q)?;
            match self.v(wq) {
                Some(V::Refl(false, a)) => {
                    let c = self.mk_iclo_const(a)?;
                    self.mk(V::PLam(c))
                }
                Some(V::IdBox(_, _, _, _, p)) => Ok(p),
                Some(V::Neu(ty, _)) | Some(V::HComp(ty, ..)) | Some(V::Sys(ty, _)) => {
                    let Some(V::Id(false, a_ty, x, y)) = self.whnf_v(ty)? else {
                        return self.bad();
                    };
                    let pt = self.mk_const_path(a_ty, x, y)?;
                    self.neu(pt, 0x96, &[wq])
                }
                _ => self.bad(),
            }
        })
    }

    pub fn do_j_f_box(
        &mut self,
        a_ty: Val,
        a: Val,
        p_mot: Val,
        d: Val,
        phi: FaceVal,
        p_path: Val,
    ) -> R<Val> {
        let lv = Self::mk_empty_lv();
        let pf = self.mk_f(phi.clone())?;
        let line = self.mk_biclo(
            BIClo::SwanJLine,
            alloc::vec![p_path, p_mot, a_ty, a, pf],
            &lv,
        )?;
        self.do_transp(line, phi, d)
    }

    pub fn apply_bclo(&mut self, kind: BClo, args: &[Val], lv: &Lv, arg: Val) -> R<Val> {
        match kind {
            BClo::TranspPi => {
                let (a_clo, pf, u0) = (args[0], args[1], args[2]);
                let phi = self.ev_f(pf)?;
                let d_clo =
                    self.mk_biclo(BIClo::TranspPiFill, alloc::vec![a_clo, IZERO, arg], lv)?;
                let x0 = self.do_transp(d_clo, phi.clone(), arg)?;
                let cod_clo = self.mk_biclo(BIClo::TranspPiCod, alloc::vec![a_clo, pf, arg], lv)?;
                let u0_x0 = self.apply(u0, x0)?;
                self.do_transp(cod_clo, phi, u0_x0)
            }
            BClo::HCompPi => {
                let (lam_c, pf, u_clo, u0) = (args[0], args[1], args[2], args[3]);
                let phi = self.ev_f(pf)?;
                let ty_x = self.apply(lam_c, arg)?;
                let u_x = self.mk_biclo(BIClo::PApp, alloc::vec![u_clo, arg], lv)?;
                let u0_x = self.apply(u0, arg)?;
                self.do_hcomp(ty_x, phi, u_x, u0_x)
            }
            _ => self.hits_bclo(kind, args, lv, arg),
        }
    }

    pub fn apply_biclo(&mut self, kind: BIClo, args: &[Val], lv: &Lv, r: Val) -> R<Val> {
        let rg = core::mem::replace(&mut self.raw_glue, false);
        match kind {
            BIClo::HFill => self.hfill(args[0], self.ev_f(args[1])?, args[2], args[3], r),
            BIClo::HFillTube => {
                let (pf, u_clo, u0, r0) = (args[0], args[1], args[2], args[3]);
                let f0 = self.ev_f(pf)?;
                let f1 = FaceVal::eq0(&self.ev_i(r0)?).map_err(|c| self.err(c))?;
                let t0 = self.mk_bthk(BThk::HFillU, alloc::vec![u_clo, r0, r], lv)?;
                let t1 = self.mk_thk_val(u0)?;
                self.mk_sys2(self.s0, f0, t0, f1, t1)
            }
            BIClo::CompSys => {
                let (a_clo, pf_const, u_clo) = (args[0], args[1], args[2]);
                let f_const = self.ev_f(pf_const)?;
                let f_eq1 = FaceVal::eq1(&self.ev_i(r)?).map_err(|c| self.err(c))?;
                let phi = f_const.or(&f_eq1).map_err(|c| self.err(c))?;
                let shifted = self.mk_biclo(BIClo::ShiftOr, alloc::vec![a_clo, r], lv)?;
                let u_r = self.apply_iclo(u_clo, r)?;
                self.do_transp(shifted, phi, u_r)
            }
            BIClo::ShiftOr | BIClo::ShiftAnd => {
                let iv0 = self.ev_i(args[1])?;
                let rv = self.ev_i(r)?;
                let comb = match kind {
                    BIClo::ShiftOr => iv0.imax(&rv),
                    _ => iv0.imin(&rv),
                }
                .map_err(|c| self.err(c))?;
                let cv = self.mk_i(comb)?;
                self.raw_glue = rg;
                let res = self.apply_iclo(args[0], cv);
                self.raw_glue = false;
                res
            }
            BIClo::Rev => {
                let rv = self.ev_i(r)?.irev().map_err(|c| self.err(c))?;
                let cr = self.mk_i(rv)?;
                self.raw_glue = rg;
                let res = self.apply_iclo(args[0], cr);
                self.raw_glue = false;
                res
            }
            BIClo::TranspPiFill => {
                let (a_clo, i_val, _) = (args[0], args[1], args[2]);
                let iv = self.ev_i(i_val)?;
                let rv = self.ev_i(r)?.irev().map_err(|c| self.err(c))?;
                let arg_i = self.mk_i(iv.imax(&rv).map_err(|c| self.err(c))?)?;
                let pi_r = self.apply_iclo(a_clo, arg_i)?;
                let pi_v = self.whnf(pi_r)?;
                match self.v(pi_v) {
                    Some(V::Pi(d, _)) => Ok(d),
                    _ => self.bad(),
                }
            }
            BIClo::TranspPiCod => {
                let (a_clo, pf, x1) = (args[0], args[1], args[2]);
                let phi = self.ev_f(pf)?;
                let f1 = FaceVal::eq1(&self.ev_i(r)?).map_err(|c| self.err(c))?;
                let phi_i = phi.or(&f1).map_err(|c| self.err(c))?;
                let d_clo = self.mk_biclo(BIClo::TranspPiFill, alloc::vec![a_clo, r, x1], lv)?;
                let x_i = self.do_transp(d_clo, phi_i, x1)?;
                let pi_r = self.apply_iclo(a_clo, r)?;
                let pi_v = self.whnf(pi_r)?;
                match self.v(pi_v) {
                    Some(V::Pi(_, c)) => self.apply_clo(&c, x_i),
                    _ => self.bad(),
                }
            }
            BIClo::TranspSigmaDom => {
                if args.len() == 1 {
                    let w = self.apply_iclo(args[0], r)?;
                    self.proj(9, w)
                } else {
                    let (a_clo, i_val) = (args[0], args[1]);
                    let iv = self.ev_i(i_val)?;
                    let rv = self.ev_i(r)?;
                    let arg_i = self.mk_i(iv.imin(&rv).map_err(|c| self.err(c))?)?;
                    let sg_r = self.apply_iclo(a_clo, arg_i)?;
                    let sg_v = self.whnf(sg_r)?;
                    match self.v(sg_v) {
                        Some(V::Sigma(d, _)) => Ok(d),
                        _ => self.bad(),
                    }
                }
            }
            BIClo::TranspSigmaCod => {
                let (a_clo, pf, fst_u0) = (args[0], args[1], args[2]);
                let phi = self.ev_f(pf)?;
                let f0 = FaceVal::eq0(&self.ev_i(r)?).map_err(|c| self.err(c))?;
                let d_clo = self.mk_biclo(BIClo::TranspSigmaDom, alloc::vec![a_clo, r], lv)?;
                let a_fill_i =
                    self.do_transp(d_clo, phi.or(&f0).map_err(|c| self.err(c))?, fst_u0)?;
                let sg_r = self.apply_iclo(a_clo, r)?;
                let sg_v = self.whnf(sg_r)?;
                match self.v(sg_v) {
                    Some(V::Sigma(_, c)) => self.apply_clo(&c, a_fill_i),
                    _ => self.bad(),
                }
            }
            BIClo::TranspLift => {
                let lv_r = self.apply_iclo(args[0], r)?;
                let lv_v = self.whnf(lv_r)?;
                match self.v(lv_v) {
                    Some(V::Lift(_, _, b)) => Ok(b),
                    _ => self.bad(),
                }
            }
            BIClo::TranspPathLine => {
                let pv_r = self.apply_iclo(args[0], r)?;
                let pv = self.whnf(pv_r)?;
                match self.v(pv) {
                    Some(V::Path(b_line, _, _)) => self.apply_iclo(b_line, args[1]),
                    _ => self.bad(),
                }
            }
            BIClo::TranspPathTube => {
                let (a_clo, pf, u0, j_val) = (args[0], args[1], args[2], args[3]);
                let phi = self.ev_f(pf)?;
                let jv = self.ev_i(j_val)?;
                let j0 = FaceVal::eq0(&jv).map_err(|c| self.err(c))?;
                let j1 = FaceVal::eq1(&jv).map_err(|c| self.err(c))?;
                let t_phi = self.mk_bthk(BThk::TranspPathU0, alloc::vec![u0, j_val], lv)?;
                let t_j0 = self.mk_bthk(BThk::TranspPathB0, alloc::vec![a_clo, r], lv)?;
                let t_j1 = self.mk_bthk(BThk::TranspPathB1, alloc::vec![a_clo, r], lv)?;
                self.mk_sys_many(self.s0, alloc::vec![(phi, t_phi), (j0, t_j0), (j1, t_j1)])
            }
            BIClo::TranspPathLam => {
                let (a_clo, pf, u0) = (args[0], args[1], args[2]);
                let phi = self.ev_f(pf)?;
                let jv = self.ev_i(r)?;
                let j0 = FaceVal::eq0(&jv).map_err(|c| self.err(c))?;
                let j1 = FaceVal::eq1(&jv).map_err(|c| self.err(c))?;
                let phi_sys = phi
                    .or(&j0)
                    .map_err(|c| self.err(c))?
                    .or(&j1)
                    .map_err(|c| self.err(c))?;
                let b_line = self.mk_biclo(BIClo::TranspPathLine, alloc::vec![a_clo, r], lv)?;
                let tube =
                    self.mk_biclo(BIClo::TranspPathTube, alloc::vec![a_clo, pf, u0, r], lv)?;
                let cap = self.do_papp(u0, r)?;
                self.comp(b_line, phi, phi_sys, tube, cap)
            }
            BIClo::HCompPathTube => {
                let (pf, u_clo, b0, b1, j_val) = (args[0], args[1], args[2], args[3], args[4]);
                let phi = self.ev_f(pf)?;
                let jv = self.ev_i(j_val)?;
                let j0 = FaceVal::eq0(&jv).map_err(|c| self.err(c))?;
                let j1 = FaceVal::eq1(&jv).map_err(|c| self.err(c))?;
                let t_phi = self.mk_bthk(BThk::HCompPathU, alloc::vec![u_clo, r, j_val], lv)?;
                let t_j0 = self.mk_thk_val(b0)?;
                let t_j1 = self.mk_thk_val(b1)?;
                self.mk_sys_many(self.s0, alloc::vec![(phi, t_phi), (j0, t_j0), (j1, t_j1)])
            }
            BIClo::HCompPathLam => {
                let (b_line, pf, u_clo, u0, b0, b1) =
                    (args[0], args[1], args[2], args[3], args[4], args[5]);
                let phi = self.ev_f(pf)?;
                let jv = self.ev_i(r)?;
                let j0 = FaceVal::eq0(&jv).map_err(|c| self.err(c))?;
                let j1 = FaceVal::eq1(&jv).map_err(|c| self.err(c))?;
                let face = phi
                    .or(&j0)
                    .map_err(|c| self.err(c))?
                    .or(&j1)
                    .map_err(|c| self.err(c))?;
                let ty = self.apply_iclo(b_line, r)?;
                let tube =
                    self.mk_biclo(BIClo::HCompPathTube, alloc::vec![pf, u_clo, b0, b1, r], lv)?;
                let cap = self.do_papp(u0, r)?;
                self.do_hcomp(ty, face, tube, cap)
            }
            BIClo::HCompSigmaCod => {
                let (lam_c, d, pf, fst_tube, fst_u0) =
                    (args[0], args[1], args[2], args[3], args[4]);
                let phi = self.ev_f(pf)?;
                let a_fill_r = self.hfill(d, phi, fst_tube, fst_u0, r)?;
                self.apply(lam_c, a_fill_r)
            }
            BIClo::HCompSigmaSnd => {
                let w = self.apply_iclo(args[0], r)?;
                self.proj(10, w)
            }
            BIClo::HCompLower => {
                let w = self.apply_iclo(args[0], r)?;
                self.proj(0x0D, w)
            }
            BIClo::HCompSortEquiv => {
                let (b_clo, b0) = (args[0], args[1]);
                let bk = self.apply_iclo(b_clo, r)?;
                self.mk_equiv_ty(b0, bk)
            }
            BIClo::GlueA => {
                let (a_r, _, _, _) = self.extract_glue(args[0], r)?;
                Ok(a_r)
            }
            BIClo::GlueT => {
                let (_, _, t_thk, _) = self.extract_glue(args[0], r)?;
                self.force_thk(t_thk)
            }
            BIClo::GlueTranspA1Tube => {
                let (a_clo, pf_psi, pf_all, a0, u0) = (args[0], args[1], args[2], args[3], args[4]);
                let f_psi = self.ev_f(pf_psi)?;
                let f_all = self.ev_f(pf_all)?;
                let t0 = self.mk_thk_val(a0)?;
                let t1 =
                    self.mk_bthk(BThk::GlueTranspPres, alloc::vec![a_clo, pf_psi, u0, r], lv)?;
                self.mk_sys2(self.s0, f_psi, t0, f_all, t1)
            }
            BIClo::GlueTranspFib => {
                let (contr, fib_ty, pf_psi, pf_all, u0, a0, a_clo, f1) = (
                    args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7],
                );
                let f_psi = self.ev_f(pf_psi)?;
                let f_all = self.ev_f(pf_all)?;
                let rp_a0_c = self.mk_iclo_const(a0)?;
                let rp_a0 = self.mk(V::PLam(rp_a0_c))?;
                let b_psi = self.mk(V::Pair(u0, rp_a0))?;
                let t_psi = self.mk_thk_val(b_psi)?;
                let t_all =
                    self.mk_bthk(BThk::GlueTranspT1P, alloc::vec![a_clo, pf_psi, u0, f1], lv)?;
                let bfib = self.mk_sys2(fib_ty, f_psi, t_psi, f_all, t_all)?;
                let path = self.apply(contr, bfib)?;
                self.do_papp(path, r)
            }
            BIClo::GlueTranspA2Tube => {
                let (pf_phi1, alpha_thk, pf_psi, a0) = (args[0], args[1], args[2], args[3]);
                let f_phi1 = self.ev_f(pf_phi1)?;
                let f_psi = self.ev_f(pf_psi)?;
                let t0 = self.mk_bthk(BThk::GlueTranspAlphaRev, alloc::vec![alpha_thk, r], lv)?;
                let t1 = self.mk_thk_val(a0)?;
                self.mk_sys2(self.s0, f_phi1, t0, f_psi, t1)
            }
            BIClo::GlueHCompATube => {
                let (pf_phi, t_g, e_g, pf_psi, u_clo, u0) =
                    (args[0], args[1], args[2], args[3], args[4], args[5]);
                let f_phi = self.ev_f(pf_phi)?;
                let f_psi = self.ev_f(pf_psi)?;
                let t0 = self.mk_bthk(
                    BThk::GlueHCompFTFill,
                    alloc::vec![t_g, e_g, pf_psi, u_clo, u0, r],
                    lv,
                )?;
                let t1 = self.mk_bthk(BThk::GlueHCompUnglue, alloc::vec![u_clo, r], lv)?;
                self.mk_sys2(self.s0, f_phi, t0, f_psi, t1)
            }
            BIClo::IdTranspLine => {
                let id_r = self.apply_iclo(args[0], r)?;
                let id_v = self.whnf(id_r)?;
                match self.v(id_v) {
                    Some(V::Id(false, a, x, y)) => self.mk_const_path(a, x, y),
                    _ => self.bad(),
                }
            }
            BIClo::IdHCompUnbox => {
                let u_r = self.apply_iclo(args[0], r)?;
                self.do_id_unbox(u_r)
            }
            BIClo::SwanJPath => {
                let (p_val, i_val) = (args[0], args[1]);
                let iv = self.ev_i(i_val)?;
                let kv = self.ev_i(r)?;
                let arg = self.mk_i(iv.imin(&kv).map_err(|c| self.err(c))?)?;
                self.do_papp(p_val, arg)
            }
            BIClo::SwanJLine => {
                let (p_val, p_mot, a_ty, a, pf) = (args[0], args[1], args[2], args[3], args[4]);
                let phi = self.ev_f(pf)?;
                let f0 = FaceVal::eq0(&self.ev_i(r)?).map_err(|c| self.err(c))?;
                let q_phi = phi.or(&f0).map_err(|c| self.err(c))?;
                let y_r = self.do_papp(p_val, r)?;
                let sub_path_clo = self.mk_biclo(BIClo::SwanJPath, alloc::vec![p_val, r], lv)?;
                let sub_path = self.mk(V::PLam(sub_path_clo))?;
                let q_fill = self.do_id_box(a_ty, a, y_r, q_phi, sub_path)?;
                self.app_n(p_mot, &[y_r, q_fill])
            }
            BIClo::IWADom => {
                let iw_r = self.apply_iclo(args[0], r)?;
                let iw_v = self.whnf(iw_r)?;
                let m = self.iw(iw_v)?;
                self.apply(m.0[1], m.0[7])
            }
            BIClo::IWChFin | BIClo::IWChInf => {
                let (a_clo, pf, a0) = (args[0], args[1], args[2]);
                let phi = self.ev_f(pf)?;
                let f0 = FaceVal::eq0(&self.ev_i(r)?).map_err(|c| self.err(c))?;
                let iw_dom = self.mk_biclo(BIClo::IWADom, alloc::vec![a_clo], lv)?;
                let dom_clo = self.mk_biclo(BIClo::ShiftAnd, alloc::vec![iw_dom, r], lv)?;
                let a_r = self.do_transp(dom_clo, phi.or(&f0).map_err(|c| self.err(c))?, a0)?;
                let iw_r = self.apply_iclo(a_clo, r)?;
                let iw_v = self.whnf(iw_r)?;
                let m = self.iw(iw_v)?;
                let tpl = if kind == BIClo::IWChFin {
                    crate::tm::CF_IA
                } else {
                    crate::tm::CI_IA
                };
                self.iw_tm(&m, tpl, &[m.0[7], a_r], &[m.2.clone()])
            }
            BIClo::IWTranspU => {
                let (a_clo, pf, u_tube) = (args[0], args[1], args[2]);
                let phi = self.ev_f(pf)?;
                let ur = self.apply_iclo(u_tube, r)?;
                self.do_transp(a_clo, phi, ur)
            }
            BIClo::PApp => {
                if args.len() == 2 {
                    let f_r = self.apply_iclo(args[0], r)?;
                    self.apply(f_r, args[1])
                } else {
                    self.do_papp(args[0], r)
                }
            }
            _ => self.hits_biclo(kind, args, lv, r),
        }
    }

    pub fn force_bthk(&mut self, kind: BThk, args: &[Val], lv: &Lv) -> R<Val> {
        match kind {
            BThk::HFillU => {
                let (u_clo, r0, j) = (args[0], args[1], args[2]);
                let arg = self.mk_i(
                    self.ev_i(r0)?
                        .imin(&self.ev_i(j)?)
                        .map_err(|c| self.err(c))?,
                )?;
                self.apply_iclo(u_clo, arg)
            }
            BThk::TranspPathU0 => self.do_papp(args[0], args[1]),
            BThk::TranspPathB0 | BThk::TranspPathB1 => {
                let pv_r = self.apply_iclo(args[0], args[1])?;
                let pv = self.whnf(pv_r)?;
                match self.v(pv) {
                    Some(V::Path(_, b0, b1)) => {
                        Ok(if kind == BThk::TranspPathB0 { b0 } else { b1 })
                    }
                    _ => self.bad(),
                }
            }
            BThk::HCompPathU => {
                let u_i = self.apply_iclo(args[0], args[1])?;
                self.do_papp(u_i, args[2])
            }
            BThk::HCompSortU1 => self.apply_iclo(args[0], IONE),
            BThk::HCompSortEquiv => {
                let u_clo = args[0];
                let b_clo = self.mk_biclo(BIClo::Rev, alloc::vec![u_clo], lv)?;
                let b0 = self.apply_iclo(b_clo, IZERO)?;
                let eq_clo = self.mk_biclo(BIClo::HCompSortEquiv, alloc::vec![b_clo, b0], lv)?;
                let id_eq = self.mk_id_equiv(b0)?;
                self.do_transp(eq_clo, FaceVal::bot(), id_eq)
            }
            BThk::GlueTranspPres => {
                let (a_clo, pf_psi, u0, j) = (args[0], args[1], args[2], args[3]);
                let f_psi = self.ev_f(pf_psi)?;
                let jv = self.ev_i(j)?;
                let j0 = FaceVal::eq0(&jv).map_err(|c| self.err(c))?;
                let j1 = FaceVal::eq1(&jv).map_err(|c| self.err(c))?;
                let t_raw = self.mk_biclo(BIClo::GlueT, alloc::vec![a_clo], lv)?;
                let t_line = self.mk_biclo(BIClo::ShiftAnd, alloc::vec![t_raw, j], lv)?;
                let t_mid = self.do_transp(t_line, f_psi.or(&j0).map_err(|c| self.err(c))?, u0)?;
                let (_, _, _, e_j_thk) = self.extract_glue(a_clo, j)?;
                let e_j = self.force_thk(e_j_thk)?;
                let f_j = self.proj(9, e_j)?;
                let ft = self.apply(f_j, t_mid)?;
                let a_raw = self.mk_biclo(BIClo::GlueA, alloc::vec![a_clo], lv)?;
                let a_line = self.mk_biclo(BIClo::ShiftOr, alloc::vec![a_raw, j], lv)?;
                self.do_transp(a_line, f_psi.or(&j1).map_err(|c| self.err(c))?, ft)
            }
            BThk::GlueTranspT1P => {
                let (a_clo, pf_psi, u0, f1) = (args[0], args[1], args[2], args[3]);
                let f_psi = self.ev_f(pf_psi)?;
                let t_clo = self.mk_biclo(BIClo::GlueT, alloc::vec![a_clo], lv)?;
                let t1_p = self.do_transp(t_clo, f_psi, u0)?;
                let ft1 = self.apply(f1, t1_p)?;
                let c = self.mk_iclo_const(ft1)?;
                let rp = self.mk(V::PLam(c))?;
                self.mk(V::Pair(t1_p, rp))
            }
            BThk::GlueTranspT1 | BThk::GlueTranspAlpha => {
                let (a_clo, e1_thk, pf_psi, pf_all, u0, a0, a1_prime) = (
                    args[0], args[1], args[2], args[3], args[4], args[5], args[6],
                );
                let (t1, alpha) = self.glue_transp_fiber(
                    a_clo,
                    e1_thk,
                    self.ev_f(pf_psi)?,
                    self.ev_f(pf_all)?,
                    u0,
                    a0,
                    a1_prime,
                )?;
                Ok(if kind == BThk::GlueTranspT1 {
                    t1
                } else {
                    alpha
                })
            }
            BThk::GlueTranspAlphaRev => {
                let alpha = self.force_thk(args[0])?;
                let r_rev = self.mk_i(self.ev_i(args[1])?.irev().map_err(|c| self.err(c))?)?;
                self.do_papp(alpha, r_rev)
            }
            BThk::GlueHCompT1 => {
                let (t_g, pf_psi, u_clo, u0) = (args[0], args[1], args[2], args[3]);
                let t_ty = self.force_thk(t_g)?;
                self.do_hcomp(t_ty, self.ev_f(pf_psi)?, u_clo, u0)
            }
            BThk::GlueHCompFTFill => {
                let (t_g, e_g, pf_psi, u_clo, u0, j) =
                    (args[0], args[1], args[2], args[3], args[4], args[5]);
                let t_ty = self.force_thk(t_g)?;
                let tf = self.hfill(t_ty, self.ev_f(pf_psi)?, u_clo, u0, j)?;
                let e = self.force_thk(e_g)?;
                let f = self.proj(9, e)?;
                self.apply(f, tf)
            }
            BThk::GlueHCompUnglue => {
                let u_j = self.apply_iclo(args[0], args[1])?;
                self.do_unglue(u_j)
            }
            _ => self.hits_bthk(kind, args, lv),
        }
    }
}
