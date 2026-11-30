//! Higher Inductive Types (`Pushout`, `SetQuot`, `PropTrunc`) and Coinductive `IM`/`IM.bisim`
//! (`2LTT-SILICON-B` section 6).
use crate::R;
use crate::iface::FaceVal;
use crate::nbe::*;
use crate::wire::{Frame, Node};
use alloc::vec::Vec;

impl Chk {
    pub fn eval_hits(
        &mut self,
        f: u32,
        fr: &Frame,
        n: &Node,
        env: u32,
        ienv: u32,
        lv: &Lv,
    ) -> R<Val> {
        let k = |j: usize| fr.kid(n, j);
        let op = n.op;
        let ar = crate::wire::node_arity(n);
        let mut args = Vec::with_capacity(ar);
        for j in 0..ar {
            args.push(self.eval(f, k(j), env, ienv, lv)?);
        }
        match op {
            0x98 => self.mk(V::Pushout(args[0], args[1], args[2], args[3], args[4])),
            0x99 => {
                let pt = self.whnf(args[0])?;
                self.mk(V::PoInl(pt, args[1]))
            }
            0x9A => {
                let pt = self.whnf(args[0])?;
                self.mk(V::PoInr(pt, args[1]))
            }
            0x9B => {
                let pt = self.whnf(args[0])?;
                self.do_po_push(pt, args[1], args[2])
            }
            0x9C => self.do_po_rec(args[0], args[1], args[2], args[3], args[4]),
            0xA0 => self.mk(V::SetQuot(args[0], args[1])),
            0xA1 => {
                let qt = self.whnf(args[0])?;
                self.mk(V::QMk(qt, args[1]))
            }
            0xA2 => {
                let qt = self.whnf(args[0])?;
                self.do_qeq(qt, args[1], args[2], args[3], args[4])
            }
            0xA3 => {
                let qt = self.whnf(args[0])?;
                self.do_qtrunc(qt, args[1], args[2], args[3], args[4], args[5], args[6])
            }
            0xA4 => self.do_setquot_rec(args[0], args[1], args[2], args[3], args[4]),
            0xA5 => self.mk(V::PropTrunc(args[0])),
            0xA6 => {
                let tt = self.whnf(args[0])?;
                self.mk(V::TMk(tt, args[1]))
            }
            0xA7 => {
                let tt = self.whnf(args[0])?;
                self.do_tsquash(tt, args[1], args[2], args[3])
            }
            0xA8 => self.do_proptrunc_rec(args[0], args[1], args[2], args[3]),
            0xA9 => self.mk(V::IM(args[0], args[1], args[2], args[3], args[4])),
            0xAA => self.do_im_head(args[0]),
            0xAB => self.do_im_tail(args[0]),
            0xAC => {
                let it = self.whnf(args[0])?;
                self.mk(V::IMCorec(it, args[1], args[2], args[3], args[4]))
            }
            0xAD => {
                let it = self.whnf(args[0])?;
                self.mk(V::IMBisimPath(
                    it, args[1], args[2], args[3], args[4], args[5], args[6],
                ))
            }
            _ => self.bad(),
        }
    }

    pub fn do_po_push(&mut self, p_ty: Val, c: Val, r: Val) -> R<Val> {
        rec_op!(self, {
            let wp = self.whnf(p_ty)?;
            let Some(V::Pushout(_, _, _, f, g)) = self.v(wp) else {
                return self.bad();
            };
            if r == IZERO {
                let fa = self.apply(f, c)?;
                self.mk(V::PoInl(wp, fa))
            } else if r == IONE {
                let gb = self.apply(g, c)?;
                self.mk(V::PoInr(wp, gb))
            } else {
                self.mk(V::PoPush(wp, c, r))
            }
        })
    }

    pub fn do_po_rec(&mut self, p: Val, fl: Val, fr: Val, fp: Val, x: Val) -> R<Val> {
        let rg = core::mem::replace(&mut self.raw_glue, false);
        let res = rec_op!(self, {
            let wx = self.whnf(x)?;
            let lv = Self::mk_empty_lv();
            match self.v(wx) {
                Some(V::PoInl(_, a)) => {
                    self.raw_glue = rg;
                    self.apply(fl, a)
                }
                Some(V::PoInr(_, b)) => {
                    self.raw_glue = rg;
                    self.apply(fr, b)
                }
                Some(V::PoPush(_, c, r)) => {
                    let path = self.apply(fp, c)?;
                    self.raw_glue = rg;
                    self.do_papp(path, r)
                }
                Some(V::HComp(p_ty, phi, u_clo, u0)) => {
                    let pf = self.mk_f(phi.clone())?;
                    let line =
                        self.mk_biclo(BIClo::AppHFill, alloc::vec![p, p_ty, pf, u_clo, u0], &lv)?;
                    let tube =
                        self.mk_biclo(BIClo::PoRecU, alloc::vec![p, fl, fr, fp, u_clo], &lv)?;
                    let rec_u0 = self.do_po_rec(p, fl, fr, fp, u0)?;
                    self.raw_glue = rg;
                    self.comp(line, FaceVal::bot(), phi, tube, rec_u0)
                }
                Some(V::Neu(..)) | Some(V::Sys(..)) => {
                    let rt = self.apply(p, wx)?;
                    self.neu(rt, 0x9C, &[p, fl, fr, fp, wx])
                }
                _ => self.bad(),
            }
        });
        self.raw_glue = false;
        res
    }

    pub fn do_po_transp(&mut self, a_clo: Val, phi: FaceVal, u0: Val) -> R<Val> {
        let wu0 = self.whnf(u0)?;
        let lv = Self::mk_empty_lv();
        let pf = self.mk_f(phi.clone())?;
        let p1_r = self.apply_iclo(a_clo, IONE)?;
        let p1 = self.whnf(p1_r)?;
        match self.v(wu0) {
            Some(V::PoInl(_, a0)) => {
                let a_line = self.mk_biclo(BIClo::PoTranspA, alloc::vec![a_clo], &lv)?;
                let a1 = self.do_transp(a_line, phi, a0)?;
                self.mk(V::PoInl(p1, a1))
            }
            Some(V::PoInr(_, b0)) => {
                let b_line = self.mk_biclo(BIClo::PoTranspB, alloc::vec![a_clo], &lv)?;
                let b1 = self.do_transp(b_line, phi, b0)?;
                self.mk(V::PoInr(p1, b1))
            }
            Some(V::PoPush(_, c0, r)) => {
                let c_raw = self.mk_biclo(BIClo::PoTranspC, alloc::vec![a_clo], &lv)?;
                let c_line = self.mk_biclo(BIClo::ShiftAnd, alloc::vec![c_raw, IONE], &lv)?;
                let c1 = self.do_transp(c_line, phi.clone(), c0)?;
                let base = self.do_po_push(p1, c1, r)?;
                let rv = self.ev_i(r)?;
                let r0 = FaceVal::eq0(&rv).map_err(|c| self.err(c))?;
                let r1 = FaceVal::eq1(&rv).map_err(|c| self.err(c))?;
                let face = phi
                    .or(&r0)
                    .map_err(|c| self.err(c))?
                    .or(&r1)
                    .map_err(|c| self.err(c))?;
                let tube =
                    self.mk_biclo(BIClo::PoTranspTube, alloc::vec![a_clo, p1, pf, c0, r], &lv)?;
                self.do_hcomp(p1, face, tube, base)
            }
            Some(V::HComp(_, psi, u_tube, b0)) => {
                let tu = self.mk_biclo(BIClo::PoTranspU, alloc::vec![a_clo, pf, u_tube], &lv)?;
                let tb0 = self.do_transp(a_clo, phi, b0)?;
                self.do_hcomp(p1, psi, tu, tb0)
            }
            Some(V::Neu(..)) | Some(V::Sys(..)) => self.neu(p1, 0x90, &[a_clo, pf, wu0]),
            _ => self.bad(),
        }
    }

    pub fn do_qeq(&mut self, q_ty: Val, a: Val, b: Val, rel: Val, r: Val) -> R<Val> {
        rec_op!(self, {
            let wq = self.whnf(q_ty)?;
            if r == IZERO {
                self.mk(V::QMk(wq, a))
            } else if r == IONE {
                self.mk(V::QMk(wq, b))
            } else {
                self.mk(V::QEq(wq, a, b, rel, r))
            }
        })
    }

    #[allow(clippy::too_many_arguments)]
    pub fn do_qtrunc(
        &mut self,
        q_ty: Val,
        x: Val,
        y: Val,
        p: Val,
        q: Val,
        r: Val,
        s: Val,
    ) -> R<Val> {
        rec_op!(self, {
            let wq = self.whnf(q_ty)?;
            if r == IZERO {
                self.do_papp(p, s)
            } else if r == IONE {
                self.do_papp(q, s)
            } else if s == IZERO {
                Ok(x)
            } else if s == IONE {
                Ok(y)
            } else {
                self.mk(V::QTrunc(wq, x, y, p, q, r, s))
            }
        })
    }

    pub fn do_setquot_rec(&mut self, p: Val, is_set: Val, f: Val, feq: Val, x: Val) -> R<Val> {
        rec_op!(self, {
            let wx = self.whnf(x)?;
            let lv = Self::mk_empty_lv();
            match self.v(wx) {
                Some(V::QMk(_, a)) => self.apply(f, a),
                Some(V::QEq(_, a, b, rel, r)) => {
                    let path = self.app_n(feq, &[a, b, rel])?;
                    self.do_papp(path, r)
                }
                Some(V::QTrunc(q_ty, xt, yt, pt, qt, r, s)) => {
                    let rec_x = self.do_setquot_rec(p, is_set, f, feq, xt)?;
                    let rec_y = self.do_setquot_rec(p, is_set, f, feq, yt)?;
                    let p_args = alloc::vec![p, is_set, f, feq, q_ty, xt, yt, pt, qt];
                    let py = self.apply(p, yt)?;
                    let u0_clo = self.mk_biclo(
                        BIClo::SqRecPfwd,
                        alloc::vec![p, is_set, f, feq, q_ty, xt, yt, pt, qt, IZERO, rec_x, rec_y],
                        &lv,
                    )?;
                    let u0_p = self.mk(V::PLam(u0_clo))?;
                    let u0_0 = self.do_papp(u0_p, IZERO)?;
                    let u1_clo = self.mk_biclo(
                        BIClo::SqRecPfwd,
                        alloc::vec![p, is_set, f, feq, q_ty, xt, yt, pt, qt, IONE, rec_x, rec_y],
                        &lv,
                    )?;
                    let u1_p = self.mk(V::PLam(u1_clo))?;
                    let u1_adj_clo = self.mk_biclo(
                        BIClo::SqRecU1AdjTube,
                        alloc::vec![
                            p, is_set, f, feq, q_ty, xt, yt, pt, qt, rec_x, rec_y, u1_p, py
                        ],
                        &lv,
                    )?;
                    let u1_adj_p = self.mk(V::PLam(u1_adj_clo))?;
                    let s0_sq = self.app_n(is_set, &[yt, u0_0, rec_y, u0_p, u1_adj_p])?;
                    let rv = self.ev_i(r)?;
                    let sv = self.ev_i(s)?;
                    let f_b = FaceVal::eq0(&rv)
                        .map_err(|c| self.err(c))?
                        .or(&FaceVal::eq1(&rv).map_err(|c| self.err(c))?)
                        .map_err(|c| self.err(c))?
                        .or(&FaceVal::eq0(&sv).map_err(|c| self.err(c))?)
                        .map_err(|c| self.err(c))?
                        .or(&FaceVal::eq1(&sv).map_err(|c| self.err(c))?)
                        .map_err(|c| self.err(c))?;
                    let s0_rs = {
                        let s0_r = self.do_papp(s0_sq, r)?;
                        self.do_papp(s0_r, s)?
                    };
                    let mut s1_args = p_args.clone();
                    s1_args.extend_from_slice(&[rec_x, rec_y, u0_p, u1_p, py, r, s]);
                    let s1_tube = self.mk_biclo(BIClo::SqRecS1Tube, s1_args, &lv)?;
                    let s1_rs = self.do_hcomp(py, f_b.clone(), s1_tube, s0_rs)?;
                    let line = self.mk_biclo(
                        BIClo::SqRecLine,
                        alloc::vec![p, q_ty, xt, yt, pt, qt, r, s],
                        &lv,
                    )?;
                    let mut fin_args = p_args;
                    fin_args.extend_from_slice(&[rec_x, rec_y, r, s]);
                    let fin_tube = self.mk_biclo(BIClo::SqRecFinalTube, fin_args, &lv)?;
                    self.comp(line, FaceVal::bot(), f_b, fin_tube, s1_rs)
                }
                Some(V::HComp(q_ty, phi, u_clo, u0)) => {
                    let pf = self.mk_f(phi.clone())?;
                    let line =
                        self.mk_biclo(BIClo::AppHFill, alloc::vec![p, q_ty, pf, u_clo, u0], &lv)?;
                    let tube =
                        self.mk_biclo(BIClo::SqRecU, alloc::vec![p, is_set, f, feq, u_clo], &lv)?;
                    let rec_u0 = self.do_setquot_rec(p, is_set, f, feq, u0)?;
                    self.comp(line, FaceVal::bot(), phi, tube, rec_u0)
                }
                Some(V::Neu(..)) | Some(V::Sys(..)) => {
                    let rt = self.apply(p, wx)?;
                    self.neu(rt, 0xA4, &[p, is_set, f, feq, wx])
                }
                _ => self.bad(),
            }
        })
    }

    fn sq_pfwd(
        &mut self,
        p: Val,
        q_ty: Val,
        xt: Val,
        yt: Val,
        pt: Val,
        qt: Val,
        r: Val,
        s: Val,
        t: Val,
        v: Val,
    ) -> R<Val> {
        let lv = Self::mk_empty_lv();
        let sv = self.ev_i(s)?;
        let tv = self.ev_i(t)?;
        let face = FaceVal::eq1(&sv)
            .map_err(|c| self.err(c))?
            .or(&FaceVal::eq0(&tv).map_err(|c| self.err(c))?)
            .map_err(|c| self.err(c))?;
        let line = self.mk_biclo(
            BIClo::SqRecPfwd,
            alloc::vec![p, q_ty, xt, yt, pt, qt, r, s, t],
            &lv,
        )?;
        self.do_transp(line, face, v)
    }

    pub fn do_sq_transp(&mut self, a_clo: Val, phi: FaceVal, u0: Val) -> R<Val> {
        let wu0 = self.whnf(u0)?;
        let lv = Self::mk_empty_lv();
        let pf = self.mk_f(phi.clone())?;
        let q1_r = self.apply_iclo(a_clo, IONE)?;
        let q1 = self.whnf(q1_r)?;
        match self.v(wu0) {
            Some(V::QMk(_, a0)) => {
                let a_line = self.mk_biclo(BIClo::SqTranspA, alloc::vec![a_clo], &lv)?;
                let a1 = self.do_transp(a_line, phi, a0)?;
                self.mk(V::QMk(q1, a1))
            }
            Some(V::QEq(_, a0, b0, rel0, r)) => {
                let a_raw = self.mk_biclo(BIClo::SqTranspA, alloc::vec![a_clo], &lv)?;
                let a_line = self.mk_biclo(BIClo::ShiftAnd, alloc::vec![a_raw, IONE], &lv)?;
                let a1 = self.do_transp(a_line, phi.clone(), a0)?;
                let b1 = self.do_transp(a_line, phi.clone(), b0)?;
                let rel_line =
                    self.mk_biclo(BIClo::SqTranspR, alloc::vec![a_clo, pf, a0, b0], &lv)?;
                let rel1 = self.do_transp(rel_line, phi, rel0)?;
                self.do_qeq(q1, a1, b1, rel1, r)
            }
            Some(V::QTrunc(_, x, y, p, q, r, s)) => {
                let x1 = self.do_transp(a_clo, phi.clone(), x)?;
                let y1 = self.do_transp(a_clo, phi.clone(), y)?;
                let p1_c = self.mk_biclo(BIClo::SqTranspP, alloc::vec![a_clo, pf, p], &lv)?;
                let p1 = self.mk(V::PLam(p1_c))?;
                let q1_c = self.mk_biclo(BIClo::SqTranspQ, alloc::vec![a_clo, pf, q], &lv)?;
                let q1_p = self.mk(V::PLam(q1_c))?;
                self.do_qtrunc(q1, x1, y1, p1, q1_p, r, s)
            }
            Some(V::HComp(_, psi, u_tube, b0)) => {
                let tu = self.mk_biclo(BIClo::SqTranspU, alloc::vec![a_clo, pf, u_tube], &lv)?;
                let tb0 = self.do_transp(a_clo, phi, b0)?;
                self.do_hcomp(q1, psi, tu, tb0)
            }
            Some(V::Neu(..)) | Some(V::Sys(..)) => self.neu(q1, 0x90, &[a_clo, pf, wu0]),
            _ => self.bad(),
        }
    }

    pub fn do_tsquash(&mut self, t_ty: Val, x: Val, y: Val, r: Val) -> R<Val> {
        rec_op!(self, {
            let wt = self.whnf(t_ty)?;
            if r == IZERO {
                Ok(x)
            } else if r == IONE {
                Ok(y)
            } else {
                self.mk(V::TSquash(wt, x, y, r))
            }
        })
    }

    pub fn do_proptrunc_rec(&mut self, p: Val, is_prop: Val, f: Val, x: Val) -> R<Val> {
        rec_op!(self, {
            let wx = self.whnf(x)?;
            let lv = Self::mk_empty_lv();
            match self.v(wx) {
                Some(V::TMk(_, a)) => self.apply(f, a),
                Some(V::TSquash(t_ty, xt, yt, r)) => {
                    let rec_x = self.do_proptrunc_rec(p, is_prop, f, xt)?;
                    let rec_y = self.do_proptrunc_rec(p, is_prop, f, yt)?;
                    let u0_line =
                        self.mk_biclo(BIClo::PtRecP1, alloc::vec![p, t_ty, xt, yt], &lv)?;
                    let u0 = self.do_transp(u0_line, FaceVal::bot(), rec_x)?;
                    let p_y = self.app_n(is_prop, &[yt, u0, rec_y])?;
                    let cap = self.do_papp(p_y, r)?;
                    let rv = self.ev_i(r)?;
                    let f_r = FaceVal::eq0(&rv)
                        .map_err(|c| self.err(c))?
                        .or(&FaceVal::eq1(&rv).map_err(|c| self.err(c))?)
                        .map_err(|c| self.err(c))?;
                    let line =
                        self.mk_biclo(BIClo::PtRecLine, alloc::vec![p, t_ty, xt, yt, r], &lv)?;
                    let tube = self.mk_biclo(
                        BIClo::PtRecTube,
                        alloc::vec![p, t_ty, xt, yt, r, rec_x, rec_y],
                        &lv,
                    )?;
                    self.comp(line, FaceVal::bot(), f_r, tube, cap)
                }
                Some(V::HComp(t_ty, phi, u_clo, u0)) => {
                    let pf = self.mk_f(phi.clone())?;
                    let line =
                        self.mk_biclo(BIClo::AppHFill, alloc::vec![p, t_ty, pf, u_clo, u0], &lv)?;
                    let tube =
                        self.mk_biclo(BIClo::PtRecU, alloc::vec![p, is_prop, f, u_clo], &lv)?;
                    let rec_u0 = self.do_proptrunc_rec(p, is_prop, f, u0)?;
                    self.comp(line, FaceVal::bot(), phi, tube, rec_u0)
                }
                Some(V::Neu(..)) | Some(V::Sys(..)) => {
                    let rt = self.apply(p, wx)?;
                    self.neu(rt, 0xA8, &[p, is_prop, f, wx])
                }
                _ => self.bad(),
            }
        })
    }

    pub fn do_pt_transp(&mut self, a_clo: Val, phi: FaceVal, u0: Val) -> R<Val> {
        let wu0 = self.whnf(u0)?;
        let lv = Self::mk_empty_lv();
        let pf = self.mk_f(phi.clone())?;
        let t1_r = self.apply_iclo(a_clo, IONE)?;
        let t1 = self.whnf(t1_r)?;
        match self.v(wu0) {
            Some(V::TMk(_, a0)) => {
                let a_line = self.mk_biclo(BIClo::PtTranspA, alloc::vec![a_clo], &lv)?;
                let a1 = self.do_transp(a_line, phi, a0)?;
                self.mk(V::TMk(t1, a1))
            }
            Some(V::TSquash(_, x, y, r)) => {
                let x1 = self.do_transp(a_clo, phi.clone(), x)?;
                let y1 = self.do_transp(a_clo, phi, y)?;
                self.do_tsquash(t1, x1, y1, r)
            }
            Some(V::HComp(_, psi, u_tube, b0)) => {
                let tu = self.mk_biclo(BIClo::PtTranspU, alloc::vec![a_clo, pf, u_tube], &lv)?;
                let tb0 = self.do_transp(a_clo, phi, b0)?;
                self.do_hcomp(t1, psi, tu, tb0)
            }
            Some(V::Neu(..)) | Some(V::Sys(..)) => self.neu(t1, 0x90, &[a_clo, pf, wu0]),
            _ => self.bad(),
        }
    }

    pub fn im_tail_ty(&mut self, i_ty: Val, a: Val, b: Val, r: Val, idx: Val, x: Val) -> R<Val> {
        let lv = Self::mk_empty_lv();
        let hx = self.do_im_head(x)?;
        let a_idx = self.apply(a, idx)?;
        let dom = self.app_n(b, &[idx, hx])?;
        let cod = self.mk_bclo(BClo::IMTailCod, alloc::vec![i_ty, a, b, r, idx, hx], &lv)?;
        let Some(V::Lam(cod_c)) = self.v(cod) else {
            return self.bad();
        };
        let _ = a_idx;
        self.mk(V::Pi(dom, cod_c))
    }

    pub fn do_im_head(&mut self, x: Val) -> R<Val> {
        rec_op!(self, {
            let wx = self.whnf(x)?;
            let lv = Self::mk_empty_lv();
            match self.v(wx) {
                Some(V::IMCorec(im_ty, _, hs, _, seed)) => {
                    let Some(V::IM(_, _, _, _, idx)) = self.whnf_v(im_ty)? else {
                        return self.bad();
                    };
                    self.app_n(hs, &[idx, seed])
                }
                Some(V::IMBisim(im_ty, _, bh, _, bx, by, rxy, k)) => {
                    let Some(V::IM(_, _, _, _, idx)) = self.whnf_v(im_ty)? else {
                        return self.bad();
                    };
                    let hp = self.app_n(bh, &[idx, bx, by, rxy])?;
                    self.do_papp(hp, k)
                }
                Some(V::HComp(im_ty, phi, u_clo, u0)) => {
                    let Some(V::IM(_, a, _, _, idx)) = self.whnf_v(im_ty)? else {
                        return self.bad();
                    };
                    let a_idx = self.apply(a, idx)?;
                    let hu = self.mk_biclo(BIClo::ImHeadU, alloc::vec![u_clo], &lv)?;
                    let hu0 = self.do_im_head(u0)?;
                    self.do_hcomp(a_idx, phi, hu, hu0)
                }
                Some(V::TranspIM(im_clo, phi, x0)) => {
                    let a_line = self.mk_biclo(BIClo::ImHeadA, alloc::vec![im_clo], &lv)?;
                    let hx0 = self.do_im_head(x0)?;
                    self.do_transp(a_line, phi, hx0)
                }
                Some(V::Neu(ty, _)) | Some(V::Sys(ty, _)) => {
                    let Some(V::IM(_, a, _, _, idx)) = self.whnf_v(ty)? else {
                        return self.bad();
                    };
                    let rt = self.apply(a, idx)?;
                    self.neu(rt, 0xAA, &[wx])
                }
                _ => self.bad(),
            }
        })
    }

    pub fn do_im_tail(&mut self, x: Val) -> R<Val> {
        rec_op!(self, {
            let wx = self.whnf(x)?;
            let lv = Self::mk_empty_lv();
            match self.v(wx) {
                Some(V::IMCorec(im_ty, s_v, hs, ts, seed)) => self.mk_bclo(
                    BClo::IMCorecTail,
                    alloc::vec![im_ty, s_v, hs, ts, seed],
                    &lv,
                ),
                Some(V::IMBisim(im_ty, rel, bh, bt, bx, by, rxy, k)) => self.mk_bclo(
                    BClo::IMBisimTail,
                    alloc::vec![im_ty, rel, bh, bt, bx, by, rxy, k],
                    &lv,
                ),
                Some(V::HComp(im_ty, phi, u_clo, u0)) => {
                    let pf = self.mk_f(phi)?;
                    self.mk_bclo(BClo::IMHCompTail, alloc::vec![im_ty, pf, u_clo, u0], &lv)
                }
                Some(V::TranspIM(im_clo, phi, x0)) => {
                    let pf = self.mk_f(phi)?;
                    self.mk_bclo(BClo::IMTranspTail, alloc::vec![im_clo, pf, x0], &lv)
                }
                Some(V::Neu(ty, _)) | Some(V::Sys(ty, _)) => {
                    let Some(V::IM(i_ty, a, b, r, idx)) = self.whnf_v(ty)? else {
                        return self.bad();
                    };
                    let rt = self.im_tail_ty(i_ty, a, b, r, idx, wx)?;
                    self.neu(rt, 0xAB, &[wx])
                }
                _ => self.bad(),
            }
        })
    }

    #[allow(clippy::too_many_arguments)]
    pub fn do_im_bisim_at(
        &mut self,
        im_ty: Val,
        rel: Val,
        bh: Val,
        bt: Val,
        x: Val,
        y: Val,
        rxy: Val,
        k: Val,
    ) -> R<Val> {
        rec_op!(self, {
            if k == IZERO {
                Ok(x)
            } else if k == IONE {
                Ok(y)
            } else {
                self.mk(V::IMBisim(im_ty, rel, bh, bt, x, y, rxy, k))
            }
        })
    }

    pub fn hits_bclo(&mut self, kind: BClo, args: &[Val], lv: &Lv, arg: Val) -> R<Val> {
        match kind {
            BClo::IMCorecTail => {
                let (im_ty, s_v, hs, ts, seed) = (args[0], args[1], args[2], args[3], args[4]);
                let Some(V::IM(i_ty, a, b, r, idx)) = self.whnf_v(im_ty)? else {
                    return self.bad();
                };
                let h0 = self.app_n(hs, &[idx, seed])?;
                let idx1 = self.app_n(r, &[idx, h0, arg])?;
                let new_im = self.mk(V::IM(i_ty, a, b, r, idx1))?;
                let seed1 = self.app_n(ts, &[idx, seed, arg])?;
                self.mk(V::IMCorec(new_im, s_v, hs, ts, seed1))
            }
            BClo::IMHCompTail => {
                let (im_ty, pf, u_clo, u0) = (args[0], args[1], args[2], args[3]);
                let phi = self.ev_f(pf)?;
                let Some(V::IM(i_ty, a, b, r, idx)) = self.whnf_v(im_ty)? else {
                    return self.bad();
                };
                let a_idx = self.apply(a, idx)?;
                let hu = self.mk_biclo(BIClo::ImHeadU, alloc::vec![u_clo], lv)?;
                let hu0 = self.do_im_head(u0)?;
                let h_fill = self.mk_biclo(BIClo::HFill, alloc::vec![a_idx, pf, hu, hu0], lv)?;
                let b_clo =
                    self.mk_biclo(BIClo::ImHCompBFill, alloc::vec![b, idx, h_fill, IZERO], lv)?;
                let b0 = self.do_transp(b_clo, FaceVal::bot(), arg)?;
                let im_line = self.mk_biclo(
                    BIClo::ImHCompIMLine,
                    alloc::vec![i_ty, a, b, r, idx, h_fill, arg],
                    lv,
                )?;
                let tube = self.mk_biclo(
                    BIClo::ImHCompTailU,
                    alloc::vec![u_clo, b, idx, h_fill, arg],
                    lv,
                )?;
                let tu0 = self.do_im_tail(u0)?;
                let cap = self.apply(tu0, b0)?;
                self.comp(im_line, FaceVal::bot(), phi, tube, cap)
            }
            BClo::IMTranspTail => {
                let (im_clo, pf, x0) = (args[0], args[1], args[2]);
                let phi = self.ev_f(pf)?;
                let b_clo =
                    self.mk_biclo(BIClo::ImTranspBFill, alloc::vec![im_clo, pf, x0, IZERO], lv)?;
                let b0 = self.do_transp(b_clo, phi.clone(), arg)?;
                let im_line =
                    self.mk_biclo(BIClo::ImTranspIMLine, alloc::vec![im_clo, pf, x0, arg], lv)?;
                let tx0 = self.do_im_tail(x0)?;
                let base = self.apply(tx0, b0)?;
                self.do_transp(im_line, phi, base)
            }
            BClo::IMBisimTail => {
                let (im_ty, rel, bh, bt, bx, by, rxy, k) = (
                    args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7],
                );
                let Some(V::IM(i_ty, a, b, r, idx)) = self.whnf_v(im_ty)? else {
                    return self.bad();
                };
                let hp = self.app_n(bh, &[idx, bx, by, rxy])?;
                let kv = self.ev_i(k)?;
                let fk0 = FaceVal::eq0(&kv).map_err(|c| self.err(c))?;
                let fk1 = FaceVal::eq1(&kv).map_err(|c| self.err(c))?;
                let fk01 = fk0.or(&fk1).map_err(|c| self.err(c))?;
                let b0_line = self.mk_biclo(BIClo::ImBisimBLine, alloc::vec![b, idx, hp, k], lv)?;
                let b0 = self.do_transp(b0_line, fk0.clone(), arg)?;
                let bf1_line =
                    self.mk_biclo(BIClo::ImBisimBLine, alloc::vec![b, idx, hp, IONE, IONE], lv)?;
                let bf1 = self.do_transp(bf1_line, FaceVal::bot(), b0)?;
                let idx_ln =
                    self.mk_biclo(BIClo::ImBisimIdxLine, alloc::vec![b, r, idx, hp, b0], lv)?;
                let idx_1 = self.apply_iclo(idx_ln, IONE)?;
                let im_idx_1 = self.mk(V::IM(i_ty, a, b, r, idx_1))?;
                let im_ln = self.mk_biclo(
                    BIClo::ImBisimTailTransp,
                    alloc::vec![i_ty, a, b, r, idx_ln],
                    lv,
                )?;
                let tx = self.do_im_tail(bx)?;
                let ty = self.do_im_tail(by)?;
                let tx_b0 = self.apply(tx, b0)?;
                let transp_tx_b0 = self.do_transp(im_ln, FaceVal::bot(), tx_b0)?;
                let ty_bf1 = self.apply(ty, bf1)?;
                let bt_app = self.app_n(bt, &[idx, bx, by, rxy, b0])?;
                let q_mid =
                    self.do_im_bisim_at(im_idx_1, rel, bh, bt, transp_tx_b0, ty_bf1, bt_app, k)?;
                // Step A: pull q_mid back along idx_ln
                let step_a_line = self.mk_biclo(
                    BIClo::ImBisimStepALine,
                    alloc::vec![i_ty, a, b, r, idx_ln, k],
                    lv,
                )?;
                let step_a_tube = self.mk_biclo(
                    BIClo::ImBisimStepATube,
                    alloc::vec![i_ty, a, b, r, idx_ln, k, tx, arg, ty_bf1],
                    lv,
                )?;
                let t1 = self.comp(
                    step_a_line,
                    FaceVal::bot(),
                    fk01.clone(),
                    step_a_tube,
                    q_mid,
                )?;
                // Step B: transport along t. path_bk(t)
                let step_b_line = self.mk_biclo(
                    BIClo::ImBisimStepBLine,
                    alloc::vec![i_ty, a, b, r, idx, hp, k, arg],
                    lv,
                )?;
                let step_b_tube = self.mk_biclo(
                    BIClo::ImBisimStepBTube,
                    alloc::vec![b, idx, hp, k, arg, tx, ty],
                    lv,
                )?;
                self.comp(step_b_line, FaceVal::bot(), fk01, step_b_tube, t1)
            }
            BClo::IMTailCod => {
                let (i_ty, a, b, r, idx, hx) =
                    (args[0], args[1], args[2], args[3], args[4], args[5]);
                let idx1 = self.app_n(r, &[idx, hx, arg])?;
                self.mk(V::IM(i_ty, a, b, r, idx1))
            }
            BClo::ImRelCod => {
                let im_i = self.mk(V::IM(args[0], args[1], args[2], args[3], arg))?;
                self.tm("[IM] (pi (_ IM) (pi (_ IM) (sort F 0)))", &[im_i], &[])
            }
            BClo::ImBhCod1 => {
                let (i_ty, a, b, r, rel) = (args[0], args[1], args[2], args[3], args[4]);
                let im_i = self.mk(V::IM(i_ty, a, b, r, arg))?;
                let rel_i = self.apply(rel, arg)?;
                let cod = self.mk_bclo(BClo::ImBhCod2, alloc::vec![im_i, a, arg, rel_i], lv)?;
                let Some(V::Lam(c)) = self.v(cod) else {
                    return self.bad();
                };
                self.mk(V::Pi(im_i, c))
            }
            BClo::ImBhCod2 => {
                let (im_i, a, i, rel_i) = (args[0], args[1], args[2], args[3]);
                let cod = self.mk_bclo(BClo::ImBhCod3, alloc::vec![a, i, arg, rel_i], lv)?;
                let Some(V::Lam(c)) = self.v(cod) else {
                    return self.bad();
                };
                self.mk(V::Pi(im_i, c))
            }
            BClo::ImBhCod3 => {
                let (a, i, x0, rel_i) = (args[0], args[1], args[2], args[3]);
                let a_i = self.apply(a, i)?;
                let hx = self.do_im_head(x0)?;
                let hy = self.do_im_head(arg)?;
                let r_xy = self.app_n(rel_i, &[x0, arg])?;
                let path = self.mk_const_path(a_i, hx, hy)?;
                self.tm("[R P] (pi (_ R) P)", &[r_xy, path], &[])
            }
            BClo::ImBtCod1 => {
                let (i_ty, a, b, r, rel, bh) =
                    (args[0], args[1], args[2], args[3], args[4], args[5]);
                let im_i = self.mk(V::IM(i_ty, a, b, r, arg))?;
                let cod = self.mk_bclo(
                    BClo::ImBtCod2,
                    alloc::vec![im_i, i_ty, a, b, r, rel, bh, arg],
                    lv,
                )?;
                let Some(V::Lam(c)) = self.v(cod) else {
                    return self.bad();
                };
                self.mk(V::Pi(im_i, c))
            }
            BClo::ImBtCod2 => {
                let (im_i, i_ty, a, b, r, rel, bh, i) = (
                    args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7],
                );
                let cod = self.mk_bclo(
                    BClo::ImBtCod5,
                    alloc::vec![i_ty, a, b, r, rel, bh, i, arg],
                    lv,
                )?;
                let Some(V::Lam(c)) = self.v(cod) else {
                    return self.bad();
                };
                self.mk(V::Pi(im_i, c))
            }
            BClo::ImBtCod3 => {
                let (i_ty, a, b, r, rel, bh, i, x0, y0) = (
                    args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7], args[8],
                );
                let hx0 = self.do_im_head(x0)?;
                let dom = self.app_n(b, &[i, hx0])?;
                let cod = self.mk_bclo(
                    BClo::ImBtCod4,
                    alloc::vec![i_ty, a, b, r, rel, bh, i, x0, y0, arg],
                    lv,
                )?;
                let Some(V::Lam(c)) = self.v(cod) else {
                    return self.bad();
                };
                self.mk(V::Pi(dom, c))
            }
            BClo::ImBtCod4 => {
                let (i_ty, a, b, r, rel, bh, i, x0, y0, rel_xy) = (
                    args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7],
                    args[8], args[9],
                );
                let hp = self.app_n(bh, &[i, x0, y0, rel_xy])?;
                let b_line =
                    self.mk_biclo(BIClo::ImBisimBLine, alloc::vec![b, i, hp, IONE, IONE], lv)?;
                let b1 = self.do_transp(b_line, FaceVal::bot(), arg)?;
                let idx_ln =
                    self.mk_biclo(BIClo::ImBisimIdxLine, alloc::vec![b, r, i, hp, arg], lv)?;
                let idx1 = self.apply_iclo(idx_ln, IONE)?;
                let im_ln = self.mk_biclo(
                    BIClo::ImBisimTailTransp,
                    alloc::vec![i_ty, a, b, r, idx_ln],
                    lv,
                )?;
                let tx0 = self.do_im_tail(x0)?;
                let ty0 = self.do_im_tail(y0)?;
                let tx0_b0 = self.apply(tx0, arg)?;
                let transp_tx = self.do_transp(im_ln, FaceVal::bot(), tx0_b0)?;
                let ty0_b1 = self.apply(ty0, b1)?;
                self.app_n(rel, &[idx1, transp_tx, ty0_b1])
            }
            BClo::ImBtCod5 => {
                let (i_ty, a, b, r, rel, bh, i, x0) = (
                    args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7],
                );
                let r_xy = self.app_n(rel, &[i, x0, arg])?;
                let cod = self.mk_bclo(
                    BClo::ImBtCod3,
                    alloc::vec![i_ty, a, b, r, rel, bh, i, x0, arg],
                    lv,
                )?;
                let Some(V::Lam(c)) = self.v(cod) else {
                    return self.bad();
                };
                self.mk(V::Pi(r_xy, c))
            }
            _ => self.bad(),
        }
    }

    pub fn hits_biclo(&mut self, kind: BIClo, args: &[Val], lv: &Lv, r: Val) -> R<Val> {
        match kind {
            BIClo::AppHFill => {
                let (p, ty, pf, u_clo, u0) = (args[0], args[1], args[2], args[3], args[4]);
                let h = self.hfill(ty, self.ev_f(pf)?, u_clo, u0, r)?;
                self.apply(p, h)
            }
            BIClo::PoRecU => {
                let ur = self.apply_iclo(args[4], r)?;
                self.do_po_rec(args[0], args[1], args[2], args[3], ur)
            }
            BIClo::PoTranspA | BIClo::PoTranspB | BIClo::PoTranspC => {
                let pv_r = self.apply_iclo(args[0], r)?;
                let pv = self.whnf(pv_r)?;
                match self.v(pv) {
                    Some(V::Pushout(a, b, c, _, _)) => Ok(if kind == BIClo::PoTranspA {
                        a
                    } else if kind == BIClo::PoTranspB {
                        b
                    } else {
                        c
                    }),
                    _ => self.bad(),
                }
            }
            BIClo::PoTranspTube => {
                let (a_clo, p1, pf, c0, r0) = (args[0], args[1], args[2], args[3], args[4]);
                let phi = self.ev_f(pf)?;
                let r0v = self.ev_i(r0)?;
                let r_0 = FaceVal::eq0(&r0v).map_err(|c| self.err(c))?;
                let r_1 = FaceVal::eq1(&r0v).map_err(|c| self.err(c))?;
                let t_phi = self.mk_bthk(BThk::PoTranspPush, alloc::vec![p1, c0, r0], lv)?;
                let t_r0 =
                    self.mk_bthk(BThk::PoTranspInl, alloc::vec![a_clo, p1, pf, c0, r], lv)?;
                let t_r1 =
                    self.mk_bthk(BThk::PoTranspInr, alloc::vec![a_clo, p1, pf, c0, r], lv)?;
                self.mk_sys_many(p1, alloc::vec![(phi, t_phi), (r_0, t_r0), (r_1, t_r1)])
            }
            BIClo::PoTranspU => {
                let (a_clo, pf, u_tube) = (args[0], args[1], args[2]);
                let ur = self.apply_iclo(u_tube, r)?;
                self.do_transp(a_clo, self.ev_f(pf)?, ur)
            }
            BIClo::SqRecLine => {
                let (p, q_ty, xt, yt, pt, qt, r0, s0) = (
                    args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7],
                );
                let rv = self.ev_i(r)?.irev().map_err(|c| self.err(c))?;
                let sv = self.ev_i(s0)?;
                let arg_s = self.mk_i(sv.imax(&rv).map_err(|c| self.err(c))?)?;
                let sq = self.do_qtrunc(q_ty, xt, yt, pt, qt, r0, arg_s)?;
                self.apply(p, sq)
            }
            BIClo::SqRecPfwd if args.len() == 9 => {
                let (p, q_ty, xt, yt, pt, qt, r0, s0, t0) = (
                    args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7], args[8],
                );
                let tv = self.ev_i(t0)?;
                let kv = self.ev_i(r)?;
                let sv = self.ev_i(s0)?;
                let arg_s = self.mk_i(
                    sv.imax(&tv.imin(&kv).map_err(|c| self.err(c))?)
                        .map_err(|c| self.err(c))?,
                )?;
                let sq = self.do_qtrunc(q_ty, xt, yt, pt, qt, r0, arg_s)?;
                self.apply(p, sq)
            }
            BIClo::SqRecPfwd => {
                let (p, is_set, f, feq, q_ty, xt, yt, pt, qt, r_fix, rec_x, rec_y) = (
                    args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7],
                    args[8], args[9], args[10], args[11],
                );
                let path = if r_fix == IZERO { pt } else { qt };
                let _ = (is_set, f, feq, rec_x, rec_y);
                let p_s = self.do_papp(path, r)?;
                let v = self.do_setquot_rec(p, is_set, f, feq, p_s)?;
                self.sq_pfwd(p, q_ty, xt, yt, pt, qt, r_fix, r, IONE, v)
            }
            BIClo::SqRecU1AdjTube => {
                let (p, is_set, f, feq, q_ty, xt, yt, pt, qt, rec_x, rec_y, u1_p, py) = (
                    args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7],
                    args[8], args[9], args[10], args[11], args[12],
                );
                let _ = (is_set, f, feq);
                let sr = self.ev_i(r)?;
                let f0 = FaceVal::eq0(&sr).map_err(|c| self.err(c))?;
                let f1 = FaceVal::eq1(&sr).map_err(|c| self.err(c))?;
                let face = f0.or(&f1).map_err(|c| self.err(c))?;
                let u1_s = self.do_papp(u1_p, r)?;
                let t_inner = self.mk_biclo(
                    BIClo::SqRecU,
                    alloc::vec![p, q_ty, xt, yt, pt, qt, rec_x, rec_y, r],
                    lv,
                )?;
                self.do_hcomp(py, face, t_inner, u1_s)
            }
            BIClo::SqRecU if args.len() == 9 => {
                let (p, q_ty, xt, yt, pt, qt, rec_x, rec_y, s0) = (
                    args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7], args[8],
                );
                let sv = self.ev_i(s0)?;
                let f0 = FaceVal::eq0(&sv).map_err(|c| self.err(c))?;
                let f1 = FaceVal::eq1(&sv).map_err(|c| self.err(c))?;
                let t0 = self.mk_bthk(
                    BThk::SqRecUbotRev,
                    alloc::vec![p, q_ty, xt, yt, pt, qt, rec_x, r],
                    lv,
                )?;
                let t1 = self.mk_thk_val(rec_y)?;
                self.mk_sys2(self.s0, f0, t0, f1, t1)
            }
            BIClo::SqRecU => {
                let ur = self.apply_iclo(args[4], r)?;
                self.do_setquot_rec(args[0], args[1], args[2], args[3], ur)
            }
            BIClo::SqRecS1Tube => {
                let (
                    p,
                    _is_set,
                    _f,
                    _feq,
                    q_ty,
                    xt,
                    yt,
                    pt,
                    qt,
                    rec_x,
                    rec_y,
                    u0_p,
                    u1_p,
                    py,
                    r0,
                    s0,
                ) = (
                    args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7],
                    args[8], args[9], args[10], args[11], args[12], args[13], args[14], args[15],
                );
                let r0v = self.ev_i(r0)?;
                let s0v = self.ev_i(s0)?;
                let fr0 = FaceVal::eq0(&r0v).map_err(|c| self.err(c))?;
                let fr1 = FaceVal::eq1(&r0v).map_err(|c| self.err(c))?;
                let fs0 = FaceVal::eq0(&s0v).map_err(|c| self.err(c))?;
                let fs1 = FaceVal::eq1(&s0v).map_err(|c| self.err(c))?;
                let tr0 = self.mk_bthk(BThk::SqRecU0, alloc::vec![u0_p, s0], lv)?;
                let tr1 = self.mk_bthk(
                    BThk::SqRecHfillU1AdjRev,
                    alloc::vec![p, q_ty, xt, yt, pt, qt, rec_x, rec_y, u1_p, py, s0, r],
                    lv,
                )?;
                let ts0 = self.mk_bthk(
                    BThk::SqRecUbotAnd,
                    alloc::vec![p, q_ty, xt, yt, pt, qt, rec_x, r0, r],
                    lv,
                )?;
                let ts1 = self.mk_thk_val(rec_y)?;
                self.mk_sys_many(
                    py,
                    alloc::vec![(fr0, tr0), (fr1, tr1), (fs0, ts0), (fs1, ts1)],
                )
            }
            BIClo::SqRecFinalTube => {
                let (p, is_set, f, feq, q_ty, xt, yt, pt, qt, rec_x, rec_y, r0, s0) = (
                    args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7],
                    args[8], args[9], args[10], args[11], args[12],
                );
                let r0v = self.ev_i(r0)?;
                let s0v = self.ev_i(s0)?;
                let fr0 = FaceVal::eq0(&r0v).map_err(|c| self.err(c))?;
                let fr1 = FaceVal::eq1(&r0v).map_err(|c| self.err(c))?;
                let fs0 = FaceVal::eq0(&s0v).map_err(|c| self.err(c))?;
                let fs1 = FaceVal::eq1(&s0v).map_err(|c| self.err(c))?;
                let tr0 = self.mk_bthk(
                    BThk::SqRecPfwd0,
                    alloc::vec![p, is_set, f, feq, q_ty, xt, yt, pt, qt, s0, r],
                    lv,
                )?;
                let tr1 = self.mk_bthk(
                    BThk::SqRecPfwd1,
                    alloc::vec![p, is_set, f, feq, q_ty, xt, yt, pt, qt, s0, r],
                    lv,
                )?;
                let ts0 = self.mk_bthk(
                    BThk::SqRecPfwdBot,
                    alloc::vec![p, q_ty, xt, yt, pt, qt, rec_x, r0, r],
                    lv,
                )?;
                let ts1 = self.mk_thk_val(rec_y)?;
                self.mk_sys_many(
                    self.s0,
                    alloc::vec![(fr0, tr0), (fr1, tr1), (fs0, ts0), (fs1, ts1)],
                )
            }
            BIClo::SqTranspA | BIClo::SqTranspR => {
                let qv_r = self.apply_iclo(args[0], r)?;
                let qv = self.whnf(qv_r)?;
                let Some(V::SetQuot(a, rel)) = self.v(qv) else {
                    return self.bad();
                };
                if kind == BIClo::SqTranspA {
                    return Ok(a);
                }
                let (a_clo, pf, a0, b0) = (args[0], args[1], args[2], args[3]);
                let phi = self.ev_f(pf)?;
                let ir = self.ev_i(r)?;
                let f0 = FaceVal::eq0(&ir).map_err(|c| self.err(c))?;
                let face = phi.or(&f0).map_err(|c| self.err(c))?;
                let a_raw = self.mk_biclo(BIClo::SqTranspA, alloc::vec![a_clo], lv)?;
                let a_line = self.mk_biclo(BIClo::ShiftAnd, alloc::vec![a_raw, r], lv)?;
                let a_r = self.do_transp(a_line, face.clone(), a0)?;
                let b_r = self.do_transp(a_line, face, b0)?;
                self.app_n(rel, &[a_r, b_r])
            }
            BIClo::SqTranspP | BIClo::SqTranspQ => {
                let (a_clo, pf, pq) = (args[0], args[1], args[2]);
                let v = self.do_papp(pq, r)?;
                self.do_transp(a_clo, self.ev_f(pf)?, v)
            }
            BIClo::SqTranspU => {
                let (a_clo, pf, u_tube) = (args[0], args[1], args[2]);
                let ur = self.apply_iclo(u_tube, r)?;
                self.do_transp(a_clo, self.ev_f(pf)?, ur)
            }
            BIClo::PtRecP1 => {
                let s = self.do_tsquash(args[1], args[2], args[3], r)?;
                self.apply(args[0], s)
            }
            BIClo::PtRecLine => {
                let (p, t_ty, xt, yt, r0) = (args[0], args[1], args[2], args[3], args[4]);
                let r0v = self.ev_i(r0)?;
                let kv = self.ev_i(r)?.irev().map_err(|c| self.err(c))?;
                let arg = self.mk_i(r0v.imax(&kv).map_err(|c| self.err(c))?)?;
                let s = self.do_tsquash(t_ty, xt, yt, arg)?;
                self.apply(p, s)
            }
            BIClo::PtRecTube => {
                let (p, t_ty, xt, yt, r0, rec_x, rec_y) = (
                    args[0], args[1], args[2], args[3], args[4], args[5], args[6],
                );
                let r0v = self.ev_i(r0)?;
                let f0 = FaceVal::eq0(&r0v).map_err(|c| self.err(c))?;
                let f1 = FaceVal::eq1(&r0v).map_err(|c| self.err(c))?;
                let t0 = self.mk_bthk(
                    BThk::PtRecTranspX,
                    alloc::vec![p, t_ty, xt, yt, rec_x, r],
                    lv,
                )?;
                let t1 = self.mk_thk_val(rec_y)?;
                self.mk_sys2(self.s0, f0, t0, f1, t1)
            }
            BIClo::PtRecU => {
                let ur = self.apply_iclo(args[3], r)?;
                self.do_proptrunc_rec(args[0], args[1], args[2], ur)
            }
            BIClo::PtTranspA => {
                let tv_r = self.apply_iclo(args[0], r)?;
                let tv = self.whnf(tv_r)?;
                match self.v(tv) {
                    Some(V::PropTrunc(a)) => Ok(a),
                    _ => self.bad(),
                }
            }
            BIClo::PtTranspU => {
                let (a_clo, pf, u_tube) = (args[0], args[1], args[2]);
                let ur = self.apply_iclo(u_tube, r)?;
                self.do_transp(a_clo, self.ev_f(pf)?, ur)
            }
            BIClo::ImHeadA => {
                let imv_r = self.apply_iclo(args[0], r)?;
                let imv = self.whnf(imv_r)?;
                match self.v(imv) {
                    Some(V::IM(_, a, _, _, idx)) => self.apply(a, idx),
                    _ => self.bad(),
                }
            }
            BIClo::ImHeadU => {
                let ur = self.apply_iclo(args[0], r)?;
                self.do_im_head(ur)
            }
            BIClo::ImTranspBFill => {
                let (im_clo, pf, x0, i_val) = (args[0], args[1], args[2], args[3]);
                let phi = self.ev_f(pf)?;
                let iv = self.ev_i(i_val)?;
                let jv = self.ev_i(r)?.irev().map_err(|c| self.err(c))?;
                let arg = self.mk_i(iv.imax(&jv).map_err(|c| self.err(c))?)?;
                let h_line_raw = self.mk_biclo(BIClo::ImHeadA, alloc::vec![im_clo], lv)?;
                let h_line = self.mk_biclo(BIClo::ShiftAnd, alloc::vec![h_line_raw, arg], lv)?;
                let f0 = FaceVal::eq0(&self.ev_i(arg)?).map_err(|c| self.err(c))?;
                let hx0 = self.do_im_head(x0)?;
                let h_val = self.do_transp(h_line, phi.or(&f0).map_err(|c| self.err(c))?, hx0)?;
                let imv_r = self.apply_iclo(im_clo, arg)?;
                let imv = self.whnf(imv_r)?;
                match self.v(imv) {
                    Some(V::IM(_, _, b, _, idx)) => self.app_n(b, &[idx, h_val]),
                    _ => self.bad(),
                }
            }
            BIClo::ImTranspIMLine => {
                let (im_clo, pf, x0, b1) = (args[0], args[1], args[2], args[3]);
                let phi = self.ev_f(pf)?;
                let f1 = FaceVal::eq1(&self.ev_i(r)?).map_err(|c| self.err(c))?;
                let h_line_raw = self.mk_biclo(BIClo::ImHeadA, alloc::vec![im_clo], lv)?;
                let h_line = self.mk_biclo(BIClo::ShiftAnd, alloc::vec![h_line_raw, r], lv)?;
                let f0 = FaceVal::eq0(&self.ev_i(r)?).map_err(|c| self.err(c))?;
                let hx0 = self.do_im_head(x0)?;
                let h_i = self.do_transp(h_line, phi.or(&f0).map_err(|c| self.err(c))?, hx0)?;
                let b_clo =
                    self.mk_biclo(BIClo::ImTranspBFill, alloc::vec![im_clo, pf, x0, r], lv)?;
                let b_i = self.do_transp(b_clo, phi.or(&f1).map_err(|c| self.err(c))?, b1)?;
                let imv_r = self.apply_iclo(im_clo, r)?;
                let imv = self.whnf(imv_r)?;
                match self.v(imv) {
                    Some(V::IM(i_ty, a, b, rv, idx)) => {
                        let new_idx = self.app_n(rv, &[idx, h_i, b_i])?;
                        self.mk(V::IM(i_ty, a, b, rv, new_idx))
                    }
                    _ => self.bad(),
                }
            }
            BIClo::ImHCompBFill => {
                let (b, idx, h_fill, j_val) = (args[0], args[1], args[2], args[3]);
                let jv = self.ev_i(j_val)?;
                let lv_i = self.ev_i(r)?.irev().map_err(|c| self.err(c))?;
                let arg = self.mk_i(jv.imax(&lv_i).map_err(|c| self.err(c))?)?;
                let h_val = self.apply_iclo(h_fill, arg)?;
                self.app_n(b, &[idx, h_val])
            }
            BIClo::ImHCompIMLine => {
                let (i_ty, a, b, rv, idx, h_fill, b1) = (
                    args[0], args[1], args[2], args[3], args[4], args[5], args[6],
                );
                let h_j = self.apply_iclo(h_fill, r)?;
                let f1 = FaceVal::eq1(&self.ev_i(r)?).map_err(|c| self.err(c))?;
                let b_clo =
                    self.mk_biclo(BIClo::ImHCompBFill, alloc::vec![b, idx, h_fill, r], lv)?;
                let b_j = self.do_transp(b_clo, f1, b1)?;
                let new_idx = self.app_n(rv, &[idx, h_j, b_j])?;
                self.mk(V::IM(i_ty, a, b, rv, new_idx))
            }
            BIClo::ImHCompTailU => {
                let (u_clo, b, idx, h_fill, b1) = (args[0], args[1], args[2], args[3], args[4]);
                let f1 = FaceVal::eq1(&self.ev_i(r)?).map_err(|c| self.err(c))?;
                let b_clo =
                    self.mk_biclo(BIClo::ImHCompBFill, alloc::vec![b, idx, h_fill, r], lv)?;
                let b_j = self.do_transp(b_clo, f1, b1)?;
                let u_j = self.apply_iclo(u_clo, r)?;
                let tu = self.do_im_tail(u_j)?;
                self.apply(tu, b_j)
            }
            BIClo::ImBisimBLine => {
                let (b, idx, hp, k_val) = (args[0], args[1], args[2], args[3]);
                let kv = self.ev_i(k_val)?;
                let lv_i = self.ev_i(r)?;
                // 5-arg form computes k /\ l; 4-arg form computes k /\ ~l.
                let p_arg = if args.get(4).is_some() {
                    self.mk_i(kv.imin(&lv_i).map_err(|c| self.err(c))?)?
                } else {
                    self.mk_i(
                        kv.imin(&lv_i.irev().map_err(|c| self.err(c))?)
                            .map_err(|c| self.err(c))?,
                    )?
                };
                let h_val = self.do_papp(hp, p_arg)?;
                self.app_n(b, &[idx, h_val])
            }
            BIClo::ImBisimIdxLine => {
                let (b, rv, idx, hp, b0) = (args[0], args[1], args[2], args[3], args[4]);
                let jv = self.ev_i(r)?;
                let fj0 = FaceVal::eq0(&jv).map_err(|c| self.err(c))?;
                let bf_line =
                    self.mk_biclo(BIClo::ImBisimBLine, alloc::vec![b, idx, hp, r, IONE], lv)?;
                let bf_j = self.do_transp(bf_line, fj0, b0)?;
                let hp_j = self.do_papp(hp, r)?;
                self.app_n(rv, &[idx, hp_j, bf_j])
            }
            BIClo::ImBisimTailTransp => {
                let (i_ty, a, b, rv, idx_ln) = (args[0], args[1], args[2], args[3], args[4]);
                let idx_k = self.apply_iclo(idx_ln, r)?;
                self.mk(V::IM(i_ty, a, b, rv, idx_k))
            }
            BIClo::ImBisimStepALine => {
                let (i_ty, a, b, rv, idx_ln, k_val) =
                    (args[0], args[1], args[2], args[3], args[4], args[5]);
                let kv = self.ev_i(k_val)?;
                let jv = self.ev_i(r)?.irev().map_err(|c| self.err(c))?;
                let arg = self.mk_i(kv.imax(&jv).map_err(|c| self.err(c))?)?;
                let idx_v = self.apply_iclo(idx_ln, arg)?;
                self.mk(V::IM(i_ty, a, b, rv, idx_v))
            }
            BIClo::ImBisimStepATube => {
                let (i_ty, a, b, rv, idx_ln, k_val, tx, bk, ty_bf1) = (
                    args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7], args[8],
                );
                let kv = self.ev_i(k_val)?;
                let fk0 = FaceVal::eq0(&kv).map_err(|c| self.err(c))?;
                let fk1 = FaceVal::eq1(&kv).map_err(|c| self.err(c))?;
                let t0 = self.mk_bthk(
                    BThk::ImBisimStepATube0,
                    alloc::vec![i_ty, a, b, rv, idx_ln, tx, bk, r],
                    lv,
                )?;
                let t1 = self.mk_thk_val(ty_bf1)?;
                self.mk_sys2(self.s0, fk0, t0, fk1, t1)
            }
            BIClo::ImBisimPathBkInner | BIClo::ImBisimPathBkOuter => {
                let (b, idx, hp, k_val, t_val) = (args[0], args[1], args[2], args[3], args[4]);
                let kv = self.ev_i(k_val)?;
                let tv = self.ev_i(t_val)?;
                let lv_i = self.ev_i(r)?;
                let rhs = if kind == BIClo::ImBisimPathBkInner {
                    tv.imax(&lv_i.irev().map_err(|c| self.err(c))?)
                        .map_err(|c| self.err(c))?
                } else {
                    tv.imax(&lv_i).map_err(|c| self.err(c))?
                };
                let arg = self.mk_i(kv.imin(&rhs).map_err(|c| self.err(c))?)?;
                let h_val = self.do_papp(hp, arg)?;
                self.app_n(b, &[idx, h_val])
            }
            BIClo::ImBisimPathBk => {
                let (b, idx, hp, k_val, bk) = (args[0], args[1], args[2], args[3], args[4]);
                let kv = self.ev_i(k_val)?;
                let tv = self.ev_i(r)?;
                let face = FaceVal::eq0(&kv)
                    .map_err(|c| self.err(c))?
                    .or(&FaceVal::eq1(&tv).map_err(|c| self.err(c))?)
                    .map_err(|c| self.err(c))?;
                let inner_line = self.mk_biclo(
                    BIClo::ImBisimPathBkInner,
                    alloc::vec![b, idx, hp, k_val, r],
                    lv,
                )?;
                let inner = self.do_transp(inner_line, face.clone(), bk)?;
                let outer_line = self.mk_biclo(
                    BIClo::ImBisimPathBkOuter,
                    alloc::vec![b, idx, hp, k_val, r],
                    lv,
                )?;
                self.do_transp(outer_line, face, inner)
            }
            BIClo::ImBisimStepBLine => {
                let (i_ty, a, b, rv, idx, hp, k_val, bk) = (
                    args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7],
                );
                let pbk_clo =
                    self.mk_biclo(BIClo::ImBisimPathBk, alloc::vec![b, idx, hp, k_val, bk], lv)?;
                let pbk_t = self.apply_iclo(pbk_clo, r)?;
                let hp_k = self.do_papp(hp, k_val)?;
                let new_idx = self.app_n(rv, &[idx, hp_k, pbk_t])?;
                self.mk(V::IM(i_ty, a, b, rv, new_idx))
            }
            BIClo::ImBisimStepBTube => {
                let (b, idx, hp, k_val, bk, tx, ty) = (
                    args[0], args[1], args[2], args[3], args[4], args[5], args[6],
                );
                let kv = self.ev_i(k_val)?;
                let fk0 = FaceVal::eq0(&kv).map_err(|c| self.err(c))?;
                let fk1 = FaceVal::eq1(&kv).map_err(|c| self.err(c))?;
                let tx_bk = self.apply(tx, bk)?;
                let t0 = self.mk_thk_val(tx_bk)?;
                let t1 = self.mk_bthk(
                    BThk::ImBisimTailArg,
                    alloc::vec![b, idx, hp, k_val, bk, ty, r],
                    lv,
                )?;
                self.mk_sys2(self.s0, fk0, t0, fk1, t1)
            }
            _ => self.bad(),
        }
    }

    pub fn hits_bthk(&mut self, kind: BThk, args: &[Val], lv: &Lv) -> R<Val> {
        match kind {
            BThk::PoTranspPush => self.do_po_push(args[0], args[1], args[2]),
            BThk::PoTranspInl | BThk::PoTranspInr => {
                let (a_clo, p1, pf, c0, j) = (args[0], args[1], args[2], args[3], args[4]);
                let phi = self.ev_f(pf)?;
                let jv = self.ev_i(j)?;
                let f0 = FaceVal::eq0(&jv).map_err(|c| self.err(c))?;
                let f1 = FaceVal::eq1(&jv).map_err(|c| self.err(c))?;
                let c_raw = self.mk_biclo(BIClo::PoTranspC, alloc::vec![a_clo], lv)?;
                let c_line = self.mk_biclo(BIClo::ShiftAnd, alloc::vec![c_raw, j], lv)?;
                let c_j = self.do_transp(c_line, phi.or(&f0).map_err(|c| self.err(c))?, c0)?;
                let pv_r = self.apply_iclo(a_clo, j)?;
                let pv = self.whnf(pv_r)?;
                let Some(V::Pushout(_, _, _, f, g)) = self.v(pv) else {
                    return self.bad();
                };
                if kind == BThk::PoTranspInl {
                    let fc = self.apply(f, c_j)?;
                    let a_raw = self.mk_biclo(BIClo::PoTranspA, alloc::vec![a_clo], lv)?;
                    let a_line = self.mk_biclo(BIClo::ShiftOr, alloc::vec![a_raw, j], lv)?;
                    let a1 = self.do_transp(a_line, phi.or(&f1).map_err(|c| self.err(c))?, fc)?;
                    self.mk(V::PoInl(p1, a1))
                } else {
                    let gc = self.apply(g, c_j)?;
                    let b_raw = self.mk_biclo(BIClo::PoTranspB, alloc::vec![a_clo], lv)?;
                    let b_line = self.mk_biclo(BIClo::ShiftOr, alloc::vec![b_raw, j], lv)?;
                    let b1 = self.do_transp(b_line, phi.or(&f1).map_err(|c| self.err(c))?, gc)?;
                    self.mk(V::PoInr(p1, b1))
                }
            }
            BThk::SqRecUbotRev => {
                let (p, q_ty, xt, yt, pt, qt, rec_x, t) = (
                    args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7],
                );
                let tv = self.ev_i(t)?.irev().map_err(|c| self.err(c))?;
                let tr = self.mk_i(tv)?;
                self.sq_pfwd(p, q_ty, xt, yt, pt, qt, tr, IZERO, IONE, rec_x)
            }
            BThk::SqRecU0 => self.do_papp(args[0], args[1]),
            BThk::SqRecHfillU1AdjRev => {
                let (p, q_ty, xt, yt, pt, qt, rec_x, rec_y, u1_p, py, s0, t) = (
                    args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7],
                    args[8], args[9], args[10], args[11],
                );
                let tr = self.mk_i(self.ev_i(t)?.irev().map_err(|c| self.err(c))?)?;
                let u1_s = self.do_papp(u1_p, s0)?;
                let sv = self.ev_i(s0)?;
                let face = FaceVal::eq0(&sv)
                    .map_err(|c| self.err(c))?
                    .or(&FaceVal::eq1(&sv).map_err(|c| self.err(c))?)
                    .map_err(|c| self.err(c))?;
                let tube = self.mk_biclo(
                    BIClo::SqRecU,
                    alloc::vec![p, q_ty, xt, yt, pt, qt, rec_x, rec_y, s0],
                    lv,
                )?;
                self.hfill(py, face, tube, u1_s, tr)
            }
            BThk::SqRecUbotAnd => {
                let (p, q_ty, xt, yt, pt, qt, rec_x, r0, t) = (
                    args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7], args[8],
                );
                let rt = self.mk_i(
                    self.ev_i(r0)?
                        .imin(&self.ev_i(t)?)
                        .map_err(|c| self.err(c))?,
                )?;
                self.sq_pfwd(p, q_ty, xt, yt, pt, qt, rt, IZERO, IONE, rec_x)
            }
            BThk::SqRecPfwd0 | BThk::SqRecPfwd1 => {
                let (p, is_set, f, feq, q_ty, xt, yt, pt, qt, s0, k) = (
                    args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7],
                    args[8], args[9], args[10],
                );
                let is_0 = kind == BThk::SqRecPfwd0;
                let path = if is_0 { pt } else { qt };
                let r_fix = if is_0 { IZERO } else { IONE };
                let p_s = self.do_papp(path, s0)?;
                let v = self.do_setquot_rec(p, is_set, f, feq, p_s)?;
                let tk = self.mk_i(self.ev_i(k)?.irev().map_err(|c| self.err(c))?)?;
                self.sq_pfwd(p, q_ty, xt, yt, pt, qt, r_fix, s0, tk, v)
            }
            BThk::SqRecPfwdBot => {
                let (p, q_ty, xt, yt, pt, qt, rec_x, r0, k) = (
                    args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7], args[8],
                );
                let tk = self.mk_i(self.ev_i(k)?.irev().map_err(|c| self.err(c))?)?;
                self.sq_pfwd(p, q_ty, xt, yt, pt, qt, r0, IZERO, tk, rec_x)
            }
            BThk::PtRecTranspX => {
                let (p, t_ty, xt, yt, rec_x, k) =
                    (args[0], args[1], args[2], args[3], args[4], args[5]);
                let f1 = FaceVal::eq1(&self.ev_i(k)?).map_err(|c| self.err(c))?;
                let k_rev = self.mk_i(self.ev_i(k)?.irev().map_err(|c| self.err(c))?)?;
                let p1_raw = self.mk_biclo(BIClo::PtRecP1, alloc::vec![p, t_ty, xt, yt], lv)?;
                let line = self.mk_biclo(BIClo::ShiftAnd, alloc::vec![p1_raw, k_rev], lv)?;
                self.do_transp(line, f1, rec_x)
            }
            BThk::ImBisimStepATube0 => {
                let (i_ty, a, b, rv, idx_ln, tx, bk, j) = (
                    args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7],
                );
                let f1 = FaceVal::eq1(&self.ev_i(j)?).map_err(|c| self.err(c))?;
                let j_rev = self.mk_i(self.ev_i(j)?.irev().map_err(|c| self.err(c))?)?;
                let im_raw = self.mk_biclo(
                    BIClo::ImBisimTailTransp,
                    alloc::vec![i_ty, a, b, rv, idx_ln],
                    lv,
                )?;
                let line = self.mk_biclo(BIClo::ShiftAnd, alloc::vec![im_raw, j_rev], lv)?;
                let tx_bk = self.apply(tx, bk)?;
                self.do_transp(line, f1, tx_bk)
            }
            BThk::ImBisimTailArg => {
                let (b, idx, hp, k_val, bk, ty, t) = (
                    args[0], args[1], args[2], args[3], args[4], args[5], args[6],
                );
                let pbk_clo =
                    self.mk_biclo(BIClo::ImBisimPathBk, alloc::vec![b, idx, hp, k_val, bk], lv)?;
                let pbk_t = self.apply_iclo(pbk_clo, t)?;
                self.apply(ty, pbk_t)
            }
            _ => self.bad(),
        }
    }
}
