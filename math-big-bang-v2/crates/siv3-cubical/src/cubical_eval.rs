//! Module-B evaluation (`eval_b`), interval closures (`apply_iclo`), thunks, and `act_val`.
use crate::R;
use crate::iface::{FaceCube, FaceVal, IVal};
use crate::nbe::*;
use crate::tm;
use crate::wire::{Frame, Node};
use alloc::rc::Rc;
use alloc::vec::Vec;

#[derive(Clone, Copy)]
enum Sub<'a> {
    Cube(FaceCube),
    Dim(u32, &'a IVal, u32),
}

impl<'a> Sub<'a> {
    fn is_empty(self) -> bool {
        matches!(self, Sub::Cube(c) if c.zero == 0 && c.one == 0)
    }
    fn apply_i(self, iv: &IVal) -> Result<IVal, u16> {
        match self {
            Sub::Cube(c) => iv.act_cube(c),
            Sub::Dim(d, rv, _) => iv.subst_dim(d, rv),
        }
    }
    fn apply_f(self, fv: &FaceVal) -> Result<FaceVal, u16> {
        match self {
            Sub::Cube(c) => fv.act_cube(c),
            Sub::Dim(d, rv, _) => fv.subst_dim(d, rv),
        }
    }
}

impl Chk {
    /// Evaluate Module-B opcodes (`0x80..=0xAD`).
    #[allow(clippy::too_many_arguments)]
    pub fn eval_b(
        &mut self,
        f: u32,
        fr: &Frame,
        n: &Node,
        env: u32,
        ienv: u32,
        lv: &Lv,
        rg: bool,
    ) -> R<Val> {
        let k = |j: usize| fr.kid(n, j);
        let op = n.op;
        match op {
            0x80 => Ok(IZERO),
            0x81 => Ok(IONE),
            0x82 => Ok(self.ilookup(ienv, n.p)),
            0x83..=0x85 => {
                let a = self.eval(f, k(0), env, ienv, lv)?;
                let av = self.ev_i(a)?;
                if op == 0x85 {
                    return self.mk_i(av.irev().map_err(|c| self.err(c))?);
                }
                let b = self.eval(f, k(1), env, ienv, lv)?;
                let bv = self.ev_i(b)?;
                let res = if op == 0x83 {
                    av.imin(&bv)
                } else {
                    av.imax(&bv)
                };
                self.mk_i(res.map_err(|c| self.err(c))?)
            }
            0x86 => Ok(FBOT),
            0x87 => Ok(FTOP),
            0x88 | 0x89 => {
                let a = self.eval(f, k(0), env, ienv, lv)?;
                let av = self.ev_i(a)?;
                let res = if op == 0x88 {
                    FaceVal::eq0(&av)
                } else {
                    FaceVal::eq1(&av)
                };
                self.mk_f(res.map_err(|c| self.err(c))?)
            }
            0x8A | 0x8B => {
                let a = self.eval(f, k(0), env, ienv, lv)?;
                let b = self.eval(f, k(1), env, ienv, lv)?;
                let (fa, fb) = (self.ev_f(a)?, self.ev_f(b)?);
                let res = if op == 0x8A { fa.and(&fb) } else { fa.or(&fb) };
                self.mk_f(res.map_err(|c| self.err(c))?)
            }
            0x8C => {
                let a_ty = self.eval(f, k(0), env, ienv, lv)?;
                let m = n.p as usize;
                let mut fvs = Vec::with_capacity(m);
                for j in 0..m {
                    let fv_val = self.eval(f, k(1 + 2 * j), env, ienv, lv)?;
                    fvs.push(self.ev_f(fv_val)?);
                }
                for (j, fv) in fvs.iter().enumerate() {
                    if fv.is_top() {
                        self.raw_glue = rg;
                        let r = self.eval(f, k(2 + 2 * j), env, ienv, lv);
                        self.raw_glue = false;
                        return r;
                    }
                }
                let mut br = Vec::new();
                for (j, fv) in fvs.into_iter().enumerate() {
                    if !fv.is_bot() {
                        let thk = self.mk_thk_ast(f, k(2 + 2 * j), env, ienv, lv)?;
                        br.push((fv, thk));
                    }
                }
                self.mk(V::Sys(a_ty, Rc::new(br)))
            }
            0x8D => {
                let a_clo = self.mk_iclo_ast(f, k(0), env, ienv, lv)?;
                let a0 = self.eval(f, k(1), env, ienv, lv)?;
                let a1 = self.eval(f, k(2), env, ienv, lv)?;
                self.mk(V::Path(a_clo, a0, a1))
            }
            0x8E => {
                let b_clo = self.mk_iclo_ast(f, k(1), env, ienv, lv)?;
                self.mk(V::PLam(b_clo))
            }
            0x8F => {
                let p = self.eval(f, k(0), env, ienv, lv)?;
                let r = self.eval(f, k(1), env, ienv, lv)?;
                self.raw_glue = rg;
                let res = self.do_papp(p, r);
                self.raw_glue = false;
                res
            }
            0x90 => {
                let a_clo = self.mk_iclo_ast(f, k(0), env, ienv, lv)?;
                let phi = self.eval(f, k(1), env, ienv, lv)?;
                let pv = self.ev_f(phi)?;
                let u0 = self.eval(f, k(2), env, ienv, lv)?;
                self.raw_glue = rg;
                let res = self.do_transp(a_clo, pv, u0);
                self.raw_glue = false;
                res
            }
            0x91 => {
                let phi = self.eval(f, k(1), env, ienv, lv)?;
                let pv = self.ev_f(phi)?;
                let u_clo = self.mk_iclo_ast(f, k(2), env, ienv, lv)?;
                if pv.is_top() {
                    self.raw_glue = rg;
                    let res = self.apply_iclo(u_clo, IONE);
                    self.raw_glue = false;
                    return res;
                }
                let a_ty = self.eval(f, k(0), env, ienv, lv)?;
                let u0 = self.eval(f, k(3), env, ienv, lv)?;
                self.raw_glue = rg;
                let res = self.do_hcomp(a_ty, pv, u_clo, u0);
                self.raw_glue = false;
                res
            }
            0x92 => {
                let a_ty = self.eval(f, k(0), env, ienv, lv)?;
                let phi = self.eval(f, k(1), env, ienv, lv)?;
                let pv = self.ev_f(phi)?;
                let t_thk = self.mk_thk_ast(f, k(2), env, ienv, lv)?;
                let e_thk = self.mk_thk_ast(f, k(3), env, ienv, lv)?;
                self.do_glue_ty(a_ty, pv, t_thk, e_thk, rg)
            }
            0x93 => {
                let a_ty = self.eval(f, k(0), env, ienv, lv)?;
                let phi = self.eval(f, k(1), env, ienv, lv)?;
                let pv = self.ev_f(phi)?;
                if pv.is_top() {
                    return self.eval(f, k(4), env, ienv, lv);
                }
                let t_thk = self.mk_thk_ast(f, k(2), env, ienv, lv)?;
                let e_thk = self.mk_thk_ast(f, k(3), env, ienv, lv)?;
                let vt_thk = self.mk_thk_ast(f, k(4), env, ienv, lv)?;
                let a_val = self.eval(f, k(5), env, ienv, lv)?;
                self.do_glue_intro(a_ty, pv, t_thk, e_thk, vt_thk, a_val)
            }
            0x94 => {
                let g = self.eval(f, k(0), env, ienv, lv)?;
                self.do_unglue(g)
            }
            0x95 => {
                let a_ty = self.eval(f, k(0), env, ienv, lv)?;
                let a = self.eval(f, k(1), env, ienv, lv)?;
                let b = self.eval(f, k(2), env, ienv, lv)?;
                let phi = self.eval(f, k(3), env, ienv, lv)?;
                let pv = self.ev_f(phi)?;
                let p = self.eval(f, k(4), env, ienv, lv)?;
                self.do_id_box(a_ty, a, b, pv, p)
            }
            0x96 => {
                let q = self.eval(f, k(0), env, ienv, lv)?;
                self.do_id_unbox(q)
            }
            0x98..=0xAD => self.eval_hits(f, fr, n, env, ienv, lv),
            _ => self.bad(),
        }
    }

    pub fn mk_iclo_ast(&mut self, f: u32, node: u32, venv: u32, ienv: u32, lv: &Lv) -> R<Val> {
        self.mk(V::IClo(IClo::Ast {
            f,
            node,
            venv,
            ienv,
            lv: lv.clone(),
        }))
    }
    pub fn mk_iclo_const(&mut self, val: Val) -> R<Val> {
        self.mk(V::IClo(IClo::Const(val)))
    }
    pub fn mk_biclo(&mut self, kind: BIClo, args: Vec<Val>, lv: &Lv) -> R<Val> {
        self.mk(V::IClo(IClo::Builtin(kind, Rc::new(args), lv.clone())))
    }
    pub fn mk_bclo(&mut self, kind: BClo, args: Vec<Val>, lv: &Lv) -> R<Val> {
        self.mk(V::Lam(Clo::Builtin(kind, Rc::new(args), lv.clone())))
    }
    pub fn mk_thk_ast(&mut self, f: u32, node: u32, venv: u32, ienv: u32, lv: &Lv) -> R<Val> {
        self.mk(V::Thk(Thk::Ast {
            f,
            node,
            venv,
            ienv,
            lv: lv.clone(),
        }))
    }
    pub fn mk_thk_val(&mut self, v: Val) -> R<Val> {
        self.mk(V::Thk(Thk::Val(v)))
    }
    pub fn mk_bthk(&mut self, kind: BThk, args: Vec<Val>, lv: &Lv) -> R<Val> {
        self.mk(V::Thk(Thk::Builtin(kind, Rc::new(args), lv.clone())))
    }
    pub fn mk_const_path(&mut self, ty: Val, a0: Val, a1: Val) -> R<Val> {
        let c = self.mk_iclo_const(ty)?;
        self.mk(V::Path(c, a0, a1))
    }
    pub fn mk_equiv_ty(&mut self, t: Val, a: Val) -> R<Val> {
        self.tm(tm::EQUIV_TY, &[t, a], &[])
    }
    pub fn mk_id_equiv(&mut self, x: Val) -> R<Val> {
        self.tm(tm::ID_EQUIV, &[x], &[])
    }
    pub fn mk_is_prop(&mut self, q: Val, p: Val) -> R<Val> {
        self.tm(tm::IS_PROP_P, &[q, p], &[])
    }
    pub fn mk_is_set(&mut self, q: Val, p: Val) -> R<Val> {
        self.tm(tm::IS_SET_P, &[q, p], &[])
    }
    pub fn mk_empty_lv() -> Lv {
        Rc::new(Vec::new())
    }

    pub fn apply_iclo(&mut self, iclo_val: Val, r: Val) -> R<Val> {
        rec_op!(self, {
            let rg = core::mem::replace(&mut self.raw_glue, false);
            let Some(V::IClo(ic)) = self.v(iclo_val) else {
                return self.bad();
            };
            match ic {
                IClo::Ast {
                    f,
                    node,
                    venv,
                    ienv,
                    lv,
                } => {
                    let new_ienv = self.icons(ienv, r)?;
                    let old_ictx = self.ictx;
                    self.ictx = self.ictx.max(self.ilen(new_ienv));
                    self.raw_glue = rg;
                    let res = self.eval(f, node, venv, new_ienv, &lv);
                    self.raw_glue = false;
                    self.ictx = old_ictx;
                    res
                }
                IClo::Const(v) => Ok(v),
                IClo::Builtin(kind, args, lv) => {
                    self.raw_glue = rg;
                    let res = self.apply_biclo(kind, &args, &lv, r);
                    self.raw_glue = false;
                    res
                }
                IClo::BindDim(body, dim) => {
                    let rv = self.ev_i(r)?;
                    self.raw_glue = rg;
                    let res = self.subst_dim_val(body, dim, &rv);
                    self.raw_glue = false;
                    res
                }
            }
        })
    }

    pub fn apply_iclo_raw_glue(&mut self, iclo_val: Val, r: Val) -> R<Val> {
        self.raw_glue = true;
        let v = self.apply_iclo(iclo_val, r);
        let res = v.and_then(|val| {
            self.raw_glue = true;
            self.whnf(val)
        });
        self.raw_glue = false;
        res
    }

    pub fn force_thk(&mut self, thk_val: Val) -> R<Val> {
        rec_op!(self, {
            let rg = core::mem::replace(&mut self.raw_glue, false);
            match self.v(thk_val) {
                Some(V::Thk(Thk::Ast {
                    f,
                    node,
                    venv,
                    ienv,
                    lv,
                })) => {
                    let old_ictx = self.ictx;
                    if ienv != 0 {
                        self.ictx = self.ictx.max(self.ilen(ienv));
                    }
                    self.raw_glue = rg;
                    let res = self.eval(f, node, venv, ienv, &lv);
                    self.raw_glue = false;
                    self.ictx = old_ictx;
                    res
                }
                Some(V::Thk(Thk::Val(v))) => Ok(v),
                Some(V::Thk(Thk::Builtin(kind, args, lv))) => {
                    self.raw_glue = rg;
                    let res = self.force_bthk(kind, &args, &lv);
                    self.raw_glue = false;
                    res
                }
                _ => Ok(thk_val),
            }
        })
    }

    pub fn act_env(&mut self, env: u32, sub: FaceCube) -> R<u32> {
        self.sub_env(env, Sub::Cube(sub))
    }

    pub fn act_ienv(&mut self, ienv: u32, sub: FaceCube) -> R<u32> {
        self.sub_ienv(ienv, Sub::Cube(sub))
    }

    fn sub_env(&mut self, mut env: u32, s: Sub<'_>) -> R<u32> {
        if env == 0 || s.is_empty() {
            return Ok(env);
        }
        let ctx_tag = ((self.ictx as u64) << 1) | (self.raw_glue as u64);
        let cube = match s {
            Sub::Cube(c) if self.trace.is_none() => Some(c),
            _ => None,
        };
        let mut items = Vec::new();
        let mut base = 0u32;
        while env != 0 {
            let k = cube.map(|c| (env, c.zero, c.one, ctx_tag));
            if let Some(k) = k
                && let Some(&cached) = self.env_actc.get(&k)
            {
                base = cached;
                break;
            }
            items.push((k, self.envs[env as usize].0));
            env = self.envs[env as usize].1;
        }
        let mut out = base;
        for (k, v) in items.into_iter().rev() {
            let av = self.sub_val(v, s)?;
            out = self.cons(out, av)?;
            if let Some(k) = k {
                self.env_actc.insert(k, out);
            }
        }
        Ok(out)
    }

    fn sub_ienv(&mut self, mut ienv: u32, s: Sub<'_>) -> R<u32> {
        if ienv == 0 || s.is_empty() {
            return Ok(ienv);
        }
        let ctx_tag = ((self.ictx as u64) << 1) | (self.raw_glue as u64);
        let cube = match s {
            Sub::Cube(c) if self.trace.is_none() => Some(c),
            _ => None,
        };
        let mut items = Vec::new();
        let mut base = 0u32;
        while ienv != 0 {
            let k = cube.map(|c| (ienv, c.zero, c.one, ctx_tag));
            if let Some(k) = k
                && let Some(&cached) = self.ienv_actc.get(&k)
            {
                base = cached;
                break;
            }
            items.push((k, self.ienvs[ienv as usize].0));
            ienv = self.ienvs[ienv as usize].1;
        }
        let mut out = base;
        for (k, v) in items.into_iter().rev() {
            let av = self.sub_val(v, s)?;
            out = self.icons(out, av)?;
            if let Some(k) = k {
                self.ienv_actc.insert(k, out);
            }
        }
        Ok(out)
    }

    fn sub_iclo_val(&mut self, ic: IClo, s: Sub<'_>) -> R<IClo> {
        Ok(match ic {
            IClo::Ast {
                f,
                node,
                venv,
                ienv,
                lv,
            } => IClo::Ast {
                f,
                node,
                venv: self.sub_env(venv, s)?,
                ienv: self.sub_ienv(ienv, s)?,
                lv,
            },
            IClo::Const(v) => IClo::Const(self.sub_val(v, s)?),
            IClo::Builtin(kind, args, lv) => {
                let na: Vec<Val> = args.iter().map(|&x| self.sub_val(x, s)).collect::<R<_>>()?;
                IClo::Builtin(kind, Rc::new(na), lv)
            }
            IClo::BindDim(body, bdim) => match s {
                Sub::Cube(c) => {
                    let c2 = if bdim < 32 {
                        let m = !(1u32 << bdim);
                        FaceCube {
                            zero: c.zero & m,
                            one: c.one & m,
                        }
                    } else {
                        c
                    };
                    if c2.zero == 0 && c2.one == 0 {
                        IClo::BindDim(body, bdim)
                    } else {
                        let old_rg = core::mem::replace(&mut self.raw_glue, true);
                        let nb = self.sub_val(body, Sub::Cube(c2));
                        self.raw_glue = old_rg;
                        IClo::BindDim(nb?, bdim)
                    }
                }
                Sub::Dim(d, rv, r_mask) => {
                    if d == bdim {
                        IClo::BindDim(body, bdim)
                    } else if bdim < 32 && (r_mask & (1u32 << bdim)) != 0 {
                        let fresh = self.ictx;
                        need!(self, fresh >= 32, 612);
                        let f_at = IVal::atom(fresh);
                        self.ictx = fresh + 1;
                        let old_rg = core::mem::replace(&mut self.raw_glue, true);
                        let b1 = self.subst_dim_val(body, bdim, &f_at);
                        let b2 = b1.and_then(|v1| {
                            self.raw_glue = true;
                            self.sub_val(v1, Sub::Dim(d, rv, r_mask))
                        });
                        self.raw_glue = old_rg;
                        self.ictx = fresh;
                        IClo::BindDim(b2?, fresh)
                    } else {
                        let old_rg = core::mem::replace(&mut self.raw_glue, true);
                        let nb = self.sub_val(body, s);
                        self.raw_glue = old_rg;
                        IClo::BindDim(nb?, bdim)
                    }
                }
            },
        })
    }

    fn sub_clo(&mut self, c: Clo, s: Sub<'_>) -> R<Clo> {
        Ok(match c {
            Clo::Ast {
                f,
                node,
                venv,
                tenv,
                ienv,
                dval,
                lam_cod,
                under_bot,
                lv,
            } => Clo::Ast {
                f,
                node,
                venv: self.sub_env(venv, s)?,
                tenv: if lam_cod {
                    self.sub_env(tenv, s)?
                } else {
                    tenv
                },
                ienv: self.sub_ienv(ienv, s)?,
                dval: if lam_cod {
                    self.sub_val(dval, s)?
                } else {
                    dval
                },
                lam_cod,
                under_bot,
                lv,
            },
            Clo::Builtin(kind, args, lv) => {
                let na: Vec<Val> = args.iter().map(|&x| self.sub_val(x, s)).collect::<R<_>>()?;
                Clo::Builtin(kind, Rc::new(na), lv)
            }
        })
    }

    fn sub_thk(&mut self, t: Thk, s: Sub<'_>) -> R<Thk> {
        Ok(match t {
            Thk::Ast {
                f,
                node,
                venv,
                ienv,
                lv,
            } => Thk::Ast {
                f,
                node,
                venv: self.sub_env(venv, s)?,
                ienv: self.sub_ienv(ienv, s)?,
                lv,
            },
            Thk::Val(v) => Thk::Val(self.sub_val(v, s)?),
            Thk::Builtin(kind, args, lv) => {
                let na: Vec<Val> = args.iter().map(|&x| self.sub_val(x, s)).collect::<R<_>>()?;
                Thk::Builtin(kind, Rc::new(na), lv)
            }
        })
    }

    pub fn act_val(&mut self, v: Val, sub: FaceCube) -> R<Val> {
        self.sub_val(v, Sub::Cube(sub))
    }

    pub fn subst_dim_val(&mut self, v: Val, dim: u32, r: &IVal) -> R<Val> {
        if dim >= 32 {
            return Ok(v);
        }
        if r.is_zero() {
            return self.act_val(
                v,
                FaceCube {
                    zero: 1u32 << dim,
                    one: 0,
                },
            );
        }
        if r.is_one() {
            return self.act_val(
                v,
                FaceCube {
                    zero: 0,
                    one: 1u32 << dim,
                },
            );
        }
        self.sub_val(v, Sub::Dim(dim, r, r.dims()))
    }

    fn sub_val(&mut self, v: Val, s: Sub<'_>) -> R<Val> {
        if s.is_empty() {
            return Ok(v);
        }
        let Val::B(idx) = v else {
            return Ok(v);
        };
        let key = match s {
            Sub::Cube(sub) if self.trace.is_none() => Some((
                idx,
                sub.zero,
                sub.one,
                ((self.ictx as u64) << 1) | (self.raw_glue as u64),
            )),
            _ => None,
        };
        if let Some(k) = key
            && let Some(&res) = self.actc.get(&k)
        {
            return Ok(res);
        }
        let out = rec_op!(self, {
            let Some(val) = self.v(v) else {
                return Ok(v);
            };
            match val {
                V::Sort(_, _) | V::Sl(_) => Ok(v),
                V::Refl(st, a) => {
                    let na = self.sub_val(a, s)?;
                    self.mk(V::Refl(st, na))
                }
                V::I(iv) => self.mk_i(s.apply_i(&iv).map_err(|c| self.err(c))?),
                V::F(fv) => self.mk_f(s.apply_f(&fv).map_err(|c| self.err(c))?),
                V::IClo(ic) => {
                    let nic = self.sub_iclo_val(ic, s)?;
                    self.mk(V::IClo(nic))
                }
                V::Thk(t) => {
                    let nt = self.sub_thk(t, s)?;
                    self.mk(V::Thk(nt))
                }
                V::Pi(d, c) => {
                    let nd = self.sub_val(d, s)?;
                    let nc = self.sub_clo(c, s)?;
                    self.mk(V::Pi(nd, nc))
                }
                V::Sigma(d, c) => {
                    let nd = self.sub_val(d, s)?;
                    let nc = self.sub_clo(c, s)?;
                    self.mk(V::Sigma(nd, nc))
                }
                V::Lam(c) => {
                    let nc = self.sub_clo(c, s)?;
                    self.mk(V::Lam(nc))
                }
                V::Pair(a, b) => {
                    let (na, nb) = (self.sub_val(a, s)?, self.sub_val(b, s)?);
                    self.mk(V::Pair(na, nb))
                }
                V::Lift(u, w, a) => {
                    let na = self.sub_val(a, s)?;
                    self.mk(V::Lift(u, w, na))
                }
                V::Li(x) => {
                    let nx = self.sub_val(x, s)?;
                    self.mk(V::Li(nx))
                }
                V::Succ(x) => {
                    let nx = self.sub_val(x, s)?;
                    self.mk(V::Succ(nx))
                }
                V::Iw(m) => {
                    let mut p = m.0;
                    for slot in &mut p {
                        *slot = self.sub_val(*slot, s)?;
                    }
                    self.mk(V::Iw(Rc::new(IWv(p, m.1, m.2.clone(), m.3.clone()))))
                }
                V::Sup(iw, a, cf, ci) => {
                    let (niw, na, ncf, nci) = (
                        self.sub_val(iw, s)?,
                        self.sub_val(a, s)?,
                        self.sub_val(cf, s)?,
                        self.sub_val(ci, s)?,
                    );
                    self.mk(V::Sup(niw, na, ncf, nci))
                }
                V::Id(st, a, x, y) => {
                    let (na, nx, ny) = (
                        self.sub_val(a, s)?,
                        self.sub_val(x, s)?,
                        self.sub_val(y, s)?,
                    );
                    self.mk(V::Id(st, na, nx, ny))
                }
                V::Mk(xs) => {
                    let nxs: Vec<Val> = xs.iter().map(|&x| self.sub_val(x, s)).collect::<R<_>>()?;
                    self.mk(V::Mk(Rc::new(nxs)))
                }
                V::Def(imp, lv, sp) => {
                    let nsp: Vec<Val> = sp.iter().map(|&x| self.sub_val(x, s)).collect::<R<_>>()?;
                    self.mk(V::Def(imp, lv, Rc::new(nsp)))
                }
                V::Inf(p, w) => {
                    let np: Vec<Val> = p.iter().map(|&x| self.sub_val(x, s)).collect::<R<_>>()?;
                    self.mk(V::Inf(Rc::new(np), w))
                }
                V::Sys(ty, br) => {
                    let mut nty_done = None;
                    let mut kept = Vec::new();
                    for &(ref phi, thk) in br.iter() {
                        let np = s.apply_f(phi).map_err(|c| self.err(c))?;
                        if np.is_top() {
                            let nt = self.sub_val(thk, s)?;
                            return self.force_thk(nt);
                        }
                        if !np.is_bot() {
                            if nty_done.is_none() {
                                nty_done = Some(self.sub_val(ty, s)?);
                            }
                            kept.push((np, self.sub_val(thk, s)?));
                        }
                    }
                    let nty = match nty_done {
                        Some(t) => t,
                        None => self.sub_val(ty, s)?,
                    };
                    self.mk(V::Sys(nty, Rc::new(kept)))
                }
                V::Path(a_clo, a0, a1) => {
                    let (na, n0, n1) = (
                        self.sub_val(a_clo, s)?,
                        self.sub_val(a0, s)?,
                        self.sub_val(a1, s)?,
                    );
                    self.mk(V::Path(na, n0, n1))
                }
                V::PLam(b_clo) => {
                    let nb = self.sub_val(b_clo, s)?;
                    self.mk(V::PLam(nb))
                }
                V::HComp(ty, phi, u_clo, u0) => {
                    let nty = self.sub_val(ty, s)?;
                    let np = s.apply_f(&phi).map_err(|c| self.err(c))?;
                    let nu = self.sub_val(u_clo, s)?;
                    let nu0 = self.sub_val(u0, s)?;
                    self.do_hcomp(nty, np, nu, nu0)
                }
                V::Glue(a, phi, t_thk, e_thk) => {
                    let rg = core::mem::replace(&mut self.raw_glue, false);
                    let na = self.sub_val(a, s)?;
                    let np = s.apply_f(&phi).map_err(|c| self.err(c))?;
                    let nt = self.sub_val(t_thk, s)?;
                    let ne = self.sub_val(e_thk, s)?;
                    self.do_glue_ty(na, np, nt, ne, rg)
                }
                V::GlueIntro(a, phi, t_thk, e_thk, vt_thk, a_val) => {
                    let na = self.sub_val(a, s)?;
                    let np = s.apply_f(&phi).map_err(|c| self.err(c))?;
                    let nt = self.sub_val(t_thk, s)?;
                    let ne = self.sub_val(e_thk, s)?;
                    let nvt = self.sub_val(vt_thk, s)?;
                    let nav = self.sub_val(a_val, s)?;
                    self.do_glue_intro(na, np, nt, ne, nvt, nav)
                }
                V::IdBox(a, x, y, phi, p) => {
                    let (na, nx, ny) = (
                        self.sub_val(a, s)?,
                        self.sub_val(x, s)?,
                        self.sub_val(y, s)?,
                    );
                    let np_f = s.apply_f(&phi).map_err(|c| self.err(c))?;
                    let np = self.sub_val(p, s)?;
                    self.do_id_box(na, nx, ny, np_f, np)
                }
                V::Pushout(a, b, c, f, g) => {
                    let (na, nb, nc, nf, ng) = (
                        self.sub_val(a, s)?,
                        self.sub_val(b, s)?,
                        self.sub_val(c, s)?,
                        self.sub_val(f, s)?,
                        self.sub_val(g, s)?,
                    );
                    self.mk(V::Pushout(na, nb, nc, nf, ng))
                }
                V::PoInl(pt, a) => {
                    let (npt, na) = (self.sub_val(pt, s)?, self.sub_val(a, s)?);
                    self.mk(V::PoInl(npt, na))
                }
                V::PoInr(pt, b) => {
                    let (npt, nb) = (self.sub_val(pt, s)?, self.sub_val(b, s)?);
                    self.mk(V::PoInr(npt, nb))
                }
                V::PoPush(pt, c, r) => {
                    let (npt, nc, nr) = (
                        self.sub_val(pt, s)?,
                        self.sub_val(c, s)?,
                        self.sub_val(r, s)?,
                    );
                    self.do_po_push(npt, nc, nr)
                }
                V::SetQuot(a, r) => {
                    let (na, nr) = (self.sub_val(a, s)?, self.sub_val(r, s)?);
                    self.mk(V::SetQuot(na, nr))
                }
                V::QMk(qt, a) => {
                    let (nqt, na) = (self.sub_val(qt, s)?, self.sub_val(a, s)?);
                    self.mk(V::QMk(nqt, na))
                }
                V::QEq(qt, a, b, rel, r) => {
                    let (nqt, na, nb, nrel, nr) = (
                        self.sub_val(qt, s)?,
                        self.sub_val(a, s)?,
                        self.sub_val(b, s)?,
                        self.sub_val(rel, s)?,
                        self.sub_val(r, s)?,
                    );
                    self.do_qeq(nqt, na, nb, nrel, nr)
                }
                V::QTrunc(qt, x, y, p, q, r, s_r) => {
                    let (nqt, nx, ny, np, nq, nr, ns) = (
                        self.sub_val(qt, s)?,
                        self.sub_val(x, s)?,
                        self.sub_val(y, s)?,
                        self.sub_val(p, s)?,
                        self.sub_val(q, s)?,
                        self.sub_val(r, s)?,
                        self.sub_val(s_r, s)?,
                    );
                    self.do_qtrunc(nqt, nx, ny, np, nq, nr, ns)
                }
                V::PropTrunc(a) => {
                    let na = self.sub_val(a, s)?;
                    self.mk(V::PropTrunc(na))
                }
                V::TMk(tt, a) => {
                    let (ntt, na) = (self.sub_val(tt, s)?, self.sub_val(a, s)?);
                    self.mk(V::TMk(ntt, na))
                }
                V::TSquash(tt, x, y, r) => {
                    let (ntt, nx, ny, nr) = (
                        self.sub_val(tt, s)?,
                        self.sub_val(x, s)?,
                        self.sub_val(y, s)?,
                        self.sub_val(r, s)?,
                    );
                    self.do_tsquash(ntt, nx, ny, nr)
                }
                V::IM(i, a, b, r, idx) => {
                    let (ni, na, nb, nr, nidx) = (
                        self.sub_val(i, s)?,
                        self.sub_val(a, s)?,
                        self.sub_val(b, s)?,
                        self.sub_val(r, s)?,
                        self.sub_val(idx, s)?,
                    );
                    self.mk(V::IM(ni, na, nb, nr, nidx))
                }
                V::IMCorec(im, s0, hs, ts, seed) => {
                    let (nim, ns, nhs, nts, nseed) = (
                        self.sub_val(im, s)?,
                        self.sub_val(s0, s)?,
                        self.sub_val(hs, s)?,
                        self.sub_val(ts, s)?,
                        self.sub_val(seed, s)?,
                    );
                    self.mk(V::IMCorec(nim, ns, nhs, nts, nseed))
                }
                V::IMBisimPath(im, rel, bh, bt, x, y, rxy) => {
                    let (nim, nrel, nbh, nbt, nx, ny, nrxy) = (
                        self.sub_val(im, s)?,
                        self.sub_val(rel, s)?,
                        self.sub_val(bh, s)?,
                        self.sub_val(bt, s)?,
                        self.sub_val(x, s)?,
                        self.sub_val(y, s)?,
                        self.sub_val(rxy, s)?,
                    );
                    self.mk(V::IMBisimPath(nim, nrel, nbh, nbt, nx, ny, nrxy))
                }
                V::IMBisim(im, rel, bh, bt, x, y, rxy, k) => {
                    let (nim, nrel, nbh, nbt, nx, ny, nrxy, nk) = (
                        self.sub_val(im, s)?,
                        self.sub_val(rel, s)?,
                        self.sub_val(bh, s)?,
                        self.sub_val(bt, s)?,
                        self.sub_val(x, s)?,
                        self.sub_val(y, s)?,
                        self.sub_val(rxy, s)?,
                        self.sub_val(k, s)?,
                    );
                    self.do_im_bisim_at(nim, nrel, nbh, nbt, nx, ny, nrxy, nk)
                }
                V::TranspIM(im_clo, phi, x0) => {
                    let nim = self.sub_val(im_clo, s)?;
                    let np = s.apply_f(&phi).map_err(|c| self.err(c))?;
                    let nx0 = self.sub_val(x0, s)?;
                    self.do_transp(nim, np, nx0)
                }
                V::Neu(ty, h) => self.sub_neutral(ty, h, s),
                V::Ne(_) => Ok(v),
            }
        });
        if let (Ok(res), Some(k)) = (out, key) {
            self.actc.insert(k, res);
        }
        out
    }

    fn sub_neutral(&mut self, ty: Val, h: Val, s: Sub<'_>) -> R<Val> {
        let Some(V::Ne(ne)) = self.v(h) else {
            return self.bad();
        };
        let op = ne.0;
        let na: Vec<Val> = ne.3.iter().map(|&x| self.sub_val(x, s)).collect::<R<_>>()?;
        match op {
            1 | 2 => {
                let nty = self.sub_val(ty, s)?;
                let nh = self.mk(V::Ne(Rc::new(Ne(op, ne.1, ne.2.clone(), na))))?;
                self.mk(V::Neu(nty, nh))
            }
            6 => self.apply(na[0], na[1]),
            0x09 | 0x0A | 0x0D => self.proj(op, na[0]),
            0x12 | 0x18 | 0x1C | 0x2A | 0x2D | 0x2E | 0x4C => self.elim(op, &na),
            0x22 => self.iw_rec(na[0], na[1], &ne.2[0], na[2]),
            0xF0 => self.map_ih(&ne.2[0], [na[0], na[1], na[2], na[3], na[4], na[5]]),
            0xF1 => self.map_inf(
                (&ne.2[0], &ne.2[1]),
                [na[0], na[1], na[2], na[3], na[4], na[5], na[6]],
            ),
            0x36..=0x39 => self.vm_proj(op, ne.1, na[0]),
            0x51 => self.silvm_step(na[0], na[1], na[2]),
            0x52 => self.silvm_exec(na[0], na[1], na[2], na[3]),
            0x53..=0x70 => {
                let nty = self.ax_ty(op, &na)?;
                self.neu(nty, op, &na)
            }
            0x3A..=0x50 => self.alu(op, &na),
            0x8F => self.do_papp(na[0], na[1]),
            0x90 => {
                let pf = self.ev_f(na[1])?;
                self.do_transp(na[0], pf, na[2])
            }
            0x94 => {
                if na.len() >= 3 && self.ev_f(na[1])?.is_top() {
                    if let Some(V::Neu(nty, _)) = self.v(na[0]) {
                        let wnty = self.whnf_v(nty)?;
                        if !matches!(wnty, Some(V::Glue(..))) {
                            let ne_v = self.force_thk(na[2])?;
                            let f = self.proj(9, ne_v)?;
                            return self.apply(f, na[0]);
                        }
                    }
                }
                self.do_unglue(na[0])
            }
            0x96 => self.do_id_unbox(na[0]),
            0x9C => self.do_po_rec(na[0], na[1], na[2], na[3], na[4]),
            0xA4 => self.do_setquot_rec(na[0], na[1], na[2], na[3], na[4]),
            0xA8 => self.do_proptrunc_rec(na[0], na[1], na[2], na[3]),
            0xAA => self.do_im_head(na[0]),
            0xAB => self.do_im_tail(na[0]),
            _ => self.bad(),
        }
    }
}
