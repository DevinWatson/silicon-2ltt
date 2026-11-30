//! Type-directed closure NbE: values, eval, eliminators, `conv` support (2LTT-SILICON-A section 9).
use crate::lvl::Lvl;
use crate::tm;
use crate::wire::{Frame, Node, arity, prim_op};
use crate::{Err, R};
use alloc::collections::BTreeMap;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec::Vec;

pub type Lv = Rc<Vec<Lvl>>;

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum Val {
    A(u8),
    W(u64),
    B(u32),
    #[default]
    Z,
}

#[derive(Clone)]
pub struct Clo(
    pub u32,
    pub u32,
    pub u32,
    pub u32,
    pub Val,
    pub bool,
    pub Lv,
);
#[derive(Clone)]
pub struct IWv(pub [Val; 8], pub u8, pub Lvl, pub Lvl);
pub struct Ne(pub u8, pub u32, pub Vec<Lvl>, pub Vec<Val>);

#[derive(Clone)]
pub enum V {
    Sort(u8, Lvl),
    Pi(Val, Clo),
    Sigma(Val, Clo),
    Lam(Clo),
    Pair(Val, Val),
    Lift(Lvl, Lvl, Val),
    Li(Val),
    Succ(Val),
    Iw(Rc<IWv>),
    Sup(Val, Val, Val, Val),
    Id(bool, Val, Val, Val),
    Refl(bool),
    Sl(Rc<Vec<u64>>),
    Mk(Rc<Vec<Val>>),
    Def(u32, Lv, Rc<Vec<Val>>),
    Neu(Val, Val),
    Ne(Rc<Ne>),
    Inf(Rc<Vec<Val>>, Lvl),
}

pub const EMPTY: Val = Val::A(0x11);
pub const UNIT: Val = Val::A(0x13);
pub const TT: Val = Val::A(0x14);
pub const BOOL: Val = Val::A(0x15);
pub const FALSE: Val = Val::A(0x16);
pub const TRUE: Val = Val::A(0x17);
pub const NAT: Val = Val::A(0x19);
pub const ZERO: Val = Val::A(0x1A);
pub const WORD: Val = Val::A(0x30);
pub const SLICE: Val = Val::A(0x32);
pub const VMS: Val = Val::A(0x34);
pub const TBASE: u32 = 1 << 30;

pub struct Imp(pub [u8; 32], pub bool, pub u16, pub u32, pub u32, pub u32);

#[derive(Default)]
pub struct Chk {
    pub frames: Vec<Rc<Frame>>,
    pub tfr: Vec<Rc<Frame>>,
    pub imps: Vec<Imp>,
    pub words: Rc<Vec<u64>>,
    pub arena: Vec<V>,
    pub envs: Vec<(Val, u32, u32)>,
    pub nbe: u32,
    pub ar: u32,
    pub stk: u32,
    pub slc: u32,
    pub vm: u64,
    pub ictx: u32,
    pub trace: Option<(u32, u64)>,
    pub rows: Vec<crate::TraceRow>,
    pub cur: (u32, u32),
    pub memo: BTreeMap<(u32, u32), Val>,
    pub vmc: BTreeMap<(u32, u32), (Vec<Val>, Val)>,
    pub iwl: BTreeMap<(u32, u32), (Lvl, Lvl)>,
    pub tc: BTreeMap<String, u32>,
    pub s0: Val,
    pub f0: Val,
}

impl Chk {
    pub fn new() -> Chk {
        let mut c = Chk::default();
        c.reset();
        c
    }
    /// Reset per-item counters and arenas (budget scope of one `ImportSig` / `ItemEntry`).
    pub fn reset(&mut self) {
        (self.nbe, self.ar, self.stk, self.slc) = (0, 0, 0, 0);
        (self.arena, self.envs) = (Vec::new(), alloc::vec![(ZERO, 0, 0)]);
        (self.memo, self.vmc) = (BTreeMap::new(), BTreeMap::new());
        (self.s0, self.f0) = (
            self.raw(V::Sort(1, Lvl::k(0))),
            self.raw(V::Sort(0, Lvl::k(0))),
        );
    }
    fn raw(&mut self, v: V) -> Val {
        self.arena.push(v);
        Val::B(self.arena.len() as u32 - 1)
    }
    pub fn frame(&self, f: u32) -> Rc<Frame> {
        if f >= TBASE {
            self.tfr[(f - TBASE) as usize].clone()
        } else {
            self.frames[f as usize].clone()
        }
    }
    pub fn err(&self, code: u16) -> Err {
        Err::new(code, self.cur.0, self.cur.1)
    }
    pub fn bad<T>(&self) -> R<T> {
        Err(self.err(602))
    }
    pub fn step(&mut self) -> R<()> {
        self.nbe += 1;
        need!(self, self.nbe > 1 << 24, 801);
        Ok(())
    }
    pub fn enter(&mut self) -> R<()> {
        self.stk += 1;
        need!(self, self.stk > 4096, 803);
        Ok(())
    }
    pub fn leave(&mut self) {
        self.stk -= 1;
    }
    pub fn mk(&mut self, v: V) -> R<Val> {
        if !matches!(v, V::Sl(_)) {
            self.ar += 1;
            need!(self, self.ar > 1 << 22, 802);
        }
        Ok(self.raw(v))
    }
    pub fn vr(&self, x: Val) -> Option<&V> {
        match x {
            Val::B(i) => Some(&self.arena[i as usize]),
            _ => None,
        }
    }
    pub fn v(&self, x: Val) -> Option<V> {
        self.vr(x).cloned()
    }
    pub fn whnf_v(&mut self, x: Val) -> R<Option<V>> {
        let w = self.whnf(x)?;
        Ok(self.v(w))
    }
    pub fn cons(&mut self, env: u32, x: Val) -> R<u32> {
        self.ar += 1;
        need!(self, self.ar > 1 << 22, 802);
        self.envs.push((x, env, self.envs[env as usize].2 + 1));
        Ok(self.envs.len() as u32 - 1)
    }
    pub fn elen(&self, env: u32) -> u32 {
        self.envs[env as usize].2
    }
    pub fn lookup(&self, mut env: u32, k: u32) -> Val {
        (0..k).for_each(|_| env = self.envs[env as usize].1);
        self.envs[env as usize].0
    }
    pub fn neu(&mut self, ty: Val, op: u8, args: &[Val]) -> R<Val> {
        self.neun(ty, op, 0, Vec::new(), args)
    }
    pub fn neun(&mut self, ty: Val, op: u8, n: u32, lv: Vec<Lvl>, args: &[Val]) -> R<Val> {
        let h = self.mk(V::Ne(Rc::new(Ne(op, n, lv, args.to_vec()))))?;
        self.mk(V::Neu(ty, h))
    }
    pub fn nvar(&mut self, ty: Val, lvl: u32) -> R<Val> {
        self.neun(ty, 1, lvl, Vec::new(), &[])
    }
    pub fn sub_lvl(&self, l: &Lvl, lv: &[Lvl]) -> R<Lvl> {
        l.subst(lv).ok_or(self.err(601))
    }
    pub fn iw_tm(&mut self, m: &IWv, src: &str, ex: &[Val], ls: &[Lvl]) -> R<Val> {
        self.tm(&tm::sub(src, m.1), &[&m.0[..7], ex].concat(), ls)
    }
    /// Evaluate the template `src` with values `env` (outermost first) and level params `l`.
    pub fn tm(&mut self, src: &str, env: &[Val], l: &[Lvl]) -> R<Val> {
        let id = match self.tc.get(src) {
            Some(&i) => i,
            None => {
                self.tfr.push(Rc::new(tm::compile(src)));
                let i = TBASE + self.tfr.len() as u32 - 1;
                self.tc.insert(src.into(), i);
                i
            }
        };
        let mut e = 0;
        for &x in env {
            e = self.cons(e, x)?;
        }
        self.eval(id, self.frame(id).tr, e, &Rc::new(l.to_vec()))
    }
    pub fn eval(&mut self, f: u32, raw: u32, env: u32, lv: &Lv) -> R<Val> {
        rec_op!(self, {
            let v = raw >> 2;
            match raw & 3 {
                0 => {
                    let fr = self.frame(f);
                    self.eval_n(f, v, &fr, &fr.nodes[v as usize], env, lv)
                }
                1 => self.konst(v, Vec::new()),
                _ if v >= 256 => Ok(self.lookup(env, v - 256)),
                _ => Ok(Val::A(prim_op(v))),
            }
        })
    }
    fn konst(&mut self, imp: u32, l: Vec<Lvl>) -> R<Val> {
        let &Imp(_, def, _, tr, _, _) = &self.imps[imp as usize];
        ret_if!(def, self.mk(V::Def(imp, Rc::new(l), Rc::new(Vec::new()))));
        let ty = self.eval(imp, tr, 0, &Rc::new(l.clone()))?;
        self.neun(ty, 2, imp, l, &[])
    }
    fn eval_n(&mut self, f: u32, id: u32, fr: &Frame, n: &Node, env: u32, lv: &Lv) -> R<Val> {
        let op = n.op;
        let cache = matches!(op, 0x51 | 0x52) && fr.mfv.get(id as usize) == Some(&0);
        if let Some((_, v)) = self.vmc.get(&(f, id)).filter(|_| cache) {
            return Ok(*v);
        }
        let nk = if matches!(op, 4 | 5 | 7) {
            1
        } else {
            arity(op).unwrap_or(0)
        };
        let mut k = Vec::with_capacity(nk);
        for j in 0..nk {
            k.push(self.eval(f, fr.kid(n, j), env, lv)?);
        }
        let nl = match op {
            2 => n.q as usize,
            3 => 1,
            0xB => 2,
            _ => 0,
        };
        let l: Vec<Lvl> = (0..nl)
            .map(|j| self.sub_lvl(&fr.lvls[n.ls as usize + j], lv))
            .collect::<R<_>>()?;
        let iwl = match self.iwl.get(&(f, id)) {
            Some((a, b)) if matches!(op, 0x20 | 0x22) => {
                (self.sub_lvl(a, lv)?, self.sub_lvl(b, lv)?)
            }
            _ => (Lvl::k(0), Lvl::k(0)),
        };
        let r = match op {
            0x01 => self.lookup(env, n.p),
            0x02 => self.konst(n.p, l)?,
            0x03 => self.mk(V::Sort(n.p as u8, l.into_iter().next().unwrap()))?,
            4 | 5 | 7 => {
                let c = Clo(f, fr.kid(n, 1), env, 0, ZERO, false, lv.clone());
                self.mk(if op == 4 {
                    V::Pi(k[0], c)
                } else if op == 7 {
                    V::Sigma(k[0], c)
                } else {
                    V::Lam(c)
                })?
            }
            0x06 => self.apply(k[0], k[1])?,
            0x08 => self.mk(V::Pair(k[1], k[2]))?,
            0x0B => self.mk(V::Lift(l[0].clone(), l[1].clone(), k[0]))?,
            0x0C => self.mk(V::Li(k[1]))?,
            0x11 | 0x13..=0x17 | 0x19 | 0x1A | 0x30 | 0x32 | 0x34 => Val::A(op),
            0x1B => self.mk(V::Succ(k[0]))?,
            0x20 => {
                let p = k.clone().try_into().unwrap_or([ZERO; 8]);
                self.mk(V::Iw(Rc::new(IWv(p, n.p as u8, iwl.0.max(&iwl.1), iwl.1))))?
            }
            0x21 => {
                let w = self.whnf(k[0])?;
                self.mk(V::Sup(w, k[1], k[2], k[3]))?
            }
            0x22 => self.iw_rec(k[0], k[1], &iwl.0, k[2])?,
            0x28 | 0x2B => self.mk(V::Id(op == 0x2B, k[0], k[1], k[2]))?,
            0x29 | 0x2C => self.mk(V::Refl(op == 0x2C))?,
            0x31 => Val::W(n.w),
            0x33 => self.mk(V::Sl(Rc::new(
                self.words[n.p as usize..(n.p + n.q) as usize].to_vec(),
            )))?,
            0x35 => self.mk(V::Mk(Rc::new(k.clone())))?,
            _ => self.prim(op, n.p, &k)?,
        };
        if cache {
            self.vmc.insert((f, id), (k, r));
        }
        Ok(r)
    }
    /// Dispatch an eliminator or primitive operation on already-evaluated operands.
    pub fn prim(&mut self, op: u8, n: u32, k: &[Val]) -> R<Val> {
        match op {
            0x09 | 0x0A | 0x0D => self.proj(op, k[0]),
            0x12 | 0x18 | 0x1C | 0x2A | 0x2D | 0x2E | 0x4C => self.elim(op, k),
            0x36..=0x39 => self.vm_proj(op, n, k[0]),
            0x51 => self.silvm_step(k[0], k[1], k[2]),
            0x52 => self.silvm_exec(k[0], k[1], k[2], k[3]),
            0x53..=0x70 => {
                let ty = self.ax_ty(op, k)?;
                self.neu(ty, op, k)
            }
            _ => self.alu(op, k),
        }
    }
    pub fn whnf(&mut self, mut x: Val) -> R<Val> {
        self.enter()?;
        while matches!(self.vr(x), Some(V::Def(..))) {
            x = self.unfold(x).inspect_err(|_| self.leave())?;
        }
        self.leave();
        Ok(x)
    }
    /// One step of `unfold_def` (identity on non-`DEF` values).
    pub fn unfold(&mut self, x: Val) -> R<Val> {
        bail!(Some(V::Def(i, lv, sp)) = self.v(x), Ok(x));
        self.step()?;
        let mut cur = self.eval(i, self.imps[i as usize].4, 0, &lv)?;
        for &a in sp.iter() {
            cur = self.apply(cur, a)?;
        }
        Ok(cur)
    }
    pub fn apply(&mut self, f: Val, a: Val) -> R<Val> {
        rec_op!(self, {
            match self.v(f) {
                Some(V::Lam(c)) => self.apply_clo(&c, a),
                Some(V::Def(i, l, sp)) => self.mk(V::Def(i, l, Rc::new([&sp[..], &[a]].concat()))),
                Some(V::Inf(p, w)) => {
                    let x = self.apply(p[2], a)?;
                    self.iw_rec(p[0], p[1], &w, x)
                }
                Some(V::Neu(t, _)) => {
                    bail!(Some(V::Pi(_, c)) = self.whnf_v(t)?, self.bad());
                    let rt = self.apply_clo(&c, a)?;
                    self.neu(rt, 6, &[f, a])
                }
                _ => self.bad(),
            }
        })
    }
    pub fn apply_clo(&mut self, c: &Clo, a: Val) -> R<Val> {
        rec_op!(self, {
            let venv = self.cons(c.2, a)?;
            if c.5 {
                let tenv = self.cons(c.3, c.4)?;
                self.infer(&crate::infer::Cx(c.0, tenv, venv, c.6.clone()), c.1)
            } else {
                self.eval(c.0, c.1, venv, &c.6)
            }
        })
    }
    pub fn app_n(&mut self, f: Val, a: &[Val]) -> R<Val> {
        a.iter().try_fold(f, |f, &x| self.apply(f, x))
    }
    /// `fst` (9), `snd` (10) and `lower` (0x0D) of a value.
    pub fn proj(&mut self, op: u8, p: Val) -> R<Val> {
        rec_op!(self, {
            let p = self.whnf(p)?;
            match (op, self.vr(p).cloned()) {
                (9, Some(V::Pair(a, _))) | (10, Some(V::Pair(_, a))) | (0x0D, Some(V::Li(a))) => {
                    Ok(a)
                }
                (_, Some(V::Neu(t, _))) => {
                    let ty = match (op, self.whnf_v(t)?) {
                        (9, Some(V::Sigma(a, _))) | (0x0D, Some(V::Lift(_, _, a))) => a,
                        (10, Some(V::Sigma(_, c))) => {
                            let a = self.proj(9, p)?;
                            self.apply_clo(&c, a)?
                        }
                        _ => return self.bad(),
                    };
                    self.neu(ty, op, &[p])
                }
                _ => self.bad(),
            }
        })
    }
    /// `Empty.rec`, `Bool.rec`, `Nat.rec`, `J_f`, `J_s`, `K_s`, `w64_bin_rec` (scrutinee last).
    fn elim(&mut self, op: u8, k: &[Val]) -> R<Val> {
        rec_op!(self, {
            let s = self.whnf(k[k.len() - 1])?;
            match (op, s, self.vr(s)) {
                (0x18, FALSE, _) | (0x1C | 0x4C, ZERO | Val::W(0), _) => Ok(k[1]),
                (0x18, TRUE, _) => Ok(k[2]),
                (0x2A | 0x2D | 0x2E, _, Some(V::Refl(_))) => Ok(k[3]),
                (0x1C, _, Some(&V::Succ(m))) => {
                    let r = self.elim(op, &[k[0], k[1], k[2], m])?;
                    let h = self.apply(k[2], m)?;
                    self.apply(h, r)
                }
                (0x4C, Val::W(x), _) => {
                    let r = self.elim(op, &[k[0], k[1], k[2], Val::W(x >> 1)])?;
                    let rf = self.mk(V::Refl(false))?;
                    let h = self.app_n(k[2], &[s, rf])?;
                    self.apply(h, r)
                }
                (_, _, Some(V::Neu(..))) => {
                    let t = match op {
                        0x2A | 0x2D => self.app_n(k[2], &[k[4], s])?,
                        0x2E => self.apply(k[2], s)?,
                        _ => self.apply(k[0], s)?,
                    };
                    let mut a = k.to_vec();
                    a[k.len() - 1] = s;
                    self.neu(t, op, &a)
                }
                _ => self.bad(),
            }
        })
    }
    fn iw(&self, v: Val) -> R<Rc<IWv>> {
        match self.v(v) {
            Some(V::Iw(m)) => Ok(m),
            _ => self.bad(),
        }
    }
    /// `IW.rec` with motive level `w` (R-IW-BETA).
    pub fn iw_rec(&mut self, p: Val, st: Val, w: &Lvl, t: Val) -> R<Val> {
        rec_op!(self, {
            let t = self.whnf(t)?;
            match self.v(t) {
                Some(V::Sup(iw, a, cf, ci)) => {
                    let m = self.iw(iw)?;
                    let [_, _, kf, rf, hi, _, _, i] = m.0;
                    let (r, n, h) = (
                        self.app_n(rf, &[i, a])?,
                        self.app_n(kf, &[i, a])?,
                        self.app_n(hi, &[i, a])?,
                    );
                    let wi = m.3.max(w);
                    let ih = self.map_ih(w, [iw, p, st, r, n, cf])?;
                    let ihi = self.map_inf((w, &wi), [iw, p, st, i, a, h, ci])?;
                    self.app_n(st, &[i, a, cf, ci, ih, ihi])
                }
                Some(V::Neu(ty, _)) => {
                    let ty = self.whnf(ty)?;
                    let m = self.iw(ty)?;
                    let rt = self.app_n(p, &[m.0[7], t])?;
                    self.neun(rt, 0x22, 0, alloc::vec![w.clone()], &[p, st, t])
                }
                _ => self.bad(),
            }
        })
    }
    fn tt_at(&mut self, s: u8) -> R<Val> {
        let x = if s == 0 { TT } else { self.mk(V::Refl(true))? };
        self.mk(V::Li(x))
    }
    fn map_ih(&mut self, w: &Lvl, a: [Val; 6]) -> R<Val> {
        rec_op!(self, {
            let ([iw, p, st, r, _, c], n) = (a, self.whnf(a[4])?);
            let m = self.iw(iw)?;
            match (n, self.vr(n)) {
                (ZERO, _) => self.tt_at(m.1),
                (_, Some(&V::Succ(k))) => {
                    let (x, y) = (self.proj(9, c)?, self.proj(10, c)?);
                    let (rx, ry) = (
                        self.iw_rec(p, st, w, x)?,
                        self.map_ih(w, [iw, p, st, r, k, y])?,
                    );
                    self.mk(V::Pair(rx, ry))
                }
                _ => {
                    let ty = self.iw_tm(&m, tm::CHIH, &[p, r, n, c], &[m.2.clone(), w.clone()])?;
                    self.neun(ty, 0xF0, 0, alloc::vec![w.clone()], &a)
                }
            }
        })
    }
    fn map_inf(&mut self, w: (&Lvl, &Lvl), a: [Val; 7]) -> R<Val> {
        rec_op!(self, {
            let ([iw, p, st, i, x, _, c], h) = (a, self.whnf(a[5])?);
            let m = self.iw(iw)?;
            match h {
                FALSE => self.tt_at(m.1),
                TRUE => self.mk(V::Inf(Rc::new(alloc::vec![p, st, c]), w.0.clone())),
                _ => {
                    let ls = [m.2.clone(), w.0.clone(), w.1.clone()];
                    let ty = self.iw_tm(&m, tm::IHI, &[p, i, x, c], &ls)?;
                    self.neun(ty, 0xF1, 0, alloc::vec![w.0.clone()], &a)
                }
            }
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tt_at_stages() {
        let mut c = Chk::new();
        let f = c.tt_at(0).unwrap();
        let s = c.tt_at(1).unwrap();
        assert!(matches!(c.v(f), Some(V::Li(TT))));
        assert!(matches!(c.v(s), Some(V::Li(r)) if matches!(c.v(r), Some(V::Refl(true)))));
    }
}
