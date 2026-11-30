//! Type-directed closure NbE: semantic values, closures, `eval`, `whnf`, and Module-A elims.
use crate::iface::{FaceVal, IVal};
use crate::lvl::Lvl;
use crate::tm;
use crate::wire::{Frame, Node, node_arity, prim_op};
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
pub const IZERO: Val = Val::A(0x80);
pub const IONE: Val = Val::A(0x81);
pub const FBOT: Val = Val::A(0x86);
pub const FTOP: Val = Val::A(0x87);
pub const ITYPE: Val = Val::A(0xFE);
pub const FTYPE: Val = Val::A(0xFF);
pub const TBASE: u32 = 1 << 30;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BClo {
    TranspPi,
    HCompPi,
    IMCorecTail,
    IMHCompTail,
    IMTranspTail,
    IMBisimTail,
    IMTailCod,
    ImRelCod,
    ImBhCod1,
    ImBhCod2,
    ImBhCod3,
    ImBtCod1,
    ImBtCod2,
    ImBtCod3,
    ImBtCod4,
    ImBtCod5,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BIClo {
    HFill,
    HFillTube,
    CompSys,
    ShiftOr,
    ShiftAnd,
    Rev,
    TranspPiFill,
    TranspPiCod,
    TranspSigmaDom,
    TranspSigmaCod,
    TranspLift,
    TranspPathLine,
    TranspPathTube,
    TranspPathLam,
    HCompPathTube,
    HCompPathLam,
    HCompSigmaCod,
    HCompSigmaSnd,
    HCompLower,
    HCompSortEquiv,
    GlueA,
    GlueT,
    GlueTranspA1Tube,
    GlueTranspFib,
    GlueTranspA2Tube,
    GlueHCompATube,
    IdTranspLine,
    IdHCompUnbox,
    SwanJPath,
    SwanJLine,
    IWADom,
    IWChFin,
    IWChInf,
    IWTranspU,
    AppHFill,
    PoRecU,
    PoTranspA,
    PoTranspB,
    PoTranspC,
    PoTranspTube,
    PoTranspU,
    SqRecLine,
    SqRecPfwd,
    SqRecU1AdjTube,
    SqRecS1Tube,
    SqRecFinalTube,
    SqRecU,
    SqTranspA,
    SqTranspR,
    SqTranspP,
    SqTranspQ,
    SqTranspU,
    PtRecLine,
    PtRecTube,
    PtRecP1,
    PtRecU,
    PtTranspA,
    PtTranspU,
    ImHeadA,
    ImHeadU,
    ImTranspBFill,
    ImTranspIMLine,
    ImHCompBFill,
    ImHCompIMLine,
    ImHCompTailU,
    ImBisimBLine,
    ImBisimIdxLine,
    ImBisimPathBkInner,
    ImBisimPathBkOuter,
    ImBisimPathBk,
    ImBisimStepALine,
    ImBisimStepATube,
    ImBisimStepBLine,
    ImBisimStepBTube,
    ImBisimTailTransp,
    PApp,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BThk {
    HFillU,
    TranspPathU0,
    TranspPathB0,
    TranspPathB1,
    HCompPathU,
    HCompSortU1,
    HCompSortEquiv,
    GlueTranspT1P,
    GlueTranspPres,
    GlueTranspT1,
    GlueTranspAlpha,
    GlueTranspAlphaRev,
    GlueHCompT1,
    GlueHCompFTFill,
    GlueHCompUnglue,
    PoTranspPush,
    PoTranspInl,
    PoTranspInr,
    SqRecPfwd0,
    SqRecPfwd1,
    SqRecPfwdBot,
    SqRecUbotRev,
    SqRecU0,
    SqRecHfillU1AdjRev,
    SqRecUbotAnd,
    PtRecTranspX,
    ImBisimStepATube0,
    ImBisimTailArg,
}

#[derive(Clone)]
pub enum Clo {
    Ast {
        f: u32,
        node: u32,
        venv: u32,
        tenv: u32,
        ienv: u32,
        dval: Val,
        lam_cod: bool,
        under_bot: bool,
        lv: Lv,
    },
    Builtin(BClo, Rc<Vec<Val>>, Lv),
}

#[derive(Clone)]
pub enum IClo {
    Ast {
        f: u32,
        node: u32,
        venv: u32,
        ienv: u32,
        lv: Lv,
    },
    Const(Val),
    Builtin(BIClo, Rc<Vec<Val>>, Lv),
    BindDim(Val, u32),
}

#[derive(Clone)]
pub enum Thk {
    Ast {
        f: u32,
        node: u32,
        venv: u32,
        ienv: u32,
        lv: Lv,
    },
    Val(Val),
    Builtin(BThk, Rc<Vec<Val>>, Lv),
}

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
    Refl(bool, Val),
    Sl(Rc<Vec<u64>>),
    Mk(Rc<Vec<Val>>),
    Def(u32, Lv, Rc<Vec<Val>>),
    Neu(Val, Val),
    Ne(Rc<Ne>),
    Inf(Rc<Vec<Val>>, Lvl),
    // Module B boxed values
    I(IVal),
    F(FaceVal),
    IClo(IClo),
    Thk(Thk),
    Sys(Val, Rc<Vec<(FaceVal, Val)>>),
    Path(Val, Val, Val),
    PLam(Val),
    HComp(Val, FaceVal, Val, Val),
    Glue(Val, FaceVal, Val, Val),
    GlueIntro(Val, FaceVal, Val, Val, Val, Val),
    IdBox(Val, Val, Val, FaceVal, Val),
    Pushout(Val, Val, Val, Val, Val),
    PoInl(Val, Val),
    PoInr(Val, Val),
    PoPush(Val, Val, Val),
    SetQuot(Val, Val),
    QMk(Val, Val),
    QEq(Val, Val, Val, Val, Val),
    QTrunc(Val, Val, Val, Val, Val, Val, Val),
    PropTrunc(Val),
    TMk(Val, Val),
    TSquash(Val, Val, Val, Val),
    IM(Val, Val, Val, Val, Val),
    IMCorec(Val, Val, Val, Val, Val),
    IMBisimPath(Val, Val, Val, Val, Val, Val, Val),
    IMBisim(Val, Val, Val, Val, Val, Val, Val, Val),
    TranspIM(Val, FaceVal, Val),
}

pub struct Imp {
    pub cid: [u8; 32],
    pub def: bool,
    pub ar: u16,
    pub tr: u32,
    pub br: u32,
    pub max_rank: u32,
    pub caps: u64,
    pub ax: u64,
}

#[derive(Default)]
pub struct Chk {
    pub frames: Vec<Rc<Frame>>,
    pub tfr: Vec<Rc<Frame>>,
    pub imps: Vec<Imp>,
    pub words: Rc<Vec<u64>>,
    pub arena: Vec<V>,
    pub envs: Vec<(Val, u32, u32)>,
    pub ienvs: Vec<(Val, u32, u32)>,
    pub nbe: u32,
    pub ar: u32,
    pub stk: u32,
    pub slc: u32,
    pub vm: u64,
    pub ictx: u32,
    pub raw_glue: bool,
    pub trace: Option<(u32, u64)>,
    pub rows: Vec<crate::TraceRow>,
    pub cur: (u32, u32),
    pub memo: BTreeMap<(u32, u32), Val>,
    pub vmc: BTreeMap<(u32, u32), (Vec<Val>, Val)>,
    pub actc: BTreeMap<(u32, u32, u32, u64), Val>,
    pub env_actc: BTreeMap<(u32, u32, u32, u64), u32>,
    pub ienv_actc: BTreeMap<(u32, u32, u32, u64), u32>,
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
        (self.ictx, self.raw_glue) = (0, false);
        self.arena = Vec::new();
        self.envs = alloc::vec![(ZERO, 0, 0)];
        self.ienvs = alloc::vec![(IZERO, 0, 0)];
        (self.memo, self.vmc) = (BTreeMap::new(), BTreeMap::new());
        (self.actc, self.env_actc, self.ienv_actc) =
            (BTreeMap::new(), BTreeMap::new(), BTreeMap::new());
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
    pub fn mk_i(&mut self, iv: IVal) -> R<Val> {
        if iv.is_zero() {
            Ok(IZERO)
        } else if iv.is_one() {
            Ok(IONE)
        } else {
            self.mk(V::I(iv))
        }
    }
    pub fn mk_f(&mut self, fv: FaceVal) -> R<Val> {
        if fv.is_bot() {
            Ok(FBOT)
        } else if fv.is_top() {
            Ok(FTOP)
        } else {
            self.mk(V::F(fv))
        }
    }
    pub fn ev_i(&self, v: Val) -> R<IVal> {
        match v {
            IZERO => Ok(IVal::zero()),
            IONE => Ok(IVal::one()),
            Val::B(i) => match &self.arena[i as usize] {
                V::I(iv) => Ok(iv.clone()),
                _ => Err(self.err(612)),
            },
            _ => Err(self.err(612)),
        }
    }
    pub fn ev_f(&self, v: Val) -> R<FaceVal> {
        match v {
            FBOT => Ok(FaceVal::bot()),
            FTOP => Ok(FaceVal::top()),
            Val::B(i) => match &self.arena[i as usize] {
                V::F(fv) => Ok(fv.clone()),
                _ => Err(self.err(613)),
            },
            _ => Err(self.err(613)),
        }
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
    pub fn icons(&mut self, ienv: u32, r: Val) -> R<u32> {
        self.ar += 1;
        need!(self, self.ar > 1 << 22, 802);
        self.ienvs.push((r, ienv, self.ienvs[ienv as usize].2 + 1));
        Ok(self.ienvs.len() as u32 - 1)
    }
    pub fn elen(&self, env: u32) -> u32 {
        self.envs[env as usize].2
    }
    pub fn ilen(&self, ienv: u32) -> u32 {
        self.ienvs[ienv as usize].2
    }
    pub fn lookup(&self, mut env: u32, k: u32) -> Val {
        (0..k).for_each(|_| env = self.envs[env as usize].1);
        self.envs[env as usize].0
    }
    pub fn ilookup(&self, mut ienv: u32, k: u32) -> Val {
        (0..k).for_each(|_| ienv = self.ienvs[ienv as usize].1);
        self.ienvs[ienv as usize].0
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
        self.eval(id, self.frame(id).tr, e, 0, &Rc::new(l.to_vec()))
    }
    pub fn eval(&mut self, f: u32, raw: u32, env: u32, ienv: u32, lv: &Lv) -> R<Val> {
        rec_op!(self, {
            let v = raw >> 2;
            match raw & 3 {
                0 => {
                    let fr = self.frame(f);
                    self.eval_n(f, v, &fr, &fr.nodes[v as usize], env, ienv, lv)
                }
                1 => self.konst(v, Vec::new()),
                _ if v >= 256 => Ok(self.lookup(env, v - 256)),
                _ => Ok(Val::A(prim_op(v))),
            }
        })
    }
    fn konst(&mut self, imp: u32, l: Vec<Lvl>) -> R<Val> {
        let &Imp { def, tr, .. } = &self.imps[imp as usize];
        ret_if!(def, self.mk(V::Def(imp, Rc::new(l), Rc::new(Vec::new()))));
        let ty = self.eval(imp, tr, 0, 0, &Rc::new(l.clone()))?;
        self.neun(ty, 2, imp, l, &[])
    }
    #[allow(clippy::too_many_arguments)]
    fn eval_n(
        &mut self,
        f: u32,
        id: u32,
        fr: &Frame,
        n: &Node,
        env: u32,
        ienv: u32,
        lv: &Lv,
    ) -> R<Val> {
        let op = n.op;
        let rg = core::mem::replace(&mut self.raw_glue, false);
        let cache = matches!(op, 0x51 | 0x52)
            && fr.mfv.get(id as usize) == Some(&0)
            && fr.mfiv.get(id as usize) == Some(&0)
            && self.ictx == 0;
        if let Some((_, v)) = self.vmc.get(&(f, id)).filter(|_| cache) {
            return Ok(*v);
        }
        if op >= 0x80 {
            return self.eval_b(f, fr, n, env, ienv, lv, rg);
        }
        let nk = if matches!(op, 4 | 5 | 7) {
            1
        } else {
            node_arity(n)
        };
        let mut k = Vec::with_capacity(nk);
        for j in 0..nk {
            k.push(self.eval(f, fr.kid(n, j), env, ienv, lv)?);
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
        self.raw_glue = rg;
        let r = match op {
            0x01 => self.lookup(env, n.p),
            0x02 => self.konst(n.p, l)?,
            0x03 => self.mk(V::Sort(n.p as u8, l.into_iter().next().unwrap()))?,
            4 | 5 | 7 => {
                let c = Clo::Ast {
                    f,
                    node: fr.kid(n, 1),
                    venv: env,
                    tenv: 0,
                    ienv,
                    dval: ZERO,
                    lam_cod: false,
                    under_bot: false,
                    lv: lv.clone(),
                };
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
            0x29 | 0x2C => self.mk(V::Refl(op == 0x2C, k[1]))?,
            0x31 => Val::W(n.w),
            0x33 => self.mk(V::Sl(Rc::new(
                self.words[n.p as usize..(n.p + n.q) as usize].to_vec(),
            )))?,
            0x35 => self.mk(V::Mk(Rc::new(k.clone())))?,
            _ => self.prim(op, n.p, &k)?,
        };
        self.raw_glue = false;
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
        let rg = core::mem::replace(&mut self.raw_glue, false);
        while matches!(self.vr(x), Some(V::Def(..))) {
            self.raw_glue = rg;
            x = self.unfold(x).inspect_err(|_| {
                self.raw_glue = false;
                self.leave();
            })?;
        }
        self.raw_glue = false;
        self.leave();
        Ok(x)
    }
    /// One step of `unfold_def` (identity on non-`DEF` values).
    pub fn unfold(&mut self, x: Val) -> R<Val> {
        bail!(Some(V::Def(i, lv, sp)) = self.v(x), Ok(x));
        self.step()?;
        let rg = core::mem::replace(&mut self.raw_glue, false);
        self.raw_glue = if sp.is_empty() { rg } else { false };
        let mut cur = self.eval(i, self.imps[i as usize].br, 0, 0, &lv)?;
        for (idx, &a) in sp.iter().enumerate() {
            self.raw_glue = if idx + 1 == sp.len() { rg } else { false };
            cur = self.apply(cur, a)?;
        }
        self.raw_glue = false;
        Ok(cur)
    }
    pub fn apply(&mut self, f: Val, a: Val) -> R<Val> {
        rec_op!(self, {
            let rg = core::mem::replace(&mut self.raw_glue, false);
            match self.v(f) {
                Some(V::Lam(c)) => {
                    self.raw_glue = rg;
                    let res = self.apply_clo(&c, a);
                    self.raw_glue = false;
                    res
                }
                Some(V::Def(i, l, sp)) => self.mk(V::Def(i, l, Rc::new([&sp[..], &[a]].concat()))),
                Some(V::Inf(p, w)) => {
                    let x = self.apply(p[2], a)?;
                    self.iw_rec(p[0], p[1], &w, x)
                }
                Some(V::Neu(t, _)) | Some(V::Sys(t, _)) => {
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
            let rg = core::mem::replace(&mut self.raw_glue, false);
            match c {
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
                } => {
                    let new_venv = self.cons(*venv, a)?;
                    let old_ictx = self.ictx;
                    if *ienv != 0 {
                        self.ictx = self.ictx.max(self.ilen(*ienv));
                    }
                    let res = if *lam_cod {
                        let new_tenv = self.cons(*tenv, *dval)?;
                        self.infer(
                            &crate::infer::Cx {
                                f: *f,
                                tenv: new_tenv,
                                venv: new_venv,
                                ienv: *ienv,
                                lv: lv.clone(),
                                under_bot: *under_bot,
                            },
                            *node,
                        )
                    } else {
                        self.raw_glue = rg;
                        let r = self.eval(*f, *node, new_venv, *ienv, lv);
                        self.raw_glue = false;
                        r
                    };
                    self.ictx = old_ictx;
                    res
                }
                Clo::Builtin(kind, args, lv) => self.apply_bclo(*kind, args, lv, a),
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
                (_, Some(V::Neu(t, _))) | (_, Some(V::Sys(t, _))) => {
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
    pub fn elim(&mut self, op: u8, k: &[Val]) -> R<Val> {
        rec_op!(self, {
            let s = self.whnf(k[k.len() - 1])?;
            match (op, s, self.vr(s).cloned()) {
                (0x18, FALSE, _) | (0x1C | 0x4C, ZERO | Val::W(0), _) => Ok(k[1]),
                (0x18, TRUE, _) => Ok(k[2]),
                (0x2A | 0x2D | 0x2E, _, Some(V::Refl(_, _))) => Ok(k[3]),
                (0x2A, _, Some(V::IdBox(a_ty, a, _y, phi, p_val))) => {
                    self.do_j_f_box(a_ty, a, k[2], k[3], phi, p_val)
                }
                (0x1C, _, Some(V::Succ(m))) => {
                    let r = self.elim(op, &[k[0], k[1], k[2], m])?;
                    let h = self.apply(k[2], m)?;
                    self.apply(h, r)
                }
                (0x4C, Val::W(x), _) => {
                    let r = self.elim(op, &[k[0], k[1], k[2], Val::W(x >> 1)])?;
                    let rf = self.mk(V::Refl(false, FALSE))?;
                    let h = self.app_n(k[2], &[s, rf])?;
                    self.apply(h, r)
                }
                (_, _, Some(V::Neu(..)))
                | (_, _, Some(V::HComp(..)))
                | (_, _, Some(V::Sys(..))) => {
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
    pub fn iw(&self, v: Val) -> R<Rc<IWv>> {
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
                Some(V::Neu(ty, _)) | Some(V::HComp(ty, ..)) | Some(V::Sys(ty, _)) => {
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
        let x = if s == 0 {
            TT
        } else {
            self.mk(V::Refl(true, TT))?
        };
        self.mk(V::Li(x))
    }
    pub fn map_ih(&mut self, w: &Lvl, a: [Val; 6]) -> R<Val> {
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
    pub fn map_inf(&mut self, w: (&Lvl, &Lvl), a: [Val; 7]) -> R<Val> {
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
