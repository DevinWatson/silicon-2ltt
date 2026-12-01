import Silicon2LTT.Syntax
import Silicon2LTT.SiliconAxioms

/-!
# `Silicon2LTT.Typing`: Inductive Typing Judgment `HasType`, Conversion `Conv` & Negative Metatheorems

Faithful mechanized typing and type-directed definitional conversion rules for
`2LTT-SILICON-A` (Module A, `caps = 0`, `axiom_mask = 0x0000`), encoding the exact
kernel discipline audited in `check/siv3_check.c` and `crates/siv3-kernel/src/infer.rs`:

1. **Equal-level head-only stage subtyping (`SubSort`)**: `Sort F u ≤ Sort S u` ONLY at
   equal universe level (`u = v`); NO universe cumulativity (`u < v` forbidden), NO `S ≤ F`.
2. **Stage-polymorphic `Lift`**: `Lift u v A : Sort s (max u v)` strictly preserves stage `s`
   and requires exact source level `u`.
3. **Type-directed eta in `Conv`**: `Unit`-η, `Pi`-η, `Sigma`-η, and `Lift`-η (NEVER on
   `IW`, `IdF`, `EqS`, `VmState`, `Bool`, `Nat`, `Word64`, `WordSlice`).
4. **Proof-irrelevant canonical `ReflF`/`ReflS` conversion** (canonical `Refl` vs `Refl`
   converts; `Refl` vs neutral does NOT convert).
5. **Exact stage discipline for `IW`/`IWRec`, `IdF`/`Jf`, `EqS`/`Js`/`Ks`**:
   - `IW F` requires fibrant `I, A, B` (`Stage.F`); `IW S` accepts any stages; result omits `uI`
     (`uI ≤ 3` allowed even when `max uA uB = 0`, full Large-Index Hybrid `IW`!).
   - `IWRec` strictly locks motive stage `s_P = W.stage`.
   - `IdF`/`ReflF`/`Jf` strictly require `Stage.F` type & motive.
   - `EqS`/`ReflS`/`Js`/`Ks` strictly require `Stage.S` motive (any stage `A`).
6. **All 30 primitive silicon axioms `OP_AX_*` (`0x53`–`0x70`)** with exact dependent premises
   and result types (`Tm.axResultTy`), NEVER folded to `ReflF`/`ReflS` in `Conv`.

Also proves the syntactic negative metatheorems `not_sub_S_F` and `not_cumulativity`.
-/

namespace Silicon2LTT

/-- Top universe level of the bounded 4-level hierarchy (`Sort s 0 : Sort s 1 : Sort s 2 : Sort s 3`). -/
def MAX_UNIV : Nat := 3

/-- Head-only universe subtyping (`R-LE` in `spec/2LTT-SILICON-A.md` §4.1):
    `Sort F u ≤ Sort S u` ONLY at equal universe level; NO cumulativity, NO `S ≤ F`. -/
inductive SubSort : Stage × Nat → Stage × Nat → Prop where
  | refl (s : Stage) (u : Nat) : SubSort (s, u) (s, u)
  | f_to_s (u : Nat) : SubSort (.F, u) (.S, u)

/-! ### Negative Metatheorems on `SubSort` -/

/-- Strict exo universes NEVER coerce into fibrant universes (`ERR INFER 607`). -/
theorem not_sub_S_F (u : Nat) : ¬ SubSort (.S, u) (.F, u) := by
  intro h
  cases h

/-- Strict exo universes NEVER coerce into fibrant universes at ANY level. -/
theorem not_sub_S_F_any (u v : Nat) : ¬ SubSort (.S, u) (.F, v) := by
  intro h
  cases h

/-- NO universe cumulativity (`Sort F 0 ⋠ Sort F 1`, `ERR CONV 701`). -/
theorem not_cumulativity : ¬ SubSort (.F, 0) (.F, 1) := by
  intro h
  cases h

/-- General non-cumulativity: distinct levels NEVER subtype regardless of stage. -/
theorem not_cumulativity_general {s1 s2 : Stage} {u v : Nat} (hne : u ≠ v) :
    ¬ SubSort (s1, u) (s2, v) := by
  intro h
  cases h <;> exact hne rfl

theorem subSort_level_eq {s1 s2 : Stage} {u v : Nat} (h : SubSort (s1, u) (s2, v)) : u = v := by
  cases h <;> rfl

theorem subSort_trans {a b c : Stage × Nat} (h1 : SubSort a b) (h2 : SubSort b c) : SubSort a c := by
  cases h1 <;> cases h2 <;> constructor

theorem subSort_antisymm {a b : Stage × Nat} (h1 : SubSort a b) (h2 : SubSort b a) : a = b := by
  cases h1 <;> cases h2 <;> rfl

theorem stage_join_eq_F {s1 s2 : Stage} : Stage.join s1 s2 = .F ↔ s1 = .F ∧ s2 = .F := by
  cases s1 <;> cases s2 <;> decide

/-! ### Context Lookup and Canonical Nat/IW Term Helpers -/

/-- De Bruijn context lookup with exact weakening shift (`R-VAR`). -/
inductive CtxGet : Ctx → Nat → Tm → Prop where
  | zero (A : Tm) (Γ : Ctx) : CtxGet (A :: Γ) 0 (A.shift 1 0)
  | succ (A B : Tm) (Γ : Ctx) (k : Nat) :
      CtxGet Γ k B → CtxGet (A :: Γ) (k + 1) (B.shift 1 0)

/-- Unary syntactic numeral `natOfNat n : Nat`. -/
def Tm.natOfNat : _root_.Nat → Tm
  | 0 => .Zero
  | n + 1 => .Succ (Tm.natOfNat n)

/-- Syntactic finite-IH mapping `do_iw_map_ih` for concrete `n : Nat` (`R-IW-MAP-IH`). -/
def IWDesc.iwMapFin (W : IWDesc) (P : Tm) (w : Nat) (step r : Tm) : Nat → Tm → Tm
  | 0, _ => Tm.ttAt W.stage w
  | m + 1, cf =>
      let uW := W.uW
      let rm := Tm.appArr 0 W.uI .Nat W.I r (Tm.natOfNat m)
      let wHead := W.apply rm
      let chTail := W.childrenFinAt r (Tm.natOfNat m)
      let cfHead := .Fst uW uW wHead (chTail.shift 1 0) cf
      let cfTail := .Snd uW uW wHead (chTail.shift 1 0) cf
      let fstTy := W.appP w P rm cfHead
      let sndTy := W.ihFinAt P w r (Tm.natOfNat m) cfTail
      .Pair w w fstTy (sndTy.shift 1 0)
        (W.recTm w rm P step cfHead)
        (W.iwMapFin P w step r m cfTail)

/-- Syntactic infinite-IH mapping `do_iw_map_ih_inf` for concrete `b0 : Bool` (`R-IW-MAP-INF`). -/
def IWDesc.iwMapInf (W : IWDesc) (sA sB : Stage) (P : Tm) (w : Nat) (step i a : Tm) : Bool → Tm → Tm
  | false, _ => Tm.ttAt W.stage (max W.uB w)
  | true, ci =>
      let bTy := W.appB sA sB i a
      let r1 := (W.shift 1 0).appRInf sA sB (i.shift 1 0) (a.shift 1 0) (.Var 0)
      let b2 := (W.shift 1 0).appB sA sB (i.shift 1 0) (a.shift 1 0)
      let r2 := (W.shift 2 0).appRInf sA sB (i.shift 2 0) (a.shift 2 0) (.Var 0)
      let ciApp := .App W.uB W.uW b2 ((W.shift 2 0).apply r2) (ci.shift 1 0) (.Var 0)
      let codTy := (W.shift 1 0).appP w (P.shift 1 0) r1 ciApp
      .Lam W.uB w bTy codTy
        ((W.shift 1 0).recTm w r1 (P.shift 1 0) (step.shift 1 0) ciApp)

/-- Exact 6-argument Church-style application `step idx a cf ci ihf ihi` matching `W.recStepTy`. -/
def IWDesc.appStep (W : IWDesc) (sA sB : Stage) (P : Tm) (w : Nat)
    (step idx a cf ci ihf ihi : Tm) : Tm :=
  let uW := W.uW
  let wInf := max W.uB w
  let u5 := max wInf w
  let u4 := max w u5
  let u3 := max uW u4
  let u2 := max uW u3
  let u1 := max W.uA u2
  -- 1. apply to `idx : W.I`
  let body1 :=
    .Pi W.uA u2 ((W.shift 1 0).appA sA (.Var 0))
      (.Pi uW u3 ((W.shift 2 0).childrenFin sA (.Var 1) (.Var 0))
        (.Pi uW u4 ((W.shift 3 0).childrenInf sA sB (.Var 2) (.Var 1))
          (Tm.arr w u5
            ((W.shift 4 0).ihFinAt (P.shift 4 0) w
              ((W.shift 4 0).appRFinFn sA (.Var 3) (.Var 2))
              ((W.shift 4 0).appKFin sA (.Var 3) (.Var 2))
              (.Var 1))
            (Tm.arr wInf w
              ((W.shift 4 0).ihInf sA sB (P.shift 4 0) w (.Var 3) (.Var 2) (.Var 0))
              ((W.shift 4 0).appP w (P.shift 4 0) (.Var 3)
                ((W.shift 4 0).intro (.Var 3) (.Var 2) (.Var 1) (.Var 0)))))))
  let s1 := .App W.uI u1 W.I body1 step idx
  -- 2. apply to `a : W.A idx`
  let body2 :=
    .Pi uW u3 ((W.shift 1 0).childrenFin sA (idx.shift 1 0) (.Var 0))
      (.Pi uW u4 ((W.shift 2 0).childrenInf sA sB (idx.shift 2 0) (.Var 1))
        (Tm.arr w u5
          ((W.shift 3 0).ihFinAt (P.shift 3 0) w
            ((W.shift 3 0).appRFinFn sA (idx.shift 3 0) (.Var 2))
            ((W.shift 3 0).appKFin sA (idx.shift 3 0) (.Var 2))
            (.Var 1))
          (Tm.arr wInf w
            ((W.shift 3 0).ihInf sA sB (P.shift 3 0) w (idx.shift 3 0) (.Var 2) (.Var 0))
            ((W.shift 3 0).appP w (P.shift 3 0) (idx.shift 3 0)
              ((W.shift 3 0).intro (idx.shift 3 0) (.Var 2) (.Var 1) (.Var 0))))))
  let s2 := .App W.uA u2 (W.appA sA idx) body2 s1 a
  -- 3. apply to `cf : ChildrenFin idx a`
  let body3 :=
    .Pi uW u4 ((W.shift 1 0).childrenInf sA sB (idx.shift 1 0) (a.shift 1 0))
      (Tm.arr w u5
        ((W.shift 2 0).ihFinAt (P.shift 2 0) w
          ((W.shift 2 0).appRFinFn sA (idx.shift 2 0) (a.shift 2 0))
          ((W.shift 2 0).appKFin sA (idx.shift 2 0) (a.shift 2 0))
          (.Var 1))
        (Tm.arr wInf w
          ((W.shift 2 0).ihInf sA sB (P.shift 2 0) w (idx.shift 2 0) (a.shift 2 0) (.Var 0))
          ((W.shift 2 0).appP w (P.shift 2 0) (idx.shift 2 0)
            ((W.shift 2 0).intro (idx.shift 2 0) (a.shift 2 0) (.Var 1) (.Var 0)))))
  let s3 := .App uW u3 (W.childrenFin sA idx a) body3 s2 cf
  -- 4. apply to `ci : ChildrenInf idx a`
  let body4 :=
    Tm.arr w u5
      ((W.shift 1 0).ihFinAt (P.shift 1 0) w
        ((W.shift 1 0).appRFinFn sA (idx.shift 1 0) (a.shift 1 0))
        ((W.shift 1 0).appKFin sA (idx.shift 1 0) (a.shift 1 0))
        (cf.shift 1 0))
      (Tm.arr wInf w
        ((W.shift 1 0).ihInf sA sB (P.shift 1 0) w (idx.shift 1 0) (a.shift 1 0) (.Var 0))
        ((W.shift 1 0).appP w (P.shift 1 0) (idx.shift 1 0)
          ((W.shift 1 0).intro (idx.shift 1 0) (a.shift 1 0) (cf.shift 1 0) (.Var 0))))
  let s4 := .App uW u4 (W.childrenInf sA sB idx a) body4 s3 ci
  -- 5. apply to `ihf : IHFin`
  let ihfTy := W.ihFinAt P w (W.appRFinFn sA idx a) (W.appKFin sA idx a) cf
  let ihiTy := W.ihInf sA sB P w idx a ci
  let resTy := W.appP w P idx (W.intro idx a cf ci)
  let s5 := Tm.appArr w u5 ihfTy (Tm.arr wInf w ihiTy resTy) s4 ihf
  -- 6. apply to `ihi : IHInf`
  Tm.appArr wInf w ihiTy resTy s5 ihi

/-- Ground `Word64` unary ALU evaluation (`0x42`). -/
def evalAlu1 : AluOp1 → BitVec 64 → BitVec 64
  | .clz, a => Silicon.w64_clz a

/-- Ground `Word64` binary ALU evaluation (`0x3E`–`0x47`, `0x49`–`0x4B`). -/
def evalAlu2 : AluOp2 → BitVec 64 → BitVec 64 → Tm
  | .mulLo,   a, b => .W64Lit (Silicon.w64_mul_lo a b)
  | .mulHi,   a, b => .W64Lit (Silicon.w64_mul_hi a b)
  | .clmulLo, a, b => .W64Lit (Silicon.w64_clmul_lo a b)
  | .clmulHi, a, b => .W64Lit (Silicon.w64_clmul_hi a b)
  | .shl,     a, b => .W64Lit (Silicon.w64_shl a b)
  | .shr,     a, b => .W64Lit (Silicon.w64_shr a b)
  | .and,     a, b => .W64Lit (Silicon.w64_and a b)
  | .or,      a, b => .W64Lit (Silicon.w64_or a b)
  | .xor,     a, b => .W64Lit (Silicon.w64_xor a b)
  | .eq,      a, b => if Silicon.w64_eq a b then .BTrue else .BFalse
  | .lt,      a, b => if Silicon.w64_lt a b then .BTrue else .BFalse
  | .bit,     a, b => if Silicon.w64_bit a b then .BTrue else .BFalse

/-- Ground `Word64` ternary ALU evaluation (`0x3A`–`0x3D`, `0x48`). -/
def evalAlu3 : AluOp3 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64
  | .addLo,   a, b, c => Silicon.w64_add_lo a b c
  | .addCout, a, b, c => Silicon.w64_add_cout a b c
  | .subLo,   a, b, c => Silicon.w64_sub_lo a b c
  | .subBout, a, b, c => Silicon.w64_sub_bout a b c
  | .cmov,    a, b, c => Silicon.w64_cmov a b c

/-! ### Mutual Inductive Judgments: `CtxOk`, `HasType`, `Conv`, `AxArgsOk` -/

mutual

/-- Context well-formedness derivations (`⊢ Γ ctx`). -/
inductive CtxOk : Ctx → Type where
  | nil : CtxOk []
  | cons {Γ : Ctx} {A : Tm} {s : Stage} {u : Nat} :
      CtxOk Γ → u ≤ MAX_UNIV → HasType Γ A (.Sort s u) → CtxOk (A :: Γ)

/-- Exact premise typing derivations for all 30 primitive silicon axioms `0x53`–`0x70` (`2LTT-SILICON-A.md` §8.5). -/
inductive AxArgsOk : Ctx → Nat → (op : AxOp) → (Fin op.arity → Tm) → Type where
  | binRecF {Γ : Ctx} {w : Nat} {args : Fin 5 → Tm} :
      w < MAX_UNIV →
      HasType Γ (args 0) (Tm.arr 0 (w + 1) .Word64 (.Sort .F w)) →
      HasType Γ (args 1) (Tm.appArr 0 (w + 1) .Word64 (.Sort .F w) (args 0) (.W64Lit 0)) →
      HasType Γ (args 2) (Tm.w64BinStepTy .F w (args 0)) →
      HasType Γ (args 3) .Word64 →
      HasType Γ (args 4) (.IdF 0 .Bool (Tm.w64Eq (args 3) (.W64Lit 0)) .BFalse) →
      AxArgsOk Γ w .OP_AX_W64_BIN_REC_STEP_F args
  | binRecS {Γ : Ctx} {w : Nat} {args : Fin 5 → Tm} :
      w < MAX_UNIV →
      HasType Γ (args 0) (Tm.arr 0 (w + 1) .Word64 (.Sort .S w)) →
      HasType Γ (args 1) (Tm.appArr 0 (w + 1) .Word64 (.Sort .S w) (args 0) (.W64Lit 0)) →
      HasType Γ (args 2) (Tm.w64BinStepTy .S w (args 0)) →
      HasType Γ (args 3) .Word64 →
      HasType Γ (args 4) (.IdF 0 .Bool (Tm.w64Eq (args 3) (.W64Lit 0)) .BFalse) →
      AxArgsOk Γ w .OP_AX_W64_BIN_REC_STEP_S args
  | silvmExecStep {Γ : Ctx} {args : Fin 5 → Tm} :
      HasType Γ (args 0) .WordSlice →
      HasType Γ (args 1) .WordSlice →
      HasType Γ (args 2) .VmState →
      HasType Γ (args 3) .Word64 →
      HasType Γ (args 4) (.IdF 0 .Bool (Tm.w64Eq (args 3) (.W64Lit 0)) .BFalse) →
      AxArgsOk Γ 0 .OP_AX_SILVM_EXEC_STEP args
  | vmStateEta {Γ : Ctx} {args : Fin 1 → Tm} :
      HasType Γ (args 0) .VmState →
      AxArgsOk Γ 0 .OP_AX_VM_STATE_ETA args
  | w64Ext {Γ : Ctx} {args : Fin 3 → Tm} :
      HasType Γ (args 0) .Word64 →
      HasType Γ (args 1) .Word64 →
      HasType Γ (args 2) (Tm.w64ExtHypTy (args 0) (args 1)) →
      AxArgsOk Γ 0 .OP_AX_W64_EXT args
  | sliceLenSet {Γ : Ctx} {args : Fin 3 → Tm} :
      HasType Γ (args 0) .WordSlice →
      HasType Γ (args 1) .Word64 →
      HasType Γ (args 2) .Word64 →
      AxArgsOk Γ 0 .OP_AX_SLICE_LEN_SET args
  | sliceGetSetEq {Γ : Ctx} {args : Fin 4 → Tm} :
      HasType Γ (args 0) .WordSlice →
      HasType Γ (args 1) .Word64 →
      HasType Γ (args 2) .Word64 →
      HasType Γ (args 3) (.IdF 0 .Bool (Tm.w64Lt (args 1) (.SliceLen (args 0))) .BTrue) →
      AxArgsOk Γ 0 .OP_AX_SLICE_GET_SET_EQ args
  | sliceGetSetNe {Γ : Ctx} {args : Fin 5 → Tm} :
      HasType Γ (args 0) .WordSlice →
      HasType Γ (args 1) .Word64 →
      HasType Γ (args 2) .Word64 →
      HasType Γ (args 3) .Word64 →
      HasType Γ (args 4) (.IdF 0 .Bool (Tm.w64Eq (args 1) (args 2)) .BFalse) →
      AxArgsOk Γ 0 .OP_AX_SLICE_GET_SET_NE args
  | sliceGetOob {Γ : Ctx} {args : Fin 3 → Tm} :
      HasType Γ (args 0) .WordSlice →
      HasType Γ (args 1) .Word64 →
      HasType Γ (args 2) (.IdF 0 .Bool (Tm.w64Lt (args 1) (.SliceLen (args 0))) .BFalse) →
      AxArgsOk Γ 0 .OP_AX_SLICE_GET_OOB args
  | sliceSetOob {Γ : Ctx} {args : Fin 4 → Tm} :
      HasType Γ (args 0) .WordSlice →
      HasType Γ (args 1) .Word64 →
      HasType Γ (args 2) .Word64 →
      HasType Γ (args 3) (.IdF 0 .Bool (Tm.w64Lt (args 1) (.SliceLen (args 0))) .BFalse) →
      AxArgsOk Γ 0 .OP_AX_SLICE_SET_OOB args
  | sliceLenZero {Γ : Ctx} {args : Fin 1 → Tm} :
      HasType Γ (args 0) .Word64 →
      AxArgsOk Γ 0 .OP_AX_SLICE_LEN_ZERO args
  | sliceGetZero {Γ : Ctx} {args : Fin 2 → Tm} :
      HasType Γ (args 0) .Word64 →
      HasType Γ (args 1) .Word64 →
      AxArgsOk Γ 0 .OP_AX_SLICE_GET_ZERO args
  | w64AndBit {Γ : Ctx} {args : Fin 3 → Tm} :
      HasType Γ (args 0) .Word64 → HasType Γ (args 1) .Word64 → HasType Γ (args 2) .Word64 →
      AxArgsOk Γ 0 .OP_AX_W64_AND_BIT args
  | w64OrBit {Γ : Ctx} {args : Fin 3 → Tm} :
      HasType Γ (args 0) .Word64 → HasType Γ (args 1) .Word64 → HasType Γ (args 2) .Word64 →
      AxArgsOk Γ 0 .OP_AX_W64_OR_BIT args
  | w64XorBit {Γ : Ctx} {args : Fin 3 → Tm} :
      HasType Γ (args 0) .Word64 → HasType Γ (args 1) .Word64 → HasType Γ (args 2) .Word64 →
      AxArgsOk Γ 0 .OP_AX_W64_XOR_BIT args
  | w64ShlBit {Γ : Ctx} {args : Fin 3 → Tm} :
      HasType Γ (args 0) .Word64 → HasType Γ (args 1) .Word64 → HasType Γ (args 2) .Word64 →
      AxArgsOk Γ 0 .OP_AX_W64_SHL_BIT args
  | w64ShrBit {Γ : Ctx} {args : Fin 3 → Tm} :
      HasType Γ (args 0) .Word64 → HasType Γ (args 1) .Word64 → HasType Γ (args 2) .Word64 →
      AxArgsOk Γ 0 .OP_AX_W64_SHR_BIT args
  | w64CmovSpec {Γ : Ctx} {args : Fin 3 → Tm} :
      HasType Γ (args 0) .Word64 → HasType Γ (args 1) .Word64 → HasType Γ (args 2) .Word64 →
      AxArgsOk Γ 0 .OP_AX_W64_CMOV_SPEC args
  | w64EqRefl {Γ : Ctx} {args : Fin 1 → Tm} :
      HasType Γ (args 0) .Word64 →
      AxArgsOk Γ 0 .OP_AX_W64_EQ_REFL args
  | w64EqSound {Γ : Ctx} {args : Fin 3 → Tm} :
      HasType Γ (args 0) .Word64 →
      HasType Γ (args 1) .Word64 →
      HasType Γ (args 2) (.IdF 0 .Bool (Tm.w64Eq (args 0) (args 1)) .BTrue) →
      AxArgsOk Γ 0 .OP_AX_W64_EQ_SOUND args
  | w64LtSpec {Γ : Ctx} {args : Fin 2 → Tm} :
      HasType Γ (args 0) .Word64 → HasType Γ (args 1) .Word64 →
      AxArgsOk Γ 0 .OP_AX_W64_LT_SPEC args
  | w64ClzSpec {Γ : Ctx} {args : Fin 1 → Tm} :
      HasType Γ (args 0) .Word64 →
      AxArgsOk Γ 0 .OP_AX_W64_CLZ_SPEC args
  | w64AddLoSpec {Γ : Ctx} {args : Fin 3 → Tm} :
      HasType Γ (args 0) .Word64 → HasType Γ (args 1) .Word64 → HasType Γ (args 2) .Word64 →
      AxArgsOk Γ 0 .OP_AX_W64_ADD_LO_SPEC args
  | w64AddCoutSpec {Γ : Ctx} {args : Fin 3 → Tm} :
      HasType Γ (args 0) .Word64 → HasType Γ (args 1) .Word64 → HasType Γ (args 2) .Word64 →
      AxArgsOk Γ 0 .OP_AX_W64_ADD_COUT_SPEC args
  | w64SubLoSpec {Γ : Ctx} {args : Fin 3 → Tm} :
      HasType Γ (args 0) .Word64 → HasType Γ (args 1) .Word64 → HasType Γ (args 2) .Word64 →
      AxArgsOk Γ 0 .OP_AX_W64_SUB_LO_SPEC args
  | w64SubBoutSpec {Γ : Ctx} {args : Fin 3 → Tm} :
      HasType Γ (args 0) .Word64 → HasType Γ (args 1) .Word64 → HasType Γ (args 2) .Word64 →
      AxArgsOk Γ 0 .OP_AX_W64_SUB_BOUT_SPEC args
  | w64MulLoSpec {Γ : Ctx} {args : Fin 2 → Tm} :
      HasType Γ (args 0) .Word64 → HasType Γ (args 1) .Word64 →
      AxArgsOk Γ 0 .OP_AX_W64_MUL_LO_SPEC args
  | w64MulHiSpec {Γ : Ctx} {args : Fin 2 → Tm} :
      HasType Γ (args 0) .Word64 → HasType Γ (args 1) .Word64 →
      AxArgsOk Γ 0 .OP_AX_W64_MUL_HI_SPEC args
  | w64ClmulLoSpec {Γ : Ctx} {args : Fin 2 → Tm} :
      HasType Γ (args 0) .Word64 → HasType Γ (args 1) .Word64 →
      AxArgsOk Γ 0 .OP_AX_W64_CLMUL_LO_SPEC args
  | w64ClmulHiSpec {Γ : Ctx} {args : Fin 2 → Tm} :
      HasType Γ (args 0) .Word64 → HasType Γ (args 1) .Word64 →
      AxArgsOk Γ 0 .OP_AX_W64_CLMUL_HI_SPEC args

/-- Inductive typing judgment derivations `Γ ⊢ t : A` for `2LTT-SILICON-A` (`MAX_UNIV = 3`). -/
inductive HasType : Ctx → Tm → Tm → Type where
  -- Core rules (`R-VAR`, `R-SORT`, `R-LE`, `R-CONV`)
  | var {Γ : Ctx} {k : Nat} {A : Tm} :
      CtxOk Γ → CtxGet Γ k A → HasType Γ (.Var k) A
  | sort {Γ : Ctx} {s : Stage} {u : Nat} :
      CtxOk Γ → u < MAX_UNIV → HasType Γ (.Sort s u) (.Sort s (u + 1))
  | subSort {Γ : Ctx} {t : Tm} {s1 s2 : Stage} {u v : Nat} :
      HasType Γ t (.Sort s1 u) → SubSort (s1, u) (s2, v) → HasType Γ t (.Sort s2 v)
  | conv {Γ : Ctx} {t A B : Tm} {s : Stage} {u : Nat} :
      u ≤ MAX_UNIV →
      HasType Γ t A → HasType Γ B (.Sort s u) → Conv Γ (.Sort s u) A B → HasType Γ t B
  -- Dependent functions (`R-PI`, `R-LAM`, `R-APP`)
  | pi {Γ : Ctx} {A B : Tm} {s1 s2 : Stage} {u1 u2 : Nat} :
      u1 ≤ MAX_UNIV → u2 ≤ MAX_UNIV →
      HasType Γ A (.Sort s1 u1) →
      HasType (A :: Γ) B (.Sort s2 u2) →
      HasType Γ (.Pi u1 u2 A B) (.Sort (Stage.join s1 s2) (max u1 u2))
  | lam {Γ : Ctx} {A B b : Tm} {s1 s2 : Stage} {u1 u2 : Nat} :
      u1 ≤ MAX_UNIV → u2 ≤ MAX_UNIV →
      HasType Γ A (.Sort s1 u1) →
      HasType (A :: Γ) B (.Sort s2 u2) →
      HasType (A :: Γ) b B →
      HasType Γ (.Lam u1 u2 A B b) (.Pi u1 u2 A B)
  | app {Γ : Ctx} {A B f a : Tm} {s1 s2 : Stage} {u1 u2 : Nat} :
      u1 ≤ MAX_UNIV → u2 ≤ MAX_UNIV →
      HasType Γ A (.Sort s1 u1) →
      HasType (A :: Γ) B (.Sort s2 u2) →
      HasType Γ f (.Pi u1 u2 A B) →
      HasType Γ a A →
      HasType Γ (.App u1 u2 A B f a) (B.subst0 a)
  -- Dependent pairs (`R-SIGMA`, `R-PAIR`, `R-FST`, `R-SND`)
  | sigma {Γ : Ctx} {A B : Tm} {s1 s2 : Stage} {u1 u2 : Nat} :
      u1 ≤ MAX_UNIV → u2 ≤ MAX_UNIV →
      HasType Γ A (.Sort s1 u1) →
      HasType (A :: Γ) B (.Sort s2 u2) →
      HasType Γ (.Sigma u1 u2 A B) (.Sort (Stage.join s1 s2) (max u1 u2))
  | pair {Γ : Ctx} {A B a b : Tm} {s1 s2 : Stage} {u1 u2 : Nat} :
      u1 ≤ MAX_UNIV → u2 ≤ MAX_UNIV →
      HasType Γ A (.Sort s1 u1) →
      HasType (A :: Γ) B (.Sort s2 u2) →
      HasType Γ a A →
      HasType Γ b (B.subst0 a) →
      HasType Γ (.Pair u1 u2 A B a b) (.Sigma u1 u2 A B)
  | fst {Γ : Ctx} {A B p : Tm} {s1 s2 : Stage} {u1 u2 : Nat} :
      u1 ≤ MAX_UNIV → u2 ≤ MAX_UNIV →
      HasType Γ A (.Sort s1 u1) →
      HasType (A :: Γ) B (.Sort s2 u2) →
      HasType Γ p (.Sigma u1 u2 A B) →
      HasType Γ (.Fst u1 u2 A B p) A
  | snd {Γ : Ctx} {A B p : Tm} {s1 s2 : Stage} {u1 u2 : Nat} :
      u1 ≤ MAX_UNIV → u2 ≤ MAX_UNIV →
      HasType Γ A (.Sort s1 u1) →
      HasType (A :: Γ) B (.Sort s2 u2) →
      HasType Γ p (.Sigma u1 u2 A B) →
      HasType Γ (.Snd u1 u2 A B p) (B.subst0 (.Fst u1 u2 A B p))
  -- Stage-polymorphic universe lift (`R-LIFT`, `R-LIFT-INTRO`, `R-LIFT-LOWER`)
  | lift {Γ : Ctx} {A : Tm} {s : Stage} {u v : Nat} :
      u ≤ MAX_UNIV → v ≤ MAX_UNIV →
      HasType Γ A (.Sort s u) →
      HasType Γ (.Lift u v A) (.Sort s (max u v))
  | liftIntro {Γ : Ctx} {A x : Tm} {s : Stage} {u v : Nat} :
      u ≤ MAX_UNIV → v ≤ MAX_UNIV →
      HasType Γ A (.Sort s u) →
      HasType Γ x A →
      HasType Γ (.LiftIntro u v A x) (.Lift u v A)
  | liftLower {Γ : Ctx} {A e : Tm} {s : Stage} {u v : Nat} :
      u ≤ MAX_UNIV → v ≤ MAX_UNIV →
      HasType Γ A (.Sort s u) →
      HasType Γ e (.Lift u v A) →
      HasType Γ (.LiftLower u v A e) A
  -- Discrete fibrant bases (`Sort F 0`, §5)
  | empty {Γ : Ctx} : CtxOk Γ → HasType Γ .Empty (.Sort .F 0)
  | emptyRec {Γ : Ctx} {P e : Tm} {s : Stage} {w : Nat} :
      w < MAX_UNIV →
      HasType Γ P (Tm.arr 0 (w + 1) .Empty (.Sort s w)) →
      HasType Γ e .Empty →
      HasType Γ (.EmptyRec w P e) (Tm.appArr 0 (w + 1) .Empty (.Sort s w) P e)
  | unit {Γ : Ctx} : CtxOk Γ → HasType Γ .Unit (.Sort .F 0)
  | tt {Γ : Ctx} : CtxOk Γ → HasType Γ .Tt .Unit
  | bool {Γ : Ctx} : CtxOk Γ → HasType Γ .Bool (.Sort .F 0)
  | bfalse {Γ : Ctx} : CtxOk Γ → HasType Γ .BFalse .Bool
  | btrue {Γ : Ctx} : CtxOk Γ → HasType Γ .BTrue .Bool
  | boolRec {Γ : Ctx} {P bf bt b : Tm} {s : Stage} {w : Nat} :
      w < MAX_UNIV →
      HasType Γ P (Tm.arr 0 (w + 1) .Bool (.Sort s w)) →
      HasType Γ bf (Tm.appArr 0 (w + 1) .Bool (.Sort s w) P .BFalse) →
      HasType Γ bt (Tm.appArr 0 (w + 1) .Bool (.Sort s w) P .BTrue) →
      HasType Γ b .Bool →
      HasType Γ (.BoolRec w P bf bt b) (Tm.appArr 0 (w + 1) .Bool (.Sort s w) P b)
  | nat {Γ : Ctx} : CtxOk Γ → HasType Γ .Nat (.Sort .F 0)
  | zero {Γ : Ctx} : CtxOk Γ → HasType Γ .Zero .Nat
  | succ {Γ : Ctx} {n : Tm} : HasType Γ n .Nat → HasType Γ (.Succ n) .Nat
  | natRec {Γ : Ctx} {P z st n : Tm} {s : Stage} {w : Nat} :
      w < MAX_UNIV →
      HasType Γ P (Tm.arr 0 (w + 1) .Nat (.Sort s w)) →
      HasType Γ z (Tm.appArr 0 (w + 1) .Nat (.Sort s w) P .Zero) →
      HasType Γ st (Tm.natStepTy s w P) →
      HasType Γ n .Nat →
      HasType Γ (.NatRec w P z st n) (Tm.appArr 0 (w + 1) .Nat (.Sort s w) P n)
  -- Large-Index Hybrid IW (`R-IW-FORM`, `R-IW-SUP`, `R-IW-REC`, §6)
  -- Note: `W.uI ≤ MAX_UNIV` (up to `3`) while `W.uA, W.uB < MAX_UNIV` (`uW + 1 ≤ MAX_UNIV`, spec §6.2)!
  | iw {Γ : Ctx} {W : IWDesc} {idx : Tm} {sI sA sB : Stage} :
      W.uI ≤ MAX_UNIV → W.uA < MAX_UNIV → W.uB < MAX_UNIV →
      (W.stage = .F → sI = .F ∧ sA = .F ∧ sB = .F) →
      HasType Γ W.I (.Sort sI W.uI) →
      HasType Γ W.A (Tm.arr W.uI (W.uA + 1) W.I (.Sort sA W.uA)) →
      HasType Γ W.k_fin (.Pi W.uI W.uA W.I (Tm.arr W.uA 0 ((W.shift 1 0).appA sA (.Var 0)) .Nat)) →
      HasType Γ W.r_fin (.Pi W.uI (max W.uA W.uI) W.I
                          (Tm.arr W.uA W.uI ((W.shift 1 0).appA sA (.Var 0))
                            (Tm.arr 0 W.uI .Nat (W.I.shift 1 0)))) →
      HasType Γ W.has_inf (.Pi W.uI W.uA W.I (Tm.arr W.uA 0 ((W.shift 1 0).appA sA (.Var 0)) .Bool)) →
      HasType Γ W.B (.Pi W.uI (max W.uA (W.uB + 1)) W.I
                      (Tm.arr W.uA (W.uB + 1) ((W.shift 1 0).appA sA (.Var 0)) (.Sort sB W.uB))) →
      HasType Γ W.r_inf (.Pi W.uI (max W.uA (max W.uB W.uI)) W.I
                          (.Pi W.uA (max W.uB W.uI) ((W.shift 1 0).appA sA (.Var 0))
                            (Tm.arr W.uB W.uI ((W.shift 2 0).appB sA sB (.Var 1) (.Var 0))
                              (W.I.shift 2 0)))) →
      HasType Γ idx W.I →
      HasType Γ (W.apply idx) (.Sort W.stage W.uW)
  | iwIntro {Γ : Ctx} {W : IWDesc} {idx a cf ci : Tm} {sI sA sB : Stage} :
      W.uI ≤ MAX_UNIV → W.uA < MAX_UNIV → W.uB < MAX_UNIV →
      (W.stage = .F → sI = .F ∧ sA = .F ∧ sB = .F) →
      HasType Γ W.I (.Sort sI W.uI) →
      HasType Γ W.A (Tm.arr W.uI (W.uA + 1) W.I (.Sort sA W.uA)) →
      HasType Γ W.k_fin (.Pi W.uI W.uA W.I (Tm.arr W.uA 0 ((W.shift 1 0).appA sA (.Var 0)) .Nat)) →
      HasType Γ W.r_fin (.Pi W.uI (max W.uA W.uI) W.I
                          (Tm.arr W.uA W.uI ((W.shift 1 0).appA sA (.Var 0))
                            (Tm.arr 0 W.uI .Nat (W.I.shift 1 0)))) →
      HasType Γ W.has_inf (.Pi W.uI W.uA W.I (Tm.arr W.uA 0 ((W.shift 1 0).appA sA (.Var 0)) .Bool)) →
      HasType Γ W.B (.Pi W.uI (max W.uA (W.uB + 1)) W.I
                      (Tm.arr W.uA (W.uB + 1) ((W.shift 1 0).appA sA (.Var 0)) (.Sort sB W.uB))) →
      HasType Γ W.r_inf (.Pi W.uI (max W.uA (max W.uB W.uI)) W.I
                          (.Pi W.uA (max W.uB W.uI) ((W.shift 1 0).appA sA (.Var 0))
                            (Tm.arr W.uB W.uI ((W.shift 2 0).appB sA sB (.Var 1) (.Var 0))
                              (W.I.shift 2 0)))) →
      HasType Γ idx W.I →
      HasType Γ a (W.appA sA idx) →
      HasType Γ cf (W.childrenFin sA idx a) →
      HasType Γ ci (W.childrenInf sA sB idx a) →
      HasType Γ (W.intro idx a cf ci) (W.apply idx)
  | iwRec {Γ : Ctx} {W : IWDesc} {idx P step w_tm : Tm} {sI sA sB : Stage} {w : Nat} :
      W.uI ≤ MAX_UNIV → W.uA < MAX_UNIV → W.uB < MAX_UNIV → w < MAX_UNIV →
      (W.stage = .F → sI = .F ∧ sA = .F ∧ sB = .F) →
      HasType Γ W.I (.Sort sI W.uI) →
      HasType Γ W.A (Tm.arr W.uI (W.uA + 1) W.I (.Sort sA W.uA)) →
      HasType Γ W.k_fin (.Pi W.uI W.uA W.I (Tm.arr W.uA 0 ((W.shift 1 0).appA sA (.Var 0)) .Nat)) →
      HasType Γ W.r_fin (.Pi W.uI (max W.uA W.uI) W.I
                          (Tm.arr W.uA W.uI ((W.shift 1 0).appA sA (.Var 0))
                            (Tm.arr 0 W.uI .Nat (W.I.shift 1 0)))) →
      HasType Γ W.has_inf (.Pi W.uI W.uA W.I (Tm.arr W.uA 0 ((W.shift 1 0).appA sA (.Var 0)) .Bool)) →
      HasType Γ W.B (.Pi W.uI (max W.uA (W.uB + 1)) W.I
                      (Tm.arr W.uA (W.uB + 1) ((W.shift 1 0).appA sA (.Var 0)) (.Sort sB W.uB))) →
      HasType Γ W.r_inf (.Pi W.uI (max W.uA (max W.uB W.uI)) W.I
                          (.Pi W.uA (max W.uB W.uI) ((W.shift 1 0).appA sA (.Var 0))
                            (Tm.arr W.uB W.uI ((W.shift 2 0).appB sA sB (.Var 1) (.Var 0))
                              (W.I.shift 2 0)))) →
      HasType Γ idx W.I →
      HasType Γ w_tm (W.apply idx) →
      -- STRICT STAGE LOCK: motive stage MUST equal `W.stage` (`ERR INFER 607`)!
      HasType Γ P (.Pi W.uI (max W.uW (w + 1)) W.I
                    (Tm.arr W.uW (w + 1) ((W.shift 1 0).apply (.Var 0)) (.Sort W.stage w))) →
      HasType Γ step (W.recStepTy sA sB P w) →
      HasType Γ (W.recTm w idx P step w_tm) (W.appP w P idx w_tm)
  -- Stratified equality: Fibrant `IdF` (`R-IDF-*`, §7.1)
  | idf {Γ : Ctx} {A a b : Tm} {u : Nat} :
      u ≤ MAX_UNIV →
      HasType Γ A (.Sort .F u) →
      HasType Γ a A →
      HasType Γ b A →
      HasType Γ (.IdF u A a b) (.Sort .F u)
  | reflF {Γ : Ctx} {A a : Tm} {u : Nat} :
      u ≤ MAX_UNIV →
      HasType Γ A (.Sort .F u) →
      HasType Γ a A →
      HasType Γ (.ReflF u A a) (.IdF u A a a)
  | jf {Γ : Ctx} {A a P d y p : Tm} {u w : Nat} :
      u ≤ MAX_UNIV → w < MAX_UNIV →
      HasType Γ A (.Sort .F u) →
      HasType Γ a A →
      -- STRICT `F` motive (`ERR INFER 607` on `Sort S w`)!
      HasType Γ P (.Pi u (max u (w + 1)) A
                    (Tm.arr u (w + 1) (.IdF u (A.shift 1 0) (a.shift 1 0) (.Var 0)) (.Sort .F w))) →
      HasType Γ d (Tm.appArr u (w + 1) (.IdF u A a a) (.Sort .F w)
                    (.App u (max u (w + 1)) A
                      (Tm.arr u (w + 1) (.IdF u (A.shift 1 0) (a.shift 1 0) (.Var 0)) (.Sort .F w)) P a)
                    (.ReflF u A a)) →
      HasType Γ y A →
      HasType Γ p (.IdF u A a y) →
      HasType Γ (.Jf u w A a P d y p)
        (Tm.appArr u (w + 1) (.IdF u A a y) (.Sort .F w)
          (.App u (max u (w + 1)) A
            (Tm.arr u (w + 1) (.IdF u (A.shift 1 0) (a.shift 1 0) (.Var 0)) (.Sort .F w)) P y)
          p)
  -- Stratified equality: Strict `EqS` + `Js` + `Ks` (`R-EQS-*`, §7.2)
  | eqs {Γ : Ctx} {A a b : Tm} {s : Stage} {u : Nat} :
      u ≤ MAX_UNIV →
      HasType Γ A (.Sort s u) →
      HasType Γ a A →
      HasType Γ b A →
      HasType Γ (.EqS u A a b) (.Sort .S u)
  | reflS {Γ : Ctx} {A a : Tm} {s : Stage} {u : Nat} :
      u ≤ MAX_UNIV →
      HasType Γ A (.Sort s u) →
      HasType Γ a A →
      HasType Γ (.ReflS u A a) (.EqS u A a a)
  | js {Γ : Ctx} {A a P d y p : Tm} {s : Stage} {u w : Nat} :
      u ≤ MAX_UNIV → w < MAX_UNIV →
      HasType Γ A (.Sort s u) →
      HasType Γ a A →
      -- STRICT `S` motive (`ERR INFER 607` on `Sort F w`)!
      HasType Γ P (.Pi u (max u (w + 1)) A
                    (Tm.arr u (w + 1) (.EqS u (A.shift 1 0) (a.shift 1 0) (.Var 0)) (.Sort .S w))) →
      HasType Γ d (Tm.appArr u (w + 1) (.EqS u A a a) (.Sort .S w)
                    (.App u (max u (w + 1)) A
                      (Tm.arr u (w + 1) (.EqS u (A.shift 1 0) (a.shift 1 0) (.Var 0)) (.Sort .S w)) P a)
                    (.ReflS u A a)) →
      HasType Γ y A →
      HasType Γ p (.EqS u A a y) →
      HasType Γ (.Js u w A a P d y p)
        (Tm.appArr u (w + 1) (.EqS u A a y) (.Sort .S w)
          (.App u (max u (w + 1)) A
            (Tm.arr u (w + 1) (.EqS u (A.shift 1 0) (a.shift 1 0) (.Var 0)) (.Sort .S w)) P y)
          p)
  | ks {Γ : Ctx} {A a P d e : Tm} {s : Stage} {u w : Nat} :
      u ≤ MAX_UNIV → w < MAX_UNIV →
      HasType Γ A (.Sort s u) →
      HasType Γ a A →
      -- STRICT `S` motive (`ERR INFER 607` on `Sort F w`)!
      HasType Γ P (Tm.arr u (w + 1) (.EqS u A a a) (.Sort .S w)) →
      HasType Γ d (Tm.appArr u (w + 1) (.EqS u A a a) (.Sort .S w) P (.ReflS u A a)) →
      HasType Γ e (.EqS u A a a) →
      HasType Γ (.Ks u w A a P d e) (Tm.appArr u (w + 1) (.EqS u A a a) (.Sort .S w) P e)
  -- Primitive `SilVM-0` silicon layer (§8.1–§8.4)
  | word64 {Γ : Ctx} : CtxOk Γ → HasType Γ .Word64 (.Sort .F 0)
  | w64Lit {Γ : Ctx} {v : BitVec 64} : CtxOk Γ → HasType Γ (.W64Lit v) .Word64
  | wordSlice {Γ : Ctx} : CtxOk Γ → HasType Γ .WordSlice (.Sort .F 0)
  | wordSliceLit {Γ : Ctx} {ws : List (BitVec 64)} :
      CtxOk Γ → ws.length ≤ SLICE_CAP → HasType Γ (.WordSliceLit ws) .WordSlice
  | vmState {Γ : Ctx} : CtxOk Γ → HasType Γ .VmState (.Sort .F 0)
  | mkVmState {Γ : Ctx} {pc st mem : Tm} {regs : Fin 16 → Tm} :
      HasType Γ pc .Word64 →
      HasType Γ st .Word64 →
      (∀ k : Fin 16, HasType Γ (regs k) .Word64) →
      HasType Γ mem .WordSlice →
      HasType Γ (.MkVmState pc st regs mem) .VmState
  | vmPc {Γ : Ctx} {s : Tm} : HasType Γ s .VmState → HasType Γ (.VmPc s) .Word64
  | vmStatus {Γ : Ctx} {s : Tm} : HasType Γ s .VmState → HasType Γ (.VmStatus s) .Word64
  | vmReg {Γ : Ctx} {k : Fin 16} {s : Tm} : HasType Γ s .VmState → HasType Γ (.VmReg k s) .Word64
  | vmMem {Γ : Ctx} {s : Tm} : HasType Γ s .VmState → HasType Γ (.VmMem s) .WordSlice
  | w64Alu1 {Γ : Ctx} {op : AluOp1} {a : Tm} :
      HasType Γ a .Word64 → HasType Γ (.W64Alu1 op a) .Word64
  | w64Alu2 {Γ : Ctx} {op : AluOp2} {a b : Tm} :
      HasType Γ a .Word64 → HasType Γ b .Word64 →
      HasType Γ (.W64Alu2 op a b) (if op.returnsBool then .Bool else .Word64)
  | w64Alu3 {Γ : Ctx} {op : AluOp3} {a b c : Tm} :
      HasType Γ a .Word64 → HasType Γ b .Word64 → HasType Γ c .Word64 →
      HasType Γ (.W64Alu3 op a b c) .Word64
  | w64BinRec {Γ : Ctx} {P base step g : Tm} {s : Stage} {w : Nat} :
      w < MAX_UNIV →
      HasType Γ P (Tm.arr 0 (w + 1) .Word64 (.Sort s w)) →
      HasType Γ base (Tm.appArr 0 (w + 1) .Word64 (.Sort s w) P (.W64Lit 0)) →
      HasType Γ step (Tm.w64BinStepTy s w P) →
      HasType Γ g .Word64 →
      HasType Γ (.W64BinRec w P base step g) (Tm.appArr 0 (w + 1) .Word64 (.Sort s w) P g)
  | sliceLen {Γ : Ctx} {s : Tm} : HasType Γ s .WordSlice → HasType Γ (.SliceLen s) .Word64
  | sliceGet {Γ : Ctx} {s i : Tm} :
      HasType Γ s .WordSlice → HasType Γ i .Word64 → HasType Γ (.SliceGet s i) .Word64
  | sliceSet {Γ : Ctx} {s i v : Tm} :
      HasType Γ s .WordSlice → HasType Γ i .Word64 → HasType Γ v .Word64 →
      HasType Γ (.SliceSet s i v) .WordSlice
  | sliceZero {Γ : Ctx} {n : Tm} : HasType Γ n .Word64 → HasType Γ (.SliceZero n) .WordSlice
  | silvmStep {Γ : Ctx} {prog inp st : Tm} :
      HasType Γ prog .WordSlice → HasType Γ inp .WordSlice → HasType Γ st .VmState →
      HasType Γ (.SilVMStep prog inp st) .VmState
  | silvmExec {Γ : Ctx} {prog inp st gas : Tm} :
      HasType Γ prog .WordSlice → HasType Γ inp .WordSlice →
      HasType Γ st .VmState → HasType Γ gas .Word64 →
      HasType Γ (.SilVMExec prog inp st gas) .VmState
  -- All 30 primitive silicon axioms `0x53`–`0x70` (`axiom_mask = 0x0000`, §8.5)
  | ax {Γ : Ctx} {w : Nat} {op : AxOp} {args : Fin op.arity → Tm} :
      AxArgsOk Γ w op args →
      HasType Γ (.Ax w op args) (Tm.axResultTy w op args)

/-- Type-directed definitional conversion derivations `Γ ⊢ t1 ≡ t2 : A` (`spec/2LTT-SILICON-A.md` §9).
    NEVER equates `Sort F u` with `Sort S u`; NEVER folds `OP_AX_*` to `ReflF`/`ReflS`. -/
inductive Conv : Ctx → Tm → Tm → Tm → Type where
  -- Equivalence relation + type conversion
  | refl {Γ : Ctx} {A t : Tm} :
      HasType Γ t A → Conv Γ A t t
  | symm {Γ : Ctx} {A t1 t2 : Tm} :
      Conv Γ A t1 t2 → Conv Γ A t2 t1
  | trans {Γ : Ctx} {A t1 t2 t3 : Tm} :
      Conv Γ A t1 t2 → Conv Γ A t2 t3 → Conv Γ A t1 t3
  | convTy {Γ : Ctx} {A B t1 t2 : Tm} {s : Stage} {u : Nat} :
      u ≤ MAX_UNIV →
      Conv Γ A t1 t2 → HasType Γ B (.Sort s u) → Conv Γ (.Sort s u) A B → Conv Γ B t1 t2
  -- Type-directed eta rules (`R-CONV-UNIT`, `R-CONV-PI`, `R-CONV-SIGMA`, `R-CONV-LIFT`)
  | etaUnit {Γ : Ctx} {t1 t2 : Tm} :
      HasType Γ t1 .Unit → HasType Γ t2 .Unit → Conv Γ .Unit t1 t2
  | etaPi {Γ : Ctx} {A B t1 t2 : Tm} {s1 s2 : Stage} {u1 u2 : Nat} :
      u1 ≤ MAX_UNIV → u2 ≤ MAX_UNIV →
      HasType Γ A (.Sort s1 u1) → HasType (A :: Γ) B (.Sort s2 u2) →
      HasType Γ t1 (.Pi u1 u2 A B) → HasType Γ t2 (.Pi u1 u2 A B) →
      Conv (A :: Γ) B
        (.App u1 u2 (A.shift 1 0) (B.shift 1 1) (t1.shift 1 0) (.Var 0))
        (.App u1 u2 (A.shift 1 0) (B.shift 1 1) (t2.shift 1 0) (.Var 0)) →
      Conv Γ (.Pi u1 u2 A B) t1 t2
  | etaSigma {Γ : Ctx} {A B t1 t2 : Tm} {s1 s2 : Stage} {u1 u2 : Nat} :
      u1 ≤ MAX_UNIV → u2 ≤ MAX_UNIV →
      HasType Γ A (.Sort s1 u1) → HasType (A :: Γ) B (.Sort s2 u2) →
      HasType Γ t1 (.Sigma u1 u2 A B) → HasType Γ t2 (.Sigma u1 u2 A B) →
      Conv Γ A (.Fst u1 u2 A B t1) (.Fst u1 u2 A B t2) →
      Conv Γ (B.subst0 (.Fst u1 u2 A B t1)) (.Snd u1 u2 A B t1) (.Snd u1 u2 A B t2) →
      Conv Γ (.Sigma u1 u2 A B) t1 t2
  | etaLift {Γ : Ctx} {u v : Nat} {A t1 t2 : Tm} {s : Stage} :
      u ≤ MAX_UNIV → v ≤ MAX_UNIV →
      HasType Γ A (.Sort s u) →
      HasType Γ t1 (.Lift u v A) → HasType Γ t2 (.Lift u v A) →
      Conv Γ A (.LiftLower u v A t1) (.LiftLower u v A t2) →
      Conv Γ (.Lift u v A) t1 t2
  -- Proof-irrelevant canonical `ReflF`/`ReflS` conversion (`R-CONV-EQ`)
  | reflF {Γ : Ctx} {A a b A1 a1 A2 a2 : Tm} {u u1 u2 : Nat} :
      HasType Γ (.ReflF u1 A1 a1) (.IdF u A a b) →
      HasType Γ (.ReflF u2 A2 a2) (.IdF u A a b) →
      Conv Γ (.IdF u A a b) (.ReflF u1 A1 a1) (.ReflF u2 A2 a2)
  | reflS {Γ : Ctx} {A a b A1 a1 A2 a2 : Tm} {u u1 u2 : Nat} :
      HasType Γ (.ReflS u1 A1 a1) (.EqS u A a b) →
      HasType Γ (.ReflS u2 A2 a2) (.EqS u A a b) →
      Conv Γ (.EqS u A a b) (.ReflS u1 A1 a1) (.ReflS u2 A2 a2)
  -- Beta-reductions (core + bases + equality + IW + silicon)
  | betaApp {Γ : Ctx} {A B b a : Tm} {s1 s2 : Stage} {u1 u2 : Nat} :
      u1 ≤ MAX_UNIV → u2 ≤ MAX_UNIV →
      HasType Γ A (.Sort s1 u1) → HasType (A :: Γ) B (.Sort s2 u2) →
      HasType (A :: Γ) b B → HasType Γ a A →
      Conv Γ (B.subst0 a) (.App u1 u2 A B (.Lam u1 u2 A B b) a) (b.subst0 a)
  | betaFst {Γ : Ctx} {A B a b : Tm} {s1 s2 : Stage} {u1 u2 : Nat} :
      u1 ≤ MAX_UNIV → u2 ≤ MAX_UNIV →
      HasType Γ A (.Sort s1 u1) → HasType (A :: Γ) B (.Sort s2 u2) →
      HasType Γ a A → HasType Γ b (B.subst0 a) →
      Conv Γ A (.Fst u1 u2 A B (.Pair u1 u2 A B a b)) a
  | betaSnd {Γ : Ctx} {A B a b : Tm} {s1 s2 : Stage} {u1 u2 : Nat} :
      u1 ≤ MAX_UNIV → u2 ≤ MAX_UNIV →
      HasType Γ A (.Sort s1 u1) → HasType (A :: Γ) B (.Sort s2 u2) →
      HasType Γ a A → HasType Γ b (B.subst0 a) →
      Conv Γ (B.subst0 a) (.Snd u1 u2 A B (.Pair u1 u2 A B a b)) b
  | betaLift {Γ : Ctx} {u v : Nat} {A x : Tm} {s : Stage} :
      u ≤ MAX_UNIV → v ≤ MAX_UNIV →
      HasType Γ A (.Sort s u) → HasType Γ x A →
      Conv Γ A (.LiftLower u v A (.LiftIntro u v A x)) x
  | betaBoolFalse {Γ : Ctx} {P bf bt : Tm} {s : Stage} {w : Nat} :
      w < MAX_UNIV →
      HasType Γ P (Tm.arr 0 (w + 1) .Bool (.Sort s w)) →
      HasType Γ bf (Tm.appArr 0 (w + 1) .Bool (.Sort s w) P .BFalse) →
      HasType Γ bt (Tm.appArr 0 (w + 1) .Bool (.Sort s w) P .BTrue) →
      Conv Γ (Tm.appArr 0 (w + 1) .Bool (.Sort s w) P .BFalse) (.BoolRec w P bf bt .BFalse) bf
  | betaBoolTrue {Γ : Ctx} {P bf bt : Tm} {s : Stage} {w : Nat} :
      w < MAX_UNIV →
      HasType Γ P (Tm.arr 0 (w + 1) .Bool (.Sort s w)) →
      HasType Γ bf (Tm.appArr 0 (w + 1) .Bool (.Sort s w) P .BFalse) →
      HasType Γ bt (Tm.appArr 0 (w + 1) .Bool (.Sort s w) P .BTrue) →
      Conv Γ (Tm.appArr 0 (w + 1) .Bool (.Sort s w) P .BTrue) (.BoolRec w P bf bt .BTrue) bt
  | betaNatZero {Γ : Ctx} {P z st : Tm} {s : Stage} {w : Nat} :
      w < MAX_UNIV →
      HasType Γ P (Tm.arr 0 (w + 1) .Nat (.Sort s w)) →
      HasType Γ z (Tm.appArr 0 (w + 1) .Nat (.Sort s w) P .Zero) →
      HasType Γ st (Tm.natStepTy s w P) →
      Conv Γ (Tm.appArr 0 (w + 1) .Nat (.Sort s w) P .Zero) (.NatRec w P z st .Zero) z
  | betaNatSucc {Γ : Ctx} {P z st k : Tm} {s : Stage} {w : Nat} :
      w < MAX_UNIV →
      HasType Γ P (Tm.arr 0 (w + 1) .Nat (.Sort s w)) →
      HasType Γ z (Tm.appArr 0 (w + 1) .Nat (.Sort s w) P .Zero) →
      HasType Γ st (Tm.natStepTy s w P) →
      HasType Γ k .Nat →
      Conv Γ (Tm.appArr 0 (w + 1) .Nat (.Sort s w) P (.Succ k))
        (.NatRec w P z st (.Succ k))
        (let pK := Tm.appArr 0 (w + 1) .Nat (.Sort s w) P k
         let pSK := Tm.appArr 0 (w + 1) .Nat (.Sort s w) P (.Succ k)
         let stK := .App 0 w .Nat
           (Tm.arr w w (Tm.appArr 0 (w + 1) .Nat (.Sort s w) (P.shift 1 0) (.Var 0))
                       (Tm.appArr 0 (w + 1) .Nat (.Sort s w) (P.shift 1 0) (.Succ (.Var 0)))) st k
         Tm.appArr w w pK pSK stK (.NatRec w P z st k))
  | betaJf {Γ : Ctx} {A a P d : Tm} {u w : Nat} :
      u ≤ MAX_UNIV → w < MAX_UNIV →
      HasType Γ A (.Sort .F u) → HasType Γ a A →
      HasType Γ P (.Pi u (max u (w + 1)) A
                    (Tm.arr u (w + 1) (.IdF u (A.shift 1 0) (a.shift 1 0) (.Var 0)) (.Sort .F w))) →
      HasType Γ d (Tm.appArr u (w + 1) (.IdF u A a a) (.Sort .F w)
                    (.App u (max u (w + 1)) A
                      (Tm.arr u (w + 1) (.IdF u (A.shift 1 0) (a.shift 1 0) (.Var 0)) (.Sort .F w)) P a)
                    (.ReflF u A a)) →
      Conv Γ (Tm.appArr u (w + 1) (.IdF u A a a) (.Sort .F w)
               (.App u (max u (w + 1)) A
                 (Tm.arr u (w + 1) (.IdF u (A.shift 1 0) (a.shift 1 0) (.Var 0)) (.Sort .F w)) P a)
               (.ReflF u A a))
        (.Jf u w A a P d a (.ReflF u A a)) d
  | betaJs {Γ : Ctx} {A a P d : Tm} {s : Stage} {u w : Nat} :
      u ≤ MAX_UNIV → w < MAX_UNIV →
      HasType Γ A (.Sort s u) → HasType Γ a A →
      HasType Γ P (.Pi u (max u (w + 1)) A
                    (Tm.arr u (w + 1) (.EqS u (A.shift 1 0) (a.shift 1 0) (.Var 0)) (.Sort .S w))) →
      HasType Γ d (Tm.appArr u (w + 1) (.EqS u A a a) (.Sort .S w)
                    (.App u (max u (w + 1)) A
                      (Tm.arr u (w + 1) (.EqS u (A.shift 1 0) (a.shift 1 0) (.Var 0)) (.Sort .S w)) P a)
                    (.ReflS u A a)) →
      Conv Γ (Tm.appArr u (w + 1) (.EqS u A a a) (.Sort .S w)
               (.App u (max u (w + 1)) A
                 (Tm.arr u (w + 1) (.EqS u (A.shift 1 0) (a.shift 1 0) (.Var 0)) (.Sort .S w)) P a)
               (.ReflS u A a))
        (.Js u w A a P d a (.ReflS u A a)) d
  | betaKs {Γ : Ctx} {A a P d : Tm} {s : Stage} {u w : Nat} :
      u ≤ MAX_UNIV → w < MAX_UNIV →
      HasType Γ A (.Sort s u) → HasType Γ a A →
      HasType Γ P (Tm.arr u (w + 1) (.EqS u A a a) (.Sort .S w)) →
      HasType Γ d (Tm.appArr u (w + 1) (.EqS u A a a) (.Sort .S w) P (.ReflS u A a)) →
      Conv Γ (Tm.appArr u (w + 1) (.EqS u A a a) (.Sort .S w) P (.ReflS u A a))
        (.Ks u w A a P d (.ReflS u A a)) d
  | betaIWRec {Γ : Ctx} {W : IWDesc} {idx a cf ci P step : Tm} {sI sA sB : Stage}
      {w kFin : Nat} {hInf : Bool} :
      W.uI ≤ MAX_UNIV → W.uA < MAX_UNIV → W.uB < MAX_UNIV → w < MAX_UNIV →
      (W.stage = .F → sI = .F ∧ sA = .F ∧ sB = .F) →
      HasType Γ W.I (.Sort sI W.uI) →
      HasType Γ W.A (Tm.arr W.uI (W.uA + 1) W.I (.Sort sA W.uA)) →
      HasType Γ W.k_fin (.Pi W.uI W.uA W.I (Tm.arr W.uA 0 ((W.shift 1 0).appA sA (.Var 0)) .Nat)) →
      HasType Γ W.r_fin (.Pi W.uI (max W.uA W.uI) W.I
                          (Tm.arr W.uA W.uI ((W.shift 1 0).appA sA (.Var 0))
                            (Tm.arr 0 W.uI .Nat (W.I.shift 1 0)))) →
      HasType Γ W.has_inf (.Pi W.uI W.uA W.I (Tm.arr W.uA 0 ((W.shift 1 0).appA sA (.Var 0)) .Bool)) →
      HasType Γ W.B (.Pi W.uI (max W.uA (W.uB + 1)) W.I
                      (Tm.arr W.uA (W.uB + 1) ((W.shift 1 0).appA sA (.Var 0)) (.Sort sB W.uB))) →
      HasType Γ W.r_inf (.Pi W.uI (max W.uA (max W.uB W.uI)) W.I
                          (.Pi W.uA (max W.uB W.uI) ((W.shift 1 0).appA sA (.Var 0))
                            (Tm.arr W.uB W.uI ((W.shift 2 0).appB sA sB (.Var 1) (.Var 0))
                              (W.I.shift 2 0)))) →
      HasType Γ idx W.I →
      HasType Γ a (W.appA sA idx) →
      HasType Γ cf (W.childrenFin sA idx a) →
      HasType Γ ci (W.childrenInf sA sB idx a) →
      HasType Γ P (.Pi W.uI (max W.uW (w + 1)) W.I
                    (Tm.arr W.uW (w + 1) ((W.shift 1 0).apply (.Var 0)) (.Sort W.stage w))) →
      HasType Γ step (W.recStepTy sA sB P w) →
      Conv Γ .Nat (W.appKFin sA idx a) (Tm.natOfNat kFin) →
      Conv Γ .Bool (W.appHasInf sA idx a) (if hInf then .BTrue else .BFalse) →
      Conv Γ (W.appP w P idx (W.intro idx a cf ci))
        (W.recTm w idx P step (W.intro idx a cf ci))
        (W.appStep sA sB P w step idx a cf ci
          (W.iwMapFin P w step (W.appRFinFn sA idx a) kFin cf)
          (W.iwMapInf sA sB P w step idx a hInf ci))
  | betaW64BinZero {Γ : Ctx} {P base step : Tm} {s : Stage} {w : Nat} :
      w < MAX_UNIV →
      HasType Γ P (Tm.arr 0 (w + 1) .Word64 (.Sort s w)) →
      HasType Γ base (Tm.appArr 0 (w + 1) .Word64 (.Sort s w) P (.W64Lit 0)) →
      HasType Γ step (Tm.w64BinStepTy s w P) →
      Conv Γ (Tm.appArr 0 (w + 1) .Word64 (.Sort s w) P (.W64Lit 0))
        (.W64BinRec w P base step (.W64Lit 0)) base
  | betaW64BinPos {Γ : Ctx} {P base step : Tm} {g : BitVec 64} {s : Stage} {w : Nat} :
      w < MAX_UNIV → g ≠ 0 →
      HasType Γ P (Tm.arr 0 (w + 1) .Word64 (.Sort s w)) →
      HasType Γ base (Tm.appArr 0 (w + 1) .Word64 (.Sort s w) P (.W64Lit 0)) →
      HasType Γ step (Tm.w64BinStepTy s w P) →
      Conv Γ (Tm.appArr 0 (w + 1) .Word64 (.Sort s w) P (.W64Lit g))
        (.W64BinRec w P base step (.W64Lit g))
        (let pG := Tm.appArr 0 (w + 1) .Word64 (.Sort s w) P (.W64Lit g)
         let pH := Tm.appArr 0 (w + 1) .Word64 (.Sort s w) P (.W64Lit (Silicon.w64_shr g 1))
         let s1 := .App 0 w .Word64
           (Tm.arr 0 w (.IdF 0 .Bool (Tm.w64Eq (.Var 0) (.W64Lit 0)) .BFalse)
             (Tm.arr w w (Tm.appArr 0 (w + 1) .Word64 (.Sort s w) (P.shift 1 0) (Tm.w64Shr (.Var 0) (.W64Lit 1)))
                         (Tm.appArr 0 (w + 1) .Word64 (.Sort s w) (P.shift 1 0) (.Var 0))))
           step (.W64Lit g)
         let s2 := Tm.appArr 0 w (.IdF 0 .Bool (Tm.w64Eq (.W64Lit g) (.W64Lit 0)) .BFalse)
           (Tm.arr w w pH pG) s1 (.ReflF 0 .Bool .BFalse)
         Tm.appArr w w pH pG s2 (.W64BinRec w P base step (.W64Lit (Silicon.w64_shr g 1))))
  | betaVmPc {Γ : Ctx} {pc st mem : Tm} {regs : Fin 16 → Tm} :
      HasType Γ (.MkVmState pc st regs mem) .VmState →
      Conv Γ .Word64 (.VmPc (.MkVmState pc st regs mem)) pc
  | betaVmStatus {Γ : Ctx} {pc st mem : Tm} {regs : Fin 16 → Tm} :
      HasType Γ (.MkVmState pc st regs mem) .VmState →
      Conv Γ .Word64 (.VmStatus (.MkVmState pc st regs mem)) st
  | betaVmReg {Γ : Ctx} {k : Fin 16} {pc st mem : Tm} {regs : Fin 16 → Tm} :
      HasType Γ (.MkVmState pc st regs mem) .VmState →
      Conv Γ .Word64 (.VmReg k (.MkVmState pc st regs mem)) (regs k)
  | betaVmMem {Γ : Ctx} {pc st mem : Tm} {regs : Fin 16 → Tm} :
      HasType Γ (.MkVmState pc st regs mem) .VmState →
      Conv Γ .WordSlice (.VmMem (.MkVmState pc st regs mem)) mem
  -- Ground literal folds for ALU, WordSlice, and SilVM-0 (§8.2–§8.4)
  | betaAlu1 {Γ : Ctx} {op : AluOp1} {a : BitVec 64} :
      CtxOk Γ → Conv Γ .Word64 (.W64Alu1 op (.W64Lit a)) (.W64Lit (evalAlu1 op a))
  | betaAlu2 {Γ : Ctx} {op : AluOp2} {a b : BitVec 64} :
      CtxOk Γ →
      Conv Γ (if op.returnsBool then .Bool else .Word64)
        (.W64Alu2 op (.W64Lit a) (.W64Lit b)) (evalAlu2 op a b)
  | betaAlu3 {Γ : Ctx} {op : AluOp3} {a b c : BitVec 64} :
      CtxOk Γ →
      Conv Γ .Word64 (.W64Alu3 op (.W64Lit a) (.W64Lit b) (.W64Lit c)) (.W64Lit (evalAlu3 op a b c))
  | betaSliceLen {Γ : Ctx} {ws : List (BitVec 64)} (hl : ws.length ≤ SLICE_CAP) :
      CtxOk Γ →
      Conv Γ .Word64 (.SliceLen (.WordSliceLit ws)) (.W64Lit (Silicon.slice_len ⟨ws, hl⟩))
  | betaSliceGet {Γ : Ctx} {ws : List (BitVec 64)} {i : BitVec 64} (hl : ws.length ≤ SLICE_CAP) :
      CtxOk Γ →
      Conv Γ .Word64 (.SliceGet (.WordSliceLit ws) (.W64Lit i))
        (.W64Lit (Silicon.slice_get ⟨ws, hl⟩ i))
  | betaSliceSet {Γ : Ctx} {ws : List (BitVec 64)} {i v : BitVec 64} (hl : ws.length ≤ SLICE_CAP) :
      CtxOk Γ →
      Conv Γ .WordSlice (.SliceSet (.WordSliceLit ws) (.W64Lit i) (.W64Lit v))
        (.WordSliceLit (Silicon.slice_set ⟨ws, hl⟩ i v).words)
  | betaSliceZero {Γ : Ctx} {n : BitVec 64} :
      CtxOk Γ →
      Conv Γ .WordSlice (.SliceZero (.W64Lit n)) (.WordSliceLit (Silicon.slice_zero n).words)
  | betaSilvmStepIdle {Γ : Ctx} {prog inp st : Tm} {c : BitVec 64} :
      c ≠ 0 →
      HasType Γ prog .WordSlice → HasType Γ inp .WordSlice → HasType Γ st .VmState →
      Conv Γ .Word64 (.VmStatus st) (.W64Lit c) →
      Conv Γ .VmState (.SilVMStep prog inp st) st
  | betaSilvmExecZero {Γ : Ctx} {prog inp st : Tm} :
      HasType Γ prog .WordSlice → HasType Γ inp .WordSlice → HasType Γ st .VmState →
      Conv Γ .VmState (.SilVMExec prog inp st (.W64Lit 0)) st
  | betaSilvmExecIdle {Γ : Ctx} {prog inp st gas : Tm} {c : BitVec 64} :
      c ≠ 0 →
      HasType Γ prog .WordSlice → HasType Γ inp .WordSlice →
      HasType Γ st .VmState → HasType Γ gas .Word64 →
      Conv Γ .Word64 (.VmStatus st) (.W64Lit c) →
      Conv Γ .VmState (.SilVMExec prog inp st gas) st
  | betaSilvmExecHalf {Γ : Ctx} {prog inp st : Tm} {g : BitVec 64} :
      g ≠ 0 →
      HasType Γ prog .WordSlice → HasType Γ inp .WordSlice → HasType Γ st .VmState →
      Conv Γ .VmState (.SilVMExec prog inp st (.W64Lit g))
        (let h := Tm.W64Lit (Silicon.w64_shr g 1)
         let s2 := Tm.SilVMExec prog inp (Tm.SilVMExec prog inp st h) h
         if Silicon.w64_bit g 0 then .SilVMStep prog inp s2 else s2)
  | betaSilvmStepGround {Γ : Ctx} {p i m : Silicon.WordSlice} {pc stv : BitVec 64}
      {regs : Fin 16 → BitVec 64} :
      CtxOk Γ →
      Conv Γ .VmState
        (.SilVMStep (.WordSliceLit p.words) (.WordSliceLit i.words)
          (.MkVmState (.W64Lit pc) (.W64Lit stv) (fun k => .W64Lit (regs k)) (.WordSliceLit m.words)))
        (let st1 := Silicon.silvm_step p i ⟨pc, stv, regs, m⟩
         .MkVmState (.W64Lit st1.pc) (.W64Lit st1.status)
           (fun k => .W64Lit (st1.regs k)) (.WordSliceLit st1.mem.words))
  -- Structural congruences (type formers & eliminators; `Lift` compares `u1=u2 ∧ max u1 v1 = max u2 v2`)
  | congPi {Γ : Ctx} {A1 A2 B1 B2 : Tm} {s1 s2 : Stage} {u1 u2 : Nat} :
      u1 ≤ MAX_UNIV → u2 ≤ MAX_UNIV →
      Conv Γ (.Sort s1 u1) A1 A2 →
      Conv (A1 :: Γ) (.Sort s2 u2) B1 B2 →
      Conv Γ (.Sort (Stage.join s1 s2) (max u1 u2)) (.Pi u1 u2 A1 B1) (.Pi u1 u2 A2 B2)
  | congSigma {Γ : Ctx} {A1 A2 B1 B2 : Tm} {s1 s2 : Stage} {u1 u2 : Nat} :
      u1 ≤ MAX_UNIV → u2 ≤ MAX_UNIV →
      Conv Γ (.Sort s1 u1) A1 A2 →
      Conv (A1 :: Γ) (.Sort s2 u2) B1 B2 →
      Conv Γ (.Sort (Stage.join s1 s2) (max u1 u2)) (.Sigma u1 u2 A1 B1) (.Sigma u1 u2 A2 B2)
  | congLift {Γ : Ctx} {u1 v1 u2 v2 : Nat} {A1 A2 : Tm} {s : Stage} :
      u1 ≤ MAX_UNIV → v1 ≤ MAX_UNIV → u2 ≤ MAX_UNIV → v2 ≤ MAX_UNIV →
      u1 = u2 → max u1 v1 = max u2 v2 →
      Conv Γ (.Sort s u1) A1 A2 →
      Conv Γ (.Sort s (max u1 v1)) (.Lift u1 v1 A1) (.Lift u2 v2 A2)
  | congApp {Γ : Ctx} {f1 f2 a1 a2 A B : Tm} {s1 s2 : Stage} {u1 u2 : Nat} :
      u1 ≤ MAX_UNIV → u2 ≤ MAX_UNIV →
      HasType Γ A (.Sort s1 u1) → HasType (A :: Γ) B (.Sort s2 u2) →
      Conv Γ (.Pi u1 u2 A B) f1 f2 → Conv Γ A a1 a2 →
      Conv Γ (B.subst0 a1) (.App u1 u2 A B f1 a1) (.App u1 u2 A B f2 a2)
  | congFst {Γ : Ctx} {p1 p2 A B : Tm} {s1 s2 : Stage} {u1 u2 : Nat} :
      u1 ≤ MAX_UNIV → u2 ≤ MAX_UNIV →
      HasType Γ A (.Sort s1 u1) → HasType (A :: Γ) B (.Sort s2 u2) →
      Conv Γ (.Sigma u1 u2 A B) p1 p2 → Conv Γ A (.Fst u1 u2 A B p1) (.Fst u1 u2 A B p2)
  | congSnd {Γ : Ctx} {p1 p2 A B : Tm} {s1 s2 : Stage} {u1 u2 : Nat} :
      u1 ≤ MAX_UNIV → u2 ≤ MAX_UNIV →
      HasType Γ A (.Sort s1 u1) → HasType (A :: Γ) B (.Sort s2 u2) →
      Conv Γ (.Sigma u1 u2 A B) p1 p2 →
      Conv Γ (B.subst0 (.Fst u1 u2 A B p1)) (.Snd u1 u2 A B p1) (.Snd u1 u2 A B p2)
  | congLiftLower {Γ : Ctx} {e1 e2 A : Tm} {s : Stage} {u v : Nat} :
      u ≤ MAX_UNIV → v ≤ MAX_UNIV →
      HasType Γ A (.Sort s u) →
      Conv Γ (.Lift u v A) e1 e2 → Conv Γ A (.LiftLower u v A e1) (.LiftLower u v A e2)
  | congSucc {Γ : Ctx} {n1 n2 : Tm} :
      Conv Γ .Nat n1 n2 → Conv Γ .Nat (.Succ n1) (.Succ n2)
  | congIdF {Γ : Ctx} {A1 A2 a1 a2 b1 b2 : Tm} {u : Nat} :
      u ≤ MAX_UNIV →
      Conv Γ (.Sort .F u) A1 A2 → Conv Γ A1 a1 a2 → Conv Γ A1 b1 b2 →
      Conv Γ (.Sort .F u) (.IdF u A1 a1 b1) (.IdF u A2 a2 b2)
  | congEqS {Γ : Ctx} {A1 A2 a1 a2 b1 b2 : Tm} {s : Stage} {u : Nat} :
      u ≤ MAX_UNIV →
      Conv Γ (.Sort s u) A1 A2 → Conv Γ A1 a1 a2 → Conv Γ A1 b1 b2 →
      Conv Γ (.Sort .S u) (.EqS u A1 a1 b1) (.EqS u A2 a2 b2)
  | congMkVmState {Γ : Ctx} {pc1 pc2 st1 st2 mem1 mem2 : Tm} {r1 r2 : Fin 16 → Tm} :
      Conv Γ .Word64 pc1 pc2 → Conv Γ .Word64 st1 st2 →
      (∀ k : Fin 16, Conv Γ .Word64 (r1 k) (r2 k)) →
      Conv Γ .WordSlice mem1 mem2 →
      Conv Γ .VmState (.MkVmState pc1 st1 r1 mem1) (.MkVmState pc2 st2 r2 mem2)
  | congAlu1 {Γ : Ctx} {op : AluOp1} {a1 a2 : Tm} :
      Conv Γ .Word64 a1 a2 → Conv Γ .Word64 (.W64Alu1 op a1) (.W64Alu1 op a2)
  | congAlu2 {Γ : Ctx} {op : AluOp2} {a1 a2 b1 b2 : Tm} :
      Conv Γ .Word64 a1 a2 → Conv Γ .Word64 b1 b2 →
      Conv Γ (if op.returnsBool then .Bool else .Word64)
        (.W64Alu2 op a1 b1) (.W64Alu2 op a2 b2)
  | congAlu3 {Γ : Ctx} {op : AluOp3} {a1 a2 b1 b2 c1 c2 : Tm} :
      Conv Γ .Word64 a1 a2 → Conv Γ .Word64 b1 b2 → Conv Γ .Word64 c1 c2 →
      Conv Γ .Word64 (.W64Alu3 op a1 b1 c1) (.W64Alu3 op a2 b2 c2)
  | congSliceLen {Γ : Ctx} {s1 s2 : Tm} :
      Conv Γ .WordSlice s1 s2 → Conv Γ .Word64 (.SliceLen s1) (.SliceLen s2)
  | congSliceGet {Γ : Ctx} {s1 s2 i1 i2 : Tm} :
      Conv Γ .WordSlice s1 s2 → Conv Γ .Word64 i1 i2 →
      Conv Γ .Word64 (.SliceGet s1 i1) (.SliceGet s2 i2)
  | congSliceSet {Γ : Ctx} {s1 s2 i1 i2 v1 v2 : Tm} :
      Conv Γ .WordSlice s1 s2 → Conv Γ .Word64 i1 i2 → Conv Γ .Word64 v1 v2 →
      Conv Γ .WordSlice (.SliceSet s1 i1 v1) (.SliceSet s2 i2 v2)
  | congSliceZero {Γ : Ctx} {n1 n2 : Tm} :
      Conv Γ .Word64 n1 n2 → Conv Γ .WordSlice (.SliceZero n1) (.SliceZero n2)
  | congSilvmStep {Γ : Ctx} {p1 p2 i1 i2 s1 s2 : Tm} :
      Conv Γ .WordSlice p1 p2 → Conv Γ .WordSlice i1 i2 → Conv Γ .VmState s1 s2 →
      Conv Γ .VmState (.SilVMStep p1 i1 s1) (.SilVMStep p2 i2 s2)
  | congSilvmExec {Γ : Ctx} {p1 p2 i1 i2 s1 s2 g1 g2 : Tm} :
      Conv Γ .WordSlice p1 p2 → Conv Γ .WordSlice i1 i2 →
      Conv Γ .VmState s1 s2 → Conv Γ .Word64 g1 g2 →
      Conv Γ .VmState (.SilVMExec p1 i1 s1 g1) (.SilVMExec p2 i2 s2 g2)
  | congVmPc {Γ : Ctx} {s1 s2 : Tm} :
      Conv Γ .VmState s1 s2 → Conv Γ .Word64 (.VmPc s1) (.VmPc s2)
  | congVmStatus {Γ : Ctx} {s1 s2 : Tm} :
      Conv Γ .VmState s1 s2 → Conv Γ .Word64 (.VmStatus s1) (.VmStatus s2)
  | congVmReg {Γ : Ctx} {k : Fin 16} {s1 s2 : Tm} :
      Conv Γ .VmState s1 s2 → Conv Γ .Word64 (.VmReg k s1) (.VmReg k s2)
  | congVmMem {Γ : Ctx} {s1 s2 : Tm} :
      Conv Γ .VmState s1 s2 → Conv Γ .WordSlice (.VmMem s1) (.VmMem s2)

end

end Silicon2LTT
