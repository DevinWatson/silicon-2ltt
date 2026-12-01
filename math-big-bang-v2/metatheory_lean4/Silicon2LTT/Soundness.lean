import Silicon2LTT.DenoteMacros

/-!
# `Silicon2LTT.Soundness`: Constructive Semantic Soundness & Relative Consistency of `2LTT-SILICON-A`

Proves the full semantic soundness of the `2LTT-SILICON-A` typing judgment `HasType`,
type-directed conversion `Conv`, context well-formedness `CtxOk`, and ALL 30 primitive
silicon axioms `AxArgsOk` (`0x53`–`0x70`) in pure constructive Lean 4.36.0:

- `soundness_ctx`: well-formed contexts
- `soundness_ax`: all 30 primitive silicon axioms `0x53`–`0x70`
- `soundness_typing`: `HasType Γ t A → SemValid Γ t A`
- `soundness_conv`: `Conv Γ A t1 t2 → SemConv Γ A t1 t2`
- `silicon_2ltt_a_consistent`: `∀ t : Tm, ¬ Nonempty (HasType [] t .Empty)`

**100% Constructive:** depends ONLY on standard Lean 4 constructive axioms (`propext`,
`Quot.sound` at most) — zero `Classical.choice`, zero incomplete proofs, zero custom postulates.
-/

namespace Silicon2LTT.Soundness

open Silicon2LTT
open Silicon2LTT.Silicon
open Silicon2LTT.Sem
open Silicon2LTT.Model

local macro "momega" : tactic => `(tactic| (have _hMAX : MAX_UNIV = 3 := rfl; omega))

private theorem denUniq {ρ : Env} {t : Tm} {d1 d2 : Dyn}
    (h1 : Denotes ρ t d1) (h2 : Denotes ρ t d2) : d1 = d2 :=
  denotes_unique t h1 h2

private theorem dyn_snd_heq {T1 T2 : SemTy} {v1 : T1.Dom} {v2 : T2.Dom}
    (h : (⟨T1, v1⟩ : Dyn) = ⟨T2, v2⟩) : HEq v1 v2 := by
  cases h; rfl

private theorem dyn_sndSigma_packSigma {u1 u2 : Nat} (h1 : u1 ≤ 3) (h2 : u2 ≤ 3)
    (TA : SemTy) (hA : TA.level = u1) (TB : TA.Dom → SemTy) (hB : ∀ a, (TB a).level = u2)
    (va : TA.Dom) (vb : (TB va).Dom) :
    (⟨TB va, vb⟩ : Dyn) =
      ⟨TB (fstSigma h1 h2 TA hA TB (packSigma h1 h2 TA hA TB hB va vb)),
       sndSigma h1 h2 TA hA TB hB (packSigma h1 h2 TA hA TB hB va vb)⟩ :=
  Sigma.ext (congrArg TB (fstSigma_packSigma h1 h2 TA hA TB hB va vb).symm)
    (sndSigma_packSigma h1 h2 TA hA TB hB va vb).symm

private theorem dyn_semLift_eq {u m1 m2 : Nat} (hL1 : u ≤ m1) (hL2 : u ≤ m2)
    (hM1 : m1 ≤ 3) (hM2 : m2 ≤ 3) (TA : SemTy) (heq : m1 = m2) :
    (⟨semSort m1, encodeTy m1 hM1 (semLift u m1 TA) (semLift_level hL1 hM1 TA)⟩ : Dyn) =
    ⟨semSort m2, encodeTy m2 hM2 (semLift u m2 TA) (semLift_level hL2 hM2 TA)⟩ := by
  subst heq; rfl

private theorem denotes_boolIte0_up {ρ : Env} {ty bf bt b : Tm} {T : Type 0}
    {vbf vbt : T} {vb : Bool}
    (hty : Denotes ρ ty (ty0Dyn T))
    (hbf : Denotes ρ bf ⟨.t0 T, ULift.up vbf⟩)
    (hbt : Denotes ρ bt ⟨.t0 T, ULift.up vbt⟩)
    (hb : Denotes ρ b (boolDyn vb)) :
    Denotes ρ (Tm.boolIte0 ty bf bt b) ⟨.t0 T, ULift.up (if vb then vbt else vbf)⟩ := by
  have h := denotes_boolIte0 hty hbf hbt hb
  cases vb <;> exact h

/-! ## 1. Semantic Environments, Validity Predicates & Constructive Unpackers -/

/-- Well-typed semantic environment `ρ ⊨ Γ`. -/
inductive EnvOk : Ctx → Env → Prop where
  | nil : EnvOk [] []
  | cons {Γ : Ctx} {A : Tm} {ρ : Env} {T : SemTy} {v : T.Dom} :
      EnvOk Γ ρ → TyInterp ρ A T → EnvOk (A :: Γ) (⟨T, v⟩ :: ρ)

theorem envOk_get {Γ : Ctx} {ρ : Env} {k : Nat} {A : Tm}
    (hρ : EnvOk Γ ρ) (hg : CtxGet Γ k A) :
    ∃ d : Dyn, ρ[k]? = some d ∧ TyInterp ρ A d.1 := by
  induction hg generalizing ρ with
  | zero A Γ =>
      cases hρ with
      | cons _ hA => exact ⟨_, rfl, tyInterp_shift1.mp hA⟩
  | succ A B Γ k hg ih =>
      cases hρ with
      | cons hρ' _ =>
          obtain ⟨d, hget, hTy⟩ := ih hρ'
          exact ⟨d, hget, tyInterp_shift1.mp hTy⟩

/-- Constructive semantic typing validity (`Type 5`, zero `Classical.choice`). -/
def SemValid (Γ : Ctx) (t A : Tm) : Type 5 :=
  ∀ (ρ : Env), EnvOk Γ ρ →
    Σ (T : SemTy) (v : T.Dom), PLift (TyInterp ρ A T ∧ Denotes ρ t ⟨T, v⟩)

/-- Constructive semantic conversion validity (`Type 5`, zero `Classical.choice`). -/
def SemConv (Γ : Ctx) (A t1 t2 : Tm) : Type 5 :=
  ∀ (ρ : Env), EnvOk Γ ρ →
    Σ (T : SemTy) (v : T.Dom), PLift (TyInterp ρ A T ∧ Denotes ρ t1 ⟨T, v⟩ ∧ Denotes ρ t2 ⟨T, v⟩)

def SemCtxOk (_Γ : Ctx) : Type 5 := PUnit.{6}
def SemAxOk (Γ : Ctx) (w : Nat) (op : AxOp) (args : Fin op.arity → Tm) : Type 5 :=
  SemValid Γ (.Ax w op args) (Tm.axResultTy w op args)

/-- Unpack a `SemValid` derivation at a known semantic type `T`. -/
def valAt {Γ : Ctx} {ρ : Env} {t A : Tm} (sv : SemValid Γ t A) (hρ : EnvOk Γ ρ)
    {T : SemTy} (hT : TyInterp ρ A T) : Σ v : T.Dom, PLift (Denotes ρ t ⟨T, v⟩) :=
  let ⟨T', v', ⟨hT', hD⟩⟩ := sv ρ hρ
  let hEq : T' = T := tyInterp_unique hT' hT
  ⟨hEq ▸ v', ⟨by cases hEq; exact hD⟩⟩

/-- Unpack a `SemConv` derivation at a known semantic type `T`. -/
def convAt {Γ : Ctx} {ρ : Env} {A t1 t2 : Tm} (sc : SemConv Γ A t1 t2) (hρ : EnvOk Γ ρ)
    {T : SemTy} (hT : TyInterp ρ A T) :
    Σ v : T.Dom, PLift (Denotes ρ t1 ⟨T, v⟩ ∧ Denotes ρ t2 ⟨T, v⟩) :=
  let ⟨T', v', ⟨hT', hD1, hD2⟩⟩ := sc ρ hρ
  let hEq : T' = T := tyInterp_unique hT' hT
  ⟨hEq ▸ v', ⟨by cases hEq; exact ⟨hD1, hD2⟩⟩⟩

theorem tyInterp_empty   {ρ : Env} : TyInterp ρ .Empty     semEmpty   := tyInterp_of_denotes (Nat.zero_le 3) denEmpty
theorem tyInterp_unit    {ρ : Env} : TyInterp ρ .Unit      semUnit    := tyInterp_of_denotes (Nat.zero_le 3) denUnit
theorem tyInterp_bool    {ρ : Env} : TyInterp ρ .Bool      semBool    := tyInterp_of_denotes (Nat.zero_le 3) denBool
theorem tyInterp_nat     {ρ : Env} : TyInterp ρ .Nat       semNat     := tyInterp_of_denotes (Nat.zero_le 3) denNat
theorem tyInterp_w64     {ρ : Env} : TyInterp ρ .Word64    semW64     := tyInterp_of_denotes (Nat.zero_le 3) denW64
theorem tyInterp_slice   {ρ : Env} : TyInterp ρ .WordSlice semSlice   := tyInterp_of_denotes (Nat.zero_le 3) denSlice
theorem tyInterp_vmState {ρ : Env} : TyInterp ρ .VmState   semVmState := tyInterp_of_denotes (Nat.zero_le 3) denVm

theorem tyInterp_eq0_bool {ρ : Env} {a b : Tm} {va vb : Bool}
    (ha : Denotes ρ a (boolDyn va)) (hb : Denotes ρ b (boolDyn vb)) :
    TyInterp ρ (.IdF 0 .Bool a b) (semEq 0 semBool (ULift.up va) (ULift.up vb)) :=
  tyInterp_of_encode (Nat.zero_le 3) ⟨Nat.zero_le 3, ULift.up Bool, ULift.up va, ULift.up vb, denBool, ha, hb, rfl⟩

theorem tyInterp_eq0_w64 {ρ : Env} {a b : Tm} {va vb : Word64}
    (ha : Denotes ρ a (w64Dyn va)) (hb : Denotes ρ b (w64Dyn vb)) :
    TyInterp ρ (.IdF 0 .Word64 a b) (semEq 0 semW64 (ULift.up va) (ULift.up vb)) :=
  tyInterp_of_encode (Nat.zero_le 3) ⟨Nat.zero_le 3, ULift.up Word64, ULift.up va, ULift.up vb, denW64, ha, hb, rfl⟩

theorem tyInterp_eq0_slice {ρ : Env} {a b : Tm} {va vb : WordSlice}
    (ha : Denotes ρ a (sliceDyn va)) (hb : Denotes ρ b (sliceDyn vb)) :
    TyInterp ρ (.IdF 0 .WordSlice a b) (semEq 0 semSlice (ULift.up va) (ULift.up vb)) :=
  tyInterp_of_encode (Nat.zero_le 3) ⟨Nat.zero_le 3, ULift.up WordSlice, ULift.up va, ULift.up vb, denSlice, ha, hb, rfl⟩

theorem tyInterp_eq0_vm {ρ : Env} {a b : Tm} {va vb : VmState}
    (ha : Denotes ρ a (vmDyn va)) (hb : Denotes ρ b (vmDyn vb)) :
    TyInterp ρ (.IdF 0 .VmState a b) (semEq 0 semVmState (ULift.up va) (ULift.up vb)) :=
  tyInterp_of_encode (Nat.zero_le 3) ⟨Nat.zero_le 3, ULift.up VmState, ULift.up va, ULift.up vb, denVm, ha, hb, rfl⟩

/-! ## 2. Reusable Constructive Helpers (`J`/`K`, `w64BinRec` RHS, `IWBundle` Builder) -/

theorem denotes_jMotiveTy {ρ : Env} {u w : Nat} (hu : u ≤ 3) (hw : w < 3)
    {A a : Tm} {vA : (semSort u).Dom} {va : (decodeTy u vA).Dom}
    (hA : Denotes ρ A ⟨semSort u, vA⟩) (ha : Denotes ρ a ⟨decodeTy u vA, va⟩) :
    Denotes ρ
      (.Pi u (max u (w + 1)) A
        (Tm.arr u (w + 1) (.IdF u (A.shift 1 0) (a.shift 1 0) (.Var 0)) (.Sort .F w)))
      ⟨semSort (max u (max u (w + 1))),
       encodeTy (max u (max u (w + 1))) (by momega)
         (semJMotiveTy u w hu hw (decodeTy u vA) (decodeTy_level hu vA) va)
         (semPi_level hu (by momega) _ _ _)⟩ := by
  apply denotes_pi_of hu (by momega : max u (w + 1) ≤ 3) (decodeTy u vA) (decodeTy_level hu vA)
    (fun x => semPi u (w + 1) (semEq u (decodeTy u vA) va x) (semEq_level hu _ va x) (fun _ => semSort w))
    (fun x => semPi_level hu (by momega) _ _ _)
    (by rwa [encodeTy_decodeTy hu vA])
  intro x
  have hEq : Denotes (⟨decodeTy u vA, x⟩ :: ρ) (.IdF u (A.shift 1 0) (a.shift 1 0) (.Var 0))
      ⟨semSort u, encodeTy u hu (semEq u (decodeTy u vA) va x) (semEq_level hu _ va x)⟩ :=
    ⟨hu, vA, va, x, denotes_shift1.mp hA, denotes_shift1.mp ha, denVar0, rfl⟩
  exact denotes_arr_of hu (by momega : w + 1 ≤ 3) _ (semEq_level hu _ va x) (semSort w) (semSort_level (Nat.le_of_lt hw))
    hEq (denSort .F hw)

theorem denotes_jsMotiveTy {ρ : Env} {u w : Nat} (hu : u ≤ 3) (hw : w < 3)
    {A a : Tm} {vA : (semSort u).Dom} {va : (decodeTy u vA).Dom}
    (hA : Denotes ρ A ⟨semSort u, vA⟩) (ha : Denotes ρ a ⟨decodeTy u vA, va⟩) :
    Denotes ρ
      (.Pi u (max u (w + 1)) A
        (Tm.arr u (w + 1) (.EqS u (A.shift 1 0) (a.shift 1 0) (.Var 0)) (.Sort .S w)))
      ⟨semSort (max u (max u (w + 1))),
       encodeTy (max u (max u (w + 1))) (by momega)
         (semJMotiveTy u w hu hw (decodeTy u vA) (decodeTy_level hu vA) va)
         (semPi_level hu (by momega) _ _ _)⟩ := by
  apply denotes_pi_of hu (by momega : max u (w + 1) ≤ 3) (decodeTy u vA) (decodeTy_level hu vA)
    (fun x => semPi u (w + 1) (semEq u (decodeTy u vA) va x) (semEq_level hu _ va x) (fun _ => semSort w))
    (fun x => semPi_level hu (by momega) _ _ _)
    (by rwa [encodeTy_decodeTy hu vA])
  intro x
  have hEq : Denotes (⟨decodeTy u vA, x⟩ :: ρ) (.EqS u (A.shift 1 0) (a.shift 1 0) (.Var 0))
      ⟨semSort u, encodeTy u hu (semEq u (decodeTy u vA) va x) (semEq_level hu _ va x)⟩ :=
    ⟨hu, vA, va, x, denotes_shift1.mp hA, denotes_shift1.mp ha, denVar0, rfl⟩
  exact denotes_arr_of hu (by momega : w + 1 ≤ 3) _ (semEq_level hu _ va x) (semSort w) (semSort_level (Nat.le_of_lt hw))
    hEq (denSort .S hw)

theorem denotes_jfApp {ρ : Env} {u w : Nat} (hu : u ≤ 3) (hw : w < 3)
    {A a P y p : Tm} {vA : (semSort u).Dom} {va vy : (decodeTy u vA).Dom}
    {vP : (semJMotiveTy u w hu hw (decodeTy u vA) (decodeTy_level hu vA) va).Dom}
    {vp : (semEq u (decodeTy u vA) va vy).Dom}
    (hA : Denotes ρ A ⟨semSort u, vA⟩) (ha : Denotes ρ a ⟨decodeTy u vA, va⟩)
    (hP : Denotes ρ P ⟨semJMotiveTy u w hu hw (decodeTy u vA) (decodeTy_level hu vA) va, vP⟩)
    (hy : Denotes ρ y ⟨decodeTy u vA, vy⟩) (hp : Denotes ρ p ⟨semEq u (decodeTy u vA) va vy, vp⟩) :
    Denotes ρ
      (Tm.appArr u (w + 1) (.IdF u A a y) (.Sort .F w)
        (.App u (max u (w + 1)) A
          (Tm.arr u (w + 1) (.IdF u (A.shift 1 0) (a.shift 1 0) (.Var 0)) (.Sort .F w)) P y)
        p)
      ⟨semSort w, encodeTy w (Nat.le_of_lt hw)
        (jMotive u w hu hw (decodeTy u vA) (decodeTy_level hu vA) va vP vy vp)
        (decodeTy_level (Nat.le_of_lt hw) _)⟩ := by
  have h1 := denotes_app_of hu (by momega : max u (w + 1) ≤ 3) (decodeTy u vA) (decodeTy_level hu vA)
    (fun x => semPi u (w + 1) (semEq u (decodeTy u vA) va x) (semEq_level hu _ va x) (fun _ => semSort w))
    (fun x => semPi_level hu (by momega) _ _ _) vP vy (by rwa [encodeTy_decodeTy hu vA])
    (fun x => by
      have hEq : Denotes (⟨decodeTy u vA, x⟩ :: ρ) (.IdF u (A.shift 1 0) (a.shift 1 0) (.Var 0))
          ⟨semSort u, encodeTy u hu (semEq u (decodeTy u vA) va x) (semEq_level hu _ va x)⟩ :=
        ⟨hu, vA, va, x, denotes_shift1.mp hA, denotes_shift1.mp ha, denVar0, rfl⟩
      exact denotes_arr_of hu (by momega : w + 1 ≤ 3) _ (semEq_level hu _ va x) (semSort w) (semSort_level (Nat.le_of_lt hw))
        hEq (denSort .F hw))
    hP hy
  have hEqY : Denotes ρ (.IdF u A a y)
      ⟨semSort u, encodeTy u hu (semEq u (decodeTy u vA) va vy) (semEq_level hu _ va vy)⟩ :=
    ⟨hu, vA, va, vy, hA, ha, hy, rfl⟩
  have h2 := denotes_appArr_of hu (by momega : w + 1 ≤ 3)
    (semEq u (decodeTy u vA) va vy) (semEq_level hu _ va vy) (semSort w) (semSort_level (Nat.le_of_lt hw))
    _ vp hEqY (denSort .F hw) h1 hp
  simpa only [jMotive, encodeTy_decodeTy (Nat.le_of_lt hw)] using h2

theorem denotes_jsApp {ρ : Env} {u w : Nat} (hu : u ≤ 3) (hw : w < 3)
    {A a P y p : Tm} {vA : (semSort u).Dom} {va vy : (decodeTy u vA).Dom}
    {vP : (semJMotiveTy u w hu hw (decodeTy u vA) (decodeTy_level hu vA) va).Dom}
    {vp : (semEq u (decodeTy u vA) va vy).Dom}
    (hA : Denotes ρ A ⟨semSort u, vA⟩) (ha : Denotes ρ a ⟨decodeTy u vA, va⟩)
    (hP : Denotes ρ P ⟨semJMotiveTy u w hu hw (decodeTy u vA) (decodeTy_level hu vA) va, vP⟩)
    (hy : Denotes ρ y ⟨decodeTy u vA, vy⟩) (hp : Denotes ρ p ⟨semEq u (decodeTy u vA) va vy, vp⟩) :
    Denotes ρ
      (Tm.appArr u (w + 1) (.EqS u A a y) (.Sort .S w)
        (.App u (max u (w + 1)) A
          (Tm.arr u (w + 1) (.EqS u (A.shift 1 0) (a.shift 1 0) (.Var 0)) (.Sort .S w)) P y)
        p)
      ⟨semSort w, encodeTy w (Nat.le_of_lt hw)
        (jMotive u w hu hw (decodeTy u vA) (decodeTy_level hu vA) va vP vy vp)
        (decodeTy_level (Nat.le_of_lt hw) _)⟩ := by
  have h1 := denotes_app_of hu (by momega : max u (w + 1) ≤ 3) (decodeTy u vA) (decodeTy_level hu vA)
    (fun x => semPi u (w + 1) (semEq u (decodeTy u vA) va x) (semEq_level hu _ va x) (fun _ => semSort w))
    (fun x => semPi_level hu (by momega) _ _ _) vP vy (by rwa [encodeTy_decodeTy hu vA])
    (fun x => by
      have hEq : Denotes (⟨decodeTy u vA, x⟩ :: ρ) (.EqS u (A.shift 1 0) (a.shift 1 0) (.Var 0))
          ⟨semSort u, encodeTy u hu (semEq u (decodeTy u vA) va x) (semEq_level hu _ va x)⟩ :=
        ⟨hu, vA, va, x, denotes_shift1.mp hA, denotes_shift1.mp ha, denVar0, rfl⟩
      exact denotes_arr_of hu (by momega : w + 1 ≤ 3) _ (semEq_level hu _ va x) (semSort w) (semSort_level (Nat.le_of_lt hw))
        hEq (denSort .S hw))
    hP hy
  have hEqY : Denotes ρ (.EqS u A a y)
      ⟨semSort u, encodeTy u hu (semEq u (decodeTy u vA) va vy) (semEq_level hu _ va vy)⟩ :=
    ⟨hu, vA, va, vy, hA, ha, hy, rfl⟩
  have h2 := denotes_appArr_of hu (by momega : w + 1 ≤ 3)
    (semEq u (decodeTy u vA) va vy) (semEq_level hu _ va vy) (semSort w) (semSort_level (Nat.le_of_lt hw))
    _ vp hEqY (denSort .S hw) h1 hp
  simpa only [jMotive, encodeTy_decodeTy (Nat.le_of_lt hw)] using h2

theorem denotes_ksMotiveTy {ρ : Env} {u w : Nat} (hu : u ≤ 3) (hw : w < 3)
    {A a : Tm} {vA : (semSort u).Dom} {va : (decodeTy u vA).Dom}
    (hA : Denotes ρ A ⟨semSort u, vA⟩) (ha : Denotes ρ a ⟨decodeTy u vA, va⟩) :
    Denotes ρ (Tm.arr u (w + 1) (.EqS u A a a) (.Sort .S w))
      ⟨semSort (max u (w + 1)), encodeTy (max u (w + 1)) (by momega)
        (semKMotiveTy u w hu hw (decodeTy u vA) va) (semPi_level hu (by momega) _ _ _)⟩ :=
  have hEq : Denotes ρ (.EqS u A a a)
      ⟨semSort u, encodeTy u hu (semEq u (decodeTy u vA) va va) (semEq_level hu _ va va)⟩ :=
    ⟨hu, vA, va, va, hA, ha, ha, rfl⟩
  denotes_arr_of hu (by momega : w + 1 ≤ 3) _ (semEq_level hu _ va va) (semSort w) (semSort_level (Nat.le_of_lt hw))
    hEq (denSort .S hw)

theorem denotes_ksApp {ρ : Env} {u w : Nat} (hu : u ≤ 3) (hw : w < 3)
    {A a P e : Tm} {vA : (semSort u).Dom} {va : (decodeTy u vA).Dom}
    {vP : (semKMotiveTy u w hu hw (decodeTy u vA) va).Dom}
    {ve : (semEq u (decodeTy u vA) va va).Dom}
    (hA : Denotes ρ A ⟨semSort u, vA⟩) (ha : Denotes ρ a ⟨decodeTy u vA, va⟩)
    (hP : Denotes ρ P ⟨semKMotiveTy u w hu hw (decodeTy u vA) va, vP⟩)
    (he : Denotes ρ e ⟨semEq u (decodeTy u vA) va va, ve⟩) :
    Denotes ρ (Tm.appArr u (w + 1) (.EqS u A a a) (.Sort .S w) P e)
      ⟨semSort w, encodeTy w (Nat.le_of_lt hw)
        (kMotive u w hu hw (decodeTy u vA) va vP ve)
        (decodeTy_level (Nat.le_of_lt hw) _)⟩ := by
  have hEq : Denotes ρ (.EqS u A a a)
      ⟨semSort u, encodeTy u hu (semEq u (decodeTy u vA) va va) (semEq_level hu _ va va)⟩ :=
    ⟨hu, vA, va, va, hA, ha, ha, rfl⟩
  have h := denotes_appArr_of hu (by momega : w + 1 ≤ 3)
    (semEq u (decodeTy u vA) va va) (semEq_level hu _ va va) (semSort w) (semSort_level (Nat.le_of_lt hw))
    vP ve hEq (denSort .S hw) hP he
  simpa only [kMotive, encodeTy_decodeTy (Nat.le_of_lt hw)] using h

/-- Denotation of the RHS of `OP_AX_W64_BIN_REC_STEP_F/S` and `Conv.betaW64BinPos`. -/
theorem denotes_w64BinStepRHS {ρ : Env} {s : Stage} {w : Nat} (hw : w < 3)
    {P base step g nz : Tm}
    {vP : (semPi 0 (w + 1) semW64 rfl (fun _ => semSort w)).Dom}
    {vbase : (w64Motive w hw vP 0).Dom}
    {vstep : (semW64BinStepTy w hw (w64Motive w hw vP) (w64Motive_level w hw vP)).Dom}
    {vg : Word64}
    {vnz : (semEq 0 semBool (ULift.up (w64_eq vg 0)) (ULift.up false)).Dom}
    (hP : Denotes ρ P ⟨semPi 0 (w + 1) semW64 rfl (fun _ => semSort w), vP⟩)
    (hbase : Denotes ρ base ⟨w64Motive w hw vP 0, vbase⟩)
    (hstep : Denotes ρ step ⟨semW64BinStepTy w hw (w64Motive w hw vP) (w64Motive_level w hw vP), vstep⟩)
    (hg : Denotes ρ g (w64Dyn vg))
    (hnz : Denotes ρ nz ⟨semEq 0 semBool (ULift.up (w64_eq vg 0)) (ULift.up false), vnz⟩) :
    let Pfn := w64Motive w hw vP
    let hPfn := w64Motive_level w hw vP
    let pG := Tm.appArr 0 (w + 1) .Word64 (.Sort s w) P g
    let pH := Tm.appArr 0 (w + 1) .Word64 (.Sort s w) P (Tm.w64Shr g (.W64Lit 1))
    let s1 := .App 0 w .Word64
      (Tm.arr 0 w (.IdF 0 .Bool (Tm.w64Eq (.Var 0) (.W64Lit 0)) .BFalse)
        (Tm.arr w w (Tm.appArr 0 (w + 1) .Word64 (.Sort s w) (P.shift 1 0) (Tm.w64Shr (.Var 0) (.W64Lit 1)))
                    (Tm.appArr 0 (w + 1) .Word64 (.Sort s w) (P.shift 1 0) (.Var 0))))
      step g
    let s2 := Tm.appArr 0 w (.IdF 0 .Bool (Tm.w64Eq g (.W64Lit 0)) .BFalse) (Tm.arr w w pH pG) s1 nz
    let rhs := Tm.appArr w w pH pG s2 (.W64BinRec w P base step (Tm.w64Shr g (.W64Lit 1)))
    Denotes ρ rhs
      ⟨Pfn vg, unpackW64BinStep w hw Pfn hPfn vstep vg
        (ULift.up.inj (unpackEq (Nat.zero_le 3) semBool vnz))
        (semW64BinRec w hw Pfn hPfn vbase vstep (w64_shr vg 1))⟩ := by
  have hw3 : w ≤ 3 := Nat.le_of_lt hw
  let Pfn := w64Motive w hw vP
  let hPfn := w64Motive_level w hw vP
  have hs1 := denotes_app_of (Nat.zero_le 3) hw3 semW64 rfl
    (fun x => semPi 0 w (semEq 0 semBool (ULift.up (w64_eq x.down 0)) (ULift.up false)) rfl
      (fun _ => semPi w w (Pfn (w64_shr x.down 1)) (hPfn _) (fun _ => Pfn x.down)))
    (fun _ => semPi0_level (by momega) rfl _) vstep (ULift.up vg) denW64
    (fun x => by
      have hEq : Denotes (w64Dyn x.down :: ρ) (.IdF 0 .Bool (Tm.w64Eq (.Var 0) (.W64Lit 0)) .BFalse)
          ⟨semSort 0, encodeTy 0 (Nat.zero_le 3) (semEq 0 semBool (ULift.up (w64_eq x.down 0)) (ULift.up false)) rfl⟩ :=
        ⟨Nat.zero_le 3, ULift.up Bool, ULift.up (w64_eq x.down 0), ULift.up false,
         denBool, ⟨x.down, 0, denVar0, rfl, rfl⟩, rfl, rfl⟩
      have hArr1 := (dyn_encodeTy_eq (Nat.max_self w)) ▸
        denotes_arr_of hw3 hw3 (Pfn (w64_shr x.down 1)) (hPfn _) (Pfn x.down) (hPfn _)
          (denotes_w64App (s := s) hw (denotes_shift1.mp hP) (g := Tm.w64Shr (.Var 0) (.W64Lit 1)) ⟨x.down, 1, denVar0, rfl, rfl⟩)
          (denotes_w64App (s := s) hw (denotes_shift1.mp hP) denVar0)
      exact (dyn_encodeTy_eq (Nat.zero_max w)) ▸
        denotes_arr_of (Nat.zero_le 3) hw3 _ rfl _ (semPi_same_level hw3 (hPfn _) _) hEq hArr1)
    hstep hg
  have hPG := denotes_w64App (s := s) hw hP hg
  have hShrG : Denotes ρ (Tm.w64Shr g (.W64Lit 1)) (w64Dyn (w64_shr vg 1)) := ⟨vg, 1, hg, rfl, rfl⟩
  have hPH := denotes_w64App (s := s) hw hP hShrG
  have hArrHG := (dyn_encodeTy_eq (Nat.max_self w)) ▸
    denotes_arr_of hw3 hw3 (Pfn (w64_shr vg 1)) (hPfn _) (Pfn vg) (hPfn _) hPH hPG
  have hEqG : Denotes ρ (.IdF 0 .Bool (Tm.w64Eq g (.W64Lit 0)) .BFalse)
      ⟨semSort 0, encodeTy 0 (Nat.zero_le 3) (semEq 0 semBool (ULift.up (w64_eq vg 0)) (ULift.up false)) rfl⟩ :=
    ⟨Nat.zero_le 3, ULift.up Bool, ULift.up (w64_eq vg 0), ULift.up false,
     denBool, ⟨vg, 0, hg, rfl, rfl⟩, rfl, rfl⟩
  have hs2 := denotes_appArr_of (Nat.zero_le 3) hw3
    (semEq 0 semBool (ULift.up (w64_eq vg 0)) (ULift.up false)) rfl
    (semPi w w (Pfn (w64_shr vg 1)) (hPfn _) (fun _ => Pfn vg)) (semPi_same_level hw3 (hPfn _) _)
    _ vnz hEqG hArrHG hs1 hnz
  have hRecH : Denotes ρ (.W64BinRec w P base step (Tm.w64Shr g (.W64Lit 1)))
      ⟨Pfn (w64_shr vg 1), semW64BinRec w hw Pfn hPfn vbase vstep (w64_shr vg 1)⟩ :=
    ⟨hw, vP, hP, vbase, vstep, w64_shr vg 1, hbase, hstep, hShrG, rfl⟩
  have hs3 := denotes_appArr_of hw3 hw3 (Pfn (w64_shr vg 1)) (hPfn _) (Pfn vg) (hPfn _)
    _ _ hPH hPG hs2 hRecH
  have hvnz : vnz = packEq (Nat.zero_le 3) semBool (congrArg ULift.up (ULift.up.inj (unpackEq (Nat.zero_le 3) semBool vnz))) :=
    semEq_eta (Nat.zero_le 3) semBool _ _
  rw [hvnz] at hs3
  exact hs3

/-- Constructive `IWBundle` + `IWEnvOk` extractor from the 7 descriptor `SemValid`s. -/
def mkIWEnv {Γ : Ctx} {W : IWDesc} {sI sA sB : Stage}
    (huI : W.uI ≤ MAX_UNIV) (huA : W.uA < MAX_UNIV) (huB : W.uB < MAX_UNIV)
    (svI : SemValid Γ W.I (.Sort sI W.uI))
    (svA : SemValid Γ W.A (Tm.arr W.uI (W.uA + 1) W.I (.Sort sA W.uA)))
    (svkf : SemValid Γ W.k_fin (.Pi W.uI W.uA W.I (Tm.arr W.uA 0 ((W.shift 1 0).appA sA (.Var 0)) .Nat)))
    (svrf : SemValid Γ W.r_fin (.Pi W.uI (max W.uA W.uI) W.I
      (Tm.arr W.uA W.uI ((W.shift 1 0).appA sA (.Var 0)) (Tm.arr 0 W.uI .Nat (W.I.shift 1 0)))))
    (svhi : SemValid Γ W.has_inf (.Pi W.uI W.uA W.I (Tm.arr W.uA 0 ((W.shift 1 0).appA sA (.Var 0)) .Bool)))
    (svB : SemValid Γ W.B (.Pi W.uI (max W.uA (W.uB + 1)) W.I
      (Tm.arr W.uA (W.uB + 1) ((W.shift 1 0).appA sA (.Var 0)) (.Sort sB W.uB))))
    (svri : SemValid Γ W.r_inf (.Pi W.uI (max W.uA (max W.uB W.uI)) W.I
      (.Pi W.uA (max W.uB W.uI) ((W.shift 1 0).appA sA (.Var 0))
        (Tm.arr W.uB W.uI ((W.shift 2 0).appB sA sB (.Var 1) (.Var 0)) (W.I.shift 2 0)))))
    (ρ : Env) (hρ : EnvOk Γ ρ) : Σ Bnd : IWBundle, PLift (IWEnvOk ρ W Bnd) :=
  let ⟨vI, ⟨hDenI⟩⟩ := valAt svI hρ (tyInterp_sort huI)
  let TI := decodeTy W.uI vI
  have hTI : TI.level = W.uI := decodeTy_level huI vI
  have hDenI' : Denotes ρ W.I ⟨semSort W.uI, encodeTy W.uI huI TI hTI⟩ := by
    rwa [encodeTy_decodeTy huI vI]
  have hTyA : TyInterp ρ (Tm.arr W.uI (W.uA + 1) W.I (.Sort sA W.uA))
      (semPi W.uI (W.uA + 1) TI hTI (fun _ => semSort W.uA)) :=
    tyInterp_of_encode (by momega : max W.uI (W.uA + 1) ≤ 3)
      (denotes_arr_of huI (by momega : W.uA + 1 ≤ 3) TI hTI (semSort W.uA) (semSort_level (Nat.le_of_lt huA))
        hDenI' (denSort sA huA))
  let ⟨vA, ⟨hDenA⟩⟩ := valAt svA hρ hTyA
  let TA := mkIWBundleTA huI huA vI vA
  have hTA : ∀ i, (TA i).level = W.uA := mkIWBundleTA_level huI huA vI vA
  have hDenAppA : ∀ i : TI.Dom, Denotes (⟨TI, i⟩ :: ρ) ((W.shift 1 0).appA sA (.Var 0))
      ⟨semSort W.uA, encodeTy W.uA (Nat.le_of_lt huA) (TA i) (hTA i)⟩ := fun i => by
    have h0 := denotes_app_sort_of huI (Nat.le_of_lt huA) (s := sA) TI hTI vA i
      (denotes_shift1.mp hDenI') (denotes_shift1.mp hDenA) denVar0
    simpa only [IWDesc.appA, IWDesc.shift, encodeTy_decodeTy (Nat.le_of_lt huA), TA, mkIWBundleTA] using h0
  have hTykf : TyInterp ρ (.Pi W.uI W.uA W.I (Tm.arr W.uA 0 ((W.shift 1 0).appA sA (.Var 0)) .Nat))
      (semPi W.uI W.uA TI hTI (fun i => semPi W.uA 0 (TA i) (hTA i) (fun _ => semNat))) :=
    tyInterp_of_encode (by momega : max W.uI W.uA ≤ 3)
      (denotes_pi_of huI (Nat.le_of_lt huA) TI hTI _ (fun i => semPi_0_level (Nat.le_of_lt huA) (hTA i) _) hDenI'
        fun i => (dyn_encodeTy_eq (Nat.max_zero W.uA)) ▸
          denotes_arr_of (Nat.le_of_lt huA) (Nat.zero_le 3) (TA i) (hTA i) semNat rfl (hDenAppA i) denNat)
  let ⟨vkf, ⟨hDenkf⟩⟩ := valAt svkf hρ hTykf
  have hTyrf : TyInterp ρ (.Pi W.uI (max W.uA W.uI) W.I
      (Tm.arr W.uA W.uI ((W.shift 1 0).appA sA (.Var 0)) (Tm.arr 0 W.uI .Nat (W.I.shift 1 0))))
      (semPi W.uI (max W.uA W.uI) TI hTI (fun i => semPi W.uA W.uI (TA i) (hTA i) (fun _ => semPi 0 W.uI semNat rfl (fun _ => TI)))) :=
    tyInterp_of_encode (by momega : max W.uI (max W.uA W.uI) ≤ 3)
      (denotes_pi_of huI (by momega : max W.uA W.uI ≤ 3) TI hTI _
        (fun i => semPi_level (Nat.le_of_lt huA) (by momega) _ _ _) hDenI' fun i => by
          have hIn := (dyn_encodeTy_eq (Nat.zero_max W.uI)) ▸
            denotes_arr_of (ρ := ⟨TI, i⟩ :: ρ) (Nat.zero_le 3) huI semNat rfl TI hTI denNat (denotes_shift1.mp hDenI')
          exact denotes_arr_of (Nat.le_of_lt huA) huI (TA i) (hTA i) _ (semPi0_level (by momega) rfl _) (hDenAppA i) hIn)
  let ⟨vrf, ⟨hDenrf⟩⟩ := valAt svrf hρ hTyrf
  have hTyhi : TyInterp ρ (.Pi W.uI W.uA W.I (Tm.arr W.uA 0 ((W.shift 1 0).appA sA (.Var 0)) .Bool))
      (semPi W.uI W.uA TI hTI (fun i => semPi W.uA 0 (TA i) (hTA i) (fun _ => semBool))) :=
    tyInterp_of_encode (by momega : max W.uI W.uA ≤ 3)
      (denotes_pi_of huI (Nat.le_of_lt huA) TI hTI _ (fun i => semPi_0_level (Nat.le_of_lt huA) (hTA i) _) hDenI'
        fun i => (dyn_encodeTy_eq (Nat.max_zero W.uA)) ▸
          denotes_arr_of (Nat.le_of_lt huA) (Nat.zero_le 3) (TA i) (hTA i) semBool rfl (hDenAppA i) denBool)
  let ⟨vhi, ⟨hDenhi⟩⟩ := valAt svhi hρ hTyhi
  have hTyB : TyInterp ρ (.Pi W.uI (max W.uA (W.uB + 1)) W.I
      (Tm.arr W.uA (W.uB + 1) ((W.shift 1 0).appA sA (.Var 0)) (.Sort sB W.uB)))
      (semPi W.uI (max W.uA (W.uB + 1)) TI hTI (fun i => semPi W.uA (W.uB + 1) (TA i) (hTA i) (fun _ => semSort W.uB))) :=
    tyInterp_of_encode (by momega : max W.uI (max W.uA (W.uB + 1)) ≤ 3)
      (denotes_pi_of huI (by momega : max W.uA (W.uB + 1) ≤ 3) TI hTI _
        (fun i => semPi_level (Nat.le_of_lt huA) (by momega) _ _ _) hDenI' fun i =>
          denotes_arr_of (Nat.le_of_lt huA) (by momega : W.uB + 1 ≤ 3) (TA i) (hTA i)
            (semSort W.uB) (semSort_level (Nat.le_of_lt huB)) (hDenAppA i) (denSort sB huB))
  let ⟨vB, ⟨hDenB⟩⟩ := valAt svB hρ hTyB
  let TB := mkIWBundleTB huI huA huB vI vA vB
  have hTB : ∀ i a, (TB i a).level = W.uB := mkIWBundleTB_level huI huA huB vI vA vB
  have hDenAppB : ∀ (i : TI.Dom) (a : (TA i).Dom),
      Denotes (⟨TA i, a⟩ :: ⟨TI, i⟩ :: ρ) ((W.shift 2 0).appB sA sB (.Var 1) (.Var 0))
        ⟨semSort W.uB, encodeTy W.uB (Nat.le_of_lt huB) (TB i a) (hTB i a)⟩ := fun i a => by
    let ρ2 := ⟨TA i, a⟩ :: ⟨TI, i⟩ :: ρ
    have hA1 : ∀ x : TI.Dom, Denotes (⟨TI, x⟩ :: ρ2) (((W.shift 2 0).shift 1 0).appA sA (.Var 0))
        ⟨semSort W.uA, encodeTy W.uA (Nat.le_of_lt huA) (TA x) (hTA x)⟩ := fun x => by
      have h0 := denotes_app_sort_of (ρ := ⟨TI, x⟩ :: ρ2) huI (Nat.le_of_lt huA) (s := sA) TI hTI vA x
        (by simpa only [Tm.shift_add] using denotes_shift3.mp hDenI')
        (by simpa only [Tm.shift_add] using denotes_shift3.mp hDenA) denVar0
      simpa only [IWDesc.appA, IWDesc.shift, Tm.shift_add, encodeTy_decodeTy (Nat.le_of_lt huA), TA, mkIWBundleTA] using h0
    have hA2 : Denotes ρ2 ((W.shift 2 0).appA sA (.Var 1))
        ⟨semSort W.uA, encodeTy W.uA (Nat.le_of_lt huA) (TA i) (hTA i)⟩ := by
      have h0 := denotes_app_sort_of (ρ := ρ2) huI (Nat.le_of_lt huA) (s := sA) TI hTI vA i
        (denotes_shift2.mp hDenI') (denotes_shift2.mp hDenA) denVar1
      simpa only [IWDesc.appA, IWDesc.shift, encodeTy_decodeTy (Nat.le_of_lt huA), TA, mkIWBundleTA] using h0
    have hb1 := denotes_app_of (ρ := ρ2) huI (by momega : max W.uA (W.uB + 1) ≤ 3) TI hTI
      (fun x => semPi W.uA (W.uB + 1) (TA x) (hTA x) (fun _ => semSort W.uB))
      (fun x => semPi_level (Nat.le_of_lt huA) (by momega) _ _ _) vB i
      (denotes_shift2.mp hDenI')
      (fun x => denotes_arr_of (Nat.le_of_lt huA) (by momega : W.uB + 1 ≤ 3) (TA x) (hTA x)
        (semSort W.uB) (semSort_level (Nat.le_of_lt huB)) (hA1 x) (denSort sB huB))
      (denotes_shift2.mp hDenB) denVar1
    have hb2 := denotes_app_sort_of (ρ := ρ2) (Nat.le_of_lt huA) (Nat.le_of_lt huB) (s := sB) (TA i) (hTA i)
      _ a hA2 hb1 denVar0
    simpa only [IWDesc.appB, IWDesc.shift, encodeTy_decodeTy (Nat.le_of_lt huB), TB, mkIWBundleTB] using hb2
  have hTyri : TyInterp ρ (.Pi W.uI (max W.uA (max W.uB W.uI)) W.I
      (.Pi W.uA (max W.uB W.uI) ((W.shift 1 0).appA sA (.Var 0))
        (Tm.arr W.uB W.uI ((W.shift 2 0).appB sA sB (.Var 1) (.Var 0)) (W.I.shift 2 0))))
      (semPi W.uI (max W.uA (max W.uB W.uI)) TI hTI
        (fun i => semPi W.uA (max W.uB W.uI) (TA i) (hTA i)
          (fun a => semPi W.uB W.uI (TB i a) (hTB i a) (fun _ => TI)))) :=
    tyInterp_of_encode (by momega : max W.uI (max W.uA (max W.uB W.uI)) ≤ 3)
      (denotes_pi_of huI (by momega : max W.uA (max W.uB W.uI) ≤ 3) TI hTI _
        (fun i => semPi_level (Nat.le_of_lt huA) (by momega) _ _ _) hDenI' fun i =>
          denotes_pi_of (Nat.le_of_lt huA) (by momega : max W.uB W.uI ≤ 3) (TA i) (hTA i) _
            (fun a => semPi_level (Nat.le_of_lt huB) (by momega) _ _ _) (hDenAppA i) fun a =>
              denotes_arr_of (Nat.le_of_lt huB) huI (TB i a) (hTB i a) TI hTI (hDenAppB i a) (denotes_shift2.mp hDenI'))
  let ⟨vri, ⟨hDenri⟩⟩ := valAt svri hρ hTyri
  let Bnd := mkIWBundle W.stage W.uI W.uA W.uB huI huA huB vI vA vkf vrf vhi vB vri
  ⟨Bnd, ⟨IWEnvOk.ofDescOk hDenI hDenA hDenkf hDenrf hDenhi hDenB hDenri
    (mkIWBundle_ok W.stage W.uI W.uA W.uB huI huA huB vI vA vkf vrf vhi vB vri)⟩⟩

/-! ## 3. Mutual Constructive Soundness (`CtxOk`, `AxArgsOk` [All 30], `HasType`, `Conv`) -/

mutual

def soundness_ctx : {Γ : Ctx} → CtxOk Γ → SemCtxOk Γ
  | _, .nil => PUnit.unit
  | _, .cons _ _ _ => PUnit.unit

def soundness_ax : {Γ : Ctx} → {w : Nat} → {op : AxOp} → {args : Fin op.arity → Tm} →
    AxArgsOk Γ w op args → SemAxOk Γ w op args
  | _, w, _, args, .binRecF hw hP hb hst hg hnz => fun ρ hρ =>
      have hw3 : w ≤ 3 := Nat.le_of_lt hw
      have hTyP : TyInterp ρ (Tm.arr 0 (w + 1) .Word64 (.Sort .F w))
          (semPi 0 (w + 1) semW64 rfl (fun _ => semSort w)) :=
        tyInterp_of_encode (by momega : max 0 (w + 1) ≤ 3)
          (denotes_arr_of (Nat.zero_le 3) (by momega : w + 1 ≤ 3) semW64 rfl (semSort w) (semSort_level hw3)
            denW64 (denSort .F hw))
      let ⟨vP, ⟨hDenP⟩⟩ := valAt (soundness_typing hP) hρ hTyP
      let Pfn := w64Motive w hw vP
      let hPfn := w64Motive_level w hw vP
      let ⟨vb, ⟨hDenb⟩⟩ := valAt (soundness_typing hb) hρ (tyInterp_of_encode hw3 (denotes_w64App (s := .F) hw hDenP (g := .W64Lit 0) (vg := 0) rfl))
      let ⟨vst, ⟨hDenst⟩⟩ := valAt (soundness_typing hst) hρ (tyInterp_of_encode hw3 (denotes_w64BinStepTy (s := .F) hw hDenP))
      let ⟨vg, ⟨hDeng⟩⟩ := valAt (soundness_typing hg) hρ tyInterp_w64
      have hEqG : Denotes ρ (Tm.w64Eq (args 3) (.W64Lit 0)) (boolDyn (w64_eq vg.down 0)) := ⟨vg.down, 0, hDeng, rfl, rfl⟩
      let ⟨vnz, ⟨hDennz⟩⟩ := valAt (soundness_typing hnz) hρ (tyInterp_eq0_bool hEqG rfl)
      let hnzP : w64_eq vg.down 0 = false := ULift.up.inj (unpackEq (Nat.zero_le 3) semBool vnz)
      let lhs := semW64BinRec w hw Pfn hPfn vb vst vg.down
      let rhs := unpackW64BinStep w hw Pfn hPfn vst vg.down hnzP (semW64BinRec w hw Pfn hPfn vb vst (w64_shr vg.down 1))
      let T := semEq w (Pfn vg.down) lhs rhs
      let v : T.Dom := packEq hw3 (Pfn vg.down)
        (Silicon.OP_AX_W64_BIN_REC_STEP_F (fun x => (Pfn x).Dom) vb (unpackW64BinStep w hw Pfn hPfn vst) vg.down hnzP)
      ⟨T, v, ⟨by
        have hL : Denotes ρ (.W64BinRec w (args 0) (args 1) (args 2) (args 3)) ⟨Pfn vg.down, lhs⟩ :=
          ⟨hw, vP, hDenP, vb, vst, vg.down, hDenb, hDenst, hDeng, rfl⟩
        have hR := denotes_w64BinStepRHS (s := .F) hw hDenP hDenb hDenst hDeng hDennz
        have hPG := denotes_w64App (s := .F) hw hDenP hDeng
        have hId : Denotes ρ (Tm.axResultTy w .OP_AX_W64_BIN_REC_STEP_F args)
            ⟨semSort w, encodeTy w hw3 T (semEq_level hw3 _ lhs rhs)⟩ := by
          unfold w64Motive at hPG
          rw [encodeTy_decodeTy hw3] at hPG
          exact ⟨hw3, _, lhs, rhs, hPG, hL, hR, rfl⟩
        exact tyInterp_of_encode hw3 hId,
        ⟨fun i => match i with
          | ⟨0, _⟩ => ⟨semPi 0 (w + 1) semW64 rfl (fun _ => semSort w), vP⟩
          | ⟨1, _⟩ => ⟨Pfn 0, vb⟩
          | ⟨2, _⟩ => ⟨semW64BinStepTy w hw Pfn hPfn, vst⟩
          | ⟨3, _⟩ => w64Dyn vg.down
          | ⟨4, _⟩ => ⟨semEq 0 semBool (ULift.up (w64_eq vg.down 0)) (ULift.up false), vnz⟩,
         fun i => match i with
          | ⟨0, _⟩ => hDenP | ⟨1, _⟩ => hDenb | ⟨2, _⟩ => hDenst | ⟨3, _⟩ => hDeng | ⟨4, _⟩ => hDennz,
         ⟨hw, vP, rfl, vb, vst, vg.down, vnz, rfl, rfl, rfl, rfl, rfl⟩⟩⟩⟩
  | _, w, _, args, .binRecS hw hP hb hst hg hnz => fun ρ hρ =>
      have hw3 : w ≤ 3 := Nat.le_of_lt hw
      have hTyP : TyInterp ρ (Tm.arr 0 (w + 1) .Word64 (.Sort .S w))
          (semPi 0 (w + 1) semW64 rfl (fun _ => semSort w)) :=
        tyInterp_of_encode (by momega : max 0 (w + 1) ≤ 3)
          (denotes_arr_of (Nat.zero_le 3) (by momega : w + 1 ≤ 3) semW64 rfl (semSort w) (semSort_level hw3)
            denW64 (denSort .S hw))
      let ⟨vP, ⟨hDenP⟩⟩ := valAt (soundness_typing hP) hρ hTyP
      let Pfn := w64Motive w hw vP
      let hPfn := w64Motive_level w hw vP
      let ⟨vb, ⟨hDenb⟩⟩ := valAt (soundness_typing hb) hρ (tyInterp_of_encode hw3 (denotes_w64App (s := .S) hw hDenP (g := .W64Lit 0) (vg := 0) rfl))
      let ⟨vst, ⟨hDenst⟩⟩ := valAt (soundness_typing hst) hρ (tyInterp_of_encode hw3 (denotes_w64BinStepTy (s := .S) hw hDenP))
      let ⟨vg, ⟨hDeng⟩⟩ := valAt (soundness_typing hg) hρ tyInterp_w64
      have hEqG : Denotes ρ (Tm.w64Eq (args 3) (.W64Lit 0)) (boolDyn (w64_eq vg.down 0)) := ⟨vg.down, 0, hDeng, rfl, rfl⟩
      let ⟨vnz, ⟨hDennz⟩⟩ := valAt (soundness_typing hnz) hρ (tyInterp_eq0_bool hEqG rfl)
      let hnzP : w64_eq vg.down 0 = false := ULift.up.inj (unpackEq (Nat.zero_le 3) semBool vnz)
      let lhs := semW64BinRec w hw Pfn hPfn vb vst vg.down
      let rhs := unpackW64BinStep w hw Pfn hPfn vst vg.down hnzP (semW64BinRec w hw Pfn hPfn vb vst (w64_shr vg.down 1))
      let T := semEq w (Pfn vg.down) lhs rhs
      let v : T.Dom := packEq hw3 (Pfn vg.down)
        (Silicon.OP_AX_W64_BIN_REC_STEP_S (fun x => (Pfn x).Dom) vb (unpackW64BinStep w hw Pfn hPfn vst) vg.down hnzP)
      ⟨T, v, ⟨by
        have hL : Denotes ρ (.W64BinRec w (args 0) (args 1) (args 2) (args 3)) ⟨Pfn vg.down, lhs⟩ :=
          ⟨hw, vP, hDenP, vb, vst, vg.down, hDenb, hDenst, hDeng, rfl⟩
        have hR := denotes_w64BinStepRHS (s := .S) hw hDenP hDenb hDenst hDeng hDennz
        have hPG := denotes_w64App (s := .S) hw hDenP hDeng
        have hId : Denotes ρ (Tm.axResultTy w .OP_AX_W64_BIN_REC_STEP_S args)
            ⟨semSort w, encodeTy w hw3 T (semEq_level hw3 _ lhs rhs)⟩ := by
          unfold w64Motive at hPG
          rw [encodeTy_decodeTy hw3] at hPG
          exact ⟨hw3, _, lhs, rhs, hPG, hL, hR, rfl⟩
        exact tyInterp_of_encode hw3 hId,
        ⟨fun i => match i with
          | ⟨0, _⟩ => ⟨semPi 0 (w + 1) semW64 rfl (fun _ => semSort w), vP⟩
          | ⟨1, _⟩ => ⟨Pfn 0, vb⟩
          | ⟨2, _⟩ => ⟨semW64BinStepTy w hw Pfn hPfn, vst⟩
          | ⟨3, _⟩ => w64Dyn vg.down
          | ⟨4, _⟩ => ⟨semEq 0 semBool (ULift.up (w64_eq vg.down 0)) (ULift.up false), vnz⟩,
         fun i => match i with
          | ⟨0, _⟩ => hDenP | ⟨1, _⟩ => hDenb | ⟨2, _⟩ => hDenst | ⟨3, _⟩ => hDeng | ⟨4, _⟩ => hDennz,
         ⟨hw, vP, rfl, vb, vst, vg.down, vnz, rfl, rfl, rfl, rfl, rfl⟩⟩⟩⟩
  | _, _, _, args, .silvmExecStep hp hi hs hg hnz => fun ρ hρ =>
      let ⟨vp, ⟨hDp⟩⟩ := valAt (soundness_typing hp) hρ tyInterp_slice
      let ⟨vi, ⟨hDi⟩⟩ := valAt (soundness_typing hi) hρ tyInterp_slice
      let ⟨vs, ⟨hDs⟩⟩ := valAt (soundness_typing hs) hρ tyInterp_vmState
      let ⟨vg, ⟨hDg⟩⟩ := valAt (soundness_typing hg) hρ tyInterp_w64
      have hEqG : Denotes ρ (Tm.w64Eq (args 3) (.W64Lit 0)) (boolDyn (w64_eq vg.down 0)) := ⟨vg.down, 0, hDg, rfl, rfl⟩
      let ⟨vnz, ⟨hDnz⟩⟩ := valAt (soundness_typing hnz) hρ (tyInterp_eq0_bool hEqG rfl)
      let h := w64_shr vg.down 1
      let s2 := silvm_exec vp.down vi.down (silvm_exec vp.down vi.down vs.down h) h
      let hnzP : w64_eq vg.down 0 = false := ULift.up.inj (unpackEq (Nat.zero_le 3) semBool vnz)
      have hL : Denotes ρ (.SilVMExec (args 0) (args 1) (args 2) (args 3)) (vmDyn (silvm_exec vp.down vi.down vs.down vg.down)) :=
        ⟨vp.down, vi.down, vs.down, vg.down, hDp, hDi, hDs, hDg, rfl⟩
      have hH : Denotes ρ (Tm.w64Shr (args 3) (.W64Lit 1)) (w64Dyn h) := ⟨vg.down, 1, hDg, rfl, rfl⟩
      have hS2 : Denotes ρ (.SilVMExec (args 0) (args 1) (.SilVMExec (args 0) (args 1) (args 2) (Tm.w64Shr (args 3) (.W64Lit 1))) (Tm.w64Shr (args 3) (.W64Lit 1))) (vmDyn s2) :=
        ⟨vp.down, vi.down, _, h, hDp, hDi, ⟨vp.down, vi.down, vs.down, h, hDp, hDi, hDs, hH, rfl⟩, hH, rfl⟩
      have hStep : Denotes ρ (.SilVMStep (args 0) (args 1) (.SilVMExec (args 0) (args 1) (.SilVMExec (args 0) (args 1) (args 2) (Tm.w64Shr (args 3) (.W64Lit 1))) (Tm.w64Shr (args 3) (.W64Lit 1))))
          (vmDyn (silvm_step vp.down vi.down s2)) :=
        ⟨vp.down, vi.down, s2, hDp, hDi, hS2, rfl⟩
      have hR : Denotes ρ (Tm.boolIte0 .VmState _ _ (Tm.w64Bit (args 3) (.W64Lit 0)))
          (vmDyn (if w64_bit vg.down 0 then silvm_step vp.down vi.down s2 else s2)) :=
        denotes_boolIte0_up denVm hS2 hStep ⟨vg.down, 0, hDg, rfl, rfl⟩
      ⟨_, packEq (Nat.zero_le 3) semVmState (congrArg ULift.up (Silicon.OP_AX_SILVM_EXEC_STEP vp.down vi.down vs.down vg.down hnzP)),
       ⟨tyInterp_eq0_vm hL hR,
        ⟨fun i => match i with | ⟨0, _⟩ => sliceDyn vp.down | ⟨1, _⟩ => sliceDyn vi.down | ⟨2, _⟩ => vmDyn vs.down | ⟨3, _⟩ => w64Dyn vg.down | ⟨4, _⟩ => ⟨_, vnz⟩,
         fun i => match i with | ⟨0, _⟩ => hDp | ⟨1, _⟩ => hDi | ⟨2, _⟩ => hDs | ⟨3, _⟩ => hDg | ⟨4, _⟩ => hDnz,
         ⟨rfl, vp.down, vi.down, vs.down, vg.down, vnz, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩⟩
  | _, _, _, args, .vmStateEta hs => fun ρ hρ =>
      let ⟨vs, ⟨hDs⟩⟩ := valAt (soundness_typing hs) hρ tyInterp_vmState
      have hL : Denotes ρ (.MkVmState (.VmPc (args 0)) (.VmStatus (args 0)) (fun k => .VmReg k (args 0)) (.VmMem (args 0)))
          (vmDyn (mk_vm_state (vm_pc vs.down) (vm_status vs.down) (fun k => vm_reg k vs.down) (vm_mem vs.down))) :=
        ⟨vm_pc vs.down, vm_status vs.down, fun k => vm_reg k vs.down, vm_mem vs.down,
         ⟨vs.down, hDs, rfl⟩, ⟨vs.down, hDs, rfl⟩, fun k => ⟨vs.down, hDs, rfl⟩, ⟨vs.down, hDs, rfl⟩, rfl⟩
      ⟨_, packEq (Nat.zero_le 3) semVmState (congrArg ULift.up (Silicon.OP_AX_VM_STATE_ETA vs.down)),
       ⟨tyInterp_eq0_vm hL hDs, ⟨fun _ => vmDyn vs.down, fun i => match i with | ⟨0, _⟩ => hDs, ⟨rfl, vs.down, rfl, rfl⟩⟩⟩⟩
  | _, _, _, args, .w64Ext ha hb hh => fun ρ hρ =>
      let ⟨va, ⟨hDa⟩⟩ := valAt (soundness_typing ha) hρ tyInterp_w64
      let ⟨vb, ⟨hDb⟩⟩ := valAt (soundness_typing hb) hρ tyInterp_w64
      let ⟨vh, ⟨hDh⟩⟩ := valAt (soundness_typing hh) hρ (tyInterp_of_encode (Nat.zero_le 3) (denotes_w64ExtHypTy hDa hDb))
      ⟨_, packEq (Nat.zero_le 3) semW64 (congrArg ULift.up (Silicon.OP_AX_W64_EXT va.down vb.down (unpackW64ExtHyp va.down vb.down vh))),
       ⟨tyInterp_eq0_w64 hDa hDb,
        ⟨fun i => match i with | ⟨0, _⟩ => w64Dyn va.down | ⟨1, _⟩ => w64Dyn vb.down | ⟨2, _⟩ => ⟨_, vh⟩,
         fun i => match i with | ⟨0, _⟩ => hDa | ⟨1, _⟩ => hDb | ⟨2, _⟩ => hDh,
         ⟨rfl, va.down, vb.down, vh, rfl, rfl, rfl, rfl⟩⟩⟩⟩
  | _, _, _, args, .sliceLenSet hs hi hv => fun ρ hρ =>
      let ⟨vs, ⟨hDs⟩⟩ := valAt (soundness_typing hs) hρ tyInterp_slice
      let ⟨vi, ⟨hDi⟩⟩ := valAt (soundness_typing hi) hρ tyInterp_w64
      let ⟨vv, ⟨hDv⟩⟩ := valAt (soundness_typing hv) hρ tyInterp_w64
      ⟨_, packEq (Nat.zero_le 3) semW64 (congrArg ULift.up (Silicon.OP_AX_SLICE_LEN_SET vs.down vi.down vv.down)),
       ⟨tyInterp_eq0_w64 ⟨_, ⟨vs.down, vi.down, vv.down, hDs, hDi, hDv, rfl⟩, rfl⟩ ⟨vs.down, hDs, rfl⟩,
        ⟨fun i => match i with | ⟨0, _⟩ => sliceDyn vs.down | ⟨1, _⟩ => w64Dyn vi.down | ⟨2, _⟩ => w64Dyn vv.down,
         fun i => match i with | ⟨0, _⟩ => hDs | ⟨1, _⟩ => hDi | ⟨2, _⟩ => hDv,
         ⟨rfl, vs.down, vi.down, vv.down, rfl, rfl, rfl, rfl⟩⟩⟩⟩
  | _, _, _, args, .sliceGetSetEq hs hi hv hlt => fun ρ hρ =>
      let ⟨vs, ⟨hDs⟩⟩ := valAt (soundness_typing hs) hρ tyInterp_slice
      let ⟨vi, ⟨hDi⟩⟩ := valAt (soundness_typing hi) hρ tyInterp_w64
      let ⟨vv, ⟨hDv⟩⟩ := valAt (soundness_typing hv) hρ tyInterp_w64
      let ⟨vlt, ⟨hDlt⟩⟩ := valAt (soundness_typing hlt) hρ (tyInterp_eq0_bool ⟨vi.down, slice_len vs.down, hDi, ⟨vs.down, hDs, rfl⟩, rfl⟩ rfl)
      ⟨_, packEq (Nat.zero_le 3) semW64 (congrArg ULift.up (Silicon.OP_AX_SLICE_GET_SET_EQ vs.down vi.down vv.down (ULift.up.inj (unpackEq (Nat.zero_le 3) semBool vlt)))),
       ⟨tyInterp_eq0_w64 ⟨_, vi.down, ⟨vs.down, vi.down, vv.down, hDs, hDi, hDv, rfl⟩, hDi, rfl⟩ hDv,
        ⟨fun i => match i with | ⟨0, _⟩ => sliceDyn vs.down | ⟨1, _⟩ => w64Dyn vi.down | ⟨2, _⟩ => w64Dyn vv.down | ⟨3, _⟩ => ⟨_, vlt⟩,
         fun i => match i with | ⟨0, _⟩ => hDs | ⟨1, _⟩ => hDi | ⟨2, _⟩ => hDv | ⟨3, _⟩ => hDlt,
         ⟨rfl, vs.down, vi.down, vv.down, vlt, rfl, rfl, rfl, rfl, rfl⟩⟩⟩⟩
  | _, _, _, args, .sliceGetSetNe hs hi hj hv hne => fun ρ hρ =>
      let ⟨vs, ⟨hDs⟩⟩ := valAt (soundness_typing hs) hρ tyInterp_slice
      let ⟨vi, ⟨hDi⟩⟩ := valAt (soundness_typing hi) hρ tyInterp_w64
      let ⟨vj, ⟨hDj⟩⟩ := valAt (soundness_typing hj) hρ tyInterp_w64
      let ⟨vv, ⟨hDv⟩⟩ := valAt (soundness_typing hv) hρ tyInterp_w64
      let ⟨vne, ⟨hDne⟩⟩ := valAt (soundness_typing hne) hρ (tyInterp_eq0_bool ⟨vi.down, vj.down, hDi, hDj, rfl⟩ rfl)
      ⟨_, packEq (Nat.zero_le 3) semW64 (congrArg ULift.up (Silicon.OP_AX_SLICE_GET_SET_NE vs.down vi.down vj.down vv.down (ULift.up.inj (unpackEq (Nat.zero_le 3) semBool vne)))),
       ⟨tyInterp_eq0_w64 ⟨_, vj.down, ⟨vs.down, vi.down, vv.down, hDs, hDi, hDv, rfl⟩, hDj, rfl⟩ ⟨vs.down, vj.down, hDs, hDj, rfl⟩,
        ⟨fun i => match i with | ⟨0, _⟩ => sliceDyn vs.down | ⟨1, _⟩ => w64Dyn vi.down | ⟨2, _⟩ => w64Dyn vj.down | ⟨3, _⟩ => w64Dyn vv.down | ⟨4, _⟩ => ⟨_, vne⟩,
         fun i => match i with | ⟨0, _⟩ => hDs | ⟨1, _⟩ => hDi | ⟨2, _⟩ => hDj | ⟨3, _⟩ => hDv | ⟨4, _⟩ => hDne,
         ⟨rfl, vs.down, vi.down, vj.down, vv.down, vne, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩⟩
  | _, _, _, args, .sliceGetOob hs hi hoob => fun ρ hρ =>
      let ⟨vs, ⟨hDs⟩⟩ := valAt (soundness_typing hs) hρ tyInterp_slice
      let ⟨vi, ⟨hDi⟩⟩ := valAt (soundness_typing hi) hρ tyInterp_w64
      let ⟨voob, ⟨hDoob⟩⟩ := valAt (soundness_typing hoob) hρ (tyInterp_eq0_bool ⟨vi.down, slice_len vs.down, hDi, ⟨vs.down, hDs, rfl⟩, rfl⟩ rfl)
      ⟨_, packEq (Nat.zero_le 3) semW64 (congrArg ULift.up (Silicon.OP_AX_SLICE_GET_OOB vs.down vi.down (ULift.up.inj (unpackEq (Nat.zero_le 3) semBool voob)))),
       ⟨tyInterp_eq0_w64 ⟨vs.down, vi.down, hDs, hDi, rfl⟩ rfl,
        ⟨fun i => match i with | ⟨0, _⟩ => sliceDyn vs.down | ⟨1, _⟩ => w64Dyn vi.down | ⟨2, _⟩ => ⟨_, voob⟩,
         fun i => match i with | ⟨0, _⟩ => hDs | ⟨1, _⟩ => hDi | ⟨2, _⟩ => hDoob,
         ⟨rfl, vs.down, vi.down, voob, rfl, rfl, rfl, rfl⟩⟩⟩⟩
  | _, _, _, args, .sliceSetOob hs hi hv hoob => fun ρ hρ =>
      let ⟨vs, ⟨hDs⟩⟩ := valAt (soundness_typing hs) hρ tyInterp_slice
      let ⟨vi, ⟨hDi⟩⟩ := valAt (soundness_typing hi) hρ tyInterp_w64
      let ⟨vv, ⟨hDv⟩⟩ := valAt (soundness_typing hv) hρ tyInterp_w64
      let ⟨voob, ⟨hDoob⟩⟩ := valAt (soundness_typing hoob) hρ (tyInterp_eq0_bool ⟨vi.down, slice_len vs.down, hDi, ⟨vs.down, hDs, rfl⟩, rfl⟩ rfl)
      ⟨_, packEq (Nat.zero_le 3) semSlice (congrArg ULift.up (Silicon.OP_AX_SLICE_SET_OOB vs.down vi.down vv.down (ULift.up.inj (unpackEq (Nat.zero_le 3) semBool voob)))),
       ⟨tyInterp_eq0_slice ⟨vs.down, vi.down, vv.down, hDs, hDi, hDv, rfl⟩ hDs,
        ⟨fun i => match i with | ⟨0, _⟩ => sliceDyn vs.down | ⟨1, _⟩ => w64Dyn vi.down | ⟨2, _⟩ => w64Dyn vv.down | ⟨3, _⟩ => ⟨_, voob⟩,
         fun i => match i with | ⟨0, _⟩ => hDs | ⟨1, _⟩ => hDi | ⟨2, _⟩ => hDv | ⟨3, _⟩ => hDoob,
         ⟨rfl, vs.down, vi.down, vv.down, voob, rfl, rfl, rfl, rfl, rfl⟩⟩⟩⟩
  | _, _, _, args, .sliceLenZero hn => fun ρ hρ =>
      let ⟨vn, ⟨hDn⟩⟩ := valAt (soundness_typing hn) hρ tyInterp_w64
      let cap : Word64 := BitVec.ofNat 64 SLICE_CAP
      have hR : Denotes ρ (Tm.boolIte0 .Word64 (.W64Lit cap) (args 0) (Tm.w64Lt (args 0) (.W64Lit cap)))
          (w64Dyn (if w64_lt vn.down cap then vn.down else cap)) :=
        denotes_boolIte0_up denW64 rfl hDn ⟨vn.down, cap, hDn, rfl, rfl⟩
      ⟨_, packEq (Nat.zero_le 3) semW64 (congrArg ULift.up (Silicon.OP_AX_SLICE_LEN_ZERO vn.down)),
       ⟨tyInterp_eq0_w64 ⟨_, ⟨vn.down, hDn, rfl⟩, rfl⟩ hR,
        ⟨fun _ => w64Dyn vn.down, fun i => match i with | ⟨0, _⟩ => hDn, ⟨rfl, vn.down, rfl, rfl⟩⟩⟩⟩
  | _, _, _, args, .sliceGetZero hn hi => fun ρ hρ =>
      let ⟨vn, ⟨hDn⟩⟩ := valAt (soundness_typing hn) hρ tyInterp_w64
      let ⟨vi, ⟨hDi⟩⟩ := valAt (soundness_typing hi) hρ tyInterp_w64
      ⟨_, packEq (Nat.zero_le 3) semW64 (congrArg ULift.up (Silicon.OP_AX_SLICE_GET_ZERO vn.down vi.down)),
       ⟨tyInterp_eq0_w64 ⟨_, vi.down, ⟨vn.down, hDn, rfl⟩, hDi, rfl⟩ rfl,
        ⟨fun i => match i with | ⟨0, _⟩ => w64Dyn vn.down | ⟨1, _⟩ => w64Dyn vi.down,
         fun i => match i with | ⟨0, _⟩ => hDn | ⟨1, _⟩ => hDi,
         ⟨rfl, vn.down, vi.down, rfl, rfl, rfl⟩⟩⟩⟩
  | _, _, _, args, .w64AndBit ha hb hk => fun ρ hρ =>
      let ⟨va, ⟨hDa⟩⟩ := valAt (soundness_typing ha) hρ tyInterp_w64
      let ⟨vb, ⟨hDb⟩⟩ := valAt (soundness_typing hb) hρ tyInterp_w64
      let ⟨vk, ⟨hDk⟩⟩ := valAt (soundness_typing hk) hρ tyInterp_w64
      have hR : Denotes ρ (Tm.boolIte0 .Bool .BFalse (Tm.w64Bit (args 1) (args 2)) (Tm.w64Bit (args 0) (args 2)))
          (boolDyn (if w64_bit va.down vk.down then w64_bit vb.down vk.down else false)) :=
        denotes_boolIte0_up denBool rfl ⟨vb.down, vk.down, hDb, hDk, rfl⟩ ⟨va.down, vk.down, hDa, hDk, rfl⟩
      ⟨_, packEq (Nat.zero_le 3) semBool (congrArg ULift.up (Silicon.OP_AX_W64_AND_BIT va.down vb.down vk.down)),
       ⟨tyInterp_eq0_bool ⟨_, vk.down, ⟨va.down, vb.down, hDa, hDb, rfl⟩, hDk, rfl⟩ hR,
        ⟨fun i => match i with | ⟨0, _⟩ => w64Dyn va.down | ⟨1, _⟩ => w64Dyn vb.down | ⟨2, _⟩ => w64Dyn vk.down,
         fun i => match i with | ⟨0, _⟩ => hDa | ⟨1, _⟩ => hDb | ⟨2, _⟩ => hDk,
         ⟨rfl, va.down, vb.down, vk.down, rfl, rfl, rfl, rfl⟩⟩⟩⟩
  | _, _, _, args, .w64OrBit ha hb hk => fun ρ hρ =>
      let ⟨va, ⟨hDa⟩⟩ := valAt (soundness_typing ha) hρ tyInterp_w64
      let ⟨vb, ⟨hDb⟩⟩ := valAt (soundness_typing hb) hρ tyInterp_w64
      let ⟨vk, ⟨hDk⟩⟩ := valAt (soundness_typing hk) hρ tyInterp_w64
      have hR : Denotes ρ (Tm.boolIte0 .Bool (Tm.w64Bit (args 1) (args 2)) .BTrue (Tm.w64Bit (args 0) (args 2)))
          (boolDyn (if w64_bit va.down vk.down then true else w64_bit vb.down vk.down)) :=
        denotes_boolIte0_up denBool ⟨vb.down, vk.down, hDb, hDk, rfl⟩ rfl ⟨va.down, vk.down, hDa, hDk, rfl⟩
      ⟨_, packEq (Nat.zero_le 3) semBool (congrArg ULift.up (Silicon.OP_AX_W64_OR_BIT va.down vb.down vk.down)),
       ⟨tyInterp_eq0_bool ⟨_, vk.down, ⟨va.down, vb.down, hDa, hDb, rfl⟩, hDk, rfl⟩ hR,
        ⟨fun i => match i with | ⟨0, _⟩ => w64Dyn va.down | ⟨1, _⟩ => w64Dyn vb.down | ⟨2, _⟩ => w64Dyn vk.down,
         fun i => match i with | ⟨0, _⟩ => hDa | ⟨1, _⟩ => hDb | ⟨2, _⟩ => hDk,
         ⟨rfl, va.down, vb.down, vk.down, rfl, rfl, rfl, rfl⟩⟩⟩⟩
  | _, _, _, args, .w64XorBit ha hb hk => fun ρ hρ =>
      let ⟨va, ⟨hDa⟩⟩ := valAt (soundness_typing ha) hρ tyInterp_w64
      let ⟨vb, ⟨hDb⟩⟩ := valAt (soundness_typing hb) hρ tyInterp_w64
      let ⟨vk, ⟨hDk⟩⟩ := valAt (soundness_typing hk) hρ tyInterp_w64
      have hNotB : Denotes ρ (Tm.boolIte0 .Bool .BTrue .BFalse (Tm.w64Bit (args 1) (args 2)))
          (boolDyn (if w64_bit vb.down vk.down then false else true)) :=
        denotes_boolIte0_up denBool rfl rfl ⟨vb.down, vk.down, hDb, hDk, rfl⟩
      have hR : Denotes ρ (Tm.boolIte0 .Bool (Tm.w64Bit (args 1) (args 2)) (Tm.boolIte0 .Bool .BTrue .BFalse (Tm.w64Bit (args 1) (args 2))) (Tm.w64Bit (args 0) (args 2)))
          (boolDyn (if w64_bit va.down vk.down then (if w64_bit vb.down vk.down then false else true) else w64_bit vb.down vk.down)) :=
        denotes_boolIte0_up denBool ⟨vb.down, vk.down, hDb, hDk, rfl⟩ hNotB ⟨va.down, vk.down, hDa, hDk, rfl⟩
      ⟨_, packEq (Nat.zero_le 3) semBool (congrArg ULift.up (Silicon.OP_AX_W64_XOR_BIT va.down vb.down vk.down)),
       ⟨tyInterp_eq0_bool ⟨_, vk.down, ⟨va.down, vb.down, hDa, hDb, rfl⟩, hDk, rfl⟩ hR,
        ⟨fun i => match i with | ⟨0, _⟩ => w64Dyn va.down | ⟨1, _⟩ => w64Dyn vb.down | ⟨2, _⟩ => w64Dyn vk.down,
         fun i => match i with | ⟨0, _⟩ => hDa | ⟨1, _⟩ => hDb | ⟨2, _⟩ => hDk,
         ⟨rfl, va.down, vb.down, vk.down, rfl, rfl, rfl, rfl⟩⟩⟩⟩
  | _, _, _, args, .w64ShlBit ha hs hk => fun ρ hρ =>
      let ⟨va, ⟨hDa⟩⟩ := valAt (soundness_typing ha) hρ tyInterp_w64
      let ⟨vs, ⟨hDs⟩⟩ := valAt (soundness_typing hs) hρ tyInterp_w64
      let ⟨vk, ⟨hDk⟩⟩ := valAt (soundness_typing hk) hρ tyInterp_w64
      have hIn : Denotes ρ (Tm.boolIte0 .Bool (Tm.w64Bit (args 0) (Tm.w64SubLo (args 2) (args 1) (.W64Lit 0))) .BFalse (Tm.w64Lt (args 2) (args 1)))
          (boolDyn (if w64_lt vk.down vs.down then false else w64_bit va.down (w64_sub_lo vk.down vs.down 0))) :=
        denotes_boolIte0_up denBool ⟨va.down, _, hDa, ⟨vk.down, vs.down, 0, hDk, hDs, rfl, rfl⟩, rfl⟩ rfl ⟨vk.down, vs.down, hDk, hDs, rfl⟩
      have hR : Denotes ρ (Tm.boolIte0 .Bool .BFalse _ (Tm.w64Lt (args 2) (.W64Lit 64)))
          (boolDyn (if w64_lt vk.down 64 then (if w64_lt vk.down vs.down then false else w64_bit va.down (w64_sub_lo vk.down vs.down 0)) else false)) :=
        denotes_boolIte0_up denBool rfl hIn ⟨vk.down, 64, hDk, rfl, rfl⟩
      ⟨_, packEq (Nat.zero_le 3) semBool (congrArg ULift.up (Silicon.OP_AX_W64_SHL_BIT va.down vs.down vk.down)),
       ⟨tyInterp_eq0_bool ⟨_, vk.down, ⟨va.down, vs.down, hDa, hDs, rfl⟩, hDk, rfl⟩ hR,
        ⟨fun i => match i with | ⟨0, _⟩ => w64Dyn va.down | ⟨1, _⟩ => w64Dyn vs.down | ⟨2, _⟩ => w64Dyn vk.down,
         fun i => match i with | ⟨0, _⟩ => hDa | ⟨1, _⟩ => hDs | ⟨2, _⟩ => hDk,
         ⟨rfl, va.down, vs.down, vk.down, rfl, rfl, rfl, rfl⟩⟩⟩⟩
  | _, _, _, args, .w64ShrBit ha hs hk => fun ρ hρ =>
      let ⟨va, ⟨hDa⟩⟩ := valAt (soundness_typing ha) hρ tyInterp_w64
      let ⟨vs, ⟨hDs⟩⟩ := valAt (soundness_typing hs) hρ tyInterp_w64
      let ⟨vk, ⟨hDk⟩⟩ := valAt (soundness_typing hk) hρ tyInterp_w64
      have hIn : Denotes ρ (Tm.boolIte0 .Bool .BFalse (Tm.w64Bit (args 0) (Tm.w64AddLo (args 2) (args 1) (.W64Lit 0))) (Tm.w64Lt (args 1) (.W64Lit 64)))
          (boolDyn (if w64_lt vs.down 64 then w64_bit va.down (w64_add_lo vk.down vs.down 0) else false)) :=
        denotes_boolIte0_up denBool rfl ⟨va.down, _, hDa, ⟨vk.down, vs.down, 0, hDk, hDs, rfl, rfl⟩, rfl⟩ ⟨vs.down, 64, hDs, rfl, rfl⟩
      have hR : Denotes ρ (Tm.boolIte0 .Bool .BFalse _ (Tm.w64Lt (args 2) (.W64Lit 64)))
          (boolDyn (if w64_lt vk.down 64 then (if w64_lt vs.down 64 then w64_bit va.down (w64_add_lo vk.down vs.down 0) else false) else false)) :=
        denotes_boolIte0_up denBool rfl hIn ⟨vk.down, 64, hDk, rfl, rfl⟩
      ⟨_, packEq (Nat.zero_le 3) semBool (congrArg ULift.up (Silicon.OP_AX_W64_SHR_BIT va.down vs.down vk.down)),
       ⟨tyInterp_eq0_bool ⟨_, vk.down, ⟨va.down, vs.down, hDa, hDs, rfl⟩, hDk, rfl⟩ hR,
        ⟨fun i => match i with | ⟨0, _⟩ => w64Dyn va.down | ⟨1, _⟩ => w64Dyn vs.down | ⟨2, _⟩ => w64Dyn vk.down,
         fun i => match i with | ⟨0, _⟩ => hDa | ⟨1, _⟩ => hDs | ⟨2, _⟩ => hDk,
         ⟨rfl, va.down, vs.down, vk.down, rfl, rfl, rfl, rfl⟩⟩⟩⟩
  | _, _, _, args, .w64CmovSpec hc hnz hz => fun ρ hρ =>
      let ⟨vc, ⟨hDc⟩⟩ := valAt (soundness_typing hc) hρ tyInterp_w64
      let ⟨vnz, ⟨hDnz⟩⟩ := valAt (soundness_typing hnz) hρ tyInterp_w64
      let ⟨vz, ⟨hDz⟩⟩ := valAt (soundness_typing hz) hρ tyInterp_w64
      have hR : Denotes ρ (Tm.boolIte0 .Word64 (args 1) (args 2) (Tm.w64Eq (args 0) (.W64Lit 0)))
          (w64Dyn (if w64_eq vc.down 0 then vz.down else vnz.down)) :=
        denotes_boolIte0_up denW64 hDnz hDz ⟨vc.down, 0, hDc, rfl, rfl⟩
      ⟨_, packEq (Nat.zero_le 3) semW64 (congrArg ULift.up (Silicon.OP_AX_W64_CMOV_SPEC vc.down vnz.down vz.down)),
       ⟨tyInterp_eq0_w64 ⟨vc.down, vnz.down, vz.down, hDc, hDnz, hDz, rfl⟩ hR,
        ⟨fun i => match i with | ⟨0, _⟩ => w64Dyn vc.down | ⟨1, _⟩ => w64Dyn vnz.down | ⟨2, _⟩ => w64Dyn vz.down,
         fun i => match i with | ⟨0, _⟩ => hDc | ⟨1, _⟩ => hDnz | ⟨2, _⟩ => hDz,
         ⟨rfl, vc.down, vnz.down, vz.down, rfl, rfl, rfl, rfl⟩⟩⟩⟩
  | _, _, _, args, .w64EqRefl ha => fun ρ hρ =>
      let ⟨va, ⟨hDa⟩⟩ := valAt (soundness_typing ha) hρ tyInterp_w64
      ⟨_, packEq (Nat.zero_le 3) semBool (congrArg ULift.up (Silicon.OP_AX_W64_EQ_REFL va.down)),
       ⟨tyInterp_eq0_bool ⟨va.down, va.down, hDa, hDa, rfl⟩ rfl,
        ⟨fun _ => w64Dyn va.down, fun i => match i with | ⟨0, _⟩ => hDa, ⟨rfl, va.down, rfl, rfl⟩⟩⟩⟩
  | _, _, _, args, .w64EqSound ha hb heq => fun ρ hρ =>
      let ⟨va, ⟨hDa⟩⟩ := valAt (soundness_typing ha) hρ tyInterp_w64
      let ⟨vb, ⟨hDb⟩⟩ := valAt (soundness_typing hb) hρ tyInterp_w64
      let ⟨veq, ⟨hDeq⟩⟩ := valAt (soundness_typing heq) hρ (tyInterp_eq0_bool ⟨va.down, vb.down, hDa, hDb, rfl⟩ rfl)
      ⟨_, packEq (Nat.zero_le 3) semW64 (congrArg ULift.up (Silicon.OP_AX_W64_EQ_SOUND va.down vb.down (ULift.up.inj (unpackEq (Nat.zero_le 3) semBool veq)))),
       ⟨tyInterp_eq0_w64 hDa hDb,
        ⟨fun i => match i with | ⟨0, _⟩ => w64Dyn va.down | ⟨1, _⟩ => w64Dyn vb.down | ⟨2, _⟩ => ⟨_, veq⟩,
         fun i => match i with | ⟨0, _⟩ => hDa | ⟨1, _⟩ => hDb | ⟨2, _⟩ => hDeq,
         ⟨rfl, va.down, vb.down, veq, rfl, rfl, rfl, rfl⟩⟩⟩⟩
  | _, _, _, args, .w64LtSpec ha hb => fun ρ hρ =>
      let ⟨va, ⟨hDa⟩⟩ := valAt (soundness_typing ha) hρ tyInterp_w64
      let ⟨vb, ⟨hDb⟩⟩ := valAt (soundness_typing hb) hρ tyInterp_w64
      let sa := w64_shr va.down 1; let sb := w64_shr vb.down 1
      have hSa : Denotes ρ (Tm.w64Shr (args 0) (.W64Lit 1)) (w64Dyn sa) := ⟨va.down, 1, hDa, rfl, rfl⟩
      have hSb : Denotes ρ (Tm.w64Shr (args 1) (.W64Lit 1)) (w64Dyn sb) := ⟨vb.down, 1, hDb, rfl, rfl⟩
      have hI1 : Denotes ρ (Tm.boolIte0 .Bool (Tm.w64Bit (args 1) (.W64Lit 0)) .BFalse (Tm.w64Bit (args 0) (.W64Lit 0)))
          (boolDyn (if w64_bit va.down 0 then false else w64_bit vb.down 0)) :=
        denotes_boolIte0_up denBool ⟨vb.down, 0, hDb, rfl, rfl⟩ rfl ⟨va.down, 0, hDa, rfl, rfl⟩
      have hI2 : Denotes ρ (Tm.boolIte0 .Bool .BFalse _ (Tm.w64Eq (Tm.w64Shr (args 0) (.W64Lit 1)) (Tm.w64Shr (args 1) (.W64Lit 1))))
          (boolDyn (if w64_eq sa sb then (if w64_bit va.down 0 then false else w64_bit vb.down 0) else false)) :=
        denotes_boolIte0_up denBool rfl hI1 ⟨sa, sb, hSa, hSb, rfl⟩
      have hR : Denotes ρ (Tm.boolIte0 .Bool _ .BTrue (Tm.w64Lt (Tm.w64Shr (args 0) (.W64Lit 1)) (Tm.w64Shr (args 1) (.W64Lit 1))))
          (boolDyn (if w64_lt sa sb then true else if w64_eq sa sb then (if w64_bit va.down 0 then false else w64_bit vb.down 0) else false)) :=
        denotes_boolIte0_up denBool hI2 rfl ⟨sa, sb, hSa, hSb, rfl⟩
      ⟨_, packEq (Nat.zero_le 3) semBool (congrArg ULift.up (Silicon.OP_AX_W64_LT_SPEC va.down vb.down)),
       ⟨tyInterp_eq0_bool ⟨va.down, vb.down, hDa, hDb, rfl⟩ hR,
        ⟨fun i => match i with | ⟨0, _⟩ => w64Dyn va.down | ⟨1, _⟩ => w64Dyn vb.down,
         fun i => match i with | ⟨0, _⟩ => hDa | ⟨1, _⟩ => hDb,
         ⟨rfl, va.down, vb.down, rfl, rfl, rfl⟩⟩⟩⟩
  | _, _, _, args, .w64ClzSpec ha => fun ρ hρ =>
      let ⟨va, ⟨hDa⟩⟩ := valAt (soundness_typing ha) hρ tyInterp_w64
      have hR : Denotes ρ (Tm.boolIte0 .Word64 (Tm.w64SubLo (Tm.w64Clz (Tm.w64Shr (args 0) (.W64Lit 1))) (.W64Lit 1) (.W64Lit 0)) (.W64Lit 64) (Tm.w64Eq (args 0) (.W64Lit 0)))
          (w64Dyn (if w64_eq va.down 0 then 64 else w64_sub_lo (w64_clz (w64_shr va.down 1)) 1 0)) :=
        denotes_boolIte0_up denW64 ⟨_, 1, 0, ⟨_, ⟨va.down, 1, hDa, rfl, rfl⟩, rfl⟩, rfl, rfl, rfl⟩ rfl ⟨va.down, 0, hDa, rfl, rfl⟩
      ⟨_, packEq (Nat.zero_le 3) semW64 (congrArg ULift.up (Silicon.OP_AX_W64_CLZ_SPEC va.down)),
       ⟨tyInterp_eq0_w64 ⟨va.down, hDa, rfl⟩ hR,
        ⟨fun _ => w64Dyn va.down, fun i => match i with | ⟨0, _⟩ => hDa, ⟨rfl, va.down, rfl, rfl⟩⟩⟩⟩
  | _, _, _, args, .w64AddLoSpec ha hb hc => fun ρ hρ =>
      let ⟨va, ⟨hDa⟩⟩ := valAt (soundness_typing ha) hρ tyInterp_w64
      let ⟨vb, ⟨hDb⟩⟩ := valAt (soundness_typing hb) hρ tyInterp_w64
      let ⟨vc, ⟨hDc⟩⟩ := valAt (soundness_typing hc) hρ tyInterp_w64
      have ha0 : Denotes ρ (Tm.w64And (args 0) (.W64Lit 1)) (w64Dyn (w64_and va.down 1)) := ⟨va.down, 1, hDa, rfl, rfl⟩
      have hb0 : Denotes ρ (Tm.w64And (args 1) (.W64Lit 1)) (w64Dyn (w64_and vb.down 1)) := ⟨vb.down, 1, hDb, rfl, rfl⟩
      have hc0 : Denotes ρ (Tm.w64And (args 2) (.W64Lit 1)) (w64Dyn (w64_and vc.down 1)) := ⟨vc.down, 1, hDc, rfl, rfl⟩
      have hxab : Denotes ρ (Tm.w64Xor _ _) (w64Dyn (w64_xor (w64_and va.down 1) (w64_and vb.down 1))) := ⟨_, _, ha0, hb0, rfl⟩
      have hs0 : Denotes ρ (Tm.w64Xor _ _) (w64Dyn (w64_xor (w64_xor (w64_and va.down 1) (w64_and vb.down 1)) (w64_and vc.down 1))) := ⟨_, _, hxab, hc0, rfl⟩
      have hc1 : Denotes ρ (Tm.w64Or (Tm.w64And _ _) (Tm.w64And _ _)) (w64Dyn (w64_or (w64_and (w64_and va.down 1) (w64_and vb.down 1)) (w64_and (w64_and vc.down 1) (w64_xor (w64_and va.down 1) (w64_and vb.down 1))))) :=
        ⟨_, _, ⟨_, _, ha0, hb0, rfl⟩, ⟨_, _, hc0, hxab, rfl⟩, rfl⟩
      have hS : Denotes ρ (Tm.w64AddLo (Tm.w64Shr (args 0) (.W64Lit 1)) (Tm.w64Shr (args 1) (.W64Lit 1)) _) _ :=
        ⟨_, _, _, ⟨va.down, 1, hDa, rfl, rfl⟩, ⟨vb.down, 1, hDb, rfl, rfl⟩, hc1, rfl⟩
      ⟨_, packEq (Nat.zero_le 3) semW64 (congrArg ULift.up (Silicon.OP_AX_W64_ADD_LO_SPEC va.down vb.down vc.down)),
       ⟨tyInterp_eq0_w64 ⟨va.down, vb.down, vc.down, hDa, hDb, hDc, rfl⟩ ⟨_, _, ⟨_, 1, hS, rfl, rfl⟩, hs0, rfl⟩,
        ⟨fun i => match i with | ⟨0, _⟩ => w64Dyn va.down | ⟨1, _⟩ => w64Dyn vb.down | ⟨2, _⟩ => w64Dyn vc.down,
         fun i => match i with | ⟨0, _⟩ => hDa | ⟨1, _⟩ => hDb | ⟨2, _⟩ => hDc,
         ⟨rfl, va.down, vb.down, vc.down, rfl, rfl, rfl, rfl⟩⟩⟩⟩
  | _, _, _, args, .w64AddCoutSpec ha hb hc => fun ρ hρ =>
      let ⟨va, ⟨hDa⟩⟩ := valAt (soundness_typing ha) hρ tyInterp_w64
      let ⟨vb, ⟨hDb⟩⟩ := valAt (soundness_typing hb) hρ tyInterp_w64
      let ⟨vc, ⟨hDc⟩⟩ := valAt (soundness_typing hc) hρ tyInterp_w64
      have ha0 : Denotes ρ (Tm.w64And (args 0) (.W64Lit 1)) (w64Dyn (w64_and va.down 1)) := ⟨va.down, 1, hDa, rfl, rfl⟩
      have hb0 : Denotes ρ (Tm.w64And (args 1) (.W64Lit 1)) (w64Dyn (w64_and vb.down 1)) := ⟨vb.down, 1, hDb, rfl, rfl⟩
      have hc0 : Denotes ρ (Tm.w64And (args 2) (.W64Lit 1)) (w64Dyn (w64_and vc.down 1)) := ⟨vc.down, 1, hDc, rfl, rfl⟩
      have hxab : Denotes ρ (Tm.w64Xor _ _) (w64Dyn (w64_xor (w64_and va.down 1) (w64_and vb.down 1))) := ⟨_, _, ha0, hb0, rfl⟩
      have hc1 : Denotes ρ (Tm.w64Or (Tm.w64And _ _) (Tm.w64And _ _)) _ :=
        ⟨_, _, ⟨_, _, ha0, hb0, rfl⟩, ⟨_, _, hc0, hxab, rfl⟩, rfl⟩
      have hS : Denotes ρ (Tm.w64AddLo (Tm.w64Shr (args 0) (.W64Lit 1)) (Tm.w64Shr (args 1) (.W64Lit 1)) _) _ :=
        ⟨_, _, _, ⟨va.down, 1, hDa, rfl, rfl⟩, ⟨vb.down, 1, hDb, rfl, rfl⟩, hc1, rfl⟩
      ⟨_, packEq (Nat.zero_le 3) semW64 (congrArg ULift.up (Silicon.OP_AX_W64_ADD_COUT_SPEC va.down vb.down vc.down)),
       ⟨tyInterp_eq0_w64 ⟨va.down, vb.down, vc.down, hDa, hDb, hDc, rfl⟩ ⟨_, 63, hS, rfl, rfl⟩,
        ⟨fun i => match i with | ⟨0, _⟩ => w64Dyn va.down | ⟨1, _⟩ => w64Dyn vb.down | ⟨2, _⟩ => w64Dyn vc.down,
         fun i => match i with | ⟨0, _⟩ => hDa | ⟨1, _⟩ => hDb | ⟨2, _⟩ => hDc,
         ⟨rfl, va.down, vb.down, vc.down, rfl, rfl, rfl, rfl⟩⟩⟩⟩
  | _, _, _, args, .w64SubLoSpec ha hb hc => fun ρ hρ =>
      let ⟨va, ⟨hDa⟩⟩ := valAt (soundness_typing ha) hρ tyInterp_w64
      let ⟨vb, ⟨hDb⟩⟩ := valAt (soundness_typing hb) hρ tyInterp_w64
      let ⟨vc, ⟨hDc⟩⟩ := valAt (soundness_typing hc) hρ tyInterp_w64
      have hR : Denotes ρ (Tm.w64AddLo (args 0) (Tm.w64Xor (args 1) (.W64Lit W64_MAX)) (Tm.w64Xor (Tm.w64And (args 2) (.W64Lit 1)) (.W64Lit 1)))
          (w64Dyn (w64_add_lo va.down (w64_xor vb.down W64_MAX) (w64_xor (w64_and vc.down 1) 1))) :=
        ⟨va.down, _, _, hDa, ⟨vb.down, W64_MAX, hDb, rfl, rfl⟩, ⟨_, 1, ⟨vc.down, 1, hDc, rfl, rfl⟩, rfl, rfl⟩, rfl⟩
      ⟨_, packEq (Nat.zero_le 3) semW64 (congrArg ULift.up (Silicon.OP_AX_W64_SUB_LO_SPEC va.down vb.down vc.down)),
       ⟨tyInterp_eq0_w64 ⟨va.down, vb.down, vc.down, hDa, hDb, hDc, rfl⟩ hR,
        ⟨fun i => match i with | ⟨0, _⟩ => w64Dyn va.down | ⟨1, _⟩ => w64Dyn vb.down | ⟨2, _⟩ => w64Dyn vc.down,
         fun i => match i with | ⟨0, _⟩ => hDa | ⟨1, _⟩ => hDb | ⟨2, _⟩ => hDc,
         ⟨rfl, va.down, vb.down, vc.down, rfl, rfl, rfl, rfl⟩⟩⟩⟩
  | _, _, _, args, .w64SubBoutSpec ha hb hc => fun ρ hρ =>
      let ⟨va, ⟨hDa⟩⟩ := valAt (soundness_typing ha) hρ tyInterp_w64
      let ⟨vb, ⟨hDb⟩⟩ := valAt (soundness_typing hb) hρ tyInterp_w64
      let ⟨vc, ⟨hDc⟩⟩ := valAt (soundness_typing hc) hρ tyInterp_w64
      have hR : Denotes ρ (Tm.w64Xor (Tm.w64AddCout (args 0) (Tm.w64Xor (args 1) (.W64Lit W64_MAX)) (Tm.w64Xor (Tm.w64And (args 2) (.W64Lit 1)) (.W64Lit 1))) (.W64Lit 1))
          (w64Dyn (w64_xor (w64_add_cout va.down (w64_xor vb.down W64_MAX) (w64_xor (w64_and vc.down 1) 1)) 1)) :=
        ⟨_, 1, ⟨va.down, _, _, hDa, ⟨vb.down, W64_MAX, hDb, rfl, rfl⟩, ⟨_, 1, ⟨vc.down, 1, hDc, rfl, rfl⟩, rfl, rfl⟩, rfl⟩, rfl, rfl⟩
      ⟨_, packEq (Nat.zero_le 3) semW64 (congrArg ULift.up (Silicon.OP_AX_W64_SUB_BOUT_SPEC va.down vb.down vc.down)),
       ⟨tyInterp_eq0_w64 ⟨va.down, vb.down, vc.down, hDa, hDb, hDc, rfl⟩ hR,
        ⟨fun i => match i with | ⟨0, _⟩ => w64Dyn va.down | ⟨1, _⟩ => w64Dyn vb.down | ⟨2, _⟩ => w64Dyn vc.down,
         fun i => match i with | ⟨0, _⟩ => hDa | ⟨1, _⟩ => hDb | ⟨2, _⟩ => hDc,
         ⟨rfl, va.down, vb.down, vc.down, rfl, rfl, rfl, rfl⟩⟩⟩⟩
  | _, _, _, args, .w64MulLoSpec ha hb => fun ρ hρ =>
      let ⟨va, ⟨hDa⟩⟩ := valAt (soundness_typing ha) hρ tyInterp_w64
      let ⟨vb, ⟨hDb⟩⟩ := valAt (soundness_typing hb) hρ tyInterp_w64
      let plo := w64_mul_lo (w64_shr va.down 1) vb.down
      let tm := w64_cmov (w64_and va.down 1) vb.down 0
      have hPlo : Denotes ρ (Tm.w64MulLo (Tm.w64Shr (args 0) (.W64Lit 1)) (args 1)) (w64Dyn plo) :=
        ⟨_, vb.down, ⟨va.down, 1, hDa, rfl, rfl⟩, hDb, rfl⟩
      have hTm : Denotes ρ (Tm.w64Cmov (Tm.w64And (args 0) (.W64Lit 1)) (args 1) (.W64Lit 0)) (w64Dyn tm) :=
        ⟨_, vb.down, 0, ⟨va.down, 1, hDa, rfl, rfl⟩, hDb, rfl, rfl⟩
      have hAdd : Denotes ρ (Tm.w64AddLo (Tm.w64Shl _ (.W64Lit 1)) _ (.W64Lit 0))
          (w64Dyn (w64_add_lo (w64_shl plo 1) tm 0)) :=
        ⟨_, tm, 0, ⟨plo, 1, hPlo, rfl, rfl⟩, hTm, rfl, rfl⟩
      have hR : Denotes ρ (Tm.boolIte0 .Word64 _ (.W64Lit 0) (Tm.w64Eq (args 0) (.W64Lit 0)))
          (w64Dyn (if w64_eq va.down 0 then 0 else w64_add_lo (w64_shl plo 1) tm 0)) :=
        denotes_boolIte0_up denW64 hAdd rfl ⟨va.down, 0, hDa, rfl, rfl⟩
      ⟨_, packEq (Nat.zero_le 3) semW64 (congrArg ULift.up (Silicon.OP_AX_W64_MUL_LO_SPEC va.down vb.down)),
       ⟨tyInterp_eq0_w64 ⟨va.down, vb.down, hDa, hDb, rfl⟩ hR,
        ⟨fun i => match i with | ⟨0, _⟩ => w64Dyn va.down | ⟨1, _⟩ => w64Dyn vb.down,
         fun i => match i with | ⟨0, _⟩ => hDa | ⟨1, _⟩ => hDb,
         ⟨rfl, va.down, vb.down, rfl, rfl, rfl⟩⟩⟩⟩
  | _, _, _, args, .w64MulHiSpec ha hb => fun ρ hρ =>
      let ⟨va, ⟨hDa⟩⟩ := valAt (soundness_typing ha) hρ tyInterp_w64
      let ⟨vb, ⟨hDb⟩⟩ := valAt (soundness_typing hb) hρ tyInterp_w64
      let ha0 := w64_shr va.down 1
      let plo := w64_mul_lo ha0 vb.down; let phi := w64_mul_hi ha0 vb.down
      let sh := w64_shl plo 1; let tm := w64_cmov (w64_and va.down 1) vb.down 0
      let hi := w64_or (w64_shl phi 1) (w64_shr plo 63)
      let clo := w64_add_cout sh tm 0
      have hHa : Denotes ρ (Tm.w64Shr (args 0) (.W64Lit 1)) (w64Dyn ha0) := ⟨va.down, 1, hDa, rfl, rfl⟩
      have hPlo : Denotes ρ (Tm.w64MulLo _ (args 1)) (w64Dyn plo) := ⟨ha0, vb.down, hHa, hDb, rfl⟩
      have hPhi : Denotes ρ (Tm.w64MulHi _ (args 1)) (w64Dyn phi) := ⟨ha0, vb.down, hHa, hDb, rfl⟩
      have hSh : Denotes ρ (Tm.w64Shl _ (.W64Lit 1)) (w64Dyn sh) := ⟨plo, 1, hPlo, rfl, rfl⟩
      have hTm : Denotes ρ (Tm.w64Cmov (Tm.w64And (args 0) (.W64Lit 1)) (args 1) (.W64Lit 0)) (w64Dyn tm) :=
        ⟨_, vb.down, 0, ⟨va.down, 1, hDa, rfl, rfl⟩, hDb, rfl, rfl⟩
      have hHi : Denotes ρ (Tm.w64Or (Tm.w64Shl _ (.W64Lit 1)) (Tm.w64Shr _ (.W64Lit 63))) (w64Dyn hi) :=
        ⟨_, _, ⟨phi, 1, hPhi, rfl, rfl⟩, ⟨plo, 63, hPlo, rfl, rfl⟩, rfl⟩
      have hClo : Denotes ρ (Tm.w64AddCout _ _ (.W64Lit 0)) (w64Dyn clo) := ⟨sh, tm, 0, hSh, hTm, rfl, rfl⟩
      have hAdd : Denotes ρ (Tm.w64AddLo _ _ (.W64Lit 0)) (w64Dyn (w64_add_lo hi clo 0)) :=
        ⟨hi, clo, 0, hHi, hClo, rfl, rfl⟩
      have hR : Denotes ρ (Tm.boolIte0 .Word64 _ (.W64Lit 0) (Tm.w64Eq (args 0) (.W64Lit 0)))
          (w64Dyn (if w64_eq va.down 0 then 0 else w64_add_lo hi clo 0)) :=
        denotes_boolIte0_up denW64 hAdd rfl ⟨va.down, 0, hDa, rfl, rfl⟩
      ⟨_, packEq (Nat.zero_le 3) semW64 (congrArg ULift.up (Silicon.OP_AX_W64_MUL_HI_SPEC va.down vb.down)),
       ⟨tyInterp_eq0_w64 ⟨va.down, vb.down, hDa, hDb, rfl⟩ hR,
        ⟨fun i => match i with | ⟨0, _⟩ => w64Dyn va.down | ⟨1, _⟩ => w64Dyn vb.down,
         fun i => match i with | ⟨0, _⟩ => hDa | ⟨1, _⟩ => hDb,
         ⟨rfl, va.down, vb.down, rfl, rfl, rfl⟩⟩⟩⟩
  | _, _, _, args, .w64ClmulLoSpec ha hb => fun ρ hρ =>
      let ⟨va, ⟨hDa⟩⟩ := valAt (soundness_typing ha) hρ tyInterp_w64
      let ⟨vb, ⟨hDb⟩⟩ := valAt (soundness_typing hb) hρ tyInterp_w64
      let plo := w64_clmul_lo (w64_shr va.down 1) vb.down
      let tm := w64_cmov (w64_and va.down 1) vb.down 0
      have hPlo : Denotes ρ (Tm.w64ClmulLo (Tm.w64Shr (args 0) (.W64Lit 1)) (args 1)) (w64Dyn plo) :=
        ⟨_, vb.down, ⟨va.down, 1, hDa, rfl, rfl⟩, hDb, rfl⟩
      have hTm : Denotes ρ (Tm.w64Cmov (Tm.w64And (args 0) (.W64Lit 1)) (args 1) (.W64Lit 0)) (w64Dyn tm) :=
        ⟨_, vb.down, 0, ⟨va.down, 1, hDa, rfl, rfl⟩, hDb, rfl, rfl⟩
      have hXor : Denotes ρ (Tm.w64Xor (Tm.w64Shl _ (.W64Lit 1)) _) (w64Dyn (w64_xor (w64_shl plo 1) tm)) :=
        ⟨_, tm, ⟨plo, 1, hPlo, rfl, rfl⟩, hTm, rfl⟩
      have hR : Denotes ρ (Tm.boolIte0 .Word64 _ (.W64Lit 0) (Tm.w64Eq (args 0) (.W64Lit 0)))
          (w64Dyn (if w64_eq va.down 0 then 0 else w64_xor (w64_shl plo 1) tm)) :=
        denotes_boolIte0_up denW64 hXor rfl ⟨va.down, 0, hDa, rfl, rfl⟩
      ⟨_, packEq (Nat.zero_le 3) semW64 (congrArg ULift.up (Silicon.OP_AX_W64_CLMUL_LO_SPEC va.down vb.down)),
       ⟨tyInterp_eq0_w64 ⟨va.down, vb.down, hDa, hDb, rfl⟩ hR,
        ⟨fun i => match i with | ⟨0, _⟩ => w64Dyn va.down | ⟨1, _⟩ => w64Dyn vb.down,
         fun i => match i with | ⟨0, _⟩ => hDa | ⟨1, _⟩ => hDb,
         ⟨rfl, va.down, vb.down, rfl, rfl, rfl⟩⟩⟩⟩
  | _, _, _, args, .w64ClmulHiSpec ha hb => fun ρ hρ =>
      let ⟨va, ⟨hDa⟩⟩ := valAt (soundness_typing ha) hρ tyInterp_w64
      let ⟨vb, ⟨hDb⟩⟩ := valAt (soundness_typing hb) hρ tyInterp_w64
      let ha0 := w64_shr va.down 1
      let plo := w64_clmul_lo ha0 vb.down; let phi := w64_clmul_hi ha0 vb.down
      let hi := w64_or (w64_shl phi 1) (w64_shr plo 63)
      have hHa : Denotes ρ (Tm.w64Shr (args 0) (.W64Lit 1)) (w64Dyn ha0) := ⟨va.down, 1, hDa, rfl, rfl⟩
      have hPlo : Denotes ρ (Tm.w64ClmulLo _ (args 1)) (w64Dyn plo) := ⟨ha0, vb.down, hHa, hDb, rfl⟩
      have hPhi : Denotes ρ (Tm.w64ClmulHi _ (args 1)) (w64Dyn phi) := ⟨ha0, vb.down, hHa, hDb, rfl⟩
      have hHi : Denotes ρ (Tm.w64Or (Tm.w64Shl _ (.W64Lit 1)) (Tm.w64Shr _ (.W64Lit 63))) (w64Dyn hi) :=
        ⟨_, _, ⟨phi, 1, hPhi, rfl, rfl⟩, ⟨plo, 63, hPlo, rfl, rfl⟩, rfl⟩
      have hR : Denotes ρ (Tm.boolIte0 .Word64 _ (.W64Lit 0) (Tm.w64Eq (args 0) (.W64Lit 0)))
          (w64Dyn (if w64_eq va.down 0 then 0 else hi)) :=
        denotes_boolIte0_up denW64 hHi rfl ⟨va.down, 0, hDa, rfl, rfl⟩
      ⟨_, packEq (Nat.zero_le 3) semW64 (congrArg ULift.up (Silicon.OP_AX_W64_CLMUL_HI_SPEC va.down vb.down)),
       ⟨tyInterp_eq0_w64 ⟨va.down, vb.down, hDa, hDb, rfl⟩ hR,
        ⟨fun i => match i with | ⟨0, _⟩ => w64Dyn va.down | ⟨1, _⟩ => w64Dyn vb.down,
         fun i => match i with | ⟨0, _⟩ => hDa | ⟨1, _⟩ => hDb,
         ⟨rfl, va.down, vb.down, rfl, rfl, rfl⟩⟩⟩⟩

def soundness_typing : {Γ : Ctx} → {t A : Tm} → HasType Γ t A → SemValid Γ t A
  | _, _, _, .var (k := k) _ hGet => fun ρ hρ =>
      let ⟨d, hOpt⟩ : Σ d : Dyn, PLift (ρ[k]? = some d) :=
        match hEq : ρ[k]? with
        | some d => ⟨d, ⟨rfl⟩⟩
        | none => False.elim (by
            obtain ⟨d, h1, _⟩ := envOk_get hρ hGet
            rw [hEq] at h1; cases h1)
      have hTy : TyInterp ρ _ d.1 := by
        obtain ⟨d', h1, h2⟩ := envOk_get hρ hGet
        rw [hOpt.down] at h1; cases h1; exact h2
      ⟨d.1, d.2, ⟨hTy, hOpt.down⟩⟩
  | _, _, _, .sort (u := u) _ hu => fun _ _ =>
      ⟨semSort (u + 1), encodeTy (u + 1) (by momega) (semSort u) (semSort_level (Nat.le_of_lt hu)),
       ⟨tyInterp_sort (by momega), ⟨hu, rfl⟩⟩⟩
  | _, _, _, .subSort ht hSub => fun ρ hρ =>
      let ⟨T, v, ⟨hTy, hDen⟩⟩ := soundness_typing ht ρ hρ
      ⟨T, v, ⟨by
        rcases hSub with ⟨s, u⟩ | ⟨u⟩
        · exact hTy
        · rcases hTy with ⟨w, hTw⟩
          refine ⟨w, ?_⟩
          unfold TyDenotes at hTw ⊢
          by_cases hw3 : w ≤ 3
          · simp only [hw3, ↓reduceIte] at hTw ⊢
            rcases hTw with ⟨vS, ⟨hlt, hvS⟩, hT⟩
            exact ⟨vS, ⟨hlt, hvS⟩, hT⟩
          · simp only [hw3, ↓reduceIte] at hTw ⊢
            by_cases hw4 : w = 4
            · simp only [hw4, ↓reduceIte] at hTw ⊢
              rcases hTw.1 with h | h <;> cases h
              exact ⟨Or.inr rfl, hTw.2⟩
            · simp only [hw4, ↓reduceIte] at hTw ⊢,
        hDen⟩⟩
  | _, _, _, .conv hu ht hB hConv => fun ρ hρ =>
      let ⟨T, v, ⟨hTyA, hDent⟩⟩ := soundness_typing ht ρ hρ
      let ⟨vAB, ⟨hDA, hDB⟩⟩ := convAt (soundness_conv hConv) hρ (tyInterp_sort hu)
      have hEq : T = decodeTy _ vAB := tyInterp_unique hTyA (tyInterp_of_denotes hu hDA)
      ⟨T, v, ⟨hEq ▸ tyInterp_of_denotes hu hDB, hDent⟩⟩
  | _, _, _, .pi hu1 hu2 hA hB => fun ρ hρ =>
      let ⟨vA, ⟨hDenA⟩⟩ := valAt (soundness_typing hA) hρ (tyInterp_sort hu1)
      let TA := decodeTy _ vA
      have hTyA : TyInterp ρ _ TA := tyInterp_of_denotes hu1 hDenA
      let vBfn : (a : TA.Dom) → Σ vB : (semSort _).Dom, PLift (Denotes (⟨TA, a⟩ :: ρ) _ ⟨semSort _, vB⟩) :=
        fun a => valAt (soundness_typing hB) (EnvOk.cons hρ hTyA) (tyInterp_sort hu2)
      let TB : TA.Dom → SemTy := fun a => decodeTy _ (vBfn a).1
      ⟨semSort (max _ _),
       encodeTy (max _ _) (by momega) (semPi _ _ TA (decodeTy_level hu1 vA) TB) (semPi_level hu1 (by momega) _ _ TB),
       ⟨tyInterp_sort (by momega), ⟨hu1, hu2, vA, TB, hDenA, fun a => ⟨(vBfn a).1, (vBfn a).2.down, rfl⟩, rfl⟩⟩⟩
  | _, _, _, .lam hu1 hu2 hA hB hb => fun ρ hρ =>
      let ⟨vA, ⟨hDenA⟩⟩ := valAt (soundness_typing hA) hρ (tyInterp_sort hu1)
      let TA := decodeTy _ vA
      have hTyA : TyInterp ρ _ TA := tyInterp_of_denotes hu1 hDenA
      let vBfn : (a : TA.Dom) → Σ vB : (semSort _).Dom, PLift (Denotes (⟨TA, a⟩ :: ρ) _ ⟨semSort _, vB⟩) :=
        fun a => valAt (soundness_typing hB) (EnvOk.cons hρ hTyA) (tyInterp_sort hu2)
      let TB : TA.Dom → SemTy := fun a => decodeTy _ (vBfn a).1
      have hTB : ∀ a, (TB a).level = _ := fun a => decodeTy_level hu2 (vBfn a).1
      let fPair : (a : TA.Dom) → Σ v : (TB a).Dom, PLift (Denotes (⟨TA, a⟩ :: ρ) _ ⟨TB a, v⟩) :=
        fun a => valAt (soundness_typing hb) (EnvOk.cons hρ hTyA) (tyInterp_of_denotes hu2 (vBfn a).2.down)
      ⟨semPi _ _ TA (decodeTy_level hu1 vA) TB,
       packPi hu1 (by momega) TA (decodeTy_level hu1 vA) TB hTB (fun a => (fPair a).1),
       ⟨tyInterp_of_encode (by momega : max _ _ ≤ 3) ⟨hu1, hu2, vA, TB, hDenA, fun a => ⟨(vBfn a).1, (vBfn a).2.down, rfl⟩, rfl⟩,
        ⟨hu1, by momega, vA, TB, hTB, fun a => (fPair a).1, hDenA,
         by simp only [show _ ≤ 3 from hu2, ↓reduceDIte]; exact fun a => ⟨(vBfn a).1, (vBfn a).2.down, rfl⟩,
         fun a => (fPair a).2.down, rfl⟩⟩⟩
  | _, _, _, .app hu1 hu2 hA hB hf ha => fun ρ hρ =>
      let ⟨vA, ⟨hDenA⟩⟩ := valAt (soundness_typing hA) hρ (tyInterp_sort hu1)
      let TA := decodeTy _ vA
      have hTyA : TyInterp ρ _ TA := tyInterp_of_denotes hu1 hDenA
      let vBfn : (a : TA.Dom) → Σ vB : (semSort _).Dom, PLift (Denotes (⟨TA, a⟩ :: ρ) _ ⟨semSort _, vB⟩) :=
        fun a => valAt (soundness_typing hB) (EnvOk.cons hρ hTyA) (tyInterp_sort hu2)
      let TB : TA.Dom → SemTy := fun a => decodeTy _ (vBfn a).1
      have hTB : ∀ a, (TB a).level = _ := fun a => decodeTy_level hu2 (vBfn a).1
      have hTyPi : TyInterp ρ (.Pi _ _ _ _) (semPi _ _ TA (decodeTy_level hu1 vA) TB) :=
        tyInterp_of_encode (by momega : max _ _ ≤ 3) ⟨hu1, hu2, vA, TB, hDenA, fun a => ⟨(vBfn a).1, (vBfn a).2.down, rfl⟩, rfl⟩
      let ⟨vf, ⟨hDenf⟩⟩ := valAt (soundness_typing hf) hρ hTyPi
      let ⟨va, ⟨hDena⟩⟩ := valAt (soundness_typing ha) hρ hTyA
      ⟨TB va, unpackPi hu1 (by momega) TA (decodeTy_level hu1 vA) TB hTB vf va,
       ⟨(tyInterp_subst0 hDena).mp (tyInterp_of_denotes hu2 (vBfn va).2.down),
        ⟨hu1, by momega, vA, TB, hTB, vf, va, hDenA,
         by simp only [show _ ≤ 3 from hu2, ↓reduceDIte]; exact fun a => ⟨(vBfn a).1, (vBfn a).2.down, rfl⟩,
         hDenf, hDena, rfl⟩⟩⟩
  | _, _, _, .sigma hu1 hu2 hA hB => fun ρ hρ =>
      let ⟨vA, ⟨hDenA⟩⟩ := valAt (soundness_typing hA) hρ (tyInterp_sort hu1)
      let TA := decodeTy _ vA
      have hTyA : TyInterp ρ _ TA := tyInterp_of_denotes hu1 hDenA
      let vBfn : (a : TA.Dom) → Σ vB : (semSort _).Dom, PLift (Denotes (⟨TA, a⟩ :: ρ) _ ⟨semSort _, vB⟩) :=
        fun a => valAt (soundness_typing hB) (EnvOk.cons hρ hTyA) (tyInterp_sort hu2)
      let TB : TA.Dom → SemTy := fun a => decodeTy _ (vBfn a).1
      ⟨semSort (max _ _),
       encodeTy (max _ _) (by momega) (semSigma _ _ TA (decodeTy_level hu1 vA) TB) (semSigma_level hu1 hu2 _ _ TB),
       ⟨tyInterp_sort (by momega), ⟨hu1, hu2, vA, TB, hDenA, fun a => ⟨(vBfn a).1, (vBfn a).2.down, rfl⟩, rfl⟩⟩⟩
  | _, _, _, .pair hu1 hu2 hA hB ha hb => fun ρ hρ =>
      let ⟨vA, ⟨hDenA⟩⟩ := valAt (soundness_typing hA) hρ (tyInterp_sort hu1)
      let TA := decodeTy _ vA
      have hTyA : TyInterp ρ _ TA := tyInterp_of_denotes hu1 hDenA
      let vBfn : (a : TA.Dom) → Σ vB : (semSort _).Dom, PLift (Denotes (⟨TA, a⟩ :: ρ) _ ⟨semSort _, vB⟩) :=
        fun a => valAt (soundness_typing hB) (EnvOk.cons hρ hTyA) (tyInterp_sort hu2)
      let TB : TA.Dom → SemTy := fun a => decodeTy _ (vBfn a).1
      have hTB : ∀ a, (TB a).level = _ := fun a => decodeTy_level hu2 (vBfn a).1
      let ⟨va, ⟨hDena⟩⟩ := valAt (soundness_typing ha) hρ hTyA
      let ⟨vb, ⟨hDenb⟩⟩ := valAt (soundness_typing hb) hρ ((tyInterp_subst0 hDena).mp (tyInterp_of_denotes hu2 (vBfn va).2.down))
      ⟨semSigma _ _ TA (decodeTy_level hu1 vA) TB,
       packSigma hu1 hu2 TA (decodeTy_level hu1 vA) TB hTB va vb,
       ⟨tyInterp_of_encode (by momega : max _ _ ≤ 3) ⟨hu1, hu2, vA, TB, hDenA, fun a => ⟨(vBfn a).1, (vBfn a).2.down, rfl⟩, rfl⟩,
        ⟨hu1, hu2, vA, TB, hTB, va, vb, hDenA, fun a => ⟨(vBfn a).1, (vBfn a).2.down, rfl⟩, hDena, hDenb, rfl⟩⟩⟩
  | _, _, _, .fst hu1 hu2 hA hB hp => fun ρ hρ =>
      let ⟨vA, ⟨hDenA⟩⟩ := valAt (soundness_typing hA) hρ (tyInterp_sort hu1)
      let TA := decodeTy _ vA
      have hTyA : TyInterp ρ _ TA := tyInterp_of_denotes hu1 hDenA
      let vBfn : (a : TA.Dom) → Σ vB : (semSort _).Dom, PLift (Denotes (⟨TA, a⟩ :: ρ) _ ⟨semSort _, vB⟩) :=
        fun a => valAt (soundness_typing hB) (EnvOk.cons hρ hTyA) (tyInterp_sort hu2)
      let TB : TA.Dom → SemTy := fun a => decodeTy _ (vBfn a).1
      have hTySig : TyInterp ρ (.Sigma _ _ _ _) (semSigma _ _ TA (decodeTy_level hu1 vA) TB) :=
        tyInterp_of_encode (by momega : max _ _ ≤ 3) ⟨hu1, hu2, vA, TB, hDenA, fun a => ⟨(vBfn a).1, (vBfn a).2.down, rfl⟩, rfl⟩
      let ⟨vp, ⟨hDenp⟩⟩ := valAt (soundness_typing hp) hρ hTySig
      ⟨TA, fstSigma hu1 hu2 TA (decodeTy_level hu1 vA) TB vp,
       ⟨hTyA, ⟨hu1, hu2, vA, TB, vp, hDenA, fun a => ⟨(vBfn a).1, (vBfn a).2.down, rfl⟩, hDenp, rfl⟩⟩⟩
  | _, _, _, .snd hu1 hu2 hA hB hp => fun ρ hρ =>
      let ⟨vA, ⟨hDenA⟩⟩ := valAt (soundness_typing hA) hρ (tyInterp_sort hu1)
      let TA := decodeTy _ vA
      have hTyA : TyInterp ρ _ TA := tyInterp_of_denotes hu1 hDenA
      let vBfn : (a : TA.Dom) → Σ vB : (semSort _).Dom, PLift (Denotes (⟨TA, a⟩ :: ρ) _ ⟨semSort _, vB⟩) :=
        fun a => valAt (soundness_typing hB) (EnvOk.cons hρ hTyA) (tyInterp_sort hu2)
      let TB : TA.Dom → SemTy := fun a => decodeTy _ (vBfn a).1
      have hTB : ∀ a, (TB a).level = _ := fun a => decodeTy_level hu2 (vBfn a).1
      have hTySig : TyInterp ρ (.Sigma _ _ _ _) (semSigma _ _ TA (decodeTy_level hu1 vA) TB) :=
        tyInterp_of_encode (by momega : max _ _ ≤ 3) ⟨hu1, hu2, vA, TB, hDenA, fun a => ⟨(vBfn a).1, (vBfn a).2.down, rfl⟩, rfl⟩
      let ⟨vp, ⟨hDenp⟩⟩ := valAt (soundness_typing hp) hρ hTySig
      let va := fstSigma hu1 hu2 TA (decodeTy_level hu1 vA) TB vp
      have hFst : Denotes ρ (.Fst _ _ _ _ _) ⟨TA, va⟩ :=
        ⟨hu1, hu2, vA, TB, vp, hDenA, fun a => ⟨(vBfn a).1, (vBfn a).2.down, rfl⟩, hDenp, rfl⟩
      ⟨TB va, sndSigma hu1 hu2 TA (decodeTy_level hu1 vA) TB hTB vp,
       ⟨(tyInterp_subst0 hFst).mp (tyInterp_of_denotes hu2 (vBfn va).2.down),
        ⟨hu1, hu2, vA, TB, hTB, vp, hDenA, fun a => ⟨(vBfn a).1, (vBfn a).2.down, rfl⟩, hDenp, rfl⟩⟩⟩
  | _, _, _, .lift hu hv hA => fun ρ hρ =>
      let ⟨vA, ⟨hDenA⟩⟩ := valAt (soundness_typing hA) hρ (tyInterp_sort hu)
      ⟨semSort (max _ _),
       encodeTy (max _ _) (by momega) (semLift _ (max _ _) (decodeTy _ vA)) (semLift_level (Nat.le_max_left _ _) (by momega) _),
       ⟨tyInterp_sort (by momega), ⟨hu, hv, vA, hDenA, rfl⟩⟩⟩
  | _, _, _, .liftIntro hu hv hA hx => fun ρ hρ =>
      let ⟨vA, ⟨hDenA⟩⟩ := valAt (soundness_typing hA) hρ (tyInterp_sort hu)
      let ⟨vx, ⟨hDenx⟩⟩ := valAt (soundness_typing hx) hρ (tyInterp_of_denotes hu hDenA)
      ⟨semLift _ (max _ _) (decodeTy _ vA),
       packLift (Nat.le_max_left _ _) (by momega) (decodeTy _ vA) (decodeTy_level hu vA) vx,
       ⟨tyInterp_of_encode (by momega : max _ _ ≤ 3) ⟨hu, hv, vA, hDenA, rfl⟩, ⟨hu, hv, vA, vx, hDenA, hDenx, rfl⟩⟩⟩
  | _, _, _, .liftLower hu hv hA he => fun ρ hρ =>
      let ⟨vA, ⟨hDenA⟩⟩ := valAt (soundness_typing hA) hρ (tyInterp_sort hu)
      let ⟨ve, ⟨hDene⟩⟩ := valAt (soundness_typing he) hρ (tyInterp_of_encode (by momega : max _ _ ≤ 3) ⟨hu, hv, vA, hDenA, rfl⟩)
      ⟨decodeTy _ vA,
       unpackLift (Nat.le_max_left _ _) (by momega) (decodeTy _ vA) (decodeTy_level hu vA) ve,
       ⟨tyInterp_of_denotes hu hDenA, ⟨hu, hv, vA, ve, hDenA, hDene, rfl⟩⟩⟩
  | _, _, _, .empty _ => fun _ _ => ⟨semSort 0, ULift.up PEmpty.{1}, ⟨tyInterp_sort (Nat.zero_le 3), rfl⟩⟩
  | _, _, _, .emptyRec hw hP he => fun ρ hρ =>
      have hw3 : _ ≤ 3 := Nat.le_of_lt hw
      have hTyP : TyInterp ρ (Tm.arr 0 (_ + 1) .Empty (.Sort _ _))
          (semPi 0 (_ + 1) semEmpty rfl (fun _ => semSort _)) :=
        tyInterp_of_encode (by momega : max 0 (_ + 1) ≤ 3)
          (denotes_arr_of (Nat.zero_le 3) (by momega : _ + 1 ≤ 3) semEmpty rfl (semSort _) (semSort_level hw3) denEmpty (denSort _ hw))
      let ⟨vP, ⟨hDenP⟩⟩ := valAt (soundness_typing hP) hρ hTyP
      let ⟨ve, ⟨hDene⟩⟩ := valAt (soundness_typing he) hρ tyInterp_empty
      ⟨emptyMotive _ hw vP ve, PEmpty.elim ve.down,
       ⟨tyInterp_of_encode hw3 (denotes_emptyApp hw hDenP hDene), ⟨hw, vP, ve, hDenP, hDene, rfl⟩⟩⟩
  | _, _, _, .unit _ => fun _ _ => ⟨semSort 0, ULift.up PUnit.{1}, ⟨tyInterp_sort (Nat.zero_le 3), rfl⟩⟩
  | _, _, _, .tt _ => fun _ _ => ⟨semUnit, ULift.up PUnit.unit, ⟨tyInterp_unit, rfl⟩⟩
  | _, _, _, .bool _ => fun _ _ => ⟨semSort 0, ULift.up Bool, ⟨tyInterp_sort (Nat.zero_le 3), rfl⟩⟩
  | _, _, _, .bfalse _ => fun _ _ => ⟨semBool, ULift.up false, ⟨tyInterp_bool, rfl⟩⟩
  | _, _, _, .btrue _ => fun _ _ => ⟨semBool, ULift.up true, ⟨tyInterp_bool, rfl⟩⟩
  | _, _, _, .boolRec hw hP hbf hbt hb => fun ρ hρ =>
      have hw3 : _ ≤ 3 := Nat.le_of_lt hw
      have hTyP : TyInterp ρ (Tm.arr 0 (_ + 1) .Bool (.Sort _ _))
          (semPi 0 (_ + 1) semBool rfl (fun _ => semSort _)) :=
        tyInterp_of_encode (by momega : max 0 (_ + 1) ≤ 3)
          (denotes_arr_of (Nat.zero_le 3) (by momega : _ + 1 ≤ 3) semBool rfl (semSort _) (semSort_level hw3) denBool (denSort _ hw))
      let ⟨vP, ⟨hDenP⟩⟩ := valAt (soundness_typing hP) hρ hTyP
      let ⟨vbf, ⟨hDenbf⟩⟩ := valAt (soundness_typing hbf) hρ (tyInterp_of_encode hw3 (denotes_boolApp hw3 hDenP (b := .BFalse) (vb := false) rfl))
      let ⟨vbt, ⟨hDenbt⟩⟩ := valAt (soundness_typing hbt) hρ (tyInterp_of_encode hw3 (denotes_boolApp hw3 hDenP (b := .BTrue) (vb := true) rfl))
      let ⟨vb, ⟨hDenb⟩⟩ := valAt (soundness_typing hb) hρ tyInterp_bool
      match vb, hDenb with
      | ⟨false⟩, hDenb =>
          ⟨boolMotive _ hw3 vP false, vbf,
           ⟨tyInterp_of_encode hw3 (denotes_boolApp hw3 hDenP hDenb),
            ⟨hw3, vP, hDenP, vbf, vbt, false, hDenbf, hDenbt, hDenb, rfl⟩⟩⟩
      | ⟨true⟩, hDenb =>
          ⟨boolMotive _ hw3 vP true, vbt,
           ⟨tyInterp_of_encode hw3 (denotes_boolApp hw3 hDenP hDenb),
            ⟨hw3, vP, hDenP, vbf, vbt, true, hDenbf, hDenbt, hDenb, rfl⟩⟩⟩
  | _, _, _, .nat _ => fun _ _ => ⟨semSort 0, ULift.up Nat, ⟨tyInterp_sort (Nat.zero_le 3), rfl⟩⟩
  | _, _, _, .zero _ => fun _ _ => ⟨semNat, ULift.up 0, ⟨tyInterp_nat, rfl⟩⟩
  | _, _, _, .succ hn => fun ρ hρ =>
      let ⟨vn, ⟨hDenn⟩⟩ := valAt (soundness_typing hn) hρ tyInterp_nat
      ⟨semNat, ULift.up (vn.down + 1), ⟨tyInterp_nat, ⟨vn.down, hDenn, rfl⟩⟩⟩
  | _, _, _, .natRec hw hP hz hst hn => fun ρ hρ =>
      have hw3 : _ ≤ 3 := Nat.le_of_lt hw
      have hTyP : TyInterp ρ (Tm.arr 0 (_ + 1) .Nat (.Sort _ _))
          (semPi 0 (_ + 1) semNat rfl (fun _ => semSort _)) :=
        tyInterp_of_encode (by momega : max 0 (_ + 1) ≤ 3)
          (denotes_arr_of (Nat.zero_le 3) (by momega : _ + 1 ≤ 3) semNat rfl (semSort _) (semSort_level hw3) denNat (denSort _ hw))
      let ⟨vP, ⟨hDenP⟩⟩ := valAt (soundness_typing hP) hρ hTyP
      let ⟨vz, ⟨hDenz⟩⟩ := valAt (soundness_typing hz) hρ (tyInterp_of_encode hw3 (denotes_natApp hw3 hDenP (n := .Zero) (vn := 0) rfl))
      let ⟨vst, ⟨hDenst⟩⟩ := valAt (soundness_typing hst) hρ (tyInterp_of_encode hw3 (denotes_natStepTy hw3 hDenP))
      let ⟨vn, ⟨hDenn⟩⟩ := valAt (soundness_typing hn) hρ tyInterp_nat
      ⟨natMotive _ hw3 vP vn.down, semNatRec _ hw3 (natMotive _ hw3 vP) (natMotive_level _ hw3 vP) vz vst vn.down,
       ⟨tyInterp_of_encode hw3 (denotes_natApp hw3 hDenP hDenn),
        ⟨hw3, vP, hDenP, vz, vst, vn.down, hDenz, hDenst, hDenn, rfl⟩⟩⟩
  | _, _, _, .iw huI huA huB _ hI hA hkf hrf hhi hB hri hidx => fun ρ hρ =>
      let ⟨Bnd, ⟨hW⟩⟩ := mkIWEnv huI huA huB (soundness_typing hI) (soundness_typing hA) (soundness_typing hkf)
        (soundness_typing hrf) (soundness_typing hhi) (soundness_typing hB) (soundness_typing hri) ρ hρ
      let ⟨vIdx, ⟨hDenIdx⟩⟩ := valAt (soundness_typing hidx) hρ (tyInterp_of_encode Bnd.huI hW.hI)
      ⟨semSort (max Bnd.uA Bnd.uB),
       encodeTy (max Bnd.uA Bnd.uB) Bnd.huW (Bnd.semIWType vIdx) (Bnd.semIWType_level vIdx),
       ⟨by rw [← hW.huW]; exact tyInterp_sort Bnd.huW, hW.denApply hDenIdx⟩⟩
  | _, _, _, .iwIntro huI huA huB _ hI hA hkf hrf hhi hB hri hidx ha hcf hci => fun ρ hρ =>
      let ⟨Bnd, ⟨hW⟩⟩ := mkIWEnv huI huA huB (soundness_typing hI) (soundness_typing hA) (soundness_typing hkf)
        (soundness_typing hrf) (soundness_typing hhi) (soundness_typing hB) (soundness_typing hri) ρ hρ
      let ⟨vIdx, ⟨hDenIdx⟩⟩ := valAt (soundness_typing hidx) hρ (tyInterp_of_encode Bnd.huI hW.hI)
      let ⟨va, ⟨hDena⟩⟩ := valAt (soundness_typing ha) hρ (tyInterp_of_encode (Nat.le_of_lt Bnd.huA) (hW.denAppA _ hDenIdx))
      let ⟨vcf, ⟨hDencf⟩⟩ := valAt (soundness_typing hcf) hρ (tyInterp_of_encode Bnd.huW (hW.denChildrenFin _ hDenIdx hDena))
      let ⟨vci, ⟨hDenci⟩⟩ := valAt (soundness_typing hci) hρ (tyInterp_of_encode Bnd.huW (hW.denChildrenInf _ _ hDenIdx hDena))
      ⟨Bnd.semIWType vIdx, Bnd.iwSup vIdx va vcf vci,
       ⟨tyInterp_of_encode Bnd.huW (hW.denApply hDenIdx), hW.denIntro hDenIdx hDena hDencf hDenci⟩⟩
  | _, _, _, .iwRec (W := W) (sA := sA) (sB := sB) (w := w) huI huA huB hw _ hI hA hkf hrf hhi hB hri hidx hwtm hP hstep => fun ρ hρ =>
      let ⟨Bnd, ⟨hW⟩⟩ := mkIWEnv huI huA huB (soundness_typing hI) (soundness_typing hA) (soundness_typing hkf)
        (soundness_typing hrf) (soundness_typing hhi) (soundness_typing hB) (soundness_typing hri) ρ hρ
      let ⟨vIdx, ⟨hDenIdx⟩⟩ := valAt (soundness_typing hidx) hρ (tyInterp_of_encode Bnd.huI hW.hI)
      let ⟨vx, ⟨hDenx⟩⟩ := valAt (soundness_typing hwtm) hρ (tyInterp_of_encode Bnd.huW (hW.denApply hDenIdx))
      have hTyP : TyInterp ρ (.Pi W.uI (max W.uW (w + 1)) W.I (Tm.arr W.uW (w + 1) ((W.shift 1 0).apply (.Var 0)) (.Sort W.stage w)))
          (semIWMotiveTy Bnd w hw) := by
        have h0 := denotes_pi_of Bnd.huI (by have := Bnd.huA; have := Bnd.huB; momega) Bnd.TI Bnd.hTI
          (fun i => semPi (max Bnd.uA Bnd.uB) (w + 1) (Bnd.semIWType i) (Bnd.semIWType_level i) (fun _ => semSort w))
          (fun i => semPi_level Bnd.huW (by momega) _ _ _) hW.hI fun i =>
            denotes_arr_of Bnd.huW (by momega : w + 1 ≤ 3) (Bnd.semIWType i) (Bnd.semIWType_level i)
              (semSort w) (semSort_level (Nat.le_of_lt hw)) ((hW.shift1 ⟨Bnd.TI, i⟩).denApply denVar0) (denSort W.stage hw)
        rw [← hW.huI, ← hW.huW]
        exact tyInterp_of_encode (by have := Bnd.huI; have := Bnd.huA; have := Bnd.huB; momega) h0
      let ⟨vP, ⟨hDenP⟩⟩ := valAt (soundness_typing hP) hρ hTyP
      let Pfn := iwMotive Bnd w hw vP
      let hPfn := iwMotive_level Bnd w hw vP
      let ⟨vst, ⟨hDenst⟩⟩ := valAt (soundness_typing hstep) hρ
        (tyInterp_of_encode (by have := Bnd.huI; have := Bnd.huA; have := Bnd.huB; momega) (hW.denRecStepTy sA sB hw hDenP))
      ⟨Pfn vIdx vx, Bnd.iwRec hw Pfn hPfn (unpackIWStep Bnd w hw Pfn hPfn vst) vIdx vx,
       ⟨tyInterp_of_encode (Nat.le_of_lt hw) (hW.denAppP hw hDenP hDenIdx hDenx),
        hW.denRec hw hDenIdx hDenP hDenst hDenx⟩⟩
  | _, _, _, .idf hu hA ha hb => fun ρ hρ =>
      let ⟨vA, ⟨hDenA⟩⟩ := valAt (soundness_typing hA) hρ (tyInterp_sort hu)
      let ⟨va, ⟨hDena⟩⟩ := valAt (soundness_typing ha) hρ (tyInterp_of_denotes hu hDenA)
      let ⟨vb, ⟨hDenb⟩⟩ := valAt (soundness_typing hb) hρ (tyInterp_of_denotes hu hDenA)
      ⟨semSort _, encodeTy _ hu (semEq _ (decodeTy _ vA) va vb) (semEq_level hu _ va vb),
       ⟨tyInterp_sort hu, ⟨hu, vA, va, vb, hDenA, hDena, hDenb, rfl⟩⟩⟩
  | _, _, _, .reflF hu hA ha => fun ρ hρ =>
      let ⟨vA, ⟨hDenA⟩⟩ := valAt (soundness_typing hA) hρ (tyInterp_sort hu)
      let ⟨va, ⟨hDena⟩⟩ := valAt (soundness_typing ha) hρ (tyInterp_of_denotes hu hDenA)
      ⟨semEq _ (decodeTy _ vA) va va, packEq hu (decodeTy _ vA) rfl,
       ⟨tyInterp_of_encode hu ⟨hu, vA, va, va, hDenA, hDena, hDena, rfl⟩, ⟨hu, vA, va, hDenA, hDena, rfl⟩⟩⟩
  | _, _, _, .jf hu hw hA ha hP hd hy hp => fun ρ hρ =>
      let ⟨vA, ⟨hDenA⟩⟩ := valAt (soundness_typing hA) hρ (tyInterp_sort hu)
      let ⟨va, ⟨hDena⟩⟩ := valAt (soundness_typing ha) hρ (tyInterp_of_denotes hu hDenA)
      let ⟨vP, ⟨hDenP⟩⟩ := valAt (soundness_typing hP) hρ
        (tyInterp_of_encode (by momega : max _ (max _ (_ + 1)) ≤ 3) (denotes_jMotiveTy hu hw hDenA hDena))
      have hRefl : Denotes ρ (.ReflF _ _ _) ⟨semEq _ (decodeTy _ vA) va va, packEq hu _ rfl⟩ := ⟨hu, vA, va, hDenA, hDena, rfl⟩
      let ⟨vd0, ⟨hDend0⟩⟩ := valAt (soundness_typing hd) hρ
        (tyInterp_of_encode (Nat.le_of_lt hw) (denotes_jfApp hu hw hDenA hDena hDenP hDena hRefl))
      let ⟨vy, ⟨hDeny⟩⟩ := valAt (soundness_typing hy) hρ (tyInterp_of_denotes hu hDenA)
      let ⟨vp, ⟨hDenp⟩⟩ := valAt (soundness_typing hp) hρ (tyInterp_of_encode hu ⟨hu, vA, va, vy, hDenA, hDena, hDeny, rfl⟩)
      ⟨jMotive _ _ hu hw (decodeTy _ vA) (decodeTy_level hu vA) va vP vy vp,
       semJ hu (decodeTy _ vA) va vy (jMotive _ _ hu hw (decodeTy _ vA) (decodeTy_level hu vA) va vP) vd0 vp,
       ⟨tyInterp_of_encode (Nat.le_of_lt hw) (denotes_jfApp hu hw hDenA hDena hDenP hDeny hDenp),
        ⟨hu, hw, vA, va, vP, hDenA, hDena, hDenP, vd0, vy, vp, hDend0, hDeny, hDenp, rfl⟩⟩⟩
  | _, _, _, .eqs hu hA ha hb => fun ρ hρ =>
      let ⟨vA, ⟨hDenA⟩⟩ := valAt (soundness_typing hA) hρ (tyInterp_sort hu)
      let ⟨va, ⟨hDena⟩⟩ := valAt (soundness_typing ha) hρ (tyInterp_of_denotes hu hDenA)
      let ⟨vb, ⟨hDenb⟩⟩ := valAt (soundness_typing hb) hρ (tyInterp_of_denotes hu hDenA)
      ⟨semSort _, encodeTy _ hu (semEq _ (decodeTy _ vA) va vb) (semEq_level hu _ va vb),
       ⟨tyInterp_sort hu, ⟨hu, vA, va, vb, hDenA, hDena, hDenb, rfl⟩⟩⟩
  | _, _, _, .reflS hu hA ha => fun ρ hρ =>
      let ⟨vA, ⟨hDenA⟩⟩ := valAt (soundness_typing hA) hρ (tyInterp_sort hu)
      let ⟨va, ⟨hDena⟩⟩ := valAt (soundness_typing ha) hρ (tyInterp_of_denotes hu hDenA)
      ⟨semEq _ (decodeTy _ vA) va va, packEq hu (decodeTy _ vA) rfl,
       ⟨tyInterp_of_encode hu ⟨hu, vA, va, va, hDenA, hDena, hDena, rfl⟩, ⟨hu, vA, va, hDenA, hDena, rfl⟩⟩⟩
  | _, _, _, .js hu hw hA ha hP hd hy hp => fun ρ hρ =>
      let ⟨vA, ⟨hDenA⟩⟩ := valAt (soundness_typing hA) hρ (tyInterp_sort hu)
      let ⟨va, ⟨hDena⟩⟩ := valAt (soundness_typing ha) hρ (tyInterp_of_denotes hu hDenA)
      let ⟨vP, ⟨hDenP⟩⟩ := valAt (soundness_typing hP) hρ
        (tyInterp_of_encode (by momega : max _ (max _ (_ + 1)) ≤ 3) (denotes_jsMotiveTy hu hw hDenA hDena))
      have hRefl : Denotes ρ (.ReflS _ _ _) ⟨semEq _ (decodeTy _ vA) va va, packEq hu _ rfl⟩ := ⟨hu, vA, va, hDenA, hDena, rfl⟩
      let ⟨vd0, ⟨hDend0⟩⟩ := valAt (soundness_typing hd) hρ
        (tyInterp_of_encode (Nat.le_of_lt hw) (denotes_jsApp hu hw hDenA hDena hDenP hDena hRefl))
      let ⟨vy, ⟨hDeny⟩⟩ := valAt (soundness_typing hy) hρ (tyInterp_of_denotes hu hDenA)
      let ⟨vp, ⟨hDenp⟩⟩ := valAt (soundness_typing hp) hρ (tyInterp_of_encode hu ⟨hu, vA, va, vy, hDenA, hDena, hDeny, rfl⟩)
      ⟨jMotive _ _ hu hw (decodeTy _ vA) (decodeTy_level hu vA) va vP vy vp,
       semJ hu (decodeTy _ vA) va vy (jMotive _ _ hu hw (decodeTy _ vA) (decodeTy_level hu vA) va vP) vd0 vp,
       ⟨tyInterp_of_encode (Nat.le_of_lt hw) (denotes_jsApp hu hw hDenA hDena hDenP hDeny hDenp),
        ⟨hu, hw, vA, va, vP, hDenA, hDena, hDenP, vd0, vy, vp, hDend0, hDeny, hDenp, rfl⟩⟩⟩
  | _, _, _, .ks hu hw hA ha hP hd he => fun ρ hρ =>
      let ⟨vA, ⟨hDenA⟩⟩ := valAt (soundness_typing hA) hρ (tyInterp_sort hu)
      let ⟨va, ⟨hDena⟩⟩ := valAt (soundness_typing ha) hρ (tyInterp_of_denotes hu hDenA)
      let ⟨vP, ⟨hDenP⟩⟩ := valAt (soundness_typing hP) hρ
        (tyInterp_of_encode (by momega : max _ (_ + 1) ≤ 3) (denotes_ksMotiveTy hu hw hDenA hDena))
      have hRefl : Denotes ρ (.ReflS _ _ _) ⟨semEq _ (decodeTy _ vA) va va, packEq hu _ rfl⟩ := ⟨hu, vA, va, hDenA, hDena, rfl⟩
      let ⟨vd0, ⟨hDend0⟩⟩ := valAt (soundness_typing hd) hρ
        (tyInterp_of_encode (Nat.le_of_lt hw) (denotes_ksApp hu hw hDenA hDena hDenP hRefl))
      let ⟨ve, ⟨hDene⟩⟩ := valAt (soundness_typing he) hρ (tyInterp_of_encode hu ⟨hu, vA, va, va, hDenA, hDena, hDena, rfl⟩)
      ⟨kMotive _ _ hu hw (decodeTy _ vA) va vP ve,
       semK hu (decodeTy _ vA) va (kMotive _ _ hu hw (decodeTy _ vA) va vP) vd0 ve,
       ⟨tyInterp_of_encode (Nat.le_of_lt hw) (denotes_ksApp hu hw hDenA hDena hDenP hDene),
        ⟨hu, hw, vA, va, vP, hDenA, hDena, hDenP, vd0, ve, hDend0, hDene, rfl⟩⟩⟩
  | _, _, _, .word64 _ => fun _ _ => ⟨semSort 0, ULift.up Word64, ⟨tyInterp_sort (Nat.zero_le 3), rfl⟩⟩
  | _, _, _, .w64Lit (v := v) _ => fun _ _ => ⟨semW64, ULift.up v, ⟨tyInterp_w64, rfl⟩⟩
  | _, _, _, .wordSlice _ => fun _ _ => ⟨semSort 0, ULift.up WordSlice, ⟨tyInterp_sort (Nat.zero_le 3), rfl⟩⟩
  | _, _, _, .wordSliceLit (ws := ws) _ hl => fun _ _ => ⟨semSlice, ULift.up ⟨ws, hl⟩, ⟨tyInterp_slice, ⟨hl, rfl⟩⟩⟩
  | _, _, _, .vmState _ => fun _ _ => ⟨semSort 0, ULift.up VmState, ⟨tyInterp_sort (Nat.zero_le 3), rfl⟩⟩
  | _, _, _, .mkVmState hpc hst hregs hmem => fun ρ hρ =>
      let ⟨vpc, ⟨hDpc⟩⟩ := valAt (soundness_typing hpc) hρ tyInterp_w64
      let ⟨vst, ⟨hDst⟩⟩ := valAt (soundness_typing hst) hρ tyInterp_w64
      let rPair : (k : Fin 16) → Σ v : semW64.Dom, PLift (Denotes ρ _ ⟨semW64, v⟩) :=
        fun k => valAt (soundness_typing (hregs k)) hρ tyInterp_w64
      let ⟨vmem, ⟨hDmem⟩⟩ := valAt (soundness_typing hmem) hρ tyInterp_slice
      ⟨semVmState, ULift.up (mk_vm_state vpc.down vst.down (fun k => (rPair k).1.down) vmem.down),
       ⟨tyInterp_vmState, ⟨vpc.down, vst.down, fun k => (rPair k).1.down, vmem.down, hDpc, hDst, fun k => (rPair k).2.down, hDmem, rfl⟩⟩⟩
  | _, _, _, .vmPc hs => fun ρ hρ =>
      let ⟨vs, ⟨hDs⟩⟩ := valAt (soundness_typing hs) hρ tyInterp_vmState
      ⟨semW64, ULift.up (vm_pc vs.down), ⟨tyInterp_w64, ⟨vs.down, hDs, rfl⟩⟩⟩
  | _, _, _, .vmStatus hs => fun ρ hρ =>
      let ⟨vs, ⟨hDs⟩⟩ := valAt (soundness_typing hs) hρ tyInterp_vmState
      ⟨semW64, ULift.up (vm_status vs.down), ⟨tyInterp_w64, ⟨vs.down, hDs, rfl⟩⟩⟩
  | _, _, _, .vmReg (k := k) hs => fun ρ hρ =>
      let ⟨vs, ⟨hDs⟩⟩ := valAt (soundness_typing hs) hρ tyInterp_vmState
      ⟨semW64, ULift.up (vm_reg k vs.down), ⟨tyInterp_w64, ⟨vs.down, hDs, rfl⟩⟩⟩
  | _, _, _, .vmMem hs => fun ρ hρ =>
      let ⟨vs, ⟨hDs⟩⟩ := valAt (soundness_typing hs) hρ tyInterp_vmState
      ⟨semSlice, ULift.up (vm_mem vs.down), ⟨tyInterp_slice, ⟨vs.down, hDs, rfl⟩⟩⟩
  | _, _, _, .w64Alu1 (op := op) ha => fun ρ hρ =>
      let ⟨va, ⟨hDa⟩⟩ := valAt (soundness_typing ha) hρ tyInterp_w64
      match op with
      | .clz => ⟨semW64, ULift.up (w64_clz va.down), ⟨tyInterp_w64, ⟨va.down, hDa, rfl⟩⟩⟩
  | _, _, _, .w64Alu2 (op := op) ha hb => fun ρ hρ =>
      let ⟨va, ⟨hDa⟩⟩ := valAt (soundness_typing ha) hρ tyInterp_w64
      let ⟨vb, ⟨hDb⟩⟩ := valAt (soundness_typing hb) hρ tyInterp_w64
      match op with
      | .mulLo   => ⟨semW64, ULift.up (w64_mul_lo va.down vb.down),   ⟨tyInterp_w64, ⟨va.down, vb.down, hDa, hDb, rfl⟩⟩⟩
      | .mulHi   => ⟨semW64, ULift.up (w64_mul_hi va.down vb.down),   ⟨tyInterp_w64, ⟨va.down, vb.down, hDa, hDb, rfl⟩⟩⟩
      | .clmulLo => ⟨semW64, ULift.up (w64_clmul_lo va.down vb.down), ⟨tyInterp_w64, ⟨va.down, vb.down, hDa, hDb, rfl⟩⟩⟩
      | .clmulHi => ⟨semW64, ULift.up (w64_clmul_hi va.down vb.down), ⟨tyInterp_w64, ⟨va.down, vb.down, hDa, hDb, rfl⟩⟩⟩
      | .shl     => ⟨semW64, ULift.up (w64_shl va.down vb.down),      ⟨tyInterp_w64, ⟨va.down, vb.down, hDa, hDb, rfl⟩⟩⟩
      | .shr     => ⟨semW64, ULift.up (w64_shr va.down vb.down),      ⟨tyInterp_w64, ⟨va.down, vb.down, hDa, hDb, rfl⟩⟩⟩
      | .and     => ⟨semW64, ULift.up (w64_and va.down vb.down),      ⟨tyInterp_w64, ⟨va.down, vb.down, hDa, hDb, rfl⟩⟩⟩
      | .or      => ⟨semW64, ULift.up (w64_or va.down vb.down),       ⟨tyInterp_w64, ⟨va.down, vb.down, hDa, hDb, rfl⟩⟩⟩
      | .xor     => ⟨semW64, ULift.up (w64_xor va.down vb.down),      ⟨tyInterp_w64, ⟨va.down, vb.down, hDa, hDb, rfl⟩⟩⟩
      | .eq      => ⟨semBool, ULift.up (w64_eq va.down vb.down),      ⟨tyInterp_bool, ⟨va.down, vb.down, hDa, hDb, rfl⟩⟩⟩
      | .lt      => ⟨semBool, ULift.up (w64_lt va.down vb.down),      ⟨tyInterp_bool, ⟨va.down, vb.down, hDa, hDb, rfl⟩⟩⟩
      | .bit     => ⟨semBool, ULift.up (w64_bit va.down vb.down),     ⟨tyInterp_bool, ⟨va.down, vb.down, hDa, hDb, rfl⟩⟩⟩
  | _, _, _, .w64Alu3 (op := op) ha hb hc => fun ρ hρ =>
      let ⟨va, ⟨hDa⟩⟩ := valAt (soundness_typing ha) hρ tyInterp_w64
      let ⟨vb, ⟨hDb⟩⟩ := valAt (soundness_typing hb) hρ tyInterp_w64
      let ⟨vc, ⟨hDc⟩⟩ := valAt (soundness_typing hc) hρ tyInterp_w64
      match op with
      | .addLo   => ⟨semW64, ULift.up (w64_add_lo va.down vb.down vc.down),   ⟨tyInterp_w64, ⟨va.down, vb.down, vc.down, hDa, hDb, hDc, rfl⟩⟩⟩
      | .addCout => ⟨semW64, ULift.up (w64_add_cout va.down vb.down vc.down), ⟨tyInterp_w64, ⟨va.down, vb.down, vc.down, hDa, hDb, hDc, rfl⟩⟩⟩
      | .subLo   => ⟨semW64, ULift.up (w64_sub_lo va.down vb.down vc.down),   ⟨tyInterp_w64, ⟨va.down, vb.down, vc.down, hDa, hDb, hDc, rfl⟩⟩⟩
      | .subBout => ⟨semW64, ULift.up (w64_sub_bout va.down vb.down vc.down), ⟨tyInterp_w64, ⟨va.down, vb.down, vc.down, hDa, hDb, hDc, rfl⟩⟩⟩
      | .cmov    => ⟨semW64, ULift.up (w64_cmov va.down vb.down vc.down),     ⟨tyInterp_w64, ⟨va.down, vb.down, vc.down, hDa, hDb, hDc, rfl⟩⟩⟩
  | _, _, _, .w64BinRec hw hP hb hst hg => fun ρ hρ =>
      have hw3 : _ ≤ 3 := Nat.le_of_lt hw
      have hTyP : TyInterp ρ (Tm.arr 0 (_ + 1) .Word64 (.Sort _ _))
          (semPi 0 (_ + 1) semW64 rfl (fun _ => semSort _)) :=
        tyInterp_of_encode (by momega : max 0 (_ + 1) ≤ 3)
          (denotes_arr_of (Nat.zero_le 3) (by momega : _ + 1 ≤ 3) semW64 rfl (semSort _) (semSort_level hw3) denW64 (denSort _ hw))
      let ⟨vP, ⟨hDenP⟩⟩ := valAt (soundness_typing hP) hρ hTyP
      let ⟨vb, ⟨hDenb⟩⟩ := valAt (soundness_typing hb) hρ (tyInterp_of_encode hw3 (denotes_w64App hw hDenP (g := .W64Lit 0) (vg := 0) rfl))
      let ⟨vst, ⟨hDenst⟩⟩ := valAt (soundness_typing hst) hρ (tyInterp_of_encode hw3 (denotes_w64BinStepTy hw hDenP))
      let ⟨vg, ⟨hDeng⟩⟩ := valAt (soundness_typing hg) hρ tyInterp_w64
      ⟨w64Motive _ hw vP vg.down, semW64BinRec _ hw (w64Motive _ hw vP) (w64Motive_level _ hw vP) vb vst vg.down,
       ⟨tyInterp_of_encode hw3 (denotes_w64App hw hDenP hDeng),
        ⟨hw, vP, hDenP, vb, vst, vg.down, hDenb, hDenst, hDeng, rfl⟩⟩⟩
  | _, _, _, .sliceLen hs => fun ρ hρ =>
      let ⟨vs, ⟨hDs⟩⟩ := valAt (soundness_typing hs) hρ tyInterp_slice
      ⟨semW64, ULift.up (slice_len vs.down), ⟨tyInterp_w64, ⟨vs.down, hDs, rfl⟩⟩⟩
  | _, _, _, .sliceGet hs hi => fun ρ hρ =>
      let ⟨vs, ⟨hDs⟩⟩ := valAt (soundness_typing hs) hρ tyInterp_slice
      let ⟨vi, ⟨hDi⟩⟩ := valAt (soundness_typing hi) hρ tyInterp_w64
      ⟨semW64, ULift.up (slice_get vs.down vi.down), ⟨tyInterp_w64, ⟨vs.down, vi.down, hDs, hDi, rfl⟩⟩⟩
  | _, _, _, .sliceSet hs hi hv => fun ρ hρ =>
      let ⟨vs, ⟨hDs⟩⟩ := valAt (soundness_typing hs) hρ tyInterp_slice
      let ⟨vi, ⟨hDi⟩⟩ := valAt (soundness_typing hi) hρ tyInterp_w64
      let ⟨vv, ⟨hDv⟩⟩ := valAt (soundness_typing hv) hρ tyInterp_w64
      ⟨semSlice, ULift.up (slice_set vs.down vi.down vv.down), ⟨tyInterp_slice, ⟨vs.down, vi.down, vv.down, hDs, hDi, hDv, rfl⟩⟩⟩
  | _, _, _, .sliceZero hn => fun ρ hρ =>
      let ⟨vn, ⟨hDn⟩⟩ := valAt (soundness_typing hn) hρ tyInterp_w64
      ⟨semSlice, ULift.up (slice_zero vn.down), ⟨tyInterp_slice, ⟨vn.down, hDn, rfl⟩⟩⟩
  | _, _, _, .silvmStep hp hi hs => fun ρ hρ =>
      let ⟨vp, ⟨hDp⟩⟩ := valAt (soundness_typing hp) hρ tyInterp_slice
      let ⟨vi, ⟨hDi⟩⟩ := valAt (soundness_typing hi) hρ tyInterp_slice
      let ⟨vs, ⟨hDs⟩⟩ := valAt (soundness_typing hs) hρ tyInterp_vmState
      ⟨semVmState, ULift.up (silvm_step vp.down vi.down vs.down), ⟨tyInterp_vmState, ⟨vp.down, vi.down, vs.down, hDp, hDi, hDs, rfl⟩⟩⟩
  | _, _, _, .silvmExec hp hi hs hg => fun ρ hρ =>
      let ⟨vp, ⟨hDp⟩⟩ := valAt (soundness_typing hp) hρ tyInterp_slice
      let ⟨vi, ⟨hDi⟩⟩ := valAt (soundness_typing hi) hρ tyInterp_slice
      let ⟨vs, ⟨hDs⟩⟩ := valAt (soundness_typing hs) hρ tyInterp_vmState
      let ⟨vg, ⟨hDg⟩⟩ := valAt (soundness_typing hg) hρ tyInterp_w64
      ⟨semVmState, ULift.up (silvm_exec vp.down vi.down vs.down vg.down), ⟨tyInterp_vmState, ⟨vp.down, vi.down, vs.down, vg.down, hDp, hDi, hDs, hDg, rfl⟩⟩⟩
  | _, _, _, .ax hArgs => soundness_ax hArgs

def soundness_conv : {Γ : Ctx} → {A t1 t2 : Tm} → Conv Γ A t1 t2 → SemConv Γ A t1 t2
  | _, _, _, _, .refl ht => fun ρ hρ =>
      let ⟨T, v, ⟨hTy, hD⟩⟩ := soundness_typing ht ρ hρ
      ⟨T, v, ⟨hTy, hD, hD⟩⟩
  | _, _, _, _, .symm h => fun ρ hρ =>
      let ⟨T, v, ⟨hTy, hD1, hD2⟩⟩ := soundness_conv h ρ hρ
      ⟨T, v, ⟨hTy, hD2, hD1⟩⟩
  | _, _, _, _, .trans h1 h2 => fun ρ hρ =>
      let ⟨T1, v1, ⟨hTy1, hD1, hD2⟩⟩ := soundness_conv h1 ρ hρ
      let ⟨T2, v2, ⟨_, hD2', hD3⟩⟩ := soundness_conv h2 ρ hρ
      have hEq : (⟨T1, v1⟩ : Dyn) = ⟨T2, v2⟩ := denUniq hD2 hD2'
      ⟨T1, v1, ⟨hTy1, hD1, hEq ▸ hD3⟩⟩
  | _, _, _, _, .convTy hu hc _ hAB => fun ρ hρ =>
      let ⟨T, v, ⟨hTyA, hD1, hD2⟩⟩ := soundness_conv hc ρ hρ
      let ⟨vAB, ⟨hDA, hDB⟩⟩ := convAt (soundness_conv hAB) hρ (tyInterp_sort hu)
      have hEq : T = decodeTy _ vAB := tyInterp_unique hTyA (tyInterp_of_denotes hu hDA)
      ⟨T, v, ⟨hEq ▸ tyInterp_of_denotes hu hDB, hD1, hD2⟩⟩
  | _, _, _, _, .etaUnit h1 h2 => fun ρ hρ =>
      let ⟨v1, ⟨hD1⟩⟩ := valAt (soundness_typing h1) hρ tyInterp_unit
      let ⟨v2, ⟨hD2⟩⟩ := valAt (soundness_typing h2) hρ tyInterp_unit
      have hv : v1 = v2 := by rcases v1 with ⟨⟨⟩⟩; rcases v2 with ⟨⟨⟩⟩; rfl
      ⟨semUnit, v1, ⟨tyInterp_unit, hD1, hv ▸ hD2⟩⟩
  | _, _, _, _, .etaPi (A := A) (B := B) (t1 := f1) (t2 := f2) hu1 hu2 hA hB h1 h2 hBody => fun ρ hρ =>
      have hu1' : _ ≤ 3 := hu1
      have hu2' : _ ≤ 3 := hu2
      let ⟨vA, ⟨hDenA⟩⟩ := valAt (soundness_typing hA) hρ (tyInterp_sort hu1')
      let TA := decodeTy _ vA
      have hTyA : TyInterp ρ _ TA := tyInterp_of_denotes hu1' hDenA
      let vBfn : (a : TA.Dom) → Σ vB : (semSort _).Dom, PLift (Denotes (⟨TA, a⟩ :: ρ) _ ⟨semSort _, vB⟩) :=
        fun a => valAt (soundness_typing hB) (EnvOk.cons hρ hTyA) (tyInterp_sort hu2')
      let TB : TA.Dom → SemTy := fun a => decodeTy _ (vBfn a).1
      have hTB : ∀ a, (TB a).level = _ := fun a => decodeTy_level hu2' (vBfn a).1
      have hTyPi : TyInterp ρ (.Pi _ _ _ _) (semPi _ _ TA (decodeTy_level hu1' vA) TB) :=
        tyInterp_of_encode (by momega : max _ _ ≤ 3) ⟨hu1', hu2', vA, TB, hDenA, fun a => ⟨(vBfn a).1, (vBfn a).2.down, rfl⟩, rfl⟩
      let ⟨vf1, ⟨hDf1⟩⟩ := valAt (soundness_typing h1) hρ hTyPi
      let ⟨vf2, ⟨hDf2⟩⟩ := valAt (soundness_typing h2) hρ hTyPi
      have hEqF : vf1 = vf2 := by
        rw [← packPi_unpackPi hu1' (by momega) TA (decodeTy_level hu1' vA) TB hTB vf1,
            ← packPi_unpackPi hu1' (by momega) TA (decodeTy_level hu1' vA) TB hTB vf2]
        congr 1; funext a
        let ⟨vy, ⟨hDy1, hDy2⟩⟩ := convAt (soundness_conv hBody) (EnvOk.cons hρ hTyA) (tyInterp_of_denotes hu2' (vBfn a).2.down)
        have hApp1 : Denotes (⟨TA, a⟩ :: ρ) (.App _ _ (A.shift 1 0) (B.shift 1 1) (f1.shift 1 0) (.Var 0))
            ⟨TB a, unpackPi hu1' (by momega) TA (decodeTy_level hu1' vA) TB hTB vf1 a⟩ :=
          ⟨hu1', by momega, vA, TB, hTB, vf1, a, denotes_shift1.mp hDenA,
           by simp only [hu2', ↓reduceDIte]; exact fun x => ⟨(vBfn x).1, (denotes_shift B [⟨TA, x⟩] [⟨TA, a⟩] ρ _).mp (vBfn x).2.down, rfl⟩,
           denotes_shift1.mp hDf1, denVar0, rfl⟩
        have hApp2 : Denotes (⟨TA, a⟩ :: ρ) (.App _ _ (A.shift 1 0) (B.shift 1 1) (f2.shift 1 0) (.Var 0))
            ⟨TB a, unpackPi hu1' (by momega) TA (decodeTy_level hu1' vA) TB hTB vf2 a⟩ :=
          ⟨hu1', by momega, vA, TB, hTB, vf2, a, denotes_shift1.mp hDenA,
           by simp only [hu2', ↓reduceDIte]; exact fun x => ⟨(vBfn x).1, (denotes_shift B [⟨TA, x⟩] [⟨TA, a⟩] ρ _).mp (vBfn x).2.down, rfl⟩,
           denotes_shift1.mp hDf2, denVar0, rfl⟩
        exact dyn_snd_eq ((denUniq hApp1 hDy1).trans (denUniq hDy2 hApp2))
      ⟨semPi _ _ TA (decodeTy_level hu1' vA) TB, vf1, ⟨hTyPi, hDf1, hEqF ▸ hDf2⟩⟩
  | _, _, _, _, .etaSigma hu1 hu2 hA hB h1 h2 hFst hSnd => fun ρ hρ =>
      have hu1' : _ ≤ 3 := hu1
      have hu2' : _ ≤ 3 := hu2
      let ⟨vA, ⟨hDenA⟩⟩ := valAt (soundness_typing hA) hρ (tyInterp_sort hu1')
      let TA := decodeTy _ vA
      have hTyA : TyInterp ρ _ TA := tyInterp_of_denotes hu1' hDenA
      let vBfn : (a : TA.Dom) → Σ vB : (semSort _).Dom, PLift (Denotes (⟨TA, a⟩ :: ρ) _ ⟨semSort _, vB⟩) :=
        fun a => valAt (soundness_typing hB) (EnvOk.cons hρ hTyA) (tyInterp_sort hu2')
      let TB : TA.Dom → SemTy := fun a => decodeTy _ (vBfn a).1
      have hTB : ∀ a, (TB a).level = _ := fun a => decodeTy_level hu2' (vBfn a).1
      have hTySig : TyInterp ρ (.Sigma _ _ _ _) (semSigma _ _ TA (decodeTy_level hu1' vA) TB) :=
        tyInterp_of_encode (by momega : max _ _ ≤ 3) ⟨hu1', hu2', vA, TB, hDenA, fun a => ⟨(vBfn a).1, (vBfn a).2.down, rfl⟩, rfl⟩
      let ⟨vp1, ⟨hDp1⟩⟩ := valAt (soundness_typing h1) hρ hTySig
      let ⟨vp2, ⟨hDp2⟩⟩ := valAt (soundness_typing h2) hρ hTySig
      have hEqP : vp1 = vp2 := by
        let ⟨vf, ⟨hDf1, hDf2⟩⟩ := convAt (soundness_conv hFst) hρ hTyA
        have hF1 : Denotes ρ (.Fst _ _ _ _ _) ⟨TA, fstSigma hu1' hu2' TA (decodeTy_level hu1' vA) TB vp1⟩ :=
          ⟨hu1', hu2', vA, TB, vp1, hDenA, fun a => ⟨(vBfn a).1, (vBfn a).2.down, rfl⟩, hDp1, rfl⟩
        have hF2 : Denotes ρ (.Fst _ _ _ _ _) ⟨TA, fstSigma hu1' hu2' TA (decodeTy_level hu1' vA) TB vp2⟩ :=
          ⟨hu1', hu2', vA, TB, vp2, hDenA, fun a => ⟨(vBfn a).1, (vBfn a).2.down, rfl⟩, hDp2, rfl⟩
        have hEqFst : fstSigma hu1' hu2' TA (decodeTy_level hu1' vA) TB vp1 = fstSigma hu1' hu2' TA (decodeTy_level hu1' vA) TB vp2 :=
          dyn_snd_eq ((denUniq hF1 hDf1).trans (denUniq hDf2 hF2))
        let ⟨vs, ⟨hDs1, hDs2⟩⟩ := convAt (soundness_conv hSnd) hρ ((tyInterp_subst0 hF1).mp (tyInterp_of_denotes hu2' (vBfn _).2.down))
        have hS1 : Denotes ρ (.Snd _ _ _ _ _) ⟨TB _, sndSigma hu1' hu2' TA (decodeTy_level hu1' vA) TB hTB vp1⟩ :=
          ⟨hu1', hu2', vA, TB, hTB, vp1, hDenA, fun a => ⟨(vBfn a).1, (vBfn a).2.down, rfl⟩, hDp1, rfl⟩
        have hS2 : Denotes ρ (.Snd _ _ _ _ _) ⟨TB _, sndSigma hu1' hu2' TA (decodeTy_level hu1' vA) TB hTB vp2⟩ :=
          ⟨hu1', hu2', vA, TB, hTB, vp2, hDenA, fun a => ⟨(vBfn a).1, (vBfn a).2.down, rfl⟩, hDp2, rfl⟩
        have hDynS : (⟨TB (fstSigma hu1' hu2' TA (decodeTy_level hu1' vA) TB vp1), sndSigma hu1' hu2' TA (decodeTy_level hu1' vA) TB hTB vp1⟩ : Dyn) =
            ⟨TB (fstSigma hu1' hu2' TA (decodeTy_level hu1' vA) TB vp2), sndSigma hu1' hu2' TA (decodeTy_level hu1' vA) TB hTB vp2⟩ :=
          (denUniq hS1 hDs1).trans (denUniq hDs2 hS2)
        exact packSigma_eta hu1' hu2' TA (decodeTy_level hu1' vA) TB hTB vp1 vp2 hEqFst (dyn_snd_heq hDynS)
      ⟨semSigma _ _ TA (decodeTy_level hu1' vA) TB, vp1, ⟨hTySig, hDp1, hEqP ▸ hDp2⟩⟩
  | _, _, _, _, .etaLift hu hv hA h1 h2 hLow => fun ρ hρ =>
      let ⟨vA, ⟨hDenA⟩⟩ := valAt (soundness_typing hA) hρ (tyInterp_sort hu)
      have hTyL : TyInterp ρ (.Lift _ _ _) (semLift _ (max _ _) (decodeTy _ vA)) :=
        tyInterp_of_encode (by momega : max _ _ ≤ 3) ⟨hu, hv, vA, hDenA, rfl⟩
      let ⟨ve1, ⟨hDe1⟩⟩ := valAt (soundness_typing h1) hρ hTyL
      let ⟨ve2, ⟨hDe2⟩⟩ := valAt (soundness_typing h2) hρ hTyL
      have hEqE : ve1 = ve2 := by
        let ⟨vx, ⟨hDx1, hDx2⟩⟩ := convAt (soundness_conv hLow) hρ (tyInterp_of_denotes hu hDenA)
        have hL1 : Denotes ρ (.LiftLower _ _ _ _) ⟨decodeTy _ vA, unpackLift (Nat.le_max_left _ _) (by momega) _ (decodeTy_level hu vA) ve1⟩ :=
          ⟨hu, hv, vA, ve1, hDenA, hDe1, rfl⟩
        have hL2 : Denotes ρ (.LiftLower _ _ _ _) ⟨decodeTy _ vA, unpackLift (Nat.le_max_left _ _) (by momega) _ (decodeTy_level hu vA) ve2⟩ :=
          ⟨hu, hv, vA, ve2, hDenA, hDe2, rfl⟩
        have hUnp := dyn_snd_eq ((denUniq hL1 hDx1).trans (denUniq hDx2 hL2))
        rw [← packLift_unpackLift (Nat.le_max_left _ _) (by momega) _ (decodeTy_level hu vA) ve1,
            ← packLift_unpackLift (Nat.le_max_left _ _) (by momega) _ (decodeTy_level hu vA) ve2, hUnp]
      ⟨semLift _ (max _ _) (decodeTy _ vA), ve1, ⟨hTyL, hDe1, hEqE ▸ hDe2⟩⟩
  | _, _, _, _, .reflF h1 h2 => fun ρ hρ =>
      let ⟨T1, v1, ⟨hTy1, hD1⟩⟩ := soundness_typing h1 ρ hρ
      let ⟨T2, v2, ⟨hTy2, hD2⟩⟩ := soundness_typing h2 ρ hρ
      have hEqT : T1 = T2 := tyInterp_unique hTy1 hTy2
      have hEqV : v1 = hEqT ▸ v2 := by
        rcases hD1 with ⟨hu1, vA1, va1, _, _, hEq1⟩
        have hT1 : T1 = semEq _ (decodeTy _ vA1) va1 va1 := congrArg Sigma.fst hEq1
        subst hEqT; subst hT1
        exact semEq_eta hu1 _ v1 v2
      ⟨T1, v1, ⟨hTy1, hD1, by subst hEqT; rw [hEqV]; exact hD2⟩⟩
  | _, _, _, _, .reflS h1 h2 => fun ρ hρ =>
      let ⟨T1, v1, ⟨hTy1, hD1⟩⟩ := soundness_typing h1 ρ hρ
      let ⟨T2, v2, ⟨hTy2, hD2⟩⟩ := soundness_typing h2 ρ hρ
      have hEqT : T1 = T2 := tyInterp_unique hTy1 hTy2
      have hEqV : v1 = hEqT ▸ v2 := by
        rcases hD1 with ⟨hu1, vA1, va1, _, _, hEq1⟩
        have hT1 : T1 = semEq _ (decodeTy _ vA1) va1 va1 := congrArg Sigma.fst hEq1
        subst hEqT; subst hT1
        exact semEq_eta hu1 _ v1 v2
      ⟨T1, v1, ⟨hTy1, hD1, by subst hEqT; rw [hEqV]; exact hD2⟩⟩
  | _, _, _, _, .betaApp hu1 hu2 hA hB hb ha => fun ρ hρ =>
      let ⟨vA, ⟨hDenA⟩⟩ := valAt (soundness_typing hA) hρ (tyInterp_sort hu1)
      let TA := decodeTy _ vA
      have hTyA : TyInterp ρ _ TA := tyInterp_of_denotes hu1 hDenA
      let vBfn : (a : TA.Dom) → Σ vB : (semSort _).Dom, PLift (Denotes (⟨TA, a⟩ :: ρ) _ ⟨semSort _, vB⟩) :=
        fun a => valAt (soundness_typing hB) (EnvOk.cons hρ hTyA) (tyInterp_sort hu2)
      let TB : TA.Dom → SemTy := fun a => decodeTy _ (vBfn a).1
      have hTB : ∀ a, (TB a).level = _ := fun a => decodeTy_level hu2 (vBfn a).1
      let fPair : (a : TA.Dom) → Σ v : (TB a).Dom, PLift (Denotes (⟨TA, a⟩ :: ρ) _ ⟨TB a, v⟩) :=
        fun a => valAt (soundness_typing hb) (EnvOk.cons hρ hTyA) (tyInterp_of_denotes hu2 (vBfn a).2.down)
      let ⟨va, ⟨hDena⟩⟩ := valAt (soundness_typing ha) hρ hTyA
      have hLam : Denotes ρ (.Lam _ _ _ _ _) ⟨semPi _ _ TA (decodeTy_level hu1 vA) TB, packPi hu1 (by momega) TA (decodeTy_level hu1 vA) TB hTB (fun a => (fPair a).1)⟩ :=
        ⟨hu1, by momega, vA, TB, hTB, fun a => (fPair a).1, hDenA,
         by simp only [show _ ≤ 3 from hu2, ↓reduceDIte]; exact fun a => ⟨(vBfn a).1, (vBfn a).2.down, rfl⟩,
         fun a => (fPair a).2.down, rfl⟩
      ⟨TB va, (fPair va).1,
       ⟨(tyInterp_subst0 hDena).mp (tyInterp_of_denotes hu2 (vBfn va).2.down),
        ⟨hu1, by momega, vA, TB, hTB, _, va, hDenA,
         by simp only [show _ ≤ 3 from hu2, ↓reduceDIte]; exact fun a => ⟨(vBfn a).1, (vBfn a).2.down, rfl⟩,
         hLam, hDena, congrArg (Sigma.mk (TB va)) (unpackPi_packPi hu1 (by momega) TA (decodeTy_level hu1 vA) TB hTB (fun a => (fPair a).1) va).symm⟩,
        (denotes_subst0 hDena).mp (fPair va).2.down⟩⟩
  | _, _, _, _, .betaFst hu1 hu2 hA hB ha hb => fun ρ hρ =>
      let ⟨vA, ⟨hDenA⟩⟩ := valAt (soundness_typing hA) hρ (tyInterp_sort hu1)
      let TA := decodeTy _ vA
      have hTyA : TyInterp ρ _ TA := tyInterp_of_denotes hu1 hDenA
      let vBfn : (a : TA.Dom) → Σ vB : (semSort _).Dom, PLift (Denotes (⟨TA, a⟩ :: ρ) _ ⟨semSort _, vB⟩) :=
        fun a => valAt (soundness_typing hB) (EnvOk.cons hρ hTyA) (tyInterp_sort hu2)
      let TB : TA.Dom → SemTy := fun a => decodeTy _ (vBfn a).1
      have hTB : ∀ a, (TB a).level = _ := fun a => decodeTy_level hu2 (vBfn a).1
      let ⟨va, ⟨hDena⟩⟩ := valAt (soundness_typing ha) hρ hTyA
      let ⟨vb, ⟨hDenb⟩⟩ := valAt (soundness_typing hb) hρ ((tyInterp_subst0 hDena).mp (tyInterp_of_denotes hu2 (vBfn va).2.down))
      have hPair : Denotes ρ (.Pair _ _ _ _ _ _) ⟨semSigma _ _ TA (decodeTy_level hu1 vA) TB, packSigma hu1 hu2 TA (decodeTy_level hu1 vA) TB hTB va vb⟩ :=
        ⟨hu1, hu2, vA, TB, hTB, va, vb, hDenA, fun a => ⟨(vBfn a).1, (vBfn a).2.down, rfl⟩, hDena, hDenb, rfl⟩
      ⟨TA, va, ⟨hTyA, ⟨hu1, hu2, vA, TB, _, hDenA, fun a => ⟨(vBfn a).1, (vBfn a).2.down, rfl⟩, hPair,
        congrArg (Sigma.mk TA) (fstSigma_packSigma hu1 hu2 TA (decodeTy_level hu1 vA) TB hTB va vb).symm⟩, hDena⟩⟩
  | _, _, _, _, .betaSnd hu1 hu2 hA hB ha hb => fun ρ hρ =>
      let ⟨vA, ⟨hDenA⟩⟩ := valAt (soundness_typing hA) hρ (tyInterp_sort hu1)
      let TA := decodeTy _ vA
      have hTyA : TyInterp ρ _ TA := tyInterp_of_denotes hu1 hDenA
      let vBfn : (a : TA.Dom) → Σ vB : (semSort _).Dom, PLift (Denotes (⟨TA, a⟩ :: ρ) _ ⟨semSort _, vB⟩) :=
        fun a => valAt (soundness_typing hB) (EnvOk.cons hρ hTyA) (tyInterp_sort hu2)
      let TB : TA.Dom → SemTy := fun a => decodeTy _ (vBfn a).1
      have hTB : ∀ a, (TB a).level = _ := fun a => decodeTy_level hu2 (vBfn a).1
      let ⟨va, ⟨hDena⟩⟩ := valAt (soundness_typing ha) hρ hTyA
      let ⟨vb, ⟨hDenb⟩⟩ := valAt (soundness_typing hb) hρ ((tyInterp_subst0 hDena).mp (tyInterp_of_denotes hu2 (vBfn va).2.down))
      have hPair : Denotes ρ (.Pair _ _ _ _ _ _) ⟨semSigma _ _ TA (decodeTy_level hu1 vA) TB, packSigma hu1 hu2 TA (decodeTy_level hu1 vA) TB hTB va vb⟩ :=
        ⟨hu1, hu2, vA, TB, hTB, va, vb, hDenA, fun a => ⟨(vBfn a).1, (vBfn a).2.down, rfl⟩, hDena, hDenb, rfl⟩
      ⟨TB va, vb,
       ⟨(tyInterp_subst0 hDena).mp (tyInterp_of_denotes hu2 (vBfn va).2.down),
        ⟨hu1, hu2, vA, TB, hTB, _, hDenA, fun a => ⟨(vBfn a).1, (vBfn a).2.down, rfl⟩, hPair,
         dyn_sndSigma_packSigma hu1 hu2 TA (decodeTy_level hu1 vA) TB hTB va vb⟩,
        hDenb⟩⟩
  | _, _, _, _, .betaLift hu hv hA hx => fun ρ hρ =>
      let ⟨vA, ⟨hDenA⟩⟩ := valAt (soundness_typing hA) hρ (tyInterp_sort hu)
      let ⟨vx, ⟨hDenx⟩⟩ := valAt (soundness_typing hx) hρ (tyInterp_of_denotes hu hDenA)
      ⟨decodeTy _ vA, vx,
       ⟨tyInterp_of_denotes hu hDenA,
        ⟨hu, hv, vA, _, hDenA, ⟨hu, hv, vA, vx, hDenA, hDenx, rfl⟩, by rw [unpackLift_packLift]⟩, hDenx⟩⟩
  | _, _, _, _, .betaBoolFalse hw hP hbf hbt => fun ρ hρ =>
      have hw3 : _ ≤ 3 := Nat.le_of_lt hw
      have hTyP : TyInterp ρ (Tm.arr 0 (_ + 1) .Bool (.Sort _ _)) (semPi 0 (_ + 1) semBool rfl (fun _ => semSort _)) :=
        tyInterp_of_encode (by momega : max 0 (_ + 1) ≤ 3)
          (denotes_arr_of (Nat.zero_le 3) (by momega : _ + 1 ≤ 3) semBool rfl (semSort _) (semSort_level hw3) denBool (denSort _ hw))
      let ⟨vP, ⟨hDenP⟩⟩ := valAt (soundness_typing hP) hρ hTyP
      let ⟨vbf, ⟨hDenbf⟩⟩ := valAt (soundness_typing hbf) hρ (tyInterp_of_encode hw3 (denotes_boolApp hw3 hDenP (b := .BFalse) (vb := false) rfl))
      let ⟨vbt, ⟨hDenbt⟩⟩ := valAt (soundness_typing hbt) hρ (tyInterp_of_encode hw3 (denotes_boolApp hw3 hDenP (b := .BTrue) (vb := true) rfl))
      ⟨boolMotive _ hw3 vP false, vbf,
       ⟨tyInterp_of_encode hw3 (denotes_boolApp hw3 hDenP (b := .BFalse) (vb := false) rfl),
        ⟨hw3, vP, hDenP, vbf, vbt, false, hDenbf, hDenbt, rfl, rfl⟩, hDenbf⟩⟩
  | _, _, _, _, .betaBoolTrue hw hP hbf hbt => fun ρ hρ =>
      have hw3 : _ ≤ 3 := Nat.le_of_lt hw
      have hTyP : TyInterp ρ (Tm.arr 0 (_ + 1) .Bool (.Sort _ _)) (semPi 0 (_ + 1) semBool rfl (fun _ => semSort _)) :=
        tyInterp_of_encode (by momega : max 0 (_ + 1) ≤ 3)
          (denotes_arr_of (Nat.zero_le 3) (by momega : _ + 1 ≤ 3) semBool rfl (semSort _) (semSort_level hw3) denBool (denSort _ hw))
      let ⟨vP, ⟨hDenP⟩⟩ := valAt (soundness_typing hP) hρ hTyP
      let ⟨vbf, ⟨hDenbf⟩⟩ := valAt (soundness_typing hbf) hρ (tyInterp_of_encode hw3 (denotes_boolApp hw3 hDenP (b := .BFalse) (vb := false) rfl))
      let ⟨vbt, ⟨hDenbt⟩⟩ := valAt (soundness_typing hbt) hρ (tyInterp_of_encode hw3 (denotes_boolApp hw3 hDenP (b := .BTrue) (vb := true) rfl))
      ⟨boolMotive _ hw3 vP true, vbt,
       ⟨tyInterp_of_encode hw3 (denotes_boolApp hw3 hDenP (b := .BTrue) (vb := true) rfl),
        ⟨hw3, vP, hDenP, vbf, vbt, true, hDenbf, hDenbt, rfl, rfl⟩, hDenbt⟩⟩
  | _, _, _, _, .betaNatZero hw hP hz hst => fun ρ hρ =>
      have hw3 : _ ≤ 3 := Nat.le_of_lt hw
      have hTyP : TyInterp ρ (Tm.arr 0 (_ + 1) .Nat (.Sort _ _)) (semPi 0 (_ + 1) semNat rfl (fun _ => semSort _)) :=
        tyInterp_of_encode (by momega : max 0 (_ + 1) ≤ 3)
          (denotes_arr_of (Nat.zero_le 3) (by momega : _ + 1 ≤ 3) semNat rfl (semSort _) (semSort_level hw3) denNat (denSort _ hw))
      let ⟨vP, ⟨hDenP⟩⟩ := valAt (soundness_typing hP) hρ hTyP
      let ⟨vz, ⟨hDenz⟩⟩ := valAt (soundness_typing hz) hρ (tyInterp_of_encode hw3 (denotes_natApp hw3 hDenP (n := .Zero) (vn := 0) rfl))
      let ⟨vst, ⟨hDenst⟩⟩ := valAt (soundness_typing hst) hρ (tyInterp_of_encode hw3 (denotes_natStepTy hw3 hDenP))
      ⟨natMotive _ hw3 vP 0, vz,
       ⟨tyInterp_of_encode hw3 (denotes_natApp hw3 hDenP (n := .Zero) (vn := 0) rfl),
        ⟨hw3, vP, hDenP, vz, vst, 0, hDenz, hDenst, rfl, rfl⟩, hDenz⟩⟩
  | _, _, _, _, .betaNatSucc (k := k) (s := s) (w := w) hw hP hz hst hk => fun ρ hρ =>
      have hw3 : w ≤ 3 := Nat.le_of_lt hw
      have hTyP : TyInterp ρ (Tm.arr 0 (w + 1) .Nat (.Sort s w)) (semPi 0 (w + 1) semNat rfl (fun _ => semSort w)) :=
        tyInterp_of_encode (by momega : max 0 (w + 1) ≤ 3)
          (denotes_arr_of (Nat.zero_le 3) (by momega : w + 1 ≤ 3) semNat rfl (semSort w) (semSort_level hw3) denNat (denSort s hw))
      let ⟨vP, ⟨hDenP⟩⟩ := valAt (soundness_typing hP) hρ hTyP
      let Pfn := natMotive w hw3 vP
      let hPfn := natMotive_level w hw3 vP
      let ⟨vz, ⟨hDenz⟩⟩ := valAt (soundness_typing hz) hρ (tyInterp_of_encode hw3 (denotes_natApp hw3 hDenP (n := .Zero) (vn := 0) rfl))
      let ⟨vst, ⟨hDenst⟩⟩ := valAt (soundness_typing hst) hρ (tyInterp_of_encode hw3 (denotes_natStepTy hw3 hDenP))
      let ⟨vk, ⟨hDenk⟩⟩ := valAt (soundness_typing hk) hρ tyInterp_nat
      have hStK := denotes_app_of (Nat.zero_le 3) hw3 semNat rfl
        (fun n => semPi w w (Pfn n.down) (hPfn n.down) (fun _ => Pfn (n.down + 1)))
        (fun n => semPi_same_level hw3 (hPfn n.down) _) vst vk denNat
        (fun n => (dyn_encodeTy_eq (Nat.max_self w)) ▸
          denotes_arr_of hw3 hw3 (Pfn n.down) (hPfn n.down) (Pfn (n.down + 1)) (hPfn (n.down + 1))
            (denotes_natApp (s := s) hw3 (denotes_shift1.mp hDenP) denVar0)
            (denotes_natApp (s := s) hw3 (denotes_shift1.mp hDenP) (n := .Succ (.Var 0)) ⟨n.down, denVar0, rfl⟩))
        hDenst hDenk
      have hRecK : Denotes ρ (.NatRec w _ _ _ _) ⟨Pfn vk.down, semNatRec w hw3 Pfn hPfn vz vst vk.down⟩ :=
        ⟨hw3, vP, hDenP, vz, vst, vk.down, hDenz, hDenst, hDenk, rfl⟩
      have hSuccK : Denotes ρ (.Succ k) (natDyn (vk.down + 1)) := ⟨vk.down, hDenk, rfl⟩
      have hR := denotes_appArr_of hw3 hw3 (Pfn vk.down) (hPfn vk.down) (Pfn (vk.down + 1)) (hPfn (vk.down + 1))
        _ _ (denotes_natApp (s := s) hw3 hDenP hDenk) (denotes_natApp (s := s) hw3 hDenP hSuccK) hStK hRecK
      ⟨Pfn (vk.down + 1), semNatRec w hw3 Pfn hPfn vz vst (vk.down + 1),
       ⟨tyInterp_of_encode hw3 (denotes_natApp hw3 hDenP hSuccK),
        ⟨hw3, vP, hDenP, vz, vst, vk.down + 1, hDenz, hDenst, hSuccK, rfl⟩, hR⟩⟩
  | _, _, _, _, .betaJf hu hw hA ha hP hd => fun ρ hρ =>
      let ⟨vA, ⟨hDenA⟩⟩ := valAt (soundness_typing hA) hρ (tyInterp_sort hu)
      let ⟨va, ⟨hDena⟩⟩ := valAt (soundness_typing ha) hρ (tyInterp_of_denotes hu hDenA)
      let ⟨vP, ⟨hDenP⟩⟩ := valAt (soundness_typing hP) hρ
        (tyInterp_of_encode (by momega : max _ (max _ (_ + 1)) ≤ 3) (denotes_jMotiveTy hu hw hDenA hDena))
      have hRefl : Denotes ρ (.ReflF _ _ _) ⟨semEq _ (decodeTy _ vA) va va, packEq hu _ rfl⟩ := ⟨hu, vA, va, hDenA, hDena, rfl⟩
      let ⟨vd0, ⟨hDend0⟩⟩ := valAt (soundness_typing hd) hρ
        (tyInterp_of_encode (Nat.le_of_lt hw) (denotes_jfApp hu hw hDenA hDena hDenP hDena hRefl))
      ⟨jMotive _ _ hu hw (decodeTy _ vA) (decodeTy_level hu vA) va vP va (packEq hu _ rfl), vd0,
       ⟨tyInterp_of_encode (Nat.le_of_lt hw) (denotes_jfApp hu hw hDenA hDena hDenP hDena hRefl),
        ⟨hu, hw, vA, va, vP, hDenA, hDena, hDenP, vd0, va, packEq hu _ rfl, hDend0, hDena, hRefl, rfl⟩, hDend0⟩⟩
  | _, _, _, _, .betaJs hu hw hA ha hP hd => fun ρ hρ =>
      let ⟨vA, ⟨hDenA⟩⟩ := valAt (soundness_typing hA) hρ (tyInterp_sort hu)
      let ⟨va, ⟨hDena⟩⟩ := valAt (soundness_typing ha) hρ (tyInterp_of_denotes hu hDenA)
      let ⟨vP, ⟨hDenP⟩⟩ := valAt (soundness_typing hP) hρ
        (tyInterp_of_encode (by momega : max _ (max _ (_ + 1)) ≤ 3) (denotes_jsMotiveTy hu hw hDenA hDena))
      have hRefl : Denotes ρ (.ReflS _ _ _) ⟨semEq _ (decodeTy _ vA) va va, packEq hu _ rfl⟩ := ⟨hu, vA, va, hDenA, hDena, rfl⟩
      let ⟨vd0, ⟨hDend0⟩⟩ := valAt (soundness_typing hd) hρ
        (tyInterp_of_encode (Nat.le_of_lt hw) (denotes_jsApp hu hw hDenA hDena hDenP hDena hRefl))
      ⟨jMotive _ _ hu hw (decodeTy _ vA) (decodeTy_level hu vA) va vP va (packEq hu _ rfl), vd0,
       ⟨tyInterp_of_encode (Nat.le_of_lt hw) (denotes_jsApp hu hw hDenA hDena hDenP hDena hRefl),
        ⟨hu, hw, vA, va, vP, hDenA, hDena, hDenP, vd0, va, packEq hu _ rfl, hDend0, hDena, hRefl, rfl⟩, hDend0⟩⟩
  | _, _, _, _, .betaKs hu hw hA ha hP hd => fun ρ hρ =>
      let ⟨vA, ⟨hDenA⟩⟩ := valAt (soundness_typing hA) hρ (tyInterp_sort hu)
      let ⟨va, ⟨hDena⟩⟩ := valAt (soundness_typing ha) hρ (tyInterp_of_denotes hu hDenA)
      let ⟨vP, ⟨hDenP⟩⟩ := valAt (soundness_typing hP) hρ
        (tyInterp_of_encode (by momega : max _ (_ + 1) ≤ 3) (denotes_ksMotiveTy hu hw hDenA hDena))
      have hRefl : Denotes ρ (.ReflS _ _ _) ⟨semEq _ (decodeTy _ vA) va va, packEq hu _ rfl⟩ := ⟨hu, vA, va, hDenA, hDena, rfl⟩
      let ⟨vd0, ⟨hDend0⟩⟩ := valAt (soundness_typing hd) hρ
        (tyInterp_of_encode (Nat.le_of_lt hw) (denotes_ksApp hu hw hDenA hDena hDenP hRefl))
      ⟨kMotive _ _ hu hw (decodeTy _ vA) va vP (packEq hu _ rfl), vd0,
       ⟨tyInterp_of_encode (Nat.le_of_lt hw) (denotes_ksApp hu hw hDenA hDena hDenP hRefl),
        ⟨hu, hw, vA, va, vP, hDenA, hDena, hDenP, vd0, packEq hu _ rfl, hDend0, hRefl, rfl⟩, hDend0⟩⟩
  | _, _, _, _, .betaIWRec (W := W) (sA := sA) (sB := sB) (w := w) (kFin := kFin) (hInf := hInf)
      huI huA huB hw _ hI hA hkf hrf hhi hB hri hidx ha hcf hci hP hstep hConvK hConvH => fun ρ hρ =>
      let ⟨Bnd, ⟨hW⟩⟩ := mkIWEnv huI huA huB (soundness_typing hI) (soundness_typing hA) (soundness_typing hkf)
        (soundness_typing hrf) (soundness_typing hhi) (soundness_typing hB) (soundness_typing hri) ρ hρ
      let ⟨vIdx, ⟨hDenIdx⟩⟩ := valAt (soundness_typing hidx) hρ (tyInterp_of_encode Bnd.huI hW.hI)
      let ⟨va, ⟨hDena⟩⟩ := valAt (soundness_typing ha) hρ (tyInterp_of_encode (Nat.le_of_lt Bnd.huA) (hW.denAppA sA hDenIdx))
      let ⟨vcf, ⟨hDencf⟩⟩ := valAt (soundness_typing hcf) hρ (tyInterp_of_encode Bnd.huW (hW.denChildrenFin sA hDenIdx hDena))
      let ⟨vci, ⟨hDenci⟩⟩ := valAt (soundness_typing hci) hρ (tyInterp_of_encode Bnd.huW (hW.denChildrenInf sA sB hDenIdx hDena))
      have hTyP : TyInterp ρ (.Pi W.uI (max W.uW (w + 1)) W.I (Tm.arr W.uW (w + 1) ((W.shift 1 0).apply (.Var 0)) (.Sort W.stage w)))
          (semIWMotiveTy Bnd w hw) := by
        have h0 := denotes_pi_of Bnd.huI (by have := Bnd.huA; have := Bnd.huB; momega) Bnd.TI Bnd.hTI
          (fun i => semPi (max Bnd.uA Bnd.uB) (w + 1) (Bnd.semIWType i) (Bnd.semIWType_level i) (fun _ => semSort w))
          (fun i => semPi_level Bnd.huW (by momega) _ _ _) hW.hI fun i =>
            denotes_arr_of Bnd.huW (by momega : w + 1 ≤ 3) (Bnd.semIWType i) (Bnd.semIWType_level i)
              (semSort w) (semSort_level (Nat.le_of_lt hw)) ((hW.shift1 ⟨Bnd.TI, i⟩).denApply denVar0) (denSort W.stage hw)
        rw [← hW.huI, ← hW.huW]
        exact tyInterp_of_encode (by have := Bnd.huI; have := Bnd.huA; have := Bnd.huB; momega) h0
      let ⟨vP, ⟨hDenP⟩⟩ := valAt (soundness_typing hP) hρ hTyP
      let Pfn := iwMotive Bnd w hw vP
      let hPfn := iwMotive_level Bnd w hw vP
      let ⟨vst, ⟨hDenst⟩⟩ := valAt (soundness_typing hstep) hρ
        (tyInterp_of_encode (by have := Bnd.huI; have := Bnd.huA; have := Bnd.huB; momega) (hW.denRecStepTy sA sB hw hDenP))
      let ⟨vk, ⟨hDk1, hDk2⟩⟩ := convAt (soundness_conv hConvK) hρ tyInterp_nat
      have hkEq : Bnd.tkf vIdx va = kFin :=
        ULift.up.inj (dyn_snd_eq ((denUniq (hW.denAppKFin sA hDenIdx hDena) hDk1).trans
          (denUniq hDk2 (denotes_natOfNat ρ kFin))))
      let ⟨vh, ⟨hDh1, hDh2⟩⟩ := convAt (soundness_conv hConvH) hρ tyInterp_bool
      have hhEq : Bnd.thi vIdx va = hInf := by
        have h0 := denUniq (hW.denAppHasInf sA hDenIdx hDena) hDh1
        cases hInf
        · simp only [Bool.false_eq_true, ↓reduceIte] at hDh2
          exact ULift.up.inj (dyn_snd_eq (h0.trans (denUniq hDh2 rfl)))
        · simp only [↓reduceIte] at hDh2
          exact ULift.up.inj (dyn_snd_eq (h0.trans (denUniq hDh2 rfl)))
      have hSup := hW.denIntro hDenIdx hDena hDencf hDenci
      have hLHS := hW.denRec hw hDenIdx hDenP hDenst hSup
      have hMapF : Denotes ρ (W.iwMapFin _ w _ (W.appRFinFn sA _ _) kFin _)
          ⟨Bnd.semIHFin hw Pfn hPfn (Bnd.trf vIdx va) (Bnd.tkf vIdx va) vcf,
           Bnd.mapIHFin hw Pfn hPfn (Bnd.iwRec hw Pfn hPfn (unpackIWStep Bnd w hw Pfn hPfn vst))
             (Bnd.trf vIdx va) (Bnd.tkf vIdx va) vcf⟩ := by
        rw [← hkEq]
        exact hW.denIWMapFin hw hDenP hDenst (hW.denAppRFinFn sA hDenIdx hDena) (Bnd.tkf vIdx va) hDencf
      have hMapI : Denotes ρ (W.iwMapInf sA sB _ w _ _ _ hInf _)
          ⟨Bnd.semIHInf hw Pfn vIdx va (Bnd.thi vIdx va) vci,
           Bnd.mapIHInf hw Pfn hPfn (Bnd.iwRec hw Pfn hPfn (unpackIWStep Bnd w hw Pfn hPfn vst))
             vIdx va (Bnd.thi vIdx va) vci⟩ := by
        rw [← hhEq]
        exact hW.denIWMapInf sA sB hw hDenP hDenst hDenIdx hDena hDenci
      have hRHS := hW.denAppStep sA sB hw hDenP hDenst hDenIdx hDena hDencf hDenci hMapF hMapI
      have hEqRec := Bnd.iwRec_sup hw Pfn hPfn (unpackIWStep Bnd w hw Pfn hPfn vst) vIdx va vcf vci
      ⟨Pfn vIdx (Bnd.iwSup vIdx va vcf vci),
       Bnd.iwRec hw Pfn hPfn (unpackIWStep Bnd w hw Pfn hPfn vst) vIdx (Bnd.iwSup vIdx va vcf vci),
       ⟨tyInterp_of_encode (Nat.le_of_lt hw) (hW.denAppP hw hDenP hDenIdx hSup), hLHS, hEqRec ▸ hRHS⟩⟩
  | _, _, _, _, .betaW64BinZero hw hP hb hst => fun ρ hρ =>
      have hw3 : _ ≤ 3 := Nat.le_of_lt hw
      have hTyP : TyInterp ρ (Tm.arr 0 (_ + 1) .Word64 (.Sort _ _)) (semPi 0 (_ + 1) semW64 rfl (fun _ => semSort _)) :=
        tyInterp_of_encode (by momega : max 0 (_ + 1) ≤ 3)
          (denotes_arr_of (Nat.zero_le 3) (by momega : _ + 1 ≤ 3) semW64 rfl (semSort _) (semSort_level hw3) denW64 (denSort _ hw))
      let ⟨vP, ⟨hDenP⟩⟩ := valAt (soundness_typing hP) hρ hTyP
      let ⟨vb, ⟨hDenb⟩⟩ := valAt (soundness_typing hb) hρ (tyInterp_of_encode hw3 (denotes_w64App hw hDenP (g := .W64Lit 0) (vg := 0) rfl))
      let ⟨vst, ⟨hDenst⟩⟩ := valAt (soundness_typing hst) hρ (tyInterp_of_encode hw3 (denotes_w64BinStepTy hw hDenP))
      ⟨w64Motive _ hw vP 0, vb,
       ⟨tyInterp_of_encode hw3 (denotes_w64App hw hDenP (g := .W64Lit 0) (vg := 0) rfl),
        ⟨hw, vP, hDenP, vb, vst, 0, hDenb, hDenst, rfl, by simp only [semW64BinRec, Silicon.w64_bin_rec_zero]⟩, hDenb⟩⟩
  | _, _, _, _, .betaW64BinPos (g := g) (s := s) (w := w) hw hg hP hb hst => fun ρ hρ =>
      have hw3 : w ≤ 3 := Nat.le_of_lt hw
      have hTyP : TyInterp ρ (Tm.arr 0 (w + 1) .Word64 (.Sort s w)) (semPi 0 (w + 1) semW64 rfl (fun _ => semSort w)) :=
        tyInterp_of_encode (by momega : max 0 (w + 1) ≤ 3)
          (denotes_arr_of (Nat.zero_le 3) (by momega : w + 1 ≤ 3) semW64 rfl (semSort w) (semSort_level hw3) denW64 (denSort s hw))
      let ⟨vP, ⟨hDenP⟩⟩ := valAt (soundness_typing hP) hρ hTyP
      let Pfn := w64Motive w hw vP
      let hPfn := w64Motive_level w hw vP
      let ⟨vb, ⟨hDenb⟩⟩ := valAt (soundness_typing hb) hρ (tyInterp_of_encode hw3 (denotes_w64App hw hDenP (g := .W64Lit 0) (vg := 0) rfl))
      let ⟨vst, ⟨hDenst⟩⟩ := valAt (soundness_typing hst) hρ (tyInterp_of_encode hw3 (denotes_w64BinStepTy hw hDenP))
      have hnz : w64_eq g 0 = false := w64_eq_zero_false_of_ne hg
      have hReflNz : Denotes ρ (.ReflF 0 .Bool .BFalse)
          ⟨semEq 0 semBool (ULift.up (w64_eq g 0)) (ULift.up false), packEq (Nat.zero_le 3) semBool (congrArg ULift.up hnz)⟩ := by
        generalize w64_eq g 0 = b at hnz ⊢; subst hnz
        exact ⟨Nat.zero_le 3, ULift.up Bool, ULift.up false, denBool, rfl, rfl⟩
      have hEqStep := Silicon.OP_AX_W64_BIN_REC_STEP_F (fun x => (Pfn x).Dom) vb (unpackW64BinStep w hw Pfn hPfn vst) g hnz
      have hRHS' : Denotes ρ _ ⟨Pfn g, semW64BinRec w hw Pfn hPfn vb vst g⟩ := by
        have h1 : Denotes ρ (.W64BinRec w _ _ _ (.W64Lit (w64_shr g 1)))
            ⟨Pfn (w64_shr g 1), semW64BinRec w hw Pfn hPfn vb vst (w64_shr g 1)⟩ :=
          ⟨hw, vP, hDenP, vb, vst, w64_shr g 1, hDenb, hDenst, rfl, rfl⟩
        have hPG := denotes_w64App (s := s) hw hDenP (g := .W64Lit g) rfl
        have hPH := denotes_w64App (s := s) hw hDenP (g := .W64Lit (w64_shr g 1)) rfl
        have hArrHG := (dyn_encodeTy_eq (Nat.max_self w)) ▸
          denotes_arr_of hw3 hw3 (Pfn (w64_shr g 1)) (hPfn _) (Pfn g) (hPfn _) hPH hPG
        have hEqG : Denotes ρ (.IdF 0 .Bool (Tm.w64Eq (.W64Lit g) (.W64Lit 0)) .BFalse)
            ⟨semSort 0, encodeTy 0 (Nat.zero_le 3) (semEq 0 semBool (ULift.up (w64_eq g 0)) (ULift.up false)) rfl⟩ :=
          ⟨Nat.zero_le 3, ULift.up Bool, ULift.up (w64_eq g 0), ULift.up false, denBool, ⟨g, 0, rfl, rfl, rfl⟩, rfl, rfl⟩
        have hs1 := denotes_app_of (Nat.zero_le 3) hw3 semW64 rfl
          (fun x => semPi 0 w (semEq 0 semBool (ULift.up (w64_eq x.down 0)) (ULift.up false)) rfl
            (fun _ => semPi w w (Pfn (w64_shr x.down 1)) (hPfn _) (fun _ => Pfn x.down)))
          (fun _ => semPi0_level (by momega) rfl _) vst (ULift.up g) denW64
          (fun x => by
            have hEq : Denotes (w64Dyn x.down :: ρ) (.IdF 0 .Bool (Tm.w64Eq (.Var 0) (.W64Lit 0)) .BFalse)
                ⟨semSort 0, encodeTy 0 (Nat.zero_le 3) (semEq 0 semBool (ULift.up (w64_eq x.down 0)) (ULift.up false)) rfl⟩ :=
              ⟨Nat.zero_le 3, ULift.up Bool, ULift.up (w64_eq x.down 0), ULift.up false,
               denBool, ⟨x.down, 0, denVar0, rfl, rfl⟩, rfl, rfl⟩
            have hArr1 := (dyn_encodeTy_eq (Nat.max_self w)) ▸
              denotes_arr_of hw3 hw3 (Pfn (w64_shr x.down 1)) (hPfn _) (Pfn x.down) (hPfn _)
                (denotes_w64App (s := s) hw (denotes_shift1.mp hDenP) (g := Tm.w64Shr (.Var 0) (.W64Lit 1)) ⟨x.down, 1, denVar0, rfl, rfl⟩)
                (denotes_w64App (s := s) hw (denotes_shift1.mp hDenP) denVar0)
            exact (dyn_encodeTy_eq (Nat.zero_max w)) ▸
              denotes_arr_of (Nat.zero_le 3) hw3 _ rfl _ (semPi_same_level hw3 (hPfn _) _) hEq hArr1)
          hDenst (a := .W64Lit g) rfl
        have hs2 := denotes_appArr_of (Nat.zero_le 3) hw3 _ rfl _ (semPi_same_level hw3 (hPfn _) _) _ _ hEqG hArrHG hs1 hReflNz
        have hs3 := denotes_appArr_of hw3 hw3 (Pfn (w64_shr g 1)) (hPfn _) (Pfn g) (hPfn _) _ _ hPH hPG hs2 h1
        simpa only [semW64BinRec, hEqStep, unpackW64BinStep] using hs3
      ⟨Pfn g, semW64BinRec w hw Pfn hPfn vb vst g,
       ⟨tyInterp_of_encode hw3 (denotes_w64App hw hDenP (g := .W64Lit g) rfl),
        ⟨hw, vP, hDenP, vb, vst, g, hDenb, hDenst, rfl, rfl⟩, hRHS'⟩⟩
  | _, _, _, _, .betaVmPc hm => fun ρ hρ =>
      let ⟨vm, ⟨hDm⟩⟩ := valAt (soundness_typing hm) hρ tyInterp_vmState
      ⟨semW64, ULift.up (vm_pc vm.down),
       ⟨tyInterp_w64, ⟨vm.down, hDm, rfl⟩, by
          rcases hDm with ⟨vpc, vst, vregs, vmem, hDpc, _, _, _, hEq⟩
          have hvm : vm.down = mk_vm_state vpc vst vregs vmem := ULift.up.inj (dyn_snd_eq hEq)
          simpa only [hvm, vm_pc, mk_vm_state] using hDpc⟩⟩
  | _, _, _, _, .betaVmStatus hm => fun ρ hρ =>
      let ⟨vm, ⟨hDm⟩⟩ := valAt (soundness_typing hm) hρ tyInterp_vmState
      ⟨semW64, ULift.up (vm_status vm.down),
       ⟨tyInterp_w64, ⟨vm.down, hDm, rfl⟩, by
          rcases hDm with ⟨vpc, vst, vregs, vmem, _, hDst, _, _, hEq⟩
          have hvm : vm.down = mk_vm_state vpc vst vregs vmem := ULift.up.inj (dyn_snd_eq hEq)
          simpa only [hvm, vm_status, mk_vm_state] using hDst⟩⟩
  | _, _, _, _, .betaVmReg (k := k) (regs := _regs) hm => fun ρ hρ =>
      let ⟨vm, ⟨hDm⟩⟩ := valAt (soundness_typing hm) hρ tyInterp_vmState
      ⟨semW64, ULift.up (vm_reg k vm.down),
       ⟨tyInterp_w64, ⟨vm.down, hDm, rfl⟩, by
          rcases hDm with ⟨vpc, vst, vregs, vmem, _, _, hDregs, _, hEq⟩
          have hvm : vm.down = mk_vm_state vpc vst vregs vmem := ULift.up.inj (dyn_snd_eq hEq)
          simpa only [hvm, vm_reg, mk_vm_state] using hDregs k⟩⟩
  | _, _, _, _, .betaVmMem hm => fun ρ hρ =>
      let ⟨vm, ⟨hDm⟩⟩ := valAt (soundness_typing hm) hρ tyInterp_vmState
      ⟨semSlice, ULift.up (vm_mem vm.down),
       ⟨tyInterp_slice, ⟨vm.down, hDm, rfl⟩, by
          rcases hDm with ⟨vpc, vst, vregs, vmem, _, _, _, hDmem, hEq⟩
          have hvm : vm.down = mk_vm_state vpc vst vregs vmem := ULift.up.inj (dyn_snd_eq hEq)
          simpa only [hvm, vm_mem, mk_vm_state] using hDmem⟩⟩
  | _, _, _, _, .betaAlu1 (op := op) (a := a) _ => fun _ _ =>
      match op with
      | .clz => ⟨semW64, ULift.up (w64_clz a), ⟨tyInterp_w64, ⟨a, rfl, rfl⟩, rfl⟩⟩
  | _, _, _, _, .betaAlu2 (op := op) (a := a) (b := b) _ => fun _ _ =>
      match op with
      | .mulLo   => ⟨semW64, ULift.up (w64_mul_lo a b),   ⟨tyInterp_w64, ⟨a, b, rfl, rfl, rfl⟩, rfl⟩⟩
      | .mulHi   => ⟨semW64, ULift.up (w64_mul_hi a b),   ⟨tyInterp_w64, ⟨a, b, rfl, rfl, rfl⟩, rfl⟩⟩
      | .clmulLo => ⟨semW64, ULift.up (w64_clmul_lo a b), ⟨tyInterp_w64, ⟨a, b, rfl, rfl, rfl⟩, rfl⟩⟩
      | .clmulHi => ⟨semW64, ULift.up (w64_clmul_hi a b), ⟨tyInterp_w64, ⟨a, b, rfl, rfl, rfl⟩, rfl⟩⟩
      | .shl     => ⟨semW64, ULift.up (w64_shl a b),      ⟨tyInterp_w64, ⟨a, b, rfl, rfl, rfl⟩, rfl⟩⟩
      | .shr     => ⟨semW64, ULift.up (w64_shr a b),      ⟨tyInterp_w64, ⟨a, b, rfl, rfl, rfl⟩, rfl⟩⟩
      | .and     => ⟨semW64, ULift.up (w64_and a b),      ⟨tyInterp_w64, ⟨a, b, rfl, rfl, rfl⟩, rfl⟩⟩
      | .or      => ⟨semW64, ULift.up (w64_or a b),       ⟨tyInterp_w64, ⟨a, b, rfl, rfl, rfl⟩, rfl⟩⟩
      | .xor     => ⟨semW64, ULift.up (w64_xor a b),      ⟨tyInterp_w64, ⟨a, b, rfl, rfl, rfl⟩, rfl⟩⟩
      | .eq      => ⟨semBool, ULift.up (w64_eq a b),      ⟨tyInterp_bool, ⟨a, b, rfl, rfl, rfl⟩, by simp only [evalAlu2]; cases w64_eq a b <;> rfl⟩⟩
      | .lt      => ⟨semBool, ULift.up (w64_lt a b),      ⟨tyInterp_bool, ⟨a, b, rfl, rfl, rfl⟩, by simp only [evalAlu2]; cases w64_lt a b <;> rfl⟩⟩
      | .bit     => ⟨semBool, ULift.up (w64_bit a b),     ⟨tyInterp_bool, ⟨a, b, rfl, rfl, rfl⟩, by simp only [evalAlu2]; cases w64_bit a b <;> rfl⟩⟩
  | _, _, _, _, .betaAlu3 (op := op) (a := a) (b := b) (c := c) _ => fun _ _ =>
      match op with
      | .addLo   => ⟨semW64, ULift.up (w64_add_lo a b c),   ⟨tyInterp_w64, ⟨a, b, c, rfl, rfl, rfl, rfl⟩, rfl⟩⟩
      | .addCout => ⟨semW64, ULift.up (w64_add_cout a b c), ⟨tyInterp_w64, ⟨a, b, c, rfl, rfl, rfl, rfl⟩, rfl⟩⟩
      | .subLo   => ⟨semW64, ULift.up (w64_sub_lo a b c),   ⟨tyInterp_w64, ⟨a, b, c, rfl, rfl, rfl, rfl⟩, rfl⟩⟩
      | .subBout => ⟨semW64, ULift.up (w64_sub_bout a b c), ⟨tyInterp_w64, ⟨a, b, c, rfl, rfl, rfl, rfl⟩, rfl⟩⟩
      | .cmov    => ⟨semW64, ULift.up (w64_cmov a b c),     ⟨tyInterp_w64, ⟨a, b, c, rfl, rfl, rfl, rfl⟩, rfl⟩⟩
  | _, _, _, _, .betaSliceLen (ws := ws) hl _ => fun _ _ =>
      ⟨semW64, ULift.up (slice_len ⟨ws, hl⟩), ⟨tyInterp_w64, ⟨⟨ws, hl⟩, ⟨hl, rfl⟩, rfl⟩, rfl⟩⟩
  | _, _, _, _, .betaSliceGet (ws := ws) (i := i) hl _ => fun _ _ =>
      ⟨semW64, ULift.up (slice_get ⟨ws, hl⟩ i), ⟨tyInterp_w64, ⟨⟨ws, hl⟩, i, ⟨hl, rfl⟩, rfl, rfl⟩, rfl⟩⟩
  | _, _, _, _, .betaSliceSet (ws := ws) (i := i) (v := v) hl _ => fun _ _ =>
      ⟨semSlice, ULift.up (slice_set ⟨ws, hl⟩ i v), ⟨tyInterp_slice, ⟨⟨ws, hl⟩, i, v, ⟨hl, rfl⟩, rfl, rfl, rfl⟩, ⟨(slice_set ⟨ws, hl⟩ i v).hlen, rfl⟩⟩⟩
  | _, _, _, _, .betaSliceZero (n := n) _ => fun _ _ =>
      ⟨semSlice, ULift.up (slice_zero n), ⟨tyInterp_slice, ⟨n, rfl, rfl⟩, ⟨(slice_zero n).hlen, rfl⟩⟩⟩
  | _, _, _, _, .betaSilvmStepIdle (st := st) hc hp hi hs hStat => fun ρ hρ =>
      let ⟨vp, ⟨hDp⟩⟩ := valAt (soundness_typing hp) hρ tyInterp_slice
      let ⟨vi, ⟨hDi⟩⟩ := valAt (soundness_typing hi) hρ tyInterp_slice
      let ⟨vs, ⟨hDs⟩⟩ := valAt (soundness_typing hs) hρ tyInterp_vmState
      let ⟨vc, ⟨hDc1, hDc2⟩⟩ := convAt (soundness_conv hStat) hρ tyInterp_w64
      have hStat1 : Denotes ρ (.VmStatus st) (w64Dyn vs.down.status) := ⟨vs.down, hDs, rfl⟩
      have hStEq : vs.down.status = _ :=
        ULift.up.inj (dyn_snd_eq ((denUniq hStat1 hDc1).trans (denUniq hDc2 rfl)))
      ⟨semVmState, vs, ⟨tyInterp_vmState, ⟨vp.down, vi.down, vs.down, hDp, hDi, hDs, by rw [Silicon.silvm_step_idle _ _ _ (hStEq ▸ hc)]⟩, hDs⟩⟩
  | _, _, _, _, .betaSilvmExecZero hp hi hs => fun ρ hρ =>
      let ⟨vp, ⟨hDp⟩⟩ := valAt (soundness_typing hp) hρ tyInterp_slice
      let ⟨vi, ⟨hDi⟩⟩ := valAt (soundness_typing hi) hρ tyInterp_slice
      let ⟨vs, ⟨hDs⟩⟩ := valAt (soundness_typing hs) hρ tyInterp_vmState
      ⟨semVmState, vs, ⟨tyInterp_vmState, ⟨vp.down, vi.down, vs.down, 0, hDp, hDi, hDs, rfl, rfl⟩, hDs⟩⟩
  | _, _, _, _, .betaSilvmExecIdle (st := st) hc hp hi hs hg hStat => fun ρ hρ =>
      let ⟨vp, ⟨hDp⟩⟩ := valAt (soundness_typing hp) hρ tyInterp_slice
      let ⟨vi, ⟨hDi⟩⟩ := valAt (soundness_typing hi) hρ tyInterp_slice
      let ⟨vs, ⟨hDs⟩⟩ := valAt (soundness_typing hs) hρ tyInterp_vmState
      let ⟨vg, ⟨hDg⟩⟩ := valAt (soundness_typing hg) hρ tyInterp_w64
      let ⟨vc, ⟨hDc1, hDc2⟩⟩ := convAt (soundness_conv hStat) hρ tyInterp_w64
      have hStat1 : Denotes ρ (.VmStatus st) (w64Dyn vs.down.status) := ⟨vs.down, hDs, rfl⟩
      have hStEq : vs.down.status = _ :=
        ULift.up.inj (dyn_snd_eq ((denUniq hStat1 hDc1).trans (denUniq hDc2 rfl)))
      ⟨semVmState, vs, ⟨tyInterp_vmState, ⟨vp.down, vi.down, vs.down, vg.down, hDp, hDi, hDs, hDg, by rw [Silicon.silvm_exec_idle _ _ _ _ (hStEq ▸ hc)]⟩, hDs⟩⟩
  | _, _, _, _, .betaSilvmExecHalf (g := g) hg hp hi hs => fun ρ hρ =>
      let ⟨vp, ⟨hDp⟩⟩ := valAt (soundness_typing hp) hρ tyInterp_slice
      let ⟨vi, ⟨hDi⟩⟩ := valAt (soundness_typing hi) hρ tyInterp_slice
      let ⟨vs, ⟨hDs⟩⟩ := valAt (soundness_typing hs) hρ tyInterp_vmState
      have hnz := w64_eq_zero_false_of_ne hg
      have hStep := Silicon.OP_AX_SILVM_EXEC_STEP vp.down vi.down vs.down g hnz
      let h := w64_shr g 1
      let s2 := silvm_exec vp.down vi.down (silvm_exec vp.down vi.down vs.down h) h
      have hS2 : Denotes ρ (.SilVMExec _ _ (.SilVMExec _ _ _ (.W64Lit h)) (.W64Lit h)) (vmDyn s2) :=
        ⟨vp.down, vi.down, _, h, hDp, hDi, ⟨vp.down, vi.down, vs.down, h, hDp, hDi, hDs, rfl, rfl⟩, rfl, rfl⟩
      ⟨semVmState, ULift.up (silvm_exec vp.down vi.down vs.down g),
       ⟨tyInterp_vmState, ⟨vp.down, vi.down, vs.down, g, hDp, hDi, hDs, rfl, rfl⟩, by
          dsimp only at hStep ⊢
          cases hb : w64_bit g 0 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hStep ⊢
          · rw [hStep]; exact hS2
          · rw [hStep]; exact ⟨vp.down, vi.down, s2, hDp, hDi, hS2, rfl⟩⟩⟩
  | _, _, _, _, .betaSilvmStepGround (p := p) (i := i) (m := m) (pc := pc) (stv := stv) (regs := regs) _ => fun _ _ =>
      let st1 := silvm_step p i ⟨pc, stv, regs, m⟩
      ⟨semVmState, ULift.up st1,
       ⟨tyInterp_vmState,
        ⟨p, i, ⟨pc, stv, regs, m⟩, ⟨p.hlen, rfl⟩, ⟨i.hlen, rfl⟩, ⟨pc, stv, regs, m, rfl, rfl, fun _ => rfl, ⟨m.hlen, rfl⟩, rfl⟩, rfl⟩,
        ⟨st1.pc, st1.status, st1.regs, st1.mem, rfl, rfl, fun _ => rfl, ⟨st1.mem.hlen, rfl⟩, by cases st1; rfl⟩⟩⟩
  | _, _, _, _, .congPi hu1 hu2 hA hB => fun ρ hρ =>
      let ⟨vA, ⟨hDA1, hDA2⟩⟩ := convAt (soundness_conv hA) hρ (tyInterp_sort hu1)
      let TA := decodeTy _ vA
      have hTyA : TyInterp ρ _ TA := tyInterp_of_denotes hu1 hDA1
      let vBfn : (a : TA.Dom) → Σ vB : (semSort _).Dom, PLift (Denotes (⟨TA, a⟩ :: ρ) _ ⟨semSort _, vB⟩ ∧ Denotes (⟨TA, a⟩ :: ρ) _ ⟨semSort _, vB⟩) :=
        fun a => convAt (soundness_conv hB) (EnvOk.cons hρ hTyA) (tyInterp_sort hu2)
      let TB : TA.Dom → SemTy := fun a => decodeTy _ (vBfn a).1
      ⟨semSort (max _ _),
       encodeTy (max _ _) (by momega) (semPi _ _ TA (decodeTy_level hu1 vA) TB) (semPi_level hu1 (by momega) _ _ TB),
       ⟨tyInterp_sort (by momega),
        ⟨hu1, hu2, vA, TB, hDA1, fun a => ⟨(vBfn a).1, (vBfn a).2.down.1, rfl⟩, rfl⟩,
        ⟨hu1, hu2, vA, TB, hDA2, fun a => ⟨(vBfn a).1, (vBfn a).2.down.2, rfl⟩, rfl⟩⟩⟩
  | _, _, _, _, .congSigma hu1 hu2 hA hB => fun ρ hρ =>
      let ⟨vA, ⟨hDA1, hDA2⟩⟩ := convAt (soundness_conv hA) hρ (tyInterp_sort hu1)
      let TA := decodeTy _ vA
      have hTyA : TyInterp ρ _ TA := tyInterp_of_denotes hu1 hDA1
      let vBfn : (a : TA.Dom) → Σ vB : (semSort _).Dom, PLift (Denotes (⟨TA, a⟩ :: ρ) _ ⟨semSort _, vB⟩ ∧ Denotes (⟨TA, a⟩ :: ρ) _ ⟨semSort _, vB⟩) :=
        fun a => convAt (soundness_conv hB) (EnvOk.cons hρ hTyA) (tyInterp_sort hu2)
      let TB : TA.Dom → SemTy := fun a => decodeTy _ (vBfn a).1
      ⟨semSort (max _ _),
       encodeTy (max _ _) (by momega) (semSigma _ _ TA (decodeTy_level hu1 vA) TB) (semSigma_level hu1 hu2 _ _ TB),
       ⟨tyInterp_sort (by momega),
        ⟨hu1, hu2, vA, TB, hDA1, fun a => ⟨(vBfn a).1, (vBfn a).2.down.1, rfl⟩, rfl⟩,
        ⟨hu1, hu2, vA, TB, hDA2, fun a => ⟨(vBfn a).1, (vBfn a).2.down.2, rfl⟩, rfl⟩⟩⟩
  | _, _, _, _, .congLift (u1 := u1) (v1 := v1) (u2 := u2) (v2 := v2) hu1 hv1 hu2 hv2 heqU heqM hA => fun ρ hρ =>
      let ⟨vA, ⟨hDA1, hDA2⟩⟩ := convAt (soundness_conv hA) hρ (tyInterp_sort hu1)
      ⟨semSort (max u1 v1),
       encodeTy (max u1 v1) (by momega) (semLift u1 (max u1 v1) (decodeTy u1 vA)) (semLift_level (Nat.le_max_left _ _) (by momega) _),
       ⟨tyInterp_sort (by momega), ⟨hu1, hv1, vA, hDA1, rfl⟩,
        by
          subst heqU
          exact ⟨hu1, hv2, vA, hDA2, dyn_semLift_eq (Nat.le_max_left _ _) (Nat.le_max_left _ _) (by momega) (by momega) (decodeTy u1 vA) heqM⟩⟩⟩
  | _, _, _, _, .congApp hu1 hu2 hA hB hf ha => fun ρ hρ =>
      let ⟨vA, ⟨hDenA⟩⟩ := valAt (soundness_typing hA) hρ (tyInterp_sort hu1)
      let TA := decodeTy _ vA
      have hTyA : TyInterp ρ _ TA := tyInterp_of_denotes hu1 hDenA
      let vBfn : (a : TA.Dom) → Σ vB : (semSort _).Dom, PLift (Denotes (⟨TA, a⟩ :: ρ) _ ⟨semSort _, vB⟩) :=
        fun a => valAt (soundness_typing hB) (EnvOk.cons hρ hTyA) (tyInterp_sort hu2)
      let TB : TA.Dom → SemTy := fun a => decodeTy _ (vBfn a).1
      have hTB : ∀ a, (TB a).level = _ := fun a => decodeTy_level hu2 (vBfn a).1
      have hTyPi : TyInterp ρ (.Pi _ _ _ _) (semPi _ _ TA (decodeTy_level hu1 vA) TB) :=
        tyInterp_of_encode (by momega : max _ _ ≤ 3) ⟨hu1, hu2, vA, TB, hDenA, fun a => ⟨(vBfn a).1, (vBfn a).2.down, rfl⟩, rfl⟩
      let ⟨vf, ⟨hDf1, hDf2⟩⟩ := convAt (soundness_conv hf) hρ hTyPi
      let ⟨va, ⟨hDa1, hDa2⟩⟩ := convAt (soundness_conv ha) hρ hTyA
      ⟨TB va, unpackPi hu1 (by momega) TA (decodeTy_level hu1 vA) TB hTB vf va,
       ⟨(tyInterp_subst0 hDa1).mp (tyInterp_of_denotes hu2 (vBfn va).2.down),
        ⟨hu1, by momega, vA, TB, hTB, vf, va, hDenA, by simp only [show _ ≤ 3 from hu2, ↓reduceDIte]; exact fun a => ⟨(vBfn a).1, (vBfn a).2.down, rfl⟩, hDf1, hDa1, rfl⟩,
        ⟨hu1, by momega, vA, TB, hTB, vf, va, hDenA, by simp only [show _ ≤ 3 from hu2, ↓reduceDIte]; exact fun a => ⟨(vBfn a).1, (vBfn a).2.down, rfl⟩, hDf2, hDa2, rfl⟩⟩⟩
  | _, _, _, _, .congFst hu1 hu2 hA hB hp => fun ρ hρ =>
      let ⟨vA, ⟨hDenA⟩⟩ := valAt (soundness_typing hA) hρ (tyInterp_sort hu1)
      let TA := decodeTy _ vA
      have hTyA : TyInterp ρ _ TA := tyInterp_of_denotes hu1 hDenA
      let vBfn : (a : TA.Dom) → Σ vB : (semSort _).Dom, PLift (Denotes (⟨TA, a⟩ :: ρ) _ ⟨semSort _, vB⟩) :=
        fun a => valAt (soundness_typing hB) (EnvOk.cons hρ hTyA) (tyInterp_sort hu2)
      let TB : TA.Dom → SemTy := fun a => decodeTy _ (vBfn a).1
      have hTySig : TyInterp ρ (.Sigma _ _ _ _) (semSigma _ _ TA (decodeTy_level hu1 vA) TB) :=
        tyInterp_of_encode (by momega : max _ _ ≤ 3) ⟨hu1, hu2, vA, TB, hDenA, fun a => ⟨(vBfn a).1, (vBfn a).2.down, rfl⟩, rfl⟩
      let ⟨vp, ⟨hDp1, hDp2⟩⟩ := convAt (soundness_conv hp) hρ hTySig
      ⟨TA, fstSigma hu1 hu2 TA (decodeTy_level hu1 vA) TB vp,
       ⟨hTyA,
        ⟨hu1, hu2, vA, TB, vp, hDenA, fun a => ⟨(vBfn a).1, (vBfn a).2.down, rfl⟩, hDp1, rfl⟩,
        ⟨hu1, hu2, vA, TB, vp, hDenA, fun a => ⟨(vBfn a).1, (vBfn a).2.down, rfl⟩, hDp2, rfl⟩⟩⟩
  | _, _, _, _, .congSnd hu1 hu2 hA hB hp => fun ρ hρ =>
      let ⟨vA, ⟨hDenA⟩⟩ := valAt (soundness_typing hA) hρ (tyInterp_sort hu1)
      let TA := decodeTy _ vA
      have hTyA : TyInterp ρ _ TA := tyInterp_of_denotes hu1 hDenA
      let vBfn : (a : TA.Dom) → Σ vB : (semSort _).Dom, PLift (Denotes (⟨TA, a⟩ :: ρ) _ ⟨semSort _, vB⟩) :=
        fun a => valAt (soundness_typing hB) (EnvOk.cons hρ hTyA) (tyInterp_sort hu2)
      let TB : TA.Dom → SemTy := fun a => decodeTy _ (vBfn a).1
      have hTB : ∀ a, (TB a).level = _ := fun a => decodeTy_level hu2 (vBfn a).1
      have hTySig : TyInterp ρ (.Sigma _ _ _ _) (semSigma _ _ TA (decodeTy_level hu1 vA) TB) :=
        tyInterp_of_encode (by momega : max _ _ ≤ 3) ⟨hu1, hu2, vA, TB, hDenA, fun a => ⟨(vBfn a).1, (vBfn a).2.down, rfl⟩, rfl⟩
      let ⟨vp, ⟨hDp1, hDp2⟩⟩ := convAt (soundness_conv hp) hρ hTySig
      let va := fstSigma hu1 hu2 TA (decodeTy_level hu1 vA) TB vp
      have hF1 : Denotes ρ (.Fst _ _ _ _ _) ⟨TA, va⟩ :=
        ⟨hu1, hu2, vA, TB, vp, hDenA, fun a => ⟨(vBfn a).1, (vBfn a).2.down, rfl⟩, hDp1, rfl⟩
      ⟨TB va, sndSigma hu1 hu2 TA (decodeTy_level hu1 vA) TB hTB vp,
       ⟨(tyInterp_subst0 hF1).mp (tyInterp_of_denotes hu2 (vBfn va).2.down),
        ⟨hu1, hu2, vA, TB, hTB, vp, hDenA, fun a => ⟨(vBfn a).1, (vBfn a).2.down, rfl⟩, hDp1, rfl⟩,
        ⟨hu1, hu2, vA, TB, hTB, vp, hDenA, fun a => ⟨(vBfn a).1, (vBfn a).2.down, rfl⟩, hDp2, rfl⟩⟩⟩
  | _, _, _, _, .congLiftLower hu hv hA he => fun ρ hρ =>
      let ⟨vA, ⟨hDenA⟩⟩ := valAt (soundness_typing hA) hρ (tyInterp_sort hu)
      let ⟨ve, ⟨hDe1, hDe2⟩⟩ := convAt (soundness_conv he) hρ (tyInterp_of_encode (by momega : max _ _ ≤ 3) ⟨hu, hv, vA, hDenA, rfl⟩)
      ⟨decodeTy _ vA, unpackLift (Nat.le_max_left _ _) (by momega) _ (decodeTy_level hu vA) ve,
       ⟨tyInterp_of_denotes hu hDenA, ⟨hu, hv, vA, ve, hDenA, hDe1, rfl⟩, ⟨hu, hv, vA, ve, hDenA, hDe2, rfl⟩⟩⟩
  | _, _, _, _, .congSucc hn => fun ρ hρ =>
      let ⟨vn, ⟨hDn1, hDn2⟩⟩ := convAt (soundness_conv hn) hρ tyInterp_nat
      ⟨semNat, ULift.up (vn.down + 1), ⟨tyInterp_nat, ⟨vn.down, hDn1, rfl⟩, ⟨vn.down, hDn2, rfl⟩⟩⟩
  | _, _, _, _, .congIdF hu hA ha hb => fun ρ hρ =>
      let ⟨vA, ⟨hDA1, hDA2⟩⟩ := convAt (soundness_conv hA) hρ (tyInterp_sort hu)
      let ⟨va, ⟨hDa1, hDa2⟩⟩ := convAt (soundness_conv ha) hρ (tyInterp_of_denotes hu hDA1)
      let ⟨vb, ⟨hDb1, hDb2⟩⟩ := convAt (soundness_conv hb) hρ (tyInterp_of_denotes hu hDA1)
      ⟨semSort _, encodeTy _ hu (semEq _ (decodeTy _ vA) va vb) (semEq_level hu _ va vb),
       ⟨tyInterp_sort hu, ⟨hu, vA, va, vb, hDA1, hDa1, hDb1, rfl⟩, ⟨hu, vA, va, vb, hDA2, hDa2, hDb2, rfl⟩⟩⟩
  | _, _, _, _, .congEqS hu hA ha hb => fun ρ hρ =>
      let ⟨vA, ⟨hDA1, hDA2⟩⟩ := convAt (soundness_conv hA) hρ (tyInterp_sort hu)
      let ⟨va, ⟨hDa1, hDa2⟩⟩ := convAt (soundness_conv ha) hρ (tyInterp_of_denotes hu hDA1)
      let ⟨vb, ⟨hDb1, hDb2⟩⟩ := convAt (soundness_conv hb) hρ (tyInterp_of_denotes hu hDA1)
      ⟨semSort _, encodeTy _ hu (semEq _ (decodeTy _ vA) va vb) (semEq_level hu _ va vb),
       ⟨tyInterp_sort hu, ⟨hu, vA, va, vb, hDA1, hDa1, hDb1, rfl⟩, ⟨hu, vA, va, vb, hDA2, hDa2, hDb2, rfl⟩⟩⟩
  | _, _, _, _, .congMkVmState hpc hst hregs hmem => fun ρ hρ =>
      let ⟨vpc, ⟨hDpc1, hDpc2⟩⟩ := convAt (soundness_conv hpc) hρ tyInterp_w64
      let ⟨vst, ⟨hDst1, hDst2⟩⟩ := convAt (soundness_conv hst) hρ tyInterp_w64
      let rPair : (k : Fin 16) → Σ v : semW64.Dom, PLift (Denotes ρ _ ⟨semW64, v⟩ ∧ Denotes ρ _ ⟨semW64, v⟩) :=
        fun k => convAt (soundness_conv (hregs k)) hρ tyInterp_w64
      let ⟨vmem, ⟨hDmem1, hDmem2⟩⟩ := convAt (soundness_conv hmem) hρ tyInterp_slice
      ⟨semVmState, ULift.up (mk_vm_state vpc.down vst.down (fun k => (rPair k).1.down) vmem.down),
       ⟨tyInterp_vmState,
        ⟨vpc.down, vst.down, fun k => (rPair k).1.down, vmem.down, hDpc1, hDst1, fun k => (rPair k).2.down.1, hDmem1, rfl⟩,
        ⟨vpc.down, vst.down, fun k => (rPair k).1.down, vmem.down, hDpc2, hDst2, fun k => (rPair k).2.down.2, hDmem2, rfl⟩⟩⟩
  | _, _, _, _, .congAlu1 (op := op) ha => fun ρ hρ =>
      let ⟨va, ⟨hDa1, hDa2⟩⟩ := convAt (soundness_conv ha) hρ tyInterp_w64
      match op with
      | .clz => ⟨semW64, ULift.up (w64_clz va.down), ⟨tyInterp_w64, ⟨va.down, hDa1, rfl⟩, ⟨va.down, hDa2, rfl⟩⟩⟩
  | _, _, _, _, .congAlu2 (op := op) ha hb => fun ρ hρ =>
      let ⟨va, ⟨hDa1, hDa2⟩⟩ := convAt (soundness_conv ha) hρ tyInterp_w64
      let ⟨vb, ⟨hDb1, hDb2⟩⟩ := convAt (soundness_conv hb) hρ tyInterp_w64
      match op with
      | .mulLo   => ⟨semW64, ULift.up (w64_mul_lo va.down vb.down),   ⟨tyInterp_w64, ⟨va.down, vb.down, hDa1, hDb1, rfl⟩, ⟨va.down, vb.down, hDa2, hDb2, rfl⟩⟩⟩
      | .mulHi   => ⟨semW64, ULift.up (w64_mul_hi va.down vb.down),   ⟨tyInterp_w64, ⟨va.down, vb.down, hDa1, hDb1, rfl⟩, ⟨va.down, vb.down, hDa2, hDb2, rfl⟩⟩⟩
      | .clmulLo => ⟨semW64, ULift.up (w64_clmul_lo va.down vb.down), ⟨tyInterp_w64, ⟨va.down, vb.down, hDa1, hDb1, rfl⟩, ⟨va.down, vb.down, hDa2, hDb2, rfl⟩⟩⟩
      | .clmulHi => ⟨semW64, ULift.up (w64_clmul_hi va.down vb.down), ⟨tyInterp_w64, ⟨va.down, vb.down, hDa1, hDb1, rfl⟩, ⟨va.down, vb.down, hDa2, hDb2, rfl⟩⟩⟩
      | .shl     => ⟨semW64, ULift.up (w64_shl va.down vb.down),      ⟨tyInterp_w64, ⟨va.down, vb.down, hDa1, hDb1, rfl⟩, ⟨va.down, vb.down, hDa2, hDb2, rfl⟩⟩⟩
      | .shr     => ⟨semW64, ULift.up (w64_shr va.down vb.down),      ⟨tyInterp_w64, ⟨va.down, vb.down, hDa1, hDb1, rfl⟩, ⟨va.down, vb.down, hDa2, hDb2, rfl⟩⟩⟩
      | .and     => ⟨semW64, ULift.up (w64_and va.down vb.down),      ⟨tyInterp_w64, ⟨va.down, vb.down, hDa1, hDb1, rfl⟩, ⟨va.down, vb.down, hDa2, hDb2, rfl⟩⟩⟩
      | .or      => ⟨semW64, ULift.up (w64_or va.down vb.down),       ⟨tyInterp_w64, ⟨va.down, vb.down, hDa1, hDb1, rfl⟩, ⟨va.down, vb.down, hDa2, hDb2, rfl⟩⟩⟩
      | .xor     => ⟨semW64, ULift.up (w64_xor va.down vb.down),      ⟨tyInterp_w64, ⟨va.down, vb.down, hDa1, hDb1, rfl⟩, ⟨va.down, vb.down, hDa2, hDb2, rfl⟩⟩⟩
      | .eq      => ⟨semBool, ULift.up (w64_eq va.down vb.down),      ⟨tyInterp_bool, ⟨va.down, vb.down, hDa1, hDb1, rfl⟩, ⟨va.down, vb.down, hDa2, hDb2, rfl⟩⟩⟩
      | .lt      => ⟨semBool, ULift.up (w64_lt va.down vb.down),      ⟨tyInterp_bool, ⟨va.down, vb.down, hDa1, hDb1, rfl⟩, ⟨va.down, vb.down, hDa2, hDb2, rfl⟩⟩⟩
      | .bit     => ⟨semBool, ULift.up (w64_bit va.down vb.down),     ⟨tyInterp_bool, ⟨va.down, vb.down, hDa1, hDb1, rfl⟩, ⟨va.down, vb.down, hDa2, hDb2, rfl⟩⟩⟩
  | _, _, _, _, .congAlu3 (op := op) ha hb hc => fun ρ hρ =>
      let ⟨va, ⟨hDa1, hDa2⟩⟩ := convAt (soundness_conv ha) hρ tyInterp_w64
      let ⟨vb, ⟨hDb1, hDb2⟩⟩ := convAt (soundness_conv hb) hρ tyInterp_w64
      let ⟨vc, ⟨hDc1, hDc2⟩⟩ := convAt (soundness_conv hc) hρ tyInterp_w64
      match op with
      | .addLo   => ⟨semW64, ULift.up (w64_add_lo va.down vb.down vc.down),   ⟨tyInterp_w64, ⟨va.down, vb.down, vc.down, hDa1, hDb1, hDc1, rfl⟩, ⟨va.down, vb.down, vc.down, hDa2, hDb2, hDc2, rfl⟩⟩⟩
      | .addCout => ⟨semW64, ULift.up (w64_add_cout va.down vb.down vc.down), ⟨tyInterp_w64, ⟨va.down, vb.down, vc.down, hDa1, hDb1, hDc1, rfl⟩, ⟨va.down, vb.down, vc.down, hDa2, hDb2, hDc2, rfl⟩⟩⟩
      | .subLo   => ⟨semW64, ULift.up (w64_sub_lo va.down vb.down vc.down),   ⟨tyInterp_w64, ⟨va.down, vb.down, vc.down, hDa1, hDb1, hDc1, rfl⟩, ⟨va.down, vb.down, vc.down, hDa2, hDb2, hDc2, rfl⟩⟩⟩
      | .subBout => ⟨semW64, ULift.up (w64_sub_bout va.down vb.down vc.down), ⟨tyInterp_w64, ⟨va.down, vb.down, vc.down, hDa1, hDb1, hDc1, rfl⟩, ⟨va.down, vb.down, vc.down, hDa2, hDb2, hDc2, rfl⟩⟩⟩
      | .cmov    => ⟨semW64, ULift.up (w64_cmov va.down vb.down vc.down),     ⟨tyInterp_w64, ⟨va.down, vb.down, vc.down, hDa1, hDb1, hDc1, rfl⟩, ⟨va.down, vb.down, vc.down, hDa2, hDb2, hDc2, rfl⟩⟩⟩
  | _, _, _, _, .congSliceLen hs => fun ρ hρ =>
      let ⟨vs, ⟨hDs1, hDs2⟩⟩ := convAt (soundness_conv hs) hρ tyInterp_slice
      ⟨semW64, ULift.up (slice_len vs.down), ⟨tyInterp_w64, ⟨vs.down, hDs1, rfl⟩, ⟨vs.down, hDs2, rfl⟩⟩⟩
  | _, _, _, _, .congSliceGet hs hi => fun ρ hρ =>
      let ⟨vs, ⟨hDs1, hDs2⟩⟩ := convAt (soundness_conv hs) hρ tyInterp_slice
      let ⟨vi, ⟨hDi1, hDi2⟩⟩ := convAt (soundness_conv hi) hρ tyInterp_w64
      ⟨semW64, ULift.up (slice_get vs.down vi.down), ⟨tyInterp_w64, ⟨vs.down, vi.down, hDs1, hDi1, rfl⟩, ⟨vs.down, vi.down, hDs2, hDi2, rfl⟩⟩⟩
  | _, _, _, _, .congSliceSet hs hi hv => fun ρ hρ =>
      let ⟨vs, ⟨hDs1, hDs2⟩⟩ := convAt (soundness_conv hs) hρ tyInterp_slice
      let ⟨vi, ⟨hDi1, hDi2⟩⟩ := convAt (soundness_conv hi) hρ tyInterp_w64
      let ⟨vv, ⟨hDv1, hDv2⟩⟩ := convAt (soundness_conv hv) hρ tyInterp_w64
      ⟨semSlice, ULift.up (slice_set vs.down vi.down vv.down), ⟨tyInterp_slice, ⟨vs.down, vi.down, vv.down, hDs1, hDi1, hDv1, rfl⟩, ⟨vs.down, vi.down, vv.down, hDs2, hDi2, hDv2, rfl⟩⟩⟩
  | _, _, _, _, .congSliceZero hn => fun ρ hρ =>
      let ⟨vn, ⟨hDn1, hDn2⟩⟩ := convAt (soundness_conv hn) hρ tyInterp_w64
      ⟨semSlice, ULift.up (slice_zero vn.down), ⟨tyInterp_slice, ⟨vn.down, hDn1, rfl⟩, ⟨vn.down, hDn2, rfl⟩⟩⟩
  | _, _, _, _, .congSilvmStep hp hi hs => fun ρ hρ =>
      let ⟨vp, ⟨hDp1, hDp2⟩⟩ := convAt (soundness_conv hp) hρ tyInterp_slice
      let ⟨vi, ⟨hDi1, hDi2⟩⟩ := convAt (soundness_conv hi) hρ tyInterp_slice
      let ⟨vs, ⟨hDs1, hDs2⟩⟩ := convAt (soundness_conv hs) hρ tyInterp_vmState
      ⟨semVmState, ULift.up (silvm_step vp.down vi.down vs.down), ⟨tyInterp_vmState, ⟨vp.down, vi.down, vs.down, hDp1, hDi1, hDs1, rfl⟩, ⟨vp.down, vi.down, vs.down, hDp2, hDi2, hDs2, rfl⟩⟩⟩
  | _, _, _, _, .congSilvmExec hp hi hs hg => fun ρ hρ =>
      let ⟨vp, ⟨hDp1, hDp2⟩⟩ := convAt (soundness_conv hp) hρ tyInterp_slice
      let ⟨vi, ⟨hDi1, hDi2⟩⟩ := convAt (soundness_conv hi) hρ tyInterp_slice
      let ⟨vs, ⟨hDs1, hDs2⟩⟩ := convAt (soundness_conv hs) hρ tyInterp_vmState
      let ⟨vg, ⟨hDg1, hDg2⟩⟩ := convAt (soundness_conv hg) hρ tyInterp_w64
      ⟨semVmState, ULift.up (silvm_exec vp.down vi.down vs.down vg.down), ⟨tyInterp_vmState, ⟨vp.down, vi.down, vs.down, vg.down, hDp1, hDi1, hDs1, hDg1, rfl⟩, ⟨vp.down, vi.down, vs.down, vg.down, hDp2, hDi2, hDs2, hDg2, rfl⟩⟩⟩
  | _, _, _, _, .congVmPc hs => fun ρ hρ =>
      let ⟨vs, ⟨hDs1, hDs2⟩⟩ := convAt (soundness_conv hs) hρ tyInterp_vmState
      ⟨semW64, ULift.up (vm_pc vs.down), ⟨tyInterp_w64, ⟨vs.down, hDs1, rfl⟩, ⟨vs.down, hDs2, rfl⟩⟩⟩
  | _, _, _, _, .congVmStatus hs => fun ρ hρ =>
      let ⟨vs, ⟨hDs1, hDs2⟩⟩ := convAt (soundness_conv hs) hρ tyInterp_vmState
      ⟨semW64, ULift.up (vm_status vs.down), ⟨tyInterp_w64, ⟨vs.down, hDs1, rfl⟩, ⟨vs.down, hDs2, rfl⟩⟩⟩
  | _, _, _, _, .congVmReg hs => fun ρ hρ =>
      let ⟨vs, ⟨hDs1, hDs2⟩⟩ := convAt (soundness_conv hs) hρ tyInterp_vmState
      ⟨semW64, ULift.up (vm_reg _ vs.down), ⟨tyInterp_w64, ⟨vs.down, hDs1, rfl⟩, ⟨vs.down, hDs2, rfl⟩⟩⟩
  | _, _, _, _, .congVmMem hs => fun ρ hρ =>
      let ⟨vs, ⟨hDs1, hDs2⟩⟩ := convAt (soundness_conv hs) hρ tyInterp_vmState
      ⟨semSlice, ULift.up (vm_mem vs.down), ⟨tyInterp_slice, ⟨vs.down, hDs1, rfl⟩, ⟨vs.down, hDs2, rfl⟩⟩⟩

end

/-! ## 4. Relative Consistency of `2LTT-SILICON-A` (100% Constructive!) -/

/-- **Relative Consistency Theorem (`2LTT-SILICON-A`, Module A, `caps = 0`, `axiom_mask = 0x0000`):**
    No closed term `t` has type `Empty` in `2LTT-SILICON-A` (including all 30 primitive silicon axioms). -/
theorem silicon_2ltt_a_consistent (t : Tm) : ¬ Nonempty (HasType [] t .Empty) := by
  rintro ⟨ht⟩
  let ⟨T, v, ⟨hTy, _⟩⟩ := soundness_typing ht [] EnvOk.nil
  have hEq : T = semEmpty := tyInterp_unique hTy tyInterp_empty
  exact PEmpty.elim (hEq ▸ v).down

end Silicon2LTT.Soundness

namespace Silicon2LTT

/-- Re-export of the main consistency theorem at top-level namespace `Silicon2LTT`. -/
theorem silicon_2ltt_a_consistent (t : Tm) : ¬ Nonempty (HasType [] t .Empty) :=
  Soundness.silicon_2ltt_a_consistent t

end Silicon2LTT
