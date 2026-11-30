import Silicon2LTT.Denote

/-!
# `Silicon2LTT.DenoteMacros`: Syntactic Macro Denotation Lemmas

Proves exact `Denotes` characterization lemmas for all Church-style syntactic macros in
`Silicon2LTT.Syntax` and `Silicon2LTT.Typing` (`Tm.arr`, `Tm.appArr`, `Tm.prod`,
`Tm.boolIte`, `Tm.UnitAt`, `Tm.ttAt`, `Tm.natOfNat`, `Tm.natStepTy`, `Tm.w64BinStepTy`,
`Tm.w64ExtHypTy`, and all `IWDesc` descriptor/children/IH/step/map macros), plus basic
equational lemmas on `Silicon.silvm_step`, `Silicon.silvm_exec`, and `Silicon.w64_bin_rec`.

Purely constructive: zero incomplete proofs, zero custom postulates, zero `Classical.choice`.
-/

namespace Silicon2LTT.Model

open Silicon2LTT
open Silicon2LTT.Silicon
open Silicon2LTT.Sem

/-! ## 1. Basic Silicon Equational Lemmas, Proof-Irrelevant Rewrite Helpers & Shifting -/

theorem w64_eq_self_zero : w64_eq 0 0 = true := by decide

theorem w64_eq_zero_false_of_ne {g : Word64} (hg : g ≠ 0) : w64_eq g 0 = false := by
  have hg' : g ≠ 0#64 := hg
  simp [w64_eq, hg']

theorem w64_bin_rec_zero.{u} (P : Word64 → Type u)
    (base : P 0)
    (step : (x : Word64) → w64_eq x 0 = false → P (w64_shr x 1) → P x) :
    w64_bin_rec P base step 0 = base := by
  rw [w64_bin_rec]
  simp [w64_eq]

theorem silvm_step_idle (prog inp : WordSlice) (st : VmState) (h : st.status ≠ 0) :
    silvm_step prog inp st = st :=
  Silicon.silvm_step_idle prog inp st h

theorem silvm_exec_nat_idle (prog inp : WordSlice) (st : VmState) (h : st.status ≠ 0) :
    ∀ n : Nat, silvm_exec_nat prog inp st n = st
  | 0 => rfl
  | k + 1 => by
      simp only [silvm_exec_nat, silvm_step_idle prog inp st h]
      exact silvm_exec_nat_idle prog inp st h k

theorem silvm_exec_idle (prog inp : WordSlice) (st : VmState) (gas : Word64) (h : st.status ≠ 0) :
    silvm_exec prog inp st gas = st :=
  silvm_exec_nat_idle prog inp st h gas.toNat

theorem silvm_exec_zero (prog inp : WordSlice) (st : VmState) :
    silvm_exec prog inp st 0 = st := rfl

theorem unpackPi_packPi' {u1 u2 : Nat} {h1 h1' : u1 ≤ 3} {h2 h2' : u2 ≤ 4}
    {TA : SemTy} {hA hA' : TA.level = u1}
    {TB : TA.Dom → SemTy} {hB hB' : ∀ x, (TB x).level = u2}
    (f : (x : TA.Dom) → (TB x).Dom) (x : TA.Dom) :
    unpackPi h1 h2 TA hA TB hB (packPi h1' h2' TA hA' TB hB' f) x = f x :=
  unpackPi_packPi h1 h2 TA hA TB hB f x

theorem decodeTy_encodeTy' {u : Nat} {hu : u ≤ 3} (T : SemTy) {hT : T.level = u} :
    decodeTy u (encodeTy u hu T hT) = T :=
  decodeTy_encodeTy hu T hT

theorem encodeTy_decodeTy' {u : Nat} {hu : u ≤ 3} (v : (semSort u).Dom) {hT : (decodeTy u v).level = u} :
    encodeTy u hu (decodeTy u v) hT = v :=
  encodeTy_decodeTy hu v

theorem dyn_encodeTy_eq {u1 u2 : Nat} (heq : u1 = u2) {h1 : u1 ≤ 3}
    {T : SemTy} {hT1 : T.level = u1} :
    (⟨semSort u1, encodeTy u1 h1 T hT1⟩ : Dyn) =
    ⟨semSort u2, encodeTy u2 (heq ▸ h1) T (heq ▸ hT1)⟩ := by
  subst heq; rfl

theorem denotes_natRec_of {ρ : Env} {w : Nat} (hw : w ≤ 3) {P z st n : Tm}
    (vP : (semPi 0 (w + 1) semNat rfl (fun _ => semSort w)).Dom)
    (M : Nat → SemTy) (hM : ∀ k, (M k).level = w)
    (hMotEq : natMotive w hw vP = M)
    (vz : (M 0).Dom) (vst : (semNatStepTy w hw M hM).Dom) (vn : Nat)
    (hP : Denotes ρ P ⟨semPi 0 (w + 1) semNat rfl (fun _ => semSort w), vP⟩)
    (hz : Denotes ρ z ⟨M 0, vz⟩)
    (hst : Denotes ρ st ⟨semNatStepTy w hw M hM, vst⟩)
    (hn : Denotes ρ n (natDyn vn)) :
    Denotes ρ (.NatRec w P z st n) ⟨M vn, semNatRec w hw M hM vz vst vn⟩ := by
  cases hMotEq
  exact ⟨hw, vP, hP, vz, vst, vn, hz, hst, hn, rfl⟩

theorem boolMotive_packPi (w : Nat) (hw : w ≤ 3) (f : semBool.Dom → (semSort w).Dom) (b : Bool) :
    boolMotive w hw (packPi (Nat.zero_le 3) (by omega : w + 1 ≤ 4) semBool rfl
      (fun _ => semSort w) (fun _ => semSort_level hw) f) b = decodeTy w (f (ULift.up b)) := by
  unfold boolMotive
  exact congrArg (decodeTy w)
    (unpackPi_packPi (Nat.zero_le 3) (by omega) semBool rfl (fun _ => semSort w) (fun _ => semSort_level hw) f (ULift.up b))

theorem natMotive_packPi (w : Nat) (hw : w ≤ 3) (f : semNat.Dom → (semSort w).Dom) (n : Nat) :
    natMotive w hw (packPi (Nat.zero_le 3) (by omega : w + 1 ≤ 4) semNat rfl
      (fun _ => semSort w) (fun _ => semSort_level hw) f) n = decodeTy w (f (ULift.up n)) := by
  unfold natMotive
  exact congrArg (decodeTy w)
    (unpackPi_packPi (Nat.zero_le 3) (by omega) semNat rfl (fun _ => semSort w) (fun _ => semSort_level hw) f (ULift.up n))

theorem unpackNatStep_packPi (w : Nat) (hw : w ≤ 3) (M : Nat → SemTy) (hM : ∀ n, (M n).level = w)
    (f : (k : semNat.Dom) → (M k.down).Dom → (M (k.down + 1)).Dom) (k : Nat) (ih : (M k).Dom) :
    unpackNatStep w hw M hM
      (packPi (Nat.zero_le 3) (by omega) semNat rfl
        (fun k => semPi w w (M k.down) (hM k.down) (fun _ => M (k.down + 1)))
        (fun k => semPi_same_level hw (hM k.down) _)
        (fun k => packPi hw (by omega) (M k.down) (hM k.down) (fun _ => M (k.down + 1)) (fun _ => hM (k.down + 1)) (f k)))
      k ih = f (ULift.up k) ih := by
  unfold unpackNatStep
  have h1 := unpackPi_packPi (Nat.zero_le 3) (by omega) semNat rfl
    (fun k => semPi w w (M k.down) (hM k.down) (fun _ => M (k.down + 1)))
    (fun k => semPi_same_level hw (hM k.down) _)
    (fun k => packPi hw (by omega) (M k.down) (hM k.down) (fun _ => M (k.down + 1)) (fun _ => hM (k.down + 1)) (f k))
    (ULift.up k)
  rw [h1]
  exact unpackPi_packPi hw (by omega) (M k) (hM k) (fun _ => M (k + 1)) (fun _ => hM (k + 1)) (f (ULift.up k)) ih

theorem denotes_shift_pre {ρ : Env} {t : Tm} {d : Dyn} (δ : Env) :
    Denotes ρ t d ↔ Denotes (δ ++ ρ) (t.shift δ.length 0) d :=
  denotes_shift t [] δ ρ d

theorem denotes_shift2 {ρ : Env} {t : Tm} {x1 x2 d : Dyn} :
    Denotes ρ t d ↔ Denotes (x1 :: x2 :: ρ) (t.shift 2 0) d :=
  denotes_shift t [] [x1, x2] ρ d

theorem denotes_shift3 {ρ : Env} {t : Tm} {x1 x2 x3 d : Dyn} :
    Denotes ρ t d ↔ Denotes (x1 :: x2 :: x3 :: ρ) (t.shift 3 0) d :=
  denotes_shift t [] [x1, x2, x3] ρ d

theorem denotes_shift4 {ρ : Env} {t : Tm} {x1 x2 x3 x4 d : Dyn} :
    Denotes ρ t d ↔ Denotes (x1 :: x2 :: x3 :: x4 :: ρ) (t.shift 4 0) d :=
  denotes_shift t [] [x1, x2, x3, x4] ρ d

theorem tyInterp_shift1 {ρ : Env} {A : Tm} {x : Dyn} {T : SemTy} :
    TyInterp ρ A T ↔ TyInterp (x :: ρ) (A.shift 1 0) T :=
  tyInterp_shift (ρ1 := []) (δ := [x]) (ρ2 := ρ)

theorem tyInterp_of_denotes {ρ : Env} {u : Nat} (hu : u ≤ 3) {A : Tm} {vA : (semSort u).Dom}
    (hA : Denotes ρ A ⟨semSort u, vA⟩) :
    TyInterp ρ A (decodeTy u vA) :=
  ⟨u, by simp only [TyDenotes, hu]; exact ⟨vA, hA, rfl⟩⟩

theorem tyInterp_of_encode {ρ : Env} {u : Nat} (hu : u ≤ 3) {A : Tm} {T : SemTy} {hT : T.level = u}
    (hA : Denotes ρ A ⟨semSort u, encodeTy u hu T hT⟩) :
    TyInterp ρ A T := by
  have h := tyInterp_of_denotes hu hA
  rwa [decodeTy_encodeTy hu T hT] at h

theorem tyInterp_sort {ρ : Env} {s : Stage} {u : Nat} (hu : u ≤ 3) :
    TyInterp ρ (.Sort s u) (semSort u) := by
  by_cases hlt : u < 3
  · refine ⟨u + 1, ?_⟩
    have hle : u + 1 ≤ 3 := by omega
    simp only [TyDenotes, hle]
    refine ⟨encodeTy (u + 1) hle (semSort u) (semSort_level (Nat.le_of_lt hlt)), ?_, ?_⟩
    · exact ⟨hlt, rfl⟩
    · exact (decodeTy_encodeTy hle _ _).symm
  · have hu3 : u = 3 := by omega
    subst hu3
    refine ⟨4, ?_⟩
    cases s <;> simp [TyDenotes]

/-! ### Atomic Term Denotation Constants (unambiguous `Tm` inference) -/

theorem denEmpty {ρ : Env} : Denotes ρ .Empty (ty0Dyn PEmpty.{1}) := rfl
theorem denUnit  {ρ : Env} : Denotes ρ .Unit  (ty0Dyn PUnit.{1})  := rfl
theorem denBool  {ρ : Env} : Denotes ρ .Bool  (ty0Dyn Bool)       := rfl
theorem denNat   {ρ : Env} : Denotes ρ .Nat   (ty0Dyn Nat)        := rfl
theorem denW64   {ρ : Env} : Denotes ρ .Word64 (ty0Dyn Word64)    := rfl
theorem denSlice {ρ : Env} : Denotes ρ .WordSlice (ty0Dyn WordSlice) := rfl
theorem denVm    {ρ : Env} : Denotes ρ .VmState (ty0Dyn VmState)  := rfl
theorem denSort  {ρ : Env} (s : Stage) {u : Nat} (hu : u < 3) :
    Denotes ρ (.Sort s u) (sortDyn u hu) := ⟨hu, rfl⟩
theorem denVar0  {ρ : Env} {d : Dyn} : Denotes (d :: ρ) (.Var 0) d := rfl
theorem denVar1  {ρ : Env} {d0 d1 : Dyn} : Denotes (d0 :: d1 :: ρ) (.Var 1) d1 := rfl
theorem denVar2  {ρ : Env} {d0 d1 d2 : Dyn} : Denotes (d0 :: d1 :: d2 :: ρ) (.Var 2) d2 := rfl
theorem denVar3  {ρ : Env} {d0 d1 d2 d3 : Dyn} : Denotes (d0 :: d1 :: d2 :: d3 :: ρ) (.Var 3) d3 := rfl

/-! ## 2. Direct `SemTy`-Indexed Core Term Denotation Constructors -/

theorem denotes_pi_of {ρ : Env} {u1 u2 : Nat} (hu1 : u1 ≤ 3) (hu2 : u2 ≤ 3)
    {A B : Tm} (TA : SemTy) (hTA : TA.level = u1)
    (TB : TA.Dom → SemTy) (hTB : ∀ x, (TB x).level = u2)
    (hA : Denotes ρ A ⟨semSort u1, encodeTy u1 hu1 TA hTA⟩)
    (hB : ∀ x : TA.Dom, Denotes (⟨TA, x⟩ :: ρ) B ⟨semSort u2, encodeTy u2 hu2 (TB x) (hTB x)⟩) :
    Denotes ρ (.Pi u1 u2 A B)
      ⟨semSort (max u1 u2), encodeTy (max u1 u2) (by omega)
        (semPi u1 u2 TA hTA TB) (semPi_level hu1 (by omega) TA hTA TB)⟩ := by
  let vA := encodeTy u1 hu1 TA hTA
  have hA' : Denotes ρ A ⟨semSort u1, vA⟩ := hA
  have heq : decodeTy u1 vA = TA := decodeTy_encodeTy hu1 TA hTA
  clear_value vA; cases heq
  exact ⟨hu1, hu2, vA, TB, hA',
    fun x => ⟨encodeTy u2 hu2 (TB x) (hTB x), hB x, (decodeTy_encodeTy hu2 (TB x) (hTB x)).symm⟩, rfl⟩

theorem denotes_lam_of {ρ : Env} {u1 u2 : Nat} (hu1 : u1 ≤ 3) (hu2 : u2 ≤ 3)
    {A B b : Tm} (TA : SemTy) (hTA : TA.level = u1)
    (TB : TA.Dom → SemTy) (hTB : ∀ x, (TB x).level = u2)
    (f : (x : TA.Dom) → (TB x).Dom)
    (hA : Denotes ρ A ⟨semSort u1, encodeTy u1 hu1 TA hTA⟩)
    (hB : ∀ x : TA.Dom, Denotes (⟨TA, x⟩ :: ρ) B ⟨semSort u2, encodeTy u2 hu2 (TB x) (hTB x)⟩)
    (hb : ∀ x : TA.Dom, Denotes (⟨TA, x⟩ :: ρ) b ⟨TB x, f x⟩) :
    Denotes ρ (.Lam u1 u2 A B b)
      ⟨semPi u1 u2 TA hTA TB, packPi hu1 (by omega) TA hTA TB hTB f⟩ := by
  let vA := encodeTy u1 hu1 TA hTA
  have hA' : Denotes ρ A ⟨semSort u1, vA⟩ := hA
  have heq : decodeTy u1 vA = TA := decodeTy_encodeTy hu1 TA hTA
  clear_value vA; cases heq
  refine ⟨hu1, by omega, vA, TB, hTB, f, hA', ?_, hb, rfl⟩
  simp only [hu2, ↓reduceDIte]
  exact fun x => ⟨encodeTy u2 hu2 (TB x) (hTB x), hB x, (decodeTy_encodeTy hu2 (TB x) (hTB x)).symm⟩

theorem denotes_lam_sort_of {ρ : Env} {u1 w : Nat} (hu1 : u1 ≤ 3) (hw : w ≤ 3) {s : Stage}
    {A b : Tm} (TA : SemTy) (hTA : TA.level = u1)
    (f : TA.Dom → (semSort w).Dom)
    (hA : Denotes ρ A ⟨semSort u1, encodeTy u1 hu1 TA hTA⟩)
    (hb : ∀ x : TA.Dom, Denotes (⟨TA, x⟩ :: ρ) b ⟨semSort w, f x⟩) :
    Denotes ρ (.Lam u1 (w + 1) A (.Sort s w) b)
      ⟨semPi u1 (w + 1) TA hTA (fun _ => semSort w),
       packPi hu1 (by omega) TA hTA (fun _ => semSort w) (fun _ => semSort_level hw) f⟩ := by
  let vA := encodeTy u1 hu1 TA hTA
  have hA' : Denotes ρ A ⟨semSort u1, vA⟩ := hA
  have heq : decodeTy u1 vA = TA := decodeTy_encodeTy hu1 TA hTA
  clear_value vA; cases heq
  refine ⟨hu1, by omega, vA, fun _ => semSort w, fun _ => semSort_level hw, f, hA', ?_, hb, rfl⟩
  by_cases hw3 : w + 1 ≤ 3
  · simp only [hw3, ↓reduceDIte]
    intro _
    exact ⟨encodeTy (w + 1) hw3 (semSort w) (semSort_level hw), ⟨by omega, rfl⟩,
           (decodeTy_encodeTy hw3 _ _).symm⟩
  · have hw' : w = 3 := by omega
    subst hw'
    simp only [hw3, ↓reduceDIte]
    exact ⟨trivial, by cases s <;> simp, fun _ => trivial⟩

theorem denotes_app_of {ρ : Env} {u1 u2 : Nat} (hu1 : u1 ≤ 3) (hu2 : u2 ≤ 3)
    {A B f a : Tm} (TA : SemTy) (hTA : TA.level = u1)
    (TB : TA.Dom → SemTy) (hTB : ∀ x, (TB x).level = u2)
    (vf : (semPi u1 u2 TA hTA TB).Dom) (va : TA.Dom)
    (hA : Denotes ρ A ⟨semSort u1, encodeTy u1 hu1 TA hTA⟩)
    (hB : ∀ x : TA.Dom, Denotes (⟨TA, x⟩ :: ρ) B ⟨semSort u2, encodeTy u2 hu2 (TB x) (hTB x)⟩)
    (hf : Denotes ρ f ⟨semPi u1 u2 TA hTA TB, vf⟩)
    (ha : Denotes ρ a ⟨TA, va⟩) :
    Denotes ρ (.App u1 u2 A B f a)
      ⟨TB va, unpackPi hu1 (by omega) TA hTA TB hTB vf va⟩ := by
  let vA := encodeTy u1 hu1 TA hTA
  have hA' : Denotes ρ A ⟨semSort u1, vA⟩ := hA
  have heq : decodeTy u1 vA = TA := decodeTy_encodeTy hu1 TA hTA
  clear_value vA; cases heq
  refine ⟨hu1, by omega, vA, TB, hTB, vf, va, hA', ?_, hf, ha, rfl⟩
  simp only [hu2, ↓reduceDIte]
  exact fun x => ⟨encodeTy u2 hu2 (TB x) (hTB x), hB x, (decodeTy_encodeTy hu2 (TB x) (hTB x)).symm⟩

theorem denotes_app_sort_of {ρ : Env} {u1 w : Nat} (hu1 : u1 ≤ 3) (hw : w ≤ 3) {s : Stage}
    {A f a : Tm} (TA : SemTy) (hTA : TA.level = u1)
    (vf : (semPi u1 (w + 1) TA hTA (fun _ => semSort w)).Dom) (va : TA.Dom)
    (hA : Denotes ρ A ⟨semSort u1, encodeTy u1 hu1 TA hTA⟩)
    (hf : Denotes ρ f ⟨semPi u1 (w + 1) TA hTA (fun _ => semSort w), vf⟩)
    (ha : Denotes ρ a ⟨TA, va⟩) :
    Denotes ρ (Tm.appArr u1 (w + 1) A (.Sort s w) f a)
      ⟨semSort w, unpackPi hu1 (by omega) TA hTA (fun _ => semSort w) (fun _ => semSort_level hw) vf va⟩ := by
  let vA := encodeTy u1 hu1 TA hTA
  have hA' : Denotes ρ A ⟨semSort u1, vA⟩ := hA
  have heq : decodeTy u1 vA = TA := decodeTy_encodeTy hu1 TA hTA
  clear_value vA; cases heq
  refine ⟨hu1, by omega, vA, fun _ => semSort w, fun _ => semSort_level hw, vf, va, hA', ?_, hf, ha, rfl⟩
  by_cases hw3 : w + 1 ≤ 3
  · simp only [hw3, ↓reduceDIte, Tm.shift]
    intro _
    exact ⟨encodeTy (w + 1) hw3 (semSort w) (semSort_level hw), ⟨by omega, rfl⟩,
           (decodeTy_encodeTy hw3 _ _).symm⟩
  · have hw' : w = 3 := by omega
    subst hw'
    simp only [hw3, ↓reduceDIte, Tm.shift]
    exact ⟨trivial, by cases s <;> simp, fun _ => trivial⟩

theorem denotes_pair_of {ρ : Env} {u1 u2 : Nat} (hu1 : u1 ≤ 3) (hu2 : u2 ≤ 3)
    {A B a b : Tm} (TA : SemTy) (hTA : TA.level = u1)
    (TB : TA.Dom → SemTy) (hTB : ∀ x, (TB x).level = u2)
    (va : TA.Dom) (vb : (TB va).Dom)
    (hA : Denotes ρ A ⟨semSort u1, encodeTy u1 hu1 TA hTA⟩)
    (hB : ∀ x : TA.Dom, Denotes (⟨TA, x⟩ :: ρ) B ⟨semSort u2, encodeTy u2 hu2 (TB x) (hTB x)⟩)
    (ha : Denotes ρ a ⟨TA, va⟩) (hb : Denotes ρ b ⟨TB va, vb⟩) :
    Denotes ρ (.Pair u1 u2 A B a b)
      ⟨semSigma u1 u2 TA hTA TB, packSigma hu1 hu2 TA hTA TB hTB va vb⟩ := by
  let vA := encodeTy u1 hu1 TA hTA
  have hA' : Denotes ρ A ⟨semSort u1, vA⟩ := hA
  have heq : decodeTy u1 vA = TA := decodeTy_encodeTy hu1 TA hTA
  clear_value vA; cases heq
  exact ⟨hu1, hu2, vA, TB, hTB, va, vb, hA',
    fun x => ⟨encodeTy u2 hu2 (TB x) (hTB x), hB x, (decodeTy_encodeTy hu2 (TB x) (hTB x)).symm⟩,
    ha, hb, rfl⟩

theorem denotes_fst_of {ρ : Env} {u1 u2 : Nat} (hu1 : u1 ≤ 3) (hu2 : u2 ≤ 3)
    {A B p : Tm} (TA : SemTy) (hTA : TA.level = u1)
    (TB : TA.Dom → SemTy) (hTB : ∀ x, (TB x).level = u2)
    (vp : (semSigma u1 u2 TA hTA TB).Dom)
    (hA : Denotes ρ A ⟨semSort u1, encodeTy u1 hu1 TA hTA⟩)
    (hB : ∀ x : TA.Dom, Denotes (⟨TA, x⟩ :: ρ) B ⟨semSort u2, encodeTy u2 hu2 (TB x) (hTB x)⟩)
    (hp : Denotes ρ p ⟨semSigma u1 u2 TA hTA TB, vp⟩) :
    Denotes ρ (.Fst u1 u2 A B p) ⟨TA, fstSigma hu1 hu2 TA hTA TB vp⟩ := by
  let vA := encodeTy u1 hu1 TA hTA
  have hA' : Denotes ρ A ⟨semSort u1, vA⟩ := hA
  have heq : decodeTy u1 vA = TA := decodeTy_encodeTy hu1 TA hTA
  clear_value vA; cases heq
  exact ⟨hu1, hu2, vA, TB, vp, hA',
    fun x => ⟨encodeTy u2 hu2 (TB x) (hTB x), hB x, (decodeTy_encodeTy hu2 (TB x) (hTB x)).symm⟩,
    hp, rfl⟩

theorem denotes_snd_of {ρ : Env} {u1 u2 : Nat} (hu1 : u1 ≤ 3) (hu2 : u2 ≤ 3)
    {A B p : Tm} (TA : SemTy) (hTA : TA.level = u1)
    (TB : TA.Dom → SemTy) (hTB : ∀ x, (TB x).level = u2)
    (vp : (semSigma u1 u2 TA hTA TB).Dom)
    (hA : Denotes ρ A ⟨semSort u1, encodeTy u1 hu1 TA hTA⟩)
    (hB : ∀ x : TA.Dom, Denotes (⟨TA, x⟩ :: ρ) B ⟨semSort u2, encodeTy u2 hu2 (TB x) (hTB x)⟩)
    (hp : Denotes ρ p ⟨semSigma u1 u2 TA hTA TB, vp⟩) :
    Denotes ρ (.Snd u1 u2 A B p)
      ⟨TB (fstSigma hu1 hu2 TA hTA TB vp), sndSigma hu1 hu2 TA hTA TB hTB vp⟩ := by
  let vA := encodeTy u1 hu1 TA hTA
  have hA' : Denotes ρ A ⟨semSort u1, vA⟩ := hA
  have heq : decodeTy u1 vA = TA := decodeTy_encodeTy hu1 TA hTA
  clear_value vA; cases heq
  exact ⟨hu1, hu2, vA, TB, hTB, vp, hA',
    fun x => ⟨encodeTy u2 hu2 (TB x) (hTB x), hB x, (decodeTy_encodeTy hu2 (TB x) (hTB x)).symm⟩,
    hp, rfl⟩

theorem denotes_arr_of {ρ : Env} {u1 u2 : Nat} (hu1 : u1 ≤ 3) (hu2 : u2 ≤ 3)
    {A B : Tm} (TA : SemTy) (hTA : TA.level = u1) (TB : SemTy) (hTB : TB.level = u2)
    (hA : Denotes ρ A ⟨semSort u1, encodeTy u1 hu1 TA hTA⟩)
    (hB : Denotes ρ B ⟨semSort u2, encodeTy u2 hu2 TB hTB⟩) :
    Denotes ρ (Tm.arr u1 u2 A B)
      ⟨semSort (max u1 u2), encodeTy (max u1 u2) (by omega)
        (semPi u1 u2 TA hTA (fun _ => TB)) (semPi_level hu1 (by omega) TA hTA (fun _ => TB))⟩ :=
  denotes_pi_of hu1 hu2 TA hTA (fun _ => TB) (fun _ => hTB) hA (fun _ => denotes_shift1.mp hB)

theorem denotes_appArr_of {ρ : Env} {u1 u2 : Nat} (hu1 : u1 ≤ 3) (hu2 : u2 ≤ 3)
    {A B f a : Tm} (TA : SemTy) (hTA : TA.level = u1) (TB : SemTy) (hTB : TB.level = u2)
    (vf : (semPi u1 u2 TA hTA (fun _ => TB)).Dom) (va : TA.Dom)
    (hA : Denotes ρ A ⟨semSort u1, encodeTy u1 hu1 TA hTA⟩)
    (hB : Denotes ρ B ⟨semSort u2, encodeTy u2 hu2 TB hTB⟩)
    (hf : Denotes ρ f ⟨semPi u1 u2 TA hTA (fun _ => TB), vf⟩)
    (ha : Denotes ρ a ⟨TA, va⟩) :
    Denotes ρ (Tm.appArr u1 u2 A B f a)
      ⟨TB, unpackPi hu1 (by omega) TA hTA (fun _ => TB) (fun _ => hTB) vf va⟩ :=
  denotes_app_of hu1 hu2 TA hTA (fun _ => TB) (fun _ => hTB) vf va hA (fun _ => denotes_shift1.mp hB) hf ha

theorem denotes_prod_of {ρ : Env} {u1 u2 : Nat} (hu1 : u1 ≤ 3) (hu2 : u2 ≤ 3)
    {A B : Tm} (TA : SemTy) (hTA : TA.level = u1) (TB : SemTy) (hTB : TB.level = u2)
    (hA : Denotes ρ A ⟨semSort u1, encodeTy u1 hu1 TA hTA⟩)
    (hB : Denotes ρ B ⟨semSort u2, encodeTy u2 hu2 TB hTB⟩) :
    Denotes ρ (Tm.prod u1 u2 A B)
      ⟨semSort (max u1 u2), encodeTy (max u1 u2) (by omega)
        (semSigma u1 u2 TA hTA (fun _ => TB)) (semSigma_level hu1 hu2 TA hTA (fun _ => TB))⟩ := by
  let vA := encodeTy u1 hu1 TA hTA
  have hA' : Denotes ρ A ⟨semSort u1, vA⟩ := hA
  have heq : decodeTy u1 vA = TA := decodeTy_encodeTy hu1 TA hTA
  clear_value vA; cases heq
  exact ⟨hu1, hu2, vA, fun _ => TB, hA',
    fun _ => ⟨encodeTy u2 hu2 TB hTB, denotes_shift1.mp hB, (decodeTy_encodeTy hu2 TB hTB).symm⟩, rfl⟩

/-! ## 3. Base & Silicon Syntactic Macro Denotations -/

theorem denotes_boolIte {ρ : Env} {s : Stage} {w : Nat} (hw : w ≤ 3)
    {ty bf bt b : Tm} {T : SemTy} (hT : T.level = w)
    {vbf vbt : T.Dom} {vb : Bool}
    (hty : Denotes ρ ty ⟨semSort w, encodeTy w hw T hT⟩)
    (hbf : Denotes ρ bf ⟨T, vbf⟩)
    (hbt : Denotes ρ bt ⟨T, vbt⟩)
    (hb : Denotes ρ b (boolDyn vb)) :
    Denotes ρ (Tm.boolIte s w ty bf bt b) ⟨T, if vb then vbt else vbf⟩ := by
  let vP := packPi (Nat.zero_le 3) (by omega : w + 1 ≤ 4) semBool rfl
    (fun _ => semSort w) (fun _ => semSort_level hw) (fun _ => encodeTy w hw T hT)
  have hP : Denotes ρ (.Lam 0 (w + 1) .Bool (.Sort s w) (ty.shift 1 0))
      ⟨semPi 0 (w + 1) semBool rfl (fun _ => semSort w), vP⟩ :=
    denotes_lam_sort_of (Nat.zero_le 3) hw semBool rfl _ denBool (fun _ => denotes_shift1.mp hty)
  have hMEq : boolMotive w hw vP = fun _ => T := by
    funext x
    rw [boolMotive_packPi, decodeTy_encodeTy hw T hT]
  refine ⟨hw, vP, hP, (congrFun hMEq false).symm ▸ vbf, (congrFun hMEq true).symm ▸ vbt, vb, ?_, ?_, hb, ?_⟩
  · generalize h0 : boolMotive w hw vP = M at hMEq ⊢; subst hMEq; exact hbf
  · generalize h0 : boolMotive w hw vP = M at hMEq ⊢; subst hMEq; exact hbt
  · generalize h0 : boolMotive w hw vP = M at hMEq ⊢; subst hMEq
    cases vb <;> rfl

theorem denotes_boolIte0 {ρ : Env} {ty bf bt b : Tm} {T : Type 0}
    {vbf vbt : ULift.{4, 0} T} {vb : Bool}
    (hty : Denotes ρ ty (ty0Dyn T))
    (hbf : Denotes ρ bf ⟨.t0 T, vbf⟩)
    (hbt : Denotes ρ bt ⟨.t0 T, vbt⟩)
    (hb : Denotes ρ b (boolDyn vb)) :
    Denotes ρ (Tm.boolIte0 ty bf bt b) ⟨.t0 T, if vb then vbt else vbf⟩ :=
  denotes_boolIte (Nat.zero_le 3) (T := .t0 T) rfl hty hbf hbt hb

theorem denotes_UnitAt {ρ : Env} (s : Stage) {u : Nat} (hu : u ≤ 3) :
    Denotes ρ (Tm.UnitAt s u)
      ⟨semSort u, encodeTy u hu (semUnitAt s u) (semUnitAt_level s hu)⟩ := by
  cases s
  · refine ⟨Nat.zero_le 3, hu, ULift.up PUnit.{1}, rfl, ?_⟩
    rcases u with _ | _ | _ | _ | u <;> try exact False.elim (by omega)
    all_goals rfl
  · refine ⟨Nat.zero_le 3, hu,
      encodeTy 0 (Nat.zero_le 3) (semEq 0 semUnit (ULift.up PUnit.unit) (ULift.up PUnit.unit)) rfl,
      ⟨Nat.zero_le 3, ULift.up PUnit.{1}, ULift.up PUnit.unit, ULift.up PUnit.unit, rfl, rfl, rfl, rfl⟩, ?_⟩
    rcases u with _ | _ | _ | _ | u <;> try exact False.elim (by omega)
    all_goals rfl

theorem denotes_ttAt {ρ : Env} (s : Stage) {u : Nat} (hu : u ≤ 3) :
    Denotes ρ (Tm.ttAt s u) ⟨semUnitAt s u, semTtAt s u hu⟩ := by
  cases s
  · refine ⟨Nat.zero_le 3, hu, ULift.up PUnit.{1}, ULift.up PUnit.unit, rfl, rfl, ?_⟩
    rcases u with _ | _ | _ | _ | u <;> try exact False.elim (by omega)
    all_goals rfl
  · refine ⟨Nat.zero_le 3, hu,
      encodeTy 0 (Nat.zero_le 3) (semEq 0 semUnit (ULift.up PUnit.unit) (ULift.up PUnit.unit)) rfl,
      packEq (Nat.zero_le 3) semUnit rfl,
      ⟨Nat.zero_le 3, ULift.up PUnit.{1}, ULift.up PUnit.unit, ULift.up PUnit.unit, rfl, rfl, rfl, rfl⟩,
      ⟨Nat.zero_le 3, ULift.up PUnit.{1}, ULift.up PUnit.unit, rfl, rfl, rfl⟩, ?_⟩
    rcases u with _ | _ | _ | _ | u <;> try exact False.elim (by omega)
    all_goals rfl

theorem denotes_natOfNat (ρ : Env) : ∀ n : Nat, Denotes ρ (Tm.natOfNat n) (natDyn n)
  | 0 => rfl
  | k + 1 => ⟨k, denotes_natOfNat ρ k, rfl⟩

theorem denotes_natApp {ρ : Env} {s : Stage} {w : Nat} (hw : w ≤ 3)
    {P n : Tm} {vP : (semPi 0 (w + 1) semNat rfl (fun _ => semSort w)).Dom} {vn : Nat}
    (hP : Denotes ρ P ⟨semPi 0 (w + 1) semNat rfl (fun _ => semSort w), vP⟩)
    (hn : Denotes ρ n (natDyn vn)) :
    Denotes ρ (Tm.appArr 0 (w + 1) .Nat (.Sort s w) P n)
      ⟨semSort w, encodeTy w hw (natMotive w hw vP vn) (natMotive_level w hw vP vn)⟩ := by
  have h := denotes_app_sort_of (Nat.zero_le 3) hw (s := s) semNat rfl vP (ULift.up vn) denNat hP hn
  have heq : encodeTy w hw (natMotive w hw vP vn) (natMotive_level w hw vP vn) =
      unpackPi (Nat.zero_le 3) (by omega) semNat rfl (fun _ => semSort w) (fun _ => semSort_level hw) vP (ULift.up vn) :=
    encodeTy_decodeTy hw _
  rwa [heq]

theorem denotes_boolApp {ρ : Env} {s : Stage} {w : Nat} (hw : w ≤ 3)
    {P b : Tm} {vP : (semPi 0 (w + 1) semBool rfl (fun _ => semSort w)).Dom} {vb : Bool}
    (hP : Denotes ρ P ⟨semPi 0 (w + 1) semBool rfl (fun _ => semSort w), vP⟩)
    (hb : Denotes ρ b (boolDyn vb)) :
    Denotes ρ (Tm.appArr 0 (w + 1) .Bool (.Sort s w) P b)
      ⟨semSort w, encodeTy w hw (boolMotive w hw vP vb) (boolMotive_level w hw vP vb)⟩ := by
  have h := denotes_app_sort_of (Nat.zero_le 3) hw (s := s) semBool rfl vP (ULift.up vb) denBool hP hb
  have heq : encodeTy w hw (boolMotive w hw vP vb) (boolMotive_level w hw vP vb) =
      unpackPi (Nat.zero_le 3) (by omega) semBool rfl (fun _ => semSort w) (fun _ => semSort_level hw) vP (ULift.up vb) :=
    encodeTy_decodeTy hw _
  rwa [heq]

theorem denotes_w64App {ρ : Env} {s : Stage} {w : Nat} (hw : w < 3)
    {P g : Tm} {vP : (semPi 0 (w + 1) semW64 rfl (fun _ => semSort w)).Dom} {vg : Word64}
    (hP : Denotes ρ P ⟨semPi 0 (w + 1) semW64 rfl (fun _ => semSort w), vP⟩)
    (hg : Denotes ρ g (w64Dyn vg)) :
    Denotes ρ (Tm.appArr 0 (w + 1) .Word64 (.Sort s w) P g)
      ⟨semSort w, encodeTy w (Nat.le_of_lt hw) (w64Motive w hw vP vg) (w64Motive_level w hw vP vg)⟩ := by
  have h := denotes_app_sort_of (Nat.zero_le 3) (Nat.le_of_lt hw) (s := s) semW64 rfl vP (ULift.up vg) denW64 hP hg
  have heq : encodeTy w (Nat.le_of_lt hw) (w64Motive w hw vP vg) (w64Motive_level w hw vP vg) =
      unpackPi (Nat.zero_le 3) (by omega) semW64 rfl (fun _ => semSort w) (fun _ => semSort_level (Nat.le_of_lt hw)) vP (ULift.up vg) :=
    encodeTy_decodeTy (Nat.le_of_lt hw) _
  rwa [heq]

theorem denotes_emptyApp {ρ : Env} {s : Stage} {w : Nat} (hw : w < 3)
    {P e : Tm} {vP : (semPi 0 (w + 1) semEmpty rfl (fun _ => semSort w)).Dom} {ve : semEmpty.Dom}
    (hP : Denotes ρ P ⟨semPi 0 (w + 1) semEmpty rfl (fun _ => semSort w), vP⟩)
    (he : Denotes ρ e ⟨semEmpty, ve⟩) :
    Denotes ρ (Tm.appArr 0 (w + 1) .Empty (.Sort s w) P e)
      ⟨semSort w, encodeTy w (Nat.le_of_lt hw) (emptyMotive w hw vP ve) (decodeTy_level (Nat.le_of_lt hw) _)⟩ := by
  have h := denotes_app_sort_of (Nat.zero_le 3) (Nat.le_of_lt hw) (s := s) semEmpty rfl vP ve denEmpty hP he
  have heq : encodeTy w (Nat.le_of_lt hw) (emptyMotive w hw vP ve) (decodeTy_level (Nat.le_of_lt hw) _) =
      unpackPi (Nat.zero_le 3) (by omega) semEmpty rfl (fun _ => semSort w) (fun _ => semSort_level (Nat.le_of_lt hw)) vP ve :=
    encodeTy_decodeTy (Nat.le_of_lt hw) _
  rwa [heq]

theorem denotes_natStepTy {ρ : Env} {s : Stage} {w : Nat} (hw : w ≤ 3)
    {P : Tm} {vP : (semPi 0 (w + 1) semNat rfl (fun _ => semSort w)).Dom}
    (hP : Denotes ρ P ⟨semPi 0 (w + 1) semNat rfl (fun _ => semSort w), vP⟩) :
    Denotes ρ (Tm.natStepTy s w P)
      ⟨semSort w, encodeTy w hw (semNatStepTy w hw (natMotive w hw vP) (natMotive_level w hw vP))
        (semPi0_level (by omega) rfl _)⟩ := by
  let Pfn := natMotive w hw vP
  let hPfn := natMotive_level w hw vP
  have h := denotes_pi_of (Nat.zero_le 3) hw semNat rfl
    (fun k => semPi w w (Pfn k.down) (hPfn k.down) (fun _ => Pfn (k.down + 1)))
    (fun k => semPi_same_level hw (hPfn k.down) _) denNat fun k => by
      have hArr := denotes_arr_of hw hw (Pfn k.down) (hPfn k.down) (Pfn (k.down + 1)) (hPfn (k.down + 1))
        (denotes_natApp (s := s) hw (denotes_shift1.mp hP) denVar0)
        (denotes_natApp (s := s) hw (denotes_shift1.mp hP) (n := .Succ (.Var 0)) ⟨k.down, denVar0, rfl⟩)
      exact (dyn_encodeTy_eq (Nat.max_self w)) ▸ hArr
  exact (dyn_encodeTy_eq (Nat.zero_max w)) ▸ h

theorem denotes_w64BinStepTy {ρ : Env} {s : Stage} {w : Nat} (hw : w < 3)
    {P : Tm} {vP : (semPi 0 (w + 1) semW64 rfl (fun _ => semSort w)).Dom}
    (hP : Denotes ρ P ⟨semPi 0 (w + 1) semW64 rfl (fun _ => semSort w), vP⟩) :
    Denotes ρ (Tm.w64BinStepTy s w P)
      ⟨semSort w, encodeTy w (Nat.le_of_lt hw)
        (semW64BinStepTy w hw (w64Motive w hw vP) (w64Motive_level w hw vP))
        (semPi0_level (by omega) rfl _)⟩ := by
  have hw3 : w ≤ 3 := Nat.le_of_lt hw
  let Pfn := w64Motive w hw vP
  let hPfn := w64Motive_level w hw vP
  have h := denotes_pi_of (Nat.zero_le 3) hw3 semW64 rfl
    (fun x => semPi 0 w (semEq 0 semBool (ULift.up (w64_eq x.down 0)) (ULift.up false)) rfl
      (fun _ => semPi w w (Pfn (w64_shr x.down 1)) (hPfn _) (fun _ => Pfn x.down)))
    (fun _ => semPi0_level (by omega) rfl _) denW64 fun x => by
      have hEqTy : Denotes (w64Dyn x.down :: ρ) (.IdF 0 .Bool (Tm.w64Eq (.Var 0) (.W64Lit 0)) .BFalse)
          ⟨semSort 0, encodeTy 0 (Nat.zero_le 3) (semEq 0 semBool (ULift.up (w64_eq x.down 0)) (ULift.up false)) rfl⟩ :=
        ⟨Nat.zero_le 3, ULift.up Bool, ULift.up (w64_eq x.down 0), ULift.up false,
         denBool, ⟨x.down, 0, denVar0, rfl, rfl⟩, rfl, rfl⟩
      have hShr : Denotes (w64Dyn x.down :: ρ) (Tm.w64Shr (.Var 0) (.W64Lit 1)) (w64Dyn (w64_shr x.down 1)) :=
        ⟨x.down, 1, denVar0, rfl, rfl⟩
      have hArr1 := denotes_arr_of hw3 hw3 (Pfn (w64_shr x.down 1)) (hPfn _) (Pfn x.down) (hPfn _)
        (denotes_w64App (s := s) hw (denotes_shift1.mp hP) hShr)
        (denotes_w64App (s := s) hw (denotes_shift1.mp hP) denVar0)
      have hArr1' := (dyn_encodeTy_eq (Nat.max_self w)) ▸ hArr1
      have hArr2 := denotes_arr_of (Nat.zero_le 3) hw3
        (semEq 0 semBool (ULift.up (w64_eq x.down 0)) (ULift.up false)) rfl
        (semPi w w (Pfn (w64_shr x.down 1)) (hPfn _) (fun _ => Pfn x.down))
        (semPi_same_level hw3 (hPfn _) _) hEqTy hArr1'
      exact (dyn_encodeTy_eq (Nat.zero_max w)) ▸ hArr2
  exact (dyn_encodeTy_eq (Nat.zero_max w)) ▸ h

theorem denotes_w64ExtHypTy {ρ : Env} {a b : Tm} {va vb : Word64}
    (ha : Denotes ρ a (w64Dyn va)) (hb : Denotes ρ b (w64Dyn vb)) :
    Denotes ρ (Tm.w64ExtHypTy a b)
      ⟨semSort 0, encodeTy 0 (Nat.zero_le 3) (semW64ExtHypTy va vb) rfl⟩ := by
  have h := denotes_pi_of (Nat.zero_le 3) (Nat.zero_le 3) semW64 rfl
    (fun k => semPi 0 0 (semEq 0 semBool (ULift.up (w64_lt k.down 64)) (ULift.up true)) rfl
      (fun _ => semEq 0 semBool (ULift.up (w64_bit va k.down)) (ULift.up (w64_bit vb k.down))))
    (fun _ => rfl) denW64 fun k => by
      have h1 : Denotes (w64Dyn k.down :: ρ) (.IdF 0 .Bool (Tm.w64Lt (.Var 0) (.W64Lit 64)) .BTrue)
          ⟨semSort 0, encodeTy 0 (Nat.zero_le 3) (semEq 0 semBool (ULift.up (w64_lt k.down 64)) (ULift.up true)) rfl⟩ :=
        ⟨Nat.zero_le 3, ULift.up Bool, ULift.up (w64_lt k.down 64), ULift.up true,
         denBool, ⟨k.down, 64, denVar0, rfl, rfl⟩, rfl, rfl⟩
      have h2 : Denotes (w64Dyn k.down :: ρ) (.IdF 0 .Bool (Tm.w64Bit (a.shift 1 0) (.Var 0)) (Tm.w64Bit (b.shift 1 0) (.Var 0)))
          ⟨semSort 0, encodeTy 0 (Nat.zero_le 3) (semEq 0 semBool (ULift.up (w64_bit va k.down)) (ULift.up (w64_bit vb k.down))) rfl⟩ :=
        ⟨Nat.zero_le 3, ULift.up Bool, ULift.up (w64_bit va k.down), ULift.up (w64_bit vb k.down),
         denBool, ⟨va, k.down, denotes_shift1.mp ha, denVar0, rfl⟩, ⟨vb, k.down, denotes_shift1.mp hb, denVar0, rfl⟩, rfl⟩
      exact (dyn_encodeTy_eq (Nat.max_self 0)) ▸ denotes_arr_of (Nat.zero_le 3) (Nat.zero_le 3) _ rfl _ rfl h1 h2
  exact (dyn_encodeTy_eq (Nat.max_self 0)) ▸ h

/-! ## 4. Large-Index Hybrid `IW` Macro Denotation Lemmas -/

/-- Pure `Prop` witness that `W`'s 7 descriptor terms denote `Bnd` in environment `ρ`. -/
structure IWEnvOk (ρ : Env) (W : IWDesc) (Bnd : IWBundle) : Prop where
  hstage : Bnd.stage = W.stage
  huI    : Bnd.uI = W.uI
  huA    : Bnd.uA = W.uA
  huB    : Bnd.uB = W.uB
  hI     : Denotes ρ W.I ⟨semSort Bnd.uI, encodeTy Bnd.uI Bnd.huI Bnd.TI Bnd.hTI⟩
  hA     : Denotes ρ W.A ⟨semPi Bnd.uI (Bnd.uA + 1) Bnd.TI Bnd.hTI (fun _ => semSort Bnd.uA),
             packPi Bnd.huI (by have := Bnd.huA; omega) Bnd.TI Bnd.hTI (fun _ => semSort Bnd.uA)
               (fun _ => semSort_level (Nat.le_of_lt Bnd.huA))
               (fun i => encodeTy Bnd.uA (Nat.le_of_lt Bnd.huA) (Bnd.TA i) (Bnd.hTA i))⟩
  hkf    : Denotes ρ W.k_fin ⟨semPi Bnd.uI Bnd.uA Bnd.TI Bnd.hTI
               (fun i => semPi Bnd.uA 0 (Bnd.TA i) (Bnd.hTA i) (fun _ => semNat)),
             packPi Bnd.huI (by have := Bnd.huA; omega) Bnd.TI Bnd.hTI
               (fun i => semPi Bnd.uA 0 (Bnd.TA i) (Bnd.hTA i) (fun _ => semNat))
               (fun i => semPi_0_level (Nat.le_of_lt Bnd.huA) (Bnd.hTA i) _)
               (fun i => packPi (Nat.le_of_lt Bnd.huA) (Nat.zero_le 4) (Bnd.TA i) (Bnd.hTA i)
                 (fun _ => semNat) (fun _ => rfl) (fun a => ULift.up (Bnd.tkf i a)))⟩
  hrf    : Denotes ρ W.r_fin ⟨semPi Bnd.uI (max Bnd.uA Bnd.uI) Bnd.TI Bnd.hTI
               (fun i => semPi Bnd.uA Bnd.uI (Bnd.TA i) (Bnd.hTA i)
                 (fun _ => semPi 0 Bnd.uI semNat rfl (fun _ => Bnd.TI))),
             packPi Bnd.huI (by have := Bnd.huA; have := Bnd.huI; omega) Bnd.TI Bnd.hTI
               (fun i => semPi Bnd.uA Bnd.uI (Bnd.TA i) (Bnd.hTA i)
                 (fun _ => semPi 0 Bnd.uI semNat rfl (fun _ => Bnd.TI)))
               (fun i => semPi_level (Nat.le_of_lt Bnd.huA) (by have := Bnd.huI; omega) _ _ _)
               (fun i => packPi (Nat.le_of_lt Bnd.huA) (by have := Bnd.huI; omega) (Bnd.TA i) (Bnd.hTA i)
                 (fun _ => semPi 0 Bnd.uI semNat rfl (fun _ => Bnd.TI))
                 (fun _ => semPi0_level (by have := Bnd.huI; omega) rfl _)
                 (fun a => packPi (Nat.zero_le 3) (by have := Bnd.huI; omega) semNat rfl
                   (fun _ => Bnd.TI) (fun _ => Bnd.hTI) (fun n => Bnd.trf i a n.down)))⟩
  hhi    : Denotes ρ W.has_inf ⟨semPi Bnd.uI Bnd.uA Bnd.TI Bnd.hTI
               (fun i => semPi Bnd.uA 0 (Bnd.TA i) (Bnd.hTA i) (fun _ => semBool)),
             packPi Bnd.huI (by have := Bnd.huA; omega) Bnd.TI Bnd.hTI
               (fun i => semPi Bnd.uA 0 (Bnd.TA i) (Bnd.hTA i) (fun _ => semBool))
               (fun i => semPi_0_level (Nat.le_of_lt Bnd.huA) (Bnd.hTA i) _)
               (fun i => packPi (Nat.le_of_lt Bnd.huA) (Nat.zero_le 4) (Bnd.TA i) (Bnd.hTA i)
                 (fun _ => semBool) (fun _ => rfl) (fun a => ULift.up (Bnd.thi i a)))⟩
  hB     : Denotes ρ W.B ⟨semPi Bnd.uI (max Bnd.uA (Bnd.uB + 1)) Bnd.TI Bnd.hTI
               (fun i => semPi Bnd.uA (Bnd.uB + 1) (Bnd.TA i) (Bnd.hTA i) (fun _ => semSort Bnd.uB)),
             packPi Bnd.huI (by have := Bnd.huA; have := Bnd.huB; omega) Bnd.TI Bnd.hTI
               (fun i => semPi Bnd.uA (Bnd.uB + 1) (Bnd.TA i) (Bnd.hTA i) (fun _ => semSort Bnd.uB))
               (fun i => semPi_level (Nat.le_of_lt Bnd.huA) (by have := Bnd.huB; omega) _ _ _)
               (fun i => packPi (Nat.le_of_lt Bnd.huA) (by have := Bnd.huB; omega) (Bnd.TA i) (Bnd.hTA i)
                 (fun _ => semSort Bnd.uB) (fun _ => semSort_level (Nat.le_of_lt Bnd.huB))
                 (fun a => encodeTy Bnd.uB (Nat.le_of_lt Bnd.huB) (Bnd.TB i a) (Bnd.hTB i a)))⟩
  hri    : Denotes ρ W.r_inf ⟨semPi Bnd.uI (max Bnd.uA (max Bnd.uB Bnd.uI)) Bnd.TI Bnd.hTI
               (fun i => semPi Bnd.uA (max Bnd.uB Bnd.uI) (Bnd.TA i) (Bnd.hTA i)
                 (fun a => semPi Bnd.uB Bnd.uI (Bnd.TB i a) (Bnd.hTB i a) (fun _ => Bnd.TI))),
             packPi Bnd.huI (by have := Bnd.huA; have := Bnd.huB; have := Bnd.huI; omega) Bnd.TI Bnd.hTI
               (fun i => semPi Bnd.uA (max Bnd.uB Bnd.uI) (Bnd.TA i) (Bnd.hTA i)
                 (fun a => semPi Bnd.uB Bnd.uI (Bnd.TB i a) (Bnd.hTB i a) (fun _ => Bnd.TI)))
               (fun i => semPi_level (Nat.le_of_lt Bnd.huA) (by have := Bnd.huB; have := Bnd.huI; omega) _ _ _)
               (fun i => packPi (Nat.le_of_lt Bnd.huA) (by have := Bnd.huB; have := Bnd.huI; omega) (Bnd.TA i) (Bnd.hTA i)
                 (fun a => semPi Bnd.uB Bnd.uI (Bnd.TB i a) (Bnd.hTB i a) (fun _ => Bnd.TI))
                 (fun a => semPi_level (Nat.le_of_lt Bnd.huB) (by have := Bnd.huI; omega) _ _ _)
                 (fun a => packPi (Nat.le_of_lt Bnd.huB) (by have := Bnd.huI; omega) (Bnd.TB i a) (Bnd.hTB i a)
                   (fun _ => Bnd.TI) (fun _ => Bnd.hTI) (fun b => Bnd.tri i a b)))⟩

namespace IWEnvOk

theorem ofDescOk {ρ : Env} {W : IWDesc} {Bnd : IWBundle}
    {dI dA dkf drf dhi dB dri : Dyn}
    (hI : Denotes ρ W.I dI) (hA : Denotes ρ W.A dA) (hkf : Denotes ρ W.k_fin dkf)
    (hrf : Denotes ρ W.r_fin drf) (hhi : Denotes ρ W.has_inf dhi) (hB : Denotes ρ W.B dB)
    (hri : Denotes ρ W.r_inf dri)
    (hok : IWDescOk W.stage W.uI W.uA W.uB dI dA dkf drf dhi dB dri Bnd) :
    IWEnvOk ρ W Bnd where
  hstage := hok.hstage; huI := hok.huI; huA := hok.huA; huB := hok.huB
  hI := hok.hI ▸ hI; hA := hok.hA ▸ hA; hkf := hok.hkf ▸ hkf
  hrf := hok.hrf ▸ hrf; hhi := hok.hhi ▸ hhi; hB := hok.hB ▸ hB; hri := hok.hri ▸ hri

theorem shift {ρ : Env} {W : IWDesc} {Bnd : IWBundle} (h : IWEnvOk ρ W Bnd) (δ : Env) :
    IWEnvOk (δ ++ ρ) (W.shift δ.length 0) Bnd where
  hstage := h.hstage; huI := h.huI; huA := h.huA; huB := h.huB
  hI  := (denotes_shift_pre δ).mp h.hI
  hA  := (denotes_shift_pre δ).mp h.hA
  hkf := (denotes_shift_pre δ).mp h.hkf
  hrf := (denotes_shift_pre δ).mp h.hrf
  hhi := (denotes_shift_pre δ).mp h.hhi
  hB  := (denotes_shift_pre δ).mp h.hB
  hri := (denotes_shift_pre δ).mp h.hri

theorem shift1 {ρ : Env} {W : IWDesc} {Bnd : IWBundle} (h : IWEnvOk ρ W Bnd) (x : Dyn) :
    IWEnvOk (x :: ρ) (W.shift 1 0) Bnd := h.shift [x]

theorem shift2 {ρ : Env} {W : IWDesc} {Bnd : IWBundle} (h : IWEnvOk ρ W Bnd) (x1 x2 : Dyn) :
    IWEnvOk (x1 :: x2 :: ρ) (W.shift 2 0) Bnd := h.shift [x1, x2]

theorem shift3 {ρ : Env} {W : IWDesc} {Bnd : IWBundle} (h : IWEnvOk ρ W Bnd) (x1 x2 x3 : Dyn) :
    IWEnvOk (x1 :: x2 :: x3 :: ρ) (W.shift 3 0) Bnd := h.shift [x1, x2, x3]

theorem shift4 {ρ : Env} {W : IWDesc} {Bnd : IWBundle} (h : IWEnvOk ρ W Bnd) (x1 x2 x3 x4 : Dyn) :
    IWEnvOk (x1 :: x2 :: x3 :: x4 :: ρ) (W.shift 4 0) Bnd := h.shift [x1, x2, x3, x4]

theorem huW {ρ : Env} {W : IWDesc} {Bnd : IWBundle} (h : IWEnvOk ρ W Bnd) : max Bnd.uA Bnd.uB = W.uW := by
  rw [h.huA, h.huB]

theorem denApply {ρ : Env} {W : IWDesc} {Bnd : IWBundle} (h : IWEnvOk ρ W Bnd)
    {idx : Tm} {vIdx : Bnd.TI.Dom} (hIdx : Denotes ρ idx ⟨Bnd.TI, vIdx⟩) :
    Denotes ρ (W.apply idx)
      ⟨semSort (max Bnd.uA Bnd.uB),
       encodeTy (max Bnd.uA Bnd.uB) Bnd.huW (Bnd.semIWType vIdx) (Bnd.semIWType_level vIdx)⟩ :=
  ⟨_, _, _, _, _, _, _, Bnd, vIdx,
   h.hI, h.hA, h.hkf, h.hrf, h.hhi, h.hB, h.hri,
   ⟨h.hstage, h.huI, h.huA, h.huB, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hIdx, rfl⟩

theorem denIntro {ρ : Env} {W : IWDesc} {Bnd : IWBundle} (h : IWEnvOk ρ W Bnd)
    {idx a cf ci : Tm} {vIdx : Bnd.TI.Dom} {va : (Bnd.TA vIdx).Dom}
    {vcf : (Bnd.semChildrenFin (Bnd.trf vIdx va) (Bnd.tkf vIdx va)).Dom}
    {vci : (Bnd.semChildrenInf vIdx va (Bnd.thi vIdx va)).Dom}
    (hIdx : Denotes ρ idx ⟨Bnd.TI, vIdx⟩) (ha : Denotes ρ a ⟨Bnd.TA vIdx, va⟩)
    (hcf : Denotes ρ cf ⟨Bnd.semChildrenFin (Bnd.trf vIdx va) (Bnd.tkf vIdx va), vcf⟩)
    (hci : Denotes ρ ci ⟨Bnd.semChildrenInf vIdx va (Bnd.thi vIdx va), vci⟩) :
    Denotes ρ (W.intro idx a cf ci) ⟨Bnd.semIWType vIdx, Bnd.iwSup vIdx va vcf vci⟩ :=
  ⟨_, _, _, _, _, _, _, Bnd, vIdx, va, vcf, vci,
   h.hI, h.hA, h.hkf, h.hrf, h.hhi, h.hB, h.hri,
   ⟨h.hstage, h.huI, h.huA, h.huB, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hIdx, ha, hcf, hci, rfl⟩

theorem denRec {ρ : Env} {W : IWDesc} {Bnd : IWBundle} (h : IWEnvOk ρ W Bnd)
    {w : Nat} (hw : w < 3) {idx P st x : Tm} {vIdx : Bnd.TI.Dom}
    {vP : (semIWMotiveTy Bnd w hw).Dom}
    {vst : (semIWStepTy Bnd w hw (iwMotive Bnd w hw vP) (iwMotive_level Bnd w hw vP)).Dom}
    {vx : (Bnd.semIWType vIdx).Dom}
    (hIdx : Denotes ρ idx ⟨Bnd.TI, vIdx⟩)
    (hP : Denotes ρ P ⟨semIWMotiveTy Bnd w hw, vP⟩)
    (hst : Denotes ρ st ⟨semIWStepTy Bnd w hw (iwMotive Bnd w hw vP) (iwMotive_level Bnd w hw vP), vst⟩)
    (hx : Denotes ρ x ⟨Bnd.semIWType vIdx, vx⟩) :
    Denotes ρ (W.recTm w idx P st x)
      ⟨iwMotive Bnd w hw vP vIdx vx,
       Bnd.iwRec hw (iwMotive Bnd w hw vP) (iwMotive_level Bnd w hw vP)
         (unpackIWStep Bnd w hw (iwMotive Bnd w hw vP) (iwMotive_level Bnd w hw vP) vst) vIdx vx⟩ :=
  ⟨hw, _, _, _, _, _, _, _, Bnd, vIdx, vP,
   h.hI, h.hA, h.hkf, h.hrf, h.hhi, h.hB, h.hri,
   ⟨h.hstage, h.huI, h.huA, h.huB, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hIdx, hP, vst, vx, hst, hx, rfl⟩

theorem denAppA {ρ : Env} {W : IWDesc} {Bnd : IWBundle} (h : IWEnvOk ρ W Bnd) (sA : Stage)
    {idx : Tm} {vIdx : Bnd.TI.Dom} (hIdx : Denotes ρ idx ⟨Bnd.TI, vIdx⟩) :
    Denotes ρ (W.appA sA idx)
      ⟨semSort Bnd.uA, encodeTy Bnd.uA (Nat.le_of_lt Bnd.huA) (Bnd.TA vIdx) (Bnd.hTA vIdx)⟩ := by
  have h1 := denotes_app_sort_of Bnd.huI (Nat.le_of_lt Bnd.huA) (s := sA) Bnd.TI Bnd.hTI _ vIdx h.hI h.hA hIdx
  rw [unpackPi_packPi'] at h1
  simpa only [IWDesc.appA, h.huI, h.huA] using h1

theorem denAppKFin {ρ : Env} {W : IWDesc} {Bnd : IWBundle} (h : IWEnvOk ρ W Bnd) (sA : Stage)
    {idx a : Tm} {vIdx : Bnd.TI.Dom} {va : (Bnd.TA vIdx).Dom}
    (hIdx : Denotes ρ idx ⟨Bnd.TI, vIdx⟩) (ha : Denotes ρ a ⟨Bnd.TA vIdx, va⟩) :
    Denotes ρ (W.appKFin sA idx a) (natDyn (Bnd.tkf vIdx va)) := by
  have huI := h.huI; have huA := h.huA
  have h1 := denotes_app_of Bnd.huI (Nat.le_of_lt Bnd.huA) Bnd.TI Bnd.hTI
    (fun i => semPi Bnd.uA 0 (Bnd.TA i) (Bnd.hTA i) (fun _ => semNat))
    (fun i => semPi_0_level (Nat.le_of_lt Bnd.huA) (Bnd.hTA i) _)
    _ vIdx h.hI
    (fun i => by
      have hArr := denotes_arr_of (Nat.le_of_lt Bnd.huA) (Nat.zero_le 3)
        (Bnd.TA i) (Bnd.hTA i) semNat rfl ((h.shift1 ⟨Bnd.TI, i⟩).denAppA sA denVar0) denNat
      exact (dyn_encodeTy_eq (Nat.max_zero Bnd.uA)) ▸ hArr)
    h.hkf hIdx
  rw [unpackPi_packPi'] at h1
  have h2 := denotes_appArr_of (Nat.le_of_lt Bnd.huA) (Nat.zero_le 3)
    (Bnd.TA vIdx) (Bnd.hTA vIdx) semNat rfl _ va (h.denAppA sA hIdx) denNat h1 ha
  have h2' := (congrArg (fun x => Denotes ρ _ ⟨semNat, x⟩) (unpackPi_packPi' _ _)).mp h2
  simpa only [IWDesc.appKFin, huI, huA] using h2'

theorem denAppHasInf {ρ : Env} {W : IWDesc} {Bnd : IWBundle} (h : IWEnvOk ρ W Bnd) (sA : Stage)
    {idx a : Tm} {vIdx : Bnd.TI.Dom} {va : (Bnd.TA vIdx).Dom}
    (hIdx : Denotes ρ idx ⟨Bnd.TI, vIdx⟩) (ha : Denotes ρ a ⟨Bnd.TA vIdx, va⟩) :
    Denotes ρ (W.appHasInf sA idx a) (boolDyn (Bnd.thi vIdx va)) := by
  have huI := h.huI; have huA := h.huA
  have h1 := denotes_app_of Bnd.huI (Nat.le_of_lt Bnd.huA) Bnd.TI Bnd.hTI
    (fun i => semPi Bnd.uA 0 (Bnd.TA i) (Bnd.hTA i) (fun _ => semBool))
    (fun i => semPi_0_level (Nat.le_of_lt Bnd.huA) (Bnd.hTA i) _)
    _ vIdx h.hI
    (fun i => by
      have hArr := denotes_arr_of (Nat.le_of_lt Bnd.huA) (Nat.zero_le 3)
        (Bnd.TA i) (Bnd.hTA i) semBool rfl ((h.shift1 ⟨Bnd.TI, i⟩).denAppA sA denVar0) denBool
      exact (dyn_encodeTy_eq (Nat.max_zero Bnd.uA)) ▸ hArr)
    h.hhi hIdx
  rw [unpackPi_packPi'] at h1
  have h2 := denotes_appArr_of (Nat.le_of_lt Bnd.huA) (Nat.zero_le 3)
    (Bnd.TA vIdx) (Bnd.hTA vIdx) semBool rfl _ va (h.denAppA sA hIdx) denBool h1 ha
  have h2' := (congrArg (fun x => Denotes ρ _ ⟨semBool, x⟩) (unpackPi_packPi' _ _)).mp h2
  simpa only [IWDesc.appHasInf, huI, huA] using h2'

theorem denAppRFinFn {ρ : Env} {W : IWDesc} {Bnd : IWBundle} (h : IWEnvOk ρ W Bnd) (sA : Stage)
    {idx a : Tm} {vIdx : Bnd.TI.Dom} {va : (Bnd.TA vIdx).Dom}
    (hIdx : Denotes ρ idx ⟨Bnd.TI, vIdx⟩) (ha : Denotes ρ a ⟨Bnd.TA vIdx, va⟩) :
    Denotes ρ (W.appRFinFn sA idx a)
      ⟨semPi 0 Bnd.uI semNat rfl (fun _ => Bnd.TI),
       packPi (Nat.zero_le 3) (by have := Bnd.huI; omega) semNat rfl
         (fun _ => Bnd.TI) (fun _ => Bnd.hTI) (fun n => Bnd.trf vIdx va n.down)⟩ := by
  have huI := h.huI; have huA := h.huA
  have h1 := denotes_app_of Bnd.huI (by have := Bnd.huA; have := Bnd.huI; omega) Bnd.TI Bnd.hTI
    (fun i => semPi Bnd.uA Bnd.uI (Bnd.TA i) (Bnd.hTA i) (fun _ => semPi 0 Bnd.uI semNat rfl (fun _ => Bnd.TI)))
    (fun i => semPi_level (Nat.le_of_lt Bnd.huA) (by have := Bnd.huI; omega) _ _ _)
    _ vIdx h.hI
    (fun i => by
      have hInner := denotes_arr_of (ρ := ⟨Bnd.TI, i⟩ :: ρ) (Nat.zero_le 3) Bnd.huI semNat rfl Bnd.TI Bnd.hTI
        denNat (denotes_shift1.mp h.hI)
      have hInner' := (dyn_encodeTy_eq (Nat.zero_max Bnd.uI)) ▸ hInner
      exact denotes_arr_of (Nat.le_of_lt Bnd.huA) Bnd.huI (Bnd.TA i) (Bnd.hTA i)
        (semPi 0 Bnd.uI semNat rfl (fun _ => Bnd.TI)) (semPi0_level (by have := Bnd.huI; omega) rfl _)
        ((h.shift1 ⟨Bnd.TI, i⟩).denAppA sA denVar0) hInner')
    h.hrf hIdx
  rw [unpackPi_packPi'] at h1
  have hCod : Denotes ρ (Tm.arr 0 Bnd.uI .Nat W.I)
      ⟨semSort Bnd.uI, encodeTy Bnd.uI Bnd.huI (semPi 0 Bnd.uI semNat rfl (fun _ => Bnd.TI))
        (semPi0_level (by have := Bnd.huI; omega) rfl _)⟩ := by
    have h0 := denotes_arr_of (Nat.zero_le 3) Bnd.huI semNat rfl Bnd.TI Bnd.hTI denNat h.hI
    exact (dyn_encodeTy_eq (Nat.zero_max Bnd.uI)) ▸ h0
  have h2 := denotes_appArr_of (Nat.le_of_lt Bnd.huA) Bnd.huI (Bnd.TA vIdx) (Bnd.hTA vIdx)
    (semPi 0 Bnd.uI semNat rfl (fun _ => Bnd.TI)) (semPi0_level (by have := Bnd.huI; omega) rfl _)
    _ va (h.denAppA sA hIdx) hCod h1 ha
  rw [unpackPi_packPi'] at h2
  simpa only [IWDesc.appRFinFn, huI, huA] using h2

theorem denAppB {ρ : Env} {W : IWDesc} {Bnd : IWBundle} (h : IWEnvOk ρ W Bnd) (sA sB : Stage)
    {idx a : Tm} {vIdx : Bnd.TI.Dom} {va : (Bnd.TA vIdx).Dom}
    (hIdx : Denotes ρ idx ⟨Bnd.TI, vIdx⟩) (ha : Denotes ρ a ⟨Bnd.TA vIdx, va⟩) :
    Denotes ρ (W.appB sA sB idx a)
      ⟨semSort Bnd.uB, encodeTy Bnd.uB (Nat.le_of_lt Bnd.huB) (Bnd.TB vIdx va) (Bnd.hTB vIdx va)⟩ := by
  have huI := h.huI; have huA := h.huA; have huB := h.huB
  have h1 := denotes_app_of Bnd.huI (by have := Bnd.huA; have := Bnd.huB; omega) Bnd.TI Bnd.hTI
    (fun i => semPi Bnd.uA (Bnd.uB + 1) (Bnd.TA i) (Bnd.hTA i) (fun _ => semSort Bnd.uB))
    (fun i => semPi_level (Nat.le_of_lt Bnd.huA) (by have := Bnd.huB; omega) _ _ _)
    _ vIdx h.hI
    (fun i => denotes_arr_of (Nat.le_of_lt Bnd.huA) (by have := Bnd.huB; omega)
      (Bnd.TA i) (Bnd.hTA i) (semSort Bnd.uB) (semSort_level (Nat.le_of_lt Bnd.huB))
      ((h.shift1 ⟨Bnd.TI, i⟩).denAppA sA denVar0) (denSort sB Bnd.huB))
    h.hB hIdx
  rw [unpackPi_packPi'] at h1
  have h2 := denotes_appArr_of (Nat.le_of_lt Bnd.huA) (by have := Bnd.huB; omega)
    (Bnd.TA vIdx) (Bnd.hTA vIdx) (semSort Bnd.uB) (semSort_level (Nat.le_of_lt Bnd.huB))
    _ va (h.denAppA sA hIdx) (denSort sB Bnd.huB) h1 ha
  rw [unpackPi_packPi'] at h2
  simpa only [IWDesc.appB, huI, huA, huB] using h2

theorem denAppRInf {ρ : Env} {W : IWDesc} {Bnd : IWBundle} (h : IWEnvOk ρ W Bnd) (sA sB : Stage)
    {idx a b : Tm} {vIdx : Bnd.TI.Dom} {va : (Bnd.TA vIdx).Dom} {vb : (Bnd.TB vIdx va).Dom}
    (hIdx : Denotes ρ idx ⟨Bnd.TI, vIdx⟩) (ha : Denotes ρ a ⟨Bnd.TA vIdx, va⟩)
    (hb : Denotes ρ b ⟨Bnd.TB vIdx va, vb⟩) :
    Denotes ρ (W.appRInf sA sB idx a b) ⟨Bnd.TI, Bnd.tri vIdx va vb⟩ := by
  have huI := h.huI; have huA := h.huA; have huB := h.huB
  have h1 := denotes_app_of Bnd.huI (by have := Bnd.huA; have := Bnd.huB; have := Bnd.huI; omega) Bnd.TI Bnd.hTI
    (fun i => semPi Bnd.uA (max Bnd.uB Bnd.uI) (Bnd.TA i) (Bnd.hTA i)
      (fun x => semPi Bnd.uB Bnd.uI (Bnd.TB i x) (Bnd.hTB i x) (fun _ => Bnd.TI)))
    (fun i => semPi_level (Nat.le_of_lt Bnd.huA) (by have := Bnd.huB; have := Bnd.huI; omega) _ _ _)
    _ vIdx h.hI
    (fun i => denotes_pi_of (Nat.le_of_lt Bnd.huA) (by have := Bnd.huB; have := Bnd.huI; omega)
      (Bnd.TA i) (Bnd.hTA i)
      (fun x => semPi Bnd.uB Bnd.uI (Bnd.TB i x) (Bnd.hTB i x) (fun _ => Bnd.TI))
      (fun x => semPi_level (Nat.le_of_lt Bnd.huB) (by have := Bnd.huI; omega) _ _ _)
      ((h.shift1 ⟨Bnd.TI, i⟩).denAppA sA denVar0)
      (fun x => denotes_arr_of (Nat.le_of_lt Bnd.huB) Bnd.huI
        (Bnd.TB i x) (Bnd.hTB i x) Bnd.TI Bnd.hTI
        ((h.shift2 ⟨Bnd.TA i, x⟩ ⟨Bnd.TI, i⟩).denAppB sA sB denVar1 denVar0)
        (denotes_shift2.mp h.hI)))
    h.hri hIdx
  rw [unpackPi_packPi'] at h1
  have h2 := denotes_app_of (Nat.le_of_lt Bnd.huA) (by have := Bnd.huB; have := Bnd.huI; omega)
    (Bnd.TA vIdx) (Bnd.hTA vIdx)
    (fun x => semPi Bnd.uB Bnd.uI (Bnd.TB vIdx x) (Bnd.hTB vIdx x) (fun _ => Bnd.TI))
    (fun x => semPi_level (Nat.le_of_lt Bnd.huB) (by have := Bnd.huI; omega) _ _ _)
    _ va (h.denAppA sA hIdx)
    (fun x => denotes_arr_of (Nat.le_of_lt Bnd.huB) Bnd.huI
      (Bnd.TB vIdx x) (Bnd.hTB vIdx x) Bnd.TI Bnd.hTI
      ((h.shift1 ⟨Bnd.TA vIdx, x⟩).denAppB sA sB (denotes_shift1.mp hIdx) denVar0)
      (denotes_shift1.mp h.hI))
    h1 ha
  rw [unpackPi_packPi'] at h2
  have h3 := denotes_appArr_of (Nat.le_of_lt Bnd.huB) Bnd.huI
    (Bnd.TB vIdx va) (Bnd.hTB vIdx va) Bnd.TI Bnd.hTI
    _ vb (h.denAppB sA sB hIdx ha) h.hI h2 hb
  rw [unpackPi_packPi'] at h3
  simpa only [IWDesc.appRInf, huI, huA, huB] using h3

theorem denAppP {ρ : Env} {W : IWDesc} {Bnd : IWBundle} (h : IWEnvOk ρ W Bnd)
    {w : Nat} (hw : w < 3) {P idx x : Tm} {vIdx : Bnd.TI.Dom}
    {vP : (semIWMotiveTy Bnd w hw).Dom} {vx : (Bnd.semIWType vIdx).Dom}
    (hP : Denotes ρ P ⟨semIWMotiveTy Bnd w hw, vP⟩)
    (hIdx : Denotes ρ idx ⟨Bnd.TI, vIdx⟩)
    (hx : Denotes ρ x ⟨Bnd.semIWType vIdx, vx⟩) :
    Denotes ρ (W.appP w P idx x)
      ⟨semSort w, encodeTy w (Nat.le_of_lt hw) (iwMotive Bnd w hw vP vIdx vx) (iwMotive_level Bnd w hw vP vIdx vx)⟩ := by
  have huI := h.huI; have huW := h.huW; have hst := h.hstage
  have huW2 : max Bnd.uA Bnd.uB ≤ 2 := by have := Bnd.huA; have := Bnd.huB; omega
  have h1 := denotes_app_of Bnd.huI (by omega : max (max Bnd.uA Bnd.uB) (w + 1) ≤ 3) Bnd.TI Bnd.hTI
    (fun i => semPi (max Bnd.uA Bnd.uB) (w + 1) (Bnd.semIWType i) (Bnd.semIWType_level i) (fun _ => semSort w))
    (fun i => semPi_level Bnd.huW (by omega) (Bnd.semIWType i) (Bnd.semIWType_level i) _)
    vP vIdx h.hI
    (fun i => denotes_arr_of Bnd.huW (by omega : w + 1 ≤ 3)
      (Bnd.semIWType i) (Bnd.semIWType_level i) (semSort w) (semSort_level (Nat.le_of_lt hw))
      ((h.shift1 ⟨Bnd.TI, i⟩).denApply denVar0) (denSort W.stage hw))
    hP hIdx
  have h2 := denotes_appArr_of Bnd.huW (by omega : w + 1 ≤ 3)
    (Bnd.semIWType vIdx) (Bnd.semIWType_level vIdx) (semSort w) (semSort_level (Nat.le_of_lt hw))
    _ vx (h.denApply hIdx) (denSort W.stage hw) h1 hx
  have heq : encodeTy w (Nat.le_of_lt hw) (iwMotive Bnd w hw vP vIdx vx) (iwMotive_level Bnd w hw vP vIdx vx) =
      unpackPi Bnd.huW (by omega : w + 1 ≤ 4) (Bnd.semIWType vIdx) (Bnd.semIWType_level vIdx)
        (fun _ => semSort w) (fun _ => semSort_level (Nat.le_of_lt hw))
        (unpackPi Bnd.huI (by omega) Bnd.TI Bnd.hTI _ _ vP vIdx) vx :=
    encodeTy_decodeTy (Nat.le_of_lt hw) _
  rw [← heq] at h2
  simpa only [IWDesc.appP, huI, huW, hst] using h2

theorem denChildrenFinAt {ρ : Env} {W : IWDesc} {Bnd : IWBundle} (h : IWEnvOk ρ W Bnd)
    {r n : Tm} {fr : Nat → Bnd.TI.Dom} {vn : Nat}
    (hr : Denotes ρ r ⟨semPi 0 Bnd.uI semNat rfl (fun _ => Bnd.TI),
      packPi (Nat.zero_le 3) (by have := Bnd.huI; omega) semNat rfl
        (fun _ => Bnd.TI) (fun _ => Bnd.hTI) (fun k => fr k.down)⟩)
    (hn : Denotes ρ n (natDyn vn)) :
    Denotes ρ (W.childrenFinAt r n)
      ⟨semSort (max Bnd.uA Bnd.uB),
       encodeTy (max Bnd.uA Bnd.uB) Bnd.huW (Bnd.semChildrenFin fr vn)
         (iwChildrenFin_level Bnd.stage Bnd.huW Bnd.semIWType Bnd.semIWType_level fr vn)⟩ := by
  let uW := max Bnd.uA Bnd.uB
  have huW2 : uW ≤ 2 := by have := Bnd.huA; have := Bnd.huB; omega
  have huW1 : uW + 1 ≤ 3 := by omega
  have hW_uW : W.uW = uW := h.huW.symm
  have hst : W.stage = Bnd.stage := h.hstage.symm
  have huI : W.uI = Bnd.uI := h.huI.symm
  let vMot : (semPi 0 (uW + 2) semNat rfl (fun _ => semSort (uW + 1))).Dom :=
    packPi (Nat.zero_le 3) (by omega : uW + 2 ≤ 4) semNat rfl (fun _ => semSort (uW + 1))
      (fun _ => semSort_level huW1)
      (fun _ => encodeTy (uW + 1) huW1 (semSort uW) (semSort_level Bnd.huW))
  have hMot : Denotes ρ (.Lam 0 (uW + 2) .Nat (.Sort Bnd.stage (uW + 1)) (.Sort Bnd.stage uW))
      ⟨semPi 0 (uW + 2) semNat rfl (fun _ => semSort (uW + 1)), vMot⟩ :=
    denotes_lam_sort_of (Nat.zero_le 3) huW1 semNat rfl _ denNat (fun _ => denSort Bnd.stage (by omega))
  have hMotEq : natMotive (uW + 1) huW1 vMot = fun _ => semSort uW := by
    funext k; rw [natMotive_packPi, decodeTy_encodeTy huW1]
  let vBase : (semSort uW).Dom :=
    encodeTy uW Bnd.huW (semUnitAt Bnd.stage uW) (semUnitAt_level Bnd.stage Bnd.huW)
  have hBase : Denotes ρ (Tm.UnitAt Bnd.stage uW) ⟨semSort uW, vBase⟩ :=
    denotes_UnitAt Bnd.stage Bnd.huW
  let stepFn : (k : semNat.Dom) → (semPi (uW + 1) (uW + 1) (semSort uW) (semSort_level Bnd.huW) (fun _ => semSort uW)).Dom :=
    fun k => packPi huW1 (by omega) (semSort uW) (semSort_level Bnd.huW) (fun _ => semSort uW)
      (fun _ => semSort_level Bnd.huW)
      (fun vTail => encodeTy uW Bnd.huW
        (semSigma uW uW (Bnd.semIWType (fr k.down)) (Bnd.semIWType_level (fr k.down))
          (fun _ => decodeTy uW vTail))
        (by rw [semSigma_level Bnd.huW Bnd.huW]; simp [uW]))
  let vStep : (semNatStepTy (uW + 1) huW1 (fun _ => semSort uW) (fun _ => semSort_level Bnd.huW)).Dom :=
    packPi (Nat.zero_le 3) (by omega) semNat rfl
      (fun _ => semPi (uW + 1) (uW + 1) (semSort uW) (semSort_level Bnd.huW) (fun _ => semSort uW))
      (fun _ => semPi_same_level huW1 _ _) stepFn
  have hStep : Denotes ρ
      (.Lam 0 (uW + 1) .Nat (Tm.arr (uW + 1) (uW + 1) (.Sort Bnd.stage uW) (.Sort Bnd.stage uW))
        (.Lam (uW + 1) (uW + 1) (.Sort Bnd.stage uW) (.Sort Bnd.stage uW)
          (Tm.prod uW uW
            ((W.shift 2 0).apply (Tm.appArr 0 Bnd.uI .Nat (W.I.shift 2 0) (r.shift 2 0) (.Var 1)))
            (.Var 0))))
      ⟨semNatStepTy (uW + 1) huW1 (fun _ => semSort uW) (fun _ => semSort_level Bnd.huW), vStep⟩ := by
    apply denotes_lam_of (Nat.zero_le 3) huW1 semNat rfl
      (fun _ => semPi (uW + 1) (uW + 1) (semSort uW) (semSort_level Bnd.huW) (fun _ => semSort uW))
      (fun _ => semPi_same_level huW1 _ _) stepFn denNat
    · intro k
      have hArr := denotes_arr_of (ρ := natDyn k.down :: ρ) huW1 huW1 (semSort uW) (semSort_level Bnd.huW)
        (semSort uW) (semSort_level Bnd.huW) (denSort Bnd.stage (by omega)) (denSort Bnd.stage (by omega))
      exact (dyn_encodeTy_eq (Nat.max_self (uW + 1))) ▸ hArr
    · intro k
      apply denotes_lam_of huW1 huW1 (semSort uW) (semSort_level Bnd.huW)
        (fun _ => semSort uW) (fun _ => semSort_level Bnd.huW) _ (denSort Bnd.stage (by omega))
        (fun _ => denSort Bnd.stage (by omega))
      intro vTail
      have hrk0 := denotes_appArr_of (ρ := ⟨semSort uW, vTail⟩ :: natDyn k.down :: ρ) (Nat.zero_le 3) Bnd.huI semNat rfl Bnd.TI Bnd.hTI
        (packPi (Nat.zero_le 3) (by have := Bnd.huI; omega) semNat rfl
          (fun _ => Bnd.TI) (fun _ => Bnd.hTI) (fun k => fr k.down))
        k denNat (denotes_shift2.mp h.hI) (denotes_shift2.mp hr) denVar1
      have hrk := (congrArg (fun x => Denotes _ _ ⟨Bnd.TI, x⟩) (unpackPi_packPi' _ _)).mp hrk0
      have hHead := (h.shift2 ⟨semSort uW, vTail⟩ (natDyn k.down)).denApply hrk
      have hTail : Denotes (⟨semSort uW, vTail⟩ :: natDyn k.down :: ρ) (.Var 0)
          ⟨semSort uW, encodeTy uW Bnd.huW (decodeTy uW vTail) (decodeTy_level Bnd.huW vTail)⟩ := by
        rw [encodeTy_decodeTy Bnd.huW vTail]; exact denVar0
      have hP := denotes_prod_of Bnd.huW Bnd.huW (Bnd.semIWType (fr k.down)) (Bnd.semIWType_level (fr k.down))
        (decodeTy uW vTail) (decodeTy_level Bnd.huW vTail) hHead hTail
      exact (dyn_encodeTy_eq (Nat.max_self uW)) ▸ hP
  have hRecEq : ∀ k : Nat,
      semNatRec (uW + 1) huW1 (fun _ => semSort uW) (fun _ => semSort_level Bnd.huW) vBase vStep k =
        encodeTy uW Bnd.huW (Bnd.semChildrenFin fr k)
          (iwChildrenFin_level Bnd.stage Bnd.huW Bnd.semIWType Bnd.semIWType_level fr k) := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
        have hstep := unpackNatStep_packPi (uW + 1) huW1 (fun _ => semSort uW) (fun _ => semSort_level Bnd.huW)
          (fun k vTail => encodeTy uW Bnd.huW
            (semSigma uW uW (Bnd.semIWType (fr k.down)) (Bnd.semIWType_level (fr k.down)) (fun _ => decodeTy uW vTail))
            (by rw [semSigma_level Bnd.huW Bnd.huW]; simp [uW]))
          m (semNatRec (uW + 1) huW1 (fun _ => semSort uW) (fun _ => semSort_level Bnd.huW) vBase vStep m)
        change unpackNatStep (uW + 1) huW1 (fun _ => semSort uW) (fun _ => semSort_level Bnd.huW) vStep m
          (semNatRec (uW + 1) huW1 (fun _ => semSort uW) (fun _ => semSort_level Bnd.huW) vBase vStep m) = _
        rw [hstep, ih, decodeTy_encodeTy Bnd.huW]
        rfl
  have hNatRec : Denotes ρ
      (.NatRec (uW + 1)
        (.Lam 0 (uW + 2) .Nat (.Sort Bnd.stage (uW + 1)) (.Sort Bnd.stage uW))
        (Tm.UnitAt Bnd.stage uW)
        (.Lam 0 (uW + 1) .Nat (Tm.arr (uW + 1) (uW + 1) (.Sort Bnd.stage uW) (.Sort Bnd.stage uW))
          (.Lam (uW + 1) (uW + 1) (.Sort Bnd.stage uW) (.Sort Bnd.stage uW)
            (Tm.prod uW uW
              ((W.shift 2 0).apply (Tm.appArr 0 Bnd.uI .Nat (W.I.shift 2 0) (r.shift 2 0) (.Var 1)))
              (.Var 0))))
        n)
      ⟨semSort uW, encodeTy uW Bnd.huW (Bnd.semChildrenFin fr vn)
        (iwChildrenFin_level Bnd.stage Bnd.huW Bnd.semIWType Bnd.semIWType_level fr vn)⟩ := by
    have h0 := denotes_natRec_of huW1 vMot (fun _ => semSort uW) (fun _ => semSort_level Bnd.huW)
      hMotEq vBase vStep vn hMot hBase hStep hn
    rwa [hRecEq vn] at h0
  simpa only [IWDesc.childrenFinAt, hW_uW, hst, huI] using hNatRec

theorem denChildrenFin {ρ : Env} {W : IWDesc} {Bnd : IWBundle} (h : IWEnvOk ρ W Bnd) (sA : Stage)
    {idx a : Tm} {vIdx : Bnd.TI.Dom} {va : (Bnd.TA vIdx).Dom}
    (hIdx : Denotes ρ idx ⟨Bnd.TI, vIdx⟩) (ha : Denotes ρ a ⟨Bnd.TA vIdx, va⟩) :
    Denotes ρ (W.childrenFin sA idx a)
      ⟨semSort (max Bnd.uA Bnd.uB),
       encodeTy (max Bnd.uA Bnd.uB) Bnd.huW (Bnd.semChildrenFin (Bnd.trf vIdx va) (Bnd.tkf vIdx va))
         (iwChildrenFin_level Bnd.stage Bnd.huW Bnd.semIWType Bnd.semIWType_level (Bnd.trf vIdx va) (Bnd.tkf vIdx va))⟩ :=
  h.denChildrenFinAt (h.denAppRFinFn sA hIdx ha) (h.denAppKFin sA hIdx ha)

theorem denChildrenInfMotive {ρ : Env} {W : IWDesc} {Bnd : IWBundle} (h : IWEnvOk ρ W Bnd) (sA sB : Stage)
    {idx a b0 : Tm} {vIdx : Bnd.TI.Dom} {va : (Bnd.TA vIdx).Dom} {vb0 : Bool}
    (hIdx : Denotes ρ idx ⟨Bnd.TI, vIdx⟩) (ha : Denotes ρ a ⟨Bnd.TA vIdx, va⟩)
    (hb0 : Denotes ρ b0 (boolDyn vb0)) :
    Denotes ρ (W.childrenInfMotive sA sB idx a b0)
      ⟨semSort (max Bnd.uA Bnd.uB),
       encodeTy (max Bnd.uA Bnd.uB) Bnd.huW (Bnd.semChildrenInf vIdx va vb0)
         (iwChildrenInf_level Bnd.stage (Nat.le_max_right Bnd.uA Bnd.uB) Bnd.huW Bnd.TA Bnd.TB Bnd.hTB Bnd.tri Bnd.semIWType vIdx va vb0)⟩ := by
  let uW := max Bnd.uA Bnd.uB
  have huW2 : uW ≤ 2 := by have := Bnd.huA; have := Bnd.huB; omega
  have huW1 : uW + 1 ≤ 3 := by omega
  have hW_uW : W.uW = uW := h.huW.symm
  have hst : W.stage = Bnd.stage := h.hstage.symm
  have huB : W.uB = Bnd.uB := h.huB.symm
  have hInfTy : Denotes ρ
      (.Pi Bnd.uB uW (W.appB sA sB idx a)
        ((W.shift 1 0).apply ((W.shift 1 0).appRInf sA sB (idx.shift 1 0) (a.shift 1 0) (.Var 0))))
      ⟨semSort uW, encodeTy uW Bnd.huW
        (semPi Bnd.uB uW (Bnd.TB vIdx va) (Bnd.hTB vIdx va) (fun y => Bnd.semIWType (Bnd.tri vIdx va y)))
        (by rw [semPi_level (Nat.le_of_lt Bnd.huB) (by omega)]; omega)⟩ := by
    have hP := denotes_pi_of (Nat.le_of_lt Bnd.huB) Bnd.huW (Bnd.TB vIdx va) (Bnd.hTB vIdx va)
      (fun y => Bnd.semIWType (Bnd.tri vIdx va y)) (fun y => Bnd.semIWType_level _)
      (h.denAppB sA sB hIdx ha)
      (fun y => (h.shift1 ⟨Bnd.TB vIdx va, y⟩).denApply
        ((h.shift1 ⟨Bnd.TB vIdx va, y⟩).denAppRInf sA sB (denotes_shift1.mp hIdx) (denotes_shift1.mp ha) denVar0))
    exact (dyn_encodeTy_eq (Nat.max_eq_right (Nat.le_max_right Bnd.uA Bnd.uB))) ▸ hP
  have hIte := denotes_boolIte (s := Bnd.stage) huW1 (T := semSort uW) (semSort_level Bnd.huW)
    (denSort Bnd.stage (by omega)) (denotes_UnitAt Bnd.stage Bnd.huW) hInfTy hb0
  dsimp only [uW] at hIte ⊢
  rw [IWDesc.childrenInfMotive, hW_uW, hst, huB]
  cases vb0
  · simp only [Bool.false_eq_true, ↓reduceIte] at hIte; exact hIte
  · simp only [↓reduceIte] at hIte; exact hIte

theorem denChildrenInf {ρ : Env} {W : IWDesc} {Bnd : IWBundle} (h : IWEnvOk ρ W Bnd) (sA sB : Stage)
    {idx a : Tm} {vIdx : Bnd.TI.Dom} {va : (Bnd.TA vIdx).Dom}
    (hIdx : Denotes ρ idx ⟨Bnd.TI, vIdx⟩) (ha : Denotes ρ a ⟨Bnd.TA vIdx, va⟩) :
    Denotes ρ (W.childrenInf sA sB idx a)
      ⟨semSort (max Bnd.uA Bnd.uB),
       encodeTy (max Bnd.uA Bnd.uB) Bnd.huW (Bnd.semChildrenInf vIdx va (Bnd.thi vIdx va))
         (iwChildrenInf_level Bnd.stage (Nat.le_max_right Bnd.uA Bnd.uB) Bnd.huW Bnd.TA Bnd.TB Bnd.hTB Bnd.tri Bnd.semIWType vIdx va (Bnd.thi vIdx va))⟩ :=
  h.denChildrenInfMotive sA sB hIdx ha (h.denAppHasInf sA hIdx ha)

theorem denIHFinAt {ρ : Env} {W : IWDesc} {Bnd : IWBundle} (h : IWEnvOk ρ W Bnd)
    {w : Nat} (hw : w < 3) {P r n c : Tm}
    {vP : (semIWMotiveTy Bnd w hw).Dom}
    {fr : Nat → Bnd.TI.Dom} {vn : Nat}
    {vc : (Bnd.semChildrenFin fr vn).Dom}
    (hP : Denotes ρ P ⟨semIWMotiveTy Bnd w hw, vP⟩)
    (hr : Denotes ρ r ⟨semPi 0 Bnd.uI semNat rfl (fun _ => Bnd.TI),
      packPi (Nat.zero_le 3) (by have := Bnd.huI; omega) semNat rfl
        (fun _ => Bnd.TI) (fun _ => Bnd.hTI) (fun k => fr k.down)⟩)
    (hn : Denotes ρ n (natDyn vn))
    (hc : Denotes ρ c ⟨Bnd.semChildrenFin fr vn, vc⟩) :
    Denotes ρ (W.ihFinAt P w r n c)
      ⟨semSort w,
       encodeTy w (Nat.le_of_lt hw)
         (Bnd.semIHFin hw (iwMotive Bnd w hw vP) (iwMotive_level Bnd w hw vP) fr vn vc)
         (iwIHFin_level Bnd.stage Bnd.huW Bnd.semIWType Bnd.semIWType_level hw _ _ fr vn vc)⟩ := by
  let uW := max Bnd.uA Bnd.uB
  let uM := max uW (w + 1)
  have huW2 : uW ≤ 2 := by have := Bnd.huA; have := Bnd.huB; omega
  have huM3 : uM ≤ 3 := by omega
  have hw3 : w ≤ 3 := Nat.le_of_lt hw
  have hW_uW : W.uW = uW := h.huW.symm
  have hst : W.stage = Bnd.stage := h.hstage.symm
  have huI : W.uI = Bnd.uI := h.huI.symm
  let Pfn := iwMotive Bnd w hw vP
  let hPfn := iwMotive_level Bnd w hw vP
  let M (k : Nat) : SemTy :=
    semPi uW (w + 1) (Bnd.semChildrenFin fr k)
      (iwChildrenFin_level Bnd.stage Bnd.huW Bnd.semIWType Bnd.semIWType_level fr k)
      (fun _ => semSort w)
  have hM : ∀ k, (M k).level = uM := fun k =>
    semPi_level Bnd.huW (by omega : w + 1 ≤ 4) _ _ _
  let vMot : (semPi 0 (uM + 1) semNat rfl (fun _ => semSort uM)).Dom :=
    packPi (Nat.zero_le 3) (by omega : uM + 1 ≤ 4) semNat rfl (fun _ => semSort uM)
      (fun _ => semSort_level huM3)
      (fun k => encodeTy uM huM3 (M k.down) (hM k.down))
  have hMot : Denotes ρ
      (.Lam 0 (uM + 1) .Nat (.Sort Bnd.stage uM)
        (Tm.arr uW (w + 1) ((W.shift 1 0).childrenFinAt (r.shift 1 0) (.Var 0)) (.Sort Bnd.stage w)))
      ⟨semPi 0 (uM + 1) semNat rfl (fun _ => semSort uM), vMot⟩ := by
    apply denotes_lam_sort_of (Nat.zero_le 3) huM3 semNat rfl _ denNat
    intro k
    exact denotes_arr_of Bnd.huW (by omega : w + 1 ≤ 3)
      (Bnd.semChildrenFin fr k.down) (iwChildrenFin_level Bnd.stage Bnd.huW Bnd.semIWType Bnd.semIWType_level fr k.down)
      (semSort w) (semSort_level hw3)
      ((h.shift1 (natDyn k.down)).denChildrenFinAt (denotes_shift1.mp hr) denVar0) (denSort Bnd.stage hw)
  have hMotEq : natMotive uM huM3 vMot = M := by
    funext k; rw [natMotive_packPi, decodeTy_encodeTy huM3]
  let vBase : (M 0).Dom :=
    packPi Bnd.huW (by omega) (semUnitAt Bnd.stage uW) (semUnitAt_level Bnd.stage Bnd.huW)
      (fun _ => semSort w) (fun _ => semSort_level hw3)
      (fun _ => encodeTy w hw3 (semUnitAt Bnd.stage w) (semUnitAt_level Bnd.stage hw3))
  have hBase : Denotes ρ
      (.Lam uW (w + 1) (Tm.UnitAt Bnd.stage uW) (.Sort Bnd.stage w) (Tm.UnitAt Bnd.stage w))
      ⟨M 0, vBase⟩ :=
    denotes_lam_of Bnd.huW (by omega : w + 1 ≤ 3)
      (semUnitAt Bnd.stage uW) (semUnitAt_level Bnd.stage Bnd.huW)
      (fun _ => semSort w) (fun _ => semSort_level hw3) _
      (denotes_UnitAt Bnd.stage Bnd.huW) (fun _ => denSort Bnd.stage hw)
      (fun _ => denotes_UnitAt Bnd.stage hw3)
  let stepInner (k : Nat) (ih : (M k).Dom) (cf : (Bnd.semChildrenFin fr (k + 1)).Dom) : (semSort w).Dom :=
    let x := fstSigma Bnd.huW Bnd.huW (Bnd.semIWType (fr k)) (Bnd.semIWType_level (fr k))
      (fun _ => Bnd.semChildrenFin fr k) cf
    let xs := sndSigma Bnd.huW Bnd.huW (Bnd.semIWType (fr k)) (Bnd.semIWType_level (fr k))
      (fun _ => Bnd.semChildrenFin fr k)
      (fun _ => iwChildrenFin_level Bnd.stage Bnd.huW Bnd.semIWType Bnd.semIWType_level fr k) cf
    let vTailTy := unpackPi Bnd.huW (by omega : w + 1 ≤ 4) (Bnd.semChildrenFin fr k)
      (iwChildrenFin_level Bnd.stage Bnd.huW Bnd.semIWType Bnd.semIWType_level fr k)
      (fun _ => semSort w) (fun _ => semSort_level hw3) ih xs
    encodeTy w hw3 (semSigma w w (Pfn (fr k) x) (hPfn (fr k) x) (fun _ => decodeTy w vTailTy))
      (by rw [semSigma_level hw3 hw3]; simp)
  let stepFn (k : semNat.Dom) : (semPi uM uM (M k.down) (hM k.down) (fun _ => M (k.down + 1))).Dom :=
    packPi huM3 (by omega) (M k.down) (hM k.down) (fun _ => M (k.down + 1)) (fun _ => hM (k.down + 1))
      (fun ih => packPi Bnd.huW (by omega : w + 1 ≤ 4) (Bnd.semChildrenFin fr (k.down + 1))
        (iwChildrenFin_level Bnd.stage Bnd.huW Bnd.semIWType Bnd.semIWType_level fr (k.down + 1))
        (fun _ => semSort w) (fun _ => semSort_level hw3) (stepInner k.down ih))
  let vStep : (semNatStepTy uM huM3 M hM).Dom :=
    packPi (Nat.zero_le 3) (by omega) semNat rfl
      (fun k => semPi uM uM (M k.down) (hM k.down) (fun _ => M (k.down + 1)))
      (fun k => semPi_same_level huM3 (hM k.down) _) stepFn
  have hStep : Denotes ρ
      (.Lam 0 uM .Nat
        (Tm.arr uM uM
          (Tm.arr uW (w + 1) ((W.shift 1 0).childrenFinAt (r.shift 1 0) (.Var 0)) (.Sort Bnd.stage w))
          (Tm.arr uW (w + 1) ((W.shift 1 0).childrenFinAt (r.shift 1 0) (.Succ (.Var 0))) (.Sort Bnd.stage w)))
        (.Lam uM uM
          (Tm.arr uW (w + 1) ((W.shift 1 0).childrenFinAt (r.shift 1 0) (.Var 0)) (.Sort Bnd.stage w))
          (Tm.arr uW (w + 1) ((W.shift 2 0).childrenFinAt (r.shift 2 0) (.Succ (.Var 1))) (.Sort Bnd.stage w))
          (.Lam uW (w + 1) ((W.shift 2 0).childrenFinAt (r.shift 2 0) (.Succ (.Var 1))) (.Sort Bnd.stage w)
            (Tm.prod w w
              ((W.shift 3 0).appP w (P.shift 3 0)
                (Tm.appArr 0 Bnd.uI .Nat (W.I.shift 3 0) (r.shift 3 0) (.Var 2))
                (.Fst uW uW ((W.shift 3 0).apply (Tm.appArr 0 Bnd.uI .Nat (W.I.shift 3 0) (r.shift 3 0) (.Var 2)))
                  (((W.shift 3 0).childrenFinAt (r.shift 3 0) (.Var 2)).shift 1 0) (.Var 0)))
              (Tm.appArr uW (w + 1) ((W.shift 3 0).childrenFinAt (r.shift 3 0) (.Var 2)) (.Sort Bnd.stage w) (.Var 1)
                (.Snd uW uW ((W.shift 3 0).apply (Tm.appArr 0 Bnd.uI .Nat (W.I.shift 3 0) (r.shift 3 0) (.Var 2)))
                  (((W.shift 3 0).childrenFinAt (r.shift 3 0) (.Var 2)).shift 1 0) (.Var 0)))))))
      ⟨semNatStepTy uM huM3 M hM, vStep⟩ := by
    apply denotes_lam_of (Nat.zero_le 3) huM3 semNat rfl
      (fun k => semPi uM uM (M k.down) (hM k.down) (fun _ => M (k.down + 1)))
      (fun k => semPi_same_level huM3 (hM k.down) _) stepFn denNat
    · intro k
      have hMk : Denotes (natDyn k.down :: ρ)
          (Tm.arr uW (w + 1) ((W.shift 1 0).childrenFinAt (r.shift 1 0) (.Var 0)) (.Sort Bnd.stage w))
          ⟨semSort uM, encodeTy uM huM3 (M k.down) (hM k.down)⟩ :=
        denotes_arr_of Bnd.huW (by omega : w + 1 ≤ 3)
          (Bnd.semChildrenFin fr k.down) (iwChildrenFin_level Bnd.stage Bnd.huW Bnd.semIWType Bnd.semIWType_level fr k.down)
          (semSort w) (semSort_level hw3)
          ((h.shift1 (natDyn k.down)).denChildrenFinAt (denotes_shift1.mp hr) denVar0) (denSort Bnd.stage hw)
      have hMSk : Denotes (natDyn k.down :: ρ)
          (Tm.arr uW (w + 1) ((W.shift 1 0).childrenFinAt (r.shift 1 0) (.Succ (.Var 0))) (.Sort Bnd.stage w))
          ⟨semSort uM, encodeTy uM huM3 (M (k.down + 1)) (hM (k.down + 1))⟩ :=
        denotes_arr_of Bnd.huW (by omega : w + 1 ≤ 3)
          (Bnd.semChildrenFin fr (k.down + 1)) (iwChildrenFin_level Bnd.stage Bnd.huW Bnd.semIWType Bnd.semIWType_level fr (k.down + 1))
          (semSort w) (semSort_level hw3)
          ((h.shift1 (natDyn k.down)).denChildrenFinAt (denotes_shift1.mp hr) (n := .Succ (.Var 0)) ⟨k.down, denVar0, rfl⟩)
          (denSort Bnd.stage hw)
      have hArr := denotes_arr_of huM3 huM3 (M k.down) (hM k.down) (M (k.down + 1)) (hM (k.down + 1)) hMk hMSk
      exact (dyn_encodeTy_eq (Nat.max_self uM)) ▸ hArr
    · intro k
      have hMk : Denotes (natDyn k.down :: ρ)
          (Tm.arr uW (w + 1) ((W.shift 1 0).childrenFinAt (r.shift 1 0) (.Var 0)) (.Sort Bnd.stage w))
          ⟨semSort uM, encodeTy uM huM3 (M k.down) (hM k.down)⟩ :=
        denotes_arr_of Bnd.huW (by omega : w + 1 ≤ 3)
          (Bnd.semChildrenFin fr k.down) (iwChildrenFin_level Bnd.stage Bnd.huW Bnd.semIWType Bnd.semIWType_level fr k.down)
          (semSort w) (semSort_level hw3)
          ((h.shift1 (natDyn k.down)).denChildrenFinAt (denotes_shift1.mp hr) denVar0) (denSort Bnd.stage hw)
      apply denotes_lam_of huM3 huM3 (M k.down) (hM k.down) (fun _ => M (k.down + 1)) (fun _ => hM (k.down + 1)) _ hMk
      · intro ih
        exact denotes_arr_of Bnd.huW (by omega : w + 1 ≤ 3)
          (Bnd.semChildrenFin fr (k.down + 1)) (iwChildrenFin_level Bnd.stage Bnd.huW Bnd.semIWType Bnd.semIWType_level fr (k.down + 1))
          (semSort w) (semSort_level hw3)
          ((h.shift2 ⟨M k.down, ih⟩ (natDyn k.down)).denChildrenFinAt (denotes_shift2.mp hr) (n := .Succ (.Var 1)) ⟨k.down, denVar1, rfl⟩)
          (denSort Bnd.stage hw)
      · intro ih
        apply denotes_lam_of Bnd.huW (by omega : w + 1 ≤ 3)
          (Bnd.semChildrenFin fr (k.down + 1)) (iwChildrenFin_level Bnd.stage Bnd.huW Bnd.semIWType Bnd.semIWType_level fr (k.down + 1))
          (fun _ => semSort w) (fun _ => semSort_level hw3) (stepInner k.down ih)
          ((h.shift2 ⟨M k.down, ih⟩ (natDyn k.down)).denChildrenFinAt (denotes_shift2.mp hr) (n := .Succ (.Var 1)) ⟨k.down, denVar1, rfl⟩)
          (fun _ => denSort Bnd.stage hw)
        intro cf
        let ρ3 : Env := ⟨Bnd.semChildrenFin fr (k.down + 1), cf⟩ :: ⟨M k.down, ih⟩ :: natDyn k.down :: ρ
        have hrk : Denotes ρ3 (Tm.appArr 0 Bnd.uI .Nat (W.I.shift 3 0) (r.shift 3 0) (.Var 2)) ⟨Bnd.TI, fr k.down⟩ := by
          have h0 := denotes_appArr_of (ρ := ρ3) (Nat.zero_le 3) Bnd.huI semNat rfl Bnd.TI Bnd.hTI
            (packPi (Nat.zero_le 3) (by have := Bnd.huI; omega) semNat rfl (fun _ => Bnd.TI) (fun _ => Bnd.hTI) (fun n => fr n.down))
            k denNat (denotes_shift3.mp h.hI) (denotes_shift3.mp hr) denVar2
          exact (congrArg (fun x => Denotes ρ3 _ ⟨Bnd.TI, x⟩) (unpackPi_packPi' _ _)).mp h0
        have hWHead : Denotes ρ3 ((W.shift 3 0).apply (Tm.appArr 0 Bnd.uI .Nat (W.I.shift 3 0) (r.shift 3 0) (.Var 2)))
            ⟨semSort uW, encodeTy uW Bnd.huW (Bnd.semIWType (fr k.down)) (Bnd.semIWType_level (fr k.down))⟩ :=
          (h.shift3 _ _ _).denApply hrk
        have hCh0 : Denotes ρ3 ((W.shift 3 0).childrenFinAt (r.shift 3 0) (.Var 2))
            ⟨semSort uW, encodeTy uW Bnd.huW (Bnd.semChildrenFin fr k.down)
              (iwChildrenFin_level Bnd.stage Bnd.huW Bnd.semIWType Bnd.semIWType_level fr k.down)⟩ :=
          (h.shift3 _ _ _).denChildrenFinAt (denotes_shift3.mp hr) denVar2
        have hFst := denotes_fst_of Bnd.huW Bnd.huW
          (Bnd.semIWType (fr k.down)) (Bnd.semIWType_level (fr k.down))
          (fun _ => Bnd.semChildrenFin fr k.down)
          (fun _ => iwChildrenFin_level Bnd.stage Bnd.huW Bnd.semIWType Bnd.semIWType_level fr k.down)
          cf hWHead (fun _ => denotes_shift1.mp hCh0) denVar0
        have hSnd := denotes_snd_of Bnd.huW Bnd.huW
          (Bnd.semIWType (fr k.down)) (Bnd.semIWType_level (fr k.down))
          (fun _ => Bnd.semChildrenFin fr k.down)
          (fun _ => iwChildrenFin_level Bnd.stage Bnd.huW Bnd.semIWType Bnd.semIWType_level fr k.down)
          cf hWHead (fun _ => denotes_shift1.mp hCh0) denVar0
        have hLeft := (h.shift3 _ _ _).denAppP hw (denotes_shift3.mp hP) hrk hFst
        let xs := sndSigma Bnd.huW Bnd.huW (Bnd.semIWType (fr k.down)) (Bnd.semIWType_level (fr k.down))
          (fun _ => Bnd.semChildrenFin fr k.down)
          (fun _ => iwChildrenFin_level Bnd.stage Bnd.huW Bnd.semIWType Bnd.semIWType_level fr k.down) cf
        let vTailTy := unpackPi Bnd.huW (by omega : w + 1 ≤ 4) (Bnd.semChildrenFin fr k.down)
          (iwChildrenFin_level Bnd.stage Bnd.huW Bnd.semIWType Bnd.semIWType_level fr k.down)
          (fun _ => semSort w) (fun _ => semSort_level hw3) ih xs
        have hRight : Denotes ρ3
            (Tm.appArr uW (w + 1) ((W.shift 3 0).childrenFinAt (r.shift 3 0) (.Var 2)) (.Sort Bnd.stage w) (.Var 1)
              (.Snd uW uW ((W.shift 3 0).apply (Tm.appArr 0 Bnd.uI .Nat (W.I.shift 3 0) (r.shift 3 0) (.Var 2)))
                (((W.shift 3 0).childrenFinAt (r.shift 3 0) (.Var 2)).shift 1 0) (.Var 0)))
            ⟨semSort w, vTailTy⟩ :=
          denotes_appArr_of Bnd.huW (by omega : w + 1 ≤ 3)
            (Bnd.semChildrenFin fr k.down)
            (iwChildrenFin_level Bnd.stage Bnd.huW Bnd.semIWType Bnd.semIWType_level fr k.down)
            (semSort w) (semSort_level hw3) ih xs hCh0 (denSort Bnd.stage hw) denVar1 hSnd
        have hRight' : Denotes ρ3
            (Tm.appArr uW (w + 1) ((W.shift 3 0).childrenFinAt (r.shift 3 0) (.Var 2)) (.Sort Bnd.stage w) (.Var 1)
              (.Snd uW uW ((W.shift 3 0).apply (Tm.appArr 0 Bnd.uI .Nat (W.I.shift 3 0) (r.shift 3 0) (.Var 2)))
                (((W.shift 3 0).childrenFinAt (r.shift 3 0) (.Var 2)).shift 1 0) (.Var 0)))
            ⟨semSort w, encodeTy w hw3 (decodeTy w vTailTy) (decodeTy_level hw3 vTailTy)⟩ := by
          rw [encodeTy_decodeTy hw3 vTailTy]; exact hRight
        have hProd := denotes_prod_of hw3 hw3 (Pfn (fr k.down) _) (hPfn _ _)
          (decodeTy w vTailTy) (decodeTy_level hw3 vTailTy) hLeft hRight'
        exact (dyn_encodeTy_eq (Nat.max_self w)) ▸ hProd
  have hRecEq : ∀ (k : Nat) (cf : (Bnd.semChildrenFin fr k).Dom),
      unpackPi Bnd.huW (by omega : w + 1 ≤ 4) (Bnd.semChildrenFin fr k)
        (iwChildrenFin_level Bnd.stage Bnd.huW Bnd.semIWType Bnd.semIWType_level fr k)
        (fun _ => semSort w) (fun _ => semSort_level hw3)
        (semNatRec uM huM3 M hM vBase vStep k) cf =
      encodeTy w hw3 (Bnd.semIHFin hw Pfn hPfn fr k cf)
        (iwIHFin_level Bnd.stage Bnd.huW Bnd.semIWType Bnd.semIWType_level hw Pfn hPfn fr k cf) := by
    intro k
    induction k with
    | zero =>
        intro cf
        exact unpackPi_packPi' (u1 := uW) (u2 := w + 1) (h1 := Bnd.huW) (h2 := (by omega : w + 1 ≤ 4))
          (TA := semUnitAt Bnd.stage uW) (TB := fun _ => semSort w)
          (fun _ => encodeTy w hw3 (semUnitAt Bnd.stage w) (semUnitAt_level Bnd.stage hw3)) cf
    | succ m ih =>
        intro cf
        have hstep1 : unpackNatStep uM huM3 M hM vStep m (semNatRec uM huM3 M hM vBase vStep m) =
            packPi Bnd.huW (by omega : w + 1 ≤ 4) (Bnd.semChildrenFin fr (m + 1))
              (iwChildrenFin_level Bnd.stage Bnd.huW Bnd.semIWType Bnd.semIWType_level fr (m + 1))
              (fun _ => semSort w) (fun _ => semSort_level hw3)
              (stepInner m (semNatRec uM huM3 M hM vBase vStep m)) :=
          unpackNatStep_packPi uM huM3 M hM
            (fun k ih => packPi Bnd.huW (by omega : w + 1 ≤ 4) (Bnd.semChildrenFin fr (k.down + 1))
              (iwChildrenFin_level Bnd.stage Bnd.huW Bnd.semIWType Bnd.semIWType_level fr (k.down + 1))
              (fun _ => semSort w) (fun _ => semSort_level hw3) (stepInner k.down ih))
            m (semNatRec uM huM3 M hM vBase vStep m)
        change unpackPi Bnd.huW (by omega : w + 1 ≤ 4) _ _ _ _
          (unpackNatStep uM huM3 M hM vStep m (semNatRec uM huM3 M hM vBase vStep m)) cf = _
        rw [hstep1]
        have h2 := unpackPi_packPi Bnd.huW (by omega : w + 1 ≤ 4)
          (Bnd.semChildrenFin fr (m + 1))
          (iwChildrenFin_level Bnd.stage Bnd.huW Bnd.semIWType Bnd.semIWType_level fr (m + 1))
          (fun _ => semSort w) (fun _ => semSort_level hw3)
          (stepInner m (semNatRec uM huM3 M hM vBase vStep m)) cf
        rw [h2]
        dsimp only [stepInner]
        rw [ih, decodeTy_encodeTy hw3]
        rfl
  have hNatRec : Denotes ρ
      (.NatRec uM
        (.Lam 0 (uM + 1) .Nat (.Sort Bnd.stage uM)
          (Tm.arr uW (w + 1) ((W.shift 1 0).childrenFinAt (r.shift 1 0) (.Var 0)) (.Sort Bnd.stage w)))
        (.Lam uW (w + 1) (Tm.UnitAt Bnd.stage uW) (.Sort Bnd.stage w) (Tm.UnitAt Bnd.stage w))
        (.Lam 0 uM .Nat
          (Tm.arr uM uM
            (Tm.arr uW (w + 1) ((W.shift 1 0).childrenFinAt (r.shift 1 0) (.Var 0)) (.Sort Bnd.stage w))
            (Tm.arr uW (w + 1) ((W.shift 1 0).childrenFinAt (r.shift 1 0) (.Succ (.Var 0))) (.Sort Bnd.stage w)))
          (.Lam uM uM
            (Tm.arr uW (w + 1) ((W.shift 1 0).childrenFinAt (r.shift 1 0) (.Var 0)) (.Sort Bnd.stage w))
            (Tm.arr uW (w + 1) ((W.shift 2 0).childrenFinAt (r.shift 2 0) (.Succ (.Var 1))) (.Sort Bnd.stage w))
            (.Lam uW (w + 1) ((W.shift 2 0).childrenFinAt (r.shift 2 0) (.Succ (.Var 1))) (.Sort Bnd.stage w)
              (Tm.prod w w
                ((W.shift 3 0).appP w (P.shift 3 0)
                  (Tm.appArr 0 Bnd.uI .Nat (W.I.shift 3 0) (r.shift 3 0) (.Var 2))
                  (.Fst uW uW ((W.shift 3 0).apply (Tm.appArr 0 Bnd.uI .Nat (W.I.shift 3 0) (r.shift 3 0) (.Var 2)))
                    (((W.shift 3 0).childrenFinAt (r.shift 3 0) (.Var 2)).shift 1 0) (.Var 0)))
                (Tm.appArr uW (w + 1) ((W.shift 3 0).childrenFinAt (r.shift 3 0) (.Var 2)) (.Sort Bnd.stage w) (.Var 1)
                  (.Snd uW uW ((W.shift 3 0).apply (Tm.appArr 0 Bnd.uI .Nat (W.I.shift 3 0) (r.shift 3 0) (.Var 2)))
                    (((W.shift 3 0).childrenFinAt (r.shift 3 0) (.Var 2)).shift 1 0) (.Var 0)))))))
        n)
      ⟨M vn, semNatRec uM huM3 M hM vBase vStep vn⟩ :=
    denotes_natRec_of huM3 vMot M hM hMotEq vBase vStep vn hMot hBase hStep hn
  have hApp := denotes_appArr_of Bnd.huW (by omega : w + 1 ≤ 3)
    (Bnd.semChildrenFin fr vn)
    (iwChildrenFin_level Bnd.stage Bnd.huW Bnd.semIWType Bnd.semIWType_level fr vn)
    (semSort w) (semSort_level hw3) _ vc (h.denChildrenFinAt hr hn) (denSort Bnd.stage hw) hNatRec hc
  rw [hRecEq vn vc] at hApp
  simpa only [IWDesc.ihFinAt, hW_uW, hst, huI] using hApp

theorem denIHInf {ρ : Env} {W : IWDesc} {Bnd : IWBundle} (h : IWEnvOk ρ W Bnd) (sA sB : Stage)
    {w : Nat} (hw : w < 3) {P idx a ci : Tm}
    {vP : (semIWMotiveTy Bnd w hw).Dom}
    {vIdx : Bnd.TI.Dom} {va : (Bnd.TA vIdx).Dom}
    {vci : (Bnd.semChildrenInf vIdx va (Bnd.thi vIdx va)).Dom}
    (hP : Denotes ρ P ⟨semIWMotiveTy Bnd w hw, vP⟩)
    (hIdx : Denotes ρ idx ⟨Bnd.TI, vIdx⟩)
    (ha : Denotes ρ a ⟨Bnd.TA vIdx, va⟩)
    (hci : Denotes ρ ci ⟨Bnd.semChildrenInf vIdx va (Bnd.thi vIdx va), vci⟩) :
    Denotes ρ (W.ihInf sA sB P w idx a ci)
      ⟨semSort (max Bnd.uB w),
       encodeTy (max Bnd.uB w) (by have := Bnd.huB; omega)
         (Bnd.semIHInf hw (iwMotive Bnd w hw vP) vIdx va (Bnd.thi vIdx va) vci)
         (iwIHInf_level Bnd.stage Bnd.huB Bnd.huW Bnd.TA Bnd.TB Bnd.hTB Bnd.tri Bnd.semIWType Bnd.semIWType_level hw _ vIdx va (Bnd.thi vIdx va) vci)⟩ := by
  let uW := max Bnd.uA Bnd.uB
  let wInf := max Bnd.uB w
  let uM := max uW (wInf + 1)
  have hwInf2 : wInf ≤ 2 := by have := Bnd.huB; omega
  have huM3 : uM ≤ 3 := by have := Bnd.huA; have := Bnd.huB; omega
  have hwInf3 : wInf ≤ 3 := by omega
  have hW_uW : W.uW = uW := h.huW.symm
  have hst : W.stage = Bnd.stage := h.hstage.symm
  have huB : W.uB = Bnd.uB := h.huB.symm
  let Pfn := iwMotive Bnd w hw vP
  let M (b0 : Bool) : SemTy :=
    semPi uW (wInf + 1) (Bnd.semChildrenInf vIdx va b0)
      (iwChildrenInf_level Bnd.stage (Nat.le_max_right Bnd.uA Bnd.uB) Bnd.huW Bnd.TA Bnd.TB Bnd.hTB Bnd.tri Bnd.semIWType vIdx va b0)
      (fun _ => semSort wInf)
  have hM : ∀ b0, (M b0).level = uM := fun b0 => semPi_level Bnd.huW (by omega : wInf + 1 ≤ 4) _ _ _
  let vMot : (semPi 0 (uM + 1) semBool rfl (fun _ => semSort uM)).Dom :=
    packPi (Nat.zero_le 3) (by omega : uM + 1 ≤ 4) semBool rfl (fun _ => semSort uM)
      (fun _ => semSort_level huM3) (fun b0 => encodeTy uM huM3 (M b0.down) (hM b0.down))
  have hMot : Denotes ρ
      (.Lam 0 (uM + 1) .Bool (.Sort Bnd.stage uM)
        (Tm.arr uW (wInf + 1) ((W.shift 1 0).childrenInfMotive sA sB (idx.shift 1 0) (a.shift 1 0) (.Var 0)) (.Sort Bnd.stage wInf)))
      ⟨semPi 0 (uM + 1) semBool rfl (fun _ => semSort uM), vMot⟩ := by
    apply denotes_lam_sort_of (Nat.zero_le 3) huM3 semBool rfl _ denBool
    intro b0
    exact denotes_arr_of Bnd.huW (by omega : wInf + 1 ≤ 3)
      (Bnd.semChildrenInf vIdx va b0.down)
      (iwChildrenInf_level Bnd.stage (Nat.le_max_right Bnd.uA Bnd.uB) Bnd.huW Bnd.TA Bnd.TB Bnd.hTB Bnd.tri Bnd.semIWType vIdx va b0.down)
      (semSort wInf) (semSort_level hwInf3)
      ((h.shift1 (boolDyn b0.down)).denChildrenInfMotive sA sB (denotes_shift1.mp hIdx) (denotes_shift1.mp ha) denVar0)
      (denSort Bnd.stage (by omega))
  have hMotEq : boolMotive uM huM3 vMot = M := by
    funext b0; rw [boolMotive_packPi, decodeTy_encodeTy huM3]
  let vFalse : (M false).Dom :=
    packPi Bnd.huW (by omega) (semUnitAt Bnd.stage uW) (semUnitAt_level Bnd.stage Bnd.huW)
      (fun _ => semSort wInf) (fun _ => semSort_level hwInf3)
      (fun _ => encodeTy wInf hwInf3 (semUnitAt Bnd.stage wInf) (semUnitAt_level Bnd.stage hwInf3))
  have hFalse : Denotes ρ
      (.Lam uW (wInf + 1) (Tm.UnitAt Bnd.stage uW) (.Sort Bnd.stage wInf) (Tm.UnitAt Bnd.stage wInf))
      ⟨M false, vFalse⟩ :=
    denotes_lam_of Bnd.huW (by omega : wInf + 1 ≤ 3)
      (semUnitAt Bnd.stage uW) (semUnitAt_level Bnd.stage Bnd.huW)
      (fun _ => semSort wInf) (fun _ => semSort_level hwInf3) _
      (denotes_UnitAt Bnd.stage Bnd.huW) (fun _ => denSort Bnd.stage (by omega))
      (fun _ => denotes_UnitAt Bnd.stage hwInf3)
  let infDomTy := semPi Bnd.uB uW (Bnd.TB vIdx va) (Bnd.hTB vIdx va) (fun y => Bnd.semIWType (Bnd.tri vIdx va y))
  have hInfDomLv : infDomTy.level = uW := by
    rw [semPi_level (Nat.le_of_lt Bnd.huB) (by omega)]; exact Nat.max_eq_right (Nat.le_max_right Bnd.uA Bnd.uB)
  have hInfDom : Denotes ρ
      (.Pi Bnd.uB uW (W.appB sA sB idx a)
        ((W.shift 1 0).apply ((W.shift 1 0).appRInf sA sB (idx.shift 1 0) (a.shift 1 0) (.Var 0))))
      ⟨semSort uW, encodeTy uW Bnd.huW infDomTy hInfDomLv⟩ := by
    have h0 := denotes_pi_of (Nat.le_of_lt Bnd.huB) Bnd.huW (Bnd.TB vIdx va) (Bnd.hTB vIdx va)
      (fun y => Bnd.semIWType (Bnd.tri vIdx va y)) (fun y => Bnd.semIWType_level _)
      (h.denAppB sA sB hIdx ha)
      (fun y => (h.shift1 ⟨Bnd.TB vIdx va, y⟩).denApply
        ((h.shift1 ⟨Bnd.TB vIdx va, y⟩).denAppRInf sA sB (denotes_shift1.mp hIdx) (denotes_shift1.mp ha) denVar0))
    exact (dyn_encodeTy_eq (Nat.max_eq_right (Nat.le_max_right Bnd.uA Bnd.uB))) ▸ h0
  let vTrue : (M true).Dom :=
    packPi Bnd.huW (by omega) infDomTy hInfDomLv (fun _ => semSort wInf) (fun _ => semSort_level hwInf3)
      (fun g => encodeTy wInf hwInf3
        (Bnd.semIHInf hw Pfn vIdx va true g)
        (iwIHInf_level Bnd.stage Bnd.huB Bnd.huW Bnd.TA Bnd.TB Bnd.hTB Bnd.tri Bnd.semIWType Bnd.semIWType_level hw Pfn vIdx va true g))
  have hTrue : Denotes ρ
      (.Lam uW (wInf + 1)
        (.Pi Bnd.uB uW (W.appB sA sB idx a)
          ((W.shift 1 0).apply ((W.shift 1 0).appRInf sA sB (idx.shift 1 0) (a.shift 1 0) (.Var 0))))
        (.Sort Bnd.stage wInf)
        (.Pi Bnd.uB w ((W.shift 1 0).appB sA sB (idx.shift 1 0) (a.shift 1 0))
          ((W.shift 2 0).appP w (P.shift 2 0)
            ((W.shift 2 0).appRInf sA sB (idx.shift 2 0) (a.shift 2 0) (.Var 0))
            (.App Bnd.uB uW (((W.shift 1 0).appB sA sB (idx.shift 1 0) (a.shift 1 0)).shift 1 0)
              ((W.shift 3 0).apply ((W.shift 3 0).appRInf sA sB (idx.shift 3 0) (a.shift 3 0) (.Var 0)))
              (.Var 1) (.Var 0)))))
      ⟨M true, vTrue⟩ := by
    apply denotes_lam_of Bnd.huW (by omega : wInf + 1 ≤ 3) infDomTy hInfDomLv
      (fun _ => semSort wInf) (fun _ => semSort_level hwInf3) _ hInfDom (fun _ => denSort Bnd.stage (by omega))
    intro g
    apply denotes_pi_of (Nat.le_of_lt Bnd.huB) (Nat.le_of_lt hw)
      (Bnd.TB vIdx va) (Bnd.hTB vIdx va)
      (fun y => Pfn (Bnd.tri vIdx va y)
        (unpackPi (Nat.le_of_lt Bnd.huB) (by omega) (Bnd.TB vIdx va) (Bnd.hTB vIdx va)
          (fun y => Bnd.semIWType (Bnd.tri vIdx va y)) (fun y => Bnd.semIWType_level _) g y))
      (fun y => iwMotive_level Bnd w hw vP _ _)
      ((h.shift1 ⟨infDomTy, g⟩).denAppB sA sB (denotes_shift1.mp hIdx) (denotes_shift1.mp ha))
    intro y
    let ρ2 : Env := ⟨Bnd.TB vIdx va, y⟩ :: ⟨infDomTy, g⟩ :: ρ
    have hrinf : Denotes ρ2 ((W.shift 2 0).appRInf sA sB (idx.shift 2 0) (a.shift 2 0) (.Var 0))
        ⟨Bnd.TI, Bnd.tri vIdx va y⟩ :=
      (h.shift2 _ _).denAppRInf sA sB (denotes_shift2.mp hIdx) (denotes_shift2.mp ha) denVar0
    have hgb : Denotes ρ2
        (.App Bnd.uB uW (((W.shift 1 0).appB sA sB (idx.shift 1 0) (a.shift 1 0)).shift 1 0)
          ((W.shift 3 0).apply ((W.shift 3 0).appRInf sA sB (idx.shift 3 0) (a.shift 3 0) (.Var 0)))
          (.Var 1) (.Var 0))
        ⟨Bnd.semIWType (Bnd.tri vIdx va y),
         unpackPi (Nat.le_of_lt Bnd.huB) (by omega) (Bnd.TB vIdx va) (Bnd.hTB vIdx va)
           (fun y => Bnd.semIWType (Bnd.tri vIdx va y)) (fun y => Bnd.semIWType_level _) g y⟩ :=
      denotes_app_of (Nat.le_of_lt Bnd.huB) Bnd.huW (Bnd.TB vIdx va) (Bnd.hTB vIdx va)
        (fun y => Bnd.semIWType (Bnd.tri vIdx va y)) (fun y => Bnd.semIWType_level _) g y
        (denotes_shift1.mp ((h.shift1 ⟨infDomTy, g⟩).denAppB sA sB (denotes_shift1.mp hIdx) (denotes_shift1.mp ha)))
        (fun y' => (h.shift3 ⟨Bnd.TB vIdx va, y'⟩ ⟨Bnd.TB vIdx va, y⟩ ⟨infDomTy, g⟩).denApply
          ((h.shift3 _ _ _).denAppRInf sA sB (denotes_shift3.mp hIdx) (denotes_shift3.mp ha) denVar0))
        denVar1 denVar0
    exact (h.shift2 _ _).denAppP hw (denotes_shift2.mp hP) hrinf hgb
  have hBoolRec : Denotes ρ
      (.BoolRec uM
        (.Lam 0 (uM + 1) .Bool (.Sort Bnd.stage uM)
          (Tm.arr uW (wInf + 1) ((W.shift 1 0).childrenInfMotive sA sB (idx.shift 1 0) (a.shift 1 0) (.Var 0)) (.Sort Bnd.stage wInf)))
        (.Lam uW (wInf + 1) (Tm.UnitAt Bnd.stage uW) (.Sort Bnd.stage wInf) (Tm.UnitAt Bnd.stage wInf))
        (.Lam uW (wInf + 1)
          (.Pi Bnd.uB uW (W.appB sA sB idx a)
            ((W.shift 1 0).apply ((W.shift 1 0).appRInf sA sB (idx.shift 1 0) (a.shift 1 0) (.Var 0))))
          (.Sort Bnd.stage wInf)
          (.Pi Bnd.uB w ((W.shift 1 0).appB sA sB (idx.shift 1 0) (a.shift 1 0))
            ((W.shift 2 0).appP w (P.shift 2 0)
              ((W.shift 2 0).appRInf sA sB (idx.shift 2 0) (a.shift 2 0) (.Var 0))
              (.App Bnd.uB uW (((W.shift 1 0).appB sA sB (idx.shift 1 0) (a.shift 1 0)).shift 1 0)
                ((W.shift 3 0).apply ((W.shift 3 0).appRInf sA sB (idx.shift 3 0) (a.shift 3 0) (.Var 0)))
                (.Var 1) (.Var 0)))))
        (W.appHasInf sA idx a))
      (match Bnd.thi vIdx va with | false => ⟨M false, vFalse⟩ | true => ⟨M true, vTrue⟩) := by
    refine ⟨huM3, vMot, hMot, ?_⟩
    generalize h0 : boolMotive uM huM3 vMot = M' at hMotEq ⊢
    subst hMotEq
    exact ⟨vFalse, vTrue, Bnd.thi vIdx va, hFalse, hTrue, h.denAppHasInf sA hIdx ha, rfl⟩
  have hChInf := h.denChildrenInf sA sB hIdx ha
  revert vci hci hBoolRec hChInf
  cases hthi : Bnd.thi vIdx va with
  | false =>
      intro vci hci hBoolRec hChInf
      have hApp := denotes_appArr_of Bnd.huW (by omega : wInf + 1 ≤ 3)
        (Bnd.semChildrenInf vIdx va false)
        (iwChildrenInf_level Bnd.stage (Nat.le_max_right Bnd.uA Bnd.uB) Bnd.huW Bnd.TA Bnd.TB Bnd.hTB Bnd.tri Bnd.semIWType vIdx va false)
        (semSort wInf) (semSort_level hwInf3) vFalse vci
        hChInf (denSort Bnd.stage (by omega)) hBoolRec hci
      have hApp' := (congrArg (fun x => Denotes ρ _ ⟨semSort wInf, x⟩)
        (unpackPi_packPi' (u1 := uW) (u2 := wInf + 1) (h1 := Bnd.huW) (h2 := (by omega : wInf + 1 ≤ 4))
          (TA := semUnitAt Bnd.stage uW) (TB := fun _ => semSort wInf) _ vci)).mp hApp
      rw [IWDesc.ihInf, hW_uW, hst, huB]; exact hApp'
  | true =>
      intro vci hci hBoolRec hChInf
      have hApp := denotes_appArr_of Bnd.huW (by omega : wInf + 1 ≤ 3)
        (Bnd.semChildrenInf vIdx va true)
        (iwChildrenInf_level Bnd.stage (Nat.le_max_right Bnd.uA Bnd.uB) Bnd.huW Bnd.TA Bnd.TB Bnd.hTB Bnd.tri Bnd.semIWType vIdx va true)
        (semSort wInf) (semSort_level hwInf3) vTrue vci
        hChInf (denSort Bnd.stage (by omega)) hBoolRec hci
      have hApp' := (congrArg (fun x => Denotes ρ _ ⟨semSort wInf, x⟩)
        (unpackPi_packPi' (u1 := uW) (u2 := wInf + 1) (h1 := Bnd.huW) (h2 := (by omega : wInf + 1 ≤ 4))
          (TA := infDomTy) (TB := fun _ => semSort wInf) _ vci)).mp hApp
      rw [IWDesc.ihInf, hW_uW, hst, huB]; exact hApp'

theorem semIWStepTy_level (Bnd : IWBundle) {w : Nat} (hw : w < 3)
    (Pfn : (i : Bnd.TI.Dom) → (Bnd.semIWType i).Dom → SemTy)
    (hPfn : ∀ i x, (Pfn i x).level = w) :
    let uW := max Bnd.uA Bnd.uB
    let wInf := max Bnd.uB w
    let u1 := max Bnd.uA (max uW (max uW (max w (max wInf w))))
    (semIWStepTy Bnd w hw Pfn hPfn).level = max Bnd.uI u1 := by
  have := Bnd.huA; have := Bnd.huB
  unfold semIWStepTy
  exact semPi_level Bnd.huI (by omega) _ _ _

theorem denRecStepTy {ρ : Env} {W : IWDesc} {Bnd : IWBundle} (h : IWEnvOk ρ W Bnd) (sA sB : Stage)
    {w : Nat} (hw : w < 3) {P : Tm} {vP : (semIWMotiveTy Bnd w hw).Dom}
    (hP : Denotes ρ P ⟨semIWMotiveTy Bnd w hw, vP⟩) :
    let uW := max Bnd.uA Bnd.uB
    let wInf := max Bnd.uB w
    let u1 := max Bnd.uA (max uW (max uW (max w (max wInf w))))
    Denotes ρ (W.recStepTy sA sB P w)
      ⟨semSort (max Bnd.uI u1),
       encodeTy (max Bnd.uI u1) (by have := Bnd.huI; have := Bnd.huA; have := Bnd.huB; omega)
         (semIWStepTy Bnd w hw (iwMotive Bnd w hw vP) (iwMotive_level Bnd w hw vP))
         (semIWStepTy_level Bnd hw _ _)⟩ := by
  have huI := h.huI; have huA := h.huA; have huB := h.huB; have huW := h.huW
  have h1 : Bnd.uA < 3 := Bnd.huA; have h2 : Bnd.uB < 3 := Bnd.huB
  let Pfn := iwMotive Bnd w hw vP
  let hPfn := iwMotive_level Bnd w hw vP
  let uW := max Bnd.uA Bnd.uB
  let wInf := max Bnd.uB w
  let u5 := max wInf w
  let u4 := max w u5
  let u3 := max uW u4
  let u2 := max uW u3
  let u1 := max Bnd.uA u2
  have hRes := denotes_pi_of Bnd.huI (by omega : u1 ≤ 3) Bnd.TI Bnd.hTI _
    (fun i => semPi_level (Nat.le_of_lt h1) (by omega : u2 ≤ 4) _ _ _) h.hI fun i =>
    denotes_pi_of (Nat.le_of_lt h1) (by omega : u2 ≤ 3) (Bnd.TA i) (Bnd.hTA i) _
      (fun a => semPi_level Bnd.huW (by omega : u3 ≤ 4) _ _ _) ((h.shift1 ⟨Bnd.TI, i⟩).denAppA sA denVar0) fun a =>
    denotes_pi_of Bnd.huW (by omega : u3 ≤ 3) (Bnd.semChildrenFin (Bnd.trf i a) (Bnd.tkf i a))
      (iwChildrenFin_level Bnd.stage Bnd.huW Bnd.semIWType Bnd.semIWType_level _ _) _
      (fun cf => semPi_level Bnd.huW (by omega : u4 ≤ 4) _ _ _)
      ((h.shift2 ⟨Bnd.TA i, a⟩ ⟨Bnd.TI, i⟩).denChildrenFin sA denVar1 denVar0) fun cf =>
    denotes_pi_of Bnd.huW (by omega : u4 ≤ 3) (Bnd.semChildrenInf i a (Bnd.thi i a))
      (iwChildrenInf_level Bnd.stage (Nat.le_max_right Bnd.uA Bnd.uB) Bnd.huW Bnd.TA Bnd.TB Bnd.hTB Bnd.tri Bnd.semIWType _ _ _) _
      (fun ci => semPi_level (Nat.le_of_lt hw) (by omega : u5 ≤ 4) _ _ _)
      ((h.shift3 ⟨_, cf⟩ ⟨Bnd.TA i, a⟩ ⟨Bnd.TI, i⟩).denChildrenInf sA sB denVar2 denVar1) fun ci =>
    denotes_arr_of (Nat.le_of_lt hw) (by omega : u5 ≤ 3)
      (Bnd.semIHFin hw Pfn hPfn (Bnd.trf i a) (Bnd.tkf i a) cf)
      (iwIHFin_level Bnd.stage Bnd.huW Bnd.semIWType Bnd.semIWType_level hw Pfn hPfn _ _ _)
      (semPi wInf w (Bnd.semIHInf hw Pfn i a (Bnd.thi i a) ci)
        (iwIHInf_level Bnd.stage h2 Bnd.huW Bnd.TA Bnd.TB Bnd.hTB Bnd.tri Bnd.semIWType Bnd.semIWType_level hw Pfn _ _ _ _)
        (fun _ => Pfn i (Bnd.iwSup i a cf ci)))
      (semPi_level (by omega : wInf ≤ 3) (by omega : w ≤ 4) _ _ _)
      ((h.shift4 ⟨_, ci⟩ ⟨_, cf⟩ ⟨Bnd.TA i, a⟩ ⟨Bnd.TI, i⟩).denIHFinAt hw (denotes_shift4.mp hP)
        ((h.shift4 _ _ _ _).denAppRFinFn sA denVar3 denVar2) ((h.shift4 _ _ _ _).denAppKFin sA denVar3 denVar2) denVar1)
      (denotes_arr_of (by omega : wInf ≤ 3) (Nat.le_of_lt hw)
        (Bnd.semIHInf hw Pfn i a (Bnd.thi i a) ci)
        (iwIHInf_level Bnd.stage h2 Bnd.huW Bnd.TA Bnd.TB Bnd.hTB Bnd.tri Bnd.semIWType Bnd.semIWType_level hw Pfn _ _ _ _)
        (Pfn i (Bnd.iwSup i a cf ci)) (hPfn i _)
        ((h.shift4 _ _ _ _).denIHInf sA sB hw (denotes_shift4.mp hP) denVar3 denVar2 denVar0)
        ((h.shift4 _ _ _ _).denAppP hw (denotes_shift4.mp hP) denVar3
          ((h.shift4 _ _ _ _).denIntro denVar3 denVar2 denVar1 denVar0)))
  rw [IWDesc.recStepTy]
  dsimp only [uW, wInf, u5, u4, u3, u2, u1] at hRes ⊢
  simp only [← huW, ← huI, ← huA, ← huB]
  exact hRes

theorem denIWMapFin {ρ : Env} {W : IWDesc} {Bnd : IWBundle} (h : IWEnvOk ρ W Bnd)
    {w : Nat} (hw : w < 3) {P st r : Tm}
    {vP : (semIWMotiveTy Bnd w hw).Dom}
    {vst : (semIWStepTy Bnd w hw (iwMotive Bnd w hw vP) (iwMotive_level Bnd w hw vP)).Dom}
    {fr : Nat → Bnd.TI.Dom}
    (hP : Denotes ρ P ⟨semIWMotiveTy Bnd w hw, vP⟩)
    (hst : Denotes ρ st ⟨semIWStepTy Bnd w hw (iwMotive Bnd w hw vP) (iwMotive_level Bnd w hw vP), vst⟩)
    (hr : Denotes ρ r ⟨semPi 0 Bnd.uI semNat rfl (fun _ => Bnd.TI),
      packPi (Nat.zero_le 3) (by have := Bnd.huI; omega) semNat rfl
        (fun _ => Bnd.TI) (fun _ => Bnd.hTI) (fun k => fr k.down)⟩) :
    ∀ (k : Nat) {cf : Tm} {vcf : (Bnd.semChildrenFin fr k).Dom},
      Denotes ρ cf ⟨Bnd.semChildrenFin fr k, vcf⟩ →
      Denotes ρ (W.iwMapFin P w st r k cf)
        ⟨Bnd.semIHFin hw (iwMotive Bnd w hw vP) (iwMotive_level Bnd w hw vP) fr k vcf,
         Bnd.mapIHFin hw (iwMotive Bnd w hw vP) (iwMotive_level Bnd w hw vP)
           (Bnd.iwRec hw (iwMotive Bnd w hw vP) (iwMotive_level Bnd w hw vP)
             (unpackIWStep Bnd w hw (iwMotive Bnd w hw vP) (iwMotive_level Bnd w hw vP) vst))
           fr k vcf⟩
  | 0, _, _, _ => by
      simpa only [IWDesc.iwMapFin, IWBundle.semIHFin, IWBundle.mapIHFin, iwIHFin, iwMapIHFin, h.hstage] using
        denotes_ttAt Bnd.stage (Nat.le_of_lt hw)
  | m + 1, cf, vcf, hcf => by
      have hw3 : w ≤ 3 := Nat.le_of_lt hw
      have huI := h.huI; have huW := h.huW
      let Pfn := iwMotive Bnd w hw vP
      let hPfn := iwMotive_level Bnd w hw vP
      have hrm : Denotes ρ (Tm.appArr 0 Bnd.uI .Nat W.I r (Tm.natOfNat m)) ⟨Bnd.TI, fr m⟩ := by
        have h0 := denotes_appArr_of (Nat.zero_le 3) Bnd.huI semNat rfl Bnd.TI Bnd.hTI
          (packPi (Nat.zero_le 3) (by have := Bnd.huI; omega) semNat rfl (fun _ => Bnd.TI) (fun _ => Bnd.hTI) (fun n => fr n.down))
          (ULift.up m) denNat h.hI hr (denotes_natOfNat ρ m)
        exact (congrArg (fun x => Denotes ρ _ ⟨Bnd.TI, x⟩) (unpackPi_packPi' _ _)).mp h0
      have hWHead := h.denApply hrm
      have hChTail := h.denChildrenFinAt hr (denotes_natOfNat ρ m)
      have hFst := denotes_fst_of Bnd.huW Bnd.huW
        (Bnd.semIWType (fr m)) (Bnd.semIWType_level (fr m))
        (fun _ => Bnd.semChildrenFin fr m)
        (fun _ => iwChildrenFin_level Bnd.stage Bnd.huW Bnd.semIWType Bnd.semIWType_level fr m)
        vcf hWHead (fun _ => denotes_shift1.mp hChTail) hcf
      have hSnd := denotes_snd_of Bnd.huW Bnd.huW
        (Bnd.semIWType (fr m)) (Bnd.semIWType_level (fr m))
        (fun _ => Bnd.semChildrenFin fr m)
        (fun _ => iwChildrenFin_level Bnd.stage Bnd.huW Bnd.semIWType Bnd.semIWType_level fr m)
        vcf hWHead (fun _ => denotes_shift1.mp hChTail) hcf
      have hFstTy := h.denAppP hw hP hrm hFst
      have hSndTy := h.denIHFinAt hw hP hr (denotes_natOfNat ρ m) hSnd
      have hRecHead := h.denRec hw hrm hP hst hFst
      have hRecTail := h.denIWMapFin hw hP hst hr m hSnd
      have hPair := denotes_pair_of hw3 hw3 (Pfn (fr m) _) (hPfn _ _)
        (fun _ => Bnd.semIHFin hw Pfn hPfn fr m _)
        (fun _ => iwIHFin_level Bnd.stage Bnd.huW Bnd.semIWType Bnd.semIWType_level hw Pfn hPfn fr m _)
        _ _ hFstTy (fun _ => denotes_shift1.mp hSndTy) hRecHead hRecTail
      simpa only [IWDesc.iwMapFin, IWBundle.semIHFin, IWBundle.mapIHFin, iwIHFin, iwMapIHFin, huI, huW] using hPair

theorem denIWMapInf {ρ : Env} {W : IWDesc} {Bnd : IWBundle} (h : IWEnvOk ρ W Bnd) (sA sB : Stage)
    {w : Nat} (hw : w < 3) {P st idx a ci : Tm}
    {vP : (semIWMotiveTy Bnd w hw).Dom}
    {vst : (semIWStepTy Bnd w hw (iwMotive Bnd w hw vP) (iwMotive_level Bnd w hw vP)).Dom}
    {vIdx : Bnd.TI.Dom} {va : (Bnd.TA vIdx).Dom}
    {b0 : Bool} {vci : (Bnd.semChildrenInf vIdx va b0).Dom}
    (hP : Denotes ρ P ⟨semIWMotiveTy Bnd w hw, vP⟩)
    (hst : Denotes ρ st ⟨semIWStepTy Bnd w hw (iwMotive Bnd w hw vP) (iwMotive_level Bnd w hw vP), vst⟩)
    (hIdx : Denotes ρ idx ⟨Bnd.TI, vIdx⟩) (ha : Denotes ρ a ⟨Bnd.TA vIdx, va⟩)
    (hci : Denotes ρ ci ⟨Bnd.semChildrenInf vIdx va b0, vci⟩) :
    Denotes ρ (W.iwMapInf sA sB P w st idx a b0 ci)
      ⟨Bnd.semIHInf hw (iwMotive Bnd w hw vP) vIdx va b0 vci,
       Bnd.mapIHInf hw (iwMotive Bnd w hw vP) (iwMotive_level Bnd w hw vP)
         (Bnd.iwRec hw (iwMotive Bnd w hw vP) (iwMotive_level Bnd w hw vP)
           (unpackIWStep Bnd w hw (iwMotive Bnd w hw vP) (iwMotive_level Bnd w hw vP) vst))
         vIdx va b0 vci⟩ := by
  cases b0 with
  | false =>
      simpa only [IWDesc.iwMapInf, IWBundle.semIHInf, IWBundle.mapIHInf, iwIHInf, iwMapIHInf, h.hstage, h.huB] using
        denotes_ttAt Bnd.stage (by have := Bnd.huB; omega : max Bnd.uB w ≤ 3)
  | true =>
      have huB := h.huB; have huW := h.huW
      let Pfn := iwMotive Bnd w hw vP
      let hPfn := iwMotive_level Bnd w hw vP
      let g := unpackPi (Nat.le_of_lt Bnd.huB) (by have := Bnd.huA; have := Bnd.huB; omega)
        (Bnd.TB vIdx va) (Bnd.hTB vIdx va)
        (fun y => Bnd.semIWType (Bnd.tri vIdx va y)) (fun y => Bnd.semIWType_level _) vci
      have hLam := denotes_lam_of (Nat.le_of_lt Bnd.huB) (Nat.le_of_lt hw)
        (Bnd.TB vIdx va) (Bnd.hTB vIdx va)
        (fun y => Pfn (Bnd.tri vIdx va y) (g y)) (fun y => hPfn _ _)
        (fun y => Bnd.iwRec hw Pfn hPfn (unpackIWStep Bnd w hw Pfn hPfn vst) (Bnd.tri vIdx va y) (g y))
        (h.denAppB sA sB hIdx ha)
        (fun y => by
          have hr1 := (h.shift1 ⟨Bnd.TB vIdx va, y⟩).denAppRInf sA sB (denotes_shift1.mp hIdx) (denotes_shift1.mp ha) denVar0
          have hciApp : Denotes (⟨Bnd.TB vIdx va, y⟩ :: ρ)
              (.App Bnd.uB (max Bnd.uA Bnd.uB)
                ((W.shift 1 0).appB sA sB (idx.shift 1 0) (a.shift 1 0))
                ((W.shift 2 0).apply ((W.shift 2 0).appRInf sA sB (idx.shift 2 0) (a.shift 2 0) (.Var 0)))
                (ci.shift 1 0) (.Var 0))
              ⟨Bnd.semIWType (Bnd.tri vIdx va y), g y⟩ :=
            denotes_app_of (Nat.le_of_lt Bnd.huB) Bnd.huW (Bnd.TB vIdx va) (Bnd.hTB vIdx va)
              (fun y => Bnd.semIWType (Bnd.tri vIdx va y)) (fun y => Bnd.semIWType_level _) vci y
              ((h.shift1 _).denAppB sA sB (denotes_shift1.mp hIdx) (denotes_shift1.mp ha))
              (fun y' => (h.shift2 ⟨Bnd.TB vIdx va, y'⟩ ⟨Bnd.TB vIdx va, y⟩).denApply
                ((h.shift2 _ _).denAppRInf sA sB (denotes_shift2.mp hIdx) (denotes_shift2.mp ha) denVar0))
              (denotes_shift1.mp hci) denVar0
          exact (h.shift1 _).denAppP hw (denotes_shift1.mp hP) hr1 hciApp)
        (fun y => by
          have hr1 := (h.shift1 ⟨Bnd.TB vIdx va, y⟩).denAppRInf sA sB (denotes_shift1.mp hIdx) (denotes_shift1.mp ha) denVar0
          have hciApp : Denotes (⟨Bnd.TB vIdx va, y⟩ :: ρ)
              (.App Bnd.uB (max Bnd.uA Bnd.uB)
                ((W.shift 1 0).appB sA sB (idx.shift 1 0) (a.shift 1 0))
                ((W.shift 2 0).apply ((W.shift 2 0).appRInf sA sB (idx.shift 2 0) (a.shift 2 0) (.Var 0)))
                (ci.shift 1 0) (.Var 0))
              ⟨Bnd.semIWType (Bnd.tri vIdx va y), g y⟩ :=
            denotes_app_of (Nat.le_of_lt Bnd.huB) Bnd.huW (Bnd.TB vIdx va) (Bnd.hTB vIdx va)
              (fun y => Bnd.semIWType (Bnd.tri vIdx va y)) (fun y => Bnd.semIWType_level _) vci y
              ((h.shift1 _).denAppB sA sB (denotes_shift1.mp hIdx) (denotes_shift1.mp ha))
              (fun y' => (h.shift2 ⟨Bnd.TB vIdx va, y'⟩ ⟨Bnd.TB vIdx va, y⟩).denApply
                ((h.shift2 _ _).denAppRInf sA sB (denotes_shift2.mp hIdx) (denotes_shift2.mp ha) denVar0))
              (denotes_shift1.mp hci) denVar0
          exact (h.shift1 _).denRec hw hr1 (denotes_shift1.mp hP) (denotes_shift1.mp hst) hciApp)
      dsimp only [IWDesc.iwMapInf, IWBundle.semIHInf, IWBundle.mapIHInf, iwIHInf, iwMapIHInf]
      simp only [← huW, ← huB]
      exact hLam

theorem denAppStep {ρ : Env} {W : IWDesc} {Bnd : IWBundle} (h : IWEnvOk ρ W Bnd) (sA sB : Stage)
    {w : Nat} (hw : w < 3) {P st idx a cf ci ihf ihi : Tm}
    {vP : (semIWMotiveTy Bnd w hw).Dom}
    {vst : (semIWStepTy Bnd w hw (iwMotive Bnd w hw vP) (iwMotive_level Bnd w hw vP)).Dom}
    {vIdx : Bnd.TI.Dom} {va : (Bnd.TA vIdx).Dom}
    {vcf : (Bnd.semChildrenFin (Bnd.trf vIdx va) (Bnd.tkf vIdx va)).Dom}
    {vci : (Bnd.semChildrenInf vIdx va (Bnd.thi vIdx va)).Dom}
    {vihf : (Bnd.semIHFin hw (iwMotive Bnd w hw vP) (iwMotive_level Bnd w hw vP) (Bnd.trf vIdx va) (Bnd.tkf vIdx va) vcf).Dom}
    {vihi : (Bnd.semIHInf hw (iwMotive Bnd w hw vP) vIdx va (Bnd.thi vIdx va) vci).Dom}
    (hP : Denotes ρ P ⟨semIWMotiveTy Bnd w hw, vP⟩)
    (hst : Denotes ρ st ⟨semIWStepTy Bnd w hw (iwMotive Bnd w hw vP) (iwMotive_level Bnd w hw vP), vst⟩)
    (hIdx : Denotes ρ idx ⟨Bnd.TI, vIdx⟩) (ha : Denotes ρ a ⟨Bnd.TA vIdx, va⟩)
    (hcf : Denotes ρ cf ⟨Bnd.semChildrenFin (Bnd.trf vIdx va) (Bnd.tkf vIdx va), vcf⟩)
    (hci : Denotes ρ ci ⟨Bnd.semChildrenInf vIdx va (Bnd.thi vIdx va), vci⟩)
    (hihf : Denotes ρ ihf ⟨Bnd.semIHFin hw (iwMotive Bnd w hw vP) (iwMotive_level Bnd w hw vP) (Bnd.trf vIdx va) (Bnd.tkf vIdx va) vcf, vihf⟩)
    (hihi : Denotes ρ ihi ⟨Bnd.semIHInf hw (iwMotive Bnd w hw vP) vIdx va (Bnd.thi vIdx va) vci, vihi⟩) :
    Denotes ρ (W.appStep sA sB P w st idx a cf ci ihf ihi)
      ⟨iwMotive Bnd w hw vP vIdx (Bnd.iwSup vIdx va vcf vci),
       unpackIWStep Bnd w hw (iwMotive Bnd w hw vP) (iwMotive_level Bnd w hw vP) vst vIdx va vcf vci vihf vihi⟩ := by
  have huI := h.huI; have huA := h.huA; have huB := h.huB; have huW := h.huW
  have h1 : Bnd.uA < 3 := Bnd.huA; have h2 : Bnd.uB < 3 := Bnd.huB
  let Pfn := iwMotive Bnd w hw vP
  let hPfn := iwMotive_level Bnd w hw vP
  let uW := max Bnd.uA Bnd.uB
  let wInf := max Bnd.uB w
  let u5 := max wInf w
  let u4 := max w u5
  let u3 := max uW u4
  let u2 := max uW u3
  let u1 := max Bnd.uA u2
  let T5 (i : Bnd.TI.Dom) (a0 : (Bnd.TA i).Dom) (cf0 : (Bnd.semChildrenFin (Bnd.trf i a0) (Bnd.tkf i a0)).Dom)
      (ci0 : (Bnd.semChildrenInf i a0 (Bnd.thi i a0)).Dom) : SemTy :=
    semPi wInf w (Bnd.semIHInf hw Pfn i a0 (Bnd.thi i a0) ci0)
      (iwIHInf_level Bnd.stage h2 Bnd.huW Bnd.TA Bnd.TB Bnd.hTB Bnd.tri Bnd.semIWType Bnd.semIWType_level hw Pfn i a0 (Bnd.thi i a0) ci0)
      (fun _ => Pfn i (Bnd.iwSup i a0 cf0 ci0))
  let T4 (i : Bnd.TI.Dom) (a0 : (Bnd.TA i).Dom) (cf0 : (Bnd.semChildrenFin (Bnd.trf i a0) (Bnd.tkf i a0)).Dom)
      (ci0 : (Bnd.semChildrenInf i a0 (Bnd.thi i a0)).Dom) : SemTy :=
    semPi w u5 (Bnd.semIHFin hw Pfn hPfn (Bnd.trf i a0) (Bnd.tkf i a0) cf0)
      (iwIHFin_level Bnd.stage Bnd.huW Bnd.semIWType Bnd.semIWType_level hw Pfn hPfn (Bnd.trf i a0) (Bnd.tkf i a0) cf0)
      (fun _ => T5 i a0 cf0 ci0)
  let T3 (i : Bnd.TI.Dom) (a0 : (Bnd.TA i).Dom) (cf0 : (Bnd.semChildrenFin (Bnd.trf i a0) (Bnd.tkf i a0)).Dom) : SemTy :=
    semPi uW u4 (Bnd.semChildrenInf i a0 (Bnd.thi i a0))
      (iwChildrenInf_level Bnd.stage (Nat.le_max_right Bnd.uA Bnd.uB) Bnd.huW Bnd.TA Bnd.TB Bnd.hTB Bnd.tri Bnd.semIWType i a0 (Bnd.thi i a0))
      (fun ci0 => T4 i a0 cf0 ci0)
  let T2 (i : Bnd.TI.Dom) (a0 : (Bnd.TA i).Dom) : SemTy :=
    semPi uW u3 (Bnd.semChildrenFin (Bnd.trf i a0) (Bnd.tkf i a0))
      (iwChildrenFin_level Bnd.stage Bnd.huW Bnd.semIWType Bnd.semIWType_level (Bnd.trf i a0) (Bnd.tkf i a0))
      (fun cf0 => T3 i a0 cf0)
  let T1 (i : Bnd.TI.Dom) : SemTy := semPi Bnd.uA u2 (Bnd.TA i) (Bnd.hTA i) (fun a0 => T2 i a0)
  have hT5 : ∀ i a0 cf0 ci0, (T5 i a0 cf0 ci0).level = u5 := fun _ _ _ _ => semPi_level (by omega) (by omega) _ _ _
  have hT4 : ∀ i a0 cf0 ci0, (T4 i a0 cf0 ci0).level = u4 := fun _ _ _ _ => semPi_level (Nat.le_of_lt hw) (by omega) _ _ _
  have hT3 : ∀ i a0 cf0, (T3 i a0 cf0).level = u3 := fun _ _ _ => semPi_level Bnd.huW (by omega) _ _ _
  have hT2 : ∀ i a0, (T2 i a0).level = u2 := fun _ _ => semPi_level Bnd.huW (by omega) _ _ _
  have hT1 : ∀ i, (T1 i).level = u1 := fun _ => semPi_level (Nat.le_of_lt h1) (by omega) _ _ _
  have hs1 := denotes_app_of Bnd.huI (by omega : u1 ≤ 3) Bnd.TI Bnd.hTI T1 hT1 vst vIdx h.hI
    (fun i =>
      denotes_pi_of (Nat.le_of_lt h1) (by omega : u2 ≤ 3) (Bnd.TA i) (Bnd.hTA i) (T2 i) (hT2 i)
        ((h.shift1 ⟨Bnd.TI, i⟩).denAppA sA denVar0) fun a0 =>
      denotes_pi_of Bnd.huW (by omega : u3 ≤ 3) (Bnd.semChildrenFin (Bnd.trf i a0) (Bnd.tkf i a0))
        (iwChildrenFin_level Bnd.stage Bnd.huW Bnd.semIWType Bnd.semIWType_level _ _) (T3 i a0) (hT3 i a0)
        ((h.shift2 ⟨Bnd.TA i, a0⟩ ⟨Bnd.TI, i⟩).denChildrenFin sA denVar1 denVar0) fun cf0 =>
      denotes_pi_of Bnd.huW (by omega : u4 ≤ 3) (Bnd.semChildrenInf i a0 (Bnd.thi i a0))
        (iwChildrenInf_level Bnd.stage (Nat.le_max_right Bnd.uA Bnd.uB) Bnd.huW Bnd.TA Bnd.TB Bnd.hTB Bnd.tri Bnd.semIWType _ _ _)
        (T4 i a0 cf0) (hT4 i a0 cf0)
        ((h.shift3 ⟨_, cf0⟩ ⟨Bnd.TA i, a0⟩ ⟨Bnd.TI, i⟩).denChildrenInf sA sB denVar2 denVar1) fun ci0 =>
      denotes_arr_of (Nat.le_of_lt hw) (by omega : u5 ≤ 3)
        (Bnd.semIHFin hw Pfn hPfn (Bnd.trf i a0) (Bnd.tkf i a0) cf0)
        (iwIHFin_level Bnd.stage Bnd.huW Bnd.semIWType Bnd.semIWType_level hw Pfn hPfn _ _ _)
        (T5 i a0 cf0 ci0) (hT5 i a0 cf0 ci0)
        ((h.shift4 ⟨_, ci0⟩ ⟨_, cf0⟩ ⟨Bnd.TA i, a0⟩ ⟨Bnd.TI, i⟩).denIHFinAt hw (denotes_shift4.mp hP)
          ((h.shift4 _ _ _ _).denAppRFinFn sA denVar3 denVar2) ((h.shift4 _ _ _ _).denAppKFin sA denVar3 denVar2) denVar1)
        (denotes_arr_of (by omega : wInf ≤ 3) (Nat.le_of_lt hw)
          (Bnd.semIHInf hw Pfn i a0 (Bnd.thi i a0) ci0)
          (iwIHInf_level Bnd.stage h2 Bnd.huW Bnd.TA Bnd.TB Bnd.hTB Bnd.tri Bnd.semIWType Bnd.semIWType_level hw Pfn _ _ _ _)
          (Pfn i (Bnd.iwSup i a0 cf0 ci0)) (hPfn i _)
          ((h.shift4 _ _ _ _).denIHInf sA sB hw (denotes_shift4.mp hP) denVar3 denVar2 denVar0)
          ((h.shift4 _ _ _ _).denAppP hw (denotes_shift4.mp hP) denVar3 ((h.shift4 _ _ _ _).denIntro denVar3 denVar2 denVar1 denVar0))))
    hst hIdx
  have hs2 := denotes_app_of (Nat.le_of_lt h1) (by omega : u2 ≤ 3) (Bnd.TA vIdx) (Bnd.hTA vIdx) (T2 vIdx) (hT2 vIdx)
    _ va (h.denAppA sA hIdx)
    (fun a0 =>
      denotes_pi_of Bnd.huW (by omega : u3 ≤ 3) (Bnd.semChildrenFin (Bnd.trf vIdx a0) (Bnd.tkf vIdx a0))
        (iwChildrenFin_level Bnd.stage Bnd.huW Bnd.semIWType Bnd.semIWType_level _ _) (T3 vIdx a0) (hT3 vIdx a0)
        ((h.shift1 ⟨Bnd.TA vIdx, a0⟩).denChildrenFin sA (denotes_shift1.mp hIdx) denVar0) fun cf0 =>
      denotes_pi_of Bnd.huW (by omega : u4 ≤ 3) (Bnd.semChildrenInf vIdx a0 (Bnd.thi vIdx a0))
        (iwChildrenInf_level Bnd.stage (Nat.le_max_right Bnd.uA Bnd.uB) Bnd.huW Bnd.TA Bnd.TB Bnd.hTB Bnd.tri Bnd.semIWType _ _ _)
        (T4 vIdx a0 cf0) (hT4 vIdx a0 cf0)
        ((h.shift2 ⟨_, cf0⟩ ⟨Bnd.TA vIdx, a0⟩).denChildrenInf sA sB (denotes_shift2.mp hIdx) denVar1) fun ci0 =>
      denotes_arr_of (Nat.le_of_lt hw) (by omega : u5 ≤ 3)
        (Bnd.semIHFin hw Pfn hPfn (Bnd.trf vIdx a0) (Bnd.tkf vIdx a0) cf0)
        (iwIHFin_level Bnd.stage Bnd.huW Bnd.semIWType Bnd.semIWType_level hw Pfn hPfn _ _ _)
        (T5 vIdx a0 cf0 ci0) (hT5 vIdx a0 cf0 ci0)
        ((h.shift3 ⟨_, ci0⟩ ⟨_, cf0⟩ ⟨Bnd.TA vIdx, a0⟩).denIHFinAt hw (denotes_shift3.mp hP)
          ((h.shift3 _ _ _).denAppRFinFn sA (denotes_shift3.mp hIdx) denVar2)
          ((h.shift3 _ _ _).denAppKFin sA (denotes_shift3.mp hIdx) denVar2) denVar1)
        (denotes_arr_of (by omega : wInf ≤ 3) (Nat.le_of_lt hw)
          (Bnd.semIHInf hw Pfn vIdx a0 (Bnd.thi vIdx a0) ci0)
          (iwIHInf_level Bnd.stage h2 Bnd.huW Bnd.TA Bnd.TB Bnd.hTB Bnd.tri Bnd.semIWType Bnd.semIWType_level hw Pfn _ _ _ _)
          (Pfn vIdx (Bnd.iwSup vIdx a0 cf0 ci0)) (hPfn vIdx _)
          ((h.shift3 _ _ _).denIHInf sA sB hw (denotes_shift3.mp hP) (denotes_shift3.mp hIdx) denVar2 denVar0)
          ((h.shift3 _ _ _).denAppP hw (denotes_shift3.mp hP) (denotes_shift3.mp hIdx)
            ((h.shift3 _ _ _).denIntro (denotes_shift3.mp hIdx) denVar2 denVar1 denVar0))))
    hs1 ha
  have hs3 := denotes_app_of Bnd.huW (by omega : u3 ≤ 3)
    (Bnd.semChildrenFin (Bnd.trf vIdx va) (Bnd.tkf vIdx va))
    (iwChildrenFin_level Bnd.stage Bnd.huW Bnd.semIWType Bnd.semIWType_level _ _)
    (T3 vIdx va) (hT3 vIdx va) _ vcf (h.denChildrenFin sA hIdx ha)
    (fun cf0 =>
      denotes_pi_of Bnd.huW (by omega : u4 ≤ 3) (Bnd.semChildrenInf vIdx va (Bnd.thi vIdx va))
        (iwChildrenInf_level Bnd.stage (Nat.le_max_right Bnd.uA Bnd.uB) Bnd.huW Bnd.TA Bnd.TB Bnd.hTB Bnd.tri Bnd.semIWType _ _ _)
        (T4 vIdx va cf0) (hT4 vIdx va cf0)
        ((h.shift1 ⟨_, cf0⟩).denChildrenInf sA sB (denotes_shift1.mp hIdx) (denotes_shift1.mp ha)) fun ci0 =>
      denotes_arr_of (Nat.le_of_lt hw) (by omega : u5 ≤ 3)
        (Bnd.semIHFin hw Pfn hPfn (Bnd.trf vIdx va) (Bnd.tkf vIdx va) cf0)
        (iwIHFin_level Bnd.stage Bnd.huW Bnd.semIWType Bnd.semIWType_level hw Pfn hPfn _ _ _)
        (T5 vIdx va cf0 ci0) (hT5 vIdx va cf0 ci0)
        ((h.shift2 ⟨_, ci0⟩ ⟨_, cf0⟩).denIHFinAt hw (denotes_shift2.mp hP)
          ((h.shift2 _ _).denAppRFinFn sA (denotes_shift2.mp hIdx) (denotes_shift2.mp ha))
          ((h.shift2 _ _).denAppKFin sA (denotes_shift2.mp hIdx) (denotes_shift2.mp ha)) denVar1)
        (denotes_arr_of (by omega : wInf ≤ 3) (Nat.le_of_lt hw)
          (Bnd.semIHInf hw Pfn vIdx va (Bnd.thi vIdx va) ci0)
          (iwIHInf_level Bnd.stage h2 Bnd.huW Bnd.TA Bnd.TB Bnd.hTB Bnd.tri Bnd.semIWType Bnd.semIWType_level hw Pfn _ _ _ _)
          (Pfn vIdx (Bnd.iwSup vIdx va cf0 ci0)) (hPfn vIdx _)
          ((h.shift2 _ _).denIHInf sA sB hw (denotes_shift2.mp hP) (denotes_shift2.mp hIdx) (denotes_shift2.mp ha) denVar0)
          ((h.shift2 _ _).denAppP hw (denotes_shift2.mp hP) (denotes_shift2.mp hIdx)
            ((h.shift2 _ _).denIntro (denotes_shift2.mp hIdx) (denotes_shift2.mp ha) denVar1 denVar0))))
    hs2 hcf
  have hs4 := denotes_app_of Bnd.huW (by omega : u4 ≤ 3)
    (Bnd.semChildrenInf vIdx va (Bnd.thi vIdx va))
    (iwChildrenInf_level Bnd.stage (Nat.le_max_right Bnd.uA Bnd.uB) Bnd.huW Bnd.TA Bnd.TB Bnd.hTB Bnd.tri Bnd.semIWType _ _ _)
    (T4 vIdx va vcf) (hT4 vIdx va vcf) _ vci (h.denChildrenInf sA sB hIdx ha)
    (fun ci0 =>
      denotes_arr_of (Nat.le_of_lt hw) (by omega : u5 ≤ 3)
        (Bnd.semIHFin hw Pfn hPfn (Bnd.trf vIdx va) (Bnd.tkf vIdx va) vcf)
        (iwIHFin_level Bnd.stage Bnd.huW Bnd.semIWType Bnd.semIWType_level hw Pfn hPfn _ _ _)
        (T5 vIdx va vcf ci0) (hT5 vIdx va vcf ci0)
        ((h.shift1 ⟨_, ci0⟩).denIHFinAt hw (denotes_shift1.mp hP)
          ((h.shift1 _).denAppRFinFn sA (denotes_shift1.mp hIdx) (denotes_shift1.mp ha))
          ((h.shift1 _).denAppKFin sA (denotes_shift1.mp hIdx) (denotes_shift1.mp ha)) (denotes_shift1.mp hcf))
        (denotes_arr_of (by omega : wInf ≤ 3) (Nat.le_of_lt hw)
          (Bnd.semIHInf hw Pfn vIdx va (Bnd.thi vIdx va) ci0)
          (iwIHInf_level Bnd.stage h2 Bnd.huW Bnd.TA Bnd.TB Bnd.hTB Bnd.tri Bnd.semIWType Bnd.semIWType_level hw Pfn _ _ _ _)
          (Pfn vIdx (Bnd.iwSup vIdx va vcf ci0)) (hPfn vIdx _)
          ((h.shift1 _).denIHInf sA sB hw (denotes_shift1.mp hP) (denotes_shift1.mp hIdx) (denotes_shift1.mp ha) denVar0)
          ((h.shift1 _).denAppP hw (denotes_shift1.mp hP) (denotes_shift1.mp hIdx)
            ((h.shift1 _).denIntro (denotes_shift1.mp hIdx) (denotes_shift1.mp ha) (denotes_shift1.mp hcf) denVar0))))
    hs3 hci
  have hIhfTy := h.denIHFinAt hw hP (h.denAppRFinFn sA hIdx ha) (h.denAppKFin sA hIdx ha) hcf
  have hIhiTy := h.denIHInf sA sB hw hP hIdx ha hci
  have hResTy := h.denAppP hw hP hIdx (h.denIntro hIdx ha hcf hci)
  have hs5 := denotes_appArr_of (Nat.le_of_lt hw) (by omega : u5 ≤ 3)
    (Bnd.semIHFin hw Pfn hPfn (Bnd.trf vIdx va) (Bnd.tkf vIdx va) vcf)
    (iwIHFin_level Bnd.stage Bnd.huW Bnd.semIWType Bnd.semIWType_level hw Pfn hPfn _ _ _)
    (T5 vIdx va vcf vci) (hT5 vIdx va vcf vci) _ vihf hIhfTy
    (denotes_arr_of (by omega : wInf ≤ 3) (Nat.le_of_lt hw)
      (Bnd.semIHInf hw Pfn vIdx va (Bnd.thi vIdx va) vci)
      (iwIHInf_level Bnd.stage h2 Bnd.huW Bnd.TA Bnd.TB Bnd.hTB Bnd.tri Bnd.semIWType Bnd.semIWType_level hw Pfn _ _ _ _)
      (Pfn vIdx (Bnd.iwSup vIdx va vcf vci)) (hPfn vIdx _) hIhiTy hResTy)
    hs4 hihf
  have hs6 := denotes_appArr_of (by omega : wInf ≤ 3) (Nat.le_of_lt hw)
    (Bnd.semIHInf hw Pfn vIdx va (Bnd.thi vIdx va) vci)
    (iwIHInf_level Bnd.stage h2 Bnd.huW Bnd.TA Bnd.TB Bnd.hTB Bnd.tri Bnd.semIWType Bnd.semIWType_level hw Pfn _ _ _ _)
    (Pfn vIdx (Bnd.iwSup vIdx va vcf vci)) (hPfn vIdx _) _ vihi hIhiTy hResTy hs5 hihi
  rw [IWDesc.appStep, unpackIWStep]
  simpa only [← huW, ← huI, ← huA, ← huB, uW, wInf, u5, u4, u3, u2, u1] using hs6

end IWEnvOk

end Silicon2LTT.Model
