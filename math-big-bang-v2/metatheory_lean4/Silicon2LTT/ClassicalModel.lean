import Silicon2LTT.Soundness

/-!
# `Silicon2LTT.ClassicalModel`: Soundness & Relative Consistency of `LEM_Prop` & `LEM_hProp` in Module A

Proves that extending **`2LTT-SILICON-A` (Module A, `caps = 0`, no Univalence, with all 30
primitive silicon axioms `0x53`–`0x70`)** with classical excluded middle and double-negation
elimination axioms:

- **`LEM_Prop`** (`Π (A : Sort S u), A + ¬A` on strict/exo types at all syntactically typeable
  `Bool.rec`-sum levels `u ∈ {0, 1}`, i.e. `u < 2`),
- **`LEM_hProp`** (`Π (A : Sort F u), isHProp A → A + ¬A` on fibrant h-propositions at `u ∈ {0, 1}`),
- **Module-A Unrestricted `LEM`** (`Π (A : Sort F u), A + ¬A` on arbitrary fibrant types at `u ∈ {0, 1}`,
  sound specifically because Module A has `caps = 0` and NO Univalence),
- **Double-Negation Elimination (`DNE_Prop`, `DNE_hProp`)** at ALL quantifiable levels `u ∈ {0, 1, 2}`
  (`u < MAX_UNIV = 3`),

is **non-vacuously, semantically sound and relatively consistent**
(`Nonempty (CtxOk classicalAxCtx)` ∧ `¬ Nonempty (HasType classicalAxCtx t .Empty)`).

## Universe-Level Sharpness & Non-Vacuity Guarantee
Under `MAX_UNIV = 3`:
- `tmSum s u A B` encodes `A + B` via `Bool.rec` large elimination at universe `w = u + 1` with
  motive `λ _ : Bool, Sort s u : Bool → Sort s (u + 1)` living in `Sort s (u + 2)`. Because
  `HasType.boolRec` requires `w < MAX_UNIV = 3` (and `HasType.lam` requires `u + 2 ≤ 3`),
  `tmSum`-based `LEM` postulates are syntactically well-typed iff **`u < 2` (`u ∈ {0, 1}`)**.
  We prove both the positive typing/non-vacuity witnesses (`ctxOk_classicalAx`,
  `classicalAx_nonvacuous`, `classicalAx_var0_lemProp0`, `ctxOk_lemProp`, `ctxOk_lemHProp`)
  and the exact sharpness theorem (`not_ctxOk_lemProp2 : ¬ Nonempty (CtxOk [tmLemPropTy 2])`).
- `tmDneTy` and `tmDneHPropTy` do not use `Bool.rec` large elimination and are therefore
  syntactically well-typed at ALL quantifiable levels **`u < 3` (`u ∈ {0, 1, 2}`)**
  (`ctxOk_dneProp`, `ctxOk_dneHProp`).
- Semantically, `sem_lem_prop_sound` and `sem_lem_hprop_sound` hold at EVERY model level `u ≤ 3`.

## Constructive Separation Guarantee
This file is strictly separated from `Silicon2LTT.Soundness`:
- `Silicon2LTT.silicon_2ltt_a_consistent`, all 30 `Silicon.OP_AX_*` theorems, and all syntactic
  well-formedness / non-vacuity proofs (`ctxOk_classicalAx`, `classicalAx_nonvacuous`, etc.)
  depend ONLY on constructive Lean axioms (ZERO `Classical.choice`).
- `Silicon2LTT.Classical.*` semantic witnesses (`semLemVal`, `silicon_2ltt_a_classical_consistent`,
  etc.) transparently use `Classical.choice` (via `Classical.em` and `Classical.choice`).
- No incomplete proofs, no custom postulates, no `unsafe`/`partial`.

## Module A vs. Module B Note
In Module A (`caps = 0`), `IdF` has no Univalence axiom, so our set-theoretic semantic model
validates both `LEM_hProp` and unrestricted `LEM` on `Sort F u`. Under Phase-3B Module B
(`CAP_CUBICAL_I` + Univalence), unrestricted `LEM` on arbitrary fibrant types is incompatible
with Univalence, while `LEM_hProp` (for fibrant h-propositions) and `LEM_Prop` (in strict `Sort S u`)
are the standard classical axioms compatible with homotopy type theory.
-/

namespace Silicon2LTT.Classical

open Silicon2LTT
open Silicon2LTT.Silicon
open Silicon2LTT.Sem
open Silicon2LTT.Model
open Silicon2LTT.Soundness

/-! ## 1. Syntactic Encodings of `Not`, `Sum`, `IsHProp`, `LEM_Prop`, and `LEM_hProp` -/

/-- Syntactic negation `¬A := A → Empty` at universe level `u`. -/
def tmNot (u : Nat) (A : Tm) : Tm :=
  Tm.arr u 0 A .Empty

/-- Syntactic disjoint sum `A + B := Σ (b : Bool), Bool.rec (λ _. Sort s u) B A b`
    at stage `s` and universe level `u`. Syntactically well-typed under `MAX_UNIV = 3`
    iff `u < 2` (`u ∈ {0, 1}`), since `Bool.rec` large elimination at `w = u + 1` requires
    `w < MAX_UNIV = 3`. -/
def tmSum (s : Stage) (u : Nat) (A B : Tm) : Tm :=
  .Sigma 0 u .Bool (Tm.boolIte s (u + 1) (.Sort s u) (B.shift 1 0) (A.shift 1 0) (.Var 0))

/-- Syntactic fibrant h-proposition predicate: `isHProp A := Π (x y : A), IdF u A x y`. -/
def tmIsHProp (u : Nat) (A : Tm) : Tm :=
  .Pi u u A (.Pi u u (A.shift 1 0) (.IdF u (A.shift 2 0) (.Var 1) (.Var 0)))

/-- `LEM` postulate type at stage `s` and level `u < 2` (`u ∈ {0, 1}` under `MAX_UNIV = 3`):
    `Π (A : Sort s u), A + ¬A`.
    For `s = .S`, this is **`LEM_Prop`** (excluded middle in strict `Sort S u`).
    For `s = .F`, this is unrestricted fibrant `LEM` (sound in Module A, `caps = 0`, no Univalence). -/
def tmLemTy (s : Stage) (u : Nat) : Tm :=
  .Pi (u + 1) u (.Sort s u) (tmSum s u (.Var 0) (tmNot u (.Var 0)))

/-- **`LEM_Prop`** postulate type at strict universe level `u < 2` (`u ∈ {0, 1}`). -/
abbrev tmLemPropTy (u : Nat) : Tm := tmLemTy .S u

/-- **`LEM_hProp`** postulate type at fibrant universe level `u < 2` (`u ∈ {0, 1}`):
    `Π (A : Sort F u), isHProp A → A + ¬A`. -/
def tmLemHPropTy (u : Nat) : Tm :=
  .Pi (u + 1) u (.Sort .F u)
    (Tm.arr u u (tmIsHProp u (.Var 0)) (tmSum .F u (.Var 0) (tmNot u (.Var 0))))

/-- Double-negation elimination postulate type `Π (A : Sort s u), ¬¬A → A`. -/
def tmDneTy (s : Stage) (u : Nat) : Tm :=
  .Pi (u + 1) u (.Sort s u) (Tm.arr u u (tmNot u (tmNot u (.Var 0))) (.Var 0))

/-- **`DNE_hProp`** postulate type `Π (A : Sort F u), isHProp A → ¬¬A → A`. -/
def tmDneHPropTy (u : Nat) : Tm :=
  .Pi (u + 1) u (.Sort .F u)
    (Tm.arr u u (tmIsHProp u (.Var 0)) (Tm.arr u u (tmNot u (tmNot u (.Var 0))) (.Var 0)))

/-! ## 2. Semantic Constructors & Classical Witnesses (ALL Universe Levels `u ≤ 3`) -/

/-- Semantic negation `TA → semEmpty` (level `u` whenever `TA.level = u`). -/
def semNot (u : Nat) (TA : SemTy) (hA : TA.level = u) : SemTy :=
  semPi u 0 TA hA (fun _ => semEmpty)

theorem semNot_level {u : Nat} (hu : u ≤ 3) (TA : SemTy) (hA : TA.level = u) :
    (semNot u TA hA).level = u :=
  semPi_0_level hu hA (fun _ => semEmpty)

/-- Semantic disjoint sum `Σ b : Bool, if b then TA else TB` (level `u`, ALL `u ≤ 3`). -/
def semSum (u : Nat) (TA TB : SemTy) : SemTy :=
  semSigma 0 u semBool rfl (fun b => if b.down then TA else TB)

theorem semSum_level {u : Nat} (hu : u ≤ 3) (TA TB : SemTy) :
    (semSum u TA TB).level = u := by
  have h := semSigma_level (Nat.zero_le 3) hu semBool rfl (fun b => if b.down then TA else TB)
  rwa [Nat.zero_max] at h

/-- Semantic h-proposition predicate `Π x y : TA, semEq u TA x y` (level `u`, ALL `u ≤ 3`). -/
def semIsHProp (u : Nat) (TA : SemTy) (hA : TA.level = u) : SemTy :=
  semPi u u TA hA (fun x => semPi u u TA hA (fun y => semEq u TA x y))

theorem semIsHProp_level {u : Nat} (hu : u ≤ 3) (TA : SemTy) (hA : TA.level = u) :
    (semIsHProp u TA hA).level = u :=
  semPi_same_level hu hA _

/-- Semantic left injection `inl : TA → TA + TB`. -/
def semInl {u : Nat} (hu : u ≤ 3) (TA TB : SemTy) (hA : TA.level = u) (hB : TB.level = u)
    (a : TA.Dom) : (semSum u TA TB).Dom :=
  packSigma (Nat.zero_le 3) hu semBool rfl (fun b => if b.down then TA else TB)
    (fun b => by cases b.down <;> assumption) (ULift.up true) a

/-- Semantic right injection `inr : TB → TA + TB`. -/
def semInr {u : Nat} (hu : u ≤ 3) (TA TB : SemTy) (hA : TA.level = u) (hB : TB.level = u)
    (b : TB.Dom) : (semSum u TA TB).Dom :=
  packSigma (Nat.zero_le 3) hu semBool rfl (fun b => if b.down then TA else TB)
    (fun b => by cases b.down <;> assumption) (ULift.up false) b

/-- **Classical Semantic Witness of `LEM` at ALL universe levels `u ≤ 3`:**
    Uses `Classical.em (Nonempty TA.Dom)` and `Classical.choice` to produce either
    `inl a` or `inr (λ x => ⊥)`. -/
noncomputable def semLemVal {u : Nat} (hu : u ≤ 3) (TA : SemTy) (hA : TA.level = u) :
    (semSum u TA (semNot u TA hA)).Dom :=
  let hNot : (semNot u TA hA).level = u := semNot_level hu TA hA
  open _root_.Classical in
  if h : Nonempty TA.Dom then
    semInl hu TA (semNot u TA hA) hA hNot (Classical.choice h)
  else
    semInr hu TA (semNot u TA hA) hA hNot
      (packPi hu (Nat.zero_le 4) TA hA (fun _ => semEmpty) (fun _ => rfl)
        (fun x => False.elim (h ⟨x⟩)))

/-- **Classical Semantic Witness of `LEM_Prop` (`Π A : Sort u, A + ¬A`) for ALL `u < 3`:** -/
noncomputable def semLemAxVal {u : Nat} (hu : u < 3) :
    (semPi (u + 1) u (semSort u) (semSort_level (Nat.le_of_lt hu))
      (fun vA => semSum u (decodeTy u vA) (semNot u (decodeTy u vA) (decodeTy_level (Nat.le_of_lt hu) vA)))).Dom :=
  packPi (by omega : u + 1 ≤ 3) (by omega : u ≤ 4) (semSort u) (semSort_level (Nat.le_of_lt hu))
    (fun vA => semSum u (decodeTy u vA) (semNot u (decodeTy u vA) (decodeTy_level (Nat.le_of_lt hu) vA)))
    (fun vA => semSum_level (Nat.le_of_lt hu) _ _)
    (fun vA => semLemVal (Nat.le_of_lt hu) (decodeTy u vA) (decodeTy_level (Nat.le_of_lt hu) vA))

/-- **Classical Semantic Witness of `LEM_hProp` (`Π A : Sort F u, isHProp A → A + ¬A`) for ALL `u < 3`:** -/
noncomputable def semLemHPropAxVal {u : Nat} (hu : u < 3) :
    (semPi (u + 1) u (semSort u) (semSort_level (Nat.le_of_lt hu))
      (fun vA =>
        semPi u u (semIsHProp u (decodeTy u vA) (decodeTy_level (Nat.le_of_lt hu) vA))
          (semIsHProp_level (Nat.le_of_lt hu) _ _)
          (fun _ => semSum u (decodeTy u vA) (semNot u (decodeTy u vA) (decodeTy_level (Nat.le_of_lt hu) vA))))).Dom :=
  let hu3 : u ≤ 3 := Nat.le_of_lt hu
  packPi (by omega : u + 1 ≤ 3) (by omega : u ≤ 4) (semSort u) (semSort_level hu3) _
    (fun vA => semPi_same_level hu3 (semIsHProp_level hu3 (decodeTy u vA) (decodeTy_level hu3 vA)) _)
    (fun vA =>
      packPi hu3 (by omega : u ≤ 4) (semIsHProp u (decodeTy u vA) (decodeTy_level hu3 vA))
        (semIsHProp_level hu3 _ _)
        (fun _ => semSum u (decodeTy u vA) (semNot u (decodeTy u vA) (decodeTy_level hu3 vA)))
        (fun _ => semSum_level hu3 _ _)
        (fun _ => semLemVal hu3 (decodeTy u vA) (decodeTy_level hu3 vA)))

/-- **Classical Semantic Witness of `DNE` (`¬¬A → A`) at ALL universe levels `u ≤ 3`:** -/
noncomputable def semDneVal {u : Nat} (hu : u ≤ 3) (TA : SemTy) (hA : TA.level = u) :
    (semPi u u (semNot u (semNot u TA hA) (semNot_level hu TA hA))
      (semNot_level hu _ (semNot_level hu TA hA)) (fun _ => TA)).Dom :=
  packPi hu (by omega : u ≤ 4)
    (semNot u (semNot u TA hA) (semNot_level hu TA hA))
    (semNot_level hu _ (semNot_level hu TA hA))
    (fun _ => TA) (fun _ => hA)
    (fun hnn =>
      open _root_.Classical in
      if h : Nonempty TA.Dom then
        Classical.choice h
      else
        let hnot : (semNot u TA hA).Dom :=
          packPi hu (Nat.zero_le 4) TA hA (fun _ => semEmpty) (fun _ => rfl)
            (fun x => False.elim (h ⟨x⟩))
        PEmpty.elim (unpackPi hu (Nat.zero_le 4) (semNot u TA hA) (semNot_level hu TA hA)
          (fun _ => semEmpty) (fun _ => rfl) hnn hnot).down)

/-- **Classical Semantic Witness of `DNE` Axiom (`Π A : Sort s u, ¬¬A → A`) for ALL `u < 3`:** -/
noncomputable def semDneAxVal {u : Nat} (hu : u < 3) :
    (semPi (u + 1) u (semSort u) (semSort_level (Nat.le_of_lt hu))
      (fun vA =>
        semPi u u
          (semNot u (semNot u (decodeTy u vA) (decodeTy_level (Nat.le_of_lt hu) vA))
            (semNot_level (Nat.le_of_lt hu) _ _))
          (semNot_level (Nat.le_of_lt hu) _ _)
          (fun _ => decodeTy u vA))).Dom :=
  let hu3 : u ≤ 3 := Nat.le_of_lt hu
  packPi (by omega : u + 1 ≤ 3) (by omega : u ≤ 4) (semSort u) (semSort_level hu3) _
    (fun vA => semPi_same_level hu3 (semNot_level hu3 _ _) _)
    (fun vA => semDneVal hu3 (decodeTy u vA) (decodeTy_level hu3 vA))

/-- **Classical Semantic Witness of `DNE_hProp` Axiom for ALL `u < 3`:** -/
noncomputable def semDneHPropAxVal {u : Nat} (hu : u < 3) :
    (semPi (u + 1) u (semSort u) (semSort_level (Nat.le_of_lt hu))
      (fun vA =>
        semPi u u (semIsHProp u (decodeTy u vA) (decodeTy_level (Nat.le_of_lt hu) vA))
          (semIsHProp_level (Nat.le_of_lt hu) _ _)
          (fun _ =>
            semPi u u
              (semNot u (semNot u (decodeTy u vA) (decodeTy_level (Nat.le_of_lt hu) vA))
                (semNot_level (Nat.le_of_lt hu) _ _))
              (semNot_level (Nat.le_of_lt hu) _ _)
              (fun _ => decodeTy u vA)))).Dom :=
  let hu3 : u ≤ 3 := Nat.le_of_lt hu
  packPi (by omega : u + 1 ≤ 3) (by omega : u ≤ 4) (semSort u) (semSort_level hu3) _
    (fun vA => semPi_same_level hu3 (semIsHProp_level hu3 _ _) _)
    (fun vA =>
      packPi hu3 (by omega : u ≤ 4)
        (semIsHProp u (decodeTy u vA) (decodeTy_level hu3 vA))
        (semIsHProp_level hu3 _ _) _
        (fun _ => semPi_same_level hu3 (semNot_level hu3 _ _) _)
        (fun _ => semDneVal hu3 (decodeTy u vA) (decodeTy_level hu3 vA)))

/-- Standalone semantic soundness of `LEM_Prop` at EVERY universe level `u ≤ 3` (including `u = 3`). -/
theorem sem_lem_prop_sound {u : Nat} (hu : u ≤ 3) (TA : SemTy) (hA : TA.level = u) :
    Nonempty (semSum u TA (semNot u TA hA)).Dom :=
  ⟨semLemVal hu TA hA⟩

/-- Standalone semantic soundness of `LEM_hProp` at EVERY universe level `u ≤ 3` (including `u = 3`). -/
theorem sem_lem_hprop_sound {u : Nat} (hu : u ≤ 3) (TA : SemTy) (hA : TA.level = u) :
    Nonempty (semPi u u (semIsHProp u TA hA) (semIsHProp_level hu TA hA)
      (fun _ => semSum u TA (semNot u TA hA))).Dom :=
  ⟨packPi hu (by omega : u ≤ 4) (semIsHProp u TA hA) (semIsHProp_level hu TA hA)
    (fun _ => semSum u TA (semNot u TA hA)) (fun _ => semSum_level hu _ _)
    (fun _ => semLemVal hu TA hA)⟩

/-! ## 3. Exact Syntactic Denotation Lemmas for `tmNot`, `tmSum`, `tmIsHProp`, `tmLemTy`, `tmLemHPropTy` -/

theorem denotes_tmNot {ρ : Env} {u : Nat} (hu : u ≤ 3) {A : Tm} {TA : SemTy} (hA : TA.level = u)
    (hDenA : Denotes ρ A ⟨semSort u, encodeTy u hu TA hA⟩) :
    Denotes ρ (tmNot u A) ⟨semSort u, encodeTy u hu (semNot u TA hA) (semNot_level hu TA hA)⟩ :=
  (dyn_encodeTy_eq (Nat.max_zero u)) ▸
    denotes_arr_of hu (Nat.zero_le 3) TA hA semEmpty rfl hDenA denEmpty

theorem denotes_tmSum {ρ : Env} {s : Stage} {u : Nat} (hu : u < 3) {A B : Tm}
    {TA TB : SemTy} (hA : TA.level = u) (hB : TB.level = u)
    (hDenA : Denotes ρ A ⟨semSort u, encodeTy u (Nat.le_of_lt hu) TA hA⟩)
    (hDenB : Denotes ρ B ⟨semSort u, encodeTy u (Nat.le_of_lt hu) TB hB⟩) :
    Denotes ρ (tmSum s u A B)
      ⟨semSort u, encodeTy u (Nat.le_of_lt hu) (semSum u TA TB) (semSum_level (Nat.le_of_lt hu) TA TB)⟩ := by
  have hu3 : u ≤ 3 := Nat.le_of_lt hu
  have h1 : Denotes ρ (tmSum s u A B)
      ⟨semSort (max 0 u), encodeTy (max 0 u) (by omega) (semSum u TA TB)
        (semSigma_level (Nat.zero_le 3) hu3 semBool rfl _)⟩ := by
    refine ⟨Nat.zero_le 3, hu3, ULift.up Bool, fun b => if b.down then TA else TB, denBool, ?_, rfl⟩
    intro ⟨b⟩
    have hIte := denotes_boolIte (s := s) (w := u + 1) (by omega : u + 1 ≤ 3)
      (T := semSort u) (semSort_level hu3)
      (vbf := encodeTy u hu3 TB hB) (vbt := encodeTy u hu3 TA hA) (vb := b)
      (denSort s hu) (denotes_shift1.mp hDenB) (denotes_shift1.mp hDenA) denVar0
    refine ⟨if b then encodeTy u hu3 TA hA else encodeTy u hu3 TB hB, hIte, ?_⟩
    cases b
    · exact (decodeTy_encodeTy hu3 TB hB).symm
    · exact (decodeTy_encodeTy hu3 TA hA).symm
  exact (dyn_encodeTy_eq (Nat.zero_max u)) ▸ h1

theorem denotes_tmIsHProp {ρ : Env} {u : Nat} (hu : u ≤ 3) {A : Tm}
    {vA : (semSort u).Dom} (hA : Denotes ρ A ⟨semSort u, vA⟩) :
    Denotes ρ (tmIsHProp u A)
      ⟨semSort u, encodeTy u hu (semIsHProp u (decodeTy u vA) (decodeTy_level hu vA))
        (semIsHProp_level hu _ _)⟩ := by
  let TA := decodeTy u vA
  have hTA : TA.level = u := decodeTy_level hu vA
  have hA' : Denotes ρ A ⟨semSort u, encodeTy u hu TA hTA⟩ := by rwa [encodeTy_decodeTy hu vA]
  have h1 := denotes_pi_of hu hu TA hTA
    (fun x => semPi u u TA hTA (fun y => semEq u TA x y))
    (fun _ => semPi_same_level hu hTA _) hA' fun x => by
      have h2 := denotes_pi_of hu hu TA hTA
        (fun y => semEq u TA x y) (fun y => semEq_level hu TA x y)
        (denotes_shift1.mp hA') fun y => by
          have hId : Denotes (⟨TA, y⟩ :: ⟨TA, x⟩ :: ρ) (.IdF u (A.shift 2 0) (.Var 1) (.Var 0))
              ⟨semSort u, encodeTy u hu (semEq u TA x y) (semEq_level hu TA x y)⟩ :=
            ⟨hu, vA, x, y, denotes_shift2.mp hA, denVar1, denVar0, rfl⟩
          exact hId
      exact (dyn_encodeTy_eq (Nat.max_self u)) ▸ h2
  exact (dyn_encodeTy_eq (Nat.max_self u)) ▸ h1

theorem tyInterp_tmLemTy {ρ : Env} (s : Stage) {u : Nat} (hu : u < 3) :
    TyInterp ρ (tmLemTy s u)
      (semPi (u + 1) u (semSort u) (semSort_level (Nat.le_of_lt hu))
        (fun vA => semSum u (decodeTy u vA) (semNot u (decodeTy u vA) (decodeTy_level (Nat.le_of_lt hu) vA)))) := by
  have hu3 : u ≤ 3 := Nat.le_of_lt hu
  have hPi := denotes_pi_of (ρ := ρ) (by omega : u + 1 ≤ 3) hu3
    (semSort u) (semSort_level hu3)
    (fun vA => semSum u (decodeTy u vA) (semNot u (decodeTy u vA) (decodeTy_level hu3 vA)))
    (fun vA => semSum_level hu3 _ _)
    (denSort s hu) fun vA => by
      have hVar : Denotes (⟨semSort u, vA⟩ :: ρ) (.Var 0)
          ⟨semSort u, encodeTy u hu3 (decodeTy u vA) (decodeTy_level hu3 vA)⟩ := by
        rw [encodeTy_decodeTy hu3 vA]; exact denVar0
      exact denotes_tmSum (s := s) hu (decodeTy_level hu3 vA) (semNot_level hu3 _ _)
        hVar (denotes_tmNot hu3 (decodeTy_level hu3 vA) hVar)
  exact tyInterp_of_encode (by omega : max (u + 1) u ≤ 3) hPi

theorem tyInterp_tmLemHPropTy {ρ : Env} {u : Nat} (hu : u < 3) :
    TyInterp ρ (tmLemHPropTy u)
      (semPi (u + 1) u (semSort u) (semSort_level (Nat.le_of_lt hu))
        (fun vA =>
          semPi u u (semIsHProp u (decodeTy u vA) (decodeTy_level (Nat.le_of_lt hu) vA))
            (semIsHProp_level (Nat.le_of_lt hu) _ _)
            (fun _ => semSum u (decodeTy u vA) (semNot u (decodeTy u vA) (decodeTy_level (Nat.le_of_lt hu) vA))))) := by
  have hu3 : u ≤ 3 := Nat.le_of_lt hu
  have hPi := denotes_pi_of (ρ := ρ) (by omega : u + 1 ≤ 3) hu3
    (semSort u) (semSort_level hu3) _
    (fun vA => semPi_same_level hu3 (semIsHProp_level hu3 _ _) _)
    (denSort .F hu) fun vA => by
      have hVar : Denotes (⟨semSort u, vA⟩ :: ρ) (.Var 0)
          ⟨semSort u, encodeTy u hu3 (decodeTy u vA) (decodeTy_level hu3 vA)⟩ := by
        rw [encodeTy_decodeTy hu3 vA]; exact denVar0
      exact (dyn_encodeTy_eq (Nat.max_self u)) ▸
        denotes_arr_of hu3 hu3
          (semIsHProp u (decodeTy u vA) (decodeTy_level hu3 vA))
          (semIsHProp_level hu3 _ _)
          (semSum u (decodeTy u vA) (semNot u (decodeTy u vA) (decodeTy_level hu3 vA)))
          (semSum_level hu3 _ _)
          (denotes_tmIsHProp hu3 denVar0)
          (denotes_tmSum (s := .F) hu (decodeTy_level hu3 vA) (semNot_level hu3 _ _)
            hVar (denotes_tmNot hu3 (decodeTy_level hu3 vA) hVar))
  exact tyInterp_of_encode (by omega : max (u + 1) u ≤ 3) hPi

theorem tyInterp_tmDneTy {ρ : Env} (s : Stage) {u : Nat} (hu : u < 3) :
    TyInterp ρ (tmDneTy s u)
      (semPi (u + 1) u (semSort u) (semSort_level (Nat.le_of_lt hu))
        (fun vA =>
          semPi u u
            (semNot u (semNot u (decodeTy u vA) (decodeTy_level (Nat.le_of_lt hu) vA))
              (semNot_level (Nat.le_of_lt hu) _ _))
            (semNot_level (Nat.le_of_lt hu) _ _)
            (fun _ => decodeTy u vA))) := by
  have hu3 : u ≤ 3 := Nat.le_of_lt hu
  have hPi := denotes_pi_of (ρ := ρ) (by omega : u + 1 ≤ 3) hu3
    (semSort u) (semSort_level hu3) _
    (fun vA => semPi_same_level hu3 (semNot_level hu3 _ _) _)
    (denSort s hu) fun vA => by
      have hVar : Denotes (⟨semSort u, vA⟩ :: ρ) (.Var 0)
          ⟨semSort u, encodeTy u hu3 (decodeTy u vA) (decodeTy_level hu3 vA)⟩ := by
        rw [encodeTy_decodeTy hu3 vA]; exact denVar0
      exact (dyn_encodeTy_eq (Nat.max_self u)) ▸
        denotes_arr_of hu3 hu3 _ (semNot_level hu3 _ _) (decodeTy u vA) (decodeTy_level hu3 vA)
          (denotes_tmNot hu3 (semNot_level hu3 _ _) (denotes_tmNot hu3 (decodeTy_level hu3 vA) hVar))
          hVar
  exact tyInterp_of_encode (by omega : max (u + 1) u ≤ 3) hPi

theorem tyInterp_tmDneHPropTy {ρ : Env} {u : Nat} (hu : u < 3) :
    TyInterp ρ (tmDneHPropTy u)
      (semPi (u + 1) u (semSort u) (semSort_level (Nat.le_of_lt hu))
        (fun vA =>
          semPi u u (semIsHProp u (decodeTy u vA) (decodeTy_level (Nat.le_of_lt hu) vA))
            (semIsHProp_level (Nat.le_of_lt hu) _ _)
            (fun _ =>
              semPi u u
                (semNot u (semNot u (decodeTy u vA) (decodeTy_level (Nat.le_of_lt hu) vA))
                  (semNot_level (Nat.le_of_lt hu) _ _))
                (semNot_level (Nat.le_of_lt hu) _ _)
                (fun _ => decodeTy u vA)))) := by
  have hu3 : u ≤ 3 := Nat.le_of_lt hu
  have hPi := denotes_pi_of (ρ := ρ) (by omega : u + 1 ≤ 3) hu3
    (semSort u) (semSort_level hu3) _
    (fun vA => semPi_same_level hu3 (semIsHProp_level hu3 _ _) _)
    (denSort .F hu) fun vA => by
      have hVar : Denotes (⟨semSort u, vA⟩ :: ρ) (.Var 0)
          ⟨semSort u, encodeTy u hu3 (decodeTy u vA) (decodeTy_level hu3 vA)⟩ := by
        rw [encodeTy_decodeTy hu3 vA]; exact denVar0
      have hDne := (dyn_encodeTy_eq (Nat.max_self u)) ▸
        denotes_arr_of hu3 hu3 _ (semNot_level hu3 _ _) (decodeTy u vA) (decodeTy_level hu3 vA)
          (denotes_tmNot hu3 (semNot_level hu3 _ _) (denotes_tmNot hu3 (decodeTy_level hu3 vA) hVar))
          hVar
      exact (dyn_encodeTy_eq (Nat.max_self u)) ▸
        denotes_arr_of hu3 hu3 _ (semIsHProp_level hu3 _ _) _ (semPi_same_level hu3 (semNot_level hu3 _ _) _)
          (denotes_tmIsHProp hu3 denVar0) hDne
  exact tyInterp_of_encode (by omega : max (u + 1) u ≤ 3) hPi

/-! ## 4. Constructive Syntactic Typing & Non-Vacuity Witnesses (`CtxOk`, ZERO `Classical.choice`) -/

private theorem stage_join_F_right (s : Stage) : Stage.join s .F = s := by
  cases s <;> rfl

private theorem stage_join_F_left (s : Stage) : Stage.join .F s = s := by
  cases s <;> rfl

private theorem stage_join_self (s : Stage) : Stage.join s s = s := by
  cases s <;> rfl

/-- Constructive syntactic typing of `tmNot u A := A → Empty` in any well-formed context. -/
def hasType_tmNot {Γ : Ctx} {s : Stage} {u : Nat} {A : Tm}
    (hΓ : CtxOk Γ) (hu : u ≤ MAX_UNIV) (hA : HasType Γ A (.Sort s u)) :
    HasType Γ (tmNot u A) (.Sort s u) := by
  have hpi : HasType Γ (.Pi u 0 A (Tm.Empty.shift 1 0)) (.Sort (Stage.join s .F) (max u 0)) :=
    HasType.pi hu (by decide : 0 ≤ MAX_UNIV) hA (HasType.empty (CtxOk.cons hΓ hu hA))
  rw [stage_join_F_right, Nat.max_zero] at hpi
  exact hpi

/-- Constructive syntactic typing of `tmSum s u A B` for `u < 2` (`u + 1 < MAX_UNIV = 3`),
    using `HasType.boolRec` and `Conv.betaApp` to discharge the constant `Bool.rec` motive. -/
def hasType_tmSum {Γ : Ctx} {s : Stage} {u : Nat} {A B : Tm}
    (hΓ : CtxOk Γ) (hu : u < 2)
    (hA1 : HasType (.Bool :: Γ) (A.shift 1 0) (.Sort s u))
    (hB1 : HasType (.Bool :: Γ) (B.shift 1 0) (.Sort s u)) :
    HasType Γ (tmSum s u A B) (.Sort s u) := by
  have hu3 : u ≤ MAX_UNIV := by unfold MAX_UNIV; omega
  have hu1lt : u + 1 < MAX_UNIV := by unfold MAX_UNIV; omega
  have hu1le : u + 1 ≤ MAX_UNIV := by unfold MAX_UNIV; omega
  have hu2le : u + 2 ≤ MAX_UNIV := by unfold MAX_UNIV; omega
  have hBool : HasType Γ .Bool (.Sort .F 0) := HasType.bool hΓ
  have hΓ1 : CtxOk (.Bool :: Γ) := CtxOk.cons hΓ (by decide : 0 ≤ MAX_UNIV) hBool
  have hBool1 : HasType (.Bool :: Γ) .Bool (.Sort .F 0) := HasType.bool hΓ1
  have hΓ2 : CtxOk (.Bool :: .Bool :: Γ) := CtxOk.cons hΓ1 (by decide : 0 ≤ MAX_UNIV) hBool1
  have hSortU2 : HasType (.Bool :: .Bool :: Γ) (.Sort s u) (.Sort s (u + 1)) :=
    HasType.sort hΓ2 (by unfold MAX_UNIV; omega)
  have hSortU1_2 : HasType (.Bool :: .Bool :: Γ) (.Sort s (u + 1)) (.Sort s (u + 2)) :=
    HasType.sort hΓ2 hu1lt
  let P : Tm := .Lam 0 (u + 2) .Bool (.Sort s (u + 1)) ((Tm.Sort s u).shift 1 0)
  have hP : HasType (.Bool :: Γ) P (Tm.arr 0 (u + 2) .Bool (.Sort s (u + 1))) :=
    HasType.lam (by decide : 0 ≤ MAX_UNIV) hu2le hBool1 hSortU1_2 hSortU2
  have hAppTy : ∀ {b : Tm}, HasType (.Bool :: Γ) b .Bool →
      HasType (.Bool :: Γ) (Tm.appArr 0 (u + 2) .Bool (.Sort s (u + 1)) P b) (.Sort s (u + 1)) :=
    fun hb => HasType.app (by decide : 0 ≤ MAX_UNIV) hu2le hBool1 hSortU1_2 hP hb
  have hBeta : ∀ {b : Tm}, HasType (.Bool :: Γ) b .Bool →
      Conv (.Bool :: Γ) (.Sort s (u + 1))
        (Tm.appArr 0 (u + 2) .Bool (.Sort s (u + 1)) P b) (.Sort s u) :=
    fun hb => Conv.betaApp (by decide : 0 ≤ MAX_UNIV) hu2le hBool1 hSortU1_2 hSortU2 hb
  have hB1' : HasType (.Bool :: Γ) (B.shift 1 0) (Tm.appArr 0 (u + 2) .Bool (.Sort s (u + 1)) P .BFalse) :=
    HasType.conv hu1le hB1 (hAppTy (HasType.bfalse hΓ1)) (Conv.symm (hBeta (HasType.bfalse hΓ1)))
  have hA1' : HasType (.Bool :: Γ) (A.shift 1 0) (Tm.appArr 0 (u + 2) .Bool (.Sort s (u + 1)) P .BTrue) :=
    HasType.conv hu1le hA1 (hAppTy (HasType.btrue hΓ1)) (Conv.symm (hBeta (HasType.btrue hΓ1)))
  have hVar0 : HasType (.Bool :: Γ) (.Var 0) .Bool :=
    HasType.var hΓ1 (CtxGet.zero .Bool Γ)
  have hRec : HasType (.Bool :: Γ) (Tm.boolIte s (u + 1) (.Sort s u) (B.shift 1 0) (A.shift 1 0) (.Var 0))
      (Tm.appArr 0 (u + 2) .Bool (.Sort s (u + 1)) P (.Var 0)) :=
    HasType.boolRec hu1lt hP hB1' hA1' hVar0
  have hBody : HasType (.Bool :: Γ) (Tm.boolIte s (u + 1) (.Sort s u) (B.shift 1 0) (A.shift 1 0) (.Var 0))
      (.Sort s u) :=
    HasType.conv hu1le hRec (HasType.sort hΓ1 (by unfold MAX_UNIV; omega)) (hBeta hVar0)
  have hSig : HasType Γ (tmSum s u A B) (.Sort (Stage.join .F s) (max 0 u)) :=
    HasType.sigma (by decide : 0 ≤ MAX_UNIV) hu3 hBool hBody
  rw [stage_join_F_left, Nat.zero_max] at hSig
  exact hSig

/-- Constructive syntactic typing of `tmIsHProp u (.Var 0)` in `(.Sort .F u) :: Γ` for all `u ≤ MAX_UNIV`. -/
def hasType_tmIsHProp_var0 {Γ : Ctx} {u : Nat}
    (hΓA : CtxOk (.Sort .F u :: Γ)) (hu : u ≤ MAX_UNIV) :
    HasType (.Sort .F u :: Γ) (tmIsHProp u (.Var 0)) (.Sort .F u) := by
  have hV0 : HasType (.Sort .F u :: Γ) (.Var 0) (.Sort .F u) :=
    HasType.var hΓA (CtxGet.zero (.Sort .F u) Γ)
  have hΓ1 : CtxOk (.Var 0 :: .Sort .F u :: Γ) := CtxOk.cons hΓA hu hV0
  have hV1 : HasType (.Var 0 :: .Sort .F u :: Γ) (.Var 1) (.Sort .F u) :=
    HasType.var hΓ1 (CtxGet.succ (.Var 0) (.Sort .F u) (.Sort .F u :: Γ) 0 (CtxGet.zero (.Sort .F u) Γ))
  have hΓ2 : CtxOk (.Var 1 :: .Var 0 :: .Sort .F u :: Γ) := CtxOk.cons hΓ1 hu hV1
  have hV2 : HasType (.Var 1 :: .Var 0 :: .Sort .F u :: Γ) (.Var 2) (.Sort .F u) :=
    HasType.var hΓ2 (CtxGet.succ _ _ _ 1 (CtxGet.succ _ _ _ 0 (CtxGet.zero (.Sort .F u) Γ)))
  have hX : HasType (.Var 1 :: .Var 0 :: .Sort .F u :: Γ) (.Var 1) (.Var 2) :=
    HasType.var hΓ2 (CtxGet.succ (.Var 1) (.Var 1) (.Var 0 :: .Sort .F u :: Γ) 0 (CtxGet.zero (.Var 0) _))
  have hY : HasType (.Var 1 :: .Var 0 :: .Sort .F u :: Γ) (.Var 0) (.Var 2) :=
    HasType.var hΓ2 (CtxGet.zero (.Var 1) _)
  have hId : HasType (.Var 1 :: .Var 0 :: .Sort .F u :: Γ) (.IdF u (.Var 2) (.Var 1) (.Var 0)) (.Sort .F u) :=
    HasType.idf hu hV2 hX hY
  have hInner : HasType (.Var 0 :: .Sort .F u :: Γ)
      (.Pi u u (.Var 1) (.IdF u (.Var 2) (.Var 1) (.Var 0))) (.Sort (Stage.join .F .F) (max u u)) :=
    HasType.pi hu hu hV1 hId
  rw [stage_join_self, Nat.max_self] at hInner
  have hOuter : HasType (.Sort .F u :: Γ) (tmIsHProp u (.Var 0)) (.Sort (Stage.join .F .F) (max u u)) :=
    HasType.pi hu hu hV0 hInner
  rw [stage_join_self, Nat.max_self] at hOuter
  exact hOuter

/-- Constructive syntactic typing of `tmLemTy s u` in any well-formed context for `u < 2`. -/
def hasType_tmLemTy {Γ : Ctx} (hΓ : CtxOk Γ) (s : Stage) {u : Nat} (hu : u < 2) :
    HasType Γ (tmLemTy s u) (.Sort s (u + 1)) := by
  have hu3 : u ≤ MAX_UNIV := by unfold MAX_UNIV; omega
  have hu1le : u + 1 ≤ MAX_UNIV := by unfold MAX_UNIV; omega
  have hSort : HasType Γ (.Sort s u) (.Sort s (u + 1)) :=
    HasType.sort hΓ (by unfold MAX_UNIV; omega)
  have hΓA : CtxOk (.Sort s u :: Γ) := CtxOk.cons hΓ hu1le hSort
  have hΓB : CtxOk (.Bool :: .Sort s u :: Γ) :=
    CtxOk.cons hΓA (by decide : 0 ≤ MAX_UNIV) (HasType.bool hΓA)
  have hV1 : HasType (.Bool :: .Sort s u :: Γ) (.Var 1) (.Sort s u) :=
    HasType.var hΓB (CtxGet.succ .Bool (.Sort s u) (.Sort s u :: Γ) 0 (CtxGet.zero (.Sort s u) Γ))
  have hNotV1 : HasType (.Bool :: .Sort s u :: Γ) (tmNot u (.Var 1)) (.Sort s u) :=
    hasType_tmNot hΓB hu3 hV1
  have hSum : HasType (.Sort s u :: Γ) (tmSum s u (.Var 0) (tmNot u (.Var 0))) (.Sort s u) :=
    hasType_tmSum hΓA hu hV1 hNotV1
  have hPi : HasType Γ (tmLemTy s u) (.Sort (Stage.join s s) (max (u + 1) u)) :=
    HasType.pi hu1le hu3 hSort hSum
  have hmax : max (u + 1) u = u + 1 := by omega
  rw [stage_join_self, hmax] at hPi
  exact hPi

/-- Constructive syntactic typing of `tmLemHPropTy u` in any well-formed context for `u < 2`. -/
def hasType_tmLemHPropTy {Γ : Ctx} (hΓ : CtxOk Γ) {u : Nat} (hu : u < 2) :
    HasType Γ (tmLemHPropTy u) (.Sort .F (u + 1)) := by
  have hu3 : u ≤ MAX_UNIV := by unfold MAX_UNIV; omega
  have hu1le : u + 1 ≤ MAX_UNIV := by unfold MAX_UNIV; omega
  have hSort : HasType Γ (.Sort .F u) (.Sort .F (u + 1)) :=
    HasType.sort hΓ (by unfold MAX_UNIV; omega)
  have hΓA : CtxOk (.Sort .F u :: Γ) := CtxOk.cons hΓ hu1le hSort
  have hHP : HasType (.Sort .F u :: Γ) (tmIsHProp u (.Var 0)) (.Sort .F u) :=
    hasType_tmIsHProp_var0 hΓA hu3
  have hΓH : CtxOk (tmIsHProp u (.Var 0) :: .Sort .F u :: Γ) := CtxOk.cons hΓA hu3 hHP
  have hΓB : CtxOk (.Bool :: tmIsHProp u (.Var 0) :: .Sort .F u :: Γ) :=
    CtxOk.cons hΓH (by decide : 0 ≤ MAX_UNIV) (HasType.bool hΓH)
  have hV2 : HasType (.Bool :: tmIsHProp u (.Var 0) :: .Sort .F u :: Γ) (.Var 2) (.Sort .F u) :=
    HasType.var hΓB (CtxGet.succ _ _ _ 1 (CtxGet.succ _ _ _ 0 (CtxGet.zero (.Sort .F u) Γ)))
  have hNotV2 : HasType (.Bool :: tmIsHProp u (.Var 0) :: .Sort .F u :: Γ) (tmNot u (.Var 2)) (.Sort .F u) :=
    hasType_tmNot hΓB hu3 hV2
  have hSum1 : HasType (tmIsHProp u (.Var 0) :: .Sort .F u :: Γ)
      (tmSum .F u (.Var 1) (tmNot u (.Var 1))) (.Sort .F u) :=
    hasType_tmSum hΓH hu hV2 hNotV2
  have hArr : HasType (.Sort .F u :: Γ)
      (Tm.arr u u (tmIsHProp u (.Var 0)) (tmSum .F u (.Var 0) (tmNot u (.Var 0))))
      (.Sort (Stage.join .F .F) (max u u)) :=
    HasType.pi hu3 hu3 hHP hSum1
  rw [stage_join_self, Nat.max_self] at hArr
  have hPi : HasType Γ (tmLemHPropTy u) (.Sort (Stage.join .F .F) (max (u + 1) u)) :=
    HasType.pi hu1le hu3 hSort hArr
  have hmax : max (u + 1) u = u + 1 := by omega
  rw [stage_join_self, hmax] at hPi
  exact hPi

/-- Constructive syntactic typing of `tmDneTy s u` in any well-formed context for ALL `u < 3`. -/
def hasType_tmDneTy {Γ : Ctx} (hΓ : CtxOk Γ) (s : Stage) {u : Nat} (hu : u < 3) :
    HasType Γ (tmDneTy s u) (.Sort s (u + 1)) := by
  have hu3 : u ≤ MAX_UNIV := by unfold MAX_UNIV; omega
  have hu1le : u + 1 ≤ MAX_UNIV := by unfold MAX_UNIV; omega
  have hSort : HasType Γ (.Sort s u) (.Sort s (u + 1)) :=
    HasType.sort hΓ (by unfold MAX_UNIV; omega)
  have hΓA : CtxOk (.Sort s u :: Γ) := CtxOk.cons hΓ hu1le hSort
  have hV0 : HasType (.Sort s u :: Γ) (.Var 0) (.Sort s u) :=
    HasType.var hΓA (CtxGet.zero (.Sort s u) Γ)
  have hNN : HasType (.Sort s u :: Γ) (tmNot u (tmNot u (.Var 0))) (.Sort s u) :=
    hasType_tmNot hΓA hu3 (hasType_tmNot hΓA hu3 hV0)
  have hΓNN : CtxOk (tmNot u (tmNot u (.Var 0)) :: .Sort s u :: Γ) := CtxOk.cons hΓA hu3 hNN
  have hV1 : HasType (tmNot u (tmNot u (.Var 0)) :: .Sort s u :: Γ) (.Var 1) (.Sort s u) :=
    HasType.var hΓNN (CtxGet.succ _ _ _ 0 (CtxGet.zero (.Sort s u) Γ))
  have hArr : HasType (.Sort s u :: Γ)
      (Tm.arr u u (tmNot u (tmNot u (.Var 0))) (.Var 0)) (.Sort (Stage.join s s) (max u u)) :=
    HasType.pi hu3 hu3 hNN hV1
  rw [stage_join_self, Nat.max_self] at hArr
  have hPi : HasType Γ (tmDneTy s u) (.Sort (Stage.join s s) (max (u + 1) u)) :=
    HasType.pi hu1le hu3 hSort hArr
  have hmax : max (u + 1) u = u + 1 := by omega
  rw [stage_join_self, hmax] at hPi
  exact hPi

/-- Constructive syntactic typing of `tmDneHPropTy u` in any well-formed context for ALL `u < 3`. -/
def hasType_tmDneHPropTy {Γ : Ctx} (hΓ : CtxOk Γ) {u : Nat} (hu : u < 3) :
    HasType Γ (tmDneHPropTy u) (.Sort .F (u + 1)) := by
  have hu3 : u ≤ MAX_UNIV := by unfold MAX_UNIV; omega
  have hu1le : u + 1 ≤ MAX_UNIV := by unfold MAX_UNIV; omega
  have hSort : HasType Γ (.Sort .F u) (.Sort .F (u + 1)) :=
    HasType.sort hΓ (by unfold MAX_UNIV; omega)
  have hΓA : CtxOk (.Sort .F u :: Γ) := CtxOk.cons hΓ hu1le hSort
  have hHP : HasType (.Sort .F u :: Γ) (tmIsHProp u (.Var 0)) (.Sort .F u) :=
    hasType_tmIsHProp_var0 hΓA hu3
  have hΓH : CtxOk (tmIsHProp u (.Var 0) :: .Sort .F u :: Γ) := CtxOk.cons hΓA hu3 hHP
  have hV1 : HasType (tmIsHProp u (.Var 0) :: .Sort .F u :: Γ) (.Var 1) (.Sort .F u) :=
    HasType.var hΓH (CtxGet.succ _ _ _ 0 (CtxGet.zero (.Sort .F u) Γ))
  have hNN1 : HasType (tmIsHProp u (.Var 0) :: .Sort .F u :: Γ) (tmNot u (tmNot u (.Var 1))) (.Sort .F u) :=
    hasType_tmNot hΓH hu3 (hasType_tmNot hΓH hu3 hV1)
  have hΓNN : CtxOk (tmNot u (tmNot u (.Var 1)) :: tmIsHProp u (.Var 0) :: .Sort .F u :: Γ) :=
    CtxOk.cons hΓH hu3 hNN1
  have hV2 : HasType (tmNot u (tmNot u (.Var 1)) :: tmIsHProp u (.Var 0) :: .Sort .F u :: Γ)
      (.Var 2) (.Sort .F u) :=
    HasType.var hΓNN (CtxGet.succ _ _ _ 1 (CtxGet.succ _ _ _ 0 (CtxGet.zero (.Sort .F u) Γ)))
  have hInner : HasType (tmIsHProp u (.Var 0) :: .Sort .F u :: Γ)
      ((Tm.arr u u (tmNot u (tmNot u (.Var 0))) (.Var 0)).shift 1 0)
      (.Sort (Stage.join .F .F) (max u u)) :=
    HasType.pi hu3 hu3 hNN1 hV2
  rw [stage_join_self, Nat.max_self] at hInner
  have hArr : HasType (.Sort .F u :: Γ)
      (Tm.arr u u (tmIsHProp u (.Var 0)) (Tm.arr u u (tmNot u (tmNot u (.Var 0))) (.Var 0)))
      (.Sort (Stage.join .F .F) (max u u)) :=
    HasType.pi hu3 hu3 hHP hInner
  rw [stage_join_self, Nat.max_self] at hArr
  have hPi : HasType Γ (tmDneHPropTy u) (.Sort (Stage.join .F .F) (max (u + 1) u)) :=
    HasType.pi hu1le hu3 hSort hArr
  have hmax : max (u + 1) u = u + 1 := by omega
  rw [stage_join_self, hmax] at hPi
  exact hPi

/-- Necessary syntactic invariant on `BoolRec` universe annotations inside `Pi`/`Sigma` bodies. -/
private def boolRecUnivOk : Tm → Prop
  | .BoolRec w _ _ _ _ => w < MAX_UNIV
  | .Sigma _ _ _ B => boolRecUnivOk B
  | .Pi _ _ _ B => boolRecUnivOk B
  | _ => True

private theorem hasType_boolRecUnivOk {Γ : Ctx} {t T : Tm} (h : HasType Γ t T) :
    boolRecUnivOk t := by
  apply HasType.rec
    (motive_1 := fun _ _ => True)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun _ t _ _ => boolRecUnivOk t)
    (motive_4 := fun _ _ _ _ _ => True)
    (t := h) <;> intros <;> first | exact trivial | assumption

/-- **Exact Sharpness Witness (Constructive):** Under `MAX_UNIV = 3`, `tmLemPropTy 2` is NOT
    syntactically well-typed (`CtxOk [tmLemPropTy 2]` is uninhabited), because `tmSum` uses
    `Bool.rec` large elimination at `w = u + 1 = 3 ≮ MAX_UNIV`. Thus `u < 2` is exact. -/
theorem not_ctxOk_lemProp2 : ¬ Nonempty (CtxOk [tmLemPropTy 2]) := by
  rintro ⟨h⟩
  cases h with
  | cons _ _ hTy =>
      have hlt : 3 < MAX_UNIV := hasType_boolRecUnivOk hTy
      exact absurd hlt (by decide)

/-! ## 5. Combined Classical Axiom Context, Non-Vacuity, Soundness & Relative Consistency -/

/-- Combined Module-A classical context containing ALL 12 syntactically well-typed classical
    postulates under `MAX_UNIV = 3` simultaneously:
    - `LEM_Prop` at strict `Sort S u` (`u = 0, 1`)
    - `LEM_hProp` at fibrant `Sort F u` (`u = 0, 1`)
    - Unrestricted Module-A `LEM` at fibrant `Sort F u` (`u = 0, 1`, valid since `caps = 0`, no Univalence)
    - `DNE_Prop` at strict `Sort S u` (`u = 0, 1, 2`)
    - `DNE_hProp` at fibrant `Sort F u` (`u = 0, 1, 2`). -/
def classicalAxCtx : Ctx :=
  [ tmLemPropTy 0, tmLemPropTy 1
  , tmLemHPropTy 0, tmLemHPropTy 1
  , tmLemTy .F 0, tmLemTy .F 1
  , tmDneTy .S 0, tmDneTy .S 1, tmDneTy .S 2
  , tmDneHPropTy 0, tmDneHPropTy 1, tmDneHPropTy 2 ]

/-- Constructive derivation witnessing `CtxOk classicalAxCtx` (ZERO `Classical.choice`). -/
def ctxOk_classicalAx_deriv : CtxOk classicalAxCtx :=
  let c0  := CtxOk.nil
  let c1  := CtxOk.cons c0  (by decide) (hasType_tmDneHPropTy c0  (u := 2) (by decide))
  let c2  := CtxOk.cons c1  (by decide) (hasType_tmDneHPropTy c1  (u := 1) (by decide))
  let c3  := CtxOk.cons c2  (by decide) (hasType_tmDneHPropTy c2  (u := 0) (by decide))
  let c4  := CtxOk.cons c3  (by decide) (hasType_tmDneTy      c3  .S (u := 2) (by decide))
  let c5  := CtxOk.cons c4  (by decide) (hasType_tmDneTy      c4  .S (u := 1) (by decide))
  let c6  := CtxOk.cons c5  (by decide) (hasType_tmDneTy      c5  .S (u := 0) (by decide))
  let c7  := CtxOk.cons c6  (by decide) (hasType_tmLemTy      c6  .F (u := 1) (by decide))
  let c8  := CtxOk.cons c7  (by decide) (hasType_tmLemTy      c7  .F (u := 0) (by decide))
  let c9  := CtxOk.cons c8  (by decide) (hasType_tmLemHPropTy c8  (u := 1) (by decide))
  let c10 := CtxOk.cons c9  (by decide) (hasType_tmLemHPropTy c9  (u := 0) (by decide))
  let c11 := CtxOk.cons c10 (by decide) (hasType_tmLemTy      c10 .S (u := 1) (by decide))
  CtxOk.cons c11 (by decide) (hasType_tmLemTy c11 .S (u := 0) (by decide))

/-- **Non-Vacuity Witness (Constructive):** `classicalAxCtx` is syntactically well-formed. -/
theorem ctxOk_classicalAx : Nonempty (CtxOk classicalAxCtx) :=
  ⟨ctxOk_classicalAx_deriv⟩

/-- **Non-Vacuity Witness (Constructive):** `HasType classicalAxCtx` admits concrete derivations
    (so `silicon_2ltt_a_classical_consistent` is NOT vacuously true). -/
theorem classicalAx_nonvacuous : Nonempty (HasType classicalAxCtx .BTrue .Bool) :=
  ⟨HasType.btrue ctxOk_classicalAx_deriv⟩

/-- **Postulate Usability Witness (Constructive):** `LEM_Prop` at level `0` is directly derivable
    as variable `0` inside `classicalAxCtx`. -/
theorem classicalAx_var0_lemProp0 : Nonempty (HasType classicalAxCtx (.Var 0) (tmLemPropTy 0)) :=
  ⟨HasType.var ctxOk_classicalAx_deriv (CtxGet.zero (tmLemPropTy 0) _)⟩

/-- Constructive non-vacuity witness for `[tmLemPropTy u]` (`u < 2`). -/
theorem ctxOk_lemProp {u : Nat} (hu : u < 2) : Nonempty (CtxOk [tmLemPropTy u]) :=
  ⟨CtxOk.cons CtxOk.nil (by unfold MAX_UNIV; omega) (hasType_tmLemTy CtxOk.nil .S hu)⟩

/-- Constructive non-vacuity witness for `[tmLemHPropTy u]` (`u < 2`). -/
theorem ctxOk_lemHProp {u : Nat} (hu : u < 2) : Nonempty (CtxOk [tmLemHPropTy u]) :=
  ⟨CtxOk.cons CtxOk.nil (by unfold MAX_UNIV; omega) (hasType_tmLemHPropTy CtxOk.nil hu)⟩

/-- Constructive non-vacuity witness for `[tmDneTy .S u]` (`u < 3`). -/
theorem ctxOk_dneProp {u : Nat} (hu : u < 3) : Nonempty (CtxOk [tmDneTy .S u]) :=
  ⟨CtxOk.cons CtxOk.nil (by unfold MAX_UNIV; omega) (hasType_tmDneTy CtxOk.nil .S hu)⟩

/-- Constructive non-vacuity witness for `[tmDneHPropTy u]` (`u < 3`). -/
theorem ctxOk_dneHProp {u : Nat} (hu : u < 3) : Nonempty (CtxOk [tmDneHPropTy u]) :=
  ⟨CtxOk.cons CtxOk.nil (by unfold MAX_UNIV; omega) (hasType_tmDneHPropTy CtxOk.nil hu)⟩

/-- Semantic environment inhabiting all 12 postulates in `classicalAxCtx` via `Classical.choice`. -/
noncomputable def classicalAxEnv : Env :=
  [ ⟨_, semLemAxVal (u := 0) (by decide)⟩
  , ⟨_, semLemAxVal (u := 1) (by decide)⟩
  , ⟨_, semLemHPropAxVal (u := 0) (by decide)⟩
  , ⟨_, semLemHPropAxVal (u := 1) (by decide)⟩
  , ⟨_, semLemAxVal (u := 0) (by decide)⟩
  , ⟨_, semLemAxVal (u := 1) (by decide)⟩
  , ⟨_, semDneAxVal (u := 0) (by decide)⟩
  , ⟨_, semDneAxVal (u := 1) (by decide)⟩
  , ⟨_, semDneAxVal (u := 2) (by decide)⟩
  , ⟨_, semDneHPropAxVal (u := 0) (by decide)⟩
  , ⟨_, semDneHPropAxVal (u := 1) (by decide)⟩
  , ⟨_, semDneHPropAxVal (u := 2) (by decide)⟩ ]

/-- Every postulate in `classicalAxCtx` is semantically validated by `classicalAxEnv`. -/
theorem envOk_classicalAx : EnvOk classicalAxCtx classicalAxEnv :=
  EnvOk.cons (EnvOk.cons (EnvOk.cons
  (EnvOk.cons (EnvOk.cons (EnvOk.cons
  (EnvOk.cons (EnvOk.cons (EnvOk.cons
  (EnvOk.cons (EnvOk.cons (EnvOk.cons
    EnvOk.nil
    (tyInterp_tmDneHPropTy (by decide)))
    (tyInterp_tmDneHPropTy (by decide)))
    (tyInterp_tmDneHPropTy (by decide)))
    (tyInterp_tmDneTy .S (by decide)))
    (tyInterp_tmDneTy .S (by decide)))
    (tyInterp_tmDneTy .S (by decide)))
    (tyInterp_tmLemTy .F (by decide)))
    (tyInterp_tmLemTy .F (by decide)))
    (tyInterp_tmLemHPropTy (by decide)))
    (tyInterp_tmLemHPropTy (by decide)))
    (tyInterp_tmLemTy .S (by decide)))
    (tyInterp_tmLemTy .S (by decide))

/-- **Soundness of `2LTT-SILICON-A` + `LEM_Prop` + `LEM_hProp` + Module-A `LEM` + `DNE`:**
    Any term typed under the full non-vacuous classical context `classicalAxCtx` (and all 30
    primitive silicon laws) evaluates to an element of its semantic type. -/
noncomputable def soundness_classical {t A : Tm} (ht : HasType classicalAxCtx t A) :
    Σ (T : SemTy) (v : T.Dom), PLift (TyInterp classicalAxEnv A T ∧ Denotes classicalAxEnv t ⟨T, v⟩) :=
  soundness_typing ht classicalAxEnv envOk_classicalAx

/-- **Non-Vacuous Relative Consistency of `2LTT-SILICON-A` + `LEM_Prop` + `LEM_hProp` + Module-A `LEM` + `DNE`:**
    No term `t` of `2LTT-SILICON-A` (with all 30 primitive silicon axioms and all 12 syntactically
    well-typed classical postulates in `classicalAxCtx`) has type `Empty`.
    Non-vacuity is witnessed by `ctxOk_classicalAx`, `classicalAx_nonvacuous`, and `classicalAx_var0_lemProp0`. -/
theorem silicon_2ltt_a_classical_consistent (t : Tm) :
    ¬ Nonempty (HasType classicalAxCtx t .Empty) := by
  rintro ⟨ht⟩
  let ⟨T, v, ⟨hTy, _⟩⟩ := soundness_classical ht
  have hEq : T = semEmpty := tyInterp_unique hTy tyInterp_empty
  exact PEmpty.elim (hEq ▸ v).down

/-- Corollary: `LEM_Prop` alone at any syntactically well-typed level `u < 2` (`ctxOk_lemProp`)
    is consistent with `2LTT-SILICON-A`. -/
theorem lem_prop_consistent {u : Nat} (hu : u < 2) (t : Tm) :
    ¬ Nonempty (HasType [tmLemPropTy u] t .Empty) := by
  rintro ⟨ht⟩
  have hEnv : EnvOk [tmLemPropTy u] [⟨_, semLemAxVal (by omega : u < 3)⟩] :=
    EnvOk.cons EnvOk.nil (tyInterp_tmLemTy .S (by omega : u < 3))
  let ⟨T, v, ⟨hTy, _⟩⟩ := soundness_typing ht _ hEnv
  have hEq : T = semEmpty := tyInterp_unique hTy tyInterp_empty
  exact PEmpty.elim (hEq ▸ v).down

/-- Corollary: `LEM_hProp` alone at any syntactically well-typed level `u < 2` (`ctxOk_lemHProp`)
    is consistent with `2LTT-SILICON-A`. -/
theorem lem_hprop_consistent {u : Nat} (hu : u < 2) (t : Tm) :
    ¬ Nonempty (HasType [tmLemHPropTy u] t .Empty) := by
  rintro ⟨ht⟩
  have hEnv : EnvOk [tmLemHPropTy u] [⟨_, semLemHPropAxVal (by omega : u < 3)⟩] :=
    EnvOk.cons EnvOk.nil (tyInterp_tmLemHPropTy (by omega : u < 3))
  let ⟨T, v, ⟨hTy, _⟩⟩ := soundness_typing ht _ hEnv
  have hEq : T = semEmpty := tyInterp_unique hTy tyInterp_empty
  exact PEmpty.elim (hEq ▸ v).down

/-- Corollary: `DNE_Prop` alone at any quantifiable level `u < 3` (`ctxOk_dneProp`)
    is consistent with `2LTT-SILICON-A`. -/
theorem dne_prop_consistent {u : Nat} (hu : u < 3) (t : Tm) :
    ¬ Nonempty (HasType [tmDneTy .S u] t .Empty) := by
  rintro ⟨ht⟩
  have hEnv : EnvOk [tmDneTy .S u] [⟨_, semDneAxVal hu⟩] :=
    EnvOk.cons EnvOk.nil (tyInterp_tmDneTy .S hu)
  let ⟨T, v, ⟨hTy, _⟩⟩ := soundness_typing ht _ hEnv
  have hEq : T = semEmpty := tyInterp_unique hTy tyInterp_empty
  exact PEmpty.elim (hEq ▸ v).down

/-- Corollary: `DNE_hProp` alone at any quantifiable level `u < 3` (`ctxOk_dneHProp`)
    is consistent with `2LTT-SILICON-A`. -/
theorem dne_hprop_consistent {u : Nat} (hu : u < 3) (t : Tm) :
    ¬ Nonempty (HasType [tmDneHPropTy u] t .Empty) := by
  rintro ⟨ht⟩
  have hEnv : EnvOk [tmDneHPropTy u] [⟨_, semDneHPropAxVal hu⟩] :=
    EnvOk.cons EnvOk.nil (tyInterp_tmDneHPropTy hu)
  let ⟨T, v, ⟨hTy, _⟩⟩ := soundness_typing ht _ hEnv
  have hEq : T = semEmpty := tyInterp_unique hTy tyInterp_empty
  exact PEmpty.elim (hEq ▸ v).down

/-- For ANY well-typed closed type `A : Sort s u` (`u < 2`) in `2LTT-SILICON-A`,
    its syntactic excluded middle `A + ¬A` is semantically inhabited. -/
theorem lem_closed_type_inhabited {A : Tm} {s : Stage} {u : Nat} (hu : u < 2)
    (hA : HasType [] A (.Sort s u)) :
    ∃ T : SemTy, TyInterp [] (tmSum s u A (tmNot u A)) T ∧ Nonempty T.Dom := by
  have hu3lt : u < 3 := by omega
  have hu3 : u ≤ 3 := by omega
  let ⟨vA, ⟨hDenA⟩⟩ := valAt (soundness_typing hA) EnvOk.nil (tyInterp_sort hu3)
  let TA := decodeTy u vA
  have hTA : TA.level = u := decodeTy_level hu3 vA
  have hDenA' : Denotes [] A ⟨semSort u, encodeTy u hu3 TA hTA⟩ := by rwa [encodeTy_decodeTy hu3 vA]
  refine ⟨semSum u TA (semNot u TA hTA), ?_, ⟨semLemVal hu3 TA hTA⟩⟩
  exact tyInterp_of_encode hu3 (denotes_tmSum hu3lt hTA (semNot_level hu3 TA hTA) hDenA' (denotes_tmNot hu3 hTA hDenA'))

end Silicon2LTT.Classical
