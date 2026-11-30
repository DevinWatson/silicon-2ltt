import Silicon2LTT.Typing
import Silicon2LTT.Semantics

/-!
# `Silicon2LTT.Model`: Universe-Stratified Semantic Interpretation `Denotes`

Constructive (zero `Classical.choice`, zero incomplete proofs, zero custom postulates) universe-stratified
semantic interpretation of `2LTT-SILICON-A` into Lean 4's predicative type hierarchy
`Type 0..4`:

- `SemTy : Type 5` with levels `t0..t4` (`Type 0..4`), uniform carrier `SemTy.Dom : Type 4`,
  `Dyn := Σ T : SemTy, T.Dom`, and environments `Env := List Dyn`.
- Exact bijections (`packPi`/`unpackPi`, `packSigma`/`unpackSigma`, `packLift`/`unpackLift`,
  `packEq`/`unpackEq`) eliminating universe-level boilerplate in soundness proofs.
- `semLift u (max u v) TA` depends ONLY on `(u, max u v, TA)` so `Conv.congLift` holds
  by reflexivity/substitution.
- Large-Index Hybrid `IW` interpreted via `PureIW.IWVal.{4, uA, uB}` (`Type (max uA uB)`,
  independent of index level `uI ≤ 3`).
- All 30 primitive silicon axioms `AxOp` (`0x53`–`0x70`) interpreted via the 30 machine-checked
  theorems in `Silicon2LTT.SiliconAxioms`.
- Structural relational denotation `Denotes (ρ : Env) : Tm → Dyn → Prop` with proved
  functionality (`denotes_unique`), weakening (`denotes_shift`), and substitution (`denotes_subst`).
-/

namespace Silicon2LTT.Model

open Silicon2LTT
open Silicon2LTT.Silicon
open Silicon2LTT.Sem

/-! ## 1. Stratified Semantic Types (`SemTy : Type 5`) and Level Conversions -/

inductive SemTy : Type 5 where
  | t0 : Type 0 → SemTy
  | t1 : Type 1 → SemTy
  | t2 : Type 2 → SemTy
  | t3 : Type 3 → SemTy
  | t4 : Type 4 → SemTy

abbrev SemTy.Dom : SemTy → Type 4
  | .t0 A => ULift.{4, 0} A
  | .t1 A => ULift.{4, 1} A
  | .t2 A => ULift.{4, 2} A
  | .t3 A => ULift.{4, 3} A
  | .t4 A => A

def SemTy.level : SemTy → Nat
  | .t0 _ => 0
  | .t1 _ => 1
  | .t2 _ => 2
  | .t3 _ => 3
  | .t4 _ => 4

abbrev Dyn : Type 5 := Σ T : SemTy, T.Dom
abbrev Env : Type 5 := List Dyn

abbrev SemTy.as0 : SemTy → Type 0 | .t0 A => A | _ => PEmpty.{1}
abbrev SemTy.as1 : SemTy → Type 1 | .t1 A => A | _ => PEmpty.{2}
abbrev SemTy.as2 : SemTy → Type 2 | .t2 A => A | _ => PEmpty.{3}
abbrev SemTy.as3 : SemTy → Type 3 | .t3 A => A | _ => PEmpty.{4}
abbrev SemTy.as4 : SemTy → Type 4 | .t4 A => A | _ => PEmpty.{5}

def toAs0 {T : SemTy} (h : T.level = 0) : T.Dom → T.as0 := by
  cases T with | t0 _ => exact fun x => x.down | _ => cases h

def ofAs0 {T : SemTy} (h : T.level = 0) : T.as0 → T.Dom := by
  cases T with | t0 _ => exact ULift.up | _ => cases h

def toAs1 {T : SemTy} (h : T.level = 1) : T.Dom → T.as1 := by
  cases T with | t1 _ => exact fun x => x.down | _ => cases h

def ofAs1 {T : SemTy} (h : T.level = 1) : T.as1 → T.Dom := by
  cases T with | t1 _ => exact ULift.up | _ => cases h

def toAs2 {T : SemTy} (h : T.level = 2) : T.Dom → T.as2 := by
  cases T with | t2 _ => exact fun x => x.down | _ => cases h

def ofAs2 {T : SemTy} (h : T.level = 2) : T.as2 → T.Dom := by
  cases T with | t2 _ => exact ULift.up | _ => cases h

def toAs3 {T : SemTy} (h : T.level = 3) : T.Dom → T.as3 := by
  cases T with | t3 _ => exact fun x => x.down | _ => cases h

def ofAs3 {T : SemTy} (h : T.level = 3) : T.as3 → T.Dom := by
  cases T with | t3 _ => exact ULift.up | _ => cases h

def toAs4 {T : SemTy} (h : T.level = 4) : T.Dom → T.as4 := by
  cases T with | t4 _ => exact id | _ => cases h

def ofAs4 {T : SemTy} (h : T.level = 4) : T.as4 → T.Dom := by
  cases T with | t4 _ => exact id | _ => cases h

theorem toAs0_ofAs0 {T : SemTy} (h : T.level = 0) (x : T.as0) : toAs0 h (ofAs0 h x) = x := by
  cases T with | t0 _ => rfl | _ => cases h
theorem ofAs0_toAs0 {T : SemTy} (h : T.level = 0) (x : T.Dom) : ofAs0 h (toAs0 h x) = x := by
  cases T with | t0 _ => rfl | _ => cases h
theorem toAs1_ofAs1 {T : SemTy} (h : T.level = 1) (x : T.as1) : toAs1 h (ofAs1 h x) = x := by
  cases T with | t1 _ => rfl | _ => cases h
theorem ofAs1_toAs1 {T : SemTy} (h : T.level = 1) (x : T.Dom) : ofAs1 h (toAs1 h x) = x := by
  cases T with | t1 _ => rfl | _ => cases h
theorem toAs2_ofAs2 {T : SemTy} (h : T.level = 2) (x : T.as2) : toAs2 h (ofAs2 h x) = x := by
  cases T with | t2 _ => rfl | _ => cases h
theorem ofAs2_toAs2 {T : SemTy} (h : T.level = 2) (x : T.Dom) : ofAs2 h (toAs2 h x) = x := by
  cases T with | t2 _ => rfl | _ => cases h
theorem toAs3_ofAs3 {T : SemTy} (h : T.level = 3) (x : T.as3) : toAs3 h (ofAs3 h x) = x := by
  cases T with | t3 _ => rfl | _ => cases h
theorem ofAs3_toAs3 {T : SemTy} (h : T.level = 3) (x : T.Dom) : ofAs3 h (toAs3 h x) = x := by
  cases T with | t3 _ => rfl | _ => cases h
theorem toAs4_ofAs4 {T : SemTy} (h : T.level = 4) (x : T.as4) : toAs4 h (ofAs4 h x) = x := by
  cases T with | t4 _ => rfl | _ => cases h
theorem ofAs4_toAs4 {T : SemTy} (h : T.level = 4) (x : T.Dom) : ofAs4 h (toAs4 h x) = x := by
  cases T with | t4 _ => rfl | _ => cases h

/-- Universe types `Sort s u` (`u = 0, 1, 2, 3`, identical for stages `F` and `S`). -/
def semSort : Nat → SemTy
  | 0 => .t1 (Type 0)
  | 1 => .t2 (Type 1)
  | 2 => .t3 (Type 2)
  | 3 => .t4 (Type 3)
  | _ => .t0 PEmpty.{1}

theorem semSort_level {u : Nat} (hu : u ≤ 3) : (semSort u).level = u + 1 := by
  rcases u with _ | _ | _ | _ | u
  · rfl
  · rfl
  · rfl
  · rfl
  · omega

theorem semSort_inj {u1 u2 : Nat} (h1 : u1 ≤ 3) (h2 : u2 ≤ 3)
    (heq : semSort u1 = semSort u2) : u1 = u2 := by
  rcases u1 with _ | _ | _ | _ | u1 <;> rcases u2 with _ | _ | _ | _ | u2 <;>
    simp [semSort] at heq <;> try exact False.elim (by omega)
  all_goals rfl

def decodeTy : (u : Nat) → (semSort u).Dom → SemTy
  | 0, x => .t0 x.down
  | 1, x => .t1 x.down
  | 2, x => .t2 x.down
  | 3, x => .t3 x
  | _ + 4, _ => .t0 PEmpty.{1}

def encodeTy : (u : Nat) → (u ≤ 3) → (T : SemTy) → T.level = u → (semSort u).Dom
  | 0, _, .t0 A, _ => ULift.up A
  | 1, _, .t1 A, _ => ULift.up A
  | 2, _, .t2 A, _ => ULift.up A
  | 3, _, .t3 A, _ => A
  | 0, _, .t1 _, h | 0, _, .t2 _, h | 0, _, .t3 _, h | 0, _, .t4 _, h
  | 1, _, .t0 _, h | 1, _, .t2 _, h | 1, _, .t3 _, h | 1, _, .t4 _, h
  | 2, _, .t0 _, h | 2, _, .t1 _, h | 2, _, .t3 _, h | 2, _, .t4 _, h
  | 3, _, .t0 _, h | 3, _, .t1 _, h | 3, _, .t2 _, h | 3, _, .t4 _, h => by cases h
  | _ + 4, hu, _, _ => absurd hu (by omega)

theorem decodeTy_level {u : Nat} (hu : u ≤ 3) (v : (semSort u).Dom) :
    (decodeTy u v).level = u := by
  rcases u with _ | _ | _ | _ | u
  · rfl
  · rfl
  · rfl
  · rfl
  · omega

theorem decodeTy_encodeTy {u : Nat} (hu : u ≤ 3) (T : SemTy) (h : T.level = u) :
    decodeTy u (encodeTy u hu T h) = T := by
  rcases u with _ | _ | _ | _ | u <;> try exact False.elim (by omega)
  all_goals cases T <;> first | rfl | cases h

theorem encodeTy_decodeTy {u : Nat} (hu : u ≤ 3) (v : (semSort u).Dom) :
    encodeTy u hu (decodeTy u v) (decodeTy_level hu v) = v := by
  rcases u with _ | _ | _ | _ | u
  · rfl
  · rfl
  · rfl
  · rfl
  · exact False.elim (by omega)

theorem decodeTy_inj {u : Nat} (hu : u ≤ 3) {v1 v2 : (semSort u).Dom}
    (h : decodeTy u v1 = decodeTy u v2) : v1 = v2 := by
  rcases u with _ | _ | _ | _ | u <;> try exact False.elim (by omega)
  · cases v1; cases v2; simp only [decodeTy] at h; cases h; rfl
  · cases v1; cases v2; simp only [decodeTy] at h; cases h; rfl
  · cases v1; cases v2; simp only [decodeTy] at h; cases h; rfl
  · simp only [decodeTy] at h; cases h; rfl

/-- Helper: pack a `Sort s u` value (`u < 3`) into `⟨semSort (u + 1), ...⟩`. -/
def sortDyn (u : Nat) (hu : u < 3) : Dyn :=
  ⟨semSort (u + 1), encodeTy (u + 1) (by omega) (semSort u) (semSort_level (Nat.le_of_lt hu))⟩

/-! ## 2. Semantic `Pi` (`semPi`, `packPi`, `unpackPi`) -/

def semPi (u1 u2 : Nat) (TA : SemTy) (hA : TA.level = u1)
    (TB : TA.Dom → SemTy) : SemTy :=
  match u1, u2 with
  | 0, 0 => .t0 ((a : TA.as0) → (TB (ofAs0 hA a)).as0)
  | 0, 1 => .t1 ((a : TA.as0) → (TB (ofAs0 hA a)).as1)
  | 0, 2 => .t2 ((a : TA.as0) → (TB (ofAs0 hA a)).as2)
  | 0, 3 => .t3 ((a : TA.as0) → (TB (ofAs0 hA a)).as3)
  | 0, 4 => .t4 ((a : TA.as0) → (TB (ofAs0 hA a)).as4)
  | 1, 0 => .t1 ((a : TA.as1) → (TB (ofAs1 hA a)).as0)
  | 1, 1 => .t1 ((a : TA.as1) → (TB (ofAs1 hA a)).as1)
  | 1, 2 => .t2 ((a : TA.as1) → (TB (ofAs1 hA a)).as2)
  | 1, 3 => .t3 ((a : TA.as1) → (TB (ofAs1 hA a)).as3)
  | 1, 4 => .t4 ((a : TA.as1) → (TB (ofAs1 hA a)).as4)
  | 2, 0 => .t2 ((a : TA.as2) → (TB (ofAs2 hA a)).as0)
  | 2, 1 => .t2 ((a : TA.as2) → (TB (ofAs2 hA a)).as1)
  | 2, 2 => .t2 ((a : TA.as2) → (TB (ofAs2 hA a)).as2)
  | 2, 3 => .t3 ((a : TA.as2) → (TB (ofAs2 hA a)).as3)
  | 2, 4 => .t4 ((a : TA.as2) → (TB (ofAs2 hA a)).as4)
  | 3, 0 => .t3 ((a : TA.as3) → (TB (ofAs3 hA a)).as0)
  | 3, 1 => .t3 ((a : TA.as3) → (TB (ofAs3 hA a)).as1)
  | 3, 2 => .t3 ((a : TA.as3) → (TB (ofAs3 hA a)).as2)
  | 3, 3 => .t3 ((a : TA.as3) → (TB (ofAs3 hA a)).as3)
  | 3, 4 => .t4 ((a : TA.as3) → (TB (ofAs3 hA a)).as4)
  | _, _ => .t0 PEmpty.{1}

theorem semPi_level {u1 u2 : Nat} (h1 : u1 ≤ 3) (h2 : u2 ≤ 4)
    (TA : SemTy) (hA : TA.level = u1) (TB : TA.Dom → SemTy) :
    (semPi u1 u2 TA hA TB).level = max u1 u2 := by
  rcases u1 with _ | _ | _ | _ | u1 <;> rcases u2 with _ | _ | _ | _ | _ | u2 <;>
    first | rfl | omega

def packPi {u1 u2 : Nat} (h1 : u1 ≤ 3) (h2 : u2 ≤ 4)
    (TA : SemTy) (hA : TA.level = u1)
    (TB : TA.Dom → SemTy) (hB : ∀ x, (TB x).level = u2)
    (f : (x : TA.Dom) → (TB x).Dom) : (semPi u1 u2 TA hA TB).Dom :=
  match u1, u2, h1, h2, hA, hB with
  | 0, 0, _, _, hA, hB => ULift.up (fun a => toAs0 (hB _) (f (ofAs0 hA a)))
  | 0, 1, _, _, hA, hB => ULift.up (fun a => toAs1 (hB _) (f (ofAs0 hA a)))
  | 0, 2, _, _, hA, hB => ULift.up (fun a => toAs2 (hB _) (f (ofAs0 hA a)))
  | 0, 3, _, _, hA, hB => ULift.up (fun a => toAs3 (hB _) (f (ofAs0 hA a)))
  | 0, 4, _, _, hA, hB => fun a => toAs4 (hB _) (f (ofAs0 hA a))
  | 1, 0, _, _, hA, hB => ULift.up (fun a => toAs0 (hB _) (f (ofAs1 hA a)))
  | 1, 1, _, _, hA, hB => ULift.up (fun a => toAs1 (hB _) (f (ofAs1 hA a)))
  | 1, 2, _, _, hA, hB => ULift.up (fun a => toAs2 (hB _) (f (ofAs1 hA a)))
  | 1, 3, _, _, hA, hB => ULift.up (fun a => toAs3 (hB _) (f (ofAs1 hA a)))
  | 1, 4, _, _, hA, hB => fun a => toAs4 (hB _) (f (ofAs1 hA a))
  | 2, 0, _, _, hA, hB => ULift.up (fun a => toAs0 (hB _) (f (ofAs2 hA a)))
  | 2, 1, _, _, hA, hB => ULift.up (fun a => toAs1 (hB _) (f (ofAs2 hA a)))
  | 2, 2, _, _, hA, hB => ULift.up (fun a => toAs2 (hB _) (f (ofAs2 hA a)))
  | 2, 3, _, _, hA, hB => ULift.up (fun a => toAs3 (hB _) (f (ofAs2 hA a)))
  | 2, 4, _, _, hA, hB => fun a => toAs4 (hB _) (f (ofAs2 hA a))
  | 3, 0, _, _, hA, hB => ULift.up (fun a => toAs0 (hB _) (f (ofAs3 hA a)))
  | 3, 1, _, _, hA, hB => ULift.up (fun a => toAs1 (hB _) (f (ofAs3 hA a)))
  | 3, 2, _, _, hA, hB => ULift.up (fun a => toAs2 (hB _) (f (ofAs3 hA a)))
  | 3, 3, _, _, hA, hB => ULift.up (fun a => toAs3 (hB _) (f (ofAs3 hA a)))
  | 3, 4, _, _, hA, hB => fun a => toAs4 (hB _) (f (ofAs3 hA a))
  | _ + 4, _, h1, _, _, _ => absurd h1 (by omega)
  | _, _ + 5, _, h2, _, _ => absurd h2 (by omega)

def unpackPi {u1 u2 : Nat} (h1 : u1 ≤ 3) (h2 : u2 ≤ 4)
    (TA : SemTy) (hA : TA.level = u1)
    (TB : TA.Dom → SemTy) (hB : ∀ x, (TB x).level = u2)
    (f : (semPi u1 u2 TA hA TB).Dom) (x : TA.Dom) : (TB x).Dom :=
  match u1, u2, h1, h2, hA, hB, f with
  | 0, 0, _, _, hA, hB, f => ofAs0_toAs0 hA x ▸ ofAs0 (hB _) (f.down (toAs0 hA x))
  | 0, 1, _, _, hA, hB, f => ofAs0_toAs0 hA x ▸ ofAs1 (hB _) (f.down (toAs0 hA x))
  | 0, 2, _, _, hA, hB, f => ofAs0_toAs0 hA x ▸ ofAs2 (hB _) (f.down (toAs0 hA x))
  | 0, 3, _, _, hA, hB, f => ofAs0_toAs0 hA x ▸ ofAs3 (hB _) (f.down (toAs0 hA x))
  | 0, 4, _, _, hA, hB, f => ofAs0_toAs0 hA x ▸ ofAs4 (hB _) (f (toAs0 hA x))
  | 1, 0, _, _, hA, hB, f => ofAs1_toAs1 hA x ▸ ofAs0 (hB _) (f.down (toAs1 hA x))
  | 1, 1, _, _, hA, hB, f => ofAs1_toAs1 hA x ▸ ofAs1 (hB _) (f.down (toAs1 hA x))
  | 1, 2, _, _, hA, hB, f => ofAs1_toAs1 hA x ▸ ofAs2 (hB _) (f.down (toAs1 hA x))
  | 1, 3, _, _, hA, hB, f => ofAs1_toAs1 hA x ▸ ofAs3 (hB _) (f.down (toAs1 hA x))
  | 1, 4, _, _, hA, hB, f => ofAs1_toAs1 hA x ▸ ofAs4 (hB _) (f (toAs1 hA x))
  | 2, 0, _, _, hA, hB, f => ofAs2_toAs2 hA x ▸ ofAs0 (hB _) (f.down (toAs2 hA x))
  | 2, 1, _, _, hA, hB, f => ofAs2_toAs2 hA x ▸ ofAs1 (hB _) (f.down (toAs2 hA x))
  | 2, 2, _, _, hA, hB, f => ofAs2_toAs2 hA x ▸ ofAs2 (hB _) (f.down (toAs2 hA x))
  | 2, 3, _, _, hA, hB, f => ofAs2_toAs2 hA x ▸ ofAs3 (hB _) (f.down (toAs2 hA x))
  | 2, 4, _, _, hA, hB, f => ofAs2_toAs2 hA x ▸ ofAs4 (hB _) (f (toAs2 hA x))
  | 3, 0, _, _, hA, hB, f => ofAs3_toAs3 hA x ▸ ofAs0 (hB _) (f.down (toAs3 hA x))
  | 3, 1, _, _, hA, hB, f => ofAs3_toAs3 hA x ▸ ofAs1 (hB _) (f.down (toAs3 hA x))
  | 3, 2, _, _, hA, hB, f => ofAs3_toAs3 hA x ▸ ofAs2 (hB _) (f.down (toAs3 hA x))
  | 3, 3, _, _, hA, hB, f => ofAs3_toAs3 hA x ▸ ofAs3 (hB _) (f.down (toAs3 hA x))
  | 3, 4, _, _, hA, hB, f => ofAs3_toAs3 hA x ▸ ofAs4 (hB _) (f (toAs3 hA x))
  | _ + 4, _, h1, _, _, _, _ => absurd h1 (by omega)
  | _, _ + 5, _, h2, _, _, _ => absurd h2 (by omega)

theorem unpackPi_packPi {u1 u2 : Nat} (h1 : u1 ≤ 3) (h2 : u2 ≤ 4)
    (TA : SemTy) (hA : TA.level = u1)
    (TB : TA.Dom → SemTy) (hB : ∀ x, (TB x).level = u2)
    (f : (x : TA.Dom) → (TB x).Dom) (x : TA.Dom) :
    unpackPi h1 h2 TA hA TB hB (packPi h1 h2 TA hA TB hB f) x = f x := by
  rcases u1 with _ | _ | _ | _ | u1 <;> rcases u2 with _ | _ | _ | _ | _ | u2 <;> try exact False.elim (by omega)
  all_goals
    cases TA <;> first
      | (simp only [SemTy.level] at hA; contradiction)
      | (cases x; simp only [unpackPi, packPi, ofAs0, toAs0, ofAs1, toAs1, ofAs2, toAs2, ofAs3, toAs3, ofAs4, toAs4];
         first
           | exact ofAs0_toAs0 _ _
           | exact ofAs1_toAs1 _ _
           | exact ofAs2_toAs2 _ _
           | exact ofAs3_toAs3 _ _
           | exact ofAs4_toAs4 _ _)

theorem packPi_unpackPi {u1 u2 : Nat} (h1 : u1 ≤ 3) (h2 : u2 ≤ 4)
    (TA : SemTy) (hA : TA.level = u1)
    (TB : TA.Dom → SemTy) (hB : ∀ x, (TB x).level = u2)
    (f : (semPi u1 u2 TA hA TB).Dom) :
    packPi h1 h2 TA hA TB hB (unpackPi h1 h2 TA hA TB hB f) = f := by
  rcases u1 with _ | _ | _ | _ | u1 <;> rcases u2 with _ | _ | _ | _ | _ | u2 <;> try exact False.elim (by omega)
  all_goals
    cases TA <;> first
      | (simp only [SemTy.level] at hA; contradiction)
      | (try cases f
         simp only [packPi, unpackPi]; try congr 1;
         funext a;
         first
           | exact toAs0_ofAs0 _ _
           | exact toAs1_ofAs1 _ _
           | exact toAs2_ofAs2 _ _
           | exact toAs3_ofAs3 _ _
           | exact toAs4_ofAs4 _ _)

/-! ## 3. Semantic `Sigma` (`semSigma`, `packSigma`, `unpackSigma`) -/

def semSigma (u1 u2 : Nat) (TA : SemTy) (hA : TA.level = u1)
    (TB : TA.Dom → SemTy) : SemTy :=
  match u1, u2 with
  | 0, 0 => .t0 (Σ a : TA.as0, (TB (ofAs0 hA a)).as0)
  | 0, 1 => .t1 (Σ a : TA.as0, (TB (ofAs0 hA a)).as1)
  | 0, 2 => .t2 (Σ a : TA.as0, (TB (ofAs0 hA a)).as2)
  | 0, 3 => .t3 (Σ a : TA.as0, (TB (ofAs0 hA a)).as3)
  | 1, 0 => .t1 (Σ a : TA.as1, (TB (ofAs1 hA a)).as0)
  | 1, 1 => .t1 (Σ a : TA.as1, (TB (ofAs1 hA a)).as1)
  | 1, 2 => .t2 (Σ a : TA.as1, (TB (ofAs1 hA a)).as2)
  | 1, 3 => .t3 (Σ a : TA.as1, (TB (ofAs1 hA a)).as3)
  | 2, 0 => .t2 (Σ a : TA.as2, (TB (ofAs2 hA a)).as0)
  | 2, 1 => .t2 (Σ a : TA.as2, (TB (ofAs2 hA a)).as1)
  | 2, 2 => .t2 (Σ a : TA.as2, (TB (ofAs2 hA a)).as2)
  | 2, 3 => .t3 (Σ a : TA.as2, (TB (ofAs2 hA a)).as3)
  | 3, 0 => .t3 (Σ a : TA.as3, (TB (ofAs3 hA a)).as0)
  | 3, 1 => .t3 (Σ a : TA.as3, (TB (ofAs3 hA a)).as1)
  | 3, 2 => .t3 (Σ a : TA.as3, (TB (ofAs3 hA a)).as2)
  | 3, 3 => .t3 (Σ a : TA.as3, (TB (ofAs3 hA a)).as3)
  | _, _ => .t0 PEmpty.{1}

theorem semSigma_level {u1 u2 : Nat} (h1 : u1 ≤ 3) (h2 : u2 ≤ 3)
    (TA : SemTy) (hA : TA.level = u1) (TB : TA.Dom → SemTy) :
    (semSigma u1 u2 TA hA TB).level = max u1 u2 := by
  rcases u1 with _ | _ | _ | _ | u1 <;> rcases u2 with _ | _ | _ | _ | u2 <;>
    first | rfl | omega

def packSigma {u1 u2 : Nat} (h1 : u1 ≤ 3) (h2 : u2 ≤ 3)
    (TA : SemTy) (hA : TA.level = u1)
    (TB : TA.Dom → SemTy) (hB : ∀ x, (TB x).level = u2)
    (a : TA.Dom) (b : (TB a).Dom) : (semSigma u1 u2 TA hA TB).Dom :=
  match u1, u2, h1, h2, hA, hB with
  | 0, 0, _, _, hA, hB => ULift.up ⟨toAs0 hA a, toAs0 (hB _) ((ofAs0_toAs0 hA a).symm ▸ b)⟩
  | 0, 1, _, _, hA, hB => ULift.up ⟨toAs0 hA a, toAs1 (hB _) ((ofAs0_toAs0 hA a).symm ▸ b)⟩
  | 0, 2, _, _, hA, hB => ULift.up ⟨toAs0 hA a, toAs2 (hB _) ((ofAs0_toAs0 hA a).symm ▸ b)⟩
  | 0, 3, _, _, hA, hB => ULift.up ⟨toAs0 hA a, toAs3 (hB _) ((ofAs0_toAs0 hA a).symm ▸ b)⟩
  | 1, 0, _, _, hA, hB => ULift.up ⟨toAs1 hA a, toAs0 (hB _) ((ofAs1_toAs1 hA a).symm ▸ b)⟩
  | 1, 1, _, _, hA, hB => ULift.up ⟨toAs1 hA a, toAs1 (hB _) ((ofAs1_toAs1 hA a).symm ▸ b)⟩
  | 1, 2, _, _, hA, hB => ULift.up ⟨toAs1 hA a, toAs2 (hB _) ((ofAs1_toAs1 hA a).symm ▸ b)⟩
  | 1, 3, _, _, hA, hB => ULift.up ⟨toAs1 hA a, toAs3 (hB _) ((ofAs1_toAs1 hA a).symm ▸ b)⟩
  | 2, 0, _, _, hA, hB => ULift.up ⟨toAs2 hA a, toAs0 (hB _) ((ofAs2_toAs2 hA a).symm ▸ b)⟩
  | 2, 1, _, _, hA, hB => ULift.up ⟨toAs2 hA a, toAs1 (hB _) ((ofAs2_toAs2 hA a).symm ▸ b)⟩
  | 2, 2, _, _, hA, hB => ULift.up ⟨toAs2 hA a, toAs2 (hB _) ((ofAs2_toAs2 hA a).symm ▸ b)⟩
  | 2, 3, _, _, hA, hB => ULift.up ⟨toAs2 hA a, toAs3 (hB _) ((ofAs2_toAs2 hA a).symm ▸ b)⟩
  | 3, 0, _, _, hA, hB => ULift.up ⟨toAs3 hA a, toAs0 (hB _) ((ofAs3_toAs3 hA a).symm ▸ b)⟩
  | 3, 1, _, _, hA, hB => ULift.up ⟨toAs3 hA a, toAs1 (hB _) ((ofAs3_toAs3 hA a).symm ▸ b)⟩
  | 3, 2, _, _, hA, hB => ULift.up ⟨toAs3 hA a, toAs2 (hB _) ((ofAs3_toAs3 hA a).symm ▸ b)⟩
  | 3, 3, _, _, hA, hB => ULift.up ⟨toAs3 hA a, toAs3 (hB _) ((ofAs3_toAs3 hA a).symm ▸ b)⟩
  | _ + 4, _, h1, _, _, _ => absurd h1 (by omega)
  | _, _ + 4, _, h2, _, _ => absurd h2 (by omega)

def fstSigma {u1 u2 : Nat} (h1 : u1 ≤ 3) (h2 : u2 ≤ 3)
    (TA : SemTy) (hA : TA.level = u1)
    (TB : TA.Dom → SemTy)
    (p : (semSigma u1 u2 TA hA TB).Dom) : TA.Dom :=
  match u1, u2, h1, h2, hA, p with
  | 0, 0, _, _, hA, p | 0, 1, _, _, hA, p | 0, 2, _, _, hA, p | 0, 3, _, _, hA, p => ofAs0 hA p.down.1
  | 1, 0, _, _, hA, p | 1, 1, _, _, hA, p | 1, 2, _, _, hA, p | 1, 3, _, _, hA, p => ofAs1 hA p.down.1
  | 2, 0, _, _, hA, p | 2, 1, _, _, hA, p | 2, 2, _, _, hA, p | 2, 3, _, _, hA, p => ofAs2 hA p.down.1
  | 3, 0, _, _, hA, p | 3, 1, _, _, hA, p | 3, 2, _, _, hA, p | 3, 3, _, _, hA, p => ofAs3 hA p.down.1
  | _ + 4, _, h1, _, _, _ => absurd h1 (by omega)
  | _, _ + 4, _, h2, _, _ => absurd h2 (by omega)

def sndSigma {u1 u2 : Nat} (h1 : u1 ≤ 3) (h2 : u2 ≤ 3)
    (TA : SemTy) (hA : TA.level = u1)
    (TB : TA.Dom → SemTy) (hB : ∀ x, (TB x).level = u2)
    (p : (semSigma u1 u2 TA hA TB).Dom) : (TB (fstSigma h1 h2 TA hA TB p)).Dom :=
  match u1, u2, h1, h2, hA, hB, p with
  | 0, 0, _, _, _, hB, p => ofAs0 (hB _) p.down.2
  | 0, 1, _, _, _, hB, p => ofAs1 (hB _) p.down.2
  | 0, 2, _, _, _, hB, p => ofAs2 (hB _) p.down.2
  | 0, 3, _, _, _, hB, p => ofAs3 (hB _) p.down.2
  | 1, 0, _, _, _, hB, p => ofAs0 (hB _) p.down.2
  | 1, 1, _, _, _, hB, p => ofAs1 (hB _) p.down.2
  | 1, 2, _, _, _, hB, p => ofAs2 (hB _) p.down.2
  | 1, 3, _, _, _, hB, p => ofAs3 (hB _) p.down.2
  | 2, 0, _, _, _, hB, p => ofAs0 (hB _) p.down.2
  | 2, 1, _, _, _, hB, p => ofAs1 (hB _) p.down.2
  | 2, 2, _, _, _, hB, p => ofAs2 (hB _) p.down.2
  | 2, 3, _, _, _, hB, p => ofAs3 (hB _) p.down.2
  | 3, 0, _, _, _, hB, p => ofAs0 (hB _) p.down.2
  | 3, 1, _, _, _, hB, p => ofAs1 (hB _) p.down.2
  | 3, 2, _, _, _, hB, p => ofAs2 (hB _) p.down.2
  | 3, 3, _, _, _, hB, p => ofAs3 (hB _) p.down.2
  | _ + 4, _, h1, _, _, _, _ => absurd h1 (by omega)
  | _, _ + 4, _, h2, _, _, _ => absurd h2 (by omega)

theorem fstSigma_packSigma {u1 u2 : Nat} (h1 : u1 ≤ 3) (h2 : u2 ≤ 3)
    (TA : SemTy) (hA : TA.level = u1) (TB : TA.Dom → SemTy) (hB : ∀ x, (TB x).level = u2)
    (a : TA.Dom) (b : (TB a).Dom) :
    fstSigma h1 h2 TA hA TB (packSigma h1 h2 TA hA TB hB a b) = a := by
  rcases u1 with _ | _ | _ | _ | u1 <;> rcases u2 with _ | _ | _ | _ | u2 <;> try exact False.elim (by omega)
  all_goals
    cases TA <;> try cases hA
    rfl

theorem sndSigma_packSigma {u1 u2 : Nat} (h1 : u1 ≤ 3) (h2 : u2 ≤ 3)
    (TA : SemTy) (hA : TA.level = u1) (TB : TA.Dom → SemTy) (hB : ∀ x, (TB x).level = u2)
    (a : TA.Dom) (b : (TB a).Dom) :
    HEq (sndSigma h1 h2 TA hA TB hB (packSigma h1 h2 TA hA TB hB a b)) b := by
  rcases u1 with _ | _ | _ | _ | u1 <;> rcases u2 with _ | _ | _ | _ | u2 <;> try exact False.elim (by omega)
  all_goals
    cases TA <;> first
      | (simp only [SemTy.level] at hA; contradiction)
      | (cases a; simp only [sndSigma, packSigma];
         first
           | exact heq_of_eq (ofAs0_toAs0 _ _)
           | exact heq_of_eq (ofAs1_toAs1 _ _)
           | exact heq_of_eq (ofAs2_toAs2 _ _)
           | exact heq_of_eq (ofAs3_toAs3 _ _))

theorem packSigma_eta {u1 u2 : Nat} (h1 : u1 ≤ 3) (h2 : u2 ≤ 3)
    (TA : SemTy) (hA : TA.level = u1) (TB : TA.Dom → SemTy) (hB : ∀ x, (TB x).level = u2)
    (p1 p2 : (semSigma u1 u2 TA hA TB).Dom)
    (hfst : fstSigma h1 h2 TA hA TB p1 = fstSigma h1 h2 TA hA TB p2)
    (hsnd : HEq (sndSigma h1 h2 TA hA TB hB p1) (sndSigma h1 h2 TA hA TB hB p2)) :
    p1 = p2 := by
  rcases u1 with _ | _ | _ | _ | u1 <;> rcases u2 with _ | _ | _ | _ | u2 <;> try exact False.elim (by omega)
  all_goals
    cases TA <;> try cases hA
    rcases p1 with ⟨⟨a1, b1⟩⟩
    rcases p2 with ⟨⟨a2, b2⟩⟩
    simp only [fstSigma, ofAs0, ofAs1, ofAs2, ofAs3] at hfst
    have ha : a1 = a2 := ULift.up.inj hfst
    subst ha
    simp only [sndSigma] at hsnd
    have hb : b1 = b2 := by
      have h' := eq_of_heq hsnd
      have hinv := congrArg (fun z => z) h'
      first
        | exact (toAs0_ofAs0 (hB _) b1).symm.trans ((congrArg (toAs0 (hB _)) hinv).trans (toAs0_ofAs0 (hB _) b2))
        | exact (toAs1_ofAs1 (hB _) b1).symm.trans ((congrArg (toAs1 (hB _)) hinv).trans (toAs1_ofAs1 (hB _) b2))
        | exact (toAs2_ofAs2 (hB _) b1).symm.trans ((congrArg (toAs2 (hB _)) hinv).trans (toAs2_ofAs2 (hB _) b2))
        | exact (toAs3_ofAs3 (hB _) b1).symm.trans ((congrArg (toAs3 (hB _)) hinv).trans (toAs3_ofAs3 (hB _) b2))
    subst hb
    rfl

/-! ## 4. Semantic `Lift` (`semLift`, `packLift`, `unpackLift`) -/

/-- Depends ONLY on `(u, w = max u v, TA)` so `Conv.congLift` (`u1=u2 ∧ max u1 v1 = max u2 v2`)
    holds immediately without case analysis on `v1` vs `v2`! -/
def semLift (u w : Nat) (TA : SemTy) : SemTy :=
  match u, w with
  | 0, 0 => .t0 (ULift.{0, 0} TA.as0)
  | 0, 1 => .t1 (ULift.{1, 0} TA.as0)
  | 0, 2 => .t2 (ULift.{2, 0} TA.as0)
  | 0, 3 => .t3 (ULift.{3, 0} TA.as0)
  | 1, 1 => .t1 (ULift.{1, 1} TA.as1)
  | 1, 2 => .t2 (ULift.{2, 1} TA.as1)
  | 1, 3 => .t3 (ULift.{3, 1} TA.as1)
  | 2, 2 => .t2 (ULift.{2, 2} TA.as2)
  | 2, 3 => .t3 (ULift.{3, 2} TA.as2)
  | 3, 3 => .t3 (ULift.{3, 3} TA.as3)
  | _, _ => .t0 PEmpty.{1}

theorem semLift_level {u w : Nat} (hu : u ≤ w) (hw : w ≤ 3) (TA : SemTy) :
    (semLift u w TA).level = w := by
  rcases u with _ | _ | _ | _ | u <;> rcases w with _ | _ | _ | _ | w <;>
    first | rfl | omega

def packLift {u w : Nat} (hu : u ≤ w) (hw : w ≤ 3)
    (TA : SemTy) (hA : TA.level = u) (x : TA.Dom) : (semLift u w TA).Dom :=
  match u, w, hu, hw, hA with
  | 0, 0, _, _, hA => ULift.up (ULift.up (toAs0 hA x))
  | 0, 1, _, _, hA => ULift.up (ULift.up (toAs0 hA x))
  | 0, 2, _, _, hA => ULift.up (ULift.up (toAs0 hA x))
  | 0, 3, _, _, hA => ULift.up (ULift.up (toAs0 hA x))
  | 1, 1, _, _, hA => ULift.up (ULift.up (toAs1 hA x))
  | 1, 2, _, _, hA => ULift.up (ULift.up (toAs1 hA x))
  | 1, 3, _, _, hA => ULift.up (ULift.up (toAs1 hA x))
  | 2, 2, _, _, hA => ULift.up (ULift.up (toAs2 hA x))
  | 2, 3, _, _, hA => ULift.up (ULift.up (toAs2 hA x))
  | 3, 3, _, _, hA => ULift.up (ULift.up (toAs3 hA x))
  | _ + 1, 0, hu, _, _ | _ + 2, 1, hu, _, _ | _ + 3, 2, hu, _, _ => absurd hu (by omega)
  | _, _ + 4, _, hw, _ => absurd hw (by omega)
  | _ + 4, 3, hu, _, _ => absurd hu (by omega)

def unpackLift {u w : Nat} (hu : u ≤ w) (hw : w ≤ 3)
    (TA : SemTy) (hA : TA.level = u) (x : (semLift u w TA).Dom) : TA.Dom :=
  match u, w, hu, hw, hA, x with
  | 0, 0, _, _, hA, x => ofAs0 hA x.down.down
  | 0, 1, _, _, hA, x => ofAs0 hA x.down.down
  | 0, 2, _, _, hA, x => ofAs0 hA x.down.down
  | 0, 3, _, _, hA, x => ofAs0 hA x.down.down
  | 1, 1, _, _, hA, x => ofAs1 hA x.down.down
  | 1, 2, _, _, hA, x => ofAs1 hA x.down.down
  | 1, 3, _, _, hA, x => ofAs1 hA x.down.down
  | 2, 2, _, _, hA, x => ofAs2 hA x.down.down
  | 2, 3, _, _, hA, x => ofAs2 hA x.down.down
  | 3, 3, _, _, hA, x => ofAs3 hA x.down.down
  | _ + 1, 0, hu, _, _, _ | _ + 2, 1, hu, _, _, _ | _ + 3, 2, hu, _, _, _ => absurd hu (by omega)
  | _, _ + 4, _, hw, _, _ => absurd hw (by omega)
  | _ + 4, 3, hu, _, _, _ => absurd hu (by omega)

theorem unpackLift_packLift {u w : Nat} (hu : u ≤ w) (hw : w ≤ 3)
    (TA : SemTy) (hA : TA.level = u) (x : TA.Dom) :
    unpackLift hu hw TA hA (packLift hu hw TA hA x) = x := by
  rcases u with _ | _ | _ | _ | u <;> rcases w with _ | _ | _ | _ | w <;> try exact False.elim (by omega)
  all_goals cases TA <;> try cases hA
  all_goals rfl

theorem packLift_unpackLift {u w : Nat} (hu : u ≤ w) (hw : w ≤ 3)
    (TA : SemTy) (hA : TA.level = u) (x : (semLift u w TA).Dom) :
    packLift hu hw TA hA (unpackLift hu hw TA hA x) = x := by
  rcases u with _ | _ | _ | _ | u <;> rcases w with _ | _ | _ | _ | w <;> try exact False.elim (by omega)
  all_goals cases TA <;> try cases hA
  all_goals rfl

/-! ## 5. Semantic Equality (`semEq`, `packEq`, `unpackEq`, Proof-Irrelevance) -/

/-- Both `IdF u A a b` and `EqS u A a b` denote `ULift.{u, 0} (PLift (a = b))` at level `u`
    (with `PLift (a.down = b.down)` at `u = 0` so `Lift 0 w (EqS 0 Unit Tt Tt)` matches `PureUnitAt.S`). -/
def semEq (u : Nat) (TA : SemTy) (a b : TA.Dom) : SemTy :=
  match u with
  | 0 => .t0 (PLift (a = b))
  | 1 => .t1 (ULift.{1, 0} (PLift (a = b)))
  | 2 => .t2 (ULift.{2, 0} (PLift (a = b)))
  | 3 => .t3 (ULift.{3, 0} (PLift (a = b)))
  | _ => .t0 PEmpty.{1}

theorem semEq_level {u : Nat} (hu : u ≤ 3) (TA : SemTy) (a b : TA.Dom) :
    (semEq u TA a b).level = u := by
  rcases u with _ | _ | _ | _ | u <;> first | rfl | omega

def packEq {u : Nat} (hu : u ≤ 3) (TA : SemTy) {a b : TA.Dom} (h : a = b) :
    (semEq u TA a b).Dom :=
  match u, hu with
  | 0, _ => ULift.up (PLift.up h)
  | 1, _ => ULift.up (ULift.up (PLift.up h))
  | 2, _ => ULift.up (ULift.up (PLift.up h))
  | 3, _ => ULift.up (ULift.up (PLift.up h))
  | _ + 4, hu => absurd hu (by omega)

theorem unpackEq {u : Nat} (hu : u ≤ 3) (TA : SemTy) {a b : TA.Dom}
    (p : (semEq u TA a b).Dom) : a = b :=
  match u, hu, p with
  | 0, _, p => p.down.down
  | 1, _, p => p.down.down.down
  | 2, _, p => p.down.down.down
  | 3, _, p => p.down.down.down
  | _ + 4, hu, _ => absurd hu (by omega)

theorem semEq_eta {u : Nat} (hu : u ≤ 3) (TA : SemTy) {a b : TA.Dom}
    (p q : (semEq u TA a b).Dom) : p = q := by
  rcases u with _ | _ | _ | _ | u <;> try exact False.elim (by omega)
  · rcases p with ⟨⟨_⟩⟩; rcases q with ⟨⟨_⟩⟩; rfl
  · rcases p with ⟨⟨⟨_⟩⟩⟩; rcases q with ⟨⟨⟨_⟩⟩⟩; rfl
  · rcases p with ⟨⟨⟨_⟩⟩⟩; rcases q with ⟨⟨⟨_⟩⟩⟩; rfl
  · rcases p with ⟨⟨⟨_⟩⟩⟩; rcases q with ⟨⟨⟨_⟩⟩⟩; rfl

/-- Exact `UnitAt` semantic type (`Lift 0 u Unit` / `Lift 0 u (EqS 0 Unit Tt Tt)`). -/
def semUnitAt (stage : Stage) (u : Nat) : SemTy :=
  match stage with
  | .F => semLift 0 u (.t0 PUnit.{1})
  | .S => semLift 0 u (semEq 0 (.t0 PUnit.{1}) (ULift.up PUnit.unit) (ULift.up PUnit.unit))

theorem semUnitAt_level (stage : Stage) {u : Nat} (hu : u ≤ 3) : (semUnitAt stage u).level = u := by
  cases stage <;> exact semLift_level (Nat.zero_le _) hu _

def semTtAt (stage : Stage) (u : Nat) (hu : u ≤ 3) : (semUnitAt stage u).Dom :=
  match stage with
  | .F => packLift (Nat.zero_le u) hu (.t0 PUnit.{1}) rfl (ULift.up PUnit.unit)
  | .S => packLift (Nat.zero_le u) hu
            (semEq 0 (.t0 PUnit.{1}) (ULift.up PUnit.unit) (ULift.up PUnit.unit)) rfl
            (packEq (Nat.zero_le 3) (.t0 PUnit.{1}) rfl)

/-! ## 6. Large-Index Hybrid `IW` Semantic Bundle (`PureIW.IWVal.{4, uA, uB}`) -/

private theorem cast_heq {α : Sort u} {P : α → Sort v} {a b : α} (h : a = b) (x : P a) :
    HEq (h ▸ x) x := by
  cases h; rfl

theorem semUnitAt_eta (stage : Stage) {u : Nat} (hu : u ≤ 3) (x y : (semUnitAt stage u).Dom) :
    x = y := by
  cases stage
  · simp only [semUnitAt] at x y
    rcases u with _ | _ | _ | _ | u <;> try exact False.elim (by omega)
    all_goals rcases x with ⟨⟨⟨⟩⟩⟩; rcases y with ⟨⟨⟨⟩⟩⟩; rfl
  · simp only [semUnitAt] at x y
    rcases u with _ | _ | _ | _ | u <;> try exact False.elim (by omega)
    all_goals
      rcases x with ⟨⟨⟨_⟩⟩⟩
      rcases y with ⟨⟨⟨_⟩⟩⟩
      rfl

/-! ### Shared Semantic `ChildrenFin`, `ChildrenInf`, `IHFin`, `IHInf`, `mapIHFin`, `mapIHInf` -/

def iwChildrenFin (stage : Stage) (uW : Nat) {I : Type 4} (semW : I → SemTy)
    (hsemW : ∀ i, (semW i).level = uW) (r : Nat → I) : Nat → SemTy
  | 0 => semUnitAt stage uW
  | m + 1 =>
      semSigma uW uW (semW (r m)) (hsemW (r m)) (fun _ => iwChildrenFin stage uW semW hsemW r m)

theorem iwChildrenFin_level (stage : Stage) {uW : Nat} (huW : uW ≤ 3) {I : Type 4}
    (semW : I → SemTy) (hsemW : ∀ i, (semW i).level = uW) (r : Nat → I) (n : Nat) :
    (iwChildrenFin stage uW semW hsemW r n).level = uW := by
  cases n with
  | zero => exact semUnitAt_level stage huW
  | succ m =>
      simp only [iwChildrenFin]
      rw [semSigma_level huW huW]; simp

def iwChildrenInf (stage : Stage) (uB uW : Nat) {I : Type 4}
    (semA : I → SemTy) (semB : (i : I) → (semA i).Dom → SemTy)
    (hsemB : ∀ i a, (semB i a).level = uB)
    (tri : (i : I) → (a : (semA i).Dom) → (semB i a).Dom → I)
    (semW : I → SemTy) (i : I) (a : (semA i).Dom) : Bool → SemTy
  | false => semUnitAt stage uW
  | true => semPi uB uW (semB i a) (hsemB i a) (fun b => semW (tri i a b))

theorem iwChildrenInf_level (stage : Stage) {uB uW : Nat} (huB : uB ≤ uW) (huW : uW ≤ 3)
    {I : Type 4} (semA : I → SemTy) (semB : (i : I) → (semA i).Dom → SemTy)
    (hsemB : ∀ i a, (semB i a).level = uB)
    (tri : (i : I) → (a : (semA i).Dom) → (semB i a).Dom → I)
    (semW : I → SemTy) (i : I) (a : (semA i).Dom) (b0 : Bool) :
    (iwChildrenInf stage uB uW semA semB hsemB tri semW i a b0).level = uW := by
  cases b0 with
  | false => exact semUnitAt_level stage huW
  | true =>
      simp only [iwChildrenInf]
      rw [semPi_level (Nat.le_trans huB huW) (Nat.le_trans huW (by omega))]
      omega

def iwIHFin (stage : Stage) {uW : Nat} (huW : uW ≤ 3) {I : Type 4}
    (semW : I → SemTy) (hsemW : ∀ i, (semW i).level = uW)
    {w : Nat} (hw : w < 3)
    (P : (i : I) → (semW i).Dom → SemTy) (hP : ∀ i x, (P i x).level = w)
    (r : Nat → I) : (n : Nat) → (iwChildrenFin stage uW semW hsemW r n).Dom → SemTy
  | 0, _ => semUnitAt stage w
  | m + 1, cf =>
      let x := fstSigma huW huW (semW (r m)) (hsemW (r m))
                 (fun _ => iwChildrenFin stage uW semW hsemW r m) cf
      let xs := sndSigma huW huW (semW (r m)) (hsemW (r m))
                  (fun _ => iwChildrenFin stage uW semW hsemW r m)
                  (fun _ => iwChildrenFin_level stage huW semW hsemW r m) cf
      semSigma w w (P (r m) x) (hP (r m) x)
        (fun _ => iwIHFin stage huW semW hsemW hw P hP r m xs)

theorem iwIHFin_level (stage : Stage) {uW : Nat} (huW : uW ≤ 3) {I : Type 4}
    (semW : I → SemTy) (hsemW : ∀ i, (semW i).level = uW)
    {w : Nat} (hw : w < 3)
    (P : (i : I) → (semW i).Dom → SemTy) (hP : ∀ i x, (P i x).level = w)
    (r : Nat → I) (n : Nat) (cf : (iwChildrenFin stage uW semW hsemW r n).Dom) :
    (iwIHFin stage huW semW hsemW hw P hP r n cf).level = w := by
  have hw3 : w ≤ 3 := Nat.le_of_lt hw
  cases n with
  | zero => exact semUnitAt_level stage hw3
  | succ m =>
      simp only [iwIHFin]
      rw [semSigma_level hw3 hw3]; simp

def iwIHInf (stage : Stage) {uB uW : Nat} (huB : uB < 3) (huW : uW ≤ 3) {I : Type 4}
    (semA : I → SemTy) (semB : (i : I) → (semA i).Dom → SemTy)
    (hsemB : ∀ i a, (semB i a).level = uB)
    (tri : (i : I) → (a : (semA i).Dom) → (semB i a).Dom → I)
    (semW : I → SemTy) (hsemW : ∀ i, (semW i).level = uW)
    {w : Nat} (_hw : w < 3)
    (P : (i : I) → (semW i).Dom → SemTy)
    (i : I) (a : (semA i).Dom) :
    (b0 : Bool) → (iwChildrenInf stage uB uW semA semB hsemB tri semW i a b0).Dom → SemTy
  | false, _ => semUnitAt stage (max uB w)
  | true, ci =>
      let g := unpackPi (Nat.le_of_lt huB) (Nat.le_trans huW (by omega)) (semB i a) (hsemB i a)
                 (fun b => semW (tri i a b)) (fun b => hsemW (tri i a b)) ci
      semPi uB w (semB i a) (hsemB i a) (fun b => P (tri i a b) (g b))

theorem iwIHInf_level (stage : Stage) {uB uW : Nat} (huB : uB < 3) (huW : uW ≤ 3) {I : Type 4}
    (semA : I → SemTy) (semB : (i : I) → (semA i).Dom → SemTy)
    (hsemB : ∀ i a, (semB i a).level = uB)
    (tri : (i : I) → (a : (semA i).Dom) → (semB i a).Dom → I)
    (semW : I → SemTy) (hsemW : ∀ i, (semW i).level = uW)
    {w : Nat} (hw : w < 3)
    (P : (i : I) → (semW i).Dom → SemTy)
    (i : I) (a : (semA i).Dom) (b0 : Bool)
    (ci : (iwChildrenInf stage uB uW semA semB hsemB tri semW i a b0).Dom) :
    (iwIHInf stage huB huW semA semB hsemB tri semW hsemW hw P i a b0 ci).level = max uB w := by
  cases b0 with
  | false => exact semUnitAt_level stage (by omega)
  | true =>
      simp only [iwIHInf]
      exact semPi_level (Nat.le_of_lt huB) (by omega) _ _ _

def iwMapIHFin (stage : Stage) {uW : Nat} (huW : uW ≤ 3) {I : Type 4}
    (semW : I → SemTy) (hsemW : ∀ i, (semW i).level = uW)
    {w : Nat} (hw : w < 3)
    (P : (i : I) → (semW i).Dom → SemTy) (hP : ∀ i x, (P i x).level = w)
    (f : ∀ j (x : (semW j).Dom), (P j x).Dom) (r : Nat → I) :
    ∀ (n : Nat) (cf : (iwChildrenFin stage uW semW hsemW r n).Dom),
      (iwIHFin stage huW semW hsemW hw P hP r n cf).Dom
  | 0, _ => semTtAt stage w (Nat.le_of_lt hw)
  | m + 1, cf =>
      have hw3 : w ≤ 3 := Nat.le_of_lt hw
      let x := fstSigma huW huW (semW (r m)) (hsemW (r m))
                 (fun _ => iwChildrenFin stage uW semW hsemW r m) cf
      let xs := sndSigma huW huW (semW (r m)) (hsemW (r m))
                  (fun _ => iwChildrenFin stage uW semW hsemW r m)
                  (fun _ => iwChildrenFin_level stage huW semW hsemW r m) cf
      packSigma hw3 hw3 (P (r m) x) (hP (r m) x)
        (fun _ => iwIHFin stage huW semW hsemW hw P hP r m xs)
        (fun _ => iwIHFin_level stage huW semW hsemW hw P hP r m xs)
        (f (r m) x) (iwMapIHFin stage huW semW hsemW hw P hP f r m xs)

def iwMapIHInf (stage : Stage) {uB uW : Nat} (huB : uB < 3) (huW : uW ≤ 3) {I : Type 4}
    (semA : I → SemTy) (semB : (i : I) → (semA i).Dom → SemTy)
    (hsemB : ∀ i a, (semB i a).level = uB)
    (tri : (i : I) → (a : (semA i).Dom) → (semB i a).Dom → I)
    (semW : I → SemTy) (hsemW : ∀ i, (semW i).level = uW)
    {w : Nat} (hw : w < 3)
    (P : (i : I) → (semW i).Dom → SemTy) (hP : ∀ i x, (P i x).level = w)
    (f : ∀ j (x : (semW j).Dom), (P j x).Dom)
    (i : I) (a : (semA i).Dom) :
    ∀ (b0 : Bool) (ci : (iwChildrenInf stage uB uW semA semB hsemB tri semW i a b0).Dom),
      (iwIHInf stage huB huW semA semB hsemB tri semW hsemW hw P i a b0 ci).Dom
  | false, _ => semTtAt stage (max uB w) (by omega)
  | true, ci =>
      let g := unpackPi (Nat.le_of_lt huB) (Nat.le_trans huW (by omega)) (semB i a) (hsemB i a)
                 (fun b => semW (tri i a b)) (fun b => hsemW (tri i a b)) ci
      packPi (Nat.le_of_lt huB) (by omega) (semB i a) (hsemB i a)
        (fun b => P (tri i a b) (g b)) (fun _ => hP _ _) (fun b => f _ (g b))

/-! ### Universe-Polymorphic `IWCoreSpec.{uA, uB}` Bridge to `PureIW` -/

structure IWCoreSpec.{uA, uB} where
  I       : Type 4
  stage   : Stage
  uA0     : Nat
  uB0     : Nat
  huA0    : uA0 < 3
  huB0    : uB0 < 3
  semA    : I → SemTy
  hsemA   : ∀ i, (semA i).level = uA0
  A       : I → Type uA
  packA   : ∀ i, A i → (semA i).Dom
  unpackA : ∀ i, (semA i).Dom → A i
  hA_up   : ∀ i a, unpackA i (packA i a) = a
  hA_pu   : ∀ i a, packA i (unpackA i a) = a
  tkf     : (i : I) → (semA i).Dom → Nat
  trf     : (i : I) → (semA i).Dom → Nat → I
  thi     : (i : I) → (semA i).Dom → Bool
  semB    : (i : I) → (semA i).Dom → SemTy
  hsemB   : ∀ i a, (semB i a).level = uB0
  B       : (i : I) → A i → Type uB
  packB   : ∀ i a, B i a → (semB i (packA i a)).Dom
  unpackB : ∀ i a, (semB i (packA i a)).Dom → B i a
  hB_up   : ∀ i a b, unpackB i a (packB i a b) = b
  hB_pu   : ∀ i a b, packB i a (unpackB i a b) = b
  tri     : (i : I) → (a : (semA i).Dom) → (semB i a).Dom → I
  semW    : I → SemTy
  hsemW   : ∀ i, (semW i).level = max uA0 uB0
  packW   : ∀ i,
    PureIW.IWVal.{4, uA, uB} stage A
      (fun j a => tkf j (packA j a))
      (fun j a n => trf j (packA j a) n)
      (fun j a => thi j (packA j a))
      B
      (fun j a b => tri j (packA j a) (packB j a b)) i → (semW i).Dom
  unpackW : ∀ i, (semW i).Dom →
    PureIW.IWVal.{4, uA, uB} stage A
      (fun j a => tkf j (packA j a))
      (fun j a n => trf j (packA j a) n)
      (fun j a => thi j (packA j a))
      B
      (fun j a b => tri j (packA j a) (packB j a b)) i
  hW_up   : ∀ i x, unpackW i (packW i x) = x
  hW_pu   : ∀ i x, packW i (unpackW i x) = x

namespace IWCoreSpec

universe uA uB

abbrev kf (S : IWCoreSpec.{uA, uB}) (i : S.I) (a0 : S.A i) : Nat := S.tkf i (S.packA i a0)
abbrev rf (S : IWCoreSpec.{uA, uB}) (i : S.I) (a0 : S.A i) (n : Nat) : S.I := S.trf i (S.packA i a0) n
abbrev hi (S : IWCoreSpec.{uA, uB}) (i : S.I) (a0 : S.A i) : Bool := S.thi i (S.packA i a0)
abbrev ri (S : IWCoreSpec.{uA, uB}) (i : S.I) (a0 : S.A i) (b0 : S.B i a0) : S.I :=
  S.tri i (S.packA i a0) (S.packB i a0 b0)

abbrev PureW (S : IWCoreSpec.{uA, uB}) (i : S.I) : Type (max uA uB) :=
  PureIW.IWVal.{4, uA, uB} S.stage S.A S.kf S.rf S.hi S.B S.ri i

abbrev huW (S : IWCoreSpec.{uA, uB}) : max S.uA0 S.uB0 ≤ 3 := by
  have := S.huA0; have := S.huB0; omega

abbrev childrenFin (S : IWCoreSpec.{uA, uB}) : (Nat → S.I) → Nat → SemTy :=
  iwChildrenFin S.stage (max S.uA0 S.uB0) S.semW S.hsemW

abbrev childrenInf (S : IWCoreSpec.{uA, uB}) : (i : S.I) → (S.semA i).Dom → Bool → SemTy :=
  iwChildrenInf S.stage S.uB0 (max S.uA0 S.uB0) S.semA S.semB S.hsemB S.tri S.semW

abbrev ihFin (S : IWCoreSpec.{uA, uB}) {w : Nat} (hw : w < 3)
    (P : (i : S.I) → (S.semW i).Dom → SemTy) (hP : ∀ i x, (P i x).level = w) :
    (r : Nat → S.I) → (n : Nat) → (S.childrenFin r n).Dom → SemTy :=
  iwIHFin S.stage S.huW S.semW S.hsemW hw P hP

abbrev ihInf (S : IWCoreSpec.{uA, uB}) {w : Nat} (hw : w < 3)
    (P : (i : S.I) → (S.semW i).Dom → SemTy) :
    (i : S.I) → (a : (S.semA i).Dom) → (b0 : Bool) → (S.childrenInf i a b0).Dom → SemTy :=
  iwIHInf S.stage S.huB0 S.huW S.semA S.semB S.hsemB S.tri S.semW S.hsemW hw P

abbrev mapIHFin (S : IWCoreSpec.{uA, uB}) {w : Nat} (hw : w < 3)
    (P : (i : S.I) → (S.semW i).Dom → SemTy) (hP : ∀ i x, (P i x).level = w)
    (f : ∀ j (x : (S.semW j).Dom), (P j x).Dom) :
    (r : Nat → S.I) → (n : Nat) → (cf : (S.childrenFin r n).Dom) → (S.ihFin hw P hP r n cf).Dom :=
  iwMapIHFin S.stage S.huW S.semW S.hsemW hw P hP f

abbrev mapIHInf (S : IWCoreSpec.{uA, uB}) {w : Nat} (hw : w < 3)
    (P : (i : S.I) → (S.semW i).Dom → SemTy) (hP : ∀ i x, (P i x).level = w)
    (f : ∀ j (x : (S.semW j).Dom), (P j x).Dom) :
    (i : S.I) → (a : (S.semA i).Dom) → (b0 : Bool) → (ci : (S.childrenInf i a b0).Dom) →
      (S.ihInf hw P i a b0 ci).Dom :=
  iwMapIHInf S.stage S.huB0 S.huW S.semA S.semB S.hsemB S.tri S.semW S.hsemW hw P hP f

def cfToPure (S : IWCoreSpec.{uA, uB}) (r : Nat → S.I) :
    ∀ (n : Nat), (S.childrenFin r n).Dom → PureIW.FinTuple.{4, max uA uB} S.stage S.PureW r n
  | 0, _ => pureTtAt.{max uA uB} S.stage
  | m + 1, cf =>
      let x := fstSigma S.huW S.huW (S.semW (r m)) (S.hsemW (r m)) (fun _ => S.childrenFin r m) cf
      let xs := sndSigma S.huW S.huW (S.semW (r m)) (S.hsemW (r m)) (fun _ => S.childrenFin r m)
                  (fun _ => iwChildrenFin_level S.stage S.huW S.semW S.hsemW r m) cf
      ⟨S.unpackW (r m) x, S.cfToPure r m xs⟩

def cfFromPure (S : IWCoreSpec.{uA, uB}) (r : Nat → S.I) :
    ∀ (n : Nat), PureIW.FinTuple.{4, max uA uB} S.stage S.PureW r n → (S.childrenFin r n).Dom
  | 0, _ => semTtAt S.stage (max S.uA0 S.uB0) S.huW
  | m + 1, ⟨x, xs⟩ =>
      packSigma S.huW S.huW (S.semW (r m)) (S.hsemW (r m)) (fun _ => S.childrenFin r m)
        (fun _ => iwChildrenFin_level S.stage S.huW S.semW S.hsemW r m)
        (S.packW (r m) x) (S.cfFromPure r m xs)

theorem cfToPure_fromPure (S : IWCoreSpec.{uA, uB}) (r : Nat → S.I) :
    ∀ (n : Nat) (cf : PureIW.FinTuple.{4, max uA uB} S.stage S.PureW r n),
      S.cfToPure r n (S.cfFromPure r n cf) = cf
  | 0, u => pureUnitAt_eta S.stage _ u
  | m + 1, ⟨x, xs⟩ => by
      simp only [cfToPure, cfFromPure]
      rw [fstSigma_packSigma]
      have hsnd := eq_of_heq (sndSigma_packSigma S.huW S.huW (S.semW (r m)) (S.hsemW (r m))
        (fun _ => S.childrenFin r m) (fun _ => iwChildrenFin_level S.stage S.huW S.semW S.hsemW r m)
        (S.packW (r m) x) (S.cfFromPure r m xs))
      rw [hsnd, S.hW_up, S.cfToPure_fromPure]

theorem cfFromPure_toPure (S : IWCoreSpec.{uA, uB}) (r : Nat → S.I) :
    ∀ (n : Nat) (cf : (S.childrenFin r n).Dom),
      S.cfFromPure r n (S.cfToPure r n cf) = cf
  | 0, u => semUnitAt_eta S.stage S.huW _ u
  | m + 1, cf => by
      simp only [cfFromPure, cfToPure]
      apply packSigma_eta S.huW S.huW (S.semW (r m)) (S.hsemW (r m))
        (fun _ => S.childrenFin r m) (fun _ => iwChildrenFin_level S.stage S.huW S.semW S.hsemW r m)
      · rw [fstSigma_packSigma, S.hW_pu]
      · refine HEq.trans (sndSigma_packSigma S.huW S.huW _ _ _ _ _ _) ?_
        rw [S.cfFromPure_toPure]

def ciToPure (S : IWCoreSpec.{uA, uB}) (i : S.I) (a0 : S.A i) :
    ∀ (b0 : Bool), (S.childrenInf i (S.packA i a0) b0).Dom →
      PureIW.InfBranch.{4, uA, uB} S.stage S.A S.B S.ri S.PureW i a0 b0
  | false, _ => pureTtAt.{max uA uB} S.stage
  | true, ci => fun b =>
      let g := unpackPi (Nat.le_of_lt S.huB0) (Nat.le_trans S.huW (by omega))
                 (S.semB i (S.packA i a0)) (S.hsemB i (S.packA i a0))
                 (fun x => S.semW (S.tri i (S.packA i a0) x)) (fun _ => S.hsemW _) ci
      S.unpackW (S.ri i a0 b) (g (S.packB i a0 b))

def ciFromPure (S : IWCoreSpec.{uA, uB}) (i : S.I) (a0 : S.A i) :
    ∀ (b0 : Bool), PureIW.InfBranch.{4, uA, uB} S.stage S.A S.B S.ri S.PureW i a0 b0 →
      (S.childrenInf i (S.packA i a0) b0).Dom
  | false, _ => semTtAt S.stage (max S.uA0 S.uB0) S.huW
  | true, g =>
      packPi (Nat.le_of_lt S.huB0) (Nat.le_trans S.huW (by omega))
        (S.semB i (S.packA i a0)) (S.hsemB i (S.packA i a0))
        (fun x => S.semW (S.tri i (S.packA i a0) x)) (fun _ => S.hsemW _)
        (fun b =>
          let b0 := S.unpackB i a0 b
          have hb : S.packB i a0 b0 = b := S.hB_pu i a0 b
          hb ▸ S.packW (S.ri i a0 b0) (g b0))

theorem ciToPure_fromPure (S : IWCoreSpec.{uA, uB}) (i : S.I) (a0 : S.A i) :
    ∀ (b0 : Bool) (ci : PureIW.InfBranch.{4, uA, uB} S.stage S.A S.B S.ri S.PureW i a0 b0),
      S.ciToPure i a0 b0 (S.ciFromPure i a0 b0 ci) = ci
  | false, u => pureUnitAt_eta S.stage _ u
  | true, g => by
      funext b
      simp only [ciToPure, ciFromPure]
      rw [unpackPi_packPi]
      have hgen : ∀ (b1 : S.B i a0) (hb1 : b1 = b) (hp : S.packB i a0 b1 = S.packB i a0 b),
          S.unpackW (S.tri i (S.packA i a0) (S.packB i a0 b))
            (hp ▸ S.packW (S.tri i (S.packA i a0) (S.packB i a0 b1)) (g b1)) = g b := by
        rintro _ rfl _; exact S.hW_up _ _
      exact hgen _ (S.hB_up i a0 b) _

theorem ciFromPure_toPure (S : IWCoreSpec.{uA, uB}) (i : S.I) (a0 : S.A i) :
    ∀ (b0 : Bool) (ci : (S.childrenInf i (S.packA i a0) b0).Dom),
      S.ciFromPure i a0 b0 (S.ciToPure i a0 b0 ci) = ci
  | false, u => semUnitAt_eta S.stage S.huW _ u
  | true, ci => by
      have huB : S.uB0 ≤ 3 := Nat.le_of_lt S.huB0
      have huW4 : max S.uA0 S.uB0 ≤ 4 := Nat.le_trans S.huW (by omega)
      simp only [ciFromPure, ciToPure]
      refine Eq.trans ?_ (packPi_unpackPi huB huW4 (S.semB i (S.packA i a0)) (S.hsemB i (S.packA i a0))
        (fun x => S.semW (S.tri i (S.packA i a0) x)) (fun _ => S.hsemW _) ci)
      congr 1; funext b
      let f := unpackPi huB huW4 (S.semB i (S.packA i a0)) (S.hsemB i (S.packA i a0))
        (fun x => S.semW (S.tri i (S.packA i a0) x)) (fun _ => S.hsemW _) ci
      have hgen : ∀ (b' : (S.semB i (S.packA i a0)).Dom) (hb' : b' = b),
          hb' ▸ S.packW (S.tri i (S.packA i a0) b') (S.unpackW (S.tri i (S.packA i a0) b') (f b')) = f b := by
        rintro _ rfl; exact S.hW_pu _ _
      exact hgen _ (S.hB_pu i a0 b)

private def castCF (S : IWCoreSpec.{uA, uB}) (i : S.I) {a1 a2 : (S.semA i).Dom} (ha : a1 = a2)
    (cf : (S.childrenFin (S.trf i a1) (S.tkf i a1)).Dom) :
    (S.childrenFin (S.trf i a2) (S.tkf i a2)).Dom := by
  subst ha; exact cf

private theorem castCF_heq (S : IWCoreSpec.{uA, uB}) (i : S.I) {a1 a2 : (S.semA i).Dom} (ha : a1 = a2)
    (cf : (S.childrenFin (S.trf i a1) (S.tkf i a1)).Dom) :
    HEq (S.castCF i ha cf) cf := by
  subst ha; rfl

private def castCI (S : IWCoreSpec.{uA, uB}) (i : S.I) {a1 a2 : (S.semA i).Dom} (ha : a1 = a2)
    (ci : (S.childrenInf i a1 (S.thi i a1)).Dom) :
    (S.childrenInf i a2 (S.thi i a2)).Dom := by
  subst ha; exact ci

private theorem castCI_heq (S : IWCoreSpec.{uA, uB}) (i : S.I) {a1 a2 : (S.semA i).Dom} (ha : a1 = a2)
    (ci : (S.childrenInf i a1 (S.thi i a1)).Dom) :
    HEq (S.castCI i ha ci) ci := by
  subst ha; rfl

def sup (S : IWCoreSpec.{uA, uB}) (i : S.I) (a : (S.semA i).Dom)
    (cf : (S.childrenFin (S.trf i a) (S.tkf i a)).Dom)
    (ci : (S.childrenInf i a (S.thi i a)).Dom) : (S.semW i).Dom :=
  let a0 := S.unpackA i a
  have ha : a = S.packA i a0 := (S.hA_pu i a).symm
  S.packW i (PureIW.iwSup S.stage S.A S.kf S.rf S.hi S.B S.ri i a0
    (S.cfToPure (S.rf i a0) (S.kf i a0) (S.castCF i ha cf))
    (S.ciToPure i a0 (S.hi i a0) (S.castCI i ha ci)))

private def ihFinFromPure (S : IWCoreSpec.{uA, uB}) {w : Nat} (hw : w < 3)
    (P : (i : S.I) → (S.semW i).Dom → SemTy) (hP : ∀ i x, (P i x).level = w)
    (r : Nat → S.I) :
    ∀ (n : Nat) (cf : PureIW.FinTuple.{4, max uA uB} S.stage S.PureW r n),
      PureIW.IHFin S.stage S.A S.kf S.rf S.hi S.B S.ri (fun j y => (P j (S.packW j y)).Dom) r n cf →
      (S.ihFin hw P hP r n (S.cfFromPure r n cf)).Dom
  | 0, _, _ => semTtAt S.stage w (Nat.le_of_lt hw)
  | m + 1, ⟨x, xs⟩, ⟨px, pxs⟩ =>
      have hw3 : w ≤ 3 := Nat.le_of_lt hw
      let cfM := S.cfFromPure r (m + 1) ⟨x, xs⟩
      let x' := fstSigma S.huW S.huW (S.semW (r m)) (S.hsemW (r m)) (fun _ => S.childrenFin r m) cfM
      let xs' := sndSigma S.huW S.huW (S.semW (r m)) (S.hsemW (r m)) (fun _ => S.childrenFin r m)
                   (fun _ => iwChildrenFin_level S.stage S.huW S.semW S.hsemW r m) cfM
      have hx : S.packW (r m) x = x' := (fstSigma_packSigma S.huW S.huW _ _ _ _ _ _).symm
      have hxs : S.cfFromPure r m xs = xs' := (eq_of_heq (sndSigma_packSigma S.huW S.huW _ _ _ _ _ _)).symm
      packSigma hw3 hw3 (P (r m) x') (hP (r m) x')
        (fun _ => S.ihFin hw P hP r m xs') (fun _ => iwIHFin_level S.stage S.huW S.semW S.hsemW hw P hP r m xs')
        (hx ▸ px) (hxs ▸ S.ihFinFromPure hw P hP r m xs pxs)

private theorem ihFinFromPure_map (S : IWCoreSpec.{uA, uB}) {w : Nat} (hw : w < 3)
    (P : (i : S.I) → (S.semW i).Dom → SemTy) (hP : ∀ i x, (P i x).level = w)
    (f : ∀ j (x : (S.semW j).Dom), (P j x).Dom) (r : Nat → S.I) :
    ∀ (n : Nat) (cf : PureIW.FinTuple.{4, max uA uB} S.stage S.PureW r n),
      S.ihFinFromPure hw P hP r n cf
        (PureIW.mapIHFin S.stage S.A S.kf S.rf S.hi S.B S.ri (fun j y => (P j (S.packW j y)).Dom) r n cf
          (fun j y _ => f j (S.packW j y))) =
      S.mapIHFin hw P hP f r n (S.cfFromPure r n cf)
  | 0, _ => rfl
  | m + 1, ⟨x, xs⟩ => by
      simp only [ihFinFromPure, PureIW.mapIHFin, iwMapIHFin]
      have hx : S.packW (r m) x =
          fstSigma S.huW S.huW (S.semW (r m)) (S.hsemW (r m)) (fun _ => S.childrenFin r m)
            (S.cfFromPure r (m + 1) ⟨x, xs⟩) := (fstSigma_packSigma S.huW S.huW _ _ _ _ _ _).symm
      have hxs : S.cfFromPure r m xs =
          sndSigma S.huW S.huW (S.semW (r m)) (S.hsemW (r m)) (fun _ => S.childrenFin r m)
            (fun _ => iwChildrenFin_level S.stage S.huW S.semW S.hsemW r m) (S.cfFromPure r (m + 1) ⟨x, xs⟩) :=
        (eq_of_heq (sndSigma_packSigma S.huW S.huW _ _ _ _ _ _)).symm
      have h1 : hx ▸ f (r m) (S.packW (r m) x) = f (r m) _ := by
        have : ∀ (y : (S.semW (r m)).Dom) (hy : S.packW (r m) x = y),
            hy ▸ f (r m) (S.packW (r m) x) = f (r m) y := by rintro _ rfl; rfl
        exact this _ hx
      have h2 : hxs ▸ S.ihFinFromPure hw P hP r m xs
          (PureIW.mapIHFin S.stage S.A S.kf S.rf S.hi S.B S.ri (fun j y => (P j (S.packW j y)).Dom) r m xs
            (fun j y _ => f j (S.packW j y))) =
          S.mapIHFin hw P hP f r m _ := by
        rw [S.ihFinFromPure_map hw P hP f r m xs]
        have : ∀ (c1 : (S.childrenFin r m).Dom) (hc : S.cfFromPure r m xs = c1),
            hc ▸ S.mapIHFin hw P hP f r m _ = S.mapIHFin hw P hP f r m c1 := by rintro _ rfl; rfl
        exact this _ hxs
      rw [h1, h2]

private def castP {I : Type 4} {semW : I → SemTy} {P : (i : I) → (semW i).Dom → SemTy}
    {j1 j2 : I} (hj : j1 = j2) {x1 : (semW j1).Dom} {x2 : (semW j2).Dom}
    (hx : x2 = hj ▸ x1) (v : (P j1 x1).Dom) : (P j2 x2).Dom := by
  subst hj; subst hx; exact v

private theorem castP_eq {I : Type 4} {semW : I → SemTy} {P : (i : I) → (semW i).Dom → SemTy}
    (f : ∀ j (x : (semW j).Dom), (P j x).Dom)
    {j1 j2 : I} (hj : j1 = j2) {x1 : (semW j1).Dom} {x2 : (semW j2).Dom}
    (hx : x2 = hj ▸ x1) : castP hj hx (f j1 x1) = f j2 x2 := by
  cases hj; cases hx; rfl

private def ihInfFromPure (S : IWCoreSpec.{uA, uB}) {w : Nat} (hw : w < 3)
    (P : (i : S.I) → (S.semW i).Dom → SemTy) (hP : ∀ i x, (P i x).level = w)
    (i : S.I) (a0 : S.A i) :
    ∀ (b0 : Bool) (ci : PureIW.InfBranch.{4, uA, uB} S.stage S.A S.B S.ri S.PureW i a0 b0),
      PureIW.IHInf S.stage S.A S.kf S.rf S.hi S.B S.ri (fun j y => (P j (S.packW j y)).Dom) i a0 b0 ci →
      (S.ihInf hw P i (S.packA i a0) b0 (S.ciFromPure i a0 b0 ci)).Dom
  | false, _, _ => semTtAt S.stage (max S.uB0 w) (by have := S.huB0; omega)
  | true, g, ihg =>
      have huB : S.uB0 ≤ 3 := Nat.le_of_lt S.huB0
      have huW4 : max S.uA0 S.uB0 ≤ 4 := Nat.le_trans S.huW (by omega)
      have hw4 : w ≤ 4 := by omega
      packPi huB hw4 (S.semB i (S.packA i a0)) (S.hsemB i (S.packA i a0)) _ (fun _ => hP _ _)
        (fun b =>
          let b0 := S.unpackB i a0 b
          have hb : S.packB i a0 b0 = b := S.hB_pu i a0 b
          have hri : S.ri i a0 b0 = S.tri i (S.packA i a0) b := by
            unfold ri; rw [hb]
          have hci : unpackPi huB huW4 (S.semB i (S.packA i a0)) (S.hsemB i (S.packA i a0))
              (fun x => S.semW (S.tri i (S.packA i a0) x)) (fun _ => S.hsemW _)
              (S.ciFromPure i a0 true g) b =
              (hri ▸ S.packW (S.ri i a0 b0) (g b0)) := by
            unfold ciFromPure
            rw [unpackPi_packPi]
            have hgen : ∀ (b1 : (S.semB i (S.packA i a0)).Dom) (hb1 : b1 = b)
                (h1 : S.tri i (S.packA i a0) b1 = S.tri i (S.packA i a0) b)
                (x : (S.semW (S.tri i (S.packA i a0) b1)).Dom),
                hb1 ▸ x = h1 ▸ x := by rintro _ rfl _ _; rfl
            exact hgen _ hb hri _
          castP hri hci (ihg b0))

private theorem ihInfFromPure_map (S : IWCoreSpec.{uA, uB}) {w : Nat} (hw : w < 3)
    (P : (i : S.I) → (S.semW i).Dom → SemTy) (hP : ∀ i x, (P i x).level = w)
    (f : ∀ j (x : (S.semW j).Dom), (P j x).Dom) (i : S.I) (a0 : S.A i) :
    ∀ (b0 : Bool) (ci : PureIW.InfBranch.{4, uA, uB} S.stage S.A S.B S.ri S.PureW i a0 b0),
      S.ihInfFromPure hw P hP i a0 b0 ci
        (PureIW.mapIHInf S.stage S.A S.kf S.rf S.hi S.B S.ri (fun j y => (P j (S.packW j y)).Dom) i a0 b0 ci
          (fun j y _ => f j (S.packW j y))) =
      S.mapIHInf hw P hP f i (S.packA i a0) b0 (S.ciFromPure i a0 b0 ci)
  | false, _ => semUnitAt_eta S.stage (by have := S.huB0; omega) _ _
  | true, g => by
      simp only [ihInfFromPure, PureIW.mapIHInf, iwMapIHInf]
      congr 1; funext b
      exact castP_eq f _ _

private def mkStepP (S : IWCoreSpec.{uA, uB}) {w : Nat} (hw : w < 3)
    (P : (i : S.I) → (S.semW i).Dom → SemTy) (hP : ∀ i x, (P i x).level = w)
    (step : ∀ (i : S.I) (a : (S.semA i).Dom)
      (cf : (S.childrenFin (S.trf i a) (S.tkf i a)).Dom)
      (ci : (S.childrenInf i a (S.thi i a)).Dom),
      (S.ihFin hw P hP (S.trf i a) (S.tkf i a) cf).Dom →
      (S.ihInf hw P i a (S.thi i a) ci).Dom →
      (P i (S.sup i a cf ci)).Dom)
    (i : S.I) (a0 : S.A i)
    (cf : PureIW.FinTuple.{4, max uA uB} S.stage S.PureW (S.rf i a0) (S.kf i a0))
    (ci : PureIW.InfBranch.{4, uA, uB} S.stage S.A S.B S.ri S.PureW i a0 (S.hi i a0))
    (ihf : PureIW.IHFin S.stage S.A S.kf S.rf S.hi S.B S.ri (fun j y => (P j (S.packW j y)).Dom) (S.rf i a0) (S.kf i a0) cf)
    (ihi : PureIW.IHInf S.stage S.A S.kf S.rf S.hi S.B S.ri (fun j y => (P j (S.packW j y)).Dom) i a0 (S.hi i a0) ci) :
    (P i (S.packW i (PureIW.iwSup S.stage S.A S.kf S.rf S.hi S.B S.ri i a0 cf ci))).Dom :=
  let cfS := S.cfFromPure (S.rf i a0) (S.kf i a0) cf
  let ciS := S.ciFromPure i a0 (S.hi i a0) ci
  let ihfS := S.ihFinFromPure hw P hP (S.rf i a0) (S.kf i a0) cf ihf
  let ihiS := S.ihInfFromPure hw P hP i a0 (S.hi i a0) ci ihi
  have hsup : S.sup i (S.packA i a0) cfS ciS =
      S.packW i (PureIW.iwSup S.stage S.A S.kf S.rf S.hi S.B S.ri i a0 cf ci) := by
    unfold sup; dsimp only; congr 1
    have hgen : ∀ (ax : S.A i) (hax : ax = a0) (hpu : S.packA i a0 = S.packA i ax),
        PureIW.iwSup S.stage S.A S.kf S.rf S.hi S.B S.ri i ax
          (S.cfToPure (S.rf i ax) (S.kf i ax) (S.castCF i hpu cfS))
          (S.ciToPure i ax (S.hi i ax) (S.castCI i hpu ciS)) =
        PureIW.iwSup S.stage S.A S.kf S.rf S.hi S.B S.ri i a0 cf ci := by
      rintro _ rfl _
      simp only [castCF, castCI]
      rw [S.cfToPure_fromPure, S.ciToPure_fromPure]
    exact hgen _ (S.hA_up i a0) _
  hsup ▸ step i (S.packA i a0) cfS ciS ihfS ihiS

def iwRec (S : IWCoreSpec.{uA, uB}) {w : Nat} (hw : w < 3)
    (P : (i : S.I) → (S.semW i).Dom → SemTy) (hP : ∀ i x, (P i x).level = w)
    (step : ∀ (i : S.I) (a : (S.semA i).Dom)
      (cf : (S.childrenFin (S.trf i a) (S.tkf i a)).Dom)
      (ci : (S.childrenInf i a (S.thi i a)).Dom),
      (S.ihFin hw P hP (S.trf i a) (S.tkf i a) cf).Dom →
      (S.ihInf hw P i a (S.thi i a) ci).Dom →
      (P i (S.sup i a cf ci)).Dom)
    (i : S.I) (x : (S.semW i).Dom) : (P i x).Dom :=
  S.hW_pu i x ▸ PureIW.iwRec S.stage S.A S.kf S.rf S.hi S.B S.ri
    (fun j y => (P j (S.packW j y)).Dom) (S.mkStepP hw P hP step) i (S.unpackW i x)

private theorem step_congr (S : IWCoreSpec.{uA, uB}) {w : Nat} (hw : w < 3)
    (P : (i : S.I) → (S.semW i).Dom → SemTy) (hP : ∀ i x, (P i x).level = w)
    (step : ∀ (i : S.I) (a : (S.semA i).Dom)
      (cf : (S.childrenFin (S.trf i a) (S.tkf i a)).Dom)
      (ci : (S.childrenInf i a (S.thi i a)).Dom),
      (S.ihFin hw P hP (S.trf i a) (S.tkf i a) cf).Dom →
      (S.ihInf hw P i a (S.thi i a) ci).Dom →
      (P i (S.sup i a cf ci)).Dom)
    (i : S.I)
    {a1 a2 : (S.semA i).Dom} (ha : a1 = a2)
    {cf1 : (S.childrenFin (S.trf i a1) (S.tkf i a1)).Dom}
    {cf2 : (S.childrenFin (S.trf i a2) (S.tkf i a2)).Dom} (hcf : HEq cf1 cf2)
    {ci1 : (S.childrenInf i a1 (S.thi i a1)).Dom}
    {ci2 : (S.childrenInf i a2 (S.thi i a2)).Dom} (hci : HEq ci1 ci2)
    {hf1 : (S.ihFin hw P hP (S.trf i a1) (S.tkf i a1) cf1).Dom}
    {hf2 : (S.ihFin hw P hP (S.trf i a2) (S.tkf i a2) cf2).Dom} (hhf : HEq hf1 hf2)
    {hi1 : (S.ihInf hw P i a1 (S.thi i a1) ci1).Dom}
    {hi2 : (S.ihInf hw P i a2 (S.thi i a2) ci2).Dom} (hhi : HEq hi1 hi2)
    {x : (S.semW i).Dom} (hs1 : S.sup i a1 cf1 ci1 = x) (hs2 : S.sup i a2 cf2 ci2 = x) :
    hs1 ▸ step i a1 cf1 ci1 hf1 hi1 = hs2 ▸ step i a2 cf2 ci2 hf2 hi2 := by
  subst ha; cases eq_of_heq hcf; cases eq_of_heq hci; cases eq_of_heq hhf; cases eq_of_heq hhi; rfl

theorem iwRec_sup (S : IWCoreSpec.{uA, uB}) {w : Nat} (hw : w < 3)
    (P : (i : S.I) → (S.semW i).Dom → SemTy) (hP : ∀ i x, (P i x).level = w)
    (step : ∀ (i : S.I) (a : (S.semA i).Dom)
      (cf : (S.childrenFin (S.trf i a) (S.tkf i a)).Dom)
      (ci : (S.childrenInf i a (S.thi i a)).Dom),
      (S.ihFin hw P hP (S.trf i a) (S.tkf i a) cf).Dom →
      (S.ihInf hw P i a (S.thi i a) ci).Dom →
      (P i (S.sup i a cf ci)).Dom)
    (i : S.I) (a : (S.semA i).Dom)
    (cf : (S.childrenFin (S.trf i a) (S.tkf i a)).Dom)
    (ci : (S.childrenInf i a (S.thi i a)).Dom) :
    S.iwRec hw P hP step i (S.sup i a cf ci) =
      step i a cf ci
        (S.mapIHFin hw P hP (S.iwRec hw P hP step) (S.trf i a) (S.tkf i a) cf)
        (S.mapIHInf hw P hP (S.iwRec hw P hP step) i a (S.thi i a) ci) := by
  have hrec_pack : ∀ j y,
      PureIW.iwRec S.stage S.A S.kf S.rf S.hi S.B S.ri
        (fun j y => (P j (S.packW j y)).Dom) (S.mkStepP hw P hP step) j y =
      S.iwRec hw P hP step j (S.packW j y) := by
    intro j y; unfold iwRec
    have hgen : ∀ (y1 : S.PureW j) (hy : y1 = y) (hp : S.packW j y1 = S.packW j y)
        (v : ∀ z, (P j (S.packW j z)).Dom), v y = hp ▸ v y1 := by rintro _ rfl _ _; rfl
    exact hgen (S.unpackW j (S.packW j y)) (S.hW_up j y) _ _
  have hfun : ∀ (Q : ∀ j, S.PureW j → Prop),
      (fun j y (_ : Q j y) =>
        PureIW.iwRec S.stage S.A S.kf S.rf S.hi S.B S.ri
          (fun j y => (P j (S.packW j y)).Dom) (S.mkStepP hw P hP step) j y) =
      (fun j y (_ : Q j y) => S.iwRec hw P hP step j (S.packW j y)) := by
    intro Q; funext j y _; exact hrec_pack j y
  let a0 := S.unpackA i a
  have ha : S.packA i a0 = a := S.hA_pu i a
  have hcf_eq : S.cfFromPure (S.rf i a0) (S.kf i a0) (S.cfToPure (S.rf i a0) (S.kf i a0) (S.castCF i ha.symm cf)) =
      S.castCF i ha.symm cf := S.cfFromPure_toPure _ _ _
  have hcf_heq : HEq (S.cfFromPure (S.rf i a0) (S.kf i a0) (S.cfToPure (S.rf i a0) (S.kf i a0) (S.castCF i ha.symm cf))) cf :=
    HEq.trans (heq_of_eq hcf_eq) (S.castCF_heq i ha.symm cf)
  have hci_eq : S.ciFromPure i a0 (S.hi i a0) (S.ciToPure i a0 (S.hi i a0) (S.castCI i ha.symm ci)) =
      S.castCI i ha.symm ci := S.ciFromPure_toPure i a0 _ _
  have hci_heq : HEq (S.ciFromPure i a0 (S.hi i a0) (S.ciToPure i a0 (S.hi i a0) (S.castCI i ha.symm ci))) ci :=
    HEq.trans (heq_of_eq hci_eq) (S.castCI_heq i ha.symm ci)
  unfold sup
  dsimp only
  rw [← hrec_pack, PureIW.iwRec_sup, hfun, hfun]
  unfold mkStepP
  dsimp only
  refine S.step_congr hw P hP step i ha hcf_heq hci_heq ?hhf ?hhi _ rfl
  · rw [S.ihFinFromPure_map]
    have hmap : ∀ {a1 a2 : (S.semA i).Dom} (ha1 : a1 = a2)
        {c1 : (S.childrenFin (S.trf i a1) (S.tkf i a1)).Dom}
        {c2 : (S.childrenFin (S.trf i a2) (S.tkf i a2)).Dom} (hc : HEq c1 c2),
        HEq (S.mapIHFin hw P hP (S.iwRec hw P hP step) (S.trf i a1) (S.tkf i a1) c1)
            (S.mapIHFin hw P hP (S.iwRec hw P hP step) (S.trf i a2) (S.tkf i a2) c2) := by
      rintro _ _ rfl _ _ hc; cases eq_of_heq hc; rfl
    exact hmap ha hcf_heq
  · rw [S.ihInfFromPure_map]
    have hmap : ∀ {a1 a2 : (S.semA i).Dom} (ha1 : a1 = a2)
        {c1 : (S.childrenInf i a1 (S.thi i a1)).Dom}
        {c2 : (S.childrenInf i a2 (S.thi i a2)).Dom} (hc : HEq c1 c2),
        HEq (S.mapIHInf hw P hP (S.iwRec hw P hP step) i a1 (S.thi i a1) c1)
            (S.mapIHInf hw P hP (S.iwRec hw P hP step) i a2 (S.thi i a2) c2) := by
      rintro _ _ rfl _ _ hc; cases eq_of_heq hc; rfl
    exact hmap ha hci_heq

end IWCoreSpec

/-! ### 9-Case `IWBundle` Instantiation (`(uA, uB) ∈ {0, 1, 2}²`) -/

structure IWBundle : Type 5 where
  stage   : Stage
  uI      : Nat
  uA      : Nat
  uB      : Nat
  huI     : uI ≤ 3
  huA     : uA < 3
  huB     : uB < 3
  TI      : SemTy
  hTI     : TI.level = uI
  TA      : TI.Dom → SemTy
  hTA     : ∀ i, (TA i).level = uA
  tkf     : (i : TI.Dom) → (TA i).Dom → Nat
  trf     : (i : TI.Dom) → (TA i).Dom → Nat → TI.Dom
  thi     : (i : TI.Dom) → (TA i).Dom → Bool
  TB      : (i : TI.Dom) → (TA i).Dom → SemTy
  hTB     : ∀ i a, (TB i a).level = uB
  tri     : (i : TI.Dom) → (a : (TA i).Dom) → (TB i a).Dom → TI.Dom

namespace IWBundle

private def core00 (stage : Stage) (TI : SemTy) (TA : TI.Dom → SemTy) (hTA : ∀ i, (TA i).level = 0)
    (tkf : (i : TI.Dom) → (TA i).Dom → Nat) (trf : (i : TI.Dom) → (TA i).Dom → Nat → TI.Dom)
    (thi : (i : TI.Dom) → (TA i).Dom → Bool) (TB : (i : TI.Dom) → (TA i).Dom → SemTy)
    (hTB : ∀ i a, (TB i a).level = 0) (tri : (i : TI.Dom) → (a : (TA i).Dom) → (TB i a).Dom → TI.Dom) :
    IWCoreSpec.{0, 0} where
  I := TI.Dom; stage := stage; uA0 := 0; uB0 := 0; huA0 := (by omega); huB0 := (by omega)
  semA := TA; hsemA := hTA; A := fun j => (TA j).as0
  packA := fun j => ofAs0 (hTA j); unpackA := fun j => toAs0 (hTA j)
  hA_up := fun j => toAs0_ofAs0 (hTA j); hA_pu := fun j => ofAs0_toAs0 (hTA j)
  tkf := tkf; trf := trf; thi := thi
  semB := TB; hsemB := hTB; B := fun j a => (TB j (ofAs0 (hTA j) a)).as0
  packB := fun j a => ofAs0 (hTB j _); unpackB := fun j a => toAs0 (hTB j _)
  hB_up := fun j a => toAs0_ofAs0 (hTB j _); hB_pu := fun j a => ofAs0_toAs0 (hTB j _)
  tri := tri
  semW := fun i => .t0 (PureIW.IWVal.{4, 0, 0} stage
    (fun j => (TA j).as0) (fun j a => tkf j (ofAs0 (hTA j) a))
    (fun j a n => trf j (ofAs0 (hTA j) a) n) (fun j a => thi j (ofAs0 (hTA j) a))
    (fun j a => (TB j (ofAs0 (hTA j) a)).as0)
    (fun j a b => tri j (ofAs0 (hTA j) a) (ofAs0 (hTB j _) b)) i)
  hsemW := fun _ => rfl; packW := fun _ x => ULift.up x; unpackW := fun _ x => x.down
  hW_up := fun _ _ => rfl; hW_pu := fun _ _ => rfl

private def core01 (stage : Stage) (TI : SemTy) (TA : TI.Dom → SemTy) (hTA : ∀ i, (TA i).level = 0)
    (tkf : (i : TI.Dom) → (TA i).Dom → Nat) (trf : (i : TI.Dom) → (TA i).Dom → Nat → TI.Dom)
    (thi : (i : TI.Dom) → (TA i).Dom → Bool) (TB : (i : TI.Dom) → (TA i).Dom → SemTy)
    (hTB : ∀ i a, (TB i a).level = 1) (tri : (i : TI.Dom) → (a : (TA i).Dom) → (TB i a).Dom → TI.Dom) :
    IWCoreSpec.{0, 1} where
  I := TI.Dom; stage := stage; uA0 := 0; uB0 := 1; huA0 := (by omega); huB0 := (by omega)
  semA := TA; hsemA := hTA; A := fun j => (TA j).as0
  packA := fun j => ofAs0 (hTA j); unpackA := fun j => toAs0 (hTA j)
  hA_up := fun j => toAs0_ofAs0 (hTA j); hA_pu := fun j => ofAs0_toAs0 (hTA j)
  tkf := tkf; trf := trf; thi := thi
  semB := TB; hsemB := hTB; B := fun j a => (TB j (ofAs0 (hTA j) a)).as1
  packB := fun j a => ofAs1 (hTB j _); unpackB := fun j a => toAs1 (hTB j _)
  hB_up := fun j a => toAs1_ofAs1 (hTB j _); hB_pu := fun j a => ofAs1_toAs1 (hTB j _)
  tri := tri
  semW := fun i => .t1 (PureIW.IWVal.{4, 0, 1} stage
    (fun j => (TA j).as0) (fun j a => tkf j (ofAs0 (hTA j) a))
    (fun j a n => trf j (ofAs0 (hTA j) a) n) (fun j a => thi j (ofAs0 (hTA j) a))
    (fun j a => (TB j (ofAs0 (hTA j) a)).as1)
    (fun j a b => tri j (ofAs0 (hTA j) a) (ofAs1 (hTB j _) b)) i)
  hsemW := fun _ => rfl; packW := fun _ x => ULift.up x; unpackW := fun _ x => x.down
  hW_up := fun _ _ => rfl; hW_pu := fun _ _ => rfl

private def core02 (stage : Stage) (TI : SemTy) (TA : TI.Dom → SemTy) (hTA : ∀ i, (TA i).level = 0)
    (tkf : (i : TI.Dom) → (TA i).Dom → Nat) (trf : (i : TI.Dom) → (TA i).Dom → Nat → TI.Dom)
    (thi : (i : TI.Dom) → (TA i).Dom → Bool) (TB : (i : TI.Dom) → (TA i).Dom → SemTy)
    (hTB : ∀ i a, (TB i a).level = 2) (tri : (i : TI.Dom) → (a : (TA i).Dom) → (TB i a).Dom → TI.Dom) :
    IWCoreSpec.{0, 2} where
  I := TI.Dom; stage := stage; uA0 := 0; uB0 := 2; huA0 := (by omega); huB0 := (by omega)
  semA := TA; hsemA := hTA; A := fun j => (TA j).as0
  packA := fun j => ofAs0 (hTA j); unpackA := fun j => toAs0 (hTA j)
  hA_up := fun j => toAs0_ofAs0 (hTA j); hA_pu := fun j => ofAs0_toAs0 (hTA j)
  tkf := tkf; trf := trf; thi := thi
  semB := TB; hsemB := hTB; B := fun j a => (TB j (ofAs0 (hTA j) a)).as2
  packB := fun j a => ofAs2 (hTB j _); unpackB := fun j a => toAs2 (hTB j _)
  hB_up := fun j a => toAs2_ofAs2 (hTB j _); hB_pu := fun j a => ofAs2_toAs2 (hTB j _)
  tri := tri
  semW := fun i => .t2 (PureIW.IWVal.{4, 0, 2} stage
    (fun j => (TA j).as0) (fun j a => tkf j (ofAs0 (hTA j) a))
    (fun j a n => trf j (ofAs0 (hTA j) a) n) (fun j a => thi j (ofAs0 (hTA j) a))
    (fun j a => (TB j (ofAs0 (hTA j) a)).as2)
    (fun j a b => tri j (ofAs0 (hTA j) a) (ofAs2 (hTB j _) b)) i)
  hsemW := fun _ => rfl; packW := fun _ x => ULift.up x; unpackW := fun _ x => x.down
  hW_up := fun _ _ => rfl; hW_pu := fun _ _ => rfl

private def core10 (stage : Stage) (TI : SemTy) (TA : TI.Dom → SemTy) (hTA : ∀ i, (TA i).level = 1)
    (tkf : (i : TI.Dom) → (TA i).Dom → Nat) (trf : (i : TI.Dom) → (TA i).Dom → Nat → TI.Dom)
    (thi : (i : TI.Dom) → (TA i).Dom → Bool) (TB : (i : TI.Dom) → (TA i).Dom → SemTy)
    (hTB : ∀ i a, (TB i a).level = 0) (tri : (i : TI.Dom) → (a : (TA i).Dom) → (TB i a).Dom → TI.Dom) :
    IWCoreSpec.{1, 0} where
  I := TI.Dom; stage := stage; uA0 := 1; uB0 := 0; huA0 := (by omega); huB0 := (by omega)
  semA := TA; hsemA := hTA; A := fun j => (TA j).as1
  packA := fun j => ofAs1 (hTA j); unpackA := fun j => toAs1 (hTA j)
  hA_up := fun j => toAs1_ofAs1 (hTA j); hA_pu := fun j => ofAs1_toAs1 (hTA j)
  tkf := tkf; trf := trf; thi := thi
  semB := TB; hsemB := hTB; B := fun j a => (TB j (ofAs1 (hTA j) a)).as0
  packB := fun j a => ofAs0 (hTB j _); unpackB := fun j a => toAs0 (hTB j _)
  hB_up := fun j a => toAs0_ofAs0 (hTB j _); hB_pu := fun j a => ofAs0_toAs0 (hTB j _)
  tri := tri
  semW := fun i => .t1 (PureIW.IWVal.{4, 1, 0} stage
    (fun j => (TA j).as1) (fun j a => tkf j (ofAs1 (hTA j) a))
    (fun j a n => trf j (ofAs1 (hTA j) a) n) (fun j a => thi j (ofAs1 (hTA j) a))
    (fun j a => (TB j (ofAs1 (hTA j) a)).as0)
    (fun j a b => tri j (ofAs1 (hTA j) a) (ofAs0 (hTB j _) b)) i)
  hsemW := fun _ => rfl; packW := fun _ x => ULift.up x; unpackW := fun _ x => x.down
  hW_up := fun _ _ => rfl; hW_pu := fun _ _ => rfl

private def core11 (stage : Stage) (TI : SemTy) (TA : TI.Dom → SemTy) (hTA : ∀ i, (TA i).level = 1)
    (tkf : (i : TI.Dom) → (TA i).Dom → Nat) (trf : (i : TI.Dom) → (TA i).Dom → Nat → TI.Dom)
    (thi : (i : TI.Dom) → (TA i).Dom → Bool) (TB : (i : TI.Dom) → (TA i).Dom → SemTy)
    (hTB : ∀ i a, (TB i a).level = 1) (tri : (i : TI.Dom) → (a : (TA i).Dom) → (TB i a).Dom → TI.Dom) :
    IWCoreSpec.{1, 1} where
  I := TI.Dom; stage := stage; uA0 := 1; uB0 := 1; huA0 := (by omega); huB0 := (by omega)
  semA := TA; hsemA := hTA; A := fun j => (TA j).as1
  packA := fun j => ofAs1 (hTA j); unpackA := fun j => toAs1 (hTA j)
  hA_up := fun j => toAs1_ofAs1 (hTA j); hA_pu := fun j => ofAs1_toAs1 (hTA j)
  tkf := tkf; trf := trf; thi := thi
  semB := TB; hsemB := hTB; B := fun j a => (TB j (ofAs1 (hTA j) a)).as1
  packB := fun j a => ofAs1 (hTB j _); unpackB := fun j a => toAs1 (hTB j _)
  hB_up := fun j a => toAs1_ofAs1 (hTB j _); hB_pu := fun j a => ofAs1_toAs1 (hTB j _)
  tri := tri
  semW := fun i => .t1 (PureIW.IWVal.{4, 1, 1} stage
    (fun j => (TA j).as1) (fun j a => tkf j (ofAs1 (hTA j) a))
    (fun j a n => trf j (ofAs1 (hTA j) a) n) (fun j a => thi j (ofAs1 (hTA j) a))
    (fun j a => (TB j (ofAs1 (hTA j) a)).as1)
    (fun j a b => tri j (ofAs1 (hTA j) a) (ofAs1 (hTB j _) b)) i)
  hsemW := fun _ => rfl; packW := fun _ x => ULift.up x; unpackW := fun _ x => x.down
  hW_up := fun _ _ => rfl; hW_pu := fun _ _ => rfl

private def core12 (stage : Stage) (TI : SemTy) (TA : TI.Dom → SemTy) (hTA : ∀ i, (TA i).level = 1)
    (tkf : (i : TI.Dom) → (TA i).Dom → Nat) (trf : (i : TI.Dom) → (TA i).Dom → Nat → TI.Dom)
    (thi : (i : TI.Dom) → (TA i).Dom → Bool) (TB : (i : TI.Dom) → (TA i).Dom → SemTy)
    (hTB : ∀ i a, (TB i a).level = 2) (tri : (i : TI.Dom) → (a : (TA i).Dom) → (TB i a).Dom → TI.Dom) :
    IWCoreSpec.{1, 2} where
  I := TI.Dom; stage := stage; uA0 := 1; uB0 := 2; huA0 := (by omega); huB0 := (by omega)
  semA := TA; hsemA := hTA; A := fun j => (TA j).as1
  packA := fun j => ofAs1 (hTA j); unpackA := fun j => toAs1 (hTA j)
  hA_up := fun j => toAs1_ofAs1 (hTA j); hA_pu := fun j => ofAs1_toAs1 (hTA j)
  tkf := tkf; trf := trf; thi := thi
  semB := TB; hsemB := hTB; B := fun j a => (TB j (ofAs1 (hTA j) a)).as2
  packB := fun j a => ofAs2 (hTB j _); unpackB := fun j a => toAs2 (hTB j _)
  hB_up := fun j a => toAs2_ofAs2 (hTB j _); hB_pu := fun j a => ofAs2_toAs2 (hTB j _)
  tri := tri
  semW := fun i => .t2 (PureIW.IWVal.{4, 1, 2} stage
    (fun j => (TA j).as1) (fun j a => tkf j (ofAs1 (hTA j) a))
    (fun j a n => trf j (ofAs1 (hTA j) a) n) (fun j a => thi j (ofAs1 (hTA j) a))
    (fun j a => (TB j (ofAs1 (hTA j) a)).as2)
    (fun j a b => tri j (ofAs1 (hTA j) a) (ofAs2 (hTB j _) b)) i)
  hsemW := fun _ => rfl; packW := fun _ x => ULift.up x; unpackW := fun _ x => x.down
  hW_up := fun _ _ => rfl; hW_pu := fun _ _ => rfl

private def core20 (stage : Stage) (TI : SemTy) (TA : TI.Dom → SemTy) (hTA : ∀ i, (TA i).level = 2)
    (tkf : (i : TI.Dom) → (TA i).Dom → Nat) (trf : (i : TI.Dom) → (TA i).Dom → Nat → TI.Dom)
    (thi : (i : TI.Dom) → (TA i).Dom → Bool) (TB : (i : TI.Dom) → (TA i).Dom → SemTy)
    (hTB : ∀ i a, (TB i a).level = 0) (tri : (i : TI.Dom) → (a : (TA i).Dom) → (TB i a).Dom → TI.Dom) :
    IWCoreSpec.{2, 0} where
  I := TI.Dom; stage := stage; uA0 := 2; uB0 := 0; huA0 := (by omega); huB0 := (by omega)
  semA := TA; hsemA := hTA; A := fun j => (TA j).as2
  packA := fun j => ofAs2 (hTA j); unpackA := fun j => toAs2 (hTA j)
  hA_up := fun j => toAs2_ofAs2 (hTA j); hA_pu := fun j => ofAs2_toAs2 (hTA j)
  tkf := tkf; trf := trf; thi := thi
  semB := TB; hsemB := hTB; B := fun j a => (TB j (ofAs2 (hTA j) a)).as0
  packB := fun j a => ofAs0 (hTB j _); unpackB := fun j a => toAs0 (hTB j _)
  hB_up := fun j a => toAs0_ofAs0 (hTB j _); hB_pu := fun j a => ofAs0_toAs0 (hTB j _)
  tri := tri
  semW := fun i => .t2 (PureIW.IWVal.{4, 2, 0} stage
    (fun j => (TA j).as2) (fun j a => tkf j (ofAs2 (hTA j) a))
    (fun j a n => trf j (ofAs2 (hTA j) a) n) (fun j a => thi j (ofAs2 (hTA j) a))
    (fun j a => (TB j (ofAs2 (hTA j) a)).as0)
    (fun j a b => tri j (ofAs2 (hTA j) a) (ofAs0 (hTB j _) b)) i)
  hsemW := fun _ => rfl; packW := fun _ x => ULift.up x; unpackW := fun _ x => x.down
  hW_up := fun _ _ => rfl; hW_pu := fun _ _ => rfl

private def core21 (stage : Stage) (TI : SemTy) (TA : TI.Dom → SemTy) (hTA : ∀ i, (TA i).level = 2)
    (tkf : (i : TI.Dom) → (TA i).Dom → Nat) (trf : (i : TI.Dom) → (TA i).Dom → Nat → TI.Dom)
    (thi : (i : TI.Dom) → (TA i).Dom → Bool) (TB : (i : TI.Dom) → (TA i).Dom → SemTy)
    (hTB : ∀ i a, (TB i a).level = 1) (tri : (i : TI.Dom) → (a : (TA i).Dom) → (TB i a).Dom → TI.Dom) :
    IWCoreSpec.{2, 1} where
  I := TI.Dom; stage := stage; uA0 := 2; uB0 := 1; huA0 := (by omega); huB0 := (by omega)
  semA := TA; hsemA := hTA; A := fun j => (TA j).as2
  packA := fun j => ofAs2 (hTA j); unpackA := fun j => toAs2 (hTA j)
  hA_up := fun j => toAs2_ofAs2 (hTA j); hA_pu := fun j => ofAs2_toAs2 (hTA j)
  tkf := tkf; trf := trf; thi := thi
  semB := TB; hsemB := hTB; B := fun j a => (TB j (ofAs2 (hTA j) a)).as1
  packB := fun j a => ofAs1 (hTB j _); unpackB := fun j a => toAs1 (hTB j _)
  hB_up := fun j a => toAs1_ofAs1 (hTB j _); hB_pu := fun j a => ofAs1_toAs1 (hTB j _)
  tri := tri
  semW := fun i => .t2 (PureIW.IWVal.{4, 2, 1} stage
    (fun j => (TA j).as2) (fun j a => tkf j (ofAs2 (hTA j) a))
    (fun j a n => trf j (ofAs2 (hTA j) a) n) (fun j a => thi j (ofAs2 (hTA j) a))
    (fun j a => (TB j (ofAs2 (hTA j) a)).as1)
    (fun j a b => tri j (ofAs2 (hTA j) a) (ofAs1 (hTB j _) b)) i)
  hsemW := fun _ => rfl; packW := fun _ x => ULift.up x; unpackW := fun _ x => x.down
  hW_up := fun _ _ => rfl; hW_pu := fun _ _ => rfl

private def core22 (stage : Stage) (TI : SemTy) (TA : TI.Dom → SemTy) (hTA : ∀ i, (TA i).level = 2)
    (tkf : (i : TI.Dom) → (TA i).Dom → Nat) (trf : (i : TI.Dom) → (TA i).Dom → Nat → TI.Dom)
    (thi : (i : TI.Dom) → (TA i).Dom → Bool) (TB : (i : TI.Dom) → (TA i).Dom → SemTy)
    (hTB : ∀ i a, (TB i a).level = 2) (tri : (i : TI.Dom) → (a : (TA i).Dom) → (TB i a).Dom → TI.Dom) :
    IWCoreSpec.{2, 2} where
  I := TI.Dom; stage := stage; uA0 := 2; uB0 := 2; huA0 := (by omega); huB0 := (by omega)
  semA := TA; hsemA := hTA; A := fun j => (TA j).as2
  packA := fun j => ofAs2 (hTA j); unpackA := fun j => toAs2 (hTA j)
  hA_up := fun j => toAs2_ofAs2 (hTA j); hA_pu := fun j => ofAs2_toAs2 (hTA j)
  tkf := tkf; trf := trf; thi := thi
  semB := TB; hsemB := hTB; B := fun j a => (TB j (ofAs2 (hTA j) a)).as2
  packB := fun j a => ofAs2 (hTB j _); unpackB := fun j a => toAs2 (hTB j _)
  hB_up := fun j a => toAs2_ofAs2 (hTB j _); hB_pu := fun j a => ofAs2_toAs2 (hTB j _)
  tri := tri
  semW := fun i => .t2 (PureIW.IWVal.{4, 2, 2} stage
    (fun j => (TA j).as2) (fun j a => tkf j (ofAs2 (hTA j) a))
    (fun j a n => trf j (ofAs2 (hTA j) a) n) (fun j a => thi j (ofAs2 (hTA j) a))
    (fun j a => (TB j (ofAs2 (hTA j) a)).as2)
    (fun j a b => tri j (ofAs2 (hTA j) a) (ofAs2 (hTB j _) b)) i)
  hsemW := fun _ => rfl; packW := fun _ x => ULift.up x; unpackW := fun _ x => x.down
  hW_up := fun _ _ => rfl; hW_pu := fun _ _ => rfl

def semIWType : (B : IWBundle) → B.TI.Dom → SemTy
  | ⟨stage, _, 0, 0, _, _, _, TI, _, TA, hTA, tkf, trf, thi, TB, hTB, tri⟩ =>
      (core00 stage TI TA hTA tkf trf thi TB hTB tri).semW
  | ⟨stage, _, 0, 1, _, _, _, TI, _, TA, hTA, tkf, trf, thi, TB, hTB, tri⟩ =>
      (core01 stage TI TA hTA tkf trf thi TB hTB tri).semW
  | ⟨stage, _, 0, 2, _, _, _, TI, _, TA, hTA, tkf, trf, thi, TB, hTB, tri⟩ =>
      (core02 stage TI TA hTA tkf trf thi TB hTB tri).semW
  | ⟨stage, _, 1, 0, _, _, _, TI, _, TA, hTA, tkf, trf, thi, TB, hTB, tri⟩ =>
      (core10 stage TI TA hTA tkf trf thi TB hTB tri).semW
  | ⟨stage, _, 1, 1, _, _, _, TI, _, TA, hTA, tkf, trf, thi, TB, hTB, tri⟩ =>
      (core11 stage TI TA hTA tkf trf thi TB hTB tri).semW
  | ⟨stage, _, 1, 2, _, _, _, TI, _, TA, hTA, tkf, trf, thi, TB, hTB, tri⟩ =>
      (core12 stage TI TA hTA tkf trf thi TB hTB tri).semW
  | ⟨stage, _, 2, 0, _, _, _, TI, _, TA, hTA, tkf, trf, thi, TB, hTB, tri⟩ =>
      (core20 stage TI TA hTA tkf trf thi TB hTB tri).semW
  | ⟨stage, _, 2, 1, _, _, _, TI, _, TA, hTA, tkf, trf, thi, TB, hTB, tri⟩ =>
      (core21 stage TI TA hTA tkf trf thi TB hTB tri).semW
  | ⟨stage, _, 2, 2, _, _, _, TI, _, TA, hTA, tkf, trf, thi, TB, hTB, tri⟩ =>
      (core22 stage TI TA hTA tkf trf thi TB hTB tri).semW
  | ⟨_, _, _ + 3, _, _, huA, _, _, _, _, _, _, _, _, _, _, _⟩ => absurd huA (by omega)
  | ⟨_, _, _, _ + 3, _, _, huB, _, _, _, _, _, _, _, _, _, _⟩ => absurd huB (by omega)

theorem semIWType_level (B : IWBundle) (i : B.TI.Dom) :
    (B.semIWType i).level = max B.uA B.uB := by
  rcases B with ⟨stage, uI, uA, uB, huI, huA, huB, TI, hTI, TA, hTA, tkf, trf, thi, TB, hTB, tri⟩
  rcases uA with _ | _ | _ | uA <;> rcases uB with _ | _ | _ | uB <;> first | rfl | omega

abbrev huW (B : IWBundle) : max B.uA B.uB ≤ 3 := by
  have := B.huA; have := B.huB; omega

abbrev semChildrenFin (B : IWBundle) : (Nat → B.TI.Dom) → Nat → SemTy :=
  iwChildrenFin B.stage (max B.uA B.uB) B.semIWType B.semIWType_level

abbrev semChildrenInf (B : IWBundle) : (i : B.TI.Dom) → (B.TA i).Dom → Bool → SemTy :=
  iwChildrenInf B.stage B.uB (max B.uA B.uB) B.TA B.TB B.hTB B.tri B.semIWType

abbrev semIHFin (B : IWBundle) {w : Nat} (hw : w < 3)
    (P : (i : B.TI.Dom) → (B.semIWType i).Dom → SemTy) (hP : ∀ i x, (P i x).level = w) :
    (r : Nat → B.TI.Dom) → (n : Nat) → (B.semChildrenFin r n).Dom → SemTy :=
  iwIHFin B.stage B.huW B.semIWType B.semIWType_level hw P hP

abbrev semIHInf (B : IWBundle) {w : Nat} (hw : w < 3)
    (P : (i : B.TI.Dom) → (B.semIWType i).Dom → SemTy) :
    (i : B.TI.Dom) → (a : (B.TA i).Dom) → (b0 : Bool) → (B.semChildrenInf i a b0).Dom → SemTy :=
  iwIHInf B.stage B.huB B.huW B.TA B.TB B.hTB B.tri B.semIWType B.semIWType_level hw P

abbrev mapIHFin (B : IWBundle) {w : Nat} (hw : w < 3)
    (P : (i : B.TI.Dom) → (B.semIWType i).Dom → SemTy) (hP : ∀ i x, (P i x).level = w)
    (f : ∀ j (x : (B.semIWType j).Dom), (P j x).Dom) :
    (r : Nat → B.TI.Dom) → (n : Nat) → (cf : (B.semChildrenFin r n).Dom) → (B.semIHFin hw P hP r n cf).Dom :=
  iwMapIHFin B.stage B.huW B.semIWType B.semIWType_level hw P hP f

abbrev mapIHInf (B : IWBundle) {w : Nat} (hw : w < 3)
    (P : (i : B.TI.Dom) → (B.semIWType i).Dom → SemTy) (hP : ∀ i x, (P i x).level = w)
    (f : ∀ j (x : (B.semIWType j).Dom), (P j x).Dom) :
    (i : B.TI.Dom) → (a : (B.TA i).Dom) → (b0 : Bool) → (ci : (B.semChildrenInf i a b0).Dom) →
      (B.semIHInf hw P i a b0 ci).Dom :=
  iwMapIHInf B.stage B.huB B.huW B.TA B.TB B.hTB B.tri B.semIWType B.semIWType_level hw P hP f

def iwSup : (B : IWBundle) → (i : B.TI.Dom) → (a : (B.TA i).Dom) →
    (B.semChildrenFin (B.trf i a) (B.tkf i a)).Dom →
    (B.semChildrenInf i a (B.thi i a)).Dom → (B.semIWType i).Dom
  | ⟨stage, _, 0, 0, _, _, _, TI, _, TA, hTA, tkf, trf, thi, TB, hTB, tri⟩ =>
      (core00 stage TI TA hTA tkf trf thi TB hTB tri).sup
  | ⟨stage, _, 0, 1, _, _, _, TI, _, TA, hTA, tkf, trf, thi, TB, hTB, tri⟩ =>
      (core01 stage TI TA hTA tkf trf thi TB hTB tri).sup
  | ⟨stage, _, 0, 2, _, _, _, TI, _, TA, hTA, tkf, trf, thi, TB, hTB, tri⟩ =>
      (core02 stage TI TA hTA tkf trf thi TB hTB tri).sup
  | ⟨stage, _, 1, 0, _, _, _, TI, _, TA, hTA, tkf, trf, thi, TB, hTB, tri⟩ =>
      (core10 stage TI TA hTA tkf trf thi TB hTB tri).sup
  | ⟨stage, _, 1, 1, _, _, _, TI, _, TA, hTA, tkf, trf, thi, TB, hTB, tri⟩ =>
      (core11 stage TI TA hTA tkf trf thi TB hTB tri).sup
  | ⟨stage, _, 1, 2, _, _, _, TI, _, TA, hTA, tkf, trf, thi, TB, hTB, tri⟩ =>
      (core12 stage TI TA hTA tkf trf thi TB hTB tri).sup
  | ⟨stage, _, 2, 0, _, _, _, TI, _, TA, hTA, tkf, trf, thi, TB, hTB, tri⟩ =>
      (core20 stage TI TA hTA tkf trf thi TB hTB tri).sup
  | ⟨stage, _, 2, 1, _, _, _, TI, _, TA, hTA, tkf, trf, thi, TB, hTB, tri⟩ =>
      (core21 stage TI TA hTA tkf trf thi TB hTB tri).sup
  | ⟨stage, _, 2, 2, _, _, _, TI, _, TA, hTA, tkf, trf, thi, TB, hTB, tri⟩ =>
      (core22 stage TI TA hTA tkf trf thi TB hTB tri).sup
  | ⟨_, _, _ + 3, _, _, huA, _, _, _, _, _, _, _, _, _, _, _⟩ => absurd huA (by omega)
  | ⟨_, _, _, _ + 3, _, _, huB, _, _, _, _, _, _, _, _, _, _⟩ => absurd huB (by omega)

def iwRec : (B : IWBundle) → {w : Nat} → (hw : w < 3) →
    (P : (i : B.TI.Dom) → (B.semIWType i).Dom → SemTy) → (hP : ∀ i x, (P i x).level = w) →
    (∀ (i : B.TI.Dom) (a : (B.TA i).Dom)
      (cf : (B.semChildrenFin (B.trf i a) (B.tkf i a)).Dom)
      (ci : (B.semChildrenInf i a (B.thi i a)).Dom),
      (B.semIHFin hw P hP (B.trf i a) (B.tkf i a) cf).Dom →
      (B.semIHInf hw P i a (B.thi i a) ci).Dom →
      (P i (B.iwSup i a cf ci)).Dom) →
    (i : B.TI.Dom) → (x : (B.semIWType i).Dom) → (P i x).Dom
  | ⟨stage, _, 0, 0, _, _, _, TI, _, TA, hTA, tkf, trf, thi, TB, hTB, tri⟩ =>
      (core00 stage TI TA hTA tkf trf thi TB hTB tri).iwRec
  | ⟨stage, _, 0, 1, _, _, _, TI, _, TA, hTA, tkf, trf, thi, TB, hTB, tri⟩ =>
      (core01 stage TI TA hTA tkf trf thi TB hTB tri).iwRec
  | ⟨stage, _, 0, 2, _, _, _, TI, _, TA, hTA, tkf, trf, thi, TB, hTB, tri⟩ =>
      (core02 stage TI TA hTA tkf trf thi TB hTB tri).iwRec
  | ⟨stage, _, 1, 0, _, _, _, TI, _, TA, hTA, tkf, trf, thi, TB, hTB, tri⟩ =>
      (core10 stage TI TA hTA tkf trf thi TB hTB tri).iwRec
  | ⟨stage, _, 1, 1, _, _, _, TI, _, TA, hTA, tkf, trf, thi, TB, hTB, tri⟩ =>
      (core11 stage TI TA hTA tkf trf thi TB hTB tri).iwRec
  | ⟨stage, _, 1, 2, _, _, _, TI, _, TA, hTA, tkf, trf, thi, TB, hTB, tri⟩ =>
      (core12 stage TI TA hTA tkf trf thi TB hTB tri).iwRec
  | ⟨stage, _, 2, 0, _, _, _, TI, _, TA, hTA, tkf, trf, thi, TB, hTB, tri⟩ =>
      (core20 stage TI TA hTA tkf trf thi TB hTB tri).iwRec
  | ⟨stage, _, 2, 1, _, _, _, TI, _, TA, hTA, tkf, trf, thi, TB, hTB, tri⟩ =>
      (core21 stage TI TA hTA tkf trf thi TB hTB tri).iwRec
  | ⟨stage, _, 2, 2, _, _, _, TI, _, TA, hTA, tkf, trf, thi, TB, hTB, tri⟩ =>
      (core22 stage TI TA hTA tkf trf thi TB hTB tri).iwRec
  | ⟨_, _, _ + 3, _, _, huA, _, _, _, _, _, _, _, _, _, _, _⟩ => absurd huA (by omega)
  | ⟨_, _, _, _ + 3, _, _, huB, _, _, _, _, _, _, _, _, _, _⟩ => absurd huB (by omega)

theorem iwRec_sup : ∀ (B : IWBundle) {w : Nat} (hw : w < 3)
    (P : (i : B.TI.Dom) → (B.semIWType i).Dom → SemTy) (hP : ∀ i x, (P i x).level = w)
    (step : ∀ (i : B.TI.Dom) (a : (B.TA i).Dom)
      (cf : (B.semChildrenFin (B.trf i a) (B.tkf i a)).Dom)
      (ci : (B.semChildrenInf i a (B.thi i a)).Dom),
      (B.semIHFin hw P hP (B.trf i a) (B.tkf i a) cf).Dom →
      (B.semIHInf hw P i a (B.thi i a) ci).Dom →
      (P i (B.iwSup i a cf ci)).Dom)
    (i : B.TI.Dom) (a : (B.TA i).Dom)
    (cf : (B.semChildrenFin (B.trf i a) (B.tkf i a)).Dom)
    (ci : (B.semChildrenInf i a (B.thi i a)).Dom),
    B.iwRec hw P hP step i (B.iwSup i a cf ci) =
      step i a cf ci
        (B.mapIHFin hw P hP (B.iwRec hw P hP step) (B.trf i a) (B.tkf i a) cf)
        (B.mapIHInf hw P hP (B.iwRec hw P hP step) i a (B.thi i a) ci)
  | ⟨stage, _, 0, 0, _, _, _, TI, _, TA, hTA, tkf, trf, thi, TB, hTB, tri⟩ =>
      (core00 stage TI TA hTA tkf trf thi TB hTB tri).iwRec_sup
  | ⟨stage, _, 0, 1, _, _, _, TI, _, TA, hTA, tkf, trf, thi, TB, hTB, tri⟩ =>
      (core01 stage TI TA hTA tkf trf thi TB hTB tri).iwRec_sup
  | ⟨stage, _, 0, 2, _, _, _, TI, _, TA, hTA, tkf, trf, thi, TB, hTB, tri⟩ =>
      (core02 stage TI TA hTA tkf trf thi TB hTB tri).iwRec_sup
  | ⟨stage, _, 1, 0, _, _, _, TI, _, TA, hTA, tkf, trf, thi, TB, hTB, tri⟩ =>
      (core10 stage TI TA hTA tkf trf thi TB hTB tri).iwRec_sup
  | ⟨stage, _, 1, 1, _, _, _, TI, _, TA, hTA, tkf, trf, thi, TB, hTB, tri⟩ =>
      (core11 stage TI TA hTA tkf trf thi TB hTB tri).iwRec_sup
  | ⟨stage, _, 1, 2, _, _, _, TI, _, TA, hTA, tkf, trf, thi, TB, hTB, tri⟩ =>
      (core12 stage TI TA hTA tkf trf thi TB hTB tri).iwRec_sup
  | ⟨stage, _, 2, 0, _, _, _, TI, _, TA, hTA, tkf, trf, thi, TB, hTB, tri⟩ =>
      (core20 stage TI TA hTA tkf trf thi TB hTB tri).iwRec_sup
  | ⟨stage, _, 2, 1, _, _, _, TI, _, TA, hTA, tkf, trf, thi, TB, hTB, tri⟩ =>
      (core21 stage TI TA hTA tkf trf thi TB hTB tri).iwRec_sup
  | ⟨stage, _, 2, 2, _, _, _, TI, _, TA, hTA, tkf, trf, thi, TB, hTB, tri⟩ =>
      (core22 stage TI TA hTA tkf trf thi TB hTB tri).iwRec_sup
  | ⟨_, _, _ + 3, _, _, huA, _, _, _, _, _, _, _, _, _, _, _⟩ => absurd huA (by omega)
  | ⟨_, _, _, _ + 3, _, _, huB, _, _, _, _, _, _, _, _, _, _⟩ => absurd huB (by omega)

end IWBundle

end Silicon2LTT.Model
