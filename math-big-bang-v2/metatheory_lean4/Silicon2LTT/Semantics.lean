import Silicon2LTT.Syntax
import Silicon2LTT.SiliconAxioms

/-!
# `Silicon2LTT.Semantics`: Constructive Large-Index Hybrid `PureIW` Semantic Engine

Provides the 100% constructive (zero `Classical.choice`, zero incomplete proofs, zero custom postulates)
semantic building blocks used by `Silicon2LTT.Soundness` to interpret `2LTT-SILICON-A`
directly into Lean 4's predicative type hierarchy (`Type 0..3`):

- `PureUnitAt.{u} stage` & `pureTtAt.{u} stage` matching `Tm.UnitAt` and `Tm.ttAt`
  definitionally for both `Stage.F` (`ULift.{u, 0} PUnit`) and `Stage.S`
  (`ULift.{u, 0} (PLift (PUnit.unit = PUnit.unit))`).
- **`PureIW.IWVal.{uI, uA, uB}`**: Constructive Large-Index Hybrid Indexed W-type
  living strictly in **`Type (max uA uB)`** — completely independent of the index
  universe `uI` (e.g. `uI = 3`, `uA = uB = 0` yields `IWVal i : Type 0`)!
  Constructed via depth-`n` approximations `ApproxDom : Nat → I → Type (max uA uB)`,
  their coherent inverse limit `CoIW i : Type (max uA uB)`, and structural well-foundedness
  `Acc IsChild ⟨i, t⟩` — bypassing Lean 4's inductive constructor index-universe bump
  without `Classical.choice`.
- **`PureIW.iwSup`**, **`PureIW.iwRec`** (eliminating into ANY Lean type family
  `P : (i : I) → IWVal ... i → Type w`), and exact β-reduction **`PureIW.iwRec_sup`**.
-/

namespace Silicon2LTT.Sem

open Silicon2LTT

/-- Exact semantic counterpart of `Tm.UnitAt stage u` (`Lift 0 u Unit` / `Lift 0 u (EqS 0 Unit Tt Tt)`). -/
abbrev PureUnitAt.{u} : Stage → Type u
  | .F => ULift.{u, 0} PUnit.{1}
  | .S => ULift.{u, 0} (PLift (PUnit.unit.{1} = PUnit.unit.{1}))

/-- Exact semantic counterpart of `Tm.ttAt stage u`. -/
abbrev pureTtAt.{u} : (stage : Stage) → PureUnitAt.{u} stage
  | .F => ULift.up PUnit.unit.{1}
  | .S => ULift.up (PLift.up rfl)

theorem pureUnitAt_eta.{u} (stage : Stage) (x y : PureUnitAt.{u} stage) : x = y := by
  cases stage
  · cases x; cases y; rfl
  · rcases x with ⟨⟨_⟩⟩; rcases y with ⟨⟨_⟩⟩; rfl

/-! ## Constructive Large-Index Hybrid `PureIW.{uI, uA, uB}` (`Type (max uA uB)`) -/

namespace PureIW

/-- Right-nested descending-index finite children tuple matching `IWDesc.childrenFinAt`. -/
def FinTuple.{uI, uW} {I : Type uI} (stage : Stage) (X : I → Type uW) (r : Nat → I) :
    Nat → Type uW
  | 0 => PureUnitAt.{uW} stage
  | m + 1 => Σ (_ : X (r m)), FinTuple stage X r m

def mapFinTuple.{uI, uW1, uW2} {I : Type uI} (stage : Stage)
    {X : I → Type uW1} {Y : I → Type uW2} (f : ∀ i, X i → Y i) (r : Nat → I) :
    ∀ (k : Nat), FinTuple stage X r k → FinTuple stage Y r k
  | 0, _ => pureTtAt.{uW2} stage
  | m + 1, ⟨x, xs⟩ => ⟨f (r m) x, mapFinTuple stage f r m xs⟩

theorem mapFinTuple_id.{uI, uW} {I : Type uI} (stage : Stage)
    {X : I → Type uW} (r : Nat → I) :
    ∀ (k : Nat) (c : FinTuple stage X r k),
      mapFinTuple stage (fun _ x => x) r k c = c
  | 0, u => pureUnitAt_eta stage _ u
  | m + 1, ⟨x, xs⟩ => by
      simp only [mapFinTuple]
      rw [mapFinTuple_id stage r m xs]

theorem mapFinTuple_comp.{uI, uW1, uW2, uW3} {I : Type uI} (stage : Stage)
    {X : I → Type uW1} {Y : I → Type uW2} {Z : I → Type uW3}
    (g : ∀ i, Y i → Z i) (f : ∀ i, X i → Y i) (r : Nat → I) :
    ∀ (k : Nat) (c : FinTuple stage X r k),
      mapFinTuple stage g r k (mapFinTuple stage f r k c) =
        mapFinTuple stage (fun i x => g i (f i x)) r k c
  | 0, _ => rfl
  | m + 1, ⟨x, xs⟩ => by
      simp only [mapFinTuple]
      rw [mapFinTuple_comp stage g f r m xs]

def InFinTuple.{uI, uW} {I : Type uI} (stage : Stage) {X : I → Type uW} (r : Nat → I) :
    ∀ (k : Nat), FinTuple stage X r k → (Σ i, X i) → Prop
  | 0, _, _ => False
  | m + 1, ⟨x, xs⟩, p => p = ⟨r m, x⟩ ∨ InFinTuple stage r m xs p

/-- Infinite children branch matching `IWDesc.childrenInfMotive` / `IWDesc.childrenInf`. -/
def InfBranch.{uI, uA, uB} {I : Type uI} (stage : Stage)
    (A : I → Type uA) (B : (i : I) → A i → Type uB)
    (r_inf : (i : I) → (a : A i) → B i a → I)
    (X : I → Type (max uA uB)) (i : I) (a : A i) :
    Bool → Type (max uA uB)
  | false => PureUnitAt.{max uA uB} stage
  | true  => (b : B i a) → X (r_inf i a b)

def mapInfBranch.{uI, uA, uB} {I : Type uI} (stage : Stage)
    (A : I → Type uA) (B : (i : I) → A i → Type uB)
    (r_inf : (i : I) → (a : A i) → B i a → I)
    {X Y : I → Type (max uA uB)} (f : ∀ i, X i → Y i) (i : I) (a : A i) :
    ∀ (b0 : Bool), InfBranch stage A B r_inf X i a b0 → InfBranch stage A B r_inf Y i a b0
  | false, _ => pureTtAt.{max uA uB} stage
  | true,  g => fun b => f (r_inf i a b) (g b)

theorem mapInfBranch_id.{uI, uA, uB} {I : Type uI} (stage : Stage)
    (A : I → Type uA) (B : (i : I) → A i → Type uB)
    (r_inf : (i : I) → (a : A i) → B i a → I)
    {X : I → Type (max uA uB)} (i : I) (a : A i) :
    ∀ (b0 : Bool) (c : InfBranch stage A B r_inf X i a b0),
      mapInfBranch stage A B r_inf (fun _ x => x) i a b0 c = c
  | false, u => pureUnitAt_eta stage _ u
  | true,  _ => rfl

theorem mapInfBranch_comp.{uI, uA, uB} {I : Type uI} (stage : Stage)
    (A : I → Type uA) (B : (i : I) → A i → Type uB)
    (r_inf : (i : I) → (a : A i) → B i a → I)
    {X Y Z : I → Type (max uA uB)} (g : ∀ i, Y i → Z i) (f : ∀ i, X i → Y i) (i : I) (a : A i) :
    ∀ (b0 : Bool) (c : InfBranch stage A B r_inf X i a b0),
      mapInfBranch stage A B r_inf g i a b0 (mapInfBranch stage A B r_inf f i a b0 c) =
        mapInfBranch stage A B r_inf (fun j x => g j (f j x)) i a b0 c
  | false, _ => rfl
  | true,  _ => rfl

section Defs

universe uI uA uB
variable {I : Type uI} (stage : Stage)
variable (A : I → Type uA)
variable (k_fin : (i : I) → A i → Nat)
variable (r_fin : (i : I) → A i → Nat → I)
variable (has_inf : (i : I) → A i → Bool)
variable (B : (i : I) → A i → Type uB)
variable (r_inf : (i : I) → (a : A i) → B i a → I)

/-- Depth-`n` approximations living strictly in `Type (max uA uB)`. -/
def ApproxDom : Nat → I → Type (max uA uB)
  | 0, _ => PUnit.{max uA uB + 1}
  | n + 1, i =>
      Σ (a : A i),
        FinTuple.{uI, max uA uB} stage (ApproxDom n) (r_fin i a) (k_fin i a) ×
        InfBranch stage A B r_inf (ApproxDom n) i a (has_inf i a)

def truncApprox : ∀ (n : Nat) (i : I),
    ApproxDom stage A k_fin r_fin has_inf B r_inf (n + 1) i →
    ApproxDom stage A k_fin r_fin has_inf B r_inf n i
  | 0, _, _ => PUnit.unit
  | n + 1, i, ⟨a, cf, ci⟩ =>
      ⟨a,
       mapFinTuple.{uI, max uA uB, max uA uB} stage (truncApprox n) (r_fin i a) (k_fin i a) cf,
       mapInfBranch stage A B r_inf (truncApprox n) i a (has_inf i a) ci⟩

/-- Coherent inverse limit of depth approximations (lives strictly in `Type (max uA uB)`). -/
structure CoIW (i : I) : Type (max uA uB) where
  approx : (n : Nat) → ApproxDom stage A k_fin r_fin has_inf B r_inf n i
  coh    : ∀ n, truncApprox stage A k_fin r_fin has_inf B r_inf n i (approx (n + 1)) = approx n

theorem coIW_ext {i : I} {t1 t2 : CoIW stage A k_fin r_fin has_inf B r_inf i}
    (h : ∀ n, t1.approx n = t2.approx n) : t1 = t2 := by
  cases t1; cases t2
  have hf : _ = _ := funext h
  subst hf; rfl

abbrev Unfolded (i : I) : Type (max uA uB) :=
  Σ (a : A i),
    FinTuple.{uI, max uA uB} stage (CoIW stage A k_fin r_fin has_inf B r_inf) (r_fin i a) (k_fin i a) ×
    InfBranch stage A B r_inf (CoIW stage A k_fin r_fin has_inf B r_inf) i a (has_inf i a)

def foldCoIW {i : I} (u : Unfolded stage A k_fin r_fin has_inf B r_inf i) :
    CoIW stage A k_fin r_fin has_inf B r_inf i where
  approx
    | 0 => PUnit.unit
    | n + 1 =>
        ⟨u.1,
         mapFinTuple stage (fun _ t => t.approx n) (r_fin i u.1) (k_fin i u.1) u.2.1,
         mapInfBranch stage A B r_inf (fun _ t => t.approx n) i u.1 (has_inf i u.1) u.2.2⟩
  coh n := by
    cases n with
    | zero => rfl
    | succ m =>
        simp only [truncApprox]
        rw [mapFinTuple_comp, mapInfBranch_comp]
        have hf : (fun j (t : CoIW stage A k_fin r_fin has_inf B r_inf j) =>
            truncApprox stage A k_fin r_fin has_inf B r_inf m j (t.approx (m + 1))) =
            (fun j t => t.approx m) := by
          funext j t; exact t.coh m
        rw [hf]

private theorem coIW_fst (i : I) (t : CoIW stage A k_fin r_fin has_inf B r_inf i) :
    ∀ n, (t.approx (n + 1)).1 = (t.approx 1).1
  | 0 => rfl
  | m + 1 => by
      have hc := t.coh (m + 1)
      have h1 : (truncApprox stage A k_fin r_fin has_inf B r_inf (m + 1) i (t.approx (m + 2))).1 =
          (t.approx (m + 1)).1 := congrArg Sigma.fst hc
      have h2 : (truncApprox stage A k_fin r_fin has_inf B r_inf (m + 1) i (t.approx (m + 2))).1 =
          (t.approx (m + 2)).1 := by
        cases t.approx (m + 2); rfl
      rw [← h2, h1]
      exact coIW_fst i t m

private def extractNode (n : Nat) {i : I}
    (x : ApproxDom stage A k_fin r_fin has_inf B r_inf (n + 1) i)
    (a : A i) (hx : x.1 = a) :
    FinTuple.{uI, max uA uB} stage (ApproxDom stage A k_fin r_fin has_inf B r_inf n) (r_fin i a) (k_fin i a) ×
    InfBranch stage A B r_inf (ApproxDom stage A k_fin r_fin has_inf B r_inf n) i a (has_inf i a) :=
  hx ▸ x.2

private theorem extractNode_congr (n : Nat) {i : I} {x y : ApproxDom stage A k_fin r_fin has_inf B r_inf (n + 1) i}
    (a : A i) (heq : x = y) (hx : x.1 = a) (hy : y.1 = a) :
    extractNode stage A k_fin r_fin has_inf B r_inf n x a hx =
      extractNode stage A k_fin r_fin has_inf B r_inf n y a hy := by
  subst heq; rfl

private theorem extractNode_trunc (n : Nat) {i : I}
    (x : ApproxDom stage A k_fin r_fin has_inf B r_inf (n + 2) i)
    (a : A i) (hx : x.1 = a)
    (ht : (truncApprox stage A k_fin r_fin has_inf B r_inf (n + 1) i x).1 = a) :
    mapFinTuple stage (truncApprox stage A k_fin r_fin has_inf B r_inf n) (r_fin i a) (k_fin i a)
        (extractNode stage A k_fin r_fin has_inf B r_inf (n + 1) x a hx).1 =
      (extractNode stage A k_fin r_fin has_inf B r_inf n
        (truncApprox stage A k_fin r_fin has_inf B r_inf (n + 1) i x) a ht).1 ∧
    mapInfBranch stage A B r_inf (truncApprox stage A k_fin r_fin has_inf B r_inf n) i a (has_inf i a)
        (extractNode stage A k_fin r_fin has_inf B r_inf (n + 1) x a hx).2 =
      (extractNode stage A k_fin r_fin has_inf B r_inf n
        (truncApprox stage A k_fin r_fin has_inf B r_inf (n + 1) i x) a ht).2 := by
  rcases x with ⟨a', cf, ci⟩
  dsimp only at hx
  subst hx
  exact ⟨rfl, rfl⟩

private def transposeFin (r : Nat → I) :
    ∀ (k : Nat)
      (f : (n : Nat) → FinTuple stage (ApproxDom stage A k_fin r_fin has_inf B r_inf n) r k),
      (∀ n, mapFinTuple stage (truncApprox stage A k_fin r_fin has_inf B r_inf n) r k (f (n + 1)) = f n) →
      FinTuple stage (CoIW stage A k_fin r_fin has_inf B r_inf) r k
  | 0, _, _ => pureTtAt.{max uA uB} stage
  | m + 1, f, hcoh =>
      ⟨{ approx := fun n => (f n).1
         coh := fun n => congrArg Sigma.fst (hcoh n) },
       transposeFin r m (fun n => (f n).2) (fun n => congrArg Sigma.snd (hcoh n))⟩

private def transposeInf (i : I) (a : A i) :
    ∀ (b0 : Bool)
      (f : (n : Nat) → InfBranch stage A B r_inf (ApproxDom stage A k_fin r_fin has_inf B r_inf n) i a b0),
      (∀ n, mapInfBranch stage A B r_inf (truncApprox stage A k_fin r_fin has_inf B r_inf n) i a b0 (f (n + 1)) = f n) →
      InfBranch stage A B r_inf (CoIW stage A k_fin r_fin has_inf B r_inf) i a b0
  | false, _, _ => pureTtAt.{max uA uB} stage
  | true,  f, hcoh => fun b =>
      { approx := fun n => f n b
        coh := fun n => congrFun (hcoh n) b }

def unfoldCoIW {i : I} (t : CoIW stage A k_fin r_fin has_inf B r_inf i) :
    Unfolded stage A k_fin r_fin has_inf B r_inf i :=
  let a := (t.approx 1).1
  have hall : ∀ n, (t.approx (n + 1)).1 = a := coIW_fst stage A k_fin r_fin has_inf B r_inf i t
  let cf := transposeFin stage A k_fin r_fin has_inf B r_inf (r_fin i a) (k_fin i a)
    (fun n => (extractNode stage A k_fin r_fin has_inf B r_inf n (t.approx (n + 1)) a (hall n)).1)
    (fun n => by
      have ⟨hft, _⟩ := extractNode_trunc stage A k_fin r_fin has_inf B r_inf n
        (t.approx (n + 2)) a (hall (n + 1)) (by rw [t.coh (n + 1)]; exact hall n)
      have hceq := extractNode_congr stage A k_fin r_fin has_inf B r_inf n a (t.coh (n + 1))
        (by rw [t.coh (n + 1)]; exact hall n) (hall n)
      rw [hft, hceq])
  let ci := transposeInf stage A k_fin r_fin has_inf B r_inf i a (has_inf i a)
    (fun n => (extractNode stage A k_fin r_fin has_inf B r_inf n (t.approx (n + 1)) a (hall n)).2)
    (fun n => by
      have ⟨_, hin⟩ := extractNode_trunc stage A k_fin r_fin has_inf B r_inf n
        (t.approx (n + 2)) a (hall (n + 1)) (by rw [t.coh (n + 1)]; exact hall n)
      have hceq := extractNode_congr stage A k_fin r_fin has_inf B r_inf n a (t.coh (n + 1))
        (by rw [t.coh (n + 1)]; exact hall n) (hall n)
      rw [hin, hceq])
  ⟨a, cf, ci⟩

private theorem transposeFin_map (r : Nat → I) :
    ∀ (k : Nat)
      (c : FinTuple stage (CoIW stage A k_fin r_fin has_inf B r_inf) r k)
      (hcoh : ∀ n, mapFinTuple stage (truncApprox stage A k_fin r_fin has_inf B r_inf n) r k
        (mapFinTuple stage (fun _ t => t.approx (n + 1)) r k c) =
        mapFinTuple stage (fun _ t => t.approx n) r k c),
      transposeFin stage A k_fin r_fin has_inf B r_inf r k
        (fun n => mapFinTuple stage (fun _ t => t.approx n) r k c) hcoh = c
  | 0, u, _ => pureUnitAt_eta stage _ u
  | m + 1, ⟨x, xs⟩, hcoh => by
      simp only [transposeFin, mapFinTuple]
      have hx : { approx := fun n => x.approx n, coh := _ } = x :=
        coIW_ext stage A k_fin r_fin has_inf B r_inf (fun _ => rfl)
      have hxs := transposeFin_map r m xs (fun n => congrArg Sigma.snd (hcoh n))
      exact Sigma.ext hx (by rw [hx]; exact heq_of_eq hxs)

private theorem transposeInf_map (i : I) (a : A i) :
    ∀ (b0 : Bool)
      (c : InfBranch stage A B r_inf (CoIW stage A k_fin r_fin has_inf B r_inf) i a b0)
      (hcoh : ∀ n, mapInfBranch stage A B r_inf (truncApprox stage A k_fin r_fin has_inf B r_inf n) i a b0
        (mapInfBranch stage A B r_inf (fun _ t => t.approx (n + 1)) i a b0 c) =
        mapInfBranch stage A B r_inf (fun _ t => t.approx n) i a b0 c),
      transposeInf stage A k_fin r_fin has_inf B r_inf i a b0
        (fun n => mapInfBranch stage A B r_inf (fun _ t => t.approx n) i a b0 c) hcoh = c
  | false, u, _ => pureUnitAt_eta stage _ u
  | true,  _, _ => funext fun _ => coIW_ext stage A k_fin r_fin has_inf B r_inf (fun _ => rfl)

theorem unfold_fold {i : I} (u : Unfolded stage A k_fin r_fin has_inf B r_inf i) :
    unfoldCoIW stage A k_fin r_fin has_inf B r_inf
      (foldCoIW stage A k_fin r_fin has_inf B r_inf u) = u := by
  rcases u with ⟨a, cf, ci⟩
  unfold unfoldCoIW foldCoIW
  dsimp only [extractNode]
  have h1 := transposeFin_map stage A k_fin r_fin has_inf B r_inf (r_fin i a) (k_fin i a) cf
  have h2 := transposeInf_map stage A k_fin r_fin has_inf B r_inf i a (has_inf i a) ci
  congr 1
  exact Prod.ext (h1 _) (h2 _)

private theorem map_transposeFin (r : Nat → I) :
    ∀ (k : Nat)
      (f : (n : Nat) → FinTuple stage (ApproxDom stage A k_fin r_fin has_inf B r_inf n) r k)
      (hcoh : ∀ n, mapFinTuple stage (truncApprox stage A k_fin r_fin has_inf B r_inf n) r k (f (n + 1)) = f n)
      (n : Nat),
      mapFinTuple stage (fun _ t => t.approx n) r k
        (transposeFin stage A k_fin r_fin has_inf B r_inf r k f hcoh) = f n
  | 0, f, _, n => pureUnitAt_eta stage _ (f n)
  | m + 1, f, hcoh, n => by
      simp only [transposeFin, mapFinTuple]
      have htail := map_transposeFin r m (fun n => (f n).2) (fun n => congrArg Sigma.snd (hcoh n)) n
      exact Sigma.ext rfl (heq_of_eq htail)

private theorem map_transposeInf (i : I) (a : A i) :
    ∀ (b0 : Bool)
      (f : (n : Nat) → InfBranch stage A B r_inf (ApproxDom stage A k_fin r_fin has_inf B r_inf n) i a b0)
      (hcoh : ∀ n, mapInfBranch stage A B r_inf (truncApprox stage A k_fin r_fin has_inf B r_inf n) i a b0 (f (n + 1)) = f n)
      (n : Nat),
      mapInfBranch stage A B r_inf (fun _ t => t.approx n) i a b0
        (transposeInf stage A k_fin r_fin has_inf B r_inf i a b0 f hcoh) = f n
  | false, f, _, n => pureUnitAt_eta stage _ (f n)
  | true,  _, _, _ => rfl

theorem fold_unfold {i : I} (t : CoIW stage A k_fin r_fin has_inf B r_inf i) :
    foldCoIW stage A k_fin r_fin has_inf B r_inf
      (unfoldCoIW stage A k_fin r_fin has_inf B r_inf t) = t := by
  apply coIW_ext
  intro n
  cases n with
  | zero => rfl
  | succ m =>
      unfold unfoldCoIW foldCoIW
      dsimp only
      rw [map_transposeFin, map_transposeInf]
      have hall := coIW_fst stage A k_fin r_fin has_inf B r_inf i t m
      have hpair : ∀ (x : ApproxDom stage A k_fin r_fin has_inf B r_inf (m + 1) i) (a : A i) (hx : x.1 = a),
          (⟨a, (extractNode stage A k_fin r_fin has_inf B r_inf m x a hx).1,
               (extractNode stage A k_fin r_fin has_inf B r_inf m x a hx).2⟩ :
            ApproxDom stage A k_fin r_fin has_inf B r_inf (m + 1) i) = x := by
        intro x a hx; rcases x with ⟨a', cf', ci'⟩; dsimp only at hx; subst hx; rfl
      exact hpair (t.approx (m + 1)) (t.approx 1).1 hall

/-- Immediate infinite-child membership predicate. -/
def InInfBranch {X : I → Type (max uA uB)} (i : I) (a : A i) :
    ∀ (b0 : Bool), InfBranch stage A B r_inf X i a b0 → (Σ j, X j) → Prop
  | false, _, _ => False
  | true,  g, p => ∃ b : B i a, p = ⟨r_inf i a b, g b⟩

/-- Immediate child relation factored over `Unfolded` for clean non-dependent rewriting. -/
def IsChildUnfolded (q : Σ j, CoIW stage A k_fin r_fin has_inf B r_inf j)
    (i : I) (u : Unfolded stage A k_fin r_fin has_inf B r_inf i) : Prop :=
  InFinTuple stage (r_fin i u.1) (k_fin i u.1) u.2.1 q ∨
  InInfBranch stage A B r_inf i u.1 (has_inf i u.1) u.2.2 q

/-- Immediate child relation on `Σ i, CoIW i` (in `Prop`). -/
def IsChild (q p : Σ i, CoIW stage A k_fin r_fin has_inf B r_inf i) : Prop :=
  IsChildUnfolded stage A k_fin r_fin has_inf B r_inf q p.1
    (unfoldCoIW stage A k_fin r_fin has_inf B r_inf p.2)

/-- Well-founded Large-Index Hybrid `PureIW` carrier living strictly in `Type (max uA uB)`! -/
abbrev IWVal (i : I) : Type (max uA uB) :=
  { t : CoIW stage A k_fin r_fin has_inf B r_inf i //
    Acc (IsChild stage A k_fin r_fin has_inf B r_inf) ⟨i, t⟩ }

private theorem acc_of_inFin {r : Nat → I} :
    ∀ (k : Nat) (cf : FinTuple stage (IWVal stage A k_fin r_fin has_inf B r_inf) r k)
      (q : Σ j, CoIW stage A k_fin r_fin has_inf B r_inf j),
      InFinTuple stage r k (mapFinTuple stage (fun _ x => x.1) r k cf) q →
      Acc (IsChild stage A k_fin r_fin has_inf B r_inf) q
  | 0, _, _, h => False.elim h
  | m + 1, ⟨x, xs⟩, q, h => by
      simp only [mapFinTuple, InFinTuple] at h
      cases h with
      | inl heq => subst heq; exact x.2
      | inr htail => exact acc_of_inFin m xs q htail

private theorem acc_of_inInf {i : I} {a : A i} :
    ∀ (b0 : Bool)
      (ci : InfBranch stage A B r_inf (IWVal stage A k_fin r_fin has_inf B r_inf) i a b0)
      (q : Σ j, CoIW stage A k_fin r_fin has_inf B r_inf j),
      InInfBranch stage A B r_inf i a b0 (mapInfBranch stage A B r_inf (fun _ x => x.1) i a b0 ci) q →
      Acc (IsChild stage A k_fin r_fin has_inf B r_inf) q
  | false, _, _, h => False.elim h
  | true,  g, q, ⟨b, hb⟩ => by subst hb; exact (g b).2

/-- Exact `IW.sup` constructor into `IWVal i : Type (max uA uB)`. -/
def iwSup (i : I) (a : A i)
    (cf : FinTuple stage (IWVal stage A k_fin r_fin has_inf B r_inf) (r_fin i a) (k_fin i a))
    (ci : InfBranch stage A B r_inf (IWVal stage A k_fin r_fin has_inf B r_inf) i a (has_inf i a)) :
    IWVal stage A k_fin r_fin has_inf B r_inf i :=
  let cf0 := mapFinTuple stage (fun _ x => x.1) (r_fin i a) (k_fin i a) cf
  let ci0 := mapInfBranch stage A B r_inf (fun _ x => x.1) i a (has_inf i a) ci
  ⟨foldCoIW stage A k_fin r_fin has_inf B r_inf ⟨a, cf0, ci0⟩,
   Acc.intro _ (fun q hq => by
     unfold IsChild at hq
     rw [unfold_fold] at hq
     cases hq with
     | inl hf => exact acc_of_inFin stage A k_fin r_fin has_inf B r_inf (k_fin i a) cf q hf
     | inr hi => exact acc_of_inInf stage A k_fin r_fin has_inf B r_inf (has_inf i a) ci q hi)⟩

private def liftFin (r : Nat → I) :
    ∀ (k : Nat) (cf0 : FinTuple stage (CoIW stage A k_fin r_fin has_inf B r_inf) r k),
      (∀ q, InFinTuple stage r k cf0 q → Acc (IsChild stage A k_fin r_fin has_inf B r_inf) q) →
      FinTuple stage (IWVal stage A k_fin r_fin has_inf B r_inf) r k
  | 0, _, _ => pureTtAt.{max uA uB} stage
  | m + 1, ⟨x, xs⟩, hacc =>
      ⟨⟨x, hacc ⟨r m, x⟩ (Or.inl rfl)⟩,
       liftFin r m xs (fun q hq => hacc q (Or.inr hq))⟩

private def liftInf (i : I) (a : A i) :
    ∀ (b0 : Bool) (ci0 : InfBranch stage A B r_inf (CoIW stage A k_fin r_fin has_inf B r_inf) i a b0),
      (∀ q, InInfBranch stage A B r_inf i a b0 ci0 q → Acc (IsChild stage A k_fin r_fin has_inf B r_inf) q) →
      InfBranch stage A B r_inf (IWVal stage A k_fin r_fin has_inf B r_inf) i a b0
  | false, _, _ => pureTtAt.{max uA uB} stage
  | true,  g, hacc => fun b => ⟨g b, hacc ⟨r_inf i a b, g b⟩ ⟨b, rfl⟩⟩

private theorem liftFin_map (r : Nat → I) :
    ∀ (k : Nat) (cf : FinTuple stage (IWVal stage A k_fin r_fin has_inf B r_inf) r k)
      (hacc : ∀ q, InFinTuple stage r k (mapFinTuple stage (fun _ x => x.1) r k cf) q →
        Acc (IsChild stage A k_fin r_fin has_inf B r_inf) q),
      liftFin stage A k_fin r_fin has_inf B r_inf r k
        (mapFinTuple stage (fun _ x => x.1) r k cf) hacc = cf
  | 0, u, _ => pureUnitAt_eta stage _ u
  | m + 1, ⟨⟨x, hx⟩, xs⟩, hacc => by
      simp only [mapFinTuple, liftFin]
      rw [liftFin_map r m xs]

private theorem liftInf_map (i : I) (a : A i) :
    ∀ (b0 : Bool) (ci : InfBranch stage A B r_inf (IWVal stage A k_fin r_fin has_inf B r_inf) i a b0)
      (hacc : ∀ q, InInfBranch stage A B r_inf i a b0 (mapInfBranch stage A B r_inf (fun _ x => x.1) i a b0 ci) q →
        Acc (IsChild stage A k_fin r_fin has_inf B r_inf) q),
      liftInf stage A k_fin r_fin has_inf B r_inf i a b0
        (mapInfBranch stage A B r_inf (fun _ x => x.1) i a b0 ci) hacc = ci
  | false, u, _ => pureUnitAt_eta stage _ u
  | true,  _, _ => rfl

private theorem map_liftFin (r : Nat → I) :
    ∀ (k : Nat) (cf0 : FinTuple stage (CoIW stage A k_fin r_fin has_inf B r_inf) r k)
      (hacc : ∀ q, InFinTuple stage r k cf0 q → Acc (IsChild stage A k_fin r_fin has_inf B r_inf) q),
      mapFinTuple stage (fun _ x => x.1) r k
        (liftFin stage A k_fin r_fin has_inf B r_inf r k cf0 hacc) = cf0
  | 0, u, _ => pureUnitAt_eta stage _ u
  | m + 1, ⟨x, xs⟩, hacc => by
      simp only [liftFin, mapFinTuple]
      rw [map_liftFin r m xs]

private theorem map_liftInf (i : I) (a : A i) :
    ∀ (b0 : Bool) (ci0 : InfBranch stage A B r_inf (CoIW stage A k_fin r_fin has_inf B r_inf) i a b0)
      (hacc : ∀ q, InInfBranch stage A B r_inf i a b0 ci0 q → Acc (IsChild stage A k_fin r_fin has_inf B r_inf) q),
      mapInfBranch stage A B r_inf (fun _ x => x.1) i a b0
        (liftInf stage A k_fin r_fin has_inf B r_inf i a b0 ci0 hacc) = ci0
  | false, u, _ => pureUnitAt_eta stage _ u
  | true,  _, _ => rfl

/-- Exact `IHFin_at` type in `Type w` matching `IWDesc.ihFinAt`. -/
def IHFin.{w} (P : (i : I) → IWVal stage A k_fin r_fin has_inf B r_inf i → Type w)
    (r : Nat → I) :
    ∀ (k : Nat), FinTuple stage (IWVal stage A k_fin r_fin has_inf B r_inf) r k → Type w
  | 0, _ => PureUnitAt.{w} stage
  | m + 1, ⟨x, xs⟩ => Σ (_ : P (r m) x), IHFin P r m xs

/-- Exact `IHInf` type in `Type (max uB w)` matching `IWDesc.ihInf`. -/
def IHInf.{w} (P : (i : I) → IWVal stage A k_fin r_fin has_inf B r_inf i → Type w)
    (i : I) (a : A i) :
    ∀ (b0 : Bool), InfBranch stage A B r_inf (IWVal stage A k_fin r_fin has_inf B r_inf) i a b0 →
      Type (max uB w)
  | false, _ => PureUnitAt.{max uB w} stage
  | true,  g => (b : B i a) → P (r_inf i a b) (g b)

def mapIHFin.{w} (P : (i : I) → IWVal stage A k_fin r_fin has_inf B r_inf i → Type w)
    (r : Nat → I) :
    ∀ (k : Nat) (cf : FinTuple stage (IWVal stage A k_fin r_fin has_inf B r_inf) r k),
      (∀ (j : I) (w : IWVal stage A k_fin r_fin has_inf B r_inf j),
         InFinTuple stage r k (mapFinTuple stage (fun _ x => x.1) r k cf) ⟨j, w.1⟩ → P j w) →
      IHFin stage A k_fin r_fin has_inf B r_inf P r k cf
  | 0, _, _ => pureTtAt.{w} stage
  | m + 1, ⟨x, xs⟩, rec =>
      ⟨rec (r m) x (Or.inl rfl),
       mapIHFin P r m xs (fun j w hw => rec j w (Or.inr hw))⟩

def mapIHInf.{w} (P : (i : I) → IWVal stage A k_fin r_fin has_inf B r_inf i → Type w)
    (i : I) (a : A i) :
    ∀ (b0 : Bool) (ci : InfBranch stage A B r_inf (IWVal stage A k_fin r_fin has_inf B r_inf) i a b0),
      (∀ (j : I) (w : IWVal stage A k_fin r_fin has_inf B r_inf j),
         InInfBranch stage A B r_inf i a b0 (mapInfBranch stage A B r_inf (fun _ x => x.1) i a b0 ci) ⟨j, w.1⟩ →
         P j w) →
      IHInf stage A k_fin r_fin has_inf B r_inf P i a b0 ci
  | false, _, _ => pureTtAt.{max uB w} stage
  | true,  g, rec => fun b => rec (r_inf i a b) (g b) ⟨b, rfl⟩

private theorem mapIHFin_ext.{w}
    (P : (i : I) → IWVal stage A k_fin r_fin has_inf B r_inf i → Type w)
    (r : Nat → I) :
    ∀ (k : Nat) (cf : FinTuple stage (IWVal stage A k_fin r_fin has_inf B r_inf) r k)
      (f1 f2 : ∀ (j : I) (w : IWVal stage A k_fin r_fin has_inf B r_inf j),
         InFinTuple stage r k (mapFinTuple stage (fun _ x => x.1) r k cf) ⟨j, w.1⟩ → P j w),
      (∀ j w h1 h2, f1 j w h1 = f2 j w h2) →
      mapIHFin stage A k_fin r_fin has_inf B r_inf P r k cf f1 =
        mapIHFin stage A k_fin r_fin has_inf B r_inf P r k cf f2
  | 0, _, _, _, _ => rfl
  | m + 1, ⟨x, xs⟩, f1, f2, h => by
      simp only [mapIHFin]
      have h1 := h (r m) x (Or.inl rfl) (Or.inl rfl)
      have h2 := mapIHFin_ext P r m xs
        (fun j w hw => f1 j w (Or.inr hw)) (fun j w hw => f2 j w (Or.inr hw))
        (fun j w ha hb => h j w (Or.inr ha) (Or.inr hb))
      exact Sigma.ext h1 (by rw [h1]; exact heq_of_eq h2)

private theorem mapIHInf_ext.{w}
    (P : (i : I) → IWVal stage A k_fin r_fin has_inf B r_inf i → Type w)
    (i : I) (a : A i) :
    ∀ (b0 : Bool) (ci : InfBranch stage A B r_inf (IWVal stage A k_fin r_fin has_inf B r_inf) i a b0)
      (f1 f2 : ∀ (j : I) (w : IWVal stage A k_fin r_fin has_inf B r_inf j),
         InInfBranch stage A B r_inf i a b0 (mapInfBranch stage A B r_inf (fun _ x => x.1) i a b0 ci) ⟨j, w.1⟩ →
         P j w),
      (∀ j w h1 h2, f1 j w h1 = f2 j w h2) →
      mapIHInf stage A k_fin r_fin has_inf B r_inf P i a b0 ci f1 =
        mapIHInf stage A k_fin r_fin has_inf B r_inf P i a b0 ci f2
  | false, _, _, _, _ => rfl
  | true,  g, _, _, h => funext fun b => h (r_inf i a b) (g b) ⟨b, rfl⟩ ⟨b, rfl⟩

private def iwRecStepAux.{w}
    (P : (i : I) → IWVal stage A k_fin r_fin has_inf B r_inf i → Type w)
    (step : ∀ (i : I) (a : A i)
      (cf : FinTuple stage (IWVal stage A k_fin r_fin has_inf B r_inf) (r_fin i a) (k_fin i a))
      (ci : InfBranch stage A B r_inf (IWVal stage A k_fin r_fin has_inf B r_inf) i a (has_inf i a)),
      IHFin stage A k_fin r_fin has_inf B r_inf P (r_fin i a) (k_fin i a) cf →
      IHInf stage A k_fin r_fin has_inf B r_inf P i a (has_inf i a) ci →
      P i (iwSup stage A k_fin r_fin has_inf B r_inf i a cf ci))
    (q : Σ i, CoIW stage A k_fin r_fin has_inf B r_inf i)
    (hq : ∀ r, IsChild stage A k_fin r_fin has_inf B r_inf r q →
               Acc (IsChild stage A k_fin r_fin has_inf B r_inf) r)
    (ih : ∀ r (hr : IsChild stage A k_fin r_fin has_inf B r_inf r q), P r.1 ⟨r.2, hq r hr⟩)
    (u : Unfolded stage A k_fin r_fin has_inf B r_inf q.1)
    (hu : unfoldCoIW stage A k_fin r_fin has_inf B r_inf q.2 = u) :
    P q.1 ⟨q.2, Acc.intro q hq⟩ :=
  let ⟨a, cf0, ci0⟩ := u
  have hfinAcc : ∀ r, InFinTuple stage (r_fin q.1 a) (k_fin q.1 a) cf0 r →
      Acc (IsChild stage A k_fin r_fin has_inf B r_inf) r :=
    fun r hr => hq r (by unfold IsChild; rw [hu]; exact Or.inl hr)
  have hinfAcc : ∀ r, InInfBranch stage A B r_inf q.1 a (has_inf q.1 a) ci0 r →
      Acc (IsChild stage A k_fin r_fin has_inf B r_inf) r :=
    fun r hr => hq r (by unfold IsChild; rw [hu]; exact Or.inr hr)
  let cf := liftFin stage A k_fin r_fin has_inf B r_inf (r_fin q.1 a) (k_fin q.1 a) cf0 hfinAcc
  let ci := liftInf stage A k_fin r_fin has_inf B r_inf q.1 a (has_inf q.1 a) ci0 hinfAcc
  let ihf := mapIHFin stage A k_fin r_fin has_inf B r_inf P (r_fin q.1 a) (k_fin q.1 a) cf
    (fun j w hw =>
      have hw' : IsChild stage A k_fin r_fin has_inf B r_inf ⟨j, w.1⟩ q := by
        unfold IsChild; rw [hu]; rw [map_liftFin] at hw; exact Or.inl hw
      ih ⟨j, w.1⟩ hw')
  let ihi := mapIHInf stage A k_fin r_fin has_inf B r_inf P q.1 a (has_inf q.1 a) ci
    (fun j w hw =>
      have hw' : IsChild stage A k_fin r_fin has_inf B r_inf ⟨j, w.1⟩ q := by
        unfold IsChild; rw [hu]; rw [map_liftInf] at hw; exact Or.inr hw
      ih ⟨j, w.1⟩ hw')
  have heqVal : iwSup stage A k_fin r_fin has_inf B r_inf q.1 a cf ci =
                ⟨q.2, Acc.intro q hq⟩ := by
    apply Subtype.ext
    dsimp only [iwSup]
    rw [map_liftFin, map_liftInf, ← hu, fold_unfold]
  heqVal ▸ step q.1 a cf ci ihf ihi

private theorem iwRecStepAux_eq.{w}
    (P : (i : I) → IWVal stage A k_fin r_fin has_inf B r_inf i → Type w)
    (step : ∀ (i : I) (a : A i)
      (cf : FinTuple stage (IWVal stage A k_fin r_fin has_inf B r_inf) (r_fin i a) (k_fin i a))
      (ci : InfBranch stage A B r_inf (IWVal stage A k_fin r_fin has_inf B r_inf) i a (has_inf i a)),
      IHFin stage A k_fin r_fin has_inf B r_inf P (r_fin i a) (k_fin i a) cf →
      IHInf stage A k_fin r_fin has_inf B r_inf P i a (has_inf i a) ci →
      P i (iwSup stage A k_fin r_fin has_inf B r_inf i a cf ci))
    (q : Σ i, CoIW stage A k_fin r_fin has_inf B r_inf i)
    (hq : ∀ r, IsChild stage A k_fin r_fin has_inf B r_inf r q →
               Acc (IsChild stage A k_fin r_fin has_inf B r_inf) r)
    (ih : ∀ r (hr : IsChild stage A k_fin r_fin has_inf B r_inf r q), P r.1 ⟨r.2, hq r hr⟩)
    {u1 u2 : Unfolded stage A k_fin r_fin has_inf B r_inf q.1}
    (heq : u1 = u2) (hu1 : unfoldCoIW stage A k_fin r_fin has_inf B r_inf q.2 = u1) :
    iwRecStepAux stage A k_fin r_fin has_inf B r_inf P step q hq ih u1 hu1 =
      iwRecStepAux stage A k_fin r_fin has_inf B r_inf P step q hq ih u2 (hu1.trans heq) := by
  subst heq; rfl

private def iwRecAcc.{w}
    (P : (i : I) → IWVal stage A k_fin r_fin has_inf B r_inf i → Type w)
    (step : ∀ (i : I) (a : A i)
      (cf : FinTuple stage (IWVal stage A k_fin r_fin has_inf B r_inf) (r_fin i a) (k_fin i a))
      (ci : InfBranch stage A B r_inf (IWVal stage A k_fin r_fin has_inf B r_inf) i a (has_inf i a)),
      IHFin stage A k_fin r_fin has_inf B r_inf P (r_fin i a) (k_fin i a) cf →
      IHInf stage A k_fin r_fin has_inf B r_inf P i a (has_inf i a) ci →
      P i (iwSup stage A k_fin r_fin has_inf B r_inf i a cf ci))
    (q : Σ i, CoIW stage A k_fin r_fin has_inf B r_inf i)
    (hq : Acc (IsChild stage A k_fin r_fin has_inf B r_inf) q) : P q.1 ⟨q.2, hq⟩ :=
  @Acc.rec _ (IsChild stage A k_fin r_fin has_inf B r_inf)
    (fun q hq => P q.1 ⟨q.2, hq⟩)
    (fun q hq ih => iwRecStepAux stage A k_fin r_fin has_inf B r_inf P step q hq ih
      (unfoldCoIW stage A k_fin r_fin has_inf B r_inf q.2) rfl)
    q hq

private theorem iwRecAcc_intro.{w}
    (P : (i : I) → IWVal stage A k_fin r_fin has_inf B r_inf i → Type w)
    (step : ∀ (i : I) (a : A i)
      (cf : FinTuple stage (IWVal stage A k_fin r_fin has_inf B r_inf) (r_fin i a) (k_fin i a))
      (ci : InfBranch stage A B r_inf (IWVal stage A k_fin r_fin has_inf B r_inf) i a (has_inf i a)),
      IHFin stage A k_fin r_fin has_inf B r_inf P (r_fin i a) (k_fin i a) cf →
      IHInf stage A k_fin r_fin has_inf B r_inf P i a (has_inf i a) ci →
      P i (iwSup stage A k_fin r_fin has_inf B r_inf i a cf ci))
    (q : Σ i, CoIW stage A k_fin r_fin has_inf B r_inf i)
    (hq : ∀ r, IsChild stage A k_fin r_fin has_inf B r_inf r q →
               Acc (IsChild stage A k_fin r_fin has_inf B r_inf) r) :
    iwRecAcc stage A k_fin r_fin has_inf B r_inf P step q (Acc.intro q hq) =
      iwRecStepAux stage A k_fin r_fin has_inf B r_inf P step q hq
        (fun y hy => iwRecAcc stage A k_fin r_fin has_inf B r_inf P step y (hq y hy))
        (unfoldCoIW stage A k_fin r_fin has_inf B r_inf q.2) rfl := rfl

/-- Constructive `IW.rec` eliminator into ANY Lean `Type w` (ZERO `Classical.choice`, ZERO `bot`!). -/
def iwRec.{w}
    (P : (i : I) → IWVal stage A k_fin r_fin has_inf B r_inf i → Type w)
    (step : ∀ (i : I) (a : A i)
      (cf : FinTuple stage (IWVal stage A k_fin r_fin has_inf B r_inf) (r_fin i a) (k_fin i a))
      (ci : InfBranch stage A B r_inf (IWVal stage A k_fin r_fin has_inf B r_inf) i a (has_inf i a)),
      IHFin stage A k_fin r_fin has_inf B r_inf P (r_fin i a) (k_fin i a) cf →
      IHInf stage A k_fin r_fin has_inf B r_inf P i a (has_inf i a) ci →
      P i (iwSup stage A k_fin r_fin has_inf B r_inf i a cf ci))
    (i : I) (x : IWVal stage A k_fin r_fin has_inf B r_inf i) : P i x :=
  iwRecAcc stage A k_fin r_fin has_inf B r_inf P step ⟨i, x.1⟩ x.2

private theorem cast_step_eq.{w}
    (P : (i : I) → IWVal stage A k_fin r_fin has_inf B r_inf i → Type w)
    (step : ∀ (i : I) (a : A i)
      (cf : FinTuple stage (IWVal stage A k_fin r_fin has_inf B r_inf) (r_fin i a) (k_fin i a))
      (ci : InfBranch stage A B r_inf (IWVal stage A k_fin r_fin has_inf B r_inf) i a (has_inf i a)),
      IHFin stage A k_fin r_fin has_inf B r_inf P (r_fin i a) (k_fin i a) cf →
      IHInf stage A k_fin r_fin has_inf B r_inf P i a (has_inf i a) ci →
      P i (iwSup stage A k_fin r_fin has_inf B r_inf i a cf ci))
    (i : I) (a : A i)
    {cf1 cf2 : FinTuple stage (IWVal stage A k_fin r_fin has_inf B r_inf) (r_fin i a) (k_fin i a)}
    {ci1 ci2 : InfBranch stage A B r_inf (IWVal stage A k_fin r_fin has_inf B r_inf) i a (has_inf i a)}
    (hcf : cf1 = cf2) (hci : ci1 = ci2)
    {ihf1 : IHFin stage A k_fin r_fin has_inf B r_inf P (r_fin i a) (k_fin i a) cf1}
    {ihf2 : IHFin stage A k_fin r_fin has_inf B r_inf P (r_fin i a) (k_fin i a) cf2}
    {ihi1 : IHInf stage A k_fin r_fin has_inf B r_inf P i a (has_inf i a) ci1}
    {ihi2 : IHInf stage A k_fin r_fin has_inf B r_inf P i a (has_inf i a) ci2}
    (hihf : HEq ihf1 ihf2) (hihi : HEq ihi1 ihi2)
    (heqVal : iwSup stage A k_fin r_fin has_inf B r_inf i a cf1 ci1 =
              iwSup stage A k_fin r_fin has_inf B r_inf i a cf2 ci2) :
    heqVal ▸ step i a cf1 ci1 ihf1 ihi1 = step i a cf2 ci2 ihf2 ihi2 := by
  subst hcf; subst hci
  cases eq_of_heq hihf; cases eq_of_heq hihi; rfl

/-- Exact β-reduction theorem for Large-Index `PureIW.iwRec` on `iwSup`! -/
theorem iwRec_sup.{w}
    (P : (i : I) → IWVal stage A k_fin r_fin has_inf B r_inf i → Type w)
    (step : ∀ (i : I) (a : A i)
      (cf : FinTuple stage (IWVal stage A k_fin r_fin has_inf B r_inf) (r_fin i a) (k_fin i a))
      (ci : InfBranch stage A B r_inf (IWVal stage A k_fin r_fin has_inf B r_inf) i a (has_inf i a)),
      IHFin stage A k_fin r_fin has_inf B r_inf P (r_fin i a) (k_fin i a) cf →
      IHInf stage A k_fin r_fin has_inf B r_inf P i a (has_inf i a) ci →
      P i (iwSup stage A k_fin r_fin has_inf B r_inf i a cf ci))
    (i : I) (a : A i)
    (cf : FinTuple stage (IWVal stage A k_fin r_fin has_inf B r_inf) (r_fin i a) (k_fin i a))
    (ci : InfBranch stage A B r_inf (IWVal stage A k_fin r_fin has_inf B r_inf) i a (has_inf i a)) :
    iwRec stage A k_fin r_fin has_inf B r_inf P step i
      (iwSup stage A k_fin r_fin has_inf B r_inf i a cf ci) =
    step i a cf ci
      (mapIHFin stage A k_fin r_fin has_inf B r_inf P (r_fin i a) (k_fin i a) cf
        (fun j w _ => iwRec stage A k_fin r_fin has_inf B r_inf P step j w))
      (mapIHInf stage A k_fin r_fin has_inf B r_inf P i a (has_inf i a) ci
        (fun j w _ => iwRec stage A k_fin r_fin has_inf B r_inf P step j w)) := by
  unfold iwRec
  have hintro := iwRecAcc_intro stage A k_fin r_fin has_inf B r_inf P step
    ⟨i, (iwSup stage A k_fin r_fin has_inf B r_inf i a cf ci).1⟩
    (fun q hq => by
      dsimp only [iwSup] at hq
      unfold IsChild at hq
      rw [unfold_fold] at hq
      cases hq with
      | inl hf => exact acc_of_inFin stage A k_fin r_fin has_inf B r_inf (k_fin i a) cf q hf
      | inr hi => exact acc_of_inInf stage A k_fin r_fin has_inf B r_inf (has_inf i a) ci q hi)
  refine Eq.trans hintro ?_
  have hunf : unfoldCoIW stage A k_fin r_fin has_inf B r_inf
      (iwSup stage A k_fin r_fin has_inf B r_inf i a cf ci).1 =
      ⟨a, mapFinTuple stage (fun _ x => x.1) (r_fin i a) (k_fin i a) cf,
          mapInfBranch stage A B r_inf (fun _ x => x.1) i a (has_inf i a) ci⟩ := by
    dsimp only [iwSup]
    exact unfold_fold stage A k_fin r_fin has_inf B r_inf _
  rw [iwRecStepAux_eq stage A k_fin r_fin has_inf B r_inf P step _ _ _ hunf rfl]
  dsimp only [iwRecStepAux]
  have hlf := liftFin_map stage A k_fin r_fin has_inf B r_inf (r_fin i a) (k_fin i a) cf
  have hli := liftInf_map stage A k_fin r_fin has_inf B r_inf i a (has_inf i a) ci
  refine cast_step_eq stage A k_fin r_fin has_inf B r_inf P step i a (hlf _) (hli _) ?_ ?_ _
  · have h1 : ∀ (cf1 : FinTuple stage (IWVal stage A k_fin r_fin has_inf B r_inf) (r_fin i a) (k_fin i a))
        (h : cf1 = cf) (f1 : _),
        (∀ j w h1, f1 j w h1 = iwRecAcc stage A k_fin r_fin has_inf B r_inf P step ⟨j, w.1⟩ w.2) →
        HEq (mapIHFin stage A k_fin r_fin has_inf B r_inf P (r_fin i a) (k_fin i a) cf1 f1)
            (mapIHFin stage A k_fin r_fin has_inf B r_inf P (r_fin i a) (k_fin i a) cf
              (fun j w _ => iwRecAcc stage A k_fin r_fin has_inf B r_inf P step ⟨j, w.1⟩ w.2)) := by
      rintro cf1 rfl f1 hf1
      exact heq_of_eq (mapIHFin_ext stage A k_fin r_fin has_inf B r_inf P (r_fin i a) (k_fin i a) cf1 f1 _
        (fun j w h1 _ => hf1 j w h1))
    exact h1 _ (hlf _) _ (fun _ _ _ => rfl)
  · have h2 : ∀ (ci1 : InfBranch stage A B r_inf (IWVal stage A k_fin r_fin has_inf B r_inf) i a (has_inf i a))
        (h : ci1 = ci) (f1 : _),
        (∀ j w h1, f1 j w h1 = iwRecAcc stage A k_fin r_fin has_inf B r_inf P step ⟨j, w.1⟩ w.2) →
        HEq (mapIHInf stage A k_fin r_fin has_inf B r_inf P i a (has_inf i a) ci1 f1)
            (mapIHInf stage A k_fin r_fin has_inf B r_inf P i a (has_inf i a) ci
              (fun j w _ => iwRecAcc stage A k_fin r_fin has_inf B r_inf P step ⟨j, w.1⟩ w.2)) := by
      rintro ci1 rfl f1 hf1
      exact heq_of_eq (mapIHInf_ext stage A k_fin r_fin has_inf B r_inf P i a (has_inf i a) ci1 f1 _
        (fun j w h1 _ => hf1 j w h1))
    exact h2 _ (hli _) _ (fun _ _ _ => rfl)

end Defs

end PureIW

end Silicon2LTT.Sem
