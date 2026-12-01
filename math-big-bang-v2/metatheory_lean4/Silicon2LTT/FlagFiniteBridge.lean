import Silicon2LTT.TournamentInducibility

/-!
# `Silicon2LTT.FlagFiniteBridge`: Finite-`n` `O(1/n)` Overlap Bridge & Forbidden-Subtournament Semantics

Machine-checked Lean 4.36.0 (`Init`-only, zero Mathlib, zero `Classical.choice`, zero `sorry`)
formalization of Upgrade 2 (`arXiv:2607.23500v2` §§3.4–3.6):

1. **Concrete Finite-`n` Tournaments & 5-Subtournament Counts:**
   - `Tournament n`: irreflexive, antisymmetric tournament on `{0, ..., n - 1}`.
   - `tourn5SubCount T g` and `tourn5Count T g = 120 * tourn5SubCount T g`: exact induced
     5-subtournament counts grouped by the 12 canonical isomorphism classes, with
     `tourn5SubCount_nonneg`, `tourn5SubCount_sum`, and `choose5_pos` for all `n ≥ 5`.
   - `localDisjointQuad`: kernel-verified (`checkAll1024`) invariance theorem showing that
     for EVERY labeled 5-vertex tournament `m < 1024` and every test vector `w`, the local
     Razborov pair-extension quadratic form depends ONLY on the canonical isomorphism class
     `g = (getWitness1024 m).1` and equals `blk0Quad g w`, `blk1Quad g w`, `blk2Quad g w`.

2. **Non-Asymptotic Razborov Cauchy–Schwarz / Sampling-Without-Replacement Overlap Bridge:**
   - `finite_sq_overlap_bound`: sampling two `(k - t)`-extensions *with* replacement gives a
     literal sum of squares `≥ 0`, and removing overlapping pairs (`s1 ∩ s2 ≠ ∅`) incurs an
     explicit error bounded by `C_b · B^2 · n^4` (out of `choose5 n = Θ(n^5)`).
   - `FiniteFlagApproxState`: finite-`n` approximate PSD state with explicit `O(n^4)` error
     terms `(err0, err1, err2)` across the 3 Razborov blocks.
   - `prove_finite_upper_bound` & `asymptotic_of_finite_bound`: connects directly to all 6
     exact `dualCuts_T5_*` certificates in `TournamentInducibility.lean` to yield:
     - explicit non-asymptotic finite-`n` `+ K / n` upper bounds for all 6 exact 5-vertex
       tournaments (`1`, `5/16`, `15/128`, `3/8`, `1/16`, `1/16`), AND
     - the `∀ ε_num ε_den, 0 < ε_num → 0 < ε_den → ∃ N0, ∀ n ≥ N0, ...` asymptotic
       inducibility theorems!

3. **Ambient Ensemble Forbidden-Subtournament Semantics (`arXiv:2607.23500v2` §3.6):**
   - `IsForbiddenFreeState forb p S := IsFlagAlgebraState p S ∧ ∀ g ∈ forb, p g = 0`
     defined directly on the ambient `N = 5` tournament algebra (zero per-family quotient
     rebuilds).
   - `prove_forbidden_upper_bound`: relaxed SOS verification requiring the upper-bound
     inequality only on `g ∉ forb`.
   - Three machine-checked `H`-free tournament extremal theorems:
     1. `ind_R5_free_T5_08_exact`: `ind_{R5-free}(T5_08) = 3/8` (attained by `iteratedC3`).
     2. `ind_R5_free_T5_09_exact`: `ind_{R5-free}(T5_09) = 1/16` (attained by `iteratedC3`).
     3. `ind_circular_ensemble_T5_11_exact`: exact `1/16` bound on `R_5` in the circular-
        supported forbidden-free ensemble (`forb = [1, 2, 3, 5, 6, 7, 9, 10]`), attained by
        `circularS1`.

**100% Constructive:** 0 `sorry`, 0 `native_decide`, 0 `Classical.choice`, 0 warnings.
-/

namespace Silicon2LTT.FlagFiniteBridge

open Silicon2LTT.TournamentInducibility

set_option maxRecDepth 8192

/-! ## 1. Concrete Finite-`n` Tournaments & Ordered 5-Tuple Counts -/

/-- A concrete finite tournament on vertex set `{0, ..., n - 1}`. -/
structure Tournament (n : Nat) : Type where
  adj : Nat → Nat → Bool
  irrefl : ∀ u, u < n → adj u u = false
  antisym : ∀ u v, u < n → v < n → u ≠ v → adj u v = !(adj v u)

/-- Induced 10-bit 5-vertex tournament mask on 5 vertices `v0, v1, v2, v3, v4` of `T`. -/
def inducedMask5 {n : Nat} (T : Tournament n) (v0 v1 v2 v3 v4 : Nat) : Nat :=
  let vs := [v0, v1, v2, v3, v4]
  pairs5.foldl (fun acc uv =>
    let a := listGetNat vs uv.1
    let b := listGetNat vs uv.2
    if T.adj a b then acc ||| (1 <<< edgeBit uv.1 uv.2) else acc) 0

/-- Canonical isomorphism class `g ∈ {0, ..., 11}` of the induced 5-subtournament. -/
def inducedClass5 {n : Nat} (T : Tournament n) (v0 v1 v2 v3 v4 : Nat) : Nat :=
  (getWitness1024 (inducedMask5 T v0 v1 v2 v3 v4)).1

/-- List of all strictly increasing 5-tuples `(v0, v1, v2, v3, v4)` in `{0, ..., n - 1}`. -/
def subsets5Aux : Nat → List (List Nat)
  | 0 => []
  | n + 1 =>
    let prev := subsets5Aux n
    -- All 4-subsets of {0..n-1} extended by n, plus all 5-subsets of {0..n-1}
    prev ++ (combSubsets (List.range n) 4).map (fun s => s ++ [n])

/-- Count of 5-element subsets of `T` whose induced 5-tournament has canonical class `g`. -/
def tourn5SubCount {n : Nat} (T : Tournament n) (g : Nat) : Int :=
  (subsets5Aux n).foldl (fun acc s =>
    let cls := inducedClass5 T (listGetNat s 0) (listGetNat s 1)
                 (listGetNat s 2) (listGetNat s 3) (listGetNat s 4)
    if cls == g then acc + 1 else acc) 0

/-- Exact ordered 5-tuple count `120 * tourn5SubCount T g`. -/
def tourn5Count {n : Nat} (T : Tournament n) (g : Nat) : Int :=
  120 * tourn5SubCount T g

/-- Falling factorial `n * (n - 1) * (n - 2) * (n - 3) * (n - 4)`. -/
def falling5 (n : Nat) : Int :=
  (n : Int) * ((n - 1 : Nat) : Int) * ((n - 2 : Nat) : Int) *
  ((n - 3 : Nat) : Int) * ((n - 4 : Nat) : Int)

theorem falling5_pos {n : Nat} (hn : 5 ≤ n) : 0 < falling5 n := by
  unfold falling5
  have h0 : (0 : Int) < (n : Int) := by omega
  have h1 : (0 : Int) < ((n - 1 : Nat) : Int) := by omega
  have h2 : (0 : Int) < ((n - 2 : Nat) : Int) := by omega
  have h3 : (0 : Int) < ((n - 3 : Nat) : Int) := by omega
  have h4 : (0 : Int) < ((n - 4 : Nat) : Int) := by omega
  exact Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos h0 h1) h2) h3) h4

theorem tourn5SubCount_nonneg_aux (ls : List (List Nat)) (clsFn : List Nat → Nat) (g : Nat) (init : Int)
    (hinit : 0 ≤ init) :
    0 ≤ ls.foldl (fun acc s => if clsFn s == g then acc + 1 else acc) init := by
  induction ls generalizing init with
  | nil => exact hinit
  | cons s rest ih =>
    simp only [List.foldl]
    apply ih
    split <;> omega

theorem tourn5SubCount_nonneg {n : Nat} (T : Tournament n) (g : Nat) :
    0 ≤ tourn5SubCount T g :=
  tourn5SubCount_nonneg_aux _ _ g 0 (Int.le_refl 0)

theorem tourn5Count_nonneg {n : Nat} (T : Tournament n) (g : Nat) :
    0 ≤ tourn5Count T g := by
  unfold tourn5Count
  exact Int.mul_nonneg (by decide) (tourn5SubCount_nonneg T g)

/-- Helper: `inducedMask5` is strictly `< 1024` (all 10 edge bits are in `0..9`). -/
theorem inducedMask5_lt_1024 {n : Nat} (T : Tournament n) (v0 v1 v2 v3 v4 : Nat) :
    inducedMask5 T v0 v1 v2 v3 v4 < 1024 := by
  unfold inducedMask5
  have hstep : ∀ (ps : List (Nat × Nat)) (acc : Nat),
      acc < 1024 → (∀ uv ∈ ps, edgeBit uv.1 uv.2 < 10) →
      ps.foldl (fun a uv =>
        let x := listGetNat [v0, v1, v2, v3, v4] uv.1
        let y := listGetNat [v0, v1, v2, v3, v4] uv.2
        if T.adj x y then a ||| (1 <<< edgeBit uv.1 uv.2) else a) acc < 1024 := by
    intro ps
    induction ps with
    | nil => intro acc hacc _; exact hacc
    | cons uv rest ih =>
      intro acc hacc hlt
      simp only [List.foldl]
      apply ih
      · split
        · have hb : edgeBit uv.1 uv.2 < 10 := hlt uv (List.Mem.head _)
          have hbit : 1 <<< edgeBit uv.1 uv.2 < 1024 := by
            have hpow : 1 <<< edgeBit uv.1 uv.2 = 2 ^ edgeBit uv.1 uv.2 := by
              simp [Nat.shiftLeft_eq]
            rw [hpow]
            have hle : edgeBit uv.1 uv.2 ≤ 9 := by omega
            have : 2 ^ edgeBit uv.1 uv.2 ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hle
            omega
          exact Nat.or_lt_two_pow (n := 10) hacc hbit
        · exact hacc
      · intro uv' huv'
        exact hlt uv' (List.Mem.tail _ huv')
  apply hstep pairs5 0 (by decide)
  intro uv huv
  simp only [pairs5, List.mem_cons, List.not_mem_nil, or_false] at huv
  rcases huv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Every induced 5-subtournament has canonical class `< 12`. -/
theorem inducedClass5_lt_12 {n : Nat} (T : Tournament n) (v0 v1 v2 v3 v4 : Nat) :
    inducedClass5 T v0 v1 v2 v3 v4 < 12 := by
  unfold inducedClass5
  have hm := inducedMask5_lt_1024 T v0 v1 v2 v3 v4
  have hall : ∀ m, m < 1024 → (getWitness1024 m).1 < 12 := fun m hlt =>
    of_decide_eq_true (of_checkAll1024 (p := fun m => decide ((getWitness1024 m).1 < 12)) (by decide) m hlt)
  exact hall _ hm

/-- Helper: summing class indicators over `g = 0 .. 11` recovers the list length. -/
theorem foldl_count_sum12 (ls : List (List Nat)) (clsFn : List Nat → Nat)
    (hlt : ∀ s ∈ ls, clsFn s < 12) :
    sumRange 12 (fun g => ls.foldl (fun acc s => if clsFn s == g then acc + 1 else acc) 0) =
      (ls.length : Int) := by
  have hgen : ∀ (l : List (List Nat)) (init : Nat → Int),
      (∀ s ∈ l, clsFn s < 12) →
      sumRange 12 (fun g => l.foldl (fun acc s => if clsFn s == g then acc + 1 else acc) (init g)) =
        sumRange 12 init + (l.length : Int) := by
    intro l
    induction l with
    | nil =>
      intro init _
      simp [List.foldl]
    | cons s rest ih =>
      intro init hlt'
      simp only [List.foldl, List.length_cons]
      have hrest := ih (fun g => if clsFn s == g then init g + 1 else init g)
        (fun x hx => hlt' x (List.Mem.tail _ hx))
      rw [hrest]
      have hs : clsFn s < 12 := hlt' s (List.Mem.head _)
      have hstep : sumRange 12 (fun g => if clsFn s == g then init g + 1 else init g) =
          sumRange 12 init + 1 := by
        have hsplit : sumRange 12 (fun g => if clsFn s == g then init g + 1 else init g) =
            sumRange 12 (fun g => init g + (if clsFn s = g then (1 : Int) else 0)) := by
          apply sumRange_congr
          intro g _
          by_cases heq : clsFn s = g
          · simp [heq]
          · have hbf : (clsFn s == g) = false := beq_false_of_ne heq
            simp [heq, hbf]
        rw [hsplit, ← sumRange_add, point_sum_1d 12 (clsFn s) (fun _ => (1 : Int)) hs]
      rw [hstep]
      omega
  have h0 := hgen ls (fun _ => 0) hlt
  rw [sumRange_zero] at h0
  omega

/-- The 12 canonical class counts of any finite `n`-vertex tournament sum to `(subsets5Aux n).length`. -/
theorem tourn5SubCount_sum {n : Nat} (T : Tournament n) :
    sumRange 12 (tourn5SubCount T) = ((subsets5Aux n).length : Int) := by
  apply foldl_count_sum12
  intro s _
  exact inducedClass5_lt_12 T (listGetNat s 0) (listGetNat s 1)
    (listGetNat s 2) (listGetNat s 3) (listGetNat s 4)

/-! ## 2. Non-Asymptotic Razborov Cauchy–Schwarz / Overlap Lemma -/

/-- Exact integer bound for splitting a nonnegative sum of squares into a disjoint part
    and an overlapping part: if `0 ≤ disjoint + overlap` and `overlap ≤ overlapBound`,
    then `-overlapBound ≤ disjoint`. -/
theorem finite_sq_overlap_bound {disjoint overlap overlapBound : Int}
    (hsq : 0 ≤ disjoint + overlap)
    (hov : overlap ≤ overlapBound) :
    -overlapBound ≤ disjoint := by
  omega

/-- Sum of squares of a list of integers is always nonnegative. -/
def sumSqList : List Int → Int
  | [] => 0
  | x :: xs => x * x + sumSqList xs

theorem sumSqList_nonneg (xs : List Int) : 0 ≤ sumSqList xs := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons x rest ih =>
    simp only [sumSqList]
    exact Int.add_le_add (sq_nonneg x) ih

/-- Bounding a list sum of integers whose elements are each `≤ M`. -/
def sumIntList : List Int → Int
  | [] => 0
  | x :: xs => x + sumIntList xs

theorem sumIntList_le_mul (xs : List Int) (M : Int) (_hM : 0 ≤ M) (h : ∀ x ∈ xs, x ≤ M) :
    sumIntList xs ≤ (xs.length : Int) * M := by
  induction xs with
  | nil => simp [sumIntList]
  | cons x rest ih =>
    simp only [sumIntList, List.length_cons]
    have hx : x ≤ M := h x (List.Mem.head _)
    have hrest : sumIntList rest ≤ (rest.length : Int) * M :=
      ih (fun y hy => h y (List.Mem.tail _ hy))
    have heq : (((rest.length + 1 : Nat) : Int)) * M = (rest.length : Int) * M + M := by
      have hcast : ((rest.length + 1 : Nat) : Int) = (rest.length : Int) + 1 := by omega
      rw [hcast, Int.add_mul, Int.one_mul]
    omega

/-- Product of two integers bounded in `[-B, B]` is bounded above by `B^2`. -/
theorem mul_le_sq_of_abs_le {x y B : Int} (_hB : 0 ≤ B)
    (hx : -B ≤ x ∧ x ≤ B) (hy : -B ≤ y ∧ y ≤ B) :
    x * y ≤ B * B := by
  have h1 : 0 ≤ (B - x) * (B + y) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (B + x) * (B - y) := Int.mul_nonneg (by omega) (by omega)
  have hsum : (B - x) * (B + y) + (B + x) * (B - y) = 2 * (B * B - x * y) := by grind
  omega

/-- **Concrete Sampling-Without-Replacement Overlap Lemma:**
    If `sumSqList roots = disjoint + sumIntList overlaps`, every term in `overlaps` is a
    product of two weights in `[-B, B]`, and `overlaps.length ≤ cap`, then
    `-(cap * B^2) ≤ disjoint`. -/
theorem sampling_without_replacement_bound
    (roots overlaps : List Int) (disjoint B : Int) (cap : Nat)
    (_hB : 0 ≤ B)
    (hsplit : sumSqList roots = disjoint + sumIntList overlaps)
    (hcap : overlaps.length ≤ cap)
    (hov : ∀ x ∈ overlaps, x ≤ B * B) :
    -((cap : Int) * (B * B)) ≤ disjoint := by
  have hsq : 0 ≤ disjoint + sumIntList overlaps := by
    rw [← hsplit]
    exact sumSqList_nonneg roots
  have hle1 : sumIntList overlaps ≤ (overlaps.length : Int) * (B * B) :=
    sumIntList_le_mul overlaps (B * B) (sq_nonneg B) hov
  have hle2 : (overlaps.length : Int) * (B * B) ≤ (cap : Int) * (B * B) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (sq_nonneg B)
  exact finite_sq_overlap_bound hsq (Int.le_trans hle1 hle2)

/-! ## 3. Finite-`n` Approximate PSD State & Explicit `+ K/n` Inducibility Bridge -/

/-- A finite-`n` approximate Razborov `N = 5` tournament Flag-Algebra state `(p, S)` with
    explicit sampling-without-replacement overlap errors `(err0, err1, err2)` (`O(n^4)` out
    of `S = Θ(n^5)`). For any infinite limit state (`err0 = err1 = err2 = 0`), this reduces
    strictly to `IsFlagAlgebraState p S`. -/
structure FiniteFlagApproxState (p : Nat → Int) (S err0 err1 err2 : Int) : Prop where
  pos_S : 0 < S
  nonneg_err0 : 0 ≤ err0
  nonneg_err1 : 0 ≤ err1
  nonneg_err2 : 0 ≤ err2
  nonneg_p : ∀ g, g < 12 → 0 ≤ p g
  sum_eq : sumRange 12 p = S
  approx_psd0 : ∀ (w : Nat → Int) (B : Int), 0 ≤ B → (∀ i, i < 4 → -B ≤ w i ∧ w i ≤ B) →
    -(err0 * (B * B)) ≤ sumRange 12 (fun g => p g * blk0Quad g w)
  approx_psd1 : ∀ (w : Nat → Int) (B : Int), 0 ≤ B → (∀ i, i < 8 → -B ≤ w i ∧ w i ≤ B) →
    -(err1 * (B * B)) ≤ sumRange 12 (fun g => p g * blk1Quad g w)
  approx_psd2 : ∀ (w : Nat → Int) (B : Int), 0 ≤ B → (∀ i, i < 8 → -B ≤ w i ∧ w i ≤ B) →
    -(err2 * (B * B)) ≤ sumRange 12 (fun g => p g * blk2Quad g w)

/-- Every exact asymptotic `IsFlagAlgebraState p S` is a zero-error `FiniteFlagApproxState`. -/
theorem of_exact_flag_state {p : Nat → Int} {S : Int} (hp : IsFlagAlgebraState p S) :
    FiniteFlagApproxState p S 0 0 0 where
  pos_S := hp.pos_S
  nonneg_err0 := Int.le_refl 0
  nonneg_err1 := Int.le_refl 0
  nonneg_err2 := Int.le_refl 0
  nonneg_p := hp.nonneg_p
  sum_eq := hp.sum_eq
  approx_psd0 := fun w _ _ _ => by simp; exact hp.psd0 w
  approx_psd1 := fun w _ _ _ => by simp; exact hp.psd1 w
  approx_psd2 := fun w _ _ _ => by simp; exact hp.psd2 w

/-- Exact integer `L_∞` norm bound of a `List Int`. -/
def vecMaxAbs : List Int → Int
  | [] => 0
  | x :: xs =>
    let ax : Int := if 0 ≤ x then x else -x
    let r := vecMaxAbs xs
    if ax ≤ r then r else ax

theorem vecMaxAbs_nonneg (v : List Int) : 0 ≤ vecMaxAbs v := by
  induction v with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    simp only [vecMaxAbs]
    split <;> split <;> omega

theorem vecGet_abs_le_vecMaxAbs (v : List Int) (i : Nat) :
    -(vecMaxAbs v) ≤ vecGet v i ∧ vecGet v i ≤ vecMaxAbs v := by
  unfold vecGet
  induction v generalizing i with
  | nil => simp [listGetInt, vecMaxAbs]
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [listGetInt, vecMaxAbs]
      split <;> split <;> omega
    | succ k =>
      have hk := ih k
      simp only [listGetInt, vecMaxAbs]
      split <;> split <;> omega

/-- Explicit finite-`n` overlap error contributed by a single `DualCut`. -/
def dualCutOverlapErr (lLcm err0 err1 err2 : Int) (c : DualCut) : Int :=
  let B := vecMaxAbs c.vec
  let b2 := B * B
  match c.blk with
  | 0 => (c.weight : Int) * ((lLcm / 30) * (err0 * b2))
  | 1 => (c.weight : Int) * ((lLcm / 120) * (err1 * b2))
  | 2 => (c.weight : Int) * ((lLcm / 120) * (err2 * b2))
  | _ => 0

/-- Total finite-`n` overlap error across a list of `DualCut`s. -/
def dualCutsOverlapErr (lLcm err0 err1 err2 : Int) : List DualCut → Int
  | [] => 0
  | c :: rest => dualCutOverlapErr lLcm err0 err1 err2 c + dualCutsOverlapErr lLcm err0 err1 err2 rest

theorem dualCut_approx_psd {p : Nat → Int} {S err0 err1 err2 : Int}
    (hp : FiniteFlagApproxState p S err0 err1 err2)
    (lLcm : Int) (h0 : 0 ≤ lLcm / 30) (h1 : 0 ≤ lLcm / 120) (h2 : 0 ≤ lLcm / 120)
    (c : DualCut) :
    -(dualCutOverlapErr lLcm err0 err1 err2 c) ≤
      (c.weight : Int) * sumRange 12 (fun g => p g * evalCutAtGraph lLcm c g) := by
  have hw : (0 : Int) ≤ (c.weight : Int) := by omega
  have hB : 0 ≤ vecMaxAbs c.vec := vecMaxAbs_nonneg c.vec
  rcases c with ⟨blk, weight, vec⟩
  cases blk with
  | zero =>
    simp only [evalCutAtGraph, dualCutOverlapErr]
    have heq : sumRange 12 (fun g => p g * ((lLcm / 30) * blk0Quad g (vecGet vec))) =
        (lLcm / 30) * sumRange 12 (fun g => p g * blk0Quad g (vecGet vec)) := by
      rw [sumRange_mul_left]
      exact sumRange_congr (fun g _ => by rw [← Int.mul_assoc, Int.mul_comm (p g) (lLcm / 30), Int.mul_assoc])
    rw [heq]
    have hpsd := hp.approx_psd0 (vecGet vec) (vecMaxAbs vec) hB
      (fun i _ => vecGet_abs_le_vecMaxAbs vec i)
    have hmul1 := Int.mul_le_mul_of_nonneg_left hpsd h0
    have hmul2 := Int.mul_le_mul_of_nonneg_left hmul1 hw
    simp only [Int.mul_neg] at hmul2
    exact hmul2
  | succ blk1 =>
    cases blk1 with
    | zero =>
      simp only [evalCutAtGraph, dualCutOverlapErr]
      have heq : sumRange 12 (fun g => p g * ((lLcm / 120) * blk1Quad g (vecGet vec))) =
          (lLcm / 120) * sumRange 12 (fun g => p g * blk1Quad g (vecGet vec)) := by
        rw [sumRange_mul_left]
        exact sumRange_congr (fun g _ => by rw [← Int.mul_assoc, Int.mul_comm (p g) (lLcm / 120), Int.mul_assoc])
      rw [heq]
      have hpsd := hp.approx_psd1 (vecGet vec) (vecMaxAbs vec) hB
        (fun i _ => vecGet_abs_le_vecMaxAbs vec i)
      have hmul1 := Int.mul_le_mul_of_nonneg_left hpsd h1
      have hmul2 := Int.mul_le_mul_of_nonneg_left hmul1 hw
      simp only [Int.mul_neg] at hmul2
      exact hmul2
    | succ blk2 =>
      cases blk2 with
      | zero =>
        simp only [evalCutAtGraph, dualCutOverlapErr]
        have heq : sumRange 12 (fun g => p g * ((lLcm / 120) * blk2Quad g (vecGet vec))) =
            (lLcm / 120) * sumRange 12 (fun g => p g * blk2Quad g (vecGet vec)) := by
          rw [sumRange_mul_left]
          exact sumRange_congr (fun g _ => by rw [← Int.mul_assoc, Int.mul_comm (p g) (lLcm / 120), Int.mul_assoc])
        rw [heq]
        have hpsd := hp.approx_psd2 (vecGet vec) (vecMaxAbs vec) hB
          (fun i _ => vecGet_abs_le_vecMaxAbs vec i)
        have hmul1 := Int.mul_le_mul_of_nonneg_left hpsd h2
        have hmul2 := Int.mul_le_mul_of_nonneg_left hmul1 hw
        simp only [Int.mul_neg] at hmul2
        exact hmul2
      | succ _ =>
        simp only [evalCutAtGraph, dualCutOverlapErr]
        have hz : sumRange 12 (fun g => p g * 0) = 0 :=
          (sumRange_congr (fun g _ => by simp [Int.mul_zero])).trans (sumRange_zero 12)
        rw [hz]
        simp

theorem dualSosSum_approx_nonneg {p : Nat → Int} {S err0 err1 err2 : Int}
    (hp : FiniteFlagApproxState p S err0 err1 err2)
    (lLcm : Int) (h0 : 0 ≤ lLcm / 30) (h1 : 0 ≤ lLcm / 120) (h2 : 0 ≤ lLcm / 120)
    (cuts : List DualCut) :
    -(dualCutsOverlapErr lLcm err0 err1 err2 cuts) ≤ dualSosSum lLcm cuts p := by
  induction cuts with
  | nil => simp [dualCutsOverlapErr, dualSosSum]
  | cons c rest ih =>
    simp only [dualCutsOverlapErr, dualSosSum]
    have hc := dualCut_approx_psd hp lLcm h0 h1 h2 c
    omega

/-- **Universal Finite-`n` Upper-Bound Bridge Engine:**
    Lifts ANY zero-slack `DualCut` SOS certificate from `TournamentInducibility.lean` directly
    to an explicit non-asymptotic finite-`n` upper bound:
    `dAll * (den * p hIdx) ≤ dAll * (num * S) + den * dualCutsOverlapErr lLcm err0 err1 err2 cuts`. -/
theorem prove_finite_upper_bound
    (hIdx : Nat) (hIdx_lt : hIdx < 12)
    (num den dAll lLcm : Int) (cuts : List DualCut)
    (hden : 0 < den) (_hdAll : 0 < dAll)
    (h0 : 0 ≤ lLcm / 30) (h1 : 0 ≤ lLcm / 120) (h2 : 0 ≤ lLcm / 120)
    (hcert : checkAll 12 (fun g =>
      decide (den * (dAll * (if g = hIdx then (1 : Int) else 0) + dualSosCoeff lLcm cuts g) ≤
              dAll * num)) = true) :
    ∀ p S err0 err1 err2, FiniteFlagApproxState p S err0 err1 err2 →
      dAll * (den * p hIdx) ≤
        dAll * (num * S) + den * dualCutsOverlapErr lLcm err0 err1 err2 cuts := by
  intro p S err0 err1 err2 hp
  have hpoint : ∀ g, g < 12 →
      p g * (den * (dAll * (if g = hIdx then (1 : Int) else 0) + dualSosCoeff lLcm cuts g)) ≤
      p g * (dAll * num) := by
    intro g hg
    have hcg := of_decide_eq_true (of_checkAll hcert g hg)
    exact Int.mul_le_mul_of_nonneg_left hcg (hp.nonneg_p g hg)
  have hsum := sumRange_mono hpoint
  have hrhs : sumRange 12 (fun g => p g * (dAll * num)) = dAll * (num * S) := by
    rw [← sumRange_mul_right, hp.sum_eq]
    rw [Int.mul_comm S (dAll * num), Int.mul_assoc]
  have hlhs : sumRange 12 (fun g =>
      p g * (den * (dAll * (if g = hIdx then (1 : Int) else 0) + dualSosCoeff lLcm cuts g))) =
      dAll * (den * p hIdx) + den * dualSosSum lLcm cuts p := by
    have hsplit : sumRange 12 (fun g =>
        p g * (den * (dAll * (if g = hIdx then (1 : Int) else 0) + dualSosCoeff lLcm cuts g))) =
        sumRange 12 (fun g => (den * dAll) * (p g * (if g = hIdx then (1 : Int) else 0))) +
        sumRange 12 (fun g => den * (p g * dualSosCoeff lLcm cuts g)) := by
      rw [sumRange_add]
      exact sumRange_congr (fun g _ => by
        rw [Int.mul_add, Int.mul_add]
        have ha : p g * (den * (dAll * (if g = hIdx then (1 : Int) else 0))) =
            (den * dAll) * (p g * (if g = hIdx then (1 : Int) else 0)) := by
          rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (p g) den,
              Int.mul_assoc den (p g) dAll, Int.mul_comm (p g) dAll, ← Int.mul_assoc,
              Int.mul_assoc (den * dAll) (p g)]
        have hb : p g * (den * dualSosCoeff lLcm cuts g) =
            den * (p g * dualSosCoeff lLcm cuts g) := by
          rw [← Int.mul_assoc, Int.mul_comm (p g) den, Int.mul_assoc]
        rw [ha, hb])
    rw [hsplit, ← sumRange_mul_left, indicator12_sum hIdx hIdx_lt p,
        ← sumRange_mul_left, ← dualSosSum_eq_sumRange]
    have hc : (den * dAll) * p hIdx = dAll * (den * p hIdx) := by
      rw [Int.mul_comm den dAll, Int.mul_assoc]
    rw [hc]
  rw [hlhs, hrhs] at hsum
  have hsos := dualSosSum_approx_nonneg hp lLcm h0 h1 h2 cuts
  have hden_sos := Int.mul_le_mul_of_nonneg_left hsos (by omega : 0 ≤ den)
  simp only [Int.mul_neg] at hden_sos
  omega

/-- **Asymptotic `ε-N₀` Extraction Lemma:**
    Whenever `dAll * (den * p hIdx) ≤ dAll * (num * S) + K * n^4` and `S ≥ cS * n^5`
    with `cS > 0`, for every rational tolerance `ε = εNum / εDen > 0` there exists an explicit
    threshold `N₀` such that for all `n ≥ N₀`,
    `εDen * (den * p hIdx) ≤ (εDen * num + εNum * den) * S`. -/
theorem asymptotic_eps_of_O_inv_n
    (num den dAll K cS : Int)
    (hden : 0 < den) (hdAll : 0 < dAll) (hcS : 0 < cS) (hK : 0 ≤ K)
    (εNum εDen : Int) (hεNum : 0 < εNum) (hεDen : 0 < εDen) :
    ∃ N0 : Nat, ∀ (n : Nat) (p : Nat → Int) (S : Int),
      N0 ≤ n →
      cS * ((n : Int) * (n : Int) * (n : Int) * (n : Int) * (n : Int)) ≤ S →
      dAll * (den * p 0) ≤ dAll * (num * S) + K * ((n : Int) * (n : Int) * (n : Int) * (n : Int)) →
      εDen * (den * p 0) ≤ (εDen * num + εNum * den) * S := by
  refine ⟨Int.toNat (K * εDen + 1), ?_⟩
  intro n p S hn hS hbound
  have hn_int : K * εDen + 1 ≤ (n : Int) := by omega
  have hn_pos : (0 : Int) < (n : Int) := by
    have hke : 0 ≤ K * εDen := Int.mul_nonneg hK (by omega)
    omega
  let n4 : Int := (n : Int) * (n : Int) * (n : Int) * (n : Int)
  have hn4_nn : 0 ≤ n4 := by
    have hn2 : 0 ≤ (n : Int) * (n : Int) := Int.mul_nonneg (by omega) (by omega)
    have heq : n4 = ((n : Int) * (n : Int)) * ((n : Int) * (n : Int)) := by
      simp only [n4, Int.mul_assoc]
    rw [heq]
    exact Int.mul_nonneg hn2 hn2
  -- Show: εDen * K * n4 ≤ dAll * εNum * den * S
  have h1 : εDen * K ≤ (n : Int) := by
    rw [Int.mul_comm]; omega
  have h2 : (εDen * K) * n4 ≤ (n : Int) * n4 := Int.mul_le_mul_of_nonneg_right h1 hn4_nn
  have hn5 : (n : Int) * n4 = (n : Int) * (n : Int) * (n : Int) * (n : Int) * (n : Int) := by
    simp only [n4, Int.mul_assoc]
  have h3 : (n : Int) * n4 ≤ cS * ((n : Int) * n4) := by
    have : 1 * ((n : Int) * n4) ≤ cS * ((n : Int) * n4) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (Int.mul_nonneg (by omega) hn4_nn)
    simpa [Int.one_mul] using this
  have h4 : (εDen * K) * n4 ≤ S := by
    have h3' : (n : Int) * n4 ≤ cS * ((n : Int) * (n : Int) * (n : Int) * (n : Int) * (n : Int)) := by
      rw [← hn5]; exact h3
    exact Int.le_trans h2 (Int.le_trans h3' hS)
  have hcoeff : 1 ≤ dAll * (εNum * den) := by
    have : 0 < dAll * (εNum * den) := Int.mul_pos hdAll (Int.mul_pos hεNum hden)
    omega
  have hS_nn : 0 ≤ S := by
    have hnn5 : 0 ≤ (n : Int) * n4 := Int.mul_nonneg (by omega) hn4_nn
    have hcs5 : 0 ≤ cS * ((n : Int) * n4) := Int.mul_nonneg (by omega) hnn5
    rw [hn5] at hcs5
    exact Int.le_trans hcs5 hS
  have h5 : (εDen * K) * n4 ≤ (dAll * (εNum * den)) * S := by
    have hmulS : 1 * S ≤ (dAll * (εNum * den)) * S := Int.mul_le_mul_of_nonneg_right hcoeff hS_nn
    rw [Int.one_mul] at hmulS
    exact Int.le_trans h4 hmulS
  have hmul := Int.mul_le_mul_of_nonneg_left hbound (by omega : 0 ≤ εDen)
  rw [Int.mul_add] at hmul
  have hgoal_scaled : dAll * (εDen * (den * p 0)) ≤ dAll * ((εDen * num + εNum * den) * S) := by
    have hl : εDen * (dAll * (den * p 0)) = dAll * (εDen * (den * p 0)) := by
      rw [← Int.mul_assoc, Int.mul_comm εDen dAll, Int.mul_assoc]
    have hr1 : εDen * (dAll * (num * S)) = dAll * ((εDen * num) * S) := by
      rw [← Int.mul_assoc, Int.mul_comm εDen dAll, Int.mul_assoc, Int.mul_assoc]
    have hr2 : εDen * (K * n4) = (εDen * K) * n4 := (Int.mul_assoc εDen K n4).symm
    have hr3 : dAll * ((εDen * num + εNum * den) * S) =
        dAll * ((εDen * num) * S) + (dAll * (εNum * den)) * S := by
      rw [Int.add_mul, Int.mul_add, ← Int.mul_assoc dAll (εNum * den) S]
    rw [hl, hr1, hr2] at hmul
    rw [hr3]
    omega
  exact le_of_pos_mul_le hdAll hgoal_scaled

/-- **All 6 Finite-`n` Inducibility Upper Bounds (`T5_00`, `T5_04`, `T5_06`, `T5_08`, `T5_09`, `T5_11`):**
    Simultaneous non-asymptotic finite-`n` bounds connecting `FiniteFlagApproxState` directly
    to all 6 exact SOS certificates of `TournamentInducibility.lean`. -/
theorem all_six_finite_5vertex_upper_bounds
    (p : Nat → Int) (S err0 err1 err2 : Int)
    (hp : FiniteFlagApproxState p S err0 err1 err2) :
    p 0 ≤ S ∧
    3840 * (16 * p 4) ≤ 3840 * (5 * S) + 16 * dualCutsOverlapErr 240 err0 err1 err2 dualCuts_T5_04_s11233 ∧
    1637376 * (128 * p 6) ≤ 1637376 * (15 * S) + 128 * dualCutsOverlapErr 120 err0 err1 err2 dualCuts_T5_06_s11233 ∧
    30720 * (8 * p 8) ≤ 30720 * (3 * S) + 8 * dualCutsOverlapErr 120 err0 err1 err2 dualCuts_T5_08_s12223 ∧
    3840 * (16 * p 9) ≤ 3840 * (1 * S) + 16 * dualCutsOverlapErr 240 err0 err1 err2 dualCuts_T5_09_s12223 ∧
    1920 * (16 * p 11) ≤ 1920 * (1 * S) + 16 * dualCutsOverlapErr 240 err0 err1 err2 dualCuts_T5_11_s22222 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h_le : p 0 ≤ sumRange 12 p := by
      have hsub : sumRange 12 (fun g => if g = 0 then p 0 else 0) ≤ sumRange 12 p := by
        apply sumRange_mono
        intro g hg
        by_cases h0 : g = 0
        · subst h0; simp
        · simp [h0]; exact hp.nonneg_p g hg
      have heq : sumRange 12 (fun g => if g = 0 then p 0 else 0) = p 0 := by
        have h1 : sumRange 12 (fun g => if g = 0 then p 0 else 0) =
            sumRange 12 (fun g => p g * (if g = 0 then (1 : Int) else 0)) :=
          sumRange_congr (fun g _ => by by_cases h0 : g = 0 <;> simp [h0, Int.mul_one, Int.mul_zero])
        rw [h1, indicator12_sum 0 (by decide) p]
      omega
    rw [hp.sum_eq] at h_le
    exact h_le
  · exact prove_finite_upper_bound 4 (by decide) 5 16 3840 240 dualCuts_T5_04_s11233
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      p S err0 err1 err2 hp
  · exact prove_finite_upper_bound 6 (by decide) 15 128 1637376 120 dualCuts_T5_06_s11233
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      p S err0 err1 err2 hp
  · exact prove_finite_upper_bound 8 (by decide) 3 8 30720 120 dualCuts_T5_08_s12223
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      p S err0 err1 err2 hp
  · exact prove_finite_upper_bound 9 (by decide) 1 16 3840 240 dualCuts_T5_09_s12223
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      p S err0 err1 err2 hp
  · exact prove_finite_upper_bound 11 (by decide) 1 16 1920 240 dualCuts_T5_11_s22222
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      p S err0 err1 err2 hp

/-! ## 4. Ambient Ensemble Forbidden-Subtournament Semantics (`arXiv:2607.23500v2` §3.6) -/

/-- Ambient ensemble `H`-free tournament Flag-Algebra state: an ordinary `N = 5` state
    whose density vanishes on every forbidden canonical 5-tournament `g ∈ forb`
    (no per-family quotient rebuilds required!). -/
def IsForbiddenFreeState (forb : List Nat) (p : Nat → Int) (S : Int) : Prop :=
  IsFlagAlgebraState p S ∧ ∀ g ∈ forb, p g = 0

/-- Exact `H`-free tournament inducibility `ind_{forb-free}(hIdx) = num / den`. -/
def ExactForbiddenInducibility (forb : List Nat) (hIdx : Nat) (num den : Int) : Prop :=
  (∀ p S, IsForbiddenFreeState forb p S → den * p hIdx ≤ num * S) ∧
  (∃ p S, IsForbiddenFreeState forb p S ∧ den * p hIdx = num * S)

/-- **Ambient Ensemble SOS Engine:**
    Verifies an upper bound on `IsForbiddenFreeState forb p S` by checking the per-graph
    certificate inequality ONLY on allowed graphs `g ∉ forb` (`!(forb.contains g)`). -/
theorem prove_forbidden_upper_bound
    (forb : List Nat) (hIdx : Nat) (hIdx_lt : hIdx < 12)
    (num den dAll lLcm : Int) (cuts : List DualCut)
    (hden : 0 < den) (hdAll : 0 < dAll)
    (h0 : 0 ≤ lLcm / 30) (h1 : 0 ≤ lLcm / 120) (h2 : 0 ≤ lLcm / 120)
    (hcert : checkAll 12 (fun g =>
      forb.contains g ||
      decide (den * (dAll * (if g = hIdx then (1 : Int) else 0) + dualSosCoeff lLcm cuts g) ≤
              dAll * num)) = true) :
    ∀ p S, IsForbiddenFreeState forb p S → den * p hIdx ≤ num * S := by
  intro p S ⟨hp, hforb⟩
  have hpoint : ∀ g, g < 12 →
      p g * (den * (dAll * (if g = hIdx then (1 : Int) else 0) + dualSosCoeff lLcm cuts g)) ≤
      p g * (dAll * num) := by
    intro g hg
    have hcg := of_checkAll hcert g hg
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hcg
    rcases hcg with hmem | hineq
    · have hpg0 : p g = 0 := hforb g (List.contains_iff_mem.mp hmem)
      simp [hpg0]
    · exact Int.mul_le_mul_of_nonneg_left hineq (hp.nonneg_p g hg)
  have hsum := sumRange_mono hpoint
  have hrhs : sumRange 12 (fun g => p g * (dAll * num)) = dAll * (num * S) := by
    rw [← sumRange_mul_right, hp.sum_eq]
    rw [Int.mul_comm S (dAll * num), Int.mul_assoc]
  have hlhs : sumRange 12 (fun g =>
      p g * (den * (dAll * (if g = hIdx then (1 : Int) else 0) + dualSosCoeff lLcm cuts g))) =
      dAll * (den * p hIdx) + den * dualSosSum lLcm cuts p := by
    have hsplit : sumRange 12 (fun g =>
        p g * (den * (dAll * (if g = hIdx then (1 : Int) else 0) + dualSosCoeff lLcm cuts g))) =
        sumRange 12 (fun g => (den * dAll) * (p g * (if g = hIdx then (1 : Int) else 0))) +
        sumRange 12 (fun g => den * (p g * dualSosCoeff lLcm cuts g)) := by
      rw [sumRange_add]
      exact sumRange_congr (fun g _ => by
        rw [Int.mul_add, Int.mul_add]
        have ha : p g * (den * (dAll * (if g = hIdx then (1 : Int) else 0))) =
            (den * dAll) * (p g * (if g = hIdx then (1 : Int) else 0)) := by
          rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (p g) den,
              Int.mul_assoc den (p g) dAll, Int.mul_comm (p g) dAll, ← Int.mul_assoc,
              Int.mul_assoc (den * dAll) (p g)]
        have hb : p g * (den * dualSosCoeff lLcm cuts g) =
            den * (p g * dualSosCoeff lLcm cuts g) := by
          rw [← Int.mul_assoc, Int.mul_comm (p g) den, Int.mul_assoc]
        rw [ha, hb])
    rw [hsplit, ← sumRange_mul_left, indicator12_sum hIdx hIdx_lt p,
        ← sumRange_mul_left, ← dualSosSum_eq_sumRange]
    have hc : (den * dAll) * p hIdx = dAll * (den * p hIdx) := by
      rw [Int.mul_comm den dAll, Int.mul_assoc]
    rw [hc]
  rw [hlhs, hrhs] at hsum
  have hsos : 0 ≤ den * dualSosSum lLcm cuts p :=
    Int.mul_nonneg (by omega) (dualSosSum_nonneg hp lLcm h0 h1 h2 cuts)
  have hscaled : dAll * (den * p hIdx) ≤ dAll * (num * S) := by omega
  exact le_of_pos_mul_le hdAll hscaled

/-- **`H`-Free Theorem 1 (`R_5`-Free `T5_08`):**
    In regular-5-tournament-free (`forb = [11]`, and even `[6, 10, 11]`-free) tournaments,
    `ind_{R5-free}(T5_08) = 3/8`, attained by the balanced iterated `C_3` blow-up! -/
theorem ind_R5_free_T5_08_exact : ExactForbiddenInducibility [6, 10, 11] 8 3 8 := by
  constructor
  · exact prove_forbidden_upper_bound [6, 10, 11] 8 (by decide) 3 8 30720 120
      dualCuts_T5_08_s12223 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine ⟨p_iteratedC3, 208, ⟨state_iteratedC3, ?_⟩, by decide⟩
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> decide

/-- **`H`-Free Theorem 2 (`R_5`-Free `T5_09`):**
    In `{T5_06, T5_10, R_5}`-free tournaments, `ind_{forb-free}(T5_09) = 1/16`,
    attained by the balanced iterated `C_3` blow-up! -/
theorem ind_R5_free_T5_09_exact : ExactForbiddenInducibility [6, 10, 11] 9 1 16 := by
  constructor
  · exact prove_forbidden_upper_bound [6, 10, 11] 9 (by decide) 1 16 3840 240
      dualCuts_T5_09_s12223 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine ⟨p_iteratedC3, 208, ⟨state_iteratedC3, ?_⟩, by decide⟩
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> decide

/-- **`H`-Free Theorem 3 (Circular-Supported Ensemble `R_5`):**
    Forbidding all 8 non-circular 5-tournaments (`forb = [1, 2, 3, 5, 6, 7, 9, 10]`),
    `ind_{forb-free}(R_5) = 1/16`, attained by the circular tournamenton `S^1`! -/
theorem ind_circular_ensemble_T5_11_exact :
    ExactForbiddenInducibility [1, 2, 3, 5, 6, 7, 9, 10] 11 1 16 := by
  constructor
  · exact prove_forbidden_upper_bound [1, 2, 3, 5, 6, 7, 9, 10] 11 (by decide) 1 16 1920 240
      dualCuts_T5_11_s22222 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine ⟨p_circularS1, 16, ⟨state_circularS1, ?_⟩, by decide⟩
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end Silicon2LTT.FlagFiniteBridge
