/-!
# `Silicon2LTT.AlgebraicInducibility`: Exact Quadratic-Integer (`ℤ[√d]`) SOS Certificates

Machine-checked Lean 4.36.0 (`Init`-only, zero Mathlib, zero `Float`, zero `Real`,
zero `Classical.choice`) formalization of:

1. **Constructive Ordered Quadratic Integer Ring `QuadInt d` (`a + b √d`):**
   - Exact ring operations (`+`, `-`, `*`, `ofInt`, `smul`) and ring axioms (`add_comm`,
     `add_assoc`, `mul_comm`, `mul_assoc`, `left_distrib`, `right_distrib`).
   - Exact integer-only nonnegativity predicate `QuadNonneg d x` (no floats, no reals, no
     choice!) and decidable checker `quadNonnegBool d x` with soundness `of_quadNonnegBool`.
   - Constructive proofs of order closure (`quadNonneg_add`, `quadNonneg_smul`), transitivity
     (`quadLe_trans`), and the **fundamental SOS lemma** `quadNonneg_sq : QuadNonneg d (x * x)`.

2. **All 4-Vertex Tournament Inducibilities (`|G_4| = 4`, `N = 4` Flag Algebra):**
   - `T4_0` transitive `[0,1,2,3]`, `T4_1` `C_3 + sink` `[1,1,1,3]`, `T4_2` strong `[1,1,2,2]`,
     `T4_3` `source + C_3` `[0,2,2,2]` and the `4 × 4` Razborov pair-extension block (`t=2, k=3`).
   - `ind_T4_0_upper`: `p(T4_0) ≤ S` (`ind(T4_0) = 1`).
   - `ind_T4_2_upper` & `state4_circularS1`: `ind(T4_2) = 1/2` (1-cut SOS `v = (1, 0, 0, -1)`,
     attained by circular tournamenton `S^1`).
   - `ind_T4_1_quad5_upper` & `ind_T4_3_quad5_upper`: **exact algebraic-irrational `ℤ[√5]`
     SOS upper bounds** `10 · p(T4_1) ≤ (3√5 - 5) · S` and `10 · p(T4_3) ≤ (3√5 - 5) · S`,
     certified by 1-cut `QuadInt 5` eigenvectors `v = (√5 - 1, -2, 0, 0)` and
     `w = (0, -2, 0, √5 - 1)`.

**100% Constructive:** 0 `sorry`, 0 `native_decide`, 0 `Classical.choice`, 0 `Float`, 0 warnings.
-/

namespace Silicon2LTT.AlgebraicInducibility

/-! ## 1. Constructive Ordered Quadratic Ring `QuadInt d` (`a + b √d`) -/

/-- Exact quadratic integer `a + b √d` over `Int` (`d : Nat`). -/
structure QuadInt (d : Nat) : Type where
  a : Int
  b : Int
deriving DecidableEq, Repr

namespace QuadInt

variable {d : Nat}

def ofInt (n : Int) : QuadInt d := ⟨n, 0⟩
def zero : QuadInt d := ⟨0, 0⟩
def one : QuadInt d := ⟨1, 0⟩
def sqrtD : QuadInt d := ⟨0, 1⟩

def add (x y : QuadInt d) : QuadInt d := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : QuadInt d) : QuadInt d := ⟨-x.a, -x.b⟩
def sub (x y : QuadInt d) : QuadInt d := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : QuadInt d) : QuadInt d :=
  ⟨x.a * y.a + (d : Int) * (x.b * y.b), x.a * y.b + x.b * y.a⟩
def smul (c : Int) (x : QuadInt d) : QuadInt d := ⟨c * x.a, c * x.b⟩

instance : Add (QuadInt d) := ⟨QuadInt.add⟩
instance : Neg (QuadInt d) := ⟨QuadInt.neg⟩
instance : Sub (QuadInt d) := ⟨QuadInt.sub⟩
instance : Mul (QuadInt d) := ⟨QuadInt.mul⟩
instance : OfNat (QuadInt d) 0 := ⟨QuadInt.zero⟩
instance : OfNat (QuadInt d) 1 := ⟨QuadInt.one⟩

@[ext]
theorem ext {x y : QuadInt d} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp_all

theorem add_def (x y : QuadInt d) : x + y = ⟨x.a + y.a, x.b + y.b⟩ := rfl
theorem sub_def (x y : QuadInt d) : x - y = ⟨x.a - y.a, x.b - y.b⟩ := rfl
theorem neg_def (x : QuadInt d) : -x = ⟨-x.a, -x.b⟩ := rfl
theorem mul_def (x y : QuadInt d) :
    x * y = ⟨x.a * y.a + (d : Int) * (x.b * y.b), x.a * y.b + x.b * y.a⟩ := rfl

theorem add_comm (x y : QuadInt d) : x + y = y + x := by
  ext <;> simp [add_def, Int.add_comm]

theorem add_assoc (x y z : QuadInt d) : (x + y) + z = x + (y + z) := by
  ext <;> simp [add_def, Int.add_assoc]

theorem zero_add (x : QuadInt d) : (0 : QuadInt d) + x = x := by
  ext <;> exact Int.zero_add _

theorem add_zero (x : QuadInt d) : x + (0 : QuadInt d) = x := by
  ext <;> exact Int.add_zero _

theorem mul_comm (x y : QuadInt d) : x * y = y * x := by
  ext <;> simp only [mul_def] <;> grind

theorem one_mul (x : QuadInt d) : (1 : QuadInt d) * x = x := by
  ext
  · change 1 * x.a + (d : Int) * (0 * x.b) = x.a; grind
  · change 1 * x.b + 0 * x.a = x.b; grind

theorem mul_one (x : QuadInt d) : x * (1 : QuadInt d) = x := by
  rw [mul_comm, one_mul]

theorem zero_mul (x : QuadInt d) : (0 : QuadInt d) * x = 0 := by
  ext
  · change 0 * x.a + (d : Int) * (0 * x.b) = 0; grind
  · change 0 * x.b + 0 * x.a = 0; grind

theorem mul_zero (x : QuadInt d) : x * (0 : QuadInt d) = 0 := by
  rw [mul_comm, zero_mul]

theorem left_distrib (x y z : QuadInt d) : x * (y + z) = x * y + x * z := by
  ext <;> simp only [mul_def, add_def] <;> grind

theorem right_distrib (x y z : QuadInt d) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem mul_assoc (x y z : QuadInt d) : (x * y) * z = x * (y * z) := by
  ext <;> simp only [mul_def] <;> grind

theorem smul_eq_ofInt_mul (c : Int) (x : QuadInt d) : smul c x = ofInt c * x := by
  ext <;> simp only [smul, ofInt, mul_def] <;> grind

/-! ### Exact Integer-Only Order Predicate `QuadNonneg d` (`a + b √d ≥ 0`) -/

/-- Exact integer-only nonnegativity predicate for `a + b √d ≥ 0` (`d : Nat`). -/
def QuadNonneg (d : Nat) (x : QuadInt d) : Prop :=
  (0 ≤ x.a ∧ 0 ≤ x.b) ∨
  (0 ≤ x.a ∧ x.b < 0 ∧ (d : Int) * (x.b * x.b) ≤ x.a * x.a) ∨
  (x.a < 0 ∧ 0 < x.b ∧ x.a * x.a ≤ (d : Int) * (x.b * x.b))

/-- Decidable boolean test for `QuadNonneg d x`. -/
def quadNonnegBool (d : Nat) (x : QuadInt d) : Bool :=
  (decide (0 ≤ x.a) && decide (0 ≤ x.b)) ||
  (decide (0 ≤ x.a) && decide (x.b < 0) && decide ((d : Int) * (x.b * x.b) ≤ x.a * x.a)) ||
  (decide (x.a < 0) && decide (0 < x.b) && decide (x.a * x.a ≤ (d : Int) * (x.b * x.b)))

theorem of_quadNonnegBool {d : Nat} {x : QuadInt d} (h : quadNonnegBool d x = true) :
    QuadNonneg d x := by
  unfold quadNonnegBool at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (⟨ha, hb⟩ | ⟨⟨ha, hb⟩, hsq⟩) | ⟨⟨ha, hb⟩, hsq⟩
  · exact Or.inl ⟨ha, hb⟩
  · exact Or.inr (Or.inl ⟨ha, hb, hsq⟩)
  · exact Or.inr (Or.inr ⟨ha, hb, hsq⟩)

/-- Ordering `x ≤ y` defined as `QuadNonneg d (y - x)`. -/
def QuadLe (d : Nat) (x y : QuadInt d) : Prop := QuadNonneg d (y - x)

theorem int_sq_nonneg (z : Int) : 0 ≤ z * z := by
  cases z with
  | ofNat m =>
    change (0 : Int) ≤ Int.ofNat (m * m)
    simp only [Int.ofNat_eq_natCast]; omega
  | negSucc m =>
    change (0 : Int) ≤ Int.ofNat ((m + 1) * (m + 1))
    simp only [Int.ofNat_eq_natCast]; omega

theorem int_mul_le_mul_of_nonneg {a b c e : Int}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b) (hce : c ≤ e) : a * c ≤ b * e := by
  have h1 : a * c ≤ b * c := Int.mul_le_mul_of_nonneg_right hab hc
  have hb : 0 ≤ b := Int.le_trans ha hab
  have h2 : b * c ≤ b * e := Int.mul_le_mul_of_nonneg_left hce hb
  exact Int.le_trans h1 h2

/-- If `0 ≤ u, v` and `u^2 ≤ v^2`, then `u ≤ v`. -/
theorem le_of_sq_le_sq {u v : Int} (hu : 0 ≤ u) (hv : 0 ≤ v) (hsq : u * u ≤ v * v) : u ≤ v := by
  by_cases huv : u ≤ v
  · exact huv
  · have hpos : 0 < (u - v) * (u + v) := Int.mul_pos (by omega) (by omega)
    have hid : (u - v) * (u + v) = u * u - v * v := by grind
    omega

/-- Fundamental SOS lemma: every square in `QuadInt d` is constructively nonnegative! -/
theorem quadNonneg_sq (d : Nat) (x : QuadInt d) : QuadNonneg d (x * x) := by
  have hd : (0 : Int) ≤ (d : Int) := Int.natCast_nonneg d
  have ha2 : 0 ≤ x.a * x.a := int_sq_nonneg x.a
  have hdb2 : 0 ≤ (d : Int) * (x.b * x.b) := Int.mul_nonneg hd (int_sq_nonneg x.b)
  have hre : 0 ≤ (x * x).a := by simp only [mul_def]; omega
  by_cases him : 0 ≤ (x * x).b
  · exact Or.inl ⟨hre, him⟩
  · refine Or.inr (Or.inl ⟨hre, by omega, ?_⟩)
    simp only [mul_def]
    have hdiff_sq : 0 ≤ (x.a * x.a - (d : Int) * (x.b * x.b)) * (x.a * x.a - (d : Int) * (x.b * x.b)) :=
      int_sq_nonneg _
    have hexpand :
        (x.a * x.a + (d : Int) * (x.b * x.b)) * (x.a * x.a + (d : Int) * (x.b * x.b)) -
        (d : Int) * ((x.a * x.b + x.b * x.a) * (x.a * x.b + x.b * x.a)) =
        (x.a * x.a - (d : Int) * (x.b * x.b)) * (x.a * x.a - (d : Int) * (x.b * x.b)) := by
      grind
    omega

theorem quadNonneg_ofInt (d : Nat) {n : Int} (hn : 0 ≤ n) : QuadNonneg d (ofInt n) :=
  Or.inl ⟨hn, Int.le_refl 0⟩

/-- Auxiliary mixed-sign addition lemma (case `xa + ya ≥ 0, xb + yb < 0` with `x:(+,-), y:(-,+)`). -/
private theorem add_mixed_ge (d : Nat) {p q r s : Int}
    (hp : 0 ≤ p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (h1 : (d : Int) * (r * r) ≤ p * p) (h2 : q * q ≤ (d : Int) * (s * s))
    (_hpq : q ≤ p) (hrs : s < r) :
    (d : Int) * ((r - s) * (r - s)) ≤ (p - q) * (p - q) := by
  have hd : (0 : Int) ≤ (d : Int) := Int.natCast_nonneg d
  have hqr_sq : (q * r) * (q * r) ≤ (p * s) * (p * s) := by
    have hl : (q * r) * (q * r) = (q * q) * (r * r) := by grind
    have hrr : (p * s) * (p * s) = (p * p) * (s * s) := by grind
    rw [hl, hrr]
    by_cases hd0 : d = 0
    · subst hd0
      have hq0 : q * q ≤ 0 := by simpa using h2
      have hq0' : 0 ≤ q * q := int_sq_nonneg q
      have hqq : q * q = 0 := by omega
      rw [hqq, Int.zero_mul]
      exact Int.mul_nonneg (int_sq_nonneg p) (int_sq_nonneg s)
    · have hdpos : (0 : Int) < (d : Int) := by omega
      have hmul : (d : Int) * ((q * q) * (r * r)) ≤ (d : Int) * ((p * p) * (s * s)) := by
        have hA : (d : Int) * ((q * q) * (r * r)) = (q * q) * ((d : Int) * (r * r)) := by grind
        have hB : (d : Int) * ((p * p) * (s * s)) = ((d : Int) * (s * s)) * (p * p) := by grind
        rw [hA, hB]
        exact int_mul_le_mul_of_nonneg (int_sq_nonneg q) (Int.mul_nonneg hd (int_sq_nonneg r)) h2 h1
      by_cases hres : (q * q) * (r * r) ≤ (p * p) * (s * s)
      · exact hres
      · have hbad := Int.mul_lt_mul_of_pos_left (by omega : (p * p) * (s * s) < (q * q) * (r * r)) hdpos
        omega
  have hqr : q * r ≤ p * s :=
    le_of_sq_le_sq (Int.mul_nonneg (by omega) (by omega)) (Int.mul_nonneg hp (by omega)) hqr_sq
  have hlin : p * (r - s) ≤ (p - q) * r := by grind
  have hlin_nn : 0 ≤ p * (r - s) := Int.mul_nonneg hp (by omega)
  have hsq_lin : (p * (r - s)) * (p * (r - s)) ≤ ((p - q) * r) * ((p - q) * r) :=
    int_mul_le_mul_of_nonneg hlin_nn hlin_nn hlin hlin
  have hm : ((d : Int) * (r * r)) * ((r - s) * (r - s)) ≤ (p * p) * ((r - s) * (r - s)) :=
    Int.mul_le_mul_of_nonneg_right h1 (int_sq_nonneg _)
  have hid1 : (r * r) * ((d : Int) * ((r - s) * (r - s))) = ((d : Int) * (r * r)) * ((r - s) * (r - s)) := by grind
  have hid2 : (p * p) * ((r - s) * (r - s)) = (p * (r - s)) * (p * (r - s)) := by grind
  have hid3 : ((p - q) * r) * ((p - q) * r) = (r * r) * ((p - q) * (p - q)) := by grind
  have hr2_pos : 0 < r * r := Int.mul_pos hr hr
  by_cases hgoal : (d : Int) * ((r - s) * (r - s)) ≤ (p - q) * (p - q)
  · exact hgoal
  · have hbad := Int.mul_lt_mul_of_pos_left (by omega : (p - q) * (p - q) < (d : Int) * ((r - s) * (r - s))) hr2_pos
    omega

/-- Auxiliary mixed-sign addition lemma (case `xa + ya < 0` with `x:(+,-), y:(-,+)`). -/
private theorem add_mixed_lt (d : Nat) {p q r s : Int}
    (hp : 0 < p) (hq : 0 ≤ q) (hr : 0 < r) (hs : 0 < s)
    (h1 : p * p ≤ (d : Int) * (r * r)) (h2 : (d : Int) * (s * s) ≤ q * q)
    (hpq : q < p) :
    s < r ∧ (p - q) * (p - q) ≤ (d : Int) * ((r - s) * (r - s)) := by
  have hd : (0 : Int) ≤ (d : Int) := Int.natCast_nonneg d
  have hq_lt_p : q * q < p * p := by
    have hpos : 0 < (p - q) * (p + q) := Int.mul_pos (by omega) (by omega)
    have hid : (p - q) * (p + q) = p * p - q * q := by grind
    omega
  have hd_pos : (0 : Int) < (d : Int) := by
    by_cases hd0 : d = 0
    · subst hd0; simp at h1; have := int_sq_nonneg p; omega
    · omega
  have hsr : s < r := by
    by_cases hle : r ≤ s
    · have hsq : r * r ≤ s * s := int_mul_le_mul_of_nonneg (by omega) (by omega) hle hle
      have hmul := Int.mul_le_mul_of_nonneg_left hsq hd
      omega
    · omega
  refine ⟨hsr, ?_⟩
  have hps_sq : (p * s) * (p * s) ≤ (q * r) * (q * r) := by
    have hl : (p * s) * (p * s) = (p * p) * (s * s) := by grind
    have hrr : (q * r) * (q * r) = (q * q) * (r * r) := by grind
    rw [hl, hrr]
    have hmul : (d : Int) * ((p * p) * (s * s)) ≤ (d : Int) * ((q * q) * (r * r)) := by
      have hA : (d : Int) * ((p * p) * (s * s)) = (p * p) * ((d : Int) * (s * s)) := by grind
      have hB : (d : Int) * ((q * q) * (r * r)) = ((d : Int) * (r * r)) * (q * q) := by grind
      rw [hA, hB]
      exact int_mul_le_mul_of_nonneg (int_sq_nonneg p) (Int.mul_nonneg hd (int_sq_nonneg s)) h1 h2
    by_cases hres : (p * p) * (s * s) ≤ (q * q) * (r * r)
    · exact hres
    · have hbad := Int.mul_lt_mul_of_pos_left (by omega : (q * q) * (r * r) < (p * p) * (s * s)) hd_pos
      omega
  have hps : p * s ≤ q * r :=
    le_of_sq_le_sq (Int.mul_nonneg (by omega) (by omega)) (Int.mul_nonneg hq (by omega)) hps_sq
  have hlin : (p - q) * r ≤ p * (r - s) := by grind
  have hlin_nn : 0 ≤ (p - q) * r := Int.mul_nonneg (by omega) (by omega)
  have hsq_lin : ((p - q) * r) * ((p - q) * r) ≤ (p * (r - s)) * (p * (r - s)) :=
    int_mul_le_mul_of_nonneg hlin_nn hlin_nn hlin hlin
  have hm : (p * p) * ((r - s) * (r - s)) ≤ ((d : Int) * (r * r)) * ((r - s) * (r - s)) :=
    Int.mul_le_mul_of_nonneg_right h1 (int_sq_nonneg _)
  have hid1 : ((p - q) * r) * ((p - q) * r) = (r * r) * ((p - q) * (p - q)) := by grind
  have hid2 : (p * (r - s)) * (p * (r - s)) = (p * p) * ((r - s) * (r - s)) := by grind
  have hid3 : ((d : Int) * (r * r)) * ((r - s) * (r - s)) = (r * r) * ((d : Int) * ((r - s) * (r - s))) := by grind
  have hr2_pos : 0 < r * r := Int.mul_pos hr hr
  by_cases hgoal : (p - q) * (p - q) ≤ (d : Int) * ((r - s) * (r - s))
  · exact hgoal
  · have hbad := Int.mul_lt_mul_of_pos_left (by omega : (d : Int) * ((r - s) * (r - s)) < (p - q) * (p - q)) hr2_pos
    omega

/-- Constructive closure of `QuadNonneg d` under addition. -/
theorem quadNonneg_add (d : Nat) {x y : QuadInt d}
    (hx : QuadNonneg d x) (hy : QuadNonneg d y) : QuadNonneg d (x + y) := by
  have hd : (0 : Int) ≤ (d : Int) := Int.natCast_nonneg d
  by_cases ha : 0 ≤ x.a + y.a
  · by_cases hb : 0 ≤ x.b + y.b
    · exact Or.inl ⟨by simp only [add_def]; exact ha, by simp only [add_def]; exact hb⟩
    · refine Or.inr (Or.inl ⟨by simp only [add_def]; exact ha, by simp only [add_def]; omega, ?_⟩)
      simp only [add_def]
      rcases hx with ⟨hxa, hxb⟩ | ⟨hxa, hxb, hxsq⟩ | ⟨hxa, hxb, hxsq⟩ <;>
      rcases hy with ⟨hya, hyb⟩ | ⟨hya, hyb, hysq⟩ | ⟨hya, hyb, hysq⟩
      · omega
      · have h1 : (x.b + y.b) * (x.b + y.b) ≤ y.b * y.b := by
          have hpos : 0 ≤ (-x.b) * (x.b + 2 * y.b) :=
            Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
          have hid : (-x.b) * (x.b + 2 * y.b) = y.b * y.b - (x.b + y.b) * (x.b + y.b) := by grind
          omega
        have h2 : y.a * y.a ≤ (x.a + y.a) * (x.a + y.a) :=
          int_mul_le_mul_of_nonneg hya hya (by omega) (by omega)
        have h3 := Int.mul_le_mul_of_nonneg_left h1 hd
        omega
      · omega
      · have h1 : (x.b + y.b) * (x.b + y.b) ≤ x.b * x.b := by
          have hpos : 0 ≤ (-y.b) * (2 * x.b + y.b) :=
            Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
          have hid : (-y.b) * (2 * x.b + y.b) = x.b * x.b - (x.b + y.b) * (x.b + y.b) := by grind
          omega
        have h2 : x.a * x.a ≤ (x.a + y.a) * (x.a + y.a) :=
          int_mul_le_mul_of_nonneg hxa hxa (by omega) (by omega)
        have h3 := Int.mul_le_mul_of_nonneg_left h1 hd
        omega
      · have hprod : ((d : Int) * (x.b * y.b)) * ((d : Int) * (x.b * y.b)) ≤ (x.a * y.a) * (x.a * y.a) := by
          have hl : ((d : Int) * (x.b * y.b)) * ((d : Int) * (x.b * y.b)) =
              ((d : Int) * (x.b * x.b)) * ((d : Int) * (y.b * y.b)) := by grind
          have hrr : (x.a * y.a) * (x.a * y.a) = (x.a * x.a) * (y.a * y.a) := by grind
          rw [hl, hrr]
          exact int_mul_le_mul_of_nonneg (Int.mul_nonneg hd (int_sq_nonneg x.b))
            (Int.mul_nonneg hd (int_sq_nonneg y.b)) hxsq hysq
        have hcross : (d : Int) * (x.b * y.b) ≤ x.a * y.a :=
          le_of_sq_le_sq
            (Int.mul_nonneg hd (Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)))
            (Int.mul_nonneg hxa hya) hprod
        have hexp_l : (d : Int) * ((x.b + y.b) * (x.b + y.b)) =
            (d : Int) * (x.b * x.b) + 2 * ((d : Int) * (x.b * y.b)) + (d : Int) * (y.b * y.b) := by grind
        have hexp_r : (x.a + y.a) * (x.a + y.a) = x.a * x.a + 2 * (x.a * y.a) + y.a * y.a := by grind
        omega
      · have h := add_mixed_ge d (p := x.a) (q := -y.a) (r := -x.b) (s := y.b)
          hxa (by omega) (by omega) hyb
          (by rw [Int.neg_mul_neg]; exact hxsq)
          (by rw [Int.neg_mul_neg]; exact hysq)
          (by omega) (by omega)
        have h1 : (-x.b - y.b) * (-x.b - y.b) = (x.b + y.b) * (x.b + y.b) := by grind
        have h2 : (x.a - -y.a) * (x.a - -y.a) = (x.a + y.a) * (x.a + y.a) := by grind
        rw [h1, h2] at h; exact h
      · omega
      · have h := add_mixed_ge d (p := y.a) (q := -x.a) (r := -y.b) (s := x.b)
          hya (by omega) (by omega) hxb
          (by rw [Int.neg_mul_neg]; exact hysq)
          (by rw [Int.neg_mul_neg]; exact hxsq)
          (by omega) (by omega)
        have h1 : (-y.b - x.b) * (-y.b - x.b) = (x.b + y.b) * (x.b + y.b) := by grind
        have h2 : (y.a - -x.a) * (y.a - -x.a) = (x.a + y.a) * (x.a + y.a) := by grind
        rw [h1, h2] at h; exact h
      · omega
  · have hcases : 0 < x.b + y.b ∧ (x.a + y.a) * (x.a + y.a) ≤ (d : Int) * ((x.b + y.b) * (x.b + y.b)) := by
      rcases hx with ⟨hxa, hxb⟩ | ⟨hxa, hxb, hxsq⟩ | ⟨hxa, hxb, hxsq⟩ <;>
      rcases hy with ⟨hya, hyb⟩ | ⟨hya, hyb, hysq⟩ | ⟨hya, hyb, hysq⟩
      · omega
      · omega
      · refine ⟨by omega, ?_⟩
        have h1 : (x.a + y.a) * (x.a + y.a) ≤ y.a * y.a := by
          have hpos : 0 ≤ (-x.a) * (x.a + 2 * y.a) :=
            Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
          have hid : (-x.a) * (x.a + 2 * y.a) = y.a * y.a - (x.a + y.a) * (x.a + y.a) := by grind
          omega
        have h2 : y.b * y.b ≤ (x.b + y.b) * (x.b + y.b) :=
          int_mul_le_mul_of_nonneg (by omega) (by omega) (by omega) (by omega)
        have h3 := Int.mul_le_mul_of_nonneg_left h2 hd
        omega
      · omega
      · omega
      · have ⟨hsr, hsq⟩ := add_mixed_lt d (p := -y.a) (q := x.a) (r := y.b) (s := -x.b)
          (by omega) hxa hyb (by omega)
          (by rw [Int.neg_mul_neg]; exact hysq)
          (by rw [Int.neg_mul_neg]; exact hxsq)
          (by omega)
        have h1 : (-y.a - x.a) * (-y.a - x.a) = (x.a + y.a) * (x.a + y.a) := by grind
        have h2 : (y.b - -x.b) * (y.b - -x.b) = (x.b + y.b) * (x.b + y.b) := by grind
        rw [h1, h2] at hsq
        exact ⟨by omega, hsq⟩
      · refine ⟨by omega, ?_⟩
        have h1 : (x.a + y.a) * (x.a + y.a) ≤ x.a * x.a := by
          have hpos : 0 ≤ (-y.a) * (2 * x.a + y.a) :=
            Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
          have hid : (-y.a) * (2 * x.a + y.a) = x.a * x.a - (x.a + y.a) * (x.a + y.a) := by grind
          omega
        have h2 : x.b * x.b ≤ (x.b + y.b) * (x.b + y.b) :=
          int_mul_le_mul_of_nonneg (by omega) (by omega) (by omega) (by omega)
        have h3 := Int.mul_le_mul_of_nonneg_left h2 hd
        omega
      · have ⟨hsr, hsq⟩ := add_mixed_lt d (p := -x.a) (q := y.a) (r := x.b) (s := -y.b)
          (by omega) hya hxb (by omega)
          (by rw [Int.neg_mul_neg]; exact hxsq)
          (by rw [Int.neg_mul_neg]; exact hysq)
          (by omega)
        have h1 : (-x.a - y.a) * (-x.a - y.a) = (x.a + y.a) * (x.a + y.a) := by grind
        have h2 : (x.b - -y.b) * (x.b - -y.b) = (x.b + y.b) * (x.b + y.b) := by grind
        rw [h1, h2] at hsq
        exact ⟨by omega, hsq⟩
      · refine ⟨by omega, ?_⟩
        have hprod : (x.a * y.a) * (x.a * y.a) ≤ ((d : Int) * (x.b * y.b)) * ((d : Int) * (x.b * y.b)) := by
          have hl : (x.a * y.a) * (x.a * y.a) = (x.a * x.a) * (y.a * y.a) := by grind
          have hrr : ((d : Int) * (x.b * y.b)) * ((d : Int) * (x.b * y.b)) =
              ((d : Int) * (x.b * x.b)) * ((d : Int) * (y.b * y.b)) := by grind
          rw [hl, hrr]
          exact int_mul_le_mul_of_nonneg (int_sq_nonneg x.a) (int_sq_nonneg y.a) hxsq hysq
        have hcross : x.a * y.a ≤ (d : Int) * (x.b * y.b) :=
          le_of_sq_le_sq (Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega))
            (Int.mul_nonneg hd (Int.mul_nonneg (by omega) (by omega))) hprod
        have hexp_l : (x.a + y.a) * (x.a + y.a) = x.a * x.a + 2 * (x.a * y.a) + y.a * y.a := by grind
        have hexp_r : (d : Int) * ((x.b + y.b) * (x.b + y.b)) =
            (d : Int) * (x.b * x.b) + 2 * ((d : Int) * (x.b * y.b)) + (d : Int) * (y.b * y.b) := by grind
        omega
    exact Or.inr (Or.inr ⟨by simp only [add_def]; omega, by simp only [add_def]; exact hcases.1, by simp only [add_def]; exact hcases.2⟩)

/-- Scalar multiplication by a nonnegative `Int` preserves `QuadNonneg d`. -/
theorem quadNonneg_smul (d : Nat) {c : Int} (hc : 0 ≤ c) {x : QuadInt d}
    (hx : QuadNonneg d x) : QuadNonneg d (smul c x) := by
  by_cases hc0 : c = 0
  · subst hc0
    exact Or.inl ⟨by simp [smul], by simp [smul]⟩
  · have hcpos : 0 < c := by omega
    have hc2 : 0 ≤ c * c := int_sq_nonneg c
    have hsq_a : (c * x.a) * (c * x.a) = (c * c) * (x.a * x.a) := by grind
    have hsq_b : (d : Int) * ((c * x.b) * (c * x.b)) = (c * c) * ((d : Int) * (x.b * x.b)) := by grind
    rcases hx with ⟨ha, hb⟩ | ⟨ha, hb, hsq⟩ | ⟨ha, hb, hsq⟩
    · exact Or.inl ⟨Int.mul_nonneg hc ha, Int.mul_nonneg hc hb⟩
    · refine Or.inr (Or.inl ⟨Int.mul_nonneg hc ha, Int.mul_neg_of_pos_of_neg hcpos hb, ?_⟩)
      simp only [smul]; rw [hsq_a, hsq_b]; exact Int.mul_le_mul_of_nonneg_left hsq hc2
    · refine Or.inr (Or.inr ⟨Int.mul_neg_of_pos_of_neg hcpos ha, Int.mul_pos hcpos hb, ?_⟩)
      simp only [smul]; rw [hsq_a, hsq_b]; exact Int.mul_le_mul_of_nonneg_left hsq hc2

theorem quadNonneg_of_smul (d : Nat) {k : Int} (hk : 0 < k) {x : QuadInt d}
    (hx : QuadNonneg d (smul k x)) : QuadNonneg d x := by
  have hk2 : 0 < k * k := Int.mul_pos hk hk
  have h1 : (k * x.a) * (k * x.a) = (k * k) * (x.a * x.a) := by grind
  have h2 : (d : Int) * ((k * x.b) * (k * x.b)) = (k * k) * ((d : Int) * (x.b * x.b)) := by grind
  rcases hx with ⟨ha, hb⟩ | ⟨ha, hb, hsq⟩ | ⟨ha, hb, hsq⟩
  · simp only [smul] at ha hb
    have ha' : 0 ≤ x.a := by
      by_cases h : 0 ≤ x.a; · exact h
      · have := Int.mul_neg_of_pos_of_neg hk (by omega : x.a < 0); omega
    have hb' : 0 ≤ x.b := by
      by_cases h : 0 ≤ x.b; · exact h
      · have := Int.mul_neg_of_pos_of_neg hk (by omega : x.b < 0); omega
    exact Or.inl ⟨ha', hb'⟩
  · simp only [smul] at ha hb hsq
    have ha' : 0 ≤ x.a := by
      by_cases h : 0 ≤ x.a; · exact h
      · have := Int.mul_neg_of_pos_of_neg hk (by omega : x.a < 0); omega
    have hb' : x.b < 0 := by
      by_cases h : x.b < 0; · exact h
      · have := Int.mul_nonneg (by omega : 0 ≤ k) (by omega : 0 ≤ x.b); omega
    refine Or.inr (Or.inl ⟨ha', hb', ?_⟩)
    rw [h1, h2] at hsq
    by_cases hle : (d : Int) * (x.b * x.b) ≤ x.a * x.a
    · exact hle
    · have := Int.mul_lt_mul_of_pos_left (by omega : x.a * x.a < (d : Int) * (x.b * x.b)) hk2
      omega
  · simp only [smul] at ha hb hsq
    have ha' : x.a < 0 := by
      by_cases h : x.a < 0; · exact h
      · have := Int.mul_nonneg (by omega : 0 ≤ k) (by omega : 0 ≤ x.a); omega
    have hb' : 0 < x.b := by
      by_cases h : 0 < x.b; · exact h
      · have := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ k) (by omega : x.b ≤ 0); omega
    refine Or.inr (Or.inr ⟨ha', hb', ?_⟩)
    rw [h1, h2] at hsq
    by_cases hle : x.a * x.a ≤ (d : Int) * (x.b * x.b)
    · exact hle
    · have := Int.mul_lt_mul_of_pos_left (by omega : (d : Int) * (x.b * x.b) < x.a * x.a) hk2
      omega

theorem quadLe_trans (d : Nat) {x y z : QuadInt d}
    (hxy : QuadLe d x y) (hyz : QuadLe d y z) : QuadLe d x z := by
  have hsum : QuadNonneg d ((y - x) + (z - y)) := quadNonneg_add d hxy hyz
  have heq : (y - x) + (z - y) = z - x := by
    ext <;> simp [add_def, sub_def] <;> omega
  rw [heq] at hsum
  exact hsum

end QuadInt

/-! ## 2. Exact `N = 4` Tournament Flag Algebra (`|G_4| = 4`) & Irrational `ℤ[√5]` Inducibilities -/

open QuadInt

/-- The 4 canonical 4-vertex tournament masks (`scores = [0,1,2,3], [1,1,1,3], [1,1,2,2], [0,2,2,2]`). -/
def t4Masks : List Nat := [0, 2, 8, 9]

/-- Exact `4 × 4` Razborov pair-extension block (`t = 2, k = 3, τ = edge(0,1)=0`)
    for each of the 4 canonical 4-vertex tournaments `g ∈ {0, 1, 2, 3}`. -/
def blk4Mat : Nat → Nat → Nat → Int
  | 0, 0, 0 => 2 | 0, 0, 2 => 1 | 0, 0, 3 => 1
  | 0, 2, 0 => 1 | 0, 2, 2 => 2 | 0, 2, 3 => 1
  | 0, 3, 0 => 1 | 0, 3, 2 => 1 | 0, 3, 3 => 2
  | 1, 0, 1 => 3 | 1, 1, 0 => 3 | 1, 2, 3 => 3 | 1, 3, 2 => 3
  | 2, 0, 1 => 1 | 2, 0, 3 => 1
  | 2, 1, 0 => 1 | 2, 1, 1 => 2 | 2, 1, 2 => 2 | 2, 1, 3 => 1
  | 2, 2, 1 => 2
  | 2, 3, 0 => 1 | 2, 3, 1 => 1
  | 3, 0, 2 => 3 | 3, 1, 3 => 3 | 3, 2, 0 => 3 | 3, 3, 1 => 3
  | _, _, _ => 0

/-- Exact quadratic form `wᵀ M_g w` over `QuadInt d` for 4-vertex tournament `g ∈ {0, 1, 2, 3}`
    (sparse evaluation of `blk4Mat g`). -/
def blk4QuadQ {d : Nat} (g : Nat) (w : Fin 4 → QuadInt d) : QuadInt d :=
  match g with
  | 0 =>
    QuadInt.smul 2 (w 0 * w 0) + QuadInt.smul 2 (w 2 * w 2) + QuadInt.smul 2 (w 3 * w 3) +
    QuadInt.smul 2 (w 0 * w 2) + QuadInt.smul 2 (w 0 * w 3) + QuadInt.smul 2 (w 2 * w 3)
  | 1 =>
    QuadInt.smul 6 (w 0 * w 1) + QuadInt.smul 6 (w 2 * w 3)
  | 2 =>
    QuadInt.smul 2 (w 1 * w 1) + QuadInt.smul 2 (w 0 * w 1) + QuadInt.smul 2 (w 0 * w 3) +
    QuadInt.smul 4 (w 1 * w 2) + QuadInt.smul 2 (w 1 * w 3)
  | 3 =>
    QuadInt.smul 6 (w 0 * w 2) + QuadInt.smul 6 (w 1 * w 3)
  | _ => ⟨0, 0⟩

/-- A `QuadInt d`-valued Razborov `N = 4` tournament Flag-Algebra state `(p, S)`. -/
structure IsFlag4QuadState (d : Nat) (p : Fin 4 → QuadInt d) (S : QuadInt d) : Prop where
  nonneg_p : ∀ g : Fin 4, QuadNonneg d (p g)
  sum_eq : p 0 + p 1 + p 2 + p 3 = S
  psd : ∀ w : Fin 4 → QuadInt d,
    QuadNonneg d (p 0 * blk4QuadQ 0 w + p 1 * blk4QuadQ 1 w +
                  p 2 * blk4QuadQ 2 w + p 3 * blk4QuadQ 3 w)

/-- **Theorem 1 (`T4_0`, transitive 4-tournament):** `p(T4_0) ≤ S` (i.e. `ind(T4_0) = 1`). -/
theorem ind_T4_0_upper (d : Nat) (p : Fin 4 → QuadInt d) (S : QuadInt d)
    (hp : IsFlag4QuadState d p S) : QuadLe d (p 0) S := by
  unfold QuadLe
  have hrest : QuadNonneg d (p 1 + p 2 + p 3) :=
    quadNonneg_add d (quadNonneg_add d (hp.nonneg_p 1) (hp.nonneg_p 2)) (hp.nonneg_p 3)
  have heq : S - p 0 = p 1 + p 2 + p 3 := by
    rw [← hp.sum_eq]
    ext <;> simp [add_def, sub_def] <;> omega
  rw [heq]
  exact hrest

/-- **Theorem 2 (`T4_2`, strong 4-tournament `[1,1,2,2]`):**
    Exact 1-cut SOS upper bound `2 · p(T4_2) ≤ S` (`ind(T4_2) = 1/2`), proved by
    the integer eigenvector `v = (1, 0, 0, -1)`. -/
theorem ind_T4_2_upper (d : Nat) (p : Fin 4 → QuadInt d) (S : QuadInt d)
    (hp : IsFlag4QuadState d p S) : QuadLe d (QuadInt.smul 2 (p 2)) S := by
  let v : Fin 4 → QuadInt d := fun i =>
    match i.val with
    | 0 => ⟨1, 0⟩
    | 3 => ⟨-1, 0⟩
    | _ => ⟨0, 0⟩
  have hpsd := hp.psd v
  have hv0 : blk4QuadQ 0 v = QuadInt.ofInt 2 := by
    ext <;> simp only [blk4QuadQ, v, add_def, mul_def, smul, ofInt] <;> grind
  have hv1 : blk4QuadQ 1 v = QuadInt.ofInt 0 := by
    ext <;> simp only [blk4QuadQ, v, add_def, mul_def, smul, ofInt] <;> grind
  have hv2 : blk4QuadQ 2 v = QuadInt.ofInt (-2) := by
    ext <;> simp only [blk4QuadQ, v, add_def, mul_def, smul, ofInt] <;> grind
  have hv3 : blk4QuadQ 3 v = QuadInt.ofInt 0 := by
    ext <;> simp only [blk4QuadQ, v, add_def, mul_def, smul, ofInt] <;> grind
  rw [hv0, hv1, hv2, hv3] at hpsd
  have hcomb : QuadNonneg d (QuadInt.smul 2 (p 1) + QuadInt.smul 2 (p 3) +
      (p 0 * ofInt 2 + p 1 * ofInt 0 + p 2 * ofInt (-2) + p 3 * ofInt 0)) :=
    quadNonneg_add d
      (quadNonneg_add d (quadNonneg_smul d (by decide) (hp.nonneg_p 1))
                        (quadNonneg_smul d (by decide) (hp.nonneg_p 3)))
      hpsd
  have heq : QuadInt.smul 2 (S - QuadInt.smul 2 (p 2)) =
      QuadInt.smul 2 (p 1) + QuadInt.smul 2 (p 3) +
      (p 0 * ofInt 2 + p 1 * ofInt 0 + p 2 * ofInt (-2) + p 3 * ofInt 0) := by
    rw [← hp.sum_eq]
    ext <;> simp only [add_def, sub_def, mul_def, smul, ofInt] <;> grind
  rw [← heq] at hcomb
  exact quadNonneg_of_smul d (by decide : (0 : Int) < 2) hcomb

/-- Multiplying a `QuadNonneg 5` element by `√5 = ⟨0, 1⟩` preserves `QuadNonneg 5`. -/
theorem quadNonneg5_mul_sqrt5 {x : QuadInt 5} (hx : QuadNonneg 5 x) :
    QuadNonneg 5 (x * ⟨0, 1⟩) := by
  have h5c : ((5 : Nat) : Int) = 5 := rfl
  rcases hx with ⟨ha, hb⟩ | ⟨ha, hb, hsq⟩ | ⟨ha, hb, hsq⟩
  · exact Or.inl ⟨by simp [mul_def, h5c]; omega, by simp [mul_def]; omega⟩
  · have ha_pos : 0 < x.a := by
      by_cases h0 : x.a = 0
      · have hpos : 0 < x.b * x.b := Int.mul_pos_of_neg_of_neg hb hb
        rw [h0, h5c] at hsq; omega
      · omega
    refine Or.inr (Or.inr ⟨by simp [mul_def, h5c]; omega, by simp [mul_def]; omega, ?_⟩)
    simp only [mul_def, h5c] at hsq ⊢
    have h1 : (x.a * 0 + 5 * (x.b * 1)) * (x.a * 0 + 5 * (x.b * 1)) = 5 * (5 * (x.b * x.b)) := by grind
    have h2 : 5 * ((x.a * 1 + x.b * 0) * (x.a * 1 + x.b * 0)) = 5 * (x.a * x.a) := by grind
    rw [h1, h2]
    exact Int.mul_le_mul_of_nonneg_left hsq (by decide)
  · refine Or.inr (Or.inl ⟨by simp [mul_def, h5c]; omega, by simp [mul_def]; omega, ?_⟩)
    simp only [mul_def, h5c] at hsq ⊢
    have h1 : (x.a * 0 + 5 * (x.b * 1)) * (x.a * 0 + 5 * (x.b * 1)) = 5 * (5 * (x.b * x.b)) := by grind
    have h2 : 5 * ((x.a * 1 + x.b * 0) * (x.a * 1 + x.b * 0)) = 5 * (x.a * x.a) := by grind
    rw [h1, h2]
    exact Int.mul_le_mul_of_nonneg_left hsq (by decide)

/-- Multiplying a `QuadNonneg 5` element by `3√5 - 5 = ⟨-5, 3⟩ > 0` preserves `QuadNonneg 5`. -/
theorem quadNonneg5_mul_3sqrt5_sub_5 {x : QuadInt 5} (hx : QuadNonneg 5 x) :
    QuadNonneg 5 (x * ⟨-5, 3⟩) := by
  have h5c : ((5 : Nat) : Int) = 5 := rfl
  have hid : (x.a * (-5) + 5 * (x.b * 3)) * (x.a * (-5) + 5 * (x.b * 3)) -
      5 * ((x.a * 3 + x.b * (-5)) * (x.a * 3 + x.b * (-5))) =
      100 * (x.b * x.b) - 20 * (x.a * x.a) := by grind
  have ha2_nn : 0 ≤ x.a * x.a := int_sq_nonneg x.a
  have hb2_nn : 0 ≤ x.b * x.b := int_sq_nonneg x.b
  rcases hx with ⟨ha, hb⟩ | ⟨ha, hb, hsq⟩ | ⟨ha, hb, hsq⟩
  · by_cases hre : 0 ≤ -5 * x.a + 15 * x.b
    · by_cases him : 0 ≤ 3 * x.a - 5 * x.b
      · exact Or.inl ⟨by simp [mul_def, h5c]; omega, by simp [mul_def]; omega⟩
      · refine Or.inr (Or.inl ⟨by simp [mul_def, h5c]; omega, by simp [mul_def]; omega, ?_⟩)
        simp only [mul_def, h5c]
        have hsq1 : (3 * x.a) * (3 * x.a) ≤ (5 * x.b) * (5 * x.b) :=
          int_mul_le_mul_of_nonneg (by omega) (by omega) (by omega) (by omega)
        have h3 : (3 * x.a) * (3 * x.a) = 9 * (x.a * x.a) := by grind
        have h5 : (5 * x.b) * (5 * x.b) = 25 * (x.b * x.b) := by grind
        omega
    · refine Or.inr (Or.inr ⟨by simp [mul_def, h5c]; omega, by simp [mul_def]; omega, ?_⟩)
      simp only [mul_def, h5c]
      have hsq1 : (3 * x.b) * (3 * x.b) ≤ x.a * x.a :=
        int_mul_le_mul_of_nonneg (by omega) (by omega) (by omega) (by omega)
      have h3 : (3 * x.b) * (3 * x.b) = 9 * (x.b * x.b) := by grind
      omega
  · refine Or.inr (Or.inr ⟨by simp [mul_def, h5c]; omega, by simp [mul_def]; omega, ?_⟩)
    simp only [mul_def, h5c] at hsq ⊢; omega
  · refine Or.inr (Or.inl ⟨by simp [mul_def, h5c]; omega, by simp [mul_def]; omega, ?_⟩)
    simp only [mul_def, h5c] at hsq ⊢; omega

/-- **Theorem 3 (`T4_1`, `C_3 + sink`, scores `[1,1,1,3]`):**
    Exact **algebraic-irrational** `ℤ[√5]` SOS upper bound:
    `10 · p(T4_1) ≤ (3√5 - 5) · S`
    certified by the single `QuadInt 5` SOS eigenvector `v = (√5 - 1, -2, 0, 0)`! -/
theorem ind_T4_1_quad5_upper (p : Fin 4 → QuadInt 5) (S : QuadInt 5)
    (hp : IsFlag4QuadState 5 p S) :
    QuadLe 5 (QuadInt.smul 10 (p 1)) (⟨-5, 3⟩ * S) := by
  let v : Fin 4 → QuadInt 5 := fun i =>
    match i.val with
    | 0 => ⟨-1, 1⟩
    | 1 => ⟨-2, 0⟩
    | _ => ⟨0, 0⟩
  have hpsd := hp.psd v
  have hv0 : blk4QuadQ 0 v = ⟨12, -4⟩ := by decide
  have hv1 : blk4QuadQ 1 v = ⟨12, -12⟩ := by decide
  have hv2 : blk4QuadQ 2 v = ⟨12, -4⟩ := by decide
  have hv3 : blk4QuadQ 3 v = ⟨0, 0⟩ := by decide
  rw [hv0, hv1, hv2, hv3] at hpsd
  have hmul := quadNonneg5_mul_sqrt5 hpsd
  have hp3_term : QuadNonneg 5 (p 3 * ⟨-20, 12⟩) := by
    have h4 := quadNonneg_smul 5 (by decide : (0 : Int) ≤ 4) (quadNonneg5_mul_3sqrt5_sub_5 (hp.nonneg_p 3))
    have heq4 : QuadInt.smul 4 (p 3 * ⟨-5, 3⟩) = p 3 * ⟨-20, 12⟩ := by
      ext <;> simp only [smul, mul_def] <;> grind
    rw [heq4] at h4
    exact h4
  have hsum := quadNonneg_add 5 hmul hp3_term
  have heq : QuadInt.smul 4 (⟨-5, 3⟩ * S - QuadInt.smul 10 (p 1)) =
      (p 0 * ⟨12, -4⟩ + p 1 * ⟨12, -12⟩ + p 2 * ⟨12, -4⟩ + p 3 * ⟨0, 0⟩) * ⟨0, 1⟩ + p 3 * ⟨-20, 12⟩ := by
    rw [← hp.sum_eq]
    ext <;> simp only [add_def, sub_def, mul_def, smul] <;> grind
  rw [← heq] at hsum
  exact quadNonneg_of_smul 5 (by decide : (0 : Int) < 4) hsum

/-- **Theorem 4 (`T4_3`, `source + C_3`, scores `[0,2,2,2]`):**
    Exact **algebraic-irrational** `ℤ[√5]` SOS upper bound:
    `10 · p(T4_3) ≤ (3√5 - 5) · S`
    certified by the dual `QuadInt 5` SOS eigenvector `w = (0, -2, 0, √5 - 1)`! -/
theorem ind_T4_3_quad5_upper (p : Fin 4 → QuadInt 5) (S : QuadInt 5)
    (hp : IsFlag4QuadState 5 p S) :
    QuadLe 5 (QuadInt.smul 10 (p 3)) (⟨-5, 3⟩ * S) := by
  let w : Fin 4 → QuadInt 5 := fun i =>
    match i.val with
    | 1 => ⟨-2, 0⟩
    | 3 => ⟨-1, 1⟩
    | _ => ⟨0, 0⟩
  have hpsd := hp.psd w
  have hw0 : blk4QuadQ 0 w = ⟨12, -4⟩ := by decide
  have hw1 : blk4QuadQ 1 w = ⟨0, 0⟩ := by decide
  have hw2 : blk4QuadQ 2 w = ⟨12, -4⟩ := by decide
  have hw3 : blk4QuadQ 3 w = ⟨12, -12⟩ := by decide
  rw [hw0, hw1, hw2, hw3] at hpsd
  have hmul := quadNonneg5_mul_sqrt5 hpsd
  have hp1_term : QuadNonneg 5 (p 1 * ⟨-20, 12⟩) := by
    have h4 := quadNonneg_smul 5 (by decide : (0 : Int) ≤ 4) (quadNonneg5_mul_3sqrt5_sub_5 (hp.nonneg_p 1))
    have heq4 : QuadInt.smul 4 (p 1 * ⟨-5, 3⟩) = p 1 * ⟨-20, 12⟩ := by
      ext <;> simp only [smul, mul_def] <;> grind
    rw [heq4] at h4
    exact h4
  have hsum := quadNonneg_add 5 hmul hp1_term
  have heq : QuadInt.smul 4 (⟨-5, 3⟩ * S - QuadInt.smul 10 (p 3)) =
      (p 0 * ⟨12, -4⟩ + p 1 * ⟨0, 0⟩ + p 2 * ⟨12, -4⟩ + p 3 * ⟨12, -12⟩) * ⟨0, 1⟩ + p 1 * ⟨-20, 12⟩ := by
    rw [← hp.sum_eq]
    ext <;> simp only [add_def, sub_def, mul_def, smul] <;> grind
  rw [← heq] at hsum
  exact quadNonneg_of_smul 5 (by decide : (0 : Int) < 4) hsum

/-- Constructive `S^1` circular witness achieving `p(T4_2) = 1/2` (`p = (2, 0, 2, 0), S = 4`). -/
def p4_circularS1 : Fin 4 → QuadInt 5
  | ⟨0, _⟩ => ⟨2, 0⟩
  | ⟨2, _⟩ => ⟨2, 0⟩
  | _ => ⟨0, 0⟩

theorem state4_circularS1 : IsFlag4QuadState 5 p4_circularS1 (QuadInt.ofInt 4) where
  nonneg_p := fun g => by
    match g with
    | ⟨0, _⟩ => exact Or.inl ⟨Int.natCast_nonneg 2, Int.le_refl 0⟩
    | ⟨1, _⟩ => exact Or.inl ⟨Int.le_refl 0, Int.le_refl 0⟩
    | ⟨2, _⟩ => exact Or.inl ⟨Int.natCast_nonneg 2, Int.le_refl 0⟩
    | ⟨3, _⟩ => exact Or.inl ⟨Int.le_refl 0, Int.le_refl 0⟩
  sum_eq := by ext <;> decide
  psd := fun w => by
    -- 2 * (M_0 + M_2) = 3 * (w0 + w1 + w2 + w3)^2 + (w0 - w1 - w2 + w3)^2 (exact 2-term SOS!)
    have hs1 := quadNonneg_smul 5 (by decide : (0 : Int) ≤ 3) (quadNonneg_sq 5 (w 0 + w 1 + w 2 + w 3))
    have hs2 := quadNonneg_sq 5 (w 0 - w 1 - w 2 + w 3)
    have hsum := quadNonneg_add 5 hs1 hs2
    have heq :
        p4_circularS1 0 * blk4QuadQ 0 w + p4_circularS1 1 * blk4QuadQ 1 w +
        p4_circularS1 2 * blk4QuadQ 2 w + p4_circularS1 3 * blk4QuadQ 3 w =
        QuadInt.smul 3 ((w 0 + w 1 + w 2 + w 3) * (w 0 + w 1 + w 2 + w 3)) +
        (w 0 - w 1 - w 2 + w 3) * (w 0 - w 1 - w 2 + w 3) := by
      have h0 : p4_circularS1 0 = ⟨2, 0⟩ := rfl
      have h1 : p4_circularS1 1 = ⟨0, 0⟩ := rfl
      have h2 : p4_circularS1 2 = ⟨2, 0⟩ := rfl
      have h3 : p4_circularS1 3 = ⟨0, 0⟩ := rfl
      rw [h0, h1, h2, h3]
      ext <;> simp only [blk4QuadQ, add_def, sub_def, mul_def, smul] <;> grind
    rw [heq]
    exact hsum

/-- **Master 4-Vertex Algebraic Inducibility Theorem:**
    Simultaneous machine-checked proof over `QuadInt 5` (`ℤ[√5]`, zero floats, zero `Classical.choice`)
    of all four 4-vertex tournament `N = 4` Flag-Algebra upper bounds (`1`, `(3√5 - 5)/10`, `1/2`,
    `(3√5 - 5)/10`) plus constructive `S^1` attainment of `ind(T4_2) = 1/2`. -/
theorem all_four_vertex_algebraic_inducibilities :
    (∀ p S, IsFlag4QuadState 5 p S → QuadLe 5 (p 0) S) ∧
    (∀ p S, IsFlag4QuadState 5 p S → QuadLe 5 (QuadInt.smul 10 (p 1)) (⟨-5, 3⟩ * S)) ∧
    (∀ p S, IsFlag4QuadState 5 p S → QuadLe 5 (QuadInt.smul 2 (p 2)) S) ∧
    (∀ p S, IsFlag4QuadState 5 p S → QuadLe 5 (QuadInt.smul 10 (p 3)) (⟨-5, 3⟩ * S)) ∧
    (IsFlag4QuadState 5 p4_circularS1 (QuadInt.ofInt 4) ∧
      QuadInt.smul 2 (p4_circularS1 2) = QuadInt.ofInt 4) :=
  ⟨ind_T4_0_upper 5,
   ind_T4_1_quad5_upper,
   ind_T4_2_upper 5,
   ind_T4_3_quad5_upper,
   ⟨state4_circularS1, by ext <;> decide⟩⟩

end Silicon2LTT.AlgebraicInducibility
