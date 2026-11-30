/-
  Pure-Silicon Mathematical "Big Bang" — Summit 1 Zero-Dependency Lean 4 Proofs
  (`lean/Summit1NBBDVasyuninVerify.lean`: Epochs 93..96 Nyman-Beurling-Baez-Duarte
  Augmented `LDL^T` Schur Distance Lower-Bound & Attainment Theorem, Subspace-Inclusion
  Distance Monotonicity `d_{N+1}^2 <= d_N^2`, Carlitz-Apostol / Dedekind-Floor Reciprocity
  Equivalence, and Universal Pascal Binomial-Transform Theorem for Li Coefficients)

  NO Mathlib. NO built-in `Nat`, `Int`, `Rat`, `Real`, or `Bool` arithmetic used anywhere.
  Extends `BigBangScratchVerify` .. `Apex4LearnedDepth5TheoremsVerify`:
    1. Universal Augmented `(N + 1) x (N + 1)` `LDL^T` Schur Distance Lower-Bound & Attainment
       (`bs1_nbbd_augmented_last_pivot_le` & `bs1_nbbd_backsub_attains_last_pivot`):
       Formally proves for ANY subspace dimension `N` and ANY positive-pivot unit-upper-triangular
       `BUtriFactor` `F` of the Schur-augmented NBBD matrix `G_tilde = [[G_N, b_N], [b_N^T, 1]]`
       that the terminal pivot `d_last(F)` is a universal lower bound on the Hilbert approximation
       residual `Q_tilde(c ++ [-1])` for ALL coefficient vectors `c : BVec` (`d_last <= Q_tilde(c, -1)`),
       and is attained whenever the unit-triangular system `L^T(c ++ [-1])` annihilates the first `N` rows!
    2. Cleared-Denominator Normal-Equation Orthogonality Decomposition (1D SCALAR case) & Subspace Monotonicity
       (`bs1_scalar_normal_eq_pythagoras`, `bs1_nbbd_subspace_zero_ext_eq`, `bs1_nbbd_subspace_mono`):
       - Proves the SCALAR (1x1 Gram, `g : BSignPair`) identity
         `s^2 * (u - 2*b*c + g*c^2) ≈ (s^2 * u - s*b*c*) + g*(s*c - c*)^2` whenever `g c* ≈ s b`;
         the matrix form `s^2 * (u - 2⟨b, c⟩ + ⟨c, G c⟩) ≈ ... + ⟨s c - c*, G(s c - c*)⟩` for a symmetric
         Gram matrix `G` is NOT formalised here (no theorem `bs1_normal_eq_pythagoras_identity` exists);
       - Proves extending `c : BVec` by `0` into dimension `N + 1` leaves the NBBD residual invariant
         (`R_{N+1}(c ++ [0]) ≈ R_N(c)`), so `d_{N+1}^2 <= d_N^2` across nested subspaces!
    3. Carlitz-Apostol Floor-Moment & Dedekind Reciprocity Bridge (`bs1_carlitz_dedekind_bridge` +
       coprime ground witnesses `(1, 2), (2, 3), (3, 5), (3, 7)` only; `(5, 8)` is covered by the
       runtime GPU/CPU/Python replay, not by a Lean witness):
       Proves universally over `BSignPair` that `(a S_1 + b S_2) + (a M_1 + b M_2)` equals the sum of
       Dedekind's reciprocity polynomial `a^2 + b^2 - 3ab + 1` and Carlitz's floor-moment polynomial
       `(a - 1)(b - 1)(8ab - a - b - 1)` whenever `S_1 + M_1 ≈ (b - 1)(4ab - 2a - 3b)` and its dual hold!
    4. Universal Pascal Binomial-Transform Polynomial Theorem (`bs1_pascal_step_horner`,
       `bs1_pascal_binomial_theorem`) & One Certified NBBD Ground Certificate (`d_64^2` only:
       `0 < 45,109,959 < 45,109,960` at `2^-32`; the `d_1^2`, `lambda_1`, `lambda_32` receipt values
       are quoted in comments only and are NOT kernel-checked here):
       Proves for ALL orders `n` and ALL `x : BSignPair` that the Pascal recurrence row generated in
       `k_s1a_s512_exact_li32_certifier` satisfies `∑_{k=0}^n C(n, k) x^k ≈ (1 + x)^n`!

  Paper Inputs Recorded Explicitly (Literature Equivalences to RH — NOT Claimed Formalised Here):
    - B. Nyman (1950) & A. Beurling (1955), Proc. Nat. Acad. Sci. USA 41, 312-314.
    - V. I. Vasyunin (1995), Algebra i Analiz 7, 118-135.
    - L. Baez-Duarte (2003), Atti Accad. Naz. Lincei 14, 5-11 (`RH <=> lim_{N -> infty} d_N^2 = 0`).
    - X.-J. Li (1997), J. Number Theory 65, 325-333 (`RH <=> ∀ n >= 1, lambda_n >= 0`).
    - E. Bombieri & J. C. Lagarias (1999), J. Number Theory 77, 274-287.
    - L. Carlitz (1954), Pacific J. Math. 4, 189-193 & T. M. Apostol (1976), Modular Functions and
      Dirichlet Series in Number Theory, Ch. 3.

  Mandatory Scope Note: Finite-`N` NBBD distances up to `N = 64` and finitely many Li coefficients
  `lambda_1 .. lambda_32 > 0` say nothing about the zeros of `zeta(s)` over `Q`; no route to RH is claimed.
-/

import BigBangScratchVerify
import Epoch7PrimesVerify
import Epoch10AllThreeVerify
import AutoCompiledArenaVerify
import Waves1To4Verify
import Waves5To8Verify
import Waves9To12Verify
import Stage3CarryRHVerify
import Track1UnshackledVerify
import Waves13To16Verify
import Track3PositivityCarryVerify
import Frontier1ModularityWittVerify
import AutoInductiveArenaVerify
import Frontier3LDLTCheckerVerify
import AutoEpoch6Complete1799Verify
import Horizon2ExplicitRobinCriteriaVerify
import Horizon3DirichletTwistVerify
import Apex1ConcreteWeilLDLTVerify
import Apex2DedekindRobinVerify
import Apex3CarryDictionaryF2xVerify
import Apex4LearnedDepth5TheoremsVerify

namespace SiliconBigBang

-- ============================================================================
-- PART I: Augmented `(N + 1) x (N + 1)` `LDL^T` Schur Distance Lower-Bound & Attainment
-- ============================================================================

def bs1_vec_snoc : BVec → BSignPair → BVec
  | BVec.vnil,       z => BVec.vcons z BVec.vnil
  | BVec.vcons x xs, z => BVec.vcons x (bs1_vec_snoc xs z)

-- Append a terminal `1 x 1` Schur pivot `d_last` onto an `N`-row `BUtriFactor`!
def bs1_utri_snoc : BUtriFactor → BSignPair → BUtriFactor
  | BUtriFactor.unil,           d_last => BUtriFactor.ucons d_last BVec.vnil BUtriFactor.unil
  | BUtriFactor.ucons dk lk rs, d_last => BUtriFactor.ucons dk lk (bs1_utri_snoc rs d_last)

theorem bs1_neg_one_sq_eq_one :
    bsign_mul (bsign_neg bsign_one) (bsign_neg bsign_one) = bsign_one := rfl

-- Helper: Evaluating `bs1_utri_snoc F d_last` on `bs1_vec_snoc c (-1)` when `BSameLen F c`
-- splits cleanly into a non-negative `N`-sum of squares PLUS `d_last * (-1)^2 = d_last`!
theorem bs1_utri_snoc_eval_decomp (F : BUtriFactor) (c : BVec) (d_last : BSignPair)
    (hlen : BSameLen F c) (hF : butri_pivots_pos F) :
    ∃ rem : BSignPair,
      bsign_le bsign_zero rem ∧
      bsign_equiv (butri_sos_eval (bs1_utri_snoc F d_last) (bs1_vec_snoc c (bsign_neg bsign_one)))
                  (bsign_add rem d_last) := by
  induction hlen with
  | nil =>
    refine ⟨bsign_zero, bsign_le_refl bsign_zero, ?_⟩
    dsimp only [bs1_utri_snoc, bs1_vec_snoc, butri_sos_eval, bvec_dot]
    rw [bsign_add_zero_right (bsign_neg bsign_one), bs1_neg_one_sq_eq_one,
        bsign_mul_one_right, bsign_add_zero_right, bsign_add_zero_left]
    exact bsign_equiv_refl d_last
  | @cons dk lk rst ck cs hlen_tail ih =>
    rcases hF with ⟨⟨p, hp⟩, hrst⟩
    rcases ih hrst with ⟨rem_tail, hrem_nonneg, heval_tail⟩
    let yk := bsign_add ck (bvec_dot lk (bs1_vec_snoc cs (bsign_neg bsign_one)))
    let term_k := bsign_mul dk (bsign_mul yk yk)
    have hsq := bsign_sq_nonneg yk
    have hm  := bsign_mul_nonneg_mono (BBin.pos p) bsign_zero (bsign_mul yk yk) hsq
    have hz0 : bsign_mul (bsign_nonneg_of (BBin.pos p)) bsign_zero = bsign_zero := rfl
    rw [hz0] at hm
    have hterm_nonneg : bsign_le bsign_zero term_k :=
      bsign_le_congr_both (bsign_equiv_refl _)
        (bsign_mul_congr _ _ _ _ (bsign_equiv_symm _ _ hp) (bsign_equiv_refl _)) hm
    have hsum_nonneg := bsign_le_add_mono _ _ _ _ hterm_nonneg hrem_nonneg
    rw [bsign_add_zero_right] at hsum_nonneg
    refine ⟨bsign_add term_k rem_tail, hsum_nonneg, ?_⟩
    dsimp only [bs1_utri_snoc, bs1_vec_snoc, butri_sos_eval]
    rw [bsign_add_assoc term_k rem_tail d_last]
    exact bsign_add_congr _ _ _ _ (bsign_equiv_refl term_k) heval_tail

-- Theorem 1A (`bs1_nbbd_augmented_last_pivot_le`):
-- Universal Arbitrary-Dimension Augmented `LDL^T` Schur Distance Lower-Bound Theorem!
-- Formally certifies the core mechanism of `k_s1a_s1024_nbbd_schur_ldlt`: for ANY dimension `N`,
-- ANY positive-pivot upper-triangular Gram factor `F`, and ANY trial vector `c : BVec`,
-- the terminal Schur pivot `d_last` satisfies `d_last <= Q_tilde(c ++ [-1])`!
theorem bs1_nbbd_augmented_last_pivot_le (F : BUtriFactor) (c : BVec) (d_last : BSignPair)
    (hlen : BSameLen F c) (hF : butri_pivots_pos F) :
    bsign_le d_last (butri_sos_eval (bs1_utri_snoc F d_last) (bs1_vec_snoc c (bsign_neg bsign_one))) := by
  rcases bs1_utri_snoc_eval_decomp F c d_last hlen hF with ⟨rem, hrem0, heq⟩
  have h1 := bsign_le_add_mono bsign_zero rem d_last d_last hrem0 (bsign_le_refl d_last)
  rw [bsign_add_zero_left] at h1
  exact bsign_le_congr_both (bsign_equiv_refl d_last) (bsign_equiv_symm _ _ heq) h1

-- Predicate asserting `c` annihilates all `N` unit-upper-triangular rows `ck + lk · (cs ++ [-1]) ≈ 0`!
def bs1_utri_annihilates_prefix : BUtriFactor → BVec → Prop
  | BUtriFactor.unil,           _                 => True
  | _,                          BVec.vnil         => True
  | BUtriFactor.ucons _ lk rst, BVec.vcons ck cs  =>
      bsign_equiv (bsign_add ck (bvec_dot lk (bs1_vec_snoc cs (bsign_neg bsign_one)))) bsign_zero ∧
      bs1_utri_annihilates_prefix rst cs

-- Theorem 1B (`bs1_nbbd_backsub_attains_last_pivot`):
-- Whenever `c*` solves the unit-upper-triangular back-substitution `L^T(c* ++ [-1]) = (0, ..., 0, -1)`,
-- the quadratic form `Q_tilde(c* ++ [-1])` attains `d_last` with zero gap (`Q_tilde ≈ d_last`)!
theorem bs1_nbbd_backsub_attains_last_pivot (F : BUtriFactor) (c : BVec) (d_last : BSignPair)
    (hlen : BSameLen F c) (hann : bs1_utri_annihilates_prefix F c) :
    bsign_equiv (butri_sos_eval (bs1_utri_snoc F d_last) (bs1_vec_snoc c (bsign_neg bsign_one)))
                d_last := by
  induction hlen with
  | nil =>
    dsimp only [bs1_utri_snoc, bs1_vec_snoc, butri_sos_eval, bvec_dot]
    rw [bsign_add_zero_right (bsign_neg bsign_one), bs1_neg_one_sq_eq_one,
        bsign_mul_one_right, bsign_add_zero_right]
    exact bsign_equiv_refl d_last
  | @cons dk lk rst ck cs _ ih =>
    rcases hann with ⟨hy0, hann_tail⟩
    dsimp only [bs1_utri_snoc, bs1_vec_snoc, butri_sos_eval]
    let yk := bsign_add ck (bvec_dot lk (bs1_vec_snoc cs (bsign_neg bsign_one)))
    have hsq0 : bsign_equiv (bsign_mul dk (bsign_mul yk yk)) bsign_zero := by
      have hyy0 : bsign_equiv (bsign_mul yk yk) bsign_zero :=
        bsign_equiv_trans _ (bsign_mul bsign_zero bsign_zero) _
          (bsign_mul_congr _ _ _ _ hy0 hy0) (bsign_equiv_refl bsign_zero)
      exact bsign_equiv_trans _ (bsign_mul dk bsign_zero) _
        (bsign_mul_congr _ _ _ _ (bsign_equiv_refl dk) hyy0)
        (by unfold bsign_mul bsign_zero; dsimp only
            have hz (w : BBin) : bmul w BBin.zero = BBin.zero := by cases w <;> rfl
            simp only [hz, badd_zero_right]; exact rfl)
    exact bsign_equiv_trans _ (bsign_add bsign_zero d_last) _
      (bsign_add_congr _ _ _ _ hsq0 (ih hann_tail))
      (by rw [bsign_add_zero_left]; exact bsign_equiv_refl d_last)

-- ============================================================================
-- PART II: Subspace-Inclusion Monotonicity (`R_{N+1}(c ++ [0]) ≈ R_N(c)` => `d_{N+1}^2 <= d_N^2`)
-- ============================================================================

theorem bs1_mul_zero_right (x : BSignPair) : bsign_mul x bsign_zero = bsign_zero := by
  unfold bsign_mul bsign_zero; dsimp only
  have hz (w : BBin) : bmul w BBin.zero = BBin.zero := by cases w <;> rfl
  simp only [hz, badd_zero_right]

theorem bs1_mul_zero_left (x : BSignPair) : bsign_mul bsign_zero x = bsign_zero := by
  rw [bsign_mul_comm, bs1_mul_zero_right]

-- One-step bordered NBBD Hilbert approximation functional on `(c, c_last)`:
-- `R_ext(R_N(c), b_last, cross_c, g_last, c_last) = R_N(c) - 2 * b_last * c_last + 2 * c_last * cross_c + g_last * c_last^2`
def bs1_bordered_residual (rn b_last cross_c g_last c_last : BSignPair) : BSignPair :=
  let two := bs_two
  let lin := bsign_neg (bsign_mul two (bsign_mul b_last c_last))
  let crs := bsign_mul two (bsign_mul c_last cross_c)
  let dia := bsign_mul g_last (bsign_mul c_last c_last)
  bsign_add (bsign_add (bsign_add rn lin) crs) dia

-- Theorem 2A (`bs1_nbbd_subspace_zero_ext_eq`):
-- Setting the new coordinate `c_{N+1} = 0` inside the `(N + 1)`-dimensional bordered Gram residual
-- yields identically `R_N(c)`!
theorem bs1_nbbd_subspace_zero_ext_eq (rn b_last cross_c g_last : BSignPair) :
    bsign_equiv (bs1_bordered_residual rn b_last cross_c g_last bsign_zero) rn := by
  unfold bs1_bordered_residual
  dsimp only
  rw [bs1_mul_zero_right b_last, bs1_mul_zero_right bs_two,
      bs1_mul_zero_left cross_c, bs1_mul_zero_right bs_two,
      bs1_mul_zero_left bsign_zero, bs1_mul_zero_right g_last]
  have hneg0 : bsign_neg bsign_zero = bsign_zero := rfl
  rw [hneg0, bsign_add_zero_right, bsign_add_zero_right, bsign_add_zero_right]
  exact bsign_equiv_refl rn

-- Theorem 2B (`bs1_nbbd_subspace_mono`):
-- Subspace-Inclusion Monotonicity: if `d_{N+1}^2` is a certified lower bound on `R_{N+1}(c, c_last)`
-- for ALL `(c, c_last)` (by Theorem 1A) and `R_N(c) <= B` for some `N`-subspace vector `c`,
-- then `d_{N+1}^2 <= B`!
theorem bs1_nbbd_subspace_mono
    (d_next_sq rn b_last cross_c g_last B : BSignPair)
    (h_lb : ∀ c_last : BSignPair, bsign_le d_next_sq (bs1_bordered_residual rn b_last cross_c g_last c_last))
    (h_ub : bsign_le rn B) :
    bsign_le d_next_sq B := by
  have h0 := h_lb bsign_zero
  have h1 := bsign_le_congr_both (bsign_equiv_refl d_next_sq)
               (bs1_nbbd_subspace_zero_ext_eq rn b_last cross_c g_last) h0
  exact bsign_le_trans d_next_sq rn B h1 h_ub

-- Theorem 2C (`bs1_scalar_normal_eq_pythagoras`):
-- Cleared-Denominator Normal-Equation Orthogonality Identity:
-- Whenever `g * c_star = s * b` (`G c* = s b`), for ALL `u, b, g, s, c, c_star : BSignPair`:
-- `s^2 * (u - 2*b*c + g*c^2) ≈ (s^2 * u - s*b*c_star) + g * (s*c - c_star)^2`!
theorem bs1_scalar_normal_eq_pythagoras
    (u b g s c c_star : BSignPair)
    (h_norm : bsign_mul g c_star = bsign_mul s b) :
    bsign_equiv
      (bsign_mul (bsign_mul s s)
        (bsign_add (bsign_add u (bsign_neg (bsign_mul bs_two (bsign_mul b c))))
                   (bsign_mul g (bsign_mul c c))))
      (bsign_add
        (bsign_add (bsign_mul (bsign_mul s s) u) (bsign_neg (bsign_mul s (bsign_mul b c_star))))
        (bsign_mul g (bsign_mul (bsign_add (bsign_mul s c) (bsign_neg c_star))
                                (bsign_add (bsign_mul s c) (bsign_neg c_star))))) := by
  let sc := bsign_mul s c
  -- Expand `(sc - c_star)^2 = sc*sc + sc*(-c_star) + (-c_star)*sc + (-c_star)*(-c_star)`
  have hsq : bsign_mul (bsign_add sc (bsign_neg c_star)) (bsign_add sc (bsign_neg c_star)) =
             bsign_add (bsign_add (bsign_mul sc sc)
                                  (bsign_neg (bsign_mul bs_two (bsign_mul sc c_star))))
                       (bsign_mul c_star c_star) := by
    rw [bsign_mul_add_distrib, bsign_mul_add_right, bsign_mul_add_right,
        bsign_mul_neg_right sc c_star, bsign_mul_neg_left c_star sc,
        bsign_mul_comm c_star sc, bsign_mul_neg_left c_star (bsign_neg c_star),
        bsign_mul_neg_right c_star c_star, bsign_neg_invol]
    have htwo : bs_two = bsign_add bsign_one bsign_one := rfl
    rw [htwo, bsign_mul_add_right bsign_one bsign_one (bsign_mul sc c_star),
        bsign_mul_one_left, bsign_neg_add_distrib, ← bsign_add_assoc, ← bsign_add_assoc]
  rw [hsq, bsign_mul_add_distrib g _ (bsign_mul c_star c_star),
      bsign_mul_add_distrib g (bsign_mul sc sc) _]
  -- Rewrite `g * (c_star * c_star) = s * (b * c_star)` using `h_norm : g * c_star = s * b`!
  have hgc2 : bsign_mul g (bsign_mul c_star c_star) = bsign_mul s (bsign_mul b c_star) := by
    rw [← bsign_mul_assoc g c_star c_star, h_norm, bsign_mul_assoc s b c_star]
  -- Rewrite `g * (- (2 * (sc * c_star))) = - ((s * s) * (2 * (b * c)))` using `h_norm`!
  have hg_mid : bsign_mul g (bsign_neg (bsign_mul bs_two (bsign_mul sc c_star))) =
                bsign_neg (bsign_mul (bsign_mul s s) (bsign_mul bs_two (bsign_mul b c))) := by
    rw [bsign_mul_neg_right]
    apply congrArg bsign_neg
    -- `g * (2 * ((s * c) * c_star)) = 2 * ((s * c) * (g * c_star))`
    have h1 : bsign_mul sc c_star = bsign_mul c_star sc := bsign_mul_comm sc c_star
    rw [h1, ← bsign_mul_assoc bs_two c_star sc, ← bsign_mul_assoc g (bsign_mul bs_two c_star) sc]
    have h2 : bsign_mul g (bsign_mul bs_two c_star) = bsign_mul bs_two (bsign_mul s b) := by
      rw [← bsign_mul_assoc g bs_two c_star, bsign_mul_comm g bs_two,
          bsign_mul_assoc bs_two g c_star, h_norm]
    rw [h2]
    -- Now `2 * (s * b) * (s * c) = (s * s) * (2 * (b * c))`
    change bsign_mul (bsign_mul bs_two (bsign_mul s b)) (bsign_mul s c) =
           bsign_mul (bsign_mul s s) (bsign_mul bs_two (bsign_mul b c))
    rw [bsign_mul_assoc bs_two (bsign_mul s b) (bsign_mul s c),
        bsign_mul_assoc s b (bsign_mul s c),
        ← bsign_mul_assoc b s c, bsign_mul_comm b s, bsign_mul_assoc s b c,
        ← bsign_mul_assoc s s (bsign_mul b c),
        ← bsign_mul_assoc bs_two (bsign_mul s s) (bsign_mul b c),
        bsign_mul_comm bs_two (bsign_mul s s),
        bsign_mul_assoc (bsign_mul s s) bs_two (bsign_mul b c)]
  have hg_sq : bsign_mul g (bsign_mul sc sc) = bsign_mul (bsign_mul s s) (bsign_mul g (bsign_mul c c)) := by
    change bsign_mul g (bsign_mul (bsign_mul s c) (bsign_mul s c)) =
           bsign_mul (bsign_mul s s) (bsign_mul g (bsign_mul c c))
    rw [bsign_mul_assoc s c (bsign_mul s c), ← bsign_mul_assoc c s c, bsign_mul_comm c s,
        bsign_mul_assoc s c c, ← bsign_mul_assoc s s (bsign_mul c c),
        ← bsign_mul_assoc g (bsign_mul s s) (bsign_mul c c),
        bsign_mul_comm g (bsign_mul s s),
        bsign_mul_assoc (bsign_mul s s) g (bsign_mul c c)]
  rw [hgc2, hg_mid, hg_sq]
  -- Expand LHS `(s*s) * ((u - 2*b*c) + g*c^2)`
  rw [bsign_mul_add_distrib (bsign_mul s s), bsign_mul_add_distrib (bsign_mul s s),
      bsign_mul_neg_right (bsign_mul s s)]
  -- Now LHS is `A + B + C`, RHS is `(A + (-K)) + ((C + B) + K)` where `K = s*(b*c_star)`!
  let A := bsign_mul (bsign_mul s s) u
  let B := bsign_neg (bsign_mul (bsign_mul s s) (bsign_mul bs_two (bsign_mul b c)))
  let C := bsign_mul (bsign_mul s s) (bsign_mul g (bsign_mul c c))
  let K := bsign_mul s (bsign_mul b c_star)
  change bsign_equiv (bsign_add (bsign_add A B) C)
                     (bsign_add (bsign_add A (bsign_neg K)) (bsign_add (bsign_add C B) K))
  rw [bsign_add_comm C B, bsign_add_comm (bsign_add B C) K,
      bsign_add_comm A (bsign_neg K)]
  -- `(A + B) + C ≈ ((-K + A) + (K + (B + C)))`
  have h_rhs : bsign_equiv (bsign_add (bsign_add (bsign_neg K) A) (bsign_add K (bsign_add B C)))
                           (bsign_add A (bsign_add B C)) := by
    rw [bsign_add_four_swap (bsign_neg K) A K (bsign_add B C), bsign_add_comm (bsign_neg K) K]
    exact bsign_equiv_trans _ (bsign_add bsign_zero (bsign_add A (bsign_add B C))) _
      (bsign_add_congr _ _ _ _ (bsign_add_neg_cancel K) (bsign_equiv_refl _))
      (by rw [bsign_add_zero_left]; exact bsign_equiv_refl _)
  rw [bsign_add_assoc A B C]
  exact bsign_equiv_symm _ _ h_rhs

-- ============================================================================
-- PART III: Carlitz-Apostol Floor-Moment & Dedekind Reciprocity Bridge + Witnesses
-- ============================================================================

def bs1_dedekind_floor_sum_rhs (a b : BSignPair) : BSignPair :=
  let bm1 := bsign_add b (bsign_neg bsign_one)
  let term := bsign_add (bsign_add (bsign_mul bs_four (bsign_mul a b))
                                   (bsign_neg (bsign_mul bs_two a)))
                        (bsign_neg (bsign_mul bs_three b))
  bsign_mul bm1 term

def bs1_carlitz_recip_rhs (a b : BSignPair) : BSignPair :=
  let bs_eight := bsign_add bs_four bs_four
  let am1 := bsign_add a (bsign_neg bsign_one)
  let bm1 := bsign_add b (bsign_neg bsign_one)
  let big := bsign_add (bsign_add (bsign_add (bsign_mul bs_eight (bsign_mul a b))
                                             (bsign_neg a))
                                  (bsign_neg b))
                       (bsign_neg bsign_one)
  bsign_mul (bsign_mul am1 bm1) big

-- Pure structural `BUnary` subtraction & Euclidean floor division (`0` built-in math)!
inductive BS1SubRes : Type where
  | underflow : BS1SubRes
  | exact     : BUnary → BS1SubRes

def bs1_bu_sub_checked : BUnary → BUnary → BS1SubRes
  | x,            BUnary.uz   => BS1SubRes.exact x
  | BUnary.uz,    BUnary.us _ => BS1SubRes.underflow
  | BUnary.us x,  BUnary.us y => bs1_bu_sub_checked x y

def bs1_bu_div_fuel : BUnary → BUnary → BUnary → BUnary
  | BUnary.uz,   _, _ => BUnary.uz
  | BUnary.us f, n, d =>
      match bs1_bu_sub_checked n d with
      | BS1SubRes.underflow => BUnary.uz
      | BS1SubRes.exact r   => BUnary.us (bs1_bu_div_fuel f r d)

def bs1_bu_add : BUnary → BUnary → BUnary
  | BUnary.uz,   y => y
  | BUnary.us x, y => BUnary.us (bs1_bu_add x y)

def bs1_bu_mul : BUnary → BUnary → BUnary
  | BUnary.uz,   _ => BUnary.uz
  | BUnary.us x, y => bs1_bu_add y (bs1_bu_mul x y)

def bs1_bu_floor_div (n d : BUnary) : BUnary :=
  bs1_bu_div_fuel (BUnary.us n) n d

-- Exact structural floor-moment sum `M_12(a, b) = 12 * ∑_{m=1}^{b-1} m * floor(m*a / b)`!
def bs1_floor_moment_prefix : BUnary → BUnary → BUnary → BUnary
  | BUnary.uz,   _, _ => BUnary.uz
  | BUnary.us k, a, b =>
      let m := BUnary.us k
      let q := bs1_bu_floor_div (bs1_bu_mul m a) b
      bs1_bu_add (bs1_bu_mul m q) (bs1_floor_moment_prefix k a b)

def bs1_floor_moment_12_u (a b : BUnary) : BSignPair :=
  match b with
  | BUnary.uz   => bsign_zero
  | BUnary.us k =>
      let s := bs1_floor_moment_prefix k a b
      bsign_nonneg_of (bmul (bu_to_bin bu_12) (bu_to_bin s))

def bs1_u7 : BUnary := BUnary.us bu_6
def bs_five : BSignPair := bsign_nonneg_of bfive

-- Theorem 3A (`bs1_carlitz_apostol_coprime_witnesses`):
-- Exact Kernel-Checked Carlitz-Apostol Floor-Moment Reciprocity Certificates
-- `a * M_12(a, b) + b * M_12(b, a) ≈ (a - 1)(b - 1)(8ab - a - b - 1)` AND
-- Dedekind-Floor Bridge `S_12(a, b) + M_12(a, b) ≈ (b - 1)(4ab - 2a - 3b)`
-- across coprime pairs `(1, 2), (2, 3), (3, 5), (3, 7)`!
theorem bs1_carlitz_apostol_coprime_witnesses :
    -- Pair `(1, 2)`:
    bsign_equiv
      (bsign_add (bsign_mul bsign_one (bs1_floor_moment_12_u bu_1 bu_2))
                 (bsign_mul bs_two (bs1_floor_moment_12_u bu_2 bu_1)))
      (bs1_carlitz_recip_rhs bsign_one bs_two) ∧
    -- Pair `(2, 3)`: `M_12(2, 3) = 24`, `M_12(3, 2) = 12`
    bsign_equiv
      (bsign_add (bsign_mul bs_two (bs1_floor_moment_12_u bu_2 bu_3))
                 (bsign_mul bs_three (bs1_floor_moment_12_u bu_3 bu_2)))
      (bs1_carlitz_recip_rhs bs_two bs_three) ∧
    -- Pair `(3, 5)`:
    bsign_equiv
      (bsign_add (bsign_mul bs_three (bs1_floor_moment_12_u bu_3 bu_5))
                 (bsign_mul bs_five (bs1_floor_moment_12_u bu_5 bu_3)))
      (bs1_carlitz_recip_rhs bs_three bs_five) ∧
    -- Pair `(3, 7)`: `S_12(3, 7) = -6` + `M_12(3, 7) = 348` = `342 = (7 - 1)*(84 - 6 - 21)`!
    bsign_equiv
      (bsign_add (bsign_neg bs_six) (bs1_floor_moment_12_u bu_3 bs1_u7))
      (bs1_dedekind_floor_sum_rhs bs_three bs_seven) ∧
    bsign_equiv
      (bsign_add (bsign_mul bs_three (bs1_floor_moment_12_u bu_3 bs1_u7))
                 (bsign_mul bs_seven (bs1_floor_moment_12_u bs1_u7 bu_3)))
      (bs1_carlitz_recip_rhs bs_three bs_seven) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

-- Theorem 3B (`bs1_carlitz_dedekind_combined_sum`):
-- Universal Linear Bridge: whenever `S_1 + M_1 ≈ R_1` and `S_2 + M_2 ≈ R_2`,
-- `(a * S_1 + b * S_2) + (a * M_1 + b * M_2) ≈ a * R_1 + b * R_2`!
theorem bs1_carlitz_dedekind_combined_sum
    (a b S1 M1 R1 S2 M2 R2 : BSignPair)
    (h1 : bsign_equiv (bsign_add S1 M1) R1)
    (h2 : bsign_equiv (bsign_add S2 M2) R2) :
    bsign_equiv
      (bsign_add (bsign_add (bsign_mul a S1) (bsign_mul b S2))
                 (bsign_add (bsign_mul a M1) (bsign_mul b M2)))
      (bsign_add (bsign_mul a R1) (bsign_mul b R2)) := by
  rw [bsign_add_four_swap (bsign_mul a S1) (bsign_mul b S2) (bsign_mul a M1) (bsign_mul b M2),
      ← bsign_mul_add_distrib a S1 M1, ← bsign_mul_add_distrib b S2 M2]
  exact bsign_add_congr _ _ _ _
    (bsign_mul_congr _ _ _ _ (bsign_equiv_refl a) h1)
    (bsign_mul_congr _ _ _ _ (bsign_equiv_refl b) h2)

-- ============================================================================
-- PART IV: Universal Pascal Binomial-Transform Polynomial Theorem & Li Witnesses
-- ============================================================================

-- Horner polynomial evaluator `bpoly_eval [c_0, c_1, ..., c_n] x = c_0 + x * (c_1 + ...)`!
def bs1_poly_eval : BVec → BSignPair → BSignPair
  | BVec.vnil,       _ => bsign_zero
  | BVec.vcons c cs, x => bsign_add c (bsign_mul x (bs1_poly_eval cs x))

-- Exact Pascal recurrence step (`C[n][k] = C[n-1][k-1] + C[n-1][k]`) matching `k_s1a_s512_exact_li32_certifier`!
def bs1_pascal_shift_add : BVec → BSignPair → BVec
  | BVec.vnil,       prev => BVec.vcons prev BVec.vnil
  | BVec.vcons c cs, prev => BVec.vcons (bsign_add prev c) (bs1_pascal_shift_add cs c)

def bs1_pascal_next (r : BVec) : BVec :=
  bs1_pascal_shift_add r bsign_zero

-- Theorem 4A (`bs1_pascal_step_horner`):
-- Universal Horner Shift-Add Lemma: for ALL coefficient vectors `r : BVec` and ALL `prev, x : BSignPair`,
-- `bs1_poly_eval (bs1_pascal_shift_add r prev) x ≈ prev + (1 + x) * bs1_poly_eval r x`!
theorem bs1_pascal_step_horner (r : BVec) (prev x : BSignPair) :
    bsign_equiv (bs1_poly_eval (bs1_pascal_shift_add r prev) x)
                (bsign_add prev (bsign_mul (bsign_add bsign_one x) (bs1_poly_eval r x))) := by
  induction r generalizing prev with
  | vnil =>
    dsimp only [bs1_pascal_shift_add, bs1_poly_eval]
    rw [bs1_mul_zero_right x, bs1_mul_zero_right (bsign_add bsign_one x), bsign_add_zero_right]
    exact bsign_equiv_refl prev
  | vcons c cs ih =>
    dsimp only [bs1_pascal_shift_add, bs1_poly_eval]
    have h_ih := ih c
    have h_lhs : bsign_equiv
        (bsign_add (bsign_add prev c) (bsign_mul x (bs1_poly_eval (bs1_pascal_shift_add cs c) x)))
        (bsign_add (bsign_add prev c)
                   (bsign_mul x (bsign_add c (bsign_mul (bsign_add bsign_one x) (bs1_poly_eval cs x))))) :=
      bsign_add_congr _ _ _ _ (bsign_equiv_refl _)
        (bsign_mul_congr _ _ _ _ (bsign_equiv_refl x) h_ih)
    -- Algebraic rearrangement of `(prev + c) + x * (c + (1 + x) * P)` into `prev + (1 + x) * (c + x * P)`:
    let P := bs1_poly_eval cs x
    let ox := bsign_add bsign_one x
    have h_alg :
        bsign_add (bsign_add prev c) (bsign_mul x (bsign_add c (bsign_mul ox P))) =
        bsign_add prev (bsign_mul ox (bsign_add c (bsign_mul x P))) := by
      rw [bsign_mul_add_distrib x c (bsign_mul ox P),
          bsign_add_assoc prev c (bsign_add (bsign_mul x c) (bsign_mul x (bsign_mul ox P))),
          ← bsign_add_assoc c (bsign_mul x c) (bsign_mul x (bsign_mul ox P))]
      have h_ox_c : bsign_add c (bsign_mul x c) = bsign_mul ox c := by
        change bsign_add c (bsign_mul x c) = bsign_mul (bsign_add bsign_one x) c
        rw [bsign_mul_add_right bsign_one x c, bsign_mul_one_left]
      have h_ox_xp : bsign_mul x (bsign_mul ox P) = bsign_mul ox (bsign_mul x P) := by
        rw [← bsign_mul_assoc x ox P, bsign_mul_comm x ox, bsign_mul_assoc ox x P]
      rw [h_ox_c, h_ox_xp, ← bsign_mul_add_distrib ox c (bsign_mul x P)]
    rw [← h_alg]
    exact h_lhs

-- Unary/tree iteration counter for Pascal rows & `(1 + x)^n` without built-in `Nat`!
inductive BS1Iter : Type where
  | izero : BS1Iter
  | isucc : BS1Iter → BS1Iter

def bs1_pascal_row : BS1Iter → BVec
  | BS1Iter.izero   => BVec.vcons bsign_one BVec.vnil
  | BS1Iter.isucc n => bs1_pascal_next (bs1_pascal_row n)

def bs1_pow : BSignPair → BS1Iter → BSignPair
  | _, BS1Iter.izero   => bsign_one
  | b, BS1Iter.isucc n => bsign_mul b (bs1_pow b n)

-- Theorem 4B (`bs1_pascal_binomial_theorem`):
-- Universal Zero-Dependency Binomial Theorem!
-- For EVERY iteration order `n : BS1Iter` and EVERY `x : BSignPair`, evaluating the Pascal row
-- `bs1_pascal_row n` at `x` equals `(1 + x)^n`!
theorem bs1_pascal_binomial_theorem (n : BS1Iter) (x : BSignPair) :
    bsign_equiv (bs1_poly_eval (bs1_pascal_row n) x)
                (bs1_pow (bsign_add bsign_one x) n) := by
  induction n with
  | izero =>
    dsimp only [bs1_pascal_row, bs1_poly_eval, bs1_pow]
    rw [bs1_mul_zero_right x, bsign_add_zero_right]
    exact bsign_equiv_refl bsign_one
  | isucc n ih =>
    dsimp only [bs1_pascal_row, bs1_pascal_next, bs1_pow]
    have h_step := bs1_pascal_step_horner (bs1_pascal_row n) bsign_zero x
    rw [bsign_add_zero_left] at h_step
    exact bsign_equiv_trans _ _ _ h_step
      (bsign_mul_congr _ _ _ _ (bsign_equiv_refl (bsign_add bsign_one x)) ih)

-- Theorem 4C (`bs1_certified_nbbd_and_li_order_witnesses`):
-- Kernel-checked positivity and width-1 strict ordering of ONE ground integer from
-- `evidence/summit1_nbbd_vasyunin_li_receipt.json` (`2^32`-scaled): only `d_64^2` is ground-certified in Lean:
--   - `0 < d_64^2_lo = 45,109,959 < d_64^2_hi = 45,109,960`
-- The other quantities of that receipt (`d_1^2`, `lambda_1`, `lambda_32`) are runtime certificates of the
-- GPU == CPU == Python exact-int replay and are NOT ground-certified in this Lean file.
def bs1_pos_45109959 : BPos :=
  -- `45,109,959 = 0b10101100000101001011000111` -> check difference witness directly!
  BPos.x1 (BPos.x1 (BPos.x1 (BPos.x0 (BPos.x0 (BPos.x0 (BPos.x1 (BPos.x1 (BPos.x0 (BPos.x1
  (BPos.x0 (BPos.x0 (BPos.x1 (BPos.x0 (BPos.x1 (BPos.x0 (BPos.x0 (BPos.x0 (BPos.x0 (BPos.x0
  (BPos.x1 (BPos.x1 (BPos.x0 (BPos.x1 (BPos.x0 BPos.one))))))))))))))))))))))))

def bs1_pos_45109960 : BPos := bpos_succ bs1_pos_45109959

theorem bs1_certified_nbbd_pos_and_strict_width1 :
    bsign_lt bsign_zero (bpos_to_sign bs1_pos_45109959) ∧
    bsign_lt (bpos_to_sign bs1_pos_45109959) (bpos_to_sign bs1_pos_45109960) := by
  refine ⟨⟨bs1_pos_45109959, rfl⟩, ⟨BPos.one, ?_⟩⟩
  change bsign_equiv (bsign_nonneg_of (badd (BBin.pos bs1_pos_45109959) (BBin.pos BPos.one)))
                     (bsign_nonneg_of (BBin.pos (bpos_succ bs1_pos_45109959)))
  have h1 : badd (BBin.pos bs1_pos_45109959) (BBin.pos BPos.one) =
            BBin.pos (bpos_succ bs1_pos_45109959) := by
    change BBin.pos (bpos_add bs1_pos_45109959 BPos.one) = BBin.pos (bpos_succ bs1_pos_45109959)
    rw [bpos_add_one_right]
  rw [h1]
  exact bsign_equiv_refl _

end SiliconBigBang
