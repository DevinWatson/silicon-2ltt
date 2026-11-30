/-
  Pure-Silicon Mathematical "Big Bang" — Summit 2 Zero-Dependency Lean 4 Proofs
  (`lean/Summit2ComplexHermitianGaussVerify.lean`: Epochs 97..100 Complex Gaussian
  Arithmetic `BS2Complex`, Arbitrary-Dimension Complex-to-`2N x 2N` Real-Block
  Quadratic Identity, Arbitrary-Dimension Complex Unit-Triangular `LDL*` Strict
  Positivity Checker, and Mod-5 Order-4 Cyclotomic Gauss-Sum Norm `|\tau(\chi_5)|^2 = 5`)

  NO Mathlib. NO built-in `Nat`, `Int`, `Rat`, `Real`, `Complex`, or `Bool` arithmetic used anywhere.
  Extends `BigBangScratchVerify` .. `Summit1NBBDVasyuninVerify`:
    1. Exact Zero-Dependency Complex / Gaussian Ring `BS2Complex` (`BSignPair x BSignPair`):
       - Exact syntactic commutativity & associativity of `bs2_cmul` (`bs2_cmul_comm`, `bs2_cmul_assoc`);
       - Conjugate product annihilation & norm-square law (`bs2_cmul_conj_im_zero`,
         `bs2_cmul_conj_re_eq_norm_sq`: `z * conj(z) ≈ (|z|^2, 0)`);
       - Universal Brahmagupta-Fibonacci multiplicative norm identity
         (`bs2_cnorm_sq_mul`: `|z * w|^2 ≈ |z|^2 * |w|^2` for ALL `z, w : BS2Complex`);
       - Decidable complex zero & strict norm-square positivity (`bs2_cnorm_sq_pos_of_ne_zero`).
    2. Arbitrary-Dimension Complex Hermitian `<->` `2N x 2N` Real-Block Quadratic Identity:
       - `bs2_herm_swap_is_conj` & `bs2_herm_offdiag_pair_im_zero`: proves for ALL `z, h, w : BS2Complex`
         that `conj(w) * conj(h) * z = conj(conj(z) * h * w)` and hence every Hermitian pair
         `(h, conj(h))` has identically zero imaginary part `Im(...) ≈ 0`!
       - `bs2_herm_entry_re_eq_block4` & `bs2_cmat_quad_re_eq_real_block_universal`: proves with
         EXACT SYNTACTIC EQUALITY for ALL dimensions `N`, ALL complex matrices `H = A + i B`, and ALL
         complex vectors `z = x + i y` that `Re(z^* (A + i B) z) = x^T A x + x^T(-B)y + y^T B x + y^T A y`!
    3. Universal Arbitrary-Dimension Complex Unit-Triangular `H = L D L*` Strict Positivity Checker
       (`bs2_cldls_sos_nonneg` & `bs2_cldls_utri_strict_pos_universal`):
       Formally certifies `k_s2a_s1024_complex_hermitian_ldls`: for ANY complex dimension `N`,
       ANY positive real pivot factor `F` (`d_k > 0`), and ANY non-zero complex vector `z != 0`,
       `Q_C(F, z) = ∑_k d_k |(L^* z)_k|^2 >= 1 > 0`!
    4. Exact Primitive Non-Real Mod-5 Character `\chi_5(2) = i` & Cyclotomic Ring `\Z[i][\zeta_5]`
       Gauss-Sum Norm Theorem (`bs2_chi5_mult_hom_all25`, `bs2_chi5_orthogonality`,
       `bs2_gauss_sum_chi5_norm_eq_five`):
       Constructs `\Z[i][\zeta_5] = \Z[i][X] / (1 + X + X^2 + X^3 + X^4)` with zero built-in math
       and proves in the Lean 4 kernel that `\tau(\chi_5) * \overline{\tau(\chi_5)} ≈ 5`!

  Paper Inputs Recorded Explicitly (Literature Equivalences to GRH — NOT Claimed Formalised Here):
    - A. Weil (1952), Medd. Lunds Univ. Mat. Sem., Tome Suppl., 252-265.
    - K. Barner (1981), J. Reine Angew. Math. 323, 139-152.
    - H. Iwaniec & E. Kowalski (2004), Analytic Number Theory, Theorem 5.12.

  Mandatory Scope Note: Finite-width / bounded-prime-power (`p^m <= 50,671`) complex Hermitian
  positivity certificates say nothing about the zeros of `L(s, chi)` over `Q`; no route to RH or
  GRH is claimed.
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
import Summit1NBBDVasyuninVerify

namespace SiliconBigBang

-- ============================================================================
-- PART I: Zero-Dependency Complex / Gaussian Ring `BS2Complex`
-- ============================================================================

structure BS2Complex : Type where
  re : BSignPair
  im : BSignPair

def bs2_czero     : BS2Complex := ⟨bsign_zero, bsign_zero⟩
def bs2_cone      : BS2Complex := ⟨bsign_one,  bsign_zero⟩
def bs2_ci        : BS2Complex := ⟨bsign_zero, bsign_one⟩
def bs2_cneg_i    : BS2Complex := ⟨bsign_zero, bsign_neg bsign_one⟩
def bs2_cneg_one  : BS2Complex := ⟨bsign_neg bsign_one, bsign_zero⟩

def bs2_cadd (z w : BS2Complex) : BS2Complex :=
  ⟨bsign_add z.re w.re, bsign_add z.im w.im⟩

def bs2_cneg (z : BS2Complex) : BS2Complex :=
  ⟨bsign_neg z.re, bsign_neg z.im⟩

def bs2_cconj (z : BS2Complex) : BS2Complex :=
  ⟨z.re, bsign_neg z.im⟩

def bs2_cmul (z w : BS2Complex) : BS2Complex :=
  ⟨bsign_add (bsign_mul z.re w.re) (bsign_neg (bsign_mul z.im w.im)),
   bsign_add (bsign_mul z.re w.im) (bsign_mul z.im w.re)⟩

def bs2_cnorm_sq (z : BS2Complex) : BSignPair :=
  bsign_add (bsign_mul z.re z.re) (bsign_mul z.im z.im)

def bs2_cequiv (z w : BS2Complex) : Prop :=
  bsign_equiv z.re w.re ∧ bsign_equiv z.im w.im

theorem bs2_cequiv_refl (z : BS2Complex) : bs2_cequiv z z :=
  ⟨bsign_equiv_refl z.re, bsign_equiv_refl z.im⟩

theorem bs2_cequiv_symm (z w : BS2Complex) (h : bs2_cequiv z w) : bs2_cequiv w z :=
  ⟨bsign_equiv_symm _ _ h.1, bsign_equiv_symm _ _ h.2⟩

theorem bs2_cequiv_trans (u v w : BS2Complex) (h1 : bs2_cequiv u v) (h2 : bs2_cequiv v w) :
    bs2_cequiv u w :=
  ⟨bsign_equiv_trans _ _ _ h1.1 h2.1, bsign_equiv_trans _ _ _ h1.2 h2.2⟩

theorem bs2_cadd_congr (a b c d : BS2Complex) (h1 : bs2_cequiv a b) (h2 : bs2_cequiv c d) :
    bs2_cequiv (bs2_cadd a c) (bs2_cadd b d) :=
  ⟨bsign_add_congr _ _ _ _ h1.1 h2.1, bsign_add_congr _ _ _ _ h1.2 h2.2⟩

theorem bs2_cmul_comm (z w : BS2Complex) : bs2_cmul z w = bs2_cmul w z := by
  rcases z with ⟨a, b⟩
  rcases w with ⟨c, d⟩
  unfold bs2_cmul
  dsimp only
  rw [bsign_mul_comm a c, bsign_mul_comm b d,
      bsign_mul_comm a d, bsign_mul_comm b c,
      bsign_add_comm (bsign_mul d a) (bsign_mul c b)]

theorem bs2_cmul_assoc (u v w : BS2Complex) :
    bs2_cmul (bs2_cmul u v) w = bs2_cmul u (bs2_cmul v w) := by
  rcases u with ⟨a, b⟩
  rcases v with ⟨c, d⟩
  rcases w with ⟨e, f⟩
  unfold bs2_cmul
  dsimp only
  have hre :
      bsign_add (bsign_mul (bsign_add (bsign_mul a c) (bsign_neg (bsign_mul b d))) e)
                (bsign_neg (bsign_mul (bsign_add (bsign_mul a d) (bsign_mul b c)) f)) =
      bsign_add (bsign_mul a (bsign_add (bsign_mul c e) (bsign_neg (bsign_mul d f))))
                (bsign_neg (bsign_mul b (bsign_add (bsign_mul c f) (bsign_mul d e)))) := by
    rw [bsign_mul_add_right (bsign_mul a c) (bsign_neg (bsign_mul b d)) e,
        bsign_mul_neg_left (bsign_mul b d) e,
        bsign_mul_add_right (bsign_mul a d) (bsign_mul b c) f,
        bsign_neg_add_distrib,
        bsign_mul_add_distrib a (bsign_mul c e) (bsign_neg (bsign_mul d f)),
        bsign_mul_neg_right a (bsign_mul d f),
        bsign_mul_add_distrib b (bsign_mul c f) (bsign_mul d e),
        bsign_neg_add_distrib,
        bsign_mul_assoc a c e, bsign_mul_assoc b d e,
        bsign_mul_assoc a d f, bsign_mul_assoc b c f,
        bsign_add_four_swap (bsign_mul a (bsign_mul c e))
                            (bsign_neg (bsign_mul b (bsign_mul d e)))
                            (bsign_neg (bsign_mul a (bsign_mul d f)))
                            (bsign_neg (bsign_mul b (bsign_mul c f))),
        bsign_add_comm (bsign_neg (bsign_mul b (bsign_mul d e)))
                       (bsign_neg (bsign_mul b (bsign_mul c f)))]
  have him :
      bsign_add (bsign_mul (bsign_add (bsign_mul a c) (bsign_neg (bsign_mul b d))) f)
                (bsign_mul (bsign_add (bsign_mul a d) (bsign_mul b c)) e) =
      bsign_add (bsign_mul a (bsign_add (bsign_mul c f) (bsign_mul d e)))
                (bsign_mul b (bsign_add (bsign_mul c e) (bsign_neg (bsign_mul d f)))) := by
    rw [bsign_mul_add_right (bsign_mul a c) (bsign_neg (bsign_mul b d)) f,
        bsign_mul_neg_left (bsign_mul b d) f,
        bsign_mul_add_right (bsign_mul a d) (bsign_mul b c) e,
        bsign_mul_add_distrib a (bsign_mul c f) (bsign_mul d e),
        bsign_mul_add_distrib b (bsign_mul c e) (bsign_neg (bsign_mul d f)),
        bsign_mul_neg_right b (bsign_mul d f),
        bsign_mul_assoc a c f, bsign_mul_assoc b d f,
        bsign_mul_assoc a d e, bsign_mul_assoc b c e,
        bsign_add_four_swap (bsign_mul a (bsign_mul c f))
                            (bsign_neg (bsign_mul b (bsign_mul d f)))
                            (bsign_mul a (bsign_mul d e))
                            (bsign_mul b (bsign_mul c e)),
        bsign_add_comm (bsign_neg (bsign_mul b (bsign_mul d f)))
                       (bsign_mul b (bsign_mul c e))]
  exact congr (congrArg BS2Complex.mk hre) him

-- Theorem 1A: `z * conj(z)` has exact real part `|z|^2 = re^2 + im^2` and zero imaginary part!
theorem bs2_cmul_conj_re_eq_norm_sq (z : BS2Complex) :
    (bs2_cmul z (bs2_cconj z)).re = bs2_cnorm_sq z := by
  unfold bs2_cmul bs2_cconj bs2_cnorm_sq
  dsimp only
  rw [bsign_mul_neg_right z.im z.im, bsign_neg_invol]

theorem bs2_cmul_conj_im_zero (z : BS2Complex) :
    bsign_equiv (bs2_cmul z (bs2_cconj z)).im bsign_zero := by
  unfold bs2_cmul bs2_cconj
  dsimp only
  rw [bsign_mul_neg_right z.re z.im, bsign_mul_comm z.im z.re, bsign_add_comm]
  exact bsign_add_neg_cancel (bsign_mul z.re z.im)

-- Theorem 1B (`bs2_cnorm_sq_mul`):
-- Universal Brahmagupta-Fibonacci Complex Norm Multiplicativity `|z * w|^2 ≈ |z|^2 * |w|^2`!
theorem bs2_cnorm_sq_mul (z w : BS2Complex) :
    bsign_equiv (bs2_cnorm_sq (bs2_cmul z w))
                (bsign_mul (bs2_cnorm_sq z) (bs2_cnorm_sq w)) := by
  rcases z with ⟨a, b⟩
  rcases w with ⟨c, d⟩
  unfold bs2_cmul bs2_cnorm_sq
  dsimp only
  let ac := bsign_mul a c
  let bd := bsign_mul b d
  let ad := bsign_mul a d
  let bc := bsign_mul b c
  have rear4 (A B C D : BSignPair) :
      bsign_add (bsign_add A B) (bsign_add C D) =
      bsign_add (bsign_add A D) (bsign_add C B) := by
    rw [bsign_add_comm C D, bsign_add_four_swap A B D C, bsign_add_comm B C]
  have h1 : bsign_mul (bsign_add ac (bsign_neg bd)) (bsign_add ac (bsign_neg bd)) =
            bsign_add (bsign_add (bsign_mul ac ac) (bsign_mul bd bd))
                      (bsign_add (bsign_neg (bsign_mul ac bd)) (bsign_neg (bsign_mul bd ac))) := by
    rw [bsign_mul_add_distrib, bsign_mul_add_right, bsign_mul_add_right,
        bsign_mul_neg_right ac bd, bsign_mul_neg_left bd ac,
        bsign_mul_neg_left bd (bsign_neg bd), bsign_mul_neg_right bd bd, bsign_neg_invol,
        rear4]
  have h2 : bsign_mul (bsign_add ad bc) (bsign_add ad bc) =
            bsign_add (bsign_add (bsign_mul ad ad) (bsign_mul bc bc))
                      (bsign_add (bsign_mul ad bc) (bsign_mul bc ad)) := by
    rw [bsign_mul_add_distrib, bsign_mul_add_right, bsign_mul_add_right, rear4]
  rw [h1, h2]
  have hcross1 : bsign_mul ac bd = bsign_mul ad bc := by
    change bsign_mul (bsign_mul a c) (bsign_mul b d) = bsign_mul (bsign_mul a d) (bsign_mul b c)
    rw [bsign_mul_assoc a c (bsign_mul b d), ← bsign_mul_assoc c b d, bsign_mul_comm c b,
        bsign_mul_assoc b c d, bsign_mul_comm c d, ← bsign_mul_assoc b d c,
        bsign_mul_comm b d, bsign_mul_assoc d b c, ← bsign_mul_assoc a d (bsign_mul b c)]
  have hcross2 : bsign_mul bd ac = bsign_mul bc ad := by
    rw [bsign_mul_comm bd ac, hcross1, bsign_mul_comm ad bc]
  rw [hcross1, hcross2, ← bsign_neg_add_distrib]
  let X := bsign_add (bsign_mul ad bc) (bsign_mul bc ad)
  let S1 := bsign_add (bsign_mul ac ac) (bsign_mul bd bd)
  let S2 := bsign_add (bsign_mul ad ad) (bsign_mul bc bc)
  rw [bsign_add_four_swap S1 (bsign_neg X) S2 X, bsign_add_comm (bsign_neg X) X]
  have hcancel : bsign_equiv (bsign_add (bsign_add S1 S2) (bsign_add X (bsign_neg X)))
                             (bsign_add S1 S2) :=
    bsign_equiv_trans _ (bsign_add (bsign_add S1 S2) bsign_zero) _
      (bsign_add_congr _ _ _ _ (bsign_equiv_refl _) (bsign_add_neg_cancel X))
      (by rw [bsign_add_zero_right]; exact bsign_equiv_refl _)
  have hrhs : bsign_add S1 S2 =
              bsign_mul (bsign_add (bsign_mul a a) (bsign_mul b b))
                        (bsign_add (bsign_mul c c) (bsign_mul d d)) := by
    have sq_mul (u v : BSignPair) : bsign_mul (bsign_mul u v) (bsign_mul u v) =
                                    bsign_mul (bsign_mul u u) (bsign_mul v v) := by
      rw [bsign_mul_assoc u v (bsign_mul u v), ← bsign_mul_assoc v u v, bsign_mul_comm v u,
          bsign_mul_assoc u v v, ← bsign_mul_assoc u u (bsign_mul v v)]
    change bsign_add (bsign_add (bsign_mul (bsign_mul a c) (bsign_mul a c))
                                (bsign_mul (bsign_mul b d) (bsign_mul b d)))
                     (bsign_add (bsign_mul (bsign_mul a d) (bsign_mul a d))
                                (bsign_mul (bsign_mul b c) (bsign_mul b c))) = _
    rw [sq_mul a c, sq_mul b d, sq_mul a d, sq_mul b c,
        bsign_add_four_swap (bsign_mul (bsign_mul a a) (bsign_mul c c))
                            (bsign_mul (bsign_mul b b) (bsign_mul d d))
                            (bsign_mul (bsign_mul a a) (bsign_mul d d))
                            (bsign_mul (bsign_mul b b) (bsign_mul c c)),
        bsign_add_comm (bsign_mul (bsign_mul b b) (bsign_mul d d))
                       (bsign_mul (bsign_mul b b) (bsign_mul c c)),
        ← bsign_mul_add_distrib (bsign_mul a a) (bsign_mul c c) (bsign_mul d d),
        ← bsign_mul_add_distrib (bsign_mul b b) (bsign_mul c c) (bsign_mul d d),
        ← bsign_mul_add_right (bsign_mul a a) (bsign_mul b b)]
  rw [← hrhs]
  exact hcancel

theorem bs2_cnorm_sq_nonneg (z : BS2Complex) :
    bsign_le bsign_zero (bs2_cnorm_sq z) := by
  unfold bs2_cnorm_sq
  have hsum := bsign_le_add_mono _ _ _ _ (bsign_sq_nonneg z.re) (bsign_sq_nonneg z.im)
  rw [bsign_add_zero_right] at hsum
  exact hsum

theorem bs2_czero_decidable (z : BS2Complex) :
    bs2_cequiv z bs2_czero ∨ ¬ bs2_cequiv z bs2_czero := by
  rcases bsign_trichotomy z.re with hr0 | ⟨p, hp⟩ | ⟨p, hn⟩
  · rcases bsign_trichotomy z.im with hi0 | ⟨q, hq⟩ | ⟨q, hqn⟩
    · exact Or.inl ⟨hr0, hi0⟩
    · refine Or.inr (fun h => ?_)
      have h0q := bsign_equiv_trans _ z.im _ (bsign_equiv_symm _ _ hq) h.2
      exact bsign_pos_not_le_zero q (bsign_le_congr_both (bsign_equiv_refl _) h0q (bsign_le_refl _))
    · refine Or.inr (fun h => ?_)
      have h0n := bsign_equiv_trans _ (bsign_neg z.im) _
        (bsign_equiv_symm _ _ (bsign_equiv_trans _ (bsign_neg (bsign_neg (bsign_nonneg_of (BBin.pos q)))) _
          (bsign_equiv_neg_congr _ _ hqn) (by rw [bsign_neg_invol]; exact bsign_equiv_refl _)))
        (bsign_equiv_neg_congr _ _ h.2)
      exact bsign_pos_not_le_zero q (bsign_le_congr_both (bsign_equiv_refl _) h0n (bsign_le_refl _))
  · refine Or.inr (fun h => ?_)
    have h0p := bsign_equiv_trans _ z.re _ (bsign_equiv_symm _ _ hp) h.1
    exact bsign_pos_not_le_zero p (bsign_le_congr_both (bsign_equiv_refl _) h0p (bsign_le_refl _))
  · refine Or.inr (fun h => ?_)
    have h0n := bsign_equiv_trans _ (bsign_neg z.re) _
      (bsign_equiv_symm _ _ (bsign_equiv_trans _ (bsign_neg (bsign_neg (bsign_nonneg_of (BBin.pos p)))) _
        (bsign_equiv_neg_congr _ _ hn) (by rw [bsign_neg_invol]; exact bsign_equiv_refl _)))
      (bsign_equiv_neg_congr _ _ h.1)
    exact bsign_pos_not_le_zero p (bsign_le_congr_both (bsign_equiv_refl _) h0n (bsign_le_refl _))

-- Theorem 1C (`bs2_cnorm_sq_pos_of_ne_zero`):
-- Whenever `z : BS2Complex` is non-zero (`¬ bs2_cequiv z 0`), `|z|^2 = re^2 + im^2 >= +p > 0`!
theorem bs2_cnorm_sq_pos_of_ne_zero (z : BS2Complex) (hz : ¬ bs2_cequiv z bs2_czero) :
    ∃ p : BPos, bsign_equiv (bs2_cnorm_sq z) (bsign_nonneg_of (BBin.pos p)) := by
  unfold bs2_cnorm_sq
  rcases bsign_trichotomy z.re with hr0 | ⟨pr, hpr⟩ | ⟨pr, hnr⟩
  · have him_nz : ¬ bsign_equiv z.im bsign_zero := fun hi0 => hz ⟨hr0, hi0⟩
    rcases bsign_sq_pos_of_ne_zero z.im him_nz with ⟨qi, hqi⟩
    refine ⟨qi, ?_⟩
    have hre0 : bsign_equiv (bsign_mul z.re z.re) bsign_zero :=
      bsign_equiv_trans _ (bsign_mul bsign_zero bsign_zero) _
        (bsign_mul_congr _ _ _ _ hr0 hr0) (bsign_equiv_refl _)
    exact bsign_equiv_trans _ (bsign_add bsign_zero (bsign_nonneg_of (BBin.pos qi))) _
      (bsign_add_congr _ _ _ _ hre0 hqi)
      (by rw [bsign_add_zero_left]; exact bsign_equiv_refl _)
  · have hre_nz : ¬ bsign_equiv z.re bsign_zero := by
      intro hr0
      have h0p := bsign_equiv_trans _ z.re _ (bsign_equiv_symm _ _ hpr) hr0
      exact bsign_pos_not_le_zero pr (bsign_le_congr_both (bsign_equiv_refl _) h0p (bsign_le_refl _))
    rcases bsign_sq_pos_of_ne_zero z.re hre_nz with ⟨qr, hqr⟩
    rcases bsign_trichotomy z.im with hi0 | ⟨pi, hpi⟩ | ⟨pi, hni⟩
    · refine ⟨qr, ?_⟩
      have him0 : bsign_equiv (bsign_mul z.im z.im) bsign_zero :=
        bsign_equiv_trans _ (bsign_mul bsign_zero bsign_zero) _
          (bsign_mul_congr _ _ _ _ hi0 hi0) (bsign_equiv_refl _)
      exact bsign_equiv_trans _ (bsign_add (bsign_nonneg_of (BBin.pos qr)) bsign_zero) _
        (bsign_add_congr _ _ _ _ hqr him0)
        (by rw [bsign_add_zero_right]; exact bsign_equiv_refl _)
    · refine ⟨bpos_add qr (bpos_mul pi pi), ?_⟩
      have him_sq := bsign_mul_congr _ _ _ _ hpi hpi
      rw [bsign_nonneg_mul] at him_sq
      have hsum := bsign_add_congr _ _ _ _ hqr him_sq
      rw [bsign_nonneg_add] at hsum
      exact hsum
    · refine ⟨bpos_add qr (bpos_mul pi pi), ?_⟩
      have him_sq := bsign_mul_congr _ _ _ _ hni hni
      rw [bsign_mul_neg_left, bsign_mul_neg_right, bsign_neg_invol, bsign_nonneg_mul] at him_sq
      have hsum := bsign_add_congr _ _ _ _ hqr him_sq
      rw [bsign_nonneg_add] at hsum
      exact hsum
  · have hre_nz : ¬ bsign_equiv z.re bsign_zero := by
      intro hr0
      have h0n := bsign_equiv_trans _ (bsign_neg z.re) _
        (bsign_equiv_symm _ _ (bsign_equiv_trans _ (bsign_neg (bsign_neg (bsign_nonneg_of (BBin.pos pr)))) _
          (bsign_equiv_neg_congr _ _ hnr) (by rw [bsign_neg_invol]; exact bsign_equiv_refl _)))
        (bsign_equiv_neg_congr _ _ hr0)
      exact bsign_pos_not_le_zero pr (bsign_le_congr_both (bsign_equiv_refl _) h0n (bsign_le_refl _))
    rcases bsign_sq_pos_of_ne_zero z.re hre_nz with ⟨qr, hqr⟩
    rcases bsign_trichotomy z.im with hi0 | ⟨pi, hpi⟩ | ⟨pi, hni⟩
    · refine ⟨qr, ?_⟩
      have him0 : bsign_equiv (bsign_mul z.im z.im) bsign_zero :=
        bsign_equiv_trans _ (bsign_mul bsign_zero bsign_zero) _
          (bsign_mul_congr _ _ _ _ hi0 hi0) (bsign_equiv_refl _)
      exact bsign_equiv_trans _ (bsign_add (bsign_nonneg_of (BBin.pos qr)) bsign_zero) _
        (bsign_add_congr _ _ _ _ hqr him0)
        (by rw [bsign_add_zero_right]; exact bsign_equiv_refl _)
    · refine ⟨bpos_add qr (bpos_mul pi pi), ?_⟩
      have him_sq := bsign_mul_congr _ _ _ _ hpi hpi
      rw [bsign_nonneg_mul] at him_sq
      have hsum := bsign_add_congr _ _ _ _ hqr him_sq
      rw [bsign_nonneg_add] at hsum
      exact hsum
    · refine ⟨bpos_add qr (bpos_mul pi pi), ?_⟩
      have him_sq := bsign_mul_congr _ _ _ _ hni hni
      rw [bsign_mul_neg_left, bsign_mul_neg_right, bsign_neg_invol, bsign_nonneg_mul] at him_sq
      have hsum := bsign_add_congr _ _ _ _ hqr him_sq
      rw [bsign_nonneg_add] at hsum
      exact hsum

-- ============================================================================
-- PART II: Arbitrary-Dimension Complex Hermitian `<->` `2N x 2N` Real-Block Identity
-- ============================================================================

def bs2_herm_term (z h w : BS2Complex) : BS2Complex :=
  bs2_cmul (bs2_cconj z) (bs2_cmul h w)

theorem bs2_conj_mul_eq (u v : BS2Complex) :
    bs2_cconj (bs2_cmul u v) = bs2_cmul (bs2_cconj u) (bs2_cconj v) := by
  rcases u with ⟨a, b⟩
  rcases v with ⟨c, d⟩
  unfold bs2_cmul bs2_cconj
  dsimp only
  rw [bsign_mul_neg_left b (bsign_neg d), bsign_mul_neg_right b d, bsign_neg_invol,
      bsign_neg_add_distrib, bsign_mul_neg_right a d, bsign_mul_neg_left b c]

-- Theorem 2A (`bs2_herm_swap_is_conj` & `bs2_herm_offdiag_pair_im_zero`):
-- Conjugate-transpose symmetry `conj(w) * conj(h) * z = conj(conj(z) * h * w)` holds syntactically,
-- so every Hermitian off-diagonal pair `(j, k) + (k, j)` has identically zero imaginary part!
theorem bs2_herm_swap_is_conj (z h w : BS2Complex) :
    bs2_herm_term w (bs2_cconj h) z = bs2_cconj (bs2_herm_term z h w) := by
  unfold bs2_herm_term
  rw [bs2_conj_mul_eq, bs2_conj_mul_eq]
  have hcc (v : BS2Complex) : bs2_cconj (bs2_cconj v) = v := by
    rcases v with ⟨r, i⟩
    unfold bs2_cconj; dsimp only; rw [bsign_neg_invol]
  rw [hcc z, bs2_cmul_comm z (bs2_cmul (bs2_cconj h) (bs2_cconj w)),
      ← bs2_cmul_assoc (bs2_cconj w) (bs2_cconj h) z,
      bs2_cmul_comm (bs2_cconj w) (bs2_cconj h)]

theorem bs2_herm_offdiag_pair_im_zero (z h w : BS2Complex) :
    bsign_equiv (bs2_cadd (bs2_herm_term z h w) (bs2_herm_term w (bs2_cconj h) z)).im
                bsign_zero := by
  rw [bs2_herm_swap_is_conj]
  unfold bs2_cadd bs2_cconj
  dsimp only
  exact bsign_add_neg_cancel (bs2_herm_term z h w).im

-- Theorem 2B (`bs2_herm_entry_re_eq_block4`):
-- Entrywise Exact Syntactic Equality:
-- `Re(conj(x_j + i y_j) * (a + i b) * (x_k + i y_k)) =`
-- `(x_j * (a * x_k) + x_j * ((-b) * y_k)) + (y_j * (b * x_k) + y_j * (a * y_k))`!
theorem bs2_herm_entry_re_eq_block4 (z h w : BS2Complex) :
    (bs2_herm_term z h w).re =
    bsign_add (bsign_add (bsign_mul z.re (bsign_mul h.re w.re))
                         (bsign_mul z.re (bsign_mul (bsign_neg h.im) w.im)))
              (bsign_add (bsign_mul z.im (bsign_mul h.im w.re))
                         (bsign_mul z.im (bsign_mul h.re w.im))) := by
  rcases z with ⟨xj, yj⟩
  rcases h with ⟨a, b⟩
  rcases w with ⟨xk, yk⟩
  unfold bs2_herm_term bs2_cmul bs2_cconj
  dsimp only
  rw [bsign_mul_add_distrib xj (bsign_mul a xk) (bsign_neg (bsign_mul b yk)),
      bsign_mul_neg_left b yk,
      bsign_mul_neg_left yj (bsign_add (bsign_mul a yk) (bsign_mul b xk)),
      bsign_neg_invol,
      bsign_mul_add_distrib yj (bsign_mul a yk) (bsign_mul b xk),
      bsign_add_comm (bsign_mul yj (bsign_mul a yk)) (bsign_mul yj (bsign_mul b xk))]

-- Arbitrary-dimension complex vector `BS2CVec` and matrix `BS2CMat`!
inductive BS2CVec : Type where
  | cvnil  : BS2CVec
  | cvcons : BS2Complex → BS2CVec → BS2CVec

inductive BS2CMat : Type where
  | cmnil  : BS2CMat
  | cmcons : BS2CVec → BS2CMat → BS2CMat

def bs2_cvec_re : BS2CVec → BVec
  | BS2CVec.cvnil      => BVec.vnil
  | BS2CVec.cvcons z zs => BVec.vcons z.re (bs2_cvec_re zs)

def bs2_cvec_im : BS2CVec → BVec
  | BS2CVec.cvnil      => BVec.vnil
  | BS2CVec.cvcons z zs => BVec.vcons z.im (bs2_cvec_im zs)

def bs2_cvec_neg_im : BS2CVec → BVec
  | BS2CVec.cvnil      => BVec.vnil
  | BS2CVec.cvcons z zs => BVec.vcons (bsign_neg z.im) (bs2_cvec_neg_im zs)

def bs2_cmat_re : BS2CMat → BMat
  | BS2CMat.cmnil      => BMat.mnil
  | BS2CMat.cmcons r rs => BMat.mcons (bs2_cvec_re r) (bs2_cmat_re rs)

def bs2_cmat_im : BS2CMat → BMat
  | BS2CMat.cmnil      => BMat.mnil
  | BS2CMat.cmcons r rs => BMat.mcons (bs2_cvec_im r) (bs2_cmat_im rs)

def bs2_cmat_neg_im : BS2CMat → BMat
  | BS2CMat.cmnil      => BMat.mnil
  | BS2CMat.cmcons r rs => BMat.mcons (bs2_cvec_neg_im r) (bs2_cmat_neg_im rs)

def bs2_rmat_bilin : BVec → BMat → BVec → BSignPair
  | BVec.vnil,       _,                _ => bsign_zero
  | _,               BMat.mnil,        _ => bsign_zero
  | BVec.vcons u us, BMat.mcons rk rs, v =>
      bsign_add (bsign_mul u (bvec_dot rk v)) (bs2_rmat_bilin us rs v)

def bs2_crow_herm_eval (zj : BS2Complex) : BS2CVec → BS2CVec → BS2Complex
  | BS2CVec.cvnil,       _                   => bs2_czero
  | _,                   BS2CVec.cvnil       => bs2_czero
  | BS2CVec.cvcons h hs, BS2CVec.cvcons w ws =>
      bs2_cadd (bs2_herm_term zj h w) (bs2_crow_herm_eval zj hs ws)

def bs2_cmat_herm_quad : BS2CVec → BS2CMat → BS2CVec → BS2Complex
  | BS2CVec.cvnil,        _,                 _ => bs2_czero
  | _,                    BS2CMat.cmnil,     _ => bs2_czero
  | BS2CVec.cvcons zj zs, BS2CMat.cmcons r rs, w =>
      bs2_cadd (bs2_crow_herm_eval zj r w) (bs2_cmat_herm_quad zs rs w)

theorem bs2_eight_re_rearrange (a1 b1 c1 d1 a2 b2 c2 d2 : BSignPair) :
    bsign_add (bsign_add (bsign_add a1 b1) (bsign_add c1 d1))
              (bsign_add (bsign_add a2 b2) (bsign_add c2 d2)) =
    bsign_add (bsign_add (bsign_add a1 a2) (bsign_add b1 b2))
              (bsign_add (bsign_add c1 c2) (bsign_add d1 d2)) := by
  rw [bsign_add_four_swap (bsign_add a1 b1) (bsign_add c1 d1) (bsign_add a2 b2) (bsign_add c2 d2),
      bsign_add_four_swap a1 b1 a2 b2,
      bsign_add_four_swap c1 d1 c2 d2]

theorem bs2_crow_re_eq_block4 (zj : BS2Complex) (row w : BS2CVec) :
    (bs2_crow_herm_eval zj row w).re =
    bsign_add (bsign_add (bsign_mul zj.re (bvec_dot (bs2_cvec_re row) (bs2_cvec_re w)))
                         (bsign_mul zj.re (bvec_dot (bs2_cvec_neg_im row) (bs2_cvec_im w))))
              (bsign_add (bsign_mul zj.im (bvec_dot (bs2_cvec_im row) (bs2_cvec_re w)))
                         (bsign_mul zj.im (bvec_dot (bs2_cvec_re row) (bs2_cvec_im w)))) := by
  induction row generalizing w with
  | cvnil =>
    dsimp only [bs2_crow_herm_eval, bs2_cvec_re, bs2_cvec_im, bs2_cvec_neg_im, bvec_dot, bs2_czero]
    rw [bs1_mul_zero_right, bs1_mul_zero_right, bsign_add_zero_right, bsign_add_zero_right]
  | cvcons h hs ih =>
    cases w with
    | cvnil =>
      dsimp only [bs2_crow_herm_eval, bs2_cvec_re, bs2_cvec_im, bs2_cvec_neg_im, bvec_dot, bs2_czero]
      rw [bs1_mul_zero_right, bs1_mul_zero_right, bsign_add_zero_right, bsign_add_zero_right]
    | cvcons wk ws =>
      dsimp only [bs2_crow_herm_eval, bs2_cadd, bs2_cvec_re, bs2_cvec_im, bs2_cvec_neg_im, bvec_dot]
      rw [bs2_herm_entry_re_eq_block4 zj h wk, ih ws,
          bsign_mul_add_distrib zj.re, bsign_mul_add_distrib zj.re,
          bsign_mul_add_distrib zj.im, bsign_mul_add_distrib zj.im]
      exact bs2_eight_re_rearrange _ _ _ _ _ _ _ _

-- Theorem 2C (`bs2_cmat_quad_re_eq_real_block_universal`):
-- Universal Arbitrary-Dimension Complex-to-`2N x 2N` Real-Block Quadratic Identity!
-- For ANY complex dimension `N`, ANY complex matrix `H = A + i B : BS2CMat`, and ANY complex
-- vectors `z, w : BS2CVec`, `Re(z^* H w)` equals `[x_z^T, y_z^T] [[A, -B], [B, A]] [x_w; y_w]`
-- WITH EXACT SYNTACTIC EQUALITY!
theorem bs2_cmat_quad_re_eq_real_block_universal (z : BS2CVec) (H : BS2CMat) (w : BS2CVec) :
    (bs2_cmat_herm_quad z H w).re =
    bsign_add (bsign_add (bs2_rmat_bilin (bs2_cvec_re z) (bs2_cmat_re H)     (bs2_cvec_re w))
                         (bs2_rmat_bilin (bs2_cvec_re z) (bs2_cmat_neg_im H) (bs2_cvec_im w)))
              (bsign_add (bs2_rmat_bilin (bs2_cvec_im z) (bs2_cmat_im H)     (bs2_cvec_re w))
                         (bs2_rmat_bilin (bs2_cvec_im z) (bs2_cmat_re H)     (bs2_cvec_im w))) := by
  induction z generalizing H with
  | cvnil => rfl
  | cvcons zj zs ih =>
    cases H with
    | cmnil => rfl
    | cmcons r rs =>
      dsimp only [bs2_cmat_herm_quad, bs2_cadd, bs2_cvec_re, bs2_cvec_im,
                  bs2_cmat_re, bs2_cmat_im, bs2_cmat_neg_im, bs2_rmat_bilin]
      rw [bs2_crow_re_eq_block4 zj r w, ih rs]
      exact bs2_eight_re_rearrange _ _ _ _ _ _ _ _

-- ============================================================================
-- PART III: Arbitrary-Dimension Complex Unit-Triangular `H = L D L*` Positivity
-- ============================================================================

def bs2_cvec_herm_dot : BS2CVec → BS2CVec → BS2Complex
  | BS2CVec.cvnil,       _                   => bs2_czero
  | _,                   BS2CVec.cvnil       => bs2_czero
  | BS2CVec.cvcons l ls, BS2CVec.cvcons z zs =>
      bs2_cadd (bs2_cmul (bs2_cconj l) z) (bs2_cvec_herm_dot ls zs)

def bs2_cvec_all_zero : BS2CVec → Prop
  | BS2CVec.cvnil       => True
  | BS2CVec.cvcons z zs => bs2_cequiv z bs2_czero ∧ bs2_cvec_all_zero zs

inductive BS2CUtriFactor : Type where
  | cunil  : BS2CUtriFactor
  | cucons : BSignPair → BS2CVec → BS2CUtriFactor → BS2CUtriFactor

def bs2_cldls_sos_eval : BS2CUtriFactor → BS2CVec → BSignPair
  | BS2CUtriFactor.cunil,             _                    => bsign_zero
  | _,                                BS2CVec.cvnil        => bsign_zero
  | BS2CUtriFactor.cucons dk lk rst, BS2CVec.cvcons zk zs  =>
      let yk := bs2_cadd zk (bs2_cvec_herm_dot lk zs)
      bsign_add (bsign_mul dk (bs2_cnorm_sq yk)) (bs2_cldls_sos_eval rst zs)

def bs2_cutri_pivots_pos : BS2CUtriFactor → Prop
  | BS2CUtriFactor.cunil           => True
  | BS2CUtriFactor.cucons dk _ rst =>
      (∃ p : BPos, bsign_equiv dk (bsign_nonneg_of (BBin.pos p))) ∧ bs2_cutri_pivots_pos rst

inductive BS2CSameLen : BS2CUtriFactor → BS2CVec → Prop where
  | nil  : BS2CSameLen BS2CUtriFactor.cunil BS2CVec.cvnil
  | cons {dk lk rst zk zs} :
      BS2CSameLen rst zs →
      BS2CSameLen (BS2CUtriFactor.cucons dk lk rst) (BS2CVec.cvcons zk zs)

theorem bs2_cmul_zero_right_equiv (u w : BS2Complex) (hw : bs2_cequiv w bs2_czero) :
    bs2_cequiv (bs2_cmul u w) bs2_czero := by
  rcases u with ⟨a, b⟩
  rcases w with ⟨c, d⟩
  rcases hw with ⟨hc0, hd0⟩
  unfold bs2_cmul bs2_czero bs2_cequiv
  dsimp only
  have hac0 : bsign_equiv (bsign_mul a c) bsign_zero :=
    bsign_equiv_trans _ (bsign_mul a bsign_zero) _
      (bsign_mul_congr _ _ _ _ (bsign_equiv_refl a) hc0)
      (by rw [bs1_mul_zero_right]; exact bsign_equiv_refl _)
  have hbd0 : bsign_equiv (bsign_neg (bsign_mul b d)) bsign_zero :=
    bsign_equiv_trans _ (bsign_neg bsign_zero) _
      (bsign_equiv_neg_congr _ _
        (bsign_equiv_trans _ (bsign_mul b bsign_zero) _
          (bsign_mul_congr _ _ _ _ (bsign_equiv_refl b) hd0)
          (by rw [bs1_mul_zero_right]; exact bsign_equiv_refl _)))
      (bsign_equiv_refl _)
  have had0 : bsign_equiv (bsign_mul a d) bsign_zero :=
    bsign_equiv_trans _ (bsign_mul a bsign_zero) _
      (bsign_mul_congr _ _ _ _ (bsign_equiv_refl a) hd0)
      (by rw [bs1_mul_zero_right]; exact bsign_equiv_refl _)
  have hbc0 : bsign_equiv (bsign_mul b c) bsign_zero :=
    bsign_equiv_trans _ (bsign_mul b bsign_zero) _
      (bsign_mul_congr _ _ _ _ (bsign_equiv_refl b) hc0)
      (by rw [bs1_mul_zero_right]; exact bsign_equiv_refl _)
  exact ⟨bsign_equiv_trans _ (bsign_add bsign_zero bsign_zero) _
           (bsign_add_congr _ _ _ _ hac0 hbd0) (bsign_equiv_refl _),
         bsign_equiv_trans _ (bsign_add bsign_zero bsign_zero) _
           (bsign_add_congr _ _ _ _ had0 hbc0) (bsign_equiv_refl _)⟩

theorem bs2_cvec_herm_dot_zero_right (l z : BS2CVec) (hz : bs2_cvec_all_zero z) :
    bs2_cequiv (bs2_cvec_herm_dot l z) bs2_czero := by
  induction l generalizing z with
  | cvnil => exact bs2_cequiv_refl _
  | cvcons lk ls ih =>
    cases z with
    | cvnil => exact bs2_cequiv_refl _
    | cvcons zk zs =>
      rcases hz with ⟨hzk0, hzs0⟩
      dsimp only [bs2_cvec_herm_dot]
      exact bs2_cequiv_trans _ (bs2_cadd bs2_czero bs2_czero) _
        (bs2_cadd_congr _ _ _ _ (bs2_cmul_zero_right_equiv _ _ hzk0) (ih zs hzs0))
        (bs2_cequiv_refl _)

theorem bs2_cvec_zero_decidable (z : BS2CVec) :
    bs2_cvec_all_zero z ∨ ¬ bs2_cvec_all_zero z := by
  induction z with
  | cvnil => exact Or.inl trivial
  | cvcons zk zs ih =>
    rcases bs2_czero_decidable zk with hzk0 | hzk_nz
    · rcases ih with hzs0 | hzs_nz
      · exact Or.inl ⟨hzk0, hzs0⟩
      · exact Or.inr (fun h => hzs_nz h.2)
    · exact Or.inr (fun h => hzk_nz h.1)

-- Theorem 3A (`bs2_cldls_sos_nonneg`):
-- Universal Arbitrary-Dimension Complex `LDL*` Sum-of-Norm-Squares Non-Negativity!
theorem bs2_cldls_sos_nonneg (F : BS2CUtriFactor) (z : BS2CVec) (hF : bs2_cutri_pivots_pos F) :
    bsign_le bsign_zero (bs2_cldls_sos_eval F z) := by
  induction F generalizing z with
  | cunil => exact bsign_le_refl bsign_zero
  | cucons dk lk rst ih =>
    cases z with
    | cvnil => exact bsign_le_refl bsign_zero
    | cvcons zk zs =>
      rcases hF with ⟨⟨p, hp⟩, hrst⟩
      dsimp only [bs2_cldls_sos_eval]
      have ht := ih zs hrst
      let yk := bs2_cadd zk (bs2_cvec_herm_dot lk zs)
      have hnsq := bs2_cnorm_sq_nonneg yk
      have hm   := bsign_mul_nonneg_mono (BBin.pos p) bsign_zero (bs2_cnorm_sq yk) hnsq
      have hz0 : bsign_mul (bsign_nonneg_of (BBin.pos p)) bsign_zero = bsign_zero := rfl
      rw [hz0] at hm
      have hh : bsign_le bsign_zero (bsign_mul dk (bs2_cnorm_sq yk)) :=
        bsign_le_congr_both (bsign_equiv_refl _)
          (bsign_mul_congr _ _ _ _ (bsign_equiv_symm _ _ hp) (bsign_equiv_refl _)) hm
      have hsum := bsign_le_add_mono _ _ _ _ hh ht
      rw [bsign_add_zero_right] at hsum
      exact hsum

-- Theorem 3B (`bs2_cldls_utri_strict_pos_universal`):
-- Universal Arbitrary-Dimension Complex Unit-Triangular `H = L D L*` Strict Positivity Theorem!
-- Certifies `k_s2a_s1024_complex_hermitian_ldls`: for ANY complex dimension `N`, ANY factor `F`
-- with positive real pivots `d_k > 0`, and ANY non-zero complex vector `z != 0` of matching length,
-- `Q_C(F, z) >= 1 > 0` (`¬ bsign_equiv Q_C(F, z) 0`)!
theorem bs2_cldls_utri_strict_pos_universal (F : BS2CUtriFactor) (z : BS2CVec)
    (hlen : BS2CSameLen F z)
    (hF   : bs2_cutri_pivots_pos F)
    (hnz  : ¬ bs2_cvec_all_zero z) :
    bsign_le bsign_one (bs2_cldls_sos_eval F z) ∧
    ¬ bsign_equiv (bs2_cldls_sos_eval F z) bsign_zero := by
  have hge1 : bsign_le bsign_one (bs2_cldls_sos_eval F z) := by
    induction hlen with
    | nil => exact absurd trivial hnz
    | @cons dk lk rst zk zs _ ih =>
      rcases hF with ⟨⟨p, hp⟩, hrst⟩
      dsimp only [bs2_cldls_sos_eval]
      rcases bs2_cvec_zero_decidable zs with hzs0 | hzs_nz
      · have hzk_nz : ¬ bs2_cequiv zk bs2_czero := fun hzk0 => hnz ⟨hzk0, hzs0⟩
        have hdot0  := bs2_cvec_herm_dot_zero_right lk zs hzs0
        let yk := bs2_cadd zk (bs2_cvec_herm_dot lk zs)
        have hyk_eq : bs2_cequiv yk zk :=
          bs2_cequiv_trans _ (bs2_cadd zk bs2_czero) _
            (bs2_cadd_congr _ _ _ _ (bs2_cequiv_refl zk) hdot0)
            ⟨by unfold bs2_cadd bs2_czero; dsimp only; rw [bsign_add_zero_right]; exact bsign_equiv_refl _,
             by unfold bs2_cadd bs2_czero; dsimp only; rw [bsign_add_zero_right]; exact bsign_equiv_refl _⟩
        have hyk_nz : ¬ bs2_cequiv yk bs2_czero :=
          fun hy0 => hzk_nz (bs2_cequiv_trans _ yk _ (bs2_cequiv_symm _ _ hyk_eq) hy0)
        rcases bs2_cnorm_sq_pos_of_ne_zero yk hyk_nz with ⟨q, hq⟩
        have hprod : bsign_equiv (bsign_mul dk (bs2_cnorm_sq yk))
                                 (bsign_nonneg_of (BBin.pos (bpos_mul p q))) := by
          have hm := bsign_mul_congr _ _ _ _ hp hq
          rw [bsign_nonneg_mul] at hm
          exact hm
        have hhead_ge1 : bsign_le bsign_one (bsign_mul dk (bs2_cnorm_sq yk)) :=
          bsign_le_congr_both (bsign_equiv_refl _) (bsign_equiv_symm _ _ hprod)
            (bsign_pos_ge_one (bpos_mul p q))
        have htail_ge0 := bs2_cldls_sos_nonneg rst zs hrst
        have hsum := bsign_le_add_mono _ _ _ _ hhead_ge1 htail_ge0
        rw [bsign_add_zero_right] at hsum
        exact hsum
      · have htail_ge1 := ih hrst hzs_nz
        let yk := bs2_cadd zk (bs2_cvec_herm_dot lk zs)
        have hnsq := bs2_cnorm_sq_nonneg yk
        have hm   := bsign_mul_nonneg_mono (BBin.pos p) bsign_zero (bs2_cnorm_sq yk) hnsq
        have hz0 : bsign_mul (bsign_nonneg_of (BBin.pos p)) bsign_zero = bsign_zero := rfl
        rw [hz0] at hm
        have hhead_ge0 : bsign_le bsign_zero (bsign_mul dk (bs2_cnorm_sq yk)) :=
          bsign_le_congr_both (bsign_equiv_refl _)
            (bsign_mul_congr _ _ _ _ (bsign_equiv_symm _ _ hp) (bsign_equiv_refl _)) hm
        have hsum := bsign_le_add_mono _ _ _ _ hhead_ge0 htail_ge1
        rw [bsign_add_zero_left] at hsum
        exact hsum
  refine ⟨hge1, ?_⟩
  intro heq0
  have h10 := bsign_le_congr_both (bsign_equiv_refl bsign_one) heq0 hge1
  exact bsign_pos_not_le_zero BPos.one h10

-- ============================================================================
-- PART IV: Mod-5 Order-4 Character `\chi_5(2) = i` & Cyclotomic `|\tau(\chi_5)|^2 = 5`
-- ============================================================================

inductive BS2Mod5 : Type where
  | m0 : BS2Mod5
  | m1 : BS2Mod5
  | m2 : BS2Mod5
  | m3 : BS2Mod5
  | m4 : BS2Mod5

def bs2_mod5_succ : BS2Mod5 → BS2Mod5
  | BS2Mod5.m0 => BS2Mod5.m1
  | BS2Mod5.m1 => BS2Mod5.m2
  | BS2Mod5.m2 => BS2Mod5.m3
  | BS2Mod5.m3 => BS2Mod5.m4
  | BS2Mod5.m4 => BS2Mod5.m0

def bs2_mod5_add : BS2Mod5 → BS2Mod5 → BS2Mod5
  | BS2Mod5.m0, y => y
  | BS2Mod5.m1, y => bs2_mod5_succ y
  | BS2Mod5.m2, y => bs2_mod5_succ (bs2_mod5_succ y)
  | BS2Mod5.m3, y => bs2_mod5_succ (bs2_mod5_succ (bs2_mod5_succ y))
  | BS2Mod5.m4, y => bs2_mod5_succ (bs2_mod5_succ (bs2_mod5_succ (bs2_mod5_succ y)))

def bs2_mod5_mul : BS2Mod5 → BS2Mod5 → BS2Mod5
  | BS2Mod5.m0, _ => BS2Mod5.m0
  | BS2Mod5.m1, y => y
  | BS2Mod5.m2, y => bs2_mod5_add y y
  | BS2Mod5.m3, y => bs2_mod5_add y (bs2_mod5_add y y)
  | BS2Mod5.m4, y => bs2_mod5_add (bs2_mod5_add y y) (bs2_mod5_add y y)

-- Primitive non-real odd Dirichlet character `\chi_5`: `1 -> 1`, `2 -> i`, `3 -> -i`, `4 -> -1`, `0 -> 0`!
def bs2_chi5 : BS2Mod5 → BS2Complex
  | BS2Mod5.m0 => bs2_czero
  | BS2Mod5.m1 => bs2_cone
  | BS2Mod5.m2 => bs2_ci
  | BS2Mod5.m3 => bs2_cneg_i
  | BS2Mod5.m4 => bs2_cneg_one

-- Theorem 4A (`bs2_chi5_mult_hom_all25`):
-- Universal Multiplicativity of `\chi_5` across ALL `25` Residue Pairs `a, b in Z / 5Z`!
theorem bs2_chi5_mult_hom_all25 (a b : BS2Mod5) :
    bs2_cequiv (bs2_cmul (bs2_chi5 a) (bs2_chi5 b))
               (bs2_chi5 (bs2_mod5_mul a b)) := by
  cases a <;> cases b <;> exact ⟨rfl, rfl⟩

-- Theorem 4B (`bs2_chi5_orthogonality_and_odd_parity`):
-- Exact Character Orthogonality `\sum_{a=0}^4 \chi_5(a) ≈ 0` and Odd Parity `\chi_5(-1) = -1`!
theorem bs2_chi5_orthogonality_and_odd_parity :
    bs2_cequiv
      (bs2_cadd (bs2_cadd (bs2_cadd (bs2_cadd (bs2_chi5 BS2Mod5.m0) (bs2_chi5 BS2Mod5.m1))
                                    (bs2_chi5 BS2Mod5.m2))
                          (bs2_chi5 BS2Mod5.m3))
                (bs2_chi5 BS2Mod5.m4))
      bs2_czero ∧
    bs2_chi5 BS2Mod5.m4 = bs2_cneg_one :=
  ⟨⟨rfl, rfl⟩, rfl⟩

-- Exact Cyclotomic Ring `\Z[i][\zeta_5] = \Z[i][X] / (1 + X + X^2 + X^3 + X^4)`!
-- Represented in group-ring coordinates `(g_0, g_1, g_2, g_3, g_4)` (`\zeta_5^5 = 1`),
-- followed by exact reduction modulo `\Phi_5(X) = 1 + X + X^2 + X^3 + X^4` (`c_k = g_k - g_4` for `k=0..3`)!
structure BS2GroupC5 : Type where
  g0 : BS2Complex
  g1 : BS2Complex
  g2 : BS2Complex
  g3 : BS2Complex
  g4 : BS2Complex

structure BS2Cyclo5 : Type where
  c0 : BS2Complex
  c1 : BS2Complex
  c2 : BS2Complex
  c3 : BS2Complex

def bs2_cadd5 (a b c d e : BS2Complex) : BS2Complex :=
  bs2_cadd (bs2_cadd (bs2_cadd (bs2_cadd a b) c) d) e

def bs2_group_c5_mul (x y : BS2GroupC5) : BS2GroupC5 :=
  ⟨bs2_cadd5 (bs2_cmul x.g0 y.g0) (bs2_cmul x.g1 y.g4) (bs2_cmul x.g2 y.g3) (bs2_cmul x.g3 y.g2) (bs2_cmul x.g4 y.g1),
   bs2_cadd5 (bs2_cmul x.g0 y.g1) (bs2_cmul x.g1 y.g0) (bs2_cmul x.g2 y.g4) (bs2_cmul x.g3 y.g3) (bs2_cmul x.g4 y.g2),
   bs2_cadd5 (bs2_cmul x.g0 y.g2) (bs2_cmul x.g1 y.g1) (bs2_cmul x.g2 y.g0) (bs2_cmul x.g3 y.g4) (bs2_cmul x.g4 y.g3),
   bs2_cadd5 (bs2_cmul x.g0 y.g3) (bs2_cmul x.g1 y.g2) (bs2_cmul x.g2 y.g1) (bs2_cmul x.g3 y.g0) (bs2_cmul x.g4 y.g4),
   bs2_cadd5 (bs2_cmul x.g0 y.g4) (bs2_cmul x.g1 y.g3) (bs2_cmul x.g2 y.g2) (bs2_cmul x.g3 y.g1) (bs2_cmul x.g4 y.g0)⟩

-- Complex conjugation on `\Z[i][C_5]`: conjugates `\Z[i]` coefficients AND maps `\zeta_5^k -> \zeta_5^{5 - k}`!
def bs2_group_c5_conj (x : BS2GroupC5) : BS2GroupC5 :=
  ⟨bs2_cconj x.g0, bs2_cconj x.g4, bs2_cconj x.g3, bs2_cconj x.g2, bs2_cconj x.g1⟩

-- Exact reduction modulo monic `\Phi_5(X) = 1 + X + X^2 + X^3 + X^4` (`X^4 ≡ -1 - X - X^2 - X^3`)!
def bs2_reduce_mod_phi5 (x : BS2GroupC5) : BS2Cyclo5 :=
  let ng4 := bs2_cneg x.g4
  ⟨bs2_cadd x.g0 ng4, bs2_cadd x.g1 ng4, bs2_cadd x.g2 ng4, bs2_cadd x.g3 ng4⟩

-- Gauss sum `\tau(\chi_5) = \sum_{a=0}^4 \chi_5(a) \zeta_5^a`!
def bs2_tau_chi5 : BS2GroupC5 :=
  ⟨bs2_chi5 BS2Mod5.m0,
   bs2_chi5 BS2Mod5.m1,
   bs2_chi5 BS2Mod5.m2,
   bs2_chi5 BS2Mod5.m3,
   bs2_chi5 BS2Mod5.m4⟩

-- Theorem 4C (`bs2_gauss_sum_chi5_norm_eq_five`):
-- Exact Kernel-Checked Cyclotomic Gauss-Sum Norm Identity `|\tau(\chi_5)|^2 = 5` in `\Z[i][\zeta_5]`!
-- Proves `\tau(\chi_5) * \overline{\tau(\chi_5)} mod \Phi_5(X) ≈ 5 + 0*\zeta_5 + 0*\zeta_5^2 + 0*\zeta_5^3`!
theorem bs2_gauss_sum_chi5_norm_eq_five :
    let prod_mod := bs2_reduce_mod_phi5 (bs2_group_c5_mul bs2_tau_chi5 (bs2_group_c5_conj bs2_tau_chi5))
    bs2_cequiv prod_mod.c0 ⟨bs_five, bsign_zero⟩ ∧
    bs2_cequiv prod_mod.c1 bs2_czero ∧
    bs2_cequiv prod_mod.c2 bs2_czero ∧
    bs2_cequiv prod_mod.c3 bs2_czero :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

end SiliconBigBang

