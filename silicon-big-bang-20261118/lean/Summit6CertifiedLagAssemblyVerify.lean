/-
  Pure-Silicon Mathematical "Big Bang" -- Summit 6: Zero-Dependency In-Lean Certified
  Interval Arithmetic & True Barner-Weil Explicit-Formula Lag Assembler
  (`lean/Summit6CertifiedLagAssemblyVerify.lean`).

  NO Mathlib. NO built-in `Nat`, `Int`, `Rat`, `Real`, `Float`, or `Bool` arithmetic.
  Imports ONLY `BigBangScratchVerify` and `Frontier3LDLTCheckerVerify`.
  Constructive / `propext`-only (`0` `sorry`, `0` custom `axiom`, `0` `Classical.choice`,
  `0` `Quot.sound`, `0` `decide`/`ofReduceBool`, `0` `_sparseCasesOn` catch-all wildcards,
  `0` `simp` on recursive `SiliconBigBang` definitions).

  Closes the Python lag-assembly trust boundary inside the Lean 4 kernel in four layers:
    (a) Certified Dyadic/Scaled Interval Arithmetic (`BS6Iv := BSignPair × BSignPair`,
        `BS6InIv`, `BS6RatInIv`) & Universal Soundness Laws:
          `bs6_iv_add_sound`, `bs6_iv_sub_sound`, `bs6_iv_neg_sound`,
          `bs6_iv_scale_nonneg_sound`, `bs6_iv_mul_nonneg_sound`,
          `bs6_iv_mul_nonneg_scaled_sound`, `bs6_rat_floor_ceil_chk_sound`,
          `bs6_isqrt_bracket_sound`, `bs6_inv_sqrt_bracket_sound`.
    (b) Universal Alternating-Bracket & Geometric-Remainder Soundness + In-Lean Series
        & Prime-Sum Evaluators (`bs6_alt_series_bracket_sound`,
        `bs6_geom_series_pos_bracket_sound`):
          - Trial-division prime-power (von Mangoldt) table up to `n <= 16`
            (`p^m in {2, 3, 4, 5, 7, 8, 9, 11, 13, 16}`, `bs6_pp_table_ok := rfl`);
          - Bitwise integer inverse square-root brackets `p^{-m/2}` (`bs6_invsqrt_table_ok := rfl`);
          - In-Lean rational partial sums + rigorous remainder brackets at `S_int = 2^32`
            (outward-rounded to `S = 2^24` for the assembled Toeplitz lag boxes) for `ln 2`,
            `ln p`, Machin `pi = 16 atan(1/5) - 4 atan(1/239)`, `ln pi`, Euler-Mascheroni
            `gamma`, Gauss `psi(1/4 + a/2)`, Hurwitz `S_3(a), S_4(a)` Euler-Maclaurin brackets
            (with `S_4(0) + S_4(1) = pi^4 / 6` overlap `bs6_hur_pi4_ok := rfl`), geometric
            Laplace tables `Z[a][s]` (`y^4 <= 2/3`, `bs6_Zratio_h4_ok`, `bs6_Zratio_h3_ok`),
            executable primitive Dirichlet characters `chi_{-3}, chi_{-4}, chi_5`
            (`bs6_chi_*_valid := rfl`), and cubic cardinal B-spline weights with certified
            support closure (`bs6_support_h4n4_ok := rfl`, `bs6_support_h3n6_ok := rfl`:
            `100%` of prime powers in support satisfy `p^m <= 16`, `0` omitted primes!).
    (c) Self-Contained Universal Interval-Matrix Gram + Gershgorin Bridge
        (`bs6_interval_gram_bridge`, `bs6_interval_gram_bridge_cert`, `BS6Cert`).
    (d) End-to-End Pure-Lean Barner-Weil Assembly -> Strict Positive-Definiteness Theorems
        referring directly to `bs6_assemble_barner_weil_lo` and `bs6_assemble_barner_weil_hi`
        computed inside Lean 4 (zero Python lag matrix literals in the theorem statements!):
          - `bs6_chi4_in_lean_assembled_weil_pd`    (`4x4`, `h = 1/4`, `chi_{-4}`)
          - `bs6_chi3_in_lean_assembled_weil_pd`    (`4x4`, `h = 1/4`, `chi_{-3}`)
          - `bs6_chi5_in_lean_assembled_weil_pd`    (`4x4`, `h = 1/4`, `chi_5`)
          - `bs6_chi4_n6_in_lean_assembled_weil_pd` (`6x6`, `h = 1/3`, `chi_{-4}`)
          - `bs6_chi3_n6_in_lean_assembled_weil_pd` (`6x6`, `h = 1/3`, `chi_{-3}`)
          - `bs6_chi5_n6_in_lean_assembled_weil_pd` (`6x6`, `h = 1/3`, `chi_5`)

  Paper Inputs Recorded Explicitly (Not Claimed Formalised Here):
    - A. Weil (1952), Comm. Sem. Math. Univ. Lund, 252-265 (explicit formula).
    - K. Barner (1981), J. Reine Angew. Math. 323, 139-152 (digamma Laplace evaluation).
    - Euler-Maclaurin remainder sign rule for completely monotone summands.
    - C. F. Gauss (1813), quarter-integer digamma values `psi(1/4)`, `psi(3/4)`.
    - J. Machin (1706), `pi / 4 = 4 arctan(1/5) - arctan(1/239)`.

  Mandatory Scope Note: Fixed-width / bounded-support Weil or Dirichlet positivity says
  NOTHING about the zeros of `zeta(s)` or `L(s, chi)` over `Q`; no route to RH or GRH is claimed.
-/
import BigBangScratchVerify
import Frontier3LDLTCheckerVerify

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

namespace SiliconBigBang

-- ============================================================================
-- SECTION 1: AC toolkit on `BBin` / `BSignPair` and ordered-group moves
-- ============================================================================

theorem bs6_badd_left_comm (x y z : BBin) : badd x (badd y z) = badd y (badd x z) := by
  rw [← badd_assoc, badd_comm x y, badd_assoc]

theorem bs6_badd_zero_left (x : BBin) : badd BBin.zero x = x := rfl

macro "bs6_ac" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [bsign_equiv, bsign_add, bsign_neg, bsign_nonneg_of, badd_zero_right,
      bs6_badd_zero_left, badd_assoc, badd_comm, bs6_badd_left_comm] $[$loc]?)

theorem bs6_add_left_comm (x y z : BSignPair) :
    bsign_add x (bsign_add y z) = bsign_add y (bsign_add x z) := by
  rw [← bsign_add_assoc, bsign_add_comm x y, bsign_add_assoc]

theorem bs6_mul_left_comm (x y z : BSignPair) :
    bsign_mul x (bsign_mul y z) = bsign_mul y (bsign_mul x z) := by
  rw [← bsign_mul_assoc, bsign_mul_comm x y, bsign_mul_assoc]

def bs6_dbl (z : BSignPair) : BSignPair := bsign_add z z

def bs6_two : BSignPair := bsign_add bsign_one bsign_one

def bs6_four : BSignPair := bs6_dbl (bs6_dbl bsign_one)

macro "bs6_ring" : tactic =>
  `(tactic| simp only [bs6_dbl, bsign_mul_add_distrib, bsign_mul_add_right, bsign_mul_neg_left,
      bsign_mul_neg_right, bsign_neg_add, bsign_neg_invol, bsign_mul_zero_left, bsign_mul_zero_right,
      bsign_add_zero_left, bsign_add_zero_right, bsign_mul_one_left, bsign_mul_one_right,
      bsign_add_assoc, bsign_add_comm, bs6_add_left_comm, bsign_mul_assoc, bsign_mul_comm,
      bs6_mul_left_comm])

theorem bs6_two_mul (z : BSignPair) : bsign_mul bs6_two z = bs6_dbl z := by
  unfold bs6_two bs6_dbl
  rw [bsign_mul_add_right, bsign_mul_one_left]

theorem bs6_dbl_mono {a b : BSignPair} (h : bsign_le a b) : bsign_le (bs6_dbl a) (bs6_dbl b) :=
  bsign_le_add_mono _ _ _ _ h h

theorem bs6_dbl_congr {a b : BSignPair} (h : bsign_equiv a b) :
    bsign_equiv (bs6_dbl a) (bs6_dbl b) :=
  bsign_add_congr _ _ _ _ h h

theorem bs6_le_congr_eq {a a' b b' : BSignPair} (ha : a = a') (hb : b = b')
    (h : bsign_le a b) : bsign_le a' b' := by
  subst ha; subst hb; exact h

theorem bs6_equiv_congr_eq {a a' b b' : BSignPair} (ha : a = a') (hb : b = b')
    (h : bsign_equiv a b) : bsign_equiv a' b' := by
  subst ha; subst hb; exact h

theorem bs6_G1 (a b c : BSignPair) (h : bsign_le (bsign_add a (bsign_neg b)) c) :
    bsign_le a (bsign_add c b) := by
  rcases h with ⟨d, hd⟩
  refine ⟨d, ?_⟩
  bs6_ac at hd ⊢
  exact hd

-- `0 <= c + (-b)  ->  b <= c`
theorem bs6_G1z (b c : BSignPair) (h : bsign_le bsign_zero (bsign_add c (bsign_neg b))) :
    bsign_le b c := by
  rcases h with ⟨d, hd⟩
  refine ⟨d, ?_⟩
  unfold bsign_zero at hd
  bs6_ac at hd ⊢
  exact hd

-- `0 <= c + b  ->  -b <= c`
theorem bs6_G5 (b c : BSignPair) (h : bsign_le bsign_zero (bsign_add c b)) :
    bsign_le (bsign_neg b) c := by
  rcases h with ⟨d, hd⟩
  refine ⟨d, ?_⟩
  unfold bsign_zero at hd
  bs6_ac at hd ⊢
  exact hd

-- `a <= b + c  ->  -b <= (-a) + c`
theorem bs6_G3 (a b c : BSignPair) (h : bsign_le a (bsign_add b c)) :
    bsign_le (bsign_neg b) (bsign_add (bsign_neg a) c) := by
  rcases h with ⟨d, hd⟩
  refine ⟨d, ?_⟩
  bs6_ac at hd ⊢
  exact hd

theorem bs6_le_cancel_add_right (x y r : BSignPair)
    (h : bsign_le (bsign_add x r) (bsign_add y r)) : bsign_le x y := by
  rcases h with ⟨d, hd⟩
  refine ⟨d, ?_⟩
  bs6_ac at hd ⊢
  refine badd_cancel_right _ _ (badd r.pos r.neg) ?_
  simp only [badd_comm, bs6_badd_left_comm] at hd ⊢
  exact hd

-- 2*|x*y| <= x^2 + y^2 (as `2xy <= x^2+y^2` and `-(2xy) <= x^2+y^2`)
theorem bs6_dbl_xy_le (x y : BSignPair) :
    bsign_le (bs6_dbl (bsign_mul x y)) (bsign_add (bsign_mul x x) (bsign_mul y y)) := by
  have h := bsign_sq_nonneg (bsign_add x (bsign_neg y))
  have e : bsign_mul (bsign_add x (bsign_neg y)) (bsign_add x (bsign_neg y)) =
      bsign_add (bsign_add (bsign_mul x x) (bsign_mul y y)) (bsign_neg (bs6_dbl (bsign_mul x y))) := by
    bs6_ring
  rw [e] at h
  exact bs6_G1z _ _ h

theorem bs6_neg_dbl_xy_le (x y : BSignPair) :
    bsign_le (bsign_neg (bs6_dbl (bsign_mul x y))) (bsign_add (bsign_mul x x) (bsign_mul y y)) := by
  have h := bsign_sq_nonneg (bsign_add x y)
  have e : bsign_mul (bsign_add x y) (bsign_add x y) =
      bsign_add (bsign_add (bsign_mul x x) (bsign_mul y y)) (bs6_dbl (bsign_mul x y)) := by
    bs6_ring
  rw [e] at h
  exact bs6_G5 _ _ h

theorem bs6_two_abs_mul_le_sq_add_sq (x y : BSignPair) :
    bsign_le (bsign_mul bs6_two (bsign_mul x y)) (bsign_add (bsign_mul x x) (bsign_mul y y)) ∧
    bsign_le (bsign_neg (bsign_mul bs6_two (bsign_mul x y)))
             (bsign_add (bsign_mul x x) (bsign_mul y y)) := by
  rw [bs6_two_mul]
  exact ⟨bs6_dbl_xy_le x y, bs6_neg_dbl_xy_le x y⟩



-- ============================================================================
-- SECTION 2: Pair lemma  (m - e <= w <= m + e  =>  4 ab m <= 4 ab w + 2 e (a^2+b^2))
-- ============================================================================

theorem bs6_sign_cases (P : BSignPair) :
    (∃ u : BBin, bsign_equiv P (bsign_nonneg_of u)) ∨
    (∃ u : BBin, bsign_equiv P (bsign_neg (bsign_nonneg_of u))) := by
  rcases bsign_trichotomy P with h0 | ⟨p, hp⟩ | ⟨p, hn⟩
  · exact Or.inl ⟨BBin.zero, h0⟩
  · exact Or.inl ⟨BBin.pos p, hp⟩
  · exact Or.inr ⟨BBin.pos p, hn⟩

-- Key bound: `X <= Y + e`, `2U <= S`, `U = +u >= 0`, `e = +eps >= 0`
--   =>  4 U X <= 4 U Y + 2 e S.
theorem bs6_pair_K (u eps : BBin) (X Y S : BSignPair)
    (hx : bsign_le X (bsign_add Y (bsign_nonneg_of eps)))
    (hS : bsign_le (bs6_dbl (bsign_nonneg_of u)) S) :
    bsign_le (bs6_dbl (bs6_dbl (bsign_mul (bsign_nonneg_of u) X)))
      (bsign_add (bs6_dbl (bs6_dbl (bsign_mul (bsign_nonneg_of u) Y)))
                 (bs6_dbl (bsign_mul (bsign_nonneg_of eps) S))) := by
  have h1 := bsign_mul_nonneg_mono u X (bsign_add Y (bsign_nonneg_of eps)) hx
  have h1' := bs6_dbl_mono (bs6_dbl_mono h1)
  have h2 := bsign_mul_nonneg_mono eps _ _ hS
  have h2' := bs6_dbl_mono h2
  have h3 := bsign_le_add_mono _ _ _ _
    (bsign_le_refl (bs6_dbl (bs6_dbl (bsign_mul (bsign_nonneg_of u) Y)))) h2'
  have eq : bs6_dbl (bs6_dbl (bsign_mul (bsign_nonneg_of u) (bsign_add Y (bsign_nonneg_of eps)))) =
      bsign_add (bs6_dbl (bs6_dbl (bsign_mul (bsign_nonneg_of u) Y)))
                (bs6_dbl (bsign_mul (bsign_nonneg_of eps) (bs6_dbl (bsign_nonneg_of u)))) := by
    bs6_ring
  rw [eq] at h1'
  exact bsign_le_trans _ _ _ h1' h3

theorem bs6_pair_core (P m w : BSignPair) (eps : BBin) (S : BSignPair)
    (hS1 : bsign_le (bs6_dbl P) S) (hS2 : bsign_le (bs6_dbl (bsign_neg P)) S)
    (hlo : bsign_le (bsign_add m (bsign_neg (bsign_nonneg_of eps))) w)
    (hhi : bsign_le w (bsign_add m (bsign_nonneg_of eps))) :
    bsign_le (bs6_dbl (bs6_dbl (bsign_mul P m)))
      (bsign_add (bs6_dbl (bs6_dbl (bsign_mul P w)))
                 (bs6_dbl (bsign_mul (bsign_nonneg_of eps) S))) := by
  rcases bs6_sign_cases P with ⟨u, hPU⟩ | ⟨u, hPU⟩
  · -- `P ~ +u`
    have hS' : bsign_le (bs6_dbl (bsign_nonneg_of u)) S :=
      bsign_le_congr_both (bs6_dbl_congr hPU) (bsign_equiv_refl _) hS1
    have hmain := bs6_pair_K u eps m w S (bs6_G1 _ _ _ hlo) hS'
    refine bsign_le_congr_both ?_ ?_ hmain
    · exact bs6_dbl_congr (bs6_dbl_congr (bsign_equiv_symm _ _
        (bsign_mul_congr _ _ _ _ hPU (bsign_equiv_refl m))))
    · exact bsign_add_congr _ _ _ _
        (bs6_dbl_congr (bs6_dbl_congr (bsign_equiv_symm _ _
          (bsign_mul_congr _ _ _ _ hPU (bsign_equiv_refl w)))))
        (bsign_equiv_refl _)
  · -- `P ~ -u`
    have hnP : bsign_equiv (bsign_neg P) (bsign_nonneg_of u) := by
      have := bsign_equiv_neg_congr _ _ hPU
      rw [bsign_neg_invol] at this
      exact this
    have hS' : bsign_le (bs6_dbl (bsign_nonneg_of u)) S :=
      bsign_le_congr_both (bs6_dbl_congr hnP) (bsign_equiv_refl _) hS2
    have hmain := bs6_pair_K u eps w m S hhi hS'
    have hflip := bs6_G3 _ _ _ hmain
    refine bsign_le_congr_both ?_ ?_ hflip
    · -- `-(4 U m) ~ 4 (P m)`
      have h1 := bsign_mul_congr _ _ _ _ hPU (bsign_equiv_refl m)
      have h2 := bs6_dbl_congr (bs6_dbl_congr h1)
      have e : bs6_dbl (bs6_dbl (bsign_mul (bsign_neg (bsign_nonneg_of u)) m)) =
          bsign_neg (bs6_dbl (bs6_dbl (bsign_mul (bsign_nonneg_of u) m))) := by
        bs6_ring
      rw [e] at h2
      exact bsign_equiv_symm _ _ h2
    · have h1 := bsign_mul_congr _ _ _ _ hPU (bsign_equiv_refl w)
      have h2 := bs6_dbl_congr (bs6_dbl_congr h1)
      have e : bs6_dbl (bs6_dbl (bsign_mul (bsign_neg (bsign_nonneg_of u)) w)) =
          bsign_neg (bs6_dbl (bs6_dbl (bsign_mul (bsign_nonneg_of u) w))) := by
        bs6_ring
      rw [e] at h2
      exact bsign_add_congr _ _ _ _ (bsign_equiv_symm _ _ h2) (bsign_equiv_refl _)

theorem bs6_pair (a b m w : BSignPair) (eps : BBin)
    (hlo : bsign_le (bsign_add m (bsign_neg (bsign_nonneg_of eps))) w)
    (hhi : bsign_le w (bsign_add m (bsign_nonneg_of eps))) :
    bsign_le (bs6_dbl (bs6_dbl (bsign_mul (bsign_mul a b) m)))
      (bsign_add (bs6_dbl (bs6_dbl (bsign_mul (bsign_mul a b) w)))
                 (bs6_dbl (bsign_mul (bsign_nonneg_of eps)
                   (bsign_add (bsign_mul a a) (bsign_mul b b))))) := by
  have hS2 : bsign_le (bs6_dbl (bsign_neg (bsign_mul a b)))
      (bsign_add (bsign_mul a a) (bsign_mul b b)) := by
    have := bs6_neg_dbl_xy_le a b
    have e : bs6_dbl (bsign_neg (bsign_mul a b)) = bsign_neg (bs6_dbl (bsign_mul a b)) := by
      bs6_ring
    rw [e]; exact this
  exact bs6_pair_core _ m w eps _ (bs6_dbl_xy_le a b) hS2 hlo hhi


-- ============================================================================
-- SECTION 3: Copied Gram / diagonal / quadratic-form infrastructure (`bs6_*`)
-- ============================================================================

def bs6_vscale (s : BSignPair) : BVec → BVec
  | BVec.vnil       => BVec.vnil
  | BVec.vcons x xs => BVec.vcons (bsign_mul s x) (bs6_vscale s xs)

def bs6_vadd : BVec → BVec → BVec
  | BVec.vnil,       ys               => ys
  | xs,              BVec.vnil        => xs
  | BVec.vcons x xs, BVec.vcons y ys  => BVec.vcons (bsign_add x y) (bs6_vadd xs ys)

theorem bs6_dot_comm (u v : BVec) : bvec_dot u v = bvec_dot v u := by
  induction u generalizing v with
  | vnil => cases v <;> rfl
  | vcons x xs ih =>
    cases v with
    | vnil => rfl
    | vcons y ys => dsimp only [bvec_dot]; rw [bsign_mul_comm x y, ih ys]

theorem bs6_dot_scale_left (s : BSignPair) (u c : BVec) :
    bvec_dot (bs6_vscale s u) c = bsign_mul s (bvec_dot u c) := by
  induction u generalizing c with
  | vnil => dsimp only [bs6_vscale, bvec_dot]; rw [bsign_mul_zero_right]
  | vcons x xs ih =>
    cases c with
    | vnil => dsimp only [bs6_vscale, bvec_dot]; rw [bsign_mul_zero_right]
    | vcons z zs =>
      dsimp only [bs6_vscale, bvec_dot]
      rw [bsign_mul_assoc s x z, ih zs, ← bsign_mul_add_distrib]

theorem bs6_dot_add_left (u v c : BVec) :
    bvec_dot (bs6_vadd u v) c = bsign_add (bvec_dot u c) (bvec_dot v c) := by
  induction u generalizing v c with
  | vnil => dsimp only [bs6_vadd, bvec_dot]; rw [bsign_add_zero_left]
  | vcons x xs ih =>
    cases v with
    | vnil => dsimp only [bs6_vadd, bvec_dot]; rw [bsign_add_zero_right]
    | vcons y ys =>
      cases c with
      | vnil => dsimp only [bs6_vadd, bvec_dot]; rfl
      | vcons z zs =>
        dsimp only [bs6_vadd, bvec_dot]
        rw [bsign_mul_add_right, ih ys zs, bsign_add_four_swap]

def bs6_outer (w : BSignPair) : BVec → BVec → BMat
  | BVec.vnil,       _   => BMat.mnil
  | BVec.vcons x xs, psi => BMat.mcons (bs6_vscale (bsign_mul w x) psi) (bs6_outer w xs psi)

def bs6_madd : BMat → BMat → BMat
  | BMat.mnil,       B               => B
  | A,               BMat.mnil       => A
  | BMat.mcons r rs, BMat.mcons s ss => BMat.mcons (bs6_vadd r s) (bs6_madd rs ss)

-- `sum_i u_i (row_i . c)`
def bs6_quad_row : BMat → BVec → BVec → BSignPair
  | BMat.mnil,       _,               _ => bsign_zero
  | _,               BVec.vnil,       _ => bsign_zero
  | BMat.mcons r rs, BVec.vcons x xs, c =>
      bsign_add (bsign_mul x (bvec_dot r c)) (bs6_quad_row rs xs c)

def bs6_quad_eval (W : BMat) (c : BVec) : BSignPair := bs6_quad_row W c c

def bs6_gram : BVec → BMat → BMat
  | BVec.vnil,        _                  => BMat.mnil
  | _,                BMat.mnil          => BMat.mnil
  | BVec.vcons dk ds, BMat.mcons phi phs => bs6_madd (bs6_outer dk phi phi) (bs6_gram ds phs)

theorem bs6_quad_row_add (A B : BMat) (u c : BVec) :
    bs6_quad_row (bs6_madd A B) u c = bsign_add (bs6_quad_row A u c) (bs6_quad_row B u c) := by
  induction A generalizing B u with
  | mnil => dsimp only [bs6_madd, bs6_quad_row]; rw [bsign_add_zero_left]
  | mcons r rs ih =>
    cases B with
    | mnil => dsimp only [bs6_madd, bs6_quad_row]; rw [bsign_add_zero_right]
    | mcons s ss =>
      cases u with
      | vnil => dsimp only [bs6_madd, bs6_quad_row]; rfl
      | vcons x xs =>
        dsimp only [bs6_madd, bs6_quad_row]
        rw [bs6_dot_add_left, bsign_mul_add_distrib, ih ss xs, bsign_add_four_swap]

theorem bs6_quad_row_outer (w : BSignPair) (phi psi u c : BVec) :
    bs6_quad_row (bs6_outer w phi psi) u c =
    bsign_mul w (bsign_mul (bvec_dot u phi) (bvec_dot psi c)) := by
  induction phi generalizing u with
  | vnil =>
    dsimp only [bs6_outer, bs6_quad_row]
    have h0 : bvec_dot u BVec.vnil = bsign_zero := by cases u <;> rfl
    rw [h0, bsign_mul_zero_left, bsign_mul_zero_right]
  | vcons p ps ih =>
    cases u with
    | vnil =>
      dsimp only [bs6_outer, bs6_quad_row, bvec_dot]
      rw [bsign_mul_zero_left, bsign_mul_zero_right]
    | vcons x xs =>
      dsimp only [bs6_outer, bs6_quad_row, bvec_dot]
      rw [bs6_dot_scale_left, ih xs]
      rw [← bsign_mul_assoc x (bsign_mul w p) _, ← bsign_mul_assoc x w p, bsign_mul_comm x w,
          bsign_mul_assoc w x p, bsign_mul_assoc w (bsign_mul x p) (bvec_dot psi c)]
      rw [← bsign_mul_add_distrib, ← bsign_mul_add_right]

theorem bs6_gram_eq_sos (d : BVec) (rows : BMat) (c : BVec) :
    bs6_quad_row (bs6_gram d rows) c c = bldlt_sos_eval d rows c := by
  induction d generalizing rows with
  | vnil => rfl
  | vcons dk ds ih =>
    cases rows with
    | mnil => rfl
    | mcons phi phs =>
      dsimp only [bs6_gram, bldlt_sos_eval]
      rw [bs6_quad_row_add, bs6_quad_row_outer, bs6_dot_comm c phi, ih phs]

theorem bs6_gram_nonneg (d : BVec) (rows : BMat) (c : BVec) (hd : bvec_all_nonneg d) :
    bsign_le bsign_zero (bs6_quad_row (bs6_gram d rows) c c) := by
  rw [bs6_gram_eq_sos]
  exact bldlt_sos_nonneg_universal d rows c hd

-- diagonal matrix and its quadratic form `sum_k h_k c_k^2`
def bs6_dsq : BVec → BVec → BSignPair
  | BVec.vnil,        _               => bsign_zero
  | _,                BVec.vnil       => bsign_zero
  | BVec.vcons dk ds, BVec.vcons ck cs =>
      bsign_add (bsign_mul dk (bsign_mul ck ck)) (bs6_dsq ds cs)

def bs6_pzc : BMat → BMat
  | BMat.mnil       => BMat.mnil
  | BMat.mcons r rs => BMat.mcons (BVec.vcons bsign_zero r) (bs6_pzc rs)

def bs6_diag : BVec → BMat
  | BVec.vnil       => BMat.mnil
  | BVec.vcons d ds => BMat.mcons (BVec.vcons d BVec.vnil) (bs6_pzc (bs6_diag ds))

theorem bs6_quad_row_pzc (M : BMat) (xs : BVec) (ck : BSignPair) (cs : BVec) :
    bs6_quad_row (bs6_pzc M) xs (BVec.vcons ck cs) = bs6_quad_row M xs cs := by
  induction M generalizing xs with
  | mnil => rfl
  | mcons r rs ih =>
    cases xs with
    | vnil => rfl
    | vcons x xs =>
      dsimp only [bs6_pzc, bs6_quad_row, bvec_dot]
      rw [bsign_mul_zero_left, bsign_add_zero_left, ih xs]

theorem bs6_quad_diag_eq (d c : BVec) :
    bs6_quad_row (bs6_diag d) c c = bs6_dsq d c := by
  induction d generalizing c with
  | vnil => rfl
  | vcons dk ds ih =>
    cases c with
    | vnil => rfl
    | vcons ck cs =>
      dsimp only [bs6_diag, bs6_quad_row, bvec_dot, bs6_dsq]
      rw [bsign_add_zero_right, bs6_quad_row_pzc, ih cs, bsign_mul_comm ck (bsign_mul dk ck),
          bsign_mul_assoc dk ck ck]

def bs6_center (d : BVec) (rows : BMat) (h : BVec) : BMat :=
  bs6_madd (bs6_gram d rows) (bs6_diag h)

-- entrywise equivalence (structural, same shape)
-- NOTE: all four constructor pairs are listed explicitly (no `_` wildcard row), so Lean emits no `_sparseCasesOn`
-- auxiliary (which would pull `Nat.land` / `Nat.shiftRight` / `Nat.bitwise` into the .sat4 dependency closure).
def bs6_vequiv : BVec → BVec → Prop
  | BVec.vnil,       BVec.vnil       => True
  | BVec.vnil,       BVec.vcons _ _  => False
  | BVec.vcons _ _,  BVec.vnil       => False
  | BVec.vcons x xs, BVec.vcons y ys => bsign_equiv x y ∧ bs6_vequiv xs ys

def bs6_mequiv : BMat → BMat → Prop
  | BMat.mnil,       BMat.mnil       => True
  | BMat.mnil,       BMat.mcons _ _  => False
  | BMat.mcons _ _,  BMat.mnil       => False
  | BMat.mcons r rs, BMat.mcons s ss => bs6_vequiv r s ∧ bs6_mequiv rs ss

theorem bs6_dot_congr_left {r s : BVec} (c : BVec) (h : bs6_vequiv r s) :
    bsign_equiv (bvec_dot r c) (bvec_dot s c) := by
  induction r generalizing s c with
  | vnil => cases s with | vnil => exact bsign_equiv_refl _ | vcons _ _ => exact False.elim h
  | vcons x xs ih =>
    cases s with
    | vnil => exact False.elim h
    | vcons y ys =>
      cases c with
      | vnil => exact bsign_equiv_refl _
      | vcons z zs =>
        dsimp only [bvec_dot]
        exact bsign_add_congr _ _ _ _ (bsign_mul_congr _ _ _ _ h.1 (bsign_equiv_refl z)) (ih zs h.2)

theorem bs6_quad_row_congr {A B : BMat} (u c : BVec) (h : bs6_mequiv A B) :
    bsign_equiv (bs6_quad_row A u c) (bs6_quad_row B u c) := by
  induction A generalizing B u with
  | mnil => cases B with | mnil => exact bsign_equiv_refl _ | mcons _ _ => exact False.elim h
  | mcons r rs ih =>
    cases B with
    | mnil => exact False.elim h
    | mcons s ss =>
      cases u with
      | vnil => exact bsign_equiv_refl _
      | vcons x xs =>
        dsimp only [bs6_quad_row]
        exact bsign_add_congr _ _ _ _
          (bsign_mul_congr _ _ _ _ (bsign_equiv_refl x) (bs6_dot_congr_left c h.1))
          (ih xs h.2)


-- ============================================================================
-- SECTION 4: Row lemma, matrix lemma, residual = tau-weighted diagonal
-- ============================================================================

def bs6_vsum : BVec → BSignPair
  | BVec.vnil       => bsign_zero
  | BVec.vcons x xs => bsign_add x (bs6_vsum xs)

def bs6_rowsum : BMat → BVec
  | BMat.mnil       => BVec.vnil
  | BMat.mcons r rs => BVec.vcons (bs6_vsum r) (bs6_rowsum rs)

def bs6_colsum : BMat → BVec
  | BMat.mnil       => BVec.vnil
  | BMat.mcons r rs => bs6_vadd r (bs6_colsum rs)

-- `tau_i = (sum_j E_ij) + (sum_j E_ji)`: row sum plus column sum
def bs6_tau (E : BMat) : BVec := bs6_vadd (bs6_rowsum E) (bs6_colsum E)

def BS6VW : BVec → BVec → BVec → Prop
  | BVec.vnil,       BVec.vnil,       BVec.vnil       => True
  | BVec.vnil,       BVec.vnil,       BVec.vcons _ _  => False
  | BVec.vnil,       BVec.vcons _ _,  BVec.vnil       => False
  | BVec.vnil,       BVec.vcons _ _,  BVec.vcons _ _  => False
  | BVec.vcons _ _,  BVec.vnil,       BVec.vnil       => False
  | BVec.vcons _ _,  BVec.vnil,       BVec.vcons _ _  => False
  | BVec.vcons _ _,  BVec.vcons _ _,  BVec.vnil       => False
  | BVec.vcons w ws, BVec.vcons m ms, BVec.vcons e es =>
      ((∃ eps : BBin, e = bsign_nonneg_of eps) ∧
       bsign_le (bsign_add m (bsign_neg e)) w ∧ bsign_le w (bsign_add m e)) ∧ BS6VW ws ms es

def BS6MW (c : BVec) : BMat → BMat → BMat → Prop
  | BMat.mnil,       BMat.mnil,       BMat.mnil       => True
  | BMat.mnil,       BMat.mnil,       BMat.mcons _ _  => False
  | BMat.mnil,       BMat.mcons _ _,  BMat.mnil       => False
  | BMat.mnil,       BMat.mcons _ _,  BMat.mcons _ _  => False
  | BMat.mcons _ _,  BMat.mnil,       BMat.mnil       => False
  | BMat.mcons _ _,  BMat.mnil,       BMat.mcons _ _  => False
  | BMat.mcons _ _,  BMat.mcons _ _,  BMat.mnil       => False
  | BMat.mcons w ws, BMat.mcons m ms, BMat.mcons e es =>
      BS6VW w m e ∧ BSameVecLen e c ∧ BS6MW c ws ms es

inductive BS6Rows : BMat → BVec → Prop where
  | nil  : BS6Rows BMat.mnil BVec.vnil
  | cons {r : BVec} {rs : BMat} {x : BSignPair} {xs : BVec} :
      BS6Rows rs xs → BS6Rows (BMat.mcons r rs) (BVec.vcons x xs)

def bs6_vres (x : BSignPair) (e c : BVec) : BSignPair :=
  bsign_add (bsign_mul (bsign_mul x x) (bs6_vsum e)) (bs6_dsq e c)

def bs6_resid : BMat → BVec → BVec → BSignPair
  | BMat.mnil,       _,               _ => bsign_zero
  | _,               BVec.vnil,       _ => bsign_zero
  | BMat.mcons e es, BVec.vcons x xs, c => bsign_add (bs6_vres x e c) (bs6_resid es xs c)

theorem bs6_row (x : BSignPair) {e c : BVec} (hl : BSameVecLen e c) :
    ∀ {w m : BVec}, BS6VW w m e →
    bsign_le (bs6_dbl (bs6_dbl (bsign_mul x (bvec_dot m c))))
      (bsign_add (bs6_dbl (bs6_dbl (bsign_mul x (bvec_dot w c)))) (bs6_dbl (bs6_vres x e c))) := by
  induction hl with
  | nil =>
    intro w m h
    cases w with
    | vcons _ _ => cases m <;> exact False.elim h
    | vnil =>
      cases m with
      | vcons _ _ => exact False.elim h
      | vnil =>
        refine bs6_le_congr_eq ?_ ?_ (bsign_le_refl bsign_zero)
        · dsimp only [bvec_dot, bs6_dbl]; bs6_ring
        · dsimp only [bvec_dot, bs6_vres, bs6_vsum, bs6_dsq, bs6_dbl]; bs6_ring
  | @cons e0 c0 es cs hs ih =>
    intro w m h
    cases w with
    | vnil => cases m <;> exact False.elim h
    | vcons w0 ws =>
      cases m with
      | vnil => exact False.elim h
      | vcons m0 ms =>
        obtain ⟨⟨⟨eps, he⟩, hlo, hhi⟩, hrest⟩ := h
        subst he
        have hp := bs6_pair x c0 m0 w0 eps hlo hhi
        have hi := ih hrest
        have hsum := bsign_le_add_mono _ _ _ _ hp hi
        refine bs6_le_congr_eq ?_ ?_ hsum
        · dsimp only [bvec_dot]
          bs6_ring
        · dsimp only [bvec_dot, bs6_vres, bs6_vsum, bs6_dsq]
          bs6_ring

theorem bs6_mat (c : BVec) {u : BVec} {E : BMat} (hr : BS6Rows E u) :
    ∀ {W M : BMat}, BS6MW c W M E →
    bsign_le (bs6_dbl (bs6_dbl (bs6_quad_row M u c)))
      (bsign_add (bs6_dbl (bs6_dbl (bs6_quad_row W u c))) (bs6_dbl (bs6_resid E u c))) := by
  induction hr with
  | nil =>
    intro W M h
    cases W with
    | mcons _ _ => cases M <;> exact False.elim h
    | mnil =>
      cases M with
      | mcons _ _ => exact False.elim h
      | mnil =>
        refine bs6_le_congr_eq ?_ ?_ (bsign_le_refl bsign_zero)
        · dsimp only [bs6_quad_row, bs6_dbl]; bs6_ring
        · dsimp only [bs6_quad_row, bs6_resid, bs6_dbl]; bs6_ring
  | @cons e es x xs hs ih =>
    intro W M h
    cases W with
    | mnil => cases M <;> exact False.elim h
    | mcons w ws =>
      cases M with
      | mnil => exact False.elim h
      | mcons m ms =>
        obtain ⟨hv, hl, hrest⟩ := h
        have hrow := bs6_row x hl hv
        have hi := ih hrest
        have hsum := bsign_le_add_mono _ _ _ _ hrow hi
        refine bs6_le_congr_eq ?_ ?_ hsum
        · dsimp only [bs6_quad_row]
          bs6_ring
        · dsimp only [bs6_quad_row, bs6_resid]
          bs6_ring

theorem bs6_dsq_add_left (r s c : BVec) :
    bs6_dsq (bs6_vadd r s) c = bsign_add (bs6_dsq r c) (bs6_dsq s c) := by
  induction r generalizing s c with
  | vnil => dsimp only [bs6_vadd, bs6_dsq]; rw [bsign_add_zero_left]
  | vcons x xs ih =>
    cases s with
    | vnil => dsimp only [bs6_vadd, bs6_dsq]; rw [bsign_add_zero_right]
    | vcons y ys =>
      cases c with
      | vnil => dsimp only [bs6_vadd, bs6_dsq]; rfl
      | vcons z zs =>
        dsimp only [bs6_vadd, bs6_dsq]
        rw [ih ys zs]
        bs6_ring

theorem bs6_resid_eq (c : BVec) {u : BVec} {E : BMat} (hr : BS6Rows E u) :
    bs6_resid E u c = bsign_add (bs6_dsq (bs6_rowsum E) u) (bs6_dsq (bs6_colsum E) c) := by
  induction hr with
  | nil => rfl
  | @cons e es x xs hs ih =>
    dsimp only [bs6_resid, bs6_vres, bs6_rowsum, bs6_colsum, bs6_dsq]; rw [bs6_dsq_add_left, ih]
    bs6_ring

theorem bs6_resid_tau (c : BVec) {E : BMat} (hr : BS6Rows E c) :
    bs6_resid E c c = bs6_dsq (bs6_tau E) c := by
  rw [bs6_resid_eq c hr, bs6_tau, bs6_dsq_add_left]


-- ============================================================================
-- SECTION 5: Margin lemma, positivity of squares, final arithmetic
-- ============================================================================

def BS6Mar : BVec → BVec → BVec → Prop
  | BVec.vnil,       BVec.vnil,       BVec.vnil       => True
  | BVec.vcons h hs, BVec.vcons t ts, BVec.vcons m ms =>
      (bsign_equiv (bsign_add h h) (bsign_add (bsign_add t bs6_two) m) ∧
       ∃ u : BBin, m = bsign_nonneg_of u) ∧ BS6Mar hs ts ms
  | BVec.vnil, BVec.vnil, BVec.vcons _ _ => False
  | BVec.vnil, BVec.vcons _ _, BVec.vnil => False
  | BVec.vnil, BVec.vcons _ _, BVec.vcons _ _ => False
  | BVec.vcons _ _, BVec.vnil, BVec.vnil => False
  | BVec.vcons _ _, BVec.vnil, BVec.vcons _ _ => False
  | BVec.vcons _ _, BVec.vcons _ _, BVec.vnil => False

theorem bs6_mar_nonneg {h t m : BVec} (hm : BS6Mar h t m) : bvec_all_nonneg m := by
  induction h generalizing t m with
  | vnil =>
    cases t with
    | vcons _ _ => cases m <;> exact False.elim hm
    | vnil => cases m with | vcons _ _ => exact False.elim hm | vnil => exact trivial
  | vcons h0 hs ih =>
    cases t with
    | vnil => cases m <;> exact False.elim hm
    | vcons t0 ts =>
      cases m with
      | vnil => exact False.elim hm
      | vcons m0 ms =>
        obtain ⟨⟨_, u, hu⟩, hrest⟩ := hm
        subst hu
        exact ⟨⟨u, bsign_equiv_refl _⟩, ih hrest⟩

theorem bs6_margin (c : BVec) {h : BVec} (hl : BSameVecLen h c) :
    ∀ {t m : BVec}, BS6Mar h t m →
    bsign_equiv (bs6_dbl (bs6_dsq h c))
      (bsign_add (bsign_add (bs6_dsq t c) (bs6_dbl (bvec_dot c c))) (bs6_dsq m c)) := by
  induction hl with
  | nil =>
    intro t m hm
    cases t with
    | vcons _ _ => cases m <;> exact False.elim hm
    | vnil =>
      cases m with
      | vcons _ _ => exact False.elim hm
      | vnil => exact rfl
  | @cons h0 c0 hs cs hsub ih =>
    intro t m hm
    cases t with
    | vnil => cases m <;> exact False.elim hm
    | vcons t0 ts =>
      cases m with
      | vnil => exact False.elim hm
      | vcons m0 ms =>
        obtain ⟨⟨hm1, _⟩, hrest⟩ := hm
        have hi := ih hrest
        have e1 : bs6_dbl (bs6_dsq (BVec.vcons h0 hs) (BVec.vcons c0 cs)) =
            bsign_add (bsign_mul (bsign_add h0 h0) (bsign_mul c0 c0)) (bs6_dbl (bs6_dsq hs cs)) := by
          dsimp only [bs6_dsq]
          bs6_ring
        have h2 := bsign_add_congr _ _ _ _
          (bsign_mul_congr _ _ _ _ hm1 (bsign_equiv_refl (bsign_mul c0 c0))) hi
        have e2 : bsign_add (bsign_mul (bsign_add (bsign_add t0 bs6_two) m0) (bsign_mul c0 c0))
              (bsign_add (bsign_add (bs6_dsq ts cs) (bs6_dbl (bvec_dot cs cs))) (bs6_dsq ms cs)) =
            bsign_add (bsign_add (bs6_dsq (BVec.vcons t0 ts) (BVec.vcons c0 cs))
                (bs6_dbl (bvec_dot (BVec.vcons c0 cs) (BVec.vcons c0 cs))))
              (bs6_dsq (BVec.vcons m0 ms) (BVec.vcons c0 cs)) := by
          dsimp only [bs6_dsq, bvec_dot, bs6_two]
          bs6_ring
        exact bs6_equiv_congr_eq e1.symm e2 h2

theorem bs6_dsq_nonneg (d c : BVec) (hd : bvec_all_nonneg d) :
    bsign_le bsign_zero (bs6_dsq d c) := by
  induction d generalizing c with
  | vnil => exact bsign_le_refl bsign_zero
  | vcons dk ds ih =>
    cases c with
    | vnil => exact bsign_le_refl bsign_zero
    | vcons ck cs =>
      rcases hd with ⟨⟨u, hu⟩, hds⟩
      dsimp only [bs6_dsq]
      have hm := bsign_mul_nonneg_mono u bsign_zero (bsign_mul ck ck) (bsign_sq_nonneg ck)
      rw [bsign_mul_zero_right] at hm
      have hh := bsign_le_congr_both (bsign_equiv_refl _)
        (bsign_mul_congr _ _ _ _ (bsign_equiv_symm _ _ hu) (bsign_equiv_refl _)) hm
      have hs := bsign_le_add_mono _ _ _ _ hh (ih cs hds)
      rw [bsign_add_zero_right] at hs
      exact hs

theorem bs6_dot_self_nonneg (c : BVec) : bsign_le bsign_zero (bvec_dot c c) := by
  induction c with
  | vnil => exact bsign_le_refl bsign_zero
  | vcons x xs ih =>
    dsimp only [bvec_dot]
    have hs := bsign_le_add_mono _ _ _ _ (bsign_sq_nonneg x) ih
    rw [bsign_add_zero_left] at hs
    exact hs

theorem bs6_dot_self_pos (c : BVec) (hnz : ¬ bvec_all_zero c) :
    bsign_le bsign_one (bvec_dot c c) := by
  induction c with
  | vnil => exact absurd trivial hnz
  | vcons x xs ih =>
    dsimp only [bvec_dot]
    rcases bvec_zero_decidable xs with h0 | hnz'
    · have hx : ¬ bsign_equiv x bsign_zero := fun hx0 => hnz ⟨hx0, h0⟩
      rcases bsign_sq_pos_of_ne_zero x hx with ⟨q, hq⟩
      have hhead : bsign_le bsign_one (bsign_mul x x) :=
        bsign_le_congr_both (bsign_equiv_refl _) (bsign_equiv_symm _ _ hq) (bsign_pos_ge_one q)
      have hs := bsign_le_add_mono _ _ _ _ hhead (bs6_dot_self_nonneg xs)
      rw [bsign_add_zero_right] at hs
      exact hs
    · have ht := ih hnz'
      have hs := bsign_le_add_mono _ _ _ _ (bsign_sq_nonneg x) ht
      rw [bsign_add_zero_left] at hs
      exact hs

theorem bs6_not_le_zero (Q : BSignPair)
    (h : bsign_le (bs6_dbl (bs6_dbl bsign_one)) (bs6_dbl (bs6_dbl Q))) :
    ¬ bsign_le Q bsign_zero := by
  intro hq
  have h1 := bs6_dbl_mono (bs6_dbl_mono hq)
  have h2 := bsign_le_trans _ _ _ h h1
  exact bsign_pos_not_le_zero (BPos.x0 (BPos.x0 BPos.one)) h2

theorem bs6_cancel4 (Q : BSignPair)
    (h : bsign_le (bs6_dbl (bs6_dbl bsign_one)) (bs6_dbl (bs6_dbl Q))) :
    bsign_le bsign_one Q ∧ ¬ bsign_equiv Q bsign_zero := by
  have hnle := bs6_not_le_zero Q h
  rcases bsign_trichotomy Q with h0 | ⟨p, hp⟩ | ⟨p, hn⟩
  · exact absurd (bsign_le_congr_both (bsign_equiv_refl _) h0 (bsign_le_refl Q)) hnle
  · exact ⟨bsign_le_congr_both (bsign_equiv_refl _) (bsign_equiv_symm _ _ hp) (bsign_pos_ge_one p),
      fun hz => hnle (bsign_le_congr_both (bsign_equiv_refl _) hz (bsign_le_refl Q))⟩
  · exfalso
    have hle : bsign_le (bsign_neg (bsign_nonneg_of (BBin.pos p))) bsign_zero :=
      bsign_le_neg_antitone bsign_zero (bsign_nonneg_of (BBin.pos p))
        (bsign_zero_le_nonneg _)
    exact hnle (bsign_le_congr_both (bsign_equiv_symm _ _ hn) (bsign_equiv_refl _) hle)

theorem bs6_final_arith (QM QW QG Hs R C Ms : BSignPair)
    (h1 : bsign_le (bs6_dbl (bs6_dbl QM)) (bsign_add (bs6_dbl (bs6_dbl QW)) (bs6_dbl R)))
    (h2 : bsign_equiv QM (bsign_add QG Hs)) (h3 : bsign_le bsign_zero QG)
    (h4 : bsign_equiv (bs6_dbl Hs) (bsign_add (bsign_add R (bs6_dbl C)) Ms))
    (h5 : bsign_le bsign_zero Ms) (h6 : bsign_le bsign_one C) :
    bsign_le (bs6_dbl (bs6_dbl bsign_one)) (bs6_dbl (bs6_dbl QW)) := by
  -- a: 4 <= 4C
  have ha := bs6_dbl_mono (bs6_dbl_mono h6)
  -- b: 4C <= 4C + 2Ms
  have hb : bsign_le (bs6_dbl (bs6_dbl C)) (bsign_add (bs6_dbl (bs6_dbl C)) (bs6_dbl Ms)) := by
    have := bsign_le_add_mono _ _ _ _ (bsign_le_refl (bs6_dbl (bs6_dbl C))) (bs6_dbl_mono h5)
    exact bs6_le_congr_eq (by simp only [bs6_dbl, bsign_add_zero_right]) rfl this
  -- c: Hs <= QM
  have hc : bsign_le Hs (bsign_add QG Hs) := by
    have := bsign_le_add_mono _ _ _ _ h3 (bsign_le_refl Hs)
    rw [bsign_add_zero_left] at this
    exact this
  have hc' : bsign_le (bs6_dbl (bs6_dbl Hs)) (bs6_dbl (bs6_dbl QM)) :=
    bsign_le_congr_both (bsign_equiv_refl _)
      (bs6_dbl_congr (bs6_dbl_congr (bsign_equiv_symm _ _ h2)))
      (bs6_dbl_mono (bs6_dbl_mono hc))
  have hd : bsign_le (bs6_dbl (bs6_dbl Hs)) (bsign_add (bs6_dbl (bs6_dbl QW)) (bs6_dbl R)) :=
    bsign_le_trans _ _ _ hc' h1
  have hH : bsign_equiv (bs6_dbl (bs6_dbl Hs))
      (bsign_add (bsign_add (bs6_dbl (bs6_dbl C)) (bs6_dbl Ms)) (bs6_dbl R)) := by
    have := bs6_dbl_congr h4
    refine bs6_equiv_congr_eq rfl ?_ this
    bs6_ring
  have he := bsign_le_congr_both hH (bsign_equiv_refl _) hd
  have hcancel := bs6_le_cancel_add_right _ _ _ he
  exact bsign_le_trans _ _ _ ha (bsign_le_trans _ _ _ hb hcancel)


-- ============================================================================
-- SECTION 6: Core bridge theorem over structural predicates
-- ============================================================================

theorem bs6_bridge_core (W M E : BMat) (d h mu : BVec) (rows : BMat) (c : BVec)
    (hM : bs6_mequiv M (bs6_center d rows h)) (hd : bvec_all_nonneg d)
    (hmw : BS6MW c W M E) (hrows : BS6Rows E c)
    (hmar : BS6Mar h (bs6_tau E) mu) (hlen : BSameVecLen h c) (hnz : ¬ bvec_all_zero c) :
    bsign_le bsign_one (bs6_quad_eval W c) ∧ ¬ bsign_equiv (bs6_quad_eval W c) bsign_zero := by
  have h1 := bs6_mat c hrows hmw
  rw [bs6_resid_tau c hrows] at h1
  have h2 : bsign_equiv (bs6_quad_row M c c)
      (bsign_add (bs6_quad_row (bs6_gram d rows) c c) (bs6_dsq h c)) := by
    have := bs6_quad_row_congr c c hM
    unfold bs6_center at this
    rw [bs6_quad_row_add, bs6_quad_diag_eq] at this
    exact this
  have h3 := bs6_gram_nonneg d rows c hd
  have h4 := bs6_margin c hlen hmar
  have h5 := bs6_dsq_nonneg mu c (bs6_mar_nonneg hmar)
  have h6 := bs6_dot_self_pos c hnz
  have hfin := bs6_final_arith _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6
  exact bs6_cancel4 _ hfin

-- ============================================================================
-- SECTION 7: `rfl`-checkable certificate checkers (BBit-valued) and soundness
-- ============================================================================

theorem bs6_band_sound (a b : BBit) (h : band a b = BBit.b1) : a = BBit.b1 ∧ b = BBit.b1 := by
  cases a with
  | b0 => exact absurd h (fun h' => by cases h')
  | b1 => exact ⟨rfl, h⟩

def bs6_bpos_eq : BPos → BPos → BBit
  | BPos.one,  BPos.one  => BBit.b1
  | BPos.one,  BPos.x0 _ => BBit.b0
  | BPos.one,  BPos.x1 _ => BBit.b0
  | BPos.x0 _, BPos.one  => BBit.b0
  | BPos.x0 p, BPos.x0 q => bs6_bpos_eq p q
  | BPos.x0 _, BPos.x1 _ => BBit.b0
  | BPos.x1 _, BPos.one  => BBit.b0
  | BPos.x1 _, BPos.x0 _ => BBit.b0
  | BPos.x1 p, BPos.x1 q => bs6_bpos_eq p q

theorem bs6_bpos_eq_sound (p : BPos) : ∀ {q : BPos}, bs6_bpos_eq p q = BBit.b1 → p = q := by
  induction p with
  | one =>
    intro q h
    cases q with
    | one => rfl
    | x0 _ => cases h
    | x1 _ => cases h
  | x0 p ih =>
    intro q h
    cases q with
    | one => cases h
    | x0 q => exact congrArg BPos.x0 (ih h)
    | x1 _ => cases h
  | x1 p ih =>
    intro q h
    cases q with
    | one => cases h
    | x0 _ => cases h
    | x1 q => exact congrArg BPos.x1 (ih h)

def bs6_bbin_eq : BBin → BBin → BBit
  | BBin.zero,  BBin.zero  => BBit.b1
  | BBin.zero,  BBin.pos _ => BBit.b0
  | BBin.pos _, BBin.zero  => BBit.b0
  | BBin.pos p, BBin.pos q => bs6_bpos_eq p q

theorem bs6_bbin_eq_sound {a b : BBin} (h : bs6_bbin_eq a b = BBit.b1) : a = b := by
  cases a with
  | zero =>
    cases b with
    | zero => rfl
    | pos _ => cases h
  | pos p =>
    cases b with
    | zero => cases h
    | pos q => exact congrArg BBin.pos (bs6_bpos_eq_sound p h)

def bs6_equiv_chk (x y : BSignPair) : BBit :=
  bs6_bbin_eq (badd x.pos y.neg) (badd y.pos x.neg)

theorem bs6_equiv_chk_sound {x y : BSignPair} (h : bs6_equiv_chk x y = BBit.b1) :
    bsign_equiv x y := bs6_bbin_eq_sound h

def bs6_nn_chk (x : BSignPair) : BBit :=
  match x.neg with
  | BBin.zero  => BBit.b1
  | BBin.pos _ => BBit.b0

theorem bs6_nn_chk_sound {x : BSignPair} (h : bs6_nn_chk x = BBit.b1) :
    ∃ u : BBin, x = bsign_nonneg_of u := by
  cases x with
  | mk p n =>
    cases n with
    | zero => exact ⟨p, rfl⟩
    | pos _ => cases h

def bs6_vequiv_chk : BVec → BVec → BBit
  | BVec.vnil,       BVec.vnil       => BBit.b1
  | BVec.vcons x xs, BVec.vcons y ys => band (bs6_equiv_chk x y) (bs6_vequiv_chk xs ys)
  | BVec.vnil, BVec.vcons _ _ => BBit.b0
  | BVec.vcons _ _, BVec.vnil => BBit.b0

theorem bs6_vequiv_sound : ∀ {r s : BVec}, bs6_vequiv_chk r s = BBit.b1 → bs6_vequiv r s := by
  intro r
  induction r with
  | vnil =>
    intro s h
    cases s with
    | vnil => exact trivial
    | vcons _ _ => cases h
  | vcons x xs ih =>
    intro s h
    cases s with
    | vnil => cases h
    | vcons y ys =>
      obtain ⟨h1, h2⟩ := bs6_band_sound _ _ h
      exact ⟨bs6_equiv_chk_sound h1, ih h2⟩

def bs6_mequiv_chk : BMat → BMat → BBit
  | BMat.mnil,       BMat.mnil       => BBit.b1
  | BMat.mcons r rs, BMat.mcons s ss => band (bs6_vequiv_chk r s) (bs6_mequiv_chk rs ss)
  | BMat.mnil, BMat.mcons _ _ => BBit.b0
  | BMat.mcons _ _, BMat.mnil => BBit.b0

theorem bs6_mequiv_sound : ∀ {A B : BMat}, bs6_mequiv_chk A B = BBit.b1 → bs6_mequiv A B := by
  intro A
  induction A with
  | mnil =>
    intro B h
    cases B with
    | mnil => exact trivial
    | mcons _ _ => cases h
  | mcons r rs ih =>
    intro B h
    cases B with
    | mnil => cases h
    | mcons s ss =>
      obtain ⟨h1, h2⟩ := bs6_band_sound _ _ h
      exact ⟨bs6_vequiv_sound h1, ih h2⟩

def bs6_vnn_chk : BVec → BBit
  | BVec.vnil       => BBit.b1
  | BVec.vcons x xs => band (bs6_nn_chk x) (bs6_vnn_chk xs)

theorem bs6_vnn_sound : ∀ {d : BVec}, bs6_vnn_chk d = BBit.b1 → bvec_all_nonneg d := by
  intro d
  induction d with
  | vnil => intro _; exact trivial
  | vcons x xs ih =>
    intro h
    obtain ⟨h1, h2⟩ := bs6_band_sound _ _ h
    obtain ⟨u, hu⟩ := bs6_nn_chk_sound h1
    subst hu
    exact ⟨⟨u, bsign_equiv_refl _⟩, ih h2⟩

def bs6_vlen_chk : BVec → BVec → BBit
  | BVec.vnil,       BVec.vnil       => BBit.b1
  | BVec.vcons _ xs, BVec.vcons _ ys => bs6_vlen_chk xs ys
  | BVec.vnil, BVec.vcons _ _ => BBit.b0
  | BVec.vcons _ _, BVec.vnil => BBit.b0

theorem bs6_vlen_sound : ∀ {a b : BVec}, bs6_vlen_chk a b = BBit.b1 → BSameVecLen a b := by
  intro a
  induction a with
  | vnil =>
    intro b h
    cases b with
    | vnil => exact BSameVecLen.nil
    | vcons _ _ => cases h
  | vcons x xs ih =>
    intro b h
    cases b with
    | vnil => cases h
    | vcons y ys => exact BSameVecLen.cons (ih h)

theorem bs6_len_trans {a b c : BVec} (h1 : BSameVecLen a b) (h2 : BSameVecLen b c) :
    BSameVecLen a c := by
  induction h1 generalizing c with
  | nil => cases h2; exact BSameVecLen.nil
  | cons _ ih =>
    cases h2 with
    | cons h2' => exact BSameVecLen.cons (ih h2')

def bs6_lens_chk (n : BVec) : BMat → BBit
  | BMat.mnil       => BBit.b1
  | BMat.mcons r rs => band (bs6_vlen_chk r n) (bs6_lens_chk n rs)

def bs6_rows_chk : BMat → BVec → BBit
  | BMat.mnil,       BVec.vnil       => BBit.b1
  | BMat.mcons _ rs, BVec.vcons _ xs => bs6_rows_chk rs xs
  | BMat.mnil, BVec.vcons _ _ => BBit.b0
  | BMat.mcons _ _, BVec.vnil => BBit.b0

theorem bs6_rows_sound : ∀ {E : BMat} {v : BVec}, bs6_rows_chk E v = BBit.b1 → BS6Rows E v := by
  intro E
  induction E with
  | mnil =>
    intro v h
    cases v with
    | vnil => exact BS6Rows.nil
    | vcons _ _ => cases h
  | mcons r rs ih =>
    intro v h
    cases v with
    | vnil => cases h
    | vcons x xs => exact BS6Rows.cons (ih h)

theorem bs6_rows_trans {E : BMat} {a b : BVec} (h1 : BS6Rows E a) (h2 : BSameVecLen a b) :
    BS6Rows E b := by
  induction h1 generalizing b with
  | nil => cases h2; exact BS6Rows.nil
  | cons _ ih =>
    cases h2 with
    | cons h2' => exact BS6Rows.cons (ih h2')

-- `E` is `|h| x |h|`
def bs6_shape_chk (h : BVec) (E : BMat) : BBit :=
  band (bs6_rows_chk E h) (bs6_lens_chk h E)

def bs6_mar_chk : BVec → BVec → BVec → BBit
  | BVec.vnil,       BVec.vnil,       BVec.vnil       => BBit.b1
  | BVec.vcons h hs, BVec.vcons t ts, BVec.vcons m ms =>
      band (bs6_equiv_chk (bsign_add h h) (bsign_add (bsign_add t bs6_two) m))
        (band (bs6_nn_chk m) (bs6_mar_chk hs ts ms))
  | BVec.vnil, BVec.vnil, BVec.vcons _ _ => BBit.b0
  | BVec.vnil, BVec.vcons _ _, BVec.vnil => BBit.b0
  | BVec.vnil, BVec.vcons _ _, BVec.vcons _ _ => BBit.b0
  | BVec.vcons _ _, BVec.vnil, BVec.vnil => BBit.b0
  | BVec.vcons _ _, BVec.vnil, BVec.vcons _ _ => BBit.b0
  | BVec.vcons _ _, BVec.vcons _ _, BVec.vnil => BBit.b0

theorem bs6_mar_sound : ∀ {h t m : BVec}, bs6_mar_chk h t m = BBit.b1 → BS6Mar h t m := by
  intro h
  induction h with
  | vnil =>
    intro t m hc
    cases t with
    | vcons _ _ => cases m <;> cases hc
    | vnil =>
      cases m with
      | vcons _ _ => cases hc
      | vnil => exact trivial
  | vcons h0 hs ih =>
    intro t m hc
    cases t with
    | vnil => cases m <;> cases hc
    | vcons t0 ts =>
      cases m with
      | vnil => cases hc
      | vcons m0 ms =>
        obtain ⟨c1, c2⟩ := bs6_band_sound _ _ hc
        obtain ⟨c3, c4⟩ := bs6_band_sound _ _ c2
        exact ⟨⟨bs6_equiv_chk_sound c1, bs6_nn_chk_sound c3⟩, ih c4⟩

-- interval box with slack witnesses
def bs6_box_row_chk : BVec → BVec → BVec → BVec → BVec → BVec → BBit
  | BVec.vnil, BVec.vnil, BVec.vnil, BVec.vnil, BVec.vnil, BVec.vnil => BBit.b1
  | BVec.vcons lo los, BVec.vcons hi his, BVec.vcons m ms, BVec.vcons e es,
    BVec.vcons sl sls, BVec.vcons sh shs =>
      band (bs6_equiv_chk (bsign_add (bsign_add m (bsign_neg e)) sl) lo)
        (band (bs6_equiv_chk (bsign_add hi sh) (bsign_add m e))
          (band (bs6_nn_chk e)
            (band (bs6_nn_chk sl)
              (band (bs6_nn_chk sh) (bs6_box_row_chk los his ms es sls shs)))))
  | BVec.vnil, BVec.vnil, BVec.vnil, BVec.vnil, BVec.vnil, BVec.vcons _ _ => BBit.b0
  | BVec.vnil, BVec.vnil, BVec.vnil, BVec.vnil, BVec.vcons _ _, BVec.vnil => BBit.b0
  | BVec.vnil, BVec.vnil, BVec.vnil, BVec.vnil, BVec.vcons _ _, BVec.vcons _ _ => BBit.b0
  | BVec.vnil, BVec.vnil, BVec.vnil, BVec.vcons _ _, BVec.vnil, BVec.vnil => BBit.b0
  | BVec.vnil, BVec.vnil, BVec.vnil, BVec.vcons _ _, BVec.vnil, BVec.vcons _ _ => BBit.b0
  | BVec.vnil, BVec.vnil, BVec.vnil, BVec.vcons _ _, BVec.vcons _ _, BVec.vnil => BBit.b0
  | BVec.vnil, BVec.vnil, BVec.vnil, BVec.vcons _ _, BVec.vcons _ _, BVec.vcons _ _ => BBit.b0
  | BVec.vnil, BVec.vnil, BVec.vcons _ _, BVec.vnil, BVec.vnil, BVec.vnil => BBit.b0
  | BVec.vnil, BVec.vnil, BVec.vcons _ _, BVec.vnil, BVec.vnil, BVec.vcons _ _ => BBit.b0
  | BVec.vnil, BVec.vnil, BVec.vcons _ _, BVec.vnil, BVec.vcons _ _, BVec.vnil => BBit.b0
  | BVec.vnil, BVec.vnil, BVec.vcons _ _, BVec.vnil, BVec.vcons _ _, BVec.vcons _ _ => BBit.b0
  | BVec.vnil, BVec.vnil, BVec.vcons _ _, BVec.vcons _ _, BVec.vnil, BVec.vnil => BBit.b0
  | BVec.vnil, BVec.vnil, BVec.vcons _ _, BVec.vcons _ _, BVec.vnil, BVec.vcons _ _ => BBit.b0
  | BVec.vnil, BVec.vnil, BVec.vcons _ _, BVec.vcons _ _, BVec.vcons _ _, BVec.vnil => BBit.b0
  | BVec.vnil, BVec.vnil, BVec.vcons _ _, BVec.vcons _ _, BVec.vcons _ _, BVec.vcons _ _ => BBit.b0
  | BVec.vnil, BVec.vcons _ _, BVec.vnil, BVec.vnil, BVec.vnil, BVec.vnil => BBit.b0
  | BVec.vnil, BVec.vcons _ _, BVec.vnil, BVec.vnil, BVec.vnil, BVec.vcons _ _ => BBit.b0
  | BVec.vnil, BVec.vcons _ _, BVec.vnil, BVec.vnil, BVec.vcons _ _, BVec.vnil => BBit.b0
  | BVec.vnil, BVec.vcons _ _, BVec.vnil, BVec.vnil, BVec.vcons _ _, BVec.vcons _ _ => BBit.b0
  | BVec.vnil, BVec.vcons _ _, BVec.vnil, BVec.vcons _ _, BVec.vnil, BVec.vnil => BBit.b0
  | BVec.vnil, BVec.vcons _ _, BVec.vnil, BVec.vcons _ _, BVec.vnil, BVec.vcons _ _ => BBit.b0
  | BVec.vnil, BVec.vcons _ _, BVec.vnil, BVec.vcons _ _, BVec.vcons _ _, BVec.vnil => BBit.b0
  | BVec.vnil, BVec.vcons _ _, BVec.vnil, BVec.vcons _ _, BVec.vcons _ _, BVec.vcons _ _ => BBit.b0
  | BVec.vnil, BVec.vcons _ _, BVec.vcons _ _, BVec.vnil, BVec.vnil, BVec.vnil => BBit.b0
  | BVec.vnil, BVec.vcons _ _, BVec.vcons _ _, BVec.vnil, BVec.vnil, BVec.vcons _ _ => BBit.b0
  | BVec.vnil, BVec.vcons _ _, BVec.vcons _ _, BVec.vnil, BVec.vcons _ _, BVec.vnil => BBit.b0
  | BVec.vnil, BVec.vcons _ _, BVec.vcons _ _, BVec.vnil, BVec.vcons _ _, BVec.vcons _ _ => BBit.b0
  | BVec.vnil, BVec.vcons _ _, BVec.vcons _ _, BVec.vcons _ _, BVec.vnil, BVec.vnil => BBit.b0
  | BVec.vnil, BVec.vcons _ _, BVec.vcons _ _, BVec.vcons _ _, BVec.vnil, BVec.vcons _ _ => BBit.b0
  | BVec.vnil, BVec.vcons _ _, BVec.vcons _ _, BVec.vcons _ _, BVec.vcons _ _, BVec.vnil => BBit.b0
  | BVec.vnil, BVec.vcons _ _, BVec.vcons _ _, BVec.vcons _ _, BVec.vcons _ _, BVec.vcons _ _ => BBit.b0
  | BVec.vcons _ _, BVec.vnil, BVec.vnil, BVec.vnil, BVec.vnil, BVec.vnil => BBit.b0
  | BVec.vcons _ _, BVec.vnil, BVec.vnil, BVec.vnil, BVec.vnil, BVec.vcons _ _ => BBit.b0
  | BVec.vcons _ _, BVec.vnil, BVec.vnil, BVec.vnil, BVec.vcons _ _, BVec.vnil => BBit.b0
  | BVec.vcons _ _, BVec.vnil, BVec.vnil, BVec.vnil, BVec.vcons _ _, BVec.vcons _ _ => BBit.b0
  | BVec.vcons _ _, BVec.vnil, BVec.vnil, BVec.vcons _ _, BVec.vnil, BVec.vnil => BBit.b0
  | BVec.vcons _ _, BVec.vnil, BVec.vnil, BVec.vcons _ _, BVec.vnil, BVec.vcons _ _ => BBit.b0
  | BVec.vcons _ _, BVec.vnil, BVec.vnil, BVec.vcons _ _, BVec.vcons _ _, BVec.vnil => BBit.b0
  | BVec.vcons _ _, BVec.vnil, BVec.vnil, BVec.vcons _ _, BVec.vcons _ _, BVec.vcons _ _ => BBit.b0
  | BVec.vcons _ _, BVec.vnil, BVec.vcons _ _, BVec.vnil, BVec.vnil, BVec.vnil => BBit.b0
  | BVec.vcons _ _, BVec.vnil, BVec.vcons _ _, BVec.vnil, BVec.vnil, BVec.vcons _ _ => BBit.b0
  | BVec.vcons _ _, BVec.vnil, BVec.vcons _ _, BVec.vnil, BVec.vcons _ _, BVec.vnil => BBit.b0
  | BVec.vcons _ _, BVec.vnil, BVec.vcons _ _, BVec.vnil, BVec.vcons _ _, BVec.vcons _ _ => BBit.b0
  | BVec.vcons _ _, BVec.vnil, BVec.vcons _ _, BVec.vcons _ _, BVec.vnil, BVec.vnil => BBit.b0
  | BVec.vcons _ _, BVec.vnil, BVec.vcons _ _, BVec.vcons _ _, BVec.vnil, BVec.vcons _ _ => BBit.b0
  | BVec.vcons _ _, BVec.vnil, BVec.vcons _ _, BVec.vcons _ _, BVec.vcons _ _, BVec.vnil => BBit.b0
  | BVec.vcons _ _, BVec.vnil, BVec.vcons _ _, BVec.vcons _ _, BVec.vcons _ _, BVec.vcons _ _ => BBit.b0
  | BVec.vcons _ _, BVec.vcons _ _, BVec.vnil, BVec.vnil, BVec.vnil, BVec.vnil => BBit.b0
  | BVec.vcons _ _, BVec.vcons _ _, BVec.vnil, BVec.vnil, BVec.vnil, BVec.vcons _ _ => BBit.b0
  | BVec.vcons _ _, BVec.vcons _ _, BVec.vnil, BVec.vnil, BVec.vcons _ _, BVec.vnil => BBit.b0
  | BVec.vcons _ _, BVec.vcons _ _, BVec.vnil, BVec.vnil, BVec.vcons _ _, BVec.vcons _ _ => BBit.b0
  | BVec.vcons _ _, BVec.vcons _ _, BVec.vnil, BVec.vcons _ _, BVec.vnil, BVec.vnil => BBit.b0
  | BVec.vcons _ _, BVec.vcons _ _, BVec.vnil, BVec.vcons _ _, BVec.vnil, BVec.vcons _ _ => BBit.b0
  | BVec.vcons _ _, BVec.vcons _ _, BVec.vnil, BVec.vcons _ _, BVec.vcons _ _, BVec.vnil => BBit.b0
  | BVec.vcons _ _, BVec.vcons _ _, BVec.vnil, BVec.vcons _ _, BVec.vcons _ _, BVec.vcons _ _ => BBit.b0
  | BVec.vcons _ _, BVec.vcons _ _, BVec.vcons _ _, BVec.vnil, BVec.vnil, BVec.vnil => BBit.b0
  | BVec.vcons _ _, BVec.vcons _ _, BVec.vcons _ _, BVec.vnil, BVec.vnil, BVec.vcons _ _ => BBit.b0
  | BVec.vcons _ _, BVec.vcons _ _, BVec.vcons _ _, BVec.vnil, BVec.vcons _ _, BVec.vnil => BBit.b0
  | BVec.vcons _ _, BVec.vcons _ _, BVec.vcons _ _, BVec.vnil, BVec.vcons _ _, BVec.vcons _ _ => BBit.b0
  | BVec.vcons _ _, BVec.vcons _ _, BVec.vcons _ _, BVec.vcons _ _, BVec.vnil, BVec.vnil => BBit.b0
  | BVec.vcons _ _, BVec.vcons _ _, BVec.vcons _ _, BVec.vcons _ _, BVec.vnil, BVec.vcons _ _ => BBit.b0
  | BVec.vcons _ _, BVec.vcons _ _, BVec.vcons _ _, BVec.vcons _ _, BVec.vcons _ _, BVec.vnil => BBit.b0

def BS6InBoxV : BVec → BVec → BVec → Prop
  | BVec.vnil,       BVec.vnil,       BVec.vnil       => True
  | BVec.vcons lo los, BVec.vcons hi his, BVec.vcons w ws =>
      (bsign_le lo w ∧ bsign_le w hi) ∧ BS6InBoxV los his ws
  | BVec.vnil, BVec.vnil, BVec.vcons _ _ => False
  | BVec.vnil, BVec.vcons _ _, BVec.vnil => False
  | BVec.vnil, BVec.vcons _ _, BVec.vcons _ _ => False
  | BVec.vcons _ _, BVec.vnil, BVec.vnil => False
  | BVec.vcons _ _, BVec.vnil, BVec.vcons _ _ => False
  | BVec.vcons _ _, BVec.vcons _ _, BVec.vnil => False

theorem bs6_box_row_sound (lo : BVec) : ∀ {hi m e sl sh w : BVec},
    bs6_box_row_chk lo hi m e sl sh = BBit.b1 → BS6InBoxV lo hi w → BS6VW w m e := by
  induction lo with
  | vnil =>
    intro hi m e sl sh w hchk hin
    cases hi <;> cases m <;> cases e <;> cases sl <;> cases sh <;> cases w <;>
      first | exact trivial | exact False.elim hin | exact absurd hchk (fun h => by cases h)
  | vcons l ls ih =>
    intro hi m e sl sh w hchk hin
    rcases hi with _ | ⟨hi0, his⟩ <;> rcases m with _ | ⟨m0, ms⟩ <;>
    rcases e with _ | ⟨e0, es⟩ <;> rcases sl with _ | ⟨sl0, sls⟩ <;>
    rcases sh with _ | ⟨sh0, shs⟩ <;> rcases w with _ | ⟨w0, ws⟩ <;>
    first | exact False.elim hin | exact absurd hchk (fun h => by cases h) | skip
    obtain ⟨c1, c2⟩ := bs6_band_sound _ _ hchk
    obtain ⟨c3, c4⟩ := bs6_band_sound _ _ c2
    obtain ⟨c5, c6⟩ := bs6_band_sound _ _ c4
    obtain ⟨c7, c8⟩ := bs6_band_sound _ _ c6
    obtain ⟨c9, c10⟩ := bs6_band_sound _ _ c8
    obtain ⟨eps, he⟩ := bs6_nn_chk_sound c5
    obtain ⟨sg, hsl⟩ := bs6_nn_chk_sound c7
    obtain ⟨tg, hsh⟩ := bs6_nn_chk_sound c9
    have h1 := bs6_equiv_chk_sound c1
    have h3 := bs6_equiv_chk_sound c3
    subst hsl
    subst hsh
    subst he
    obtain ⟨⟨hlw, hwh⟩, hin'⟩ := hin
    refine ⟨⟨⟨eps, rfl⟩, ?_, ?_⟩, ih c10 hin'⟩
    · exact bsign_le_trans _ _ _ ⟨sg, h1⟩ hlw
    · exact bsign_le_trans _ _ _ hwh ⟨tg, h3⟩

def bs6_box_chk : BMat → BMat → BMat → BMat → BMat → BMat → BBit
  | BMat.mnil, BMat.mnil, BMat.mnil, BMat.mnil, BMat.mnil, BMat.mnil => BBit.b1
  | BMat.mcons lo los, BMat.mcons hi his, BMat.mcons m ms, BMat.mcons e es,
    BMat.mcons sl sls, BMat.mcons sh shs =>
      band (bs6_box_row_chk lo hi m e sl sh) (bs6_box_chk los his ms es sls shs)
  | BMat.mnil, BMat.mnil, BMat.mnil, BMat.mnil, BMat.mnil, BMat.mcons _ _ => BBit.b0
  | BMat.mnil, BMat.mnil, BMat.mnil, BMat.mnil, BMat.mcons _ _, BMat.mnil => BBit.b0
  | BMat.mnil, BMat.mnil, BMat.mnil, BMat.mnil, BMat.mcons _ _, BMat.mcons _ _ => BBit.b0
  | BMat.mnil, BMat.mnil, BMat.mnil, BMat.mcons _ _, BMat.mnil, BMat.mnil => BBit.b0
  | BMat.mnil, BMat.mnil, BMat.mnil, BMat.mcons _ _, BMat.mnil, BMat.mcons _ _ => BBit.b0
  | BMat.mnil, BMat.mnil, BMat.mnil, BMat.mcons _ _, BMat.mcons _ _, BMat.mnil => BBit.b0
  | BMat.mnil, BMat.mnil, BMat.mnil, BMat.mcons _ _, BMat.mcons _ _, BMat.mcons _ _ => BBit.b0
  | BMat.mnil, BMat.mnil, BMat.mcons _ _, BMat.mnil, BMat.mnil, BMat.mnil => BBit.b0
  | BMat.mnil, BMat.mnil, BMat.mcons _ _, BMat.mnil, BMat.mnil, BMat.mcons _ _ => BBit.b0
  | BMat.mnil, BMat.mnil, BMat.mcons _ _, BMat.mnil, BMat.mcons _ _, BMat.mnil => BBit.b0
  | BMat.mnil, BMat.mnil, BMat.mcons _ _, BMat.mnil, BMat.mcons _ _, BMat.mcons _ _ => BBit.b0
  | BMat.mnil, BMat.mnil, BMat.mcons _ _, BMat.mcons _ _, BMat.mnil, BMat.mnil => BBit.b0
  | BMat.mnil, BMat.mnil, BMat.mcons _ _, BMat.mcons _ _, BMat.mnil, BMat.mcons _ _ => BBit.b0
  | BMat.mnil, BMat.mnil, BMat.mcons _ _, BMat.mcons _ _, BMat.mcons _ _, BMat.mnil => BBit.b0
  | BMat.mnil, BMat.mnil, BMat.mcons _ _, BMat.mcons _ _, BMat.mcons _ _, BMat.mcons _ _ => BBit.b0
  | BMat.mnil, BMat.mcons _ _, BMat.mnil, BMat.mnil, BMat.mnil, BMat.mnil => BBit.b0
  | BMat.mnil, BMat.mcons _ _, BMat.mnil, BMat.mnil, BMat.mnil, BMat.mcons _ _ => BBit.b0
  | BMat.mnil, BMat.mcons _ _, BMat.mnil, BMat.mnil, BMat.mcons _ _, BMat.mnil => BBit.b0
  | BMat.mnil, BMat.mcons _ _, BMat.mnil, BMat.mnil, BMat.mcons _ _, BMat.mcons _ _ => BBit.b0
  | BMat.mnil, BMat.mcons _ _, BMat.mnil, BMat.mcons _ _, BMat.mnil, BMat.mnil => BBit.b0
  | BMat.mnil, BMat.mcons _ _, BMat.mnil, BMat.mcons _ _, BMat.mnil, BMat.mcons _ _ => BBit.b0
  | BMat.mnil, BMat.mcons _ _, BMat.mnil, BMat.mcons _ _, BMat.mcons _ _, BMat.mnil => BBit.b0
  | BMat.mnil, BMat.mcons _ _, BMat.mnil, BMat.mcons _ _, BMat.mcons _ _, BMat.mcons _ _ => BBit.b0
  | BMat.mnil, BMat.mcons _ _, BMat.mcons _ _, BMat.mnil, BMat.mnil, BMat.mnil => BBit.b0
  | BMat.mnil, BMat.mcons _ _, BMat.mcons _ _, BMat.mnil, BMat.mnil, BMat.mcons _ _ => BBit.b0
  | BMat.mnil, BMat.mcons _ _, BMat.mcons _ _, BMat.mnil, BMat.mcons _ _, BMat.mnil => BBit.b0
  | BMat.mnil, BMat.mcons _ _, BMat.mcons _ _, BMat.mnil, BMat.mcons _ _, BMat.mcons _ _ => BBit.b0
  | BMat.mnil, BMat.mcons _ _, BMat.mcons _ _, BMat.mcons _ _, BMat.mnil, BMat.mnil => BBit.b0
  | BMat.mnil, BMat.mcons _ _, BMat.mcons _ _, BMat.mcons _ _, BMat.mnil, BMat.mcons _ _ => BBit.b0
  | BMat.mnil, BMat.mcons _ _, BMat.mcons _ _, BMat.mcons _ _, BMat.mcons _ _, BMat.mnil => BBit.b0
  | BMat.mnil, BMat.mcons _ _, BMat.mcons _ _, BMat.mcons _ _, BMat.mcons _ _, BMat.mcons _ _ => BBit.b0
  | BMat.mcons _ _, BMat.mnil, BMat.mnil, BMat.mnil, BMat.mnil, BMat.mnil => BBit.b0
  | BMat.mcons _ _, BMat.mnil, BMat.mnil, BMat.mnil, BMat.mnil, BMat.mcons _ _ => BBit.b0
  | BMat.mcons _ _, BMat.mnil, BMat.mnil, BMat.mnil, BMat.mcons _ _, BMat.mnil => BBit.b0
  | BMat.mcons _ _, BMat.mnil, BMat.mnil, BMat.mnil, BMat.mcons _ _, BMat.mcons _ _ => BBit.b0
  | BMat.mcons _ _, BMat.mnil, BMat.mnil, BMat.mcons _ _, BMat.mnil, BMat.mnil => BBit.b0
  | BMat.mcons _ _, BMat.mnil, BMat.mnil, BMat.mcons _ _, BMat.mnil, BMat.mcons _ _ => BBit.b0
  | BMat.mcons _ _, BMat.mnil, BMat.mnil, BMat.mcons _ _, BMat.mcons _ _, BMat.mnil => BBit.b0
  | BMat.mcons _ _, BMat.mnil, BMat.mnil, BMat.mcons _ _, BMat.mcons _ _, BMat.mcons _ _ => BBit.b0
  | BMat.mcons _ _, BMat.mnil, BMat.mcons _ _, BMat.mnil, BMat.mnil, BMat.mnil => BBit.b0
  | BMat.mcons _ _, BMat.mnil, BMat.mcons _ _, BMat.mnil, BMat.mnil, BMat.mcons _ _ => BBit.b0
  | BMat.mcons _ _, BMat.mnil, BMat.mcons _ _, BMat.mnil, BMat.mcons _ _, BMat.mnil => BBit.b0
  | BMat.mcons _ _, BMat.mnil, BMat.mcons _ _, BMat.mnil, BMat.mcons _ _, BMat.mcons _ _ => BBit.b0
  | BMat.mcons _ _, BMat.mnil, BMat.mcons _ _, BMat.mcons _ _, BMat.mnil, BMat.mnil => BBit.b0
  | BMat.mcons _ _, BMat.mnil, BMat.mcons _ _, BMat.mcons _ _, BMat.mnil, BMat.mcons _ _ => BBit.b0
  | BMat.mcons _ _, BMat.mnil, BMat.mcons _ _, BMat.mcons _ _, BMat.mcons _ _, BMat.mnil => BBit.b0
  | BMat.mcons _ _, BMat.mnil, BMat.mcons _ _, BMat.mcons _ _, BMat.mcons _ _, BMat.mcons _ _ => BBit.b0
  | BMat.mcons _ _, BMat.mcons _ _, BMat.mnil, BMat.mnil, BMat.mnil, BMat.mnil => BBit.b0
  | BMat.mcons _ _, BMat.mcons _ _, BMat.mnil, BMat.mnil, BMat.mnil, BMat.mcons _ _ => BBit.b0
  | BMat.mcons _ _, BMat.mcons _ _, BMat.mnil, BMat.mnil, BMat.mcons _ _, BMat.mnil => BBit.b0
  | BMat.mcons _ _, BMat.mcons _ _, BMat.mnil, BMat.mnil, BMat.mcons _ _, BMat.mcons _ _ => BBit.b0
  | BMat.mcons _ _, BMat.mcons _ _, BMat.mnil, BMat.mcons _ _, BMat.mnil, BMat.mnil => BBit.b0
  | BMat.mcons _ _, BMat.mcons _ _, BMat.mnil, BMat.mcons _ _, BMat.mnil, BMat.mcons _ _ => BBit.b0
  | BMat.mcons _ _, BMat.mcons _ _, BMat.mnil, BMat.mcons _ _, BMat.mcons _ _, BMat.mnil => BBit.b0
  | BMat.mcons _ _, BMat.mcons _ _, BMat.mnil, BMat.mcons _ _, BMat.mcons _ _, BMat.mcons _ _ => BBit.b0
  | BMat.mcons _ _, BMat.mcons _ _, BMat.mcons _ _, BMat.mnil, BMat.mnil, BMat.mnil => BBit.b0
  | BMat.mcons _ _, BMat.mcons _ _, BMat.mcons _ _, BMat.mnil, BMat.mnil, BMat.mcons _ _ => BBit.b0
  | BMat.mcons _ _, BMat.mcons _ _, BMat.mcons _ _, BMat.mnil, BMat.mcons _ _, BMat.mnil => BBit.b0
  | BMat.mcons _ _, BMat.mcons _ _, BMat.mcons _ _, BMat.mnil, BMat.mcons _ _, BMat.mcons _ _ => BBit.b0
  | BMat.mcons _ _, BMat.mcons _ _, BMat.mcons _ _, BMat.mcons _ _, BMat.mnil, BMat.mnil => BBit.b0
  | BMat.mcons _ _, BMat.mcons _ _, BMat.mcons _ _, BMat.mcons _ _, BMat.mnil, BMat.mcons _ _ => BBit.b0
  | BMat.mcons _ _, BMat.mcons _ _, BMat.mcons _ _, BMat.mcons _ _, BMat.mcons _ _, BMat.mnil => BBit.b0

def BS6InBoxRaw : BMat → BMat → BMat → Prop
  | BMat.mnil,         BMat.mnil,         BMat.mnil       => True
  | BMat.mcons lo los, BMat.mcons hi his, BMat.mcons w ws =>
      BS6InBoxV lo hi w ∧ BS6InBoxRaw los his ws
  | BMat.mnil, BMat.mnil, BMat.mcons _ _ => False
  | BMat.mnil, BMat.mcons _ _, BMat.mnil => False
  | BMat.mnil, BMat.mcons _ _, BMat.mcons _ _ => False
  | BMat.mcons _ _, BMat.mnil, BMat.mnil => False
  | BMat.mcons _ _, BMat.mnil, BMat.mcons _ _ => False
  | BMat.mcons _ _, BMat.mcons _ _, BMat.mnil => False

structure BS6InBox (Lo Hi W : BMat) : Prop where
  out : BS6InBoxRaw Lo Hi W

theorem bs6_box_sound (c h : BVec) (hl : BSameVecLen h c) (lo : BMat) :
    ∀ {hi m e sl sh w : BMat},
    bs6_box_chk lo hi m e sl sh = BBit.b1 → BS6InBoxRaw lo hi w → bs6_lens_chk h e = BBit.b1 →
    BS6MW c w m e := by
  induction lo with
  | mnil =>
    intro hi m e sl sh w hchk hin hlc
    cases hi <;> cases m <;> cases e <;> cases sl <;> cases sh <;> cases w <;>
      first | exact trivial | exact False.elim hin | exact absurd hchk (fun h => by cases h)
  | mcons l ls ih =>
    intro hi m e sl sh w hchk hin hlc
    rcases hi with _ | ⟨hi0, his⟩ <;> rcases m with _ | ⟨m0, ms⟩ <;>
    rcases e with _ | ⟨e0, es⟩ <;> rcases sl with _ | ⟨sl0, sls⟩ <;>
    rcases sh with _ | ⟨sh0, shs⟩ <;> rcases w with _ | ⟨w0, ws⟩ <;>
    first | exact False.elim hin | exact absurd hchk (fun h => by cases h) | skip
    obtain ⟨c1, c2⟩ := bs6_band_sound _ _ hchk
    obtain ⟨l1, l2⟩ := bs6_band_sound _ _ hlc
    exact ⟨bs6_box_row_sound l c1 hin.1, bs6_len_trans (bs6_vlen_sound l1) hl, ih c2 hin.2 l2⟩

-- ============================================================================
-- SECTION 8: Public certificate predicates and the MASTER THEOREM
-- ============================================================================

def BS6BoxWit (Lo Hi M E SL SH : BMat) : Prop := bs6_box_chk Lo Hi M E SL SH = BBit.b1
def BS6MarginWit (h tau mu : BVec) : Prop := bs6_mar_chk h tau mu = BBit.b1
def BS6CenterEq (M : BMat) (d : BVec) (rows : BMat) (h : BVec) : Prop :=
  bs6_mequiv_chk M (bs6_center d rows h) = BBit.b1
def BS6NonnegVec (d : BVec) : Prop := bs6_vnn_chk d = BBit.b1
def BS6Shape (h : BVec) (E : BMat) : Prop := bs6_shape_chk h E = BBit.b1

theorem bs6_interval_gram_bridge (Lo Hi W M E SL SH : BMat) (d h mu : BVec) (rows : BMat)
    (c : BVec)
    (hM : BS6CenterEq M d rows h) (hd : BS6NonnegVec d)
    (hbox : BS6BoxWit Lo Hi M E SL SH) (hmar : BS6MarginWit h (bs6_tau E) mu)
    (hshape : BS6Shape h E) (hW : BS6InBox Lo Hi W)
    (hlen : BSameVecLen h c) (hnz : ¬ bvec_all_zero c) :
    bsign_le bsign_one (bs6_quad_eval W c) ∧ ¬ bsign_equiv (bs6_quad_eval W c) bsign_zero := by
  obtain ⟨hr, hln⟩ := bs6_band_sound _ _ hshape
  have hmw : BS6MW c W M E := bs6_box_sound c h hlen Lo hbox hW.out hln
  exact bs6_bridge_core W M E d h mu rows c (bs6_mequiv_sound hM) (bs6_vnn_sound hd) hmw
    (bs6_rows_trans (bs6_rows_sound hr) hlen) (bs6_mar_sound hmar) hlen hnz


-- ============================================================================
-- SECTION 9: One-shot certificate predicate for concrete data (`rfl`-dischargeable)
-- ============================================================================

def bs6_cert_chk (Lo Hi M E SL SH : BMat) (d h mu : BVec) (rows : BMat) : BBit :=
  band (bs6_mequiv_chk M (bs6_center d rows h))
    (band (bs6_vnn_chk d)
      (band (bs6_box_chk Lo Hi M E SL SH)
        (band (bs6_mar_chk h (bs6_tau E) mu) (bs6_shape_chk h E))))

def BS6Cert (Lo Hi M E SL SH : BMat) (d h mu : BVec) (rows : BMat) : Prop :=
  bs6_cert_chk Lo Hi M E SL SH d h mu rows = BBit.b1

theorem bs6_cert_unpack {Lo Hi M E SL SH : BMat} {d h mu : BVec} {rows : BMat}
    (hc : BS6Cert Lo Hi M E SL SH d h mu rows) :
    BS6CenterEq M d rows h ∧ BS6NonnegVec d ∧ BS6BoxWit Lo Hi M E SL SH ∧
    BS6MarginWit h (bs6_tau E) mu ∧ BS6Shape h E := by
  obtain ⟨c1, c2⟩ := bs6_band_sound _ _ hc
  obtain ⟨c3, c4⟩ := bs6_band_sound _ _ c2
  obtain ⟨c5, c6⟩ := bs6_band_sound _ _ c4
  obtain ⟨c7, c8⟩ := bs6_band_sound _ _ c6
  exact ⟨c1, c3, c5, c7, c8⟩

-- Universal-in-`W`, universal-in-`c` form: once `BS6Cert ... := rfl` is checked for concrete data,
-- EVERY integer matrix `W` inside the box `[Lo, Hi]` is strictly positive definite.
theorem bs6_interval_gram_bridge_cert (Lo Hi W M E SL SH : BMat) (d h mu : BVec) (rows : BMat)
    (c : BVec) (hc : BS6Cert Lo Hi M E SL SH d h mu rows)
    (hW : BS6InBox Lo Hi W) (hlen : BSameVecLen h c) (hnz : ¬ bvec_all_zero c) :
    bsign_le bsign_one (bs6_quad_eval W c) ∧ ¬ bsign_equiv (bs6_quad_eval W c) bsign_zero := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := bs6_cert_unpack hc
  exact bs6_interval_gram_bridge Lo Hi W M E SL SH d h mu rows c c1 c2 c3 c4 c5 hW hlen hnz

-- ============================================================================
-- SECTION 10: Strict Pure-Binary Arithmetic (`BBin`/`BPos`/`BSignPair`)
--   Zero `List`, zero `Nat`/`Int`/`Bool`, zero catch-all `_` wildcards (`0` `_sparseCasesOn`).
-- ============================================================================

inductive BU : Type where
  | z : BU
  | s : BU → BU

def bs6_bu_dbl : BU → BU
  | BU.z => BU.z
  | BU.s n => BU.s (BU.s (bs6_bu_dbl n))

def bs6_bu_add : BU → BU → BU
  | BU.z, m => m
  | BU.s n, m => BU.s (bs6_bu_add n m)

def bs6_bu_pred : BU → BU
  | BU.z => BU.z
  | BU.s n => n

def bs6_bu_of_bpos : BPos → BU
  | BPos.one => BU.s BU.z
  | BPos.x0 p => bs6_bu_dbl (bs6_bu_of_bpos p)
  | BPos.x1 p => BU.s (bs6_bu_dbl (bs6_bu_of_bpos p))

def bs6_bu_of : BBin → BU
  | BBin.zero => BU.z
  | BBin.pos p => bs6_bu_of_bpos p

def bs6_bu_val : BU → BBin
  | BU.z => BBin.zero
  | BU.s m => bsucc (bs6_bu_val m)

-- tail-recursive bit-stack normal-form forcer (O(1) stack depth across sequential steps)
inductive BBits : Type where
  | nil : BBits
  | b0 : BBits → BBits
  | b1 : BBits → BBits

def bs6_to_bits : BPos → BBits → BBits
  | BPos.one, acc => acc
  | BPos.x0 p, acc => bs6_to_bits p (BBits.b0 acc)
  | BPos.x1 p, acc => bs6_to_bits p (BBits.b1 acc)

def bs6_from_bits : BBits → BPos → BPos
  | BBits.nil, acc => acc
  | BBits.b0 bs, acc => bs6_from_bits bs (BPos.x0 acc)
  | BBits.b1 bs, acc => bs6_from_bits bs (BPos.x1 acc)

def bs6_force_bin {α : Type} (x : BBin) (k : BBin → α) : α :=
  match x with
  | BBin.zero => k BBin.zero
  | BBin.pos p =>
      match bs6_from_bits (bs6_to_bits p BBits.nil) BPos.one with
      | BPos.one => k (BBin.pos BPos.one)
      | BPos.x0 q => k (BBin.pos (BPos.x0 q))
      | BPos.x1 q => k (BBin.pos (BPos.x1 q))

-- integer constants built strictly from `bone` / `bsucc` / `bmul`
def bs6_c1 : BBin := bone
def bs6_c2 : BBin := bsucc bs6_c1
def bs6_c3 : BBin := bsucc bs6_c2
def bs6_c4 : BBin := bsucc bs6_c3
def bs6_c5 : BBin := bsucc bs6_c4
def bs6_c6 : BBin := bsucc bs6_c5
def bs6_c7 : BBin := bsucc bs6_c6
def bs6_c8 : BBin := bsucc bs6_c7
def bs6_c9 : BBin := bsucc bs6_c8
def bs6_c10 : BBin := bsucc bs6_c9
def bs6_c11 : BBin := bsucc bs6_c10
def bs6_c12 : BBin := bsucc bs6_c11
def bs6_c13 : BBin := bsucc bs6_c12
def bs6_c14 : BBin := bsucc bs6_c13
def bs6_c15 : BBin := bsucc bs6_c14
def bs6_c16 : BBin := bsucc bs6_c15
def bs6_c17 : BBin := bsucc bs6_c16
def bs6_c21 : BBin := bmul bs6_c3 bs6_c7
def bs6_c24 : BBin := bmul bs6_c3 bs6_c8
def bs6_c30 : BBin := bmul bs6_c3 bs6_c10
def bs6_c32 : BBin := bmul bs6_c16 bs6_c2
def bs6_c42 : BBin := bmul bs6_c6 bs6_c7
def bs6_c120 : BBin := bmul bs6_c12 bs6_c10
def bs6_c239 : BBin := badd (bmul bs6_c16 bs6_c14) bs6_c15
def bs6_c240 : BBin := bmul bs6_c120 bs6_c2
def bs6_c252 : BBin := bmul bs6_c12 bs6_c21

-- one-pass magnitude comparison, LSB first: returns b1 iff a >= b (explicit constructors only)
def bs6_cmp_go : BPos → BPos → BBit → BBit
  | BPos.one, BPos.one, g => g
  | BPos.one, BPos.x0 _, _ => BBit.b0
  | BPos.one, BPos.x1 _, _ => BBit.b0
  | BPos.x0 _, BPos.one, _ => BBit.b1
  | BPos.x1 _, BPos.one, _ => BBit.b1
  | BPos.x0 p, BPos.x0 q, g => bs6_cmp_go p q g
  | BPos.x0 p, BPos.x1 q, _ => bs6_cmp_go p q BBit.b0
  | BPos.x1 p, BPos.x0 q, _ => bs6_cmp_go p q BBit.b1
  | BPos.x1 p, BPos.x1 q, g => bs6_cmp_go p q g

def bs6_ge (a b : BBin) : BBit :=
  match b with
  | BBin.zero => BBit.b1
  | BBin.pos q =>
      match a with
      | BBin.zero => BBit.b0
      | BBin.pos p => bs6_cmp_go p q BBit.b1

def bs6_hd : BBin → BBit × BBin
  | BBin.zero => (BBit.b0, BBin.zero)
  | BBin.pos p =>
      match p with
      | BPos.one => (BBit.b1, BBin.zero)
      | BPos.x0 q => (BBit.b0, BBin.pos q)
      | BPos.x1 q => (BBit.b1, BBin.pos q)

def bs6_sub_go : BPos → BBin → BBit → BBin
  | BPos.one, y, c =>
      match bs6_hd y with
      | (yb, yr) =>
        match yr with
        | BBin.pos _ => BBin.zero
        | BBin.zero =>
          match yb with
          | BBit.b1 => BBin.zero
          | BBit.b0 =>
            match c with
            | BBit.b0 => BBin.pos BPos.one
            | BBit.b1 => BBin.zero
  | BPos.x0 p, y, c =>
      match bs6_hd y with
      | (yb, yr) => bsnoc (bs6_sub_go p yr (bor yb c)) (bxor yb c)
  | BPos.x1 p, y, c =>
      match bs6_hd y with
      | (yb, yr) => bsnoc (bs6_sub_go p yr (band yb c)) (bnot (bxor yb c))

def bs6_dsub : BBin → BBin → BBin
  | BBin.zero, _ => BBin.zero
  | BBin.pos p, b => bs6_sub_go p b BBit.b0

def bs6_msub (a b : BBin) : BBin :=
  bs6_force_bin a (fun va =>
    bs6_force_bin b (fun vb =>
      match bs6_ge va vb with
      | BBit.b1 => bs6_dsub va vb
      | BBit.b0 => BBin.zero))

def bs6_div_sub (r2 d : BBin) : BBin :=
  match bs6_dsub r2 d with
  | BBin.zero => BBin.zero
  | BBin.pos p => BBin.pos (bs6_from_bits (bs6_to_bits p BBits.nil) BPos.one)

def bs6_divmod_bits (d : BBin) : BBits → BBin → BBin → BBin × BBin
  | BBits.nil, q, r => (q, r)
  | BBits.b0 bs, q, r =>
      let r2 := bsnoc r BBit.b0
      match bs6_ge r2 d with
      | BBit.b1 =>
          match bs6_div_sub r2 d with
          | BBin.zero => bs6_divmod_bits d bs (bsnoc q BBit.b1) BBin.zero
          | BBin.pos nr => bs6_divmod_bits d bs (bsnoc q BBit.b1) (BBin.pos nr)
      | BBit.b0 => bs6_divmod_bits d bs (bsnoc q BBit.b0) r2
  | BBits.b1 bs, q, r =>
      let r2 := bsnoc r BBit.b1
      match bs6_ge r2 d with
      | BBit.b1 =>
          match bs6_div_sub r2 d with
          | BBin.zero => bs6_divmod_bits d bs (bsnoc q BBit.b1) BBin.zero
          | BBin.pos nr => bs6_divmod_bits d bs (bsnoc q BBit.b1) (BBin.pos nr)
      | BBit.b0 => bs6_divmod_bits d bs (bsnoc q BBit.b0) r2

def bs6_divmod (n d : BBin) : BBin × BBin :=
  bs6_force_bin d (fun vd =>
    match n with
    | BBin.zero => (BBin.zero, BBin.zero)
    | BBin.pos p =>
        let bs := bs6_to_bits p BBits.nil
        match bs6_ge bone vd with
        | BBit.b1 => bs6_force_bin (bs6_dsub bone vd) (fun r0 => bs6_divmod_bits vd bs bone r0)
        | BBit.b0 => bs6_divmod_bits vd bs BBin.zero bone)

def bs6_cdivb (a d : BBin) : BBin :=
  match bs6_divmod a d with
  | (q, rem) =>
      match rem with
      | BBin.zero => q
      | BBin.pos _ => bsucc q

-- exact bit-shift division by 2^k (explicit nested matches, 0 `_sparseCasesOn`)
def bs6_shr_go : BU → BBin → BBit → BBin × BBit
  | BU.z, x, rem => (x, rem)
  | BU.s k, x, rem =>
      match x with
      | BBin.zero => bs6_shr_go k BBin.zero rem
      | BBin.pos p =>
          match p with
          | BPos.one => bs6_shr_go k BBin.zero BBit.b1
          | BPos.x0 q => bs6_shr_go k (BBin.pos q) rem
          | BPos.x1 q => bs6_shr_go k (BBin.pos q) BBit.b1

def bs6_shr_fl (x : BBin) (k : BU) : BBin := (bs6_shr_go k x BBit.b0).1

def bs6_shr_ce (x : BBin) (k : BU) : BBin :=
  match bs6_shr_go k x BBit.b0 with
  | (q, rem) =>
      match rem with
      | BBit.b0 => q
      | BBit.b1 => bsucc q

def bs6_norm (z : BSignPair) : BSignPair :=
  bs6_force_bin z.pos (fun zp =>
    bs6_force_bin z.neg (fun zn =>
      match bs6_ge zp zn with
      | BBit.b1 => bs6_force_bin (bs6_dsub zp zn) (fun d => ⟨d, BBin.zero⟩)
      | BBit.b0 => bs6_force_bin (bs6_dsub zn zp) (fun d => ⟨BBin.zero, d⟩)))

def bs6_strict_sp {α : Type} (z : BSignPair) (k : BSignPair → α) : α :=
  match bs6_norm z with
  | ⟨zp, zn⟩ =>
      match zp with
      | BBin.zero =>
          match zn with
          | BBin.zero => k ⟨BBin.zero, BBin.zero⟩
          | BBin.pos q => k ⟨BBin.zero, BBin.pos q⟩
      | BBin.pos p =>
          match zn with
          | BBin.zero => k ⟨BBin.pos p, BBin.zero⟩
          | BBin.pos q => k ⟨BBin.pos p, BBin.pos q⟩

def bs6_fdiv (n : BSignPair) (d : BBin) : BSignPair :=
  bs6_strict_sp n (fun vn =>
    match vn with
    | ⟨p, neg⟩ =>
        match neg with
        | BBin.zero => bs6_force_bin (bs6_divmod p d).1 (fun q => ⟨q, BBin.zero⟩)
        | BBin.pos q => bs6_force_bin (bs6_cdivb (BBin.pos q) d) (fun c => ⟨BBin.zero, c⟩))

def bs6_cdiv (n : BSignPair) (d : BBin) : BSignPair :=
  bs6_strict_sp n (fun vn =>
    match vn with
    | ⟨p, neg⟩ =>
        match neg with
        | BBin.zero => bs6_force_bin (bs6_cdivb p d) (fun c => ⟨c, BBin.zero⟩)
        | BBin.pos q => bs6_force_bin (bs6_divmod (BBin.pos q) d).1 (fun f => ⟨BBin.zero, f⟩))

def bs6_shr_fdiv (n : BSignPair) (k : BU) : BSignPair :=
  bs6_strict_sp n (fun vn =>
    match vn with
    | ⟨p, neg⟩ =>
        match neg with
        | BBin.zero => bs6_force_bin (bs6_shr_fl p k) (fun q => ⟨q, BBin.zero⟩)
        | BBin.pos q => bs6_force_bin (bs6_shr_ce (BBin.pos q) k) (fun c => ⟨BBin.zero, c⟩))

def bs6_shr_cdiv (n : BSignPair) (k : BU) : BSignPair :=
  bs6_strict_sp n (fun vn =>
    match vn with
    | ⟨p, neg⟩ =>
        match neg with
        | BBin.zero => bs6_force_bin (bs6_shr_ce p k) (fun c => ⟨c, BBin.zero⟩)
        | BBin.pos q => bs6_force_bin (bs6_shr_fl (BBin.pos q) k) (fun f => ⟨BBin.zero, f⟩))

def bs6_isneg (n : BSignPair) : BBit :=
  match bs6_norm n with
  | ⟨_, neg⟩ =>
      match neg with
      | BBin.zero => BBit.b0
      | BBin.pos _ => BBit.b1

def bs6_nn (b : BBin) : BSignPair := ⟨b, BBin.zero⟩

def bs6_bpow (b : BBin) : BU → BBin
  | BU.z => bone
  | BU.s n => bs6_force_bin (bs6_bpow b n) (fun p => bs6_force_bin (bmul b p) (fun r => r))

def bs6_pow2 : BU → BBin
  | BU.z => bone
  | BU.s n => bshl1 (bs6_pow2 n)

def bs6_fact : BU → BBin
  | BU.z => bone
  | BU.s n => bs6_force_bin (bs6_fact n) (fun fn => bs6_force_bin (bmul fn (bsucc (bs6_bu_val n))) (fun r => r))

def bs6_poch (s : BBin) : BU → BBin
  | BU.z => bone
  | BU.s k => bs6_force_bin (bs6_poch s k) (fun pk => bs6_force_bin (bmul (badd s (bs6_bu_val k)) pk) (fun r => r))

def bs6_isqrt_go (x : BBin) : BU → BBin → BBin
  | BU.z, r => r
  | BU.s f, r =>
      bs6_force_bin (badd r (bs6_pow2 f)) (fun cand =>
        match bs6_ge x (bmul cand cand) with
        | BBit.b1 => bs6_isqrt_go x f cand
        | BBit.b0 => bs6_isqrt_go x f r)

def bs6_isqrt (x : BBin) (bits : BU) : BBin :=
  bs6_force_bin x (fun vx => bs6_isqrt_go vx bits BBin.zero)

-- ============================================================================
-- SECTION 11: Certified Interval Arithmetic (`BS6Iv := BSignPair × BSignPair`)
--   Internal series precision: `S_int = 2^32`; assembled box scale: `S = 2^24`!
-- ============================================================================

def bs6_K : BBin := bs6_c24
def bs6_S : BBin := bs6_pow2 (bs6_bu_of bs6_K)
def bs6_Ssp : BSignPair := bs6_nn bs6_S

def bs6_Kint : BBin := bs6_c32
def bs6_Kint_bu : BU := bs6_bu_of bs6_Kint
def bs6_2Kint_bu : BU := bs6_bu_dbl bs6_Kint_bu
def bs6_Down_bu : BU := bs6_bu_of bs6_c8
def bs6_Sint : BBin := bs6_pow2 bs6_Kint_bu
def bs6_Sint_sp : BSignPair := bs6_nn bs6_Sint

abbrev BS6Iv : Type := BSignPair × BSignPair

def bs6_strict_iv {α : Type} (a : BS6Iv) (k : BS6Iv → α) : α :=
  bs6_strict_sp a.1 (fun lo => bs6_strict_sp a.2 (fun hi => k (lo, hi)))

def bs6_iv_norm (a : BS6Iv) : BS6Iv := bs6_strict_iv a (fun v => v)
def bs6_iv_add (a b : BS6Iv) : BS6Iv := (bsign_add a.1 b.1, bsign_add a.2 b.2)
def bs6_iv_neg (a : BS6Iv) : BS6Iv := (bsign_neg a.2, bsign_neg a.1)
def bs6_iv_sub (a b : BS6Iv) : BS6Iv := bs6_iv_add a (bs6_iv_neg b)
def bs6_iv_zero : BS6Iv := (bsign_zero, bsign_zero)

def bs6_fcdiv (n : BSignPair) (d : BBin) : BS6Iv :=
  bs6_strict_sp n (fun vn =>
    bs6_force_bin d (fun vd =>
      match vn with
      | ⟨p, neg⟩ =>
          match neg with
          | BBin.zero =>
              match bs6_divmod p vd with
              | (q, rem) =>
                  match rem with
                  | BBin.zero => (⟨q, BBin.zero⟩, ⟨q, BBin.zero⟩)
                  | BBin.pos _ => bs6_force_bin (bsucc q) (fun cq => (⟨q, BBin.zero⟩, ⟨cq, BBin.zero⟩))
          | BBin.pos q =>
              match bs6_divmod (BBin.pos q) vd with
              | (fq, rem) =>
                  match rem with
                  | BBin.zero => (⟨BBin.zero, fq⟩, ⟨BBin.zero, fq⟩)
                  | BBin.pos _ => bs6_force_bin (bsucc fq) (fun cq => (⟨BBin.zero, cq⟩, ⟨BBin.zero, fq⟩))))

def bs6_ivq (num : BSignPair) (den : BBin) : BS6Iv :=
  bs6_fcdiv (bsign_mul num bs6_Sint_sp) den

def bs6_iv_scale_nn (k : BSignPair) (a : BS6Iv) : BS6Iv :=
  (bsign_mul k a.1, bsign_mul k a.2)

def bs6_iv_mulq (a : BS6Iv) (num : BSignPair) (den : BBin) : BS6Iv :=
  bs6_strict_iv a (fun va =>
    bs6_strict_sp num (fun vn =>
      bs6_force_bin den (fun vd =>
        match bs6_isneg vn with
        | BBit.b0 => (bs6_fdiv (bsign_mul va.1 vn) vd, bs6_cdiv (bsign_mul va.2 vn) vd)
        | BBit.b1 => (bs6_fdiv (bsign_mul va.2 vn) vd, bs6_cdiv (bsign_mul va.1 vn) vd))))

def bs6_iv_divint (a : BS6Iv) (k : BBin) : BS6Iv :=
  bs6_strict_iv a (fun va => bs6_force_bin k (fun vk => (bs6_fdiv va.1 vk, bs6_cdiv va.2 vk)))

def bs6_iv_mulnn (a b : BS6Iv) : BS6Iv :=
  bs6_strict_iv a (fun va =>
    bs6_strict_iv b (fun vb =>
      (bs6_shr_fdiv (bsign_mul va.1 vb.1) bs6_Kint_bu,
       bs6_shr_cdiv (bsign_mul va.2 vb.2) bs6_Kint_bu)))

def bs6_iv_recip (a : BS6Iv) : BS6Iv :=
  bs6_strict_iv a (fun va =>
    bs6_strict_sp (bsign_mul bs6_Sint_sp bs6_Sint_sp) (fun s2 =>
      (bs6_fdiv s2 va.2.pos, bs6_cdiv s2 va.1.pos)))

def bs6_iv_to_out (a : BS6Iv) : BS6Iv :=
  bs6_strict_iv a (fun va =>
    (bs6_shr_fdiv va.1 bs6_Down_bu, bs6_shr_cdiv va.2 bs6_Down_bu))

def bs6_sle (x y : BSignPair) : BBit :=
  match bs6_norm (bsign_add y (bsign_neg x)) with
  | ⟨_, neg⟩ =>
      match neg with
      | BBin.zero => BBit.b1
      | BBin.pos _ => BBit.b0

def bs6_iv_wf (a : BS6Iv) : BBit := bs6_sle a.1 a.2

-- custom zero-dependency list types (zero stdlib `List` residue, zero `_sparseCasesOn`)
inductive BS6IvList : Type where
  | nil : BS6IvList
  | cons : BS6Iv → BS6IvList → BS6IvList

inductive BS6PPList : Type where
  | nil : BS6PPList
  | cons : BBin → BBin → BBin → BS6PPList → BS6PPList

inductive BS6PPEvalList : Type where
  | nil : BS6PPEvalList
  | cons : BBin → BS6Iv → BS6Iv → BSignPair → BS6PPEvalList → BS6PPEvalList

inductive BS6ComboList : Type where
  | nil : BS6ComboList
  | cons : BBit → BSignPair → BBin → BS6ComboList → BS6ComboList

def bs6_eval_ivs : BS6IvList → BS6IvList
  | BS6IvList.nil => BS6IvList.nil
  | BS6IvList.cons iv rest =>
      bs6_strict_iv iv (fun viv =>
        match bs6_eval_ivs rest with
        | BS6IvList.nil => BS6IvList.cons viv BS6IvList.nil
        | BS6IvList.cons x xs => BS6IvList.cons viv (BS6IvList.cons x xs))

def bs6_strict_ivs {α : Type} (ls : BS6IvList) (k : BS6IvList → α) : α :=
  match bs6_eval_ivs ls with
  | BS6IvList.nil => k BS6IvList.nil
  | BS6IvList.cons x xs => k (BS6IvList.cons x xs)

def bs6_eval_pps : BS6PPEvalList → BS6PPEvalList
  | BS6PPEvalList.nil => BS6PPEvalList.nil
  | BS6PPEvalList.cons n u base cv rest =>
      bs6_force_bin n (fun vn =>
        bs6_strict_iv u (fun vu =>
          bs6_strict_iv base (fun vbase =>
            bs6_strict_sp cv (fun vcv =>
              match bs6_eval_pps rest with
              | BS6PPEvalList.nil => BS6PPEvalList.cons vn vu vbase vcv BS6PPEvalList.nil
              | BS6PPEvalList.cons a b c d xs =>
                  BS6PPEvalList.cons vn vu vbase vcv (BS6PPEvalList.cons a b c d xs)))))

def bs6_strict_pps {α : Type} (ls : BS6PPEvalList) (k : BS6PPEvalList → α) : α :=
  match bs6_eval_pps ls with
  | BS6PPEvalList.nil => k BS6PPEvalList.nil
  | BS6PPEvalList.cons a b c d xs => k (BS6PPEvalList.cons a b c d xs)

def bs6_map_to_out : BS6IvList → BS6IvList
  | BS6IvList.nil => BS6IvList.nil
  | BS6IvList.cons iv rest => BS6IvList.cons (bs6_iv_to_out iv) (bs6_map_to_out rest)

def bs6_int_iv (b : BBin) : BS6Iv :=
  bs6_strict_sp (bsign_mul (bs6_nn b) bs6_Sint_sp) (fun v => (v, v))

-- ---------------------------------------------------------------------------
-- 1. atanh(a/b) for 0 < a/b <= 1/3 : positive series + geometric bound <= 2 * next term
-- ---------------------------------------------------------------------------
def bs6_atanh_go (a2 b2 : BBin) : BU → BBin → BBin → BBin → BS6Iv → BS6Iv
  | BU.z, pa, pb, k, acc =>
      let t := bs6_ivq (bs6_nn pa) (bmul pb k)
      bs6_iv_norm (acc.1, bsign_add acc.2 (bsign_add t.2 t.2))
  | BU.s f, pa, pb, k, acc =>
      bs6_force_bin (bmul pa a2) (fun npa =>
        bs6_force_bin (bmul pb b2) (fun npb =>
          bs6_force_bin (badd k bs6_c2) (fun nk =>
            bs6_strict_iv (bs6_iv_add acc (bs6_ivq (bs6_nn pa) (bmul pb k))) (fun nacc =>
              bs6_atanh_go a2 b2 f npa npb nk nacc))))

def bs6_atanh (a b : BBin) (J : BU) : BS6Iv :=
  bs6_force_bin (bmul a a) (fun a2 =>
    bs6_force_bin (bmul b b) (fun b2 =>
      bs6_atanh_go a2 b2 J a b bone bs6_iv_zero))

def bs6_J : BU := bs6_bu_of bs6_c7

def bs6_ln2 : BS6Iv :=
  bs6_iv_norm (bs6_iv_mulq (bs6_atanh bone bs6_c3 bs6_J) (bs6_nn bs6_c2) bone)

def bs6_log2_floor : BPos → BBin
  | BPos.one => BBin.zero
  | BPos.x0 p => bsucc (bs6_log2_floor p)
  | BPos.x1 p => bsucc (bs6_log2_floor p)

def bs6_near_k (m : BBin) : BBin :=
  match m with
  | BBin.zero => BBin.zero
  | BBin.pos p =>
    bs6_force_bin (bs6_log2_floor p) (fun k0 =>
      match bs6_ge (bmul bs6_c3 m) (bmul bs6_c4 (bs6_pow2 (bs6_bu_of k0))) with
      | BBit.b1 => bsucc k0
      | BBit.b0 => k0)

def bs6_ln_int_with (ln2 : BS6Iv) (m : BBin) : BS6Iv :=
  bs6_force_bin m (fun vm =>
    bs6_force_bin (bs6_near_k vm) (fun k =>
      bs6_force_bin (bs6_pow2 (bs6_bu_of k)) (fun pw =>
        bs6_strict_iv (bs6_iv_mulq ln2 (bs6_nn k) bone) (fun base =>
          match bs6_ge vm pw with
          | BBit.b1 =>
              match bs6_ge pw vm with
              | BBit.b1 => base
              | BBit.b0 =>
                  bs6_iv_norm (bs6_iv_add base
                    (bs6_iv_mulq (bs6_atanh (bs6_msub vm pw) (badd vm pw) bs6_J) (bs6_nn bs6_c2) bone))
          | BBit.b0 =>
              bs6_iv_norm (bs6_iv_sub base
                (bs6_iv_mulq (bs6_atanh (bs6_msub pw vm) (badd vm pw) bs6_J) (bs6_nn bs6_c2) bone))))))

def bs6_ln_int (m : BBin) : BS6Iv :=
  bs6_strict_iv bs6_ln2 (fun ln2 => bs6_ln_int_with ln2 m)

-- ---------------------------------------------------------------------------
-- 2. Machin pi = 16 atan(1/5) - 4 atan(1/239)  (alternating decreasing series)
-- ---------------------------------------------------------------------------
def bs6_atan_go (n2 : BBin) : BU → BBit → BBin → BBin → BS6Iv → BS6Iv
  | BU.z, sg, pn, k, acc =>
      let t := bs6_ivq (bs6_nn bone) (bmul pn k)
      match sg with
      | BBit.b0 => bs6_iv_norm (acc.1, bsign_add acc.2 t.2)
      | BBit.b1 => bs6_iv_norm (bsign_add acc.1 (bsign_neg t.2), acc.2)
  | BU.s f, sg, pn, k, acc =>
      let t := bs6_ivq (bs6_nn bone) (bmul pn k)
      bs6_force_bin (bmul pn n2) (fun npn =>
        bs6_force_bin (badd k bs6_c2) (fun nk =>
          bs6_strict_iv (match sg with
            | BBit.b0 => bs6_iv_add acc t
            | BBit.b1 => bs6_iv_sub acc t) (fun nacc =>
            bs6_atan_go n2 f (bnot sg) npn nk nacc)))

def bs6_atan_inv (n : BBin) (J : BU) : BS6Iv :=
  bs6_force_bin n (fun vn =>
    bs6_force_bin (bmul vn vn) (fun n2 =>
      bs6_atan_go n2 J BBit.b0 vn bone bs6_iv_zero))

def bs6_pi : BS6Iv :=
  bs6_iv_norm (bs6_iv_sub
    (bs6_iv_mulq (bs6_atan_inv bs6_c5 bs6_J) (bs6_nn bs6_c16) bone)
    (bs6_iv_mulq (bs6_atan_inv bs6_c239 (bs6_bu_of bs6_c3)) (bs6_nn bs6_c4) bone))

-- ---------------------------------------------------------------------------
-- 3. ln(pi) = 2 ln 2 - 2 atanh((4 - pi)/(4 + pi))
-- ---------------------------------------------------------------------------
def bs6_atanh_iv_go (u2 : BS6Iv) : BU → BS6Iv → BBin → BS6Iv → BS6Iv
  | BU.z, pw, k, acc =>
      let t := bs6_iv_divint pw k
      bs6_iv_norm (acc.1, bsign_add acc.2 (bsign_add t.2 t.2))
  | BU.s f, pw, k, acc =>
      bs6_strict_iv (bs6_iv_mulnn pw u2) (fun npw =>
        bs6_force_bin (badd k bs6_c2) (fun nk =>
          bs6_strict_iv (bs6_iv_add acc (bs6_iv_divint pw k)) (fun nacc =>
            bs6_atanh_iv_go u2 f npw nk nacc)))

def bs6_lnpi_with (ln2 pi : BS6Iv) : BS6Iv :=
  bs6_strict_iv (bs6_int_iv bs6_c4) (fun four =>
    bs6_strict_iv (bs6_iv_mulnn (bs6_iv_sub four pi) (bs6_iv_recip (bs6_iv_add four pi))) (fun u =>
      bs6_strict_iv (bs6_iv_mulnn u u) (fun u2 =>
        bs6_iv_norm (bs6_iv_sub
          (bs6_iv_mulq ln2 (bs6_nn bs6_c2) bone)
          (bs6_iv_mulq (bs6_atanh_iv_go u2 (bs6_bu_of bs6_c7) u bone bs6_iv_zero) (bs6_nn bs6_c2) bone)))))

def bs6_lnpi : BS6Iv :=
  bs6_strict_iv bs6_ln2 (fun ln2 => bs6_strict_iv bs6_pi (fun pi => bs6_lnpi_with ln2 pi))

-- ---------------------------------------------------------------------------
-- 4. Euler-Mascheroni gamma (M = 8 Euler-Maclaurin alternating bracket) & Gauss psi
-- ---------------------------------------------------------------------------
def bs6_harm_go : BU → BBin → BS6Iv → BS6Iv
  | BU.z, _, acc => acc
  | BU.s f, n, acc =>
      bs6_force_bin (bsucc n) (fun nn =>
        bs6_strict_iv (bs6_iv_add acc (bs6_ivq (bs6_nn bone) n)) (fun nacc =>
          bs6_harm_go f nn nacc))

def bs6_MG : BBin := bs6_c8

def bs6_gamma_with (ln2 : BS6Iv) : BS6Iv :=
  bs6_strict_iv (bs6_harm_go (bs6_bu_of bs6_MG) bone bs6_iv_zero) (fun hm =>
    bs6_force_bin (bmul bs6_MG bs6_MG) (fun m2 =>
      bs6_force_bin (bmul m2 m2) (fun m4 =>
        bs6_force_bin (bmul m4 m2) (fun m6 =>
          bs6_force_bin (bmul m4 m4) (fun m8 =>
            bs6_strict_iv (bs6_ivq (bs6_nn bone) (bmul bs6_c2 bs6_MG)) (fun t1 =>
              bs6_strict_iv (bs6_ivq (bs6_nn bone) (bmul bs6_c12 m2)) (fun t2 =>
                bs6_strict_iv (bs6_ivq (bs6_nn bone) (bmul bs6_c120 m4)) (fun t3 =>
                  bs6_strict_iv (bs6_ivq (bs6_nn bone) (bmul bs6_c252 m6)) (fun t4 =>
                    bs6_strict_iv (bs6_ivq (bs6_nn bone) (bmul bs6_c240 m8)) (fun t5 =>
                      let glo := bsign_add hm.1 (bsign_add (bsign_neg t1.2) (bsign_add t2.1 (bsign_add (bsign_neg t3.2) (bsign_add t4.1 (bsign_neg t5.2)))))
                      let ghi := bsign_add hm.2 (bsign_add (bsign_neg t1.1) (bsign_add t2.2 (bsign_add (bsign_neg t3.1) t4.2)))
                      bs6_iv_norm (bs6_iv_sub (glo, ghi) (bs6_iv_mulq ln2 (bs6_nn bs6_c3) bone))))))))))))

def bs6_gamma : BS6Iv := bs6_strict_iv bs6_ln2 bs6_gamma_with

def bs6_psi_with (ln2 pi gamma : BS6Iv) (a : BBit) : BS6Iv :=
  bs6_strict_iv (bs6_iv_divint pi bs6_c2) (fun hpi =>
    bs6_strict_iv (bs6_iv_sub (bs6_iv_neg gamma) (bs6_iv_mulq ln2 (bs6_nn bs6_c3) bone)) (fun base =>
      match a with
      | BBit.b0 => bs6_iv_norm (bs6_iv_sub base hpi)
      | BBit.b1 => bs6_iv_norm (bs6_iv_add base hpi)))

def bs6_psi (a : BBit) : BS6Iv :=
  bs6_strict_iv bs6_ln2 (fun ln2 =>
    bs6_strict_iv bs6_pi (fun pi =>
      bs6_strict_iv (bs6_gamma_with ln2) (fun gamma =>
        bs6_psi_with ln2 pi gamma a)))

-- ---------------------------------------------------------------------------
-- 5. Hurwitz sums S_3(a), S_4(a) via Euler-Maclaurin (MZ = 8, r = 1..3 + sign bracket r = 4)
-- ---------------------------------------------------------------------------
def bs6_MZ : BBin := bs6_c6

def bs6_hur_sum_go (s : BU) (ps : BBin) (c : BBin) : BU → BBin → BS6Iv → BS6Iv
  | BU.z, _, acc => acc
  | BU.s f, n, acc =>
      bs6_force_bin (badd (bmul bs6_c4 n) c) (fun u =>
        bs6_force_bin (bsucc n) (fun nn =>
          bs6_strict_iv (bs6_iv_add acc (bs6_ivq (bs6_nn ps) (bs6_bpow u s))) (fun nacc =>
            bs6_hur_sum_go s ps c f nn nacc)))

def bs6_bern_tab (r_id : BBin) : BSignPair × BBin :=
  match bs6_bbin_eq r_id bs6_c1 with
  | BBit.b1 => (bsign_one, bs6_c6)
  | BBit.b0 =>
      match bs6_bbin_eq r_id bs6_c2 with
      | BBit.b1 => (bsign_neg1, bs6_c30)
      | BBit.b0 =>
          match bs6_bbin_eq r_id bs6_c3 with
          | BBit.b1 => (bsign_one, bs6_c42)
          | BBit.b0 => (bsign_neg1, bs6_c30)

def bs6_hur_tr (s : BU) (r : BU) (r_id : BBin) (U : BBin) : BS6Iv :=
  let two_r := bs6_bu_dbl r
  let e := bs6_bu_pred two_r
  let bt := bs6_bern_tab r_id
  let num := bmul (bs6_pow2 s) (bmul (bs6_bpow bs6_c4 e) (bs6_poch (bs6_bu_val s) e))
  let den := bmul bt.2 (bmul (bs6_fact two_r) (bs6_bpow U (bs6_bu_add s e)))
  bs6_ivq (bsign_mul bt.1 (bs6_nn num)) den

def bs6_hurwitz (s : BU) (a : BBit) : BS6Iv :=
  let c := match a with
    | BBit.b0 => bone
    | BBit.b1 => bs6_c3
  bs6_force_bin (bs6_pow2 s) (fun ps =>
    bs6_force_bin (badd (bmul bs6_c4 bs6_MZ) c) (fun U =>
      bs6_strict_iv (bs6_hur_sum_go s ps c (bs6_bu_of bs6_MZ) BBin.zero bs6_iv_zero) (fun sm =>
        let sp := bs6_bu_pred s
        bs6_strict_iv (bs6_ivq (bs6_nn ps) (bmul (bmul bs6_c4 (bs6_bu_val sp)) (bs6_bpow U sp))) (fun i1 =>
          bs6_strict_iv (bs6_ivq (bs6_nn ps) (bmul bs6_c2 (bs6_bpow U s))) (fun i2 =>
            let r1 := BU.s BU.z
            let r2 := BU.s r1
            let r3 := BU.s r2
            let r4 := BU.s r3
            bs6_strict_iv (bs6_hur_tr s r1 bs6_c1 U) (fun t1 =>
              bs6_strict_iv (bs6_hur_tr s r2 bs6_c2 U) (fun t2 =>
                bs6_strict_iv (bs6_hur_tr s r3 bs6_c3 U) (fun t3 =>
                  bs6_strict_iv (bs6_hur_tr s r4 bs6_c4 U) (fun t4 =>
                    bs6_iv_norm
                      (bsign_add sm.1 (bsign_add i1.1 (bsign_add i2.1 (bsign_add t1.1 (bsign_add t2.1 (bsign_add t3.1 t4.1))))),
                       bsign_add sm.2 (bsign_add i1.2 (bsign_add i2.2 (bsign_add t1.2 (bsign_add t2.2 t3.2))))))))))))))

-- ---------------------------------------------------------------------------
-- 6. y = exp(-1/(2H)) and incremental geometric tables Z[a][s] (MZt = 8, tree depth 3)
-- ---------------------------------------------------------------------------
def bs6_exp_go (d : BBin) : BU → BBit → BBin → BBin → BS6Iv → BS6Iv
  | BU.z, sg, pd, _, acc =>
      let t := bs6_ivq (bs6_nn bone) pd
      match sg with
      | BBit.b0 => bs6_iv_norm (acc.1, bsign_add acc.2 t.2)
      | BBit.b1 => bs6_iv_norm (bsign_add acc.1 (bsign_neg t.2), acc.2)
  | BU.s f, sg, pd, kk, acc =>
      let t := bs6_ivq (bs6_nn bone) pd
      bs6_force_bin (bsucc kk) (fun nkk =>
        bs6_force_bin (bmul pd (bmul d nkk)) (fun npd =>
          bs6_strict_iv (match sg with
            | BBit.b0 => bs6_iv_add acc t
            | BBit.b1 => bs6_iv_sub acc t) (fun nacc =>
            bs6_exp_go d f (bnot sg) npd nkk nacc)))

def bs6_y (H : BBin) : BS6Iv :=
  bs6_force_bin (bmul bs6_c2 H) (fun d =>
    bs6_exp_go d (bs6_bu_of bs6_c8) BBit.b0 bone BBin.zero bs6_iv_zero)

def bs6_ivpow_go (y : BS6Iv) : BU → BS6Iv → BS6Iv
  | BU.z, acc => acc
  | BU.s f, acc => bs6_strict_iv (bs6_iv_mulnn acc y) (fun nacc => bs6_ivpow_go y f nacc)

def bs6_ivpow (y : BS6Iv) (e : BU) : BS6Iv :=
  bs6_strict_iv y (fun vy => bs6_strict_iv (bs6_int_iv bone) (fun one_iv => bs6_ivpow_go vy e one_iv))

def bs6_z_step (q : BS6Iv) (c : BBin) (st : BBin × BS6Iv × BS6Iv) : BBin × BS6Iv × BS6Iv :=
  match st with
  | (n, cur, acc) =>
    let u := badd (bmul bs6_c4 n) c
    let u2 := bmul u u
    let u4 := bmul u2 u2
    let ncur := bs6_iv_mulnn cur q
    let term : BS6Iv := (⟨(bs6_divmod cur.1.pos u4).1, BBin.zero⟩, ⟨bs6_cdivb cur.2.pos u4, BBin.zero⟩)
    let nacc := bs6_iv_norm (bs6_iv_add acc term)
    (bs6_div_sub (bsucc n) BBin.zero, ncur, nacc)

def bs6_z_two (f : BBin × BS6Iv × BS6Iv → BBin × BS6Iv × BS6Iv) (st : BBin × BS6Iv × BS6Iv) :
    BBin × BS6Iv × BS6Iv :=
  match f st with
  | (n1, cur, acc) =>
    match n1 with
    | BBin.zero =>
        bs6_strict_iv cur (fun vcur => bs6_strict_iv acc (fun vacc => f (BBin.zero, vcur, vacc)))
    | BBin.pos p =>
        bs6_strict_iv cur (fun vcur => bs6_strict_iv acc (fun vacc => f (BBin.pos p, vcur, vacc)))

def bs6_Z_from (mzt_is8 : BBit) (c : BBin) (q cur0 : BS6Iv) : BS6Iv :=
  let s1 := bs6_z_step q c
  let s2 := bs6_z_two s1
  let s4 := bs6_z_two s2
  let res := match mzt_is8 with
    | BBit.b1 => (bs6_z_two s4) (BBin.zero, cur0, bs6_iv_zero)
    | BBit.b0 => s4 (BBin.zero, cur0, bs6_iv_zero)
  match res with
  | (nM, curM, acc) =>
    let uM := badd (bmul bs6_c4 nM) c
    let uM2 := bmul uM uM
    let uM4 := bmul uM2 uM2
    bs6_force_bin (bs6_cdivb curM.2.pos uM4) (fun tbin =>
      let tail := bs6_nn tbin
      bs6_iv_norm (acc.1, bsign_add acc.2 (bsign_add (bsign_add tail (bsign_add tail tail)) bsign_one)))

def bs6_Z_list_go (c : BBin) (y4 yc : BS6Iv) : BU → BU → BS6Iv → BS6Iv → BS6IvList
  | BU.z, _, _, _ => BS6IvList.nil
  | BU.s f, bigLeft, qs, cs =>
      let use8 := match bigLeft with
        | BU.z => BBit.b0
        | BU.s _ => BBit.b1
      bs6_strict_iv (bs6_Z_from use8 c qs cs) (fun z =>
        bs6_strict_iv (bs6_iv_mulnn qs y4) (fun nqs =>
          bs6_strict_iv (bs6_iv_mulnn cs yc) (fun ncs =>
            BS6IvList.cons z (bs6_Z_list_go c y4 yc f (bs6_bu_pred bigLeft) nqs ncs))))

def bs6_Z_list (H : BBin) (a : BBit) (cnt : BU) : BS6IvList :=
  let c := match a with
    | BBit.b0 => bone
    | BBit.b1 => bs6_c3
  bs6_strict_iv (bs6_y H) (fun y =>
    bs6_strict_iv (bs6_ivpow y (bs6_bu_of bs6_c4)) (fun y4 =>
      bs6_strict_iv (bs6_ivpow y (bs6_bu_of c)) (fun yc =>
        bs6_Z_list_go c y4 yc cnt (BU.s (BU.s BU.z)) y4 yc)))

-- ---------------------------------------------------------------------------
-- 7. Trial-Division Prime-Power Mangoldt Table (n <= 16), Inverse Sqrt & B-Splines
-- ---------------------------------------------------------------------------
def bs6_NMAX : BBin := bs6_c16

def bs6_spf_go (n : BBin) : BU → BBin → BBin
  | BU.z, _ => n
  | BU.s f, c =>
      match bs6_divmod n c with
      | (_, rem) =>
        match rem with
        | BBin.zero => c
        | BBin.pos _ => bs6_force_bin (bsucc c) (fun nc => bs6_spf_go n f nc)

def bs6_strip (p : BBin) : BU → BBin → BBin → BBin × BBin
  | BU.z, m, e => (m, e)
  | BU.s f, m, e =>
      match bs6_divmod m p with
      | (q, rem) =>
        match rem with
        | BBin.zero => bs6_force_bin q (fun vq => bs6_force_bin (bsucc e) (fun ne => bs6_strip p f vq ne))
        | BBin.pos _ => (m, e)

def bs6_pp (n : BBin) : BBin × BBin :=
  bs6_force_bin n (fun vn =>
    bs6_force_bin (bs6_spf_go vn (bs6_bu_of vn) bs6_c2) (fun p =>
      match bs6_strip p (bs6_bu_of vn) vn BBin.zero with
      | (rem, e) =>
        match bs6_bbin_eq rem bone with
        | BBit.b1 => (p, e)
        | BBit.b0 => (p, BBin.zero)))

def bs6_pp_go : BU → BBin → BS6PPList
  | BU.z, _ => BS6PPList.nil
  | BU.s f, n =>
      bs6_force_bin (bsucc n) (fun nn =>
        match bs6_pp n with
        | (p, exp) =>
          match exp with
          | BBin.pos e => BS6PPList.cons n p (BBin.pos e) (bs6_pp_go f nn)
          | BBin.zero => bs6_pp_go f nn)

def bs6_pp_table : BS6PPList := bs6_pp_go (bs6_bu_of bs6_c15) bs6_c2

def bs6_invsqrt_lo (n : BBin) : BBin :=
  bs6_isqrt (bs6_divmod (bmul bs6_Sint bs6_Sint) n).1 (bs6_bu_of (bsucc bs6_Kint))

def bs6_invsqrt_iv (n : BBin) : BS6Iv :=
  (bs6_nn (bs6_invsqrt_lo n), bs6_nn (bsucc (bs6_invsqrt_lo n)))

-- cubic cardinal B-spline weight B3(w / S_int) at scale S_int, using O(2 K_int) bit-shifts
def bs6_b3_core (w : BBin) : BSignPair :=
  bs6_force_bin w (fun vw =>
    bs6_force_bin bs6_Sint (fun vs =>
      match bs6_ge vw vs with
      | BBit.b1 =>
          bs6_force_bin (bs6_msub (bmul bs6_c2 vs) vw) (fun t =>
            bs6_nn (bmul t (bmul t t)))
      | BBit.b0 =>
          bs6_force_bin (bmul vw vw) (fun w2 =>
            bs6_force_bin (bmul vs vs) (fun s2 =>
              bsign_add (bs6_nn (bmul bs6_c4 (bmul vs s2)))
                (bsign_add (bsign_neg (bs6_nn (bmul bs6_c6 (bmul vs w2))))
                           (bs6_nn (bmul bs6_c3 (bmul vw w2))))))))

def bs6_b3_lo (w : BBin) : BSignPair :=
  bs6_force_bin w (fun vw =>
    match bs6_ge vw (bmul bs6_c2 bs6_Sint) with
    | BBit.b1 => bsign_zero
    | BBit.b0 => bs6_fdiv (bs6_shr_fdiv (bs6_b3_core vw) bs6_2Kint_bu) bs6_c6)

def bs6_b3_hi (w : BBin) : BSignPair :=
  bs6_force_bin w (fun vw =>
    match bs6_ge vw (bmul bs6_c2 bs6_Sint) with
    | BBit.b1 => bsign_zero
    | BBit.b0 => bs6_cdiv (bs6_shr_cdiv (bs6_b3_core vw) bs6_2Kint_bu) bs6_c6)

def bs6_abs (x : BSignPair) : BBin :=
  match bs6_norm x with
  | ⟨p, q⟩ => badd p q

def bs6_ln_prime_fast (ln2 ln3 : BS6Iv) (p : BBin) : BS6Iv :=
  match bs6_bbin_eq p bs6_c2 with
  | BBit.b1 => ln2
  | BBit.b0 =>
      match bs6_bbin_eq p bs6_c3 with
      | BBit.b1 => ln3
      | BBit.b0 => bs6_ln_int_with ln2 p

-- precompute in-support prime-power data; when u.1 >= (N + 1) * S_int, v0 >= 2 * S_int for all d < N!
def bs6_prep_pp (ln2 ln3 : BS6Iv) (H : BBin) (supCap : BSignPair) (chi : BBin → BSignPair) :
    BS6PPList → BS6PPEvalList
  | BS6PPList.nil => BS6PPEvalList.nil
  | BS6PPList.cons n p e rest =>
      bs6_strict_sp (chi n) (fun cv =>
        match bor (bs6_ge cv.pos bone) (bs6_ge cv.neg bone) with
        | BBit.b0 => bs6_prep_pp ln2 ln3 H supCap chi rest
        | BBit.b1 =>
          bs6_strict_iv (bs6_ln_prime_fast ln2 ln3 p) (fun lnp =>
            bs6_strict_iv (bs6_iv_mulq (bs6_iv_mulq lnp (bs6_nn e) bone) (bs6_nn H) bone) (fun u =>
              match bs6_sle supCap u.1 with
              | BBit.b1 => bs6_prep_pp ln2 ln3 H supCap chi rest
              | BBit.b0 =>
                bs6_strict_iv (bs6_iv_mulnn lnp (bs6_invsqrt_iv n)) (fun base =>
                  BS6PPEvalList.cons n u base cv (bs6_prep_pp ln2 ln3 H supCap chi rest)))))

def bs6_pp_eval_sum (H : BBin) (dS twoS : BSignPair) : BS6PPEvalList → BS6Iv
  | BS6PPEvalList.nil => bs6_iv_zero
  | BS6PPEvalList.cons _ u base cv es =>
      bs6_strict_sp (bsign_add u.1 (bsign_neg dS)) (fun v0 =>
        bs6_strict_sp (bsign_add u.2 (bsign_neg dS)) (fun v1 =>
          let tl := bs6_pp_eval_sum H dS twoS es
          match bor (bs6_sle twoS v0) (bs6_sle v1 (bsign_neg twoS)) with
          | BBit.b1 => tl
          | BBit.b0 =>
            bs6_force_bin (bs6_abs v0) (fun av0 =>
              bs6_force_bin (bs6_abs v1) (fun av1 =>
                let w1 := match bs6_ge av0 av1 with
                  | BBit.b1 => av0
                  | BBit.b0 => av1
                let w0 := match band (bs6_sle v0 bsign_zero) (bs6_sle bsign_zero v1) with
                  | BBit.b1 => BBin.zero
                  | BBit.b0 =>
                    match bs6_ge av0 av1 with
                    | BBit.b1 => av1
                    | BBit.b0 => av0
                bs6_strict_iv (bs6_iv_mulnn base (bs6_b3_lo w1, bs6_b3_hi w0)) (fun t =>
                  bs6_strict_iv (bs6_iv_mulq (bs6_iv_divint t H) cv bone) (fun term =>
                    bs6_iv_norm (bs6_iv_add term tl)))))))

-- ---------------------------------------------------------------------------
-- 8. Archimedean Laplace combinatorics, Dirichlet characters, and Full Matrix Assembly
-- ---------------------------------------------------------------------------
def bs6_combos : BS6ComboList :=
  BS6ComboList.cons BBit.b0 bsign_one BBin.zero
  (BS6ComboList.cons BBit.b0 (bsign_neg (bs6_nn bs6_c4)) bone
  (BS6ComboList.cons BBit.b0 (bs6_nn bs6_c6) bs6_c2
  (BS6ComboList.cons BBit.b0 (bsign_neg (bs6_nn bs6_c4)) bs6_c3
  (BS6ComboList.cons BBit.b0 bsign_one bs6_c4
  (BS6ComboList.cons BBit.b1 bsign_one BBin.zero
  (BS6ComboList.cons BBit.b1 (bsign_neg (bs6_nn bs6_c4)) bone
  (BS6ComboList.cons BBit.b1 (bs6_nn bs6_c6) bs6_c2
  (BS6ComboList.cons BBit.b1 (bsign_neg (bs6_nn bs6_c4)) bs6_c3
  (BS6ComboList.cons BBit.b1 bsign_one bs6_c4 BS6ComboList.nil)))))))))

def bs6_sval (d : BBin) (sg : BBit) (k : BBin) : BSignPair :=
  bsign_add (bsign_add (match sg with
    | BBit.b0 => bs6_nn d
    | BBit.b1 => bsign_neg (bs6_nn d)) (bs6_nn k)) (bsign_neg (bs6_nn bs6_c2))

def bs6_geo_coef (H2 d s : BBin) : BS6ComboList → BSignPair
  | BS6ComboList.nil => bsign_zero
  | BS6ComboList.cons sg ck k rest =>
      let z := bs6_norm (bs6_sval d sg k)
      let tl := bs6_geo_coef H2 d s rest
      match z.pos with
      | BBin.zero => tl
      | BBin.pos pp =>
          match z.neg with
          | BBin.pos _ => tl
          | BBin.zero =>
              match bs6_bbin_eq (BBin.pos pp) s with
              | BBit.b1 => bsign_add (bsign_mul ck (bs6_nn H2)) tl
              | BBit.b0 => tl

def bs6_P34 (H H2 d : BBin) : BS6ComboList → BSignPair × BSignPair
  | BS6ComboList.nil => (bsign_zero, bsign_zero)
  | BS6ComboList.cons sg ck k rest =>
      let z := bs6_norm (bs6_sval d sg k)
      let tl := bs6_P34 H H2 d rest
      match z.pos with
      | BBin.pos _ => tl
      | BBin.zero =>
          (bsign_add (bsign_mul ck (bs6_nn (bmul H z.neg))) tl.1,
           bsign_add (bsign_mul ck (bs6_nn H2)) tl.2)

def bs6_g0 (H d : BBin) : BSignPair × BBin :=
  match d with
  | BBin.zero => (bs6_nn bs6_c2, bmul bs6_c3 H)
  | BBin.pos p =>
      match p with
      | BPos.one => (bs6_nn bone, bmul bs6_c6 H)
      | BPos.x0 _ => (bsign_zero, bone)
      | BPos.x1 _ => (bsign_zero, bone)

structure BS6Fam where
  q : BBin
  a : BBit
  chi : BBin → BSignPair

def bs6_chi_m3 (n : BBin) : BSignPair :=
  match (bs6_divmod n bs6_c3).2 with
  | BBin.zero => bsign_zero
  | BBin.pos p =>
      match bs6_bbin_eq (BBin.pos p) bone with
      | BBit.b1 => bsign_one
      | BBit.b0 => bsign_neg1

def bs6_chi_m4 (n : BBin) : BSignPair :=
  let r := (bs6_divmod n bs6_c4).2
  match bs6_bbin_eq r bone with
  | BBit.b1 => bsign_one
  | BBit.b0 =>
      match bs6_bbin_eq r bs6_c3 with
      | BBit.b1 => bsign_neg1
      | BBit.b0 => bsign_zero

def bs6_chi_5 (n : BBin) : BSignPair :=
  let r := (bs6_divmod n bs6_c5).2
  match bor (bs6_bbin_eq r bone) (bs6_bbin_eq r bs6_c4) with
  | BBit.b1 => bsign_one
  | BBit.b0 =>
      match bor (bs6_bbin_eq r bs6_c2) (bs6_bbin_eq r bs6_c3) with
      | BBit.b1 => bsign_neg1
      | BBit.b0 => bsign_zero

def bs6_fam_m3 : BS6Fam := ⟨bs6_c3, BBit.b1, bs6_chi_m3⟩
def bs6_fam_m4 : BS6Fam := ⟨bs6_c4, BBit.b1, bs6_chi_m4⟩
def bs6_fam_5 : BS6Fam := ⟨bs6_c5, BBit.b0, bs6_chi_5⟩

def bs6_nth_iv (dflt : BS6Iv) : BS6IvList → BBin → BS6Iv
  | BS6IvList.nil, _ => dflt
  | BS6IvList.cons x xs, i =>
      match i with
      | BBin.zero => x
      | BBin.pos _ => bs6_nth_iv dflt xs (bs6_msub i bone)

def bs6_geo_sum_list (H2 d : BBin) : BS6IvList → BBin → BS6Iv
  | BS6IvList.nil, _ => bs6_iv_zero
  | BS6IvList.cons zs rest, s =>
      bs6_strict_sp (bs6_geo_coef H2 d s bs6_combos) (fun cf =>
        bs6_force_bin (bsucc s) (fun ns =>
          let tl := bs6_geo_sum_list H2 d rest ns
          match bor (bs6_ge cf.pos bone) (bs6_ge cf.neg bone) with
          | BBit.b0 => tl
          | BBit.b1 =>
            bs6_iv_norm (bs6_iv_add
              (bs6_iv_mulq zs (bsign_mul (bs6_nn bs6_c16) cf) bs6_c2) tl)))

def bs6_lag_one (H H2 : BBin) (psi cond S3 S4 : BS6Iv) (Zs : BS6IvList) (pps : BS6PPEvalList)
    (twoS : BSignPair) (d : BBin) : BS6Iv :=
  let g := bs6_g0 H d
  let p34 := bs6_P34 H H2 d bs6_combos
  let arch := bs6_iv_mulq psi g.1 g.2
  bs6_strict_iv (bs6_iv_add (bs6_iv_add (bs6_iv_mulq S3 p34.1 bs6_c2) (bs6_iv_mulq S4 p34.2 bs6_c2))
                  (bs6_geo_sum_list H2 d Zs bone)) (fun accz =>
    let w1 := bs6_iv_sub arch (bs6_iv_mulq accz (bs6_nn bs6_c2) bone)
    let w2 := bs6_iv_add w1 (bs6_iv_mulq cond g.1 g.2)
    bs6_strict_sp (bsign_mul (bs6_nn d) bs6_Sint_sp) (fun dS =>
      bs6_iv_norm (bs6_iv_sub w2 (bs6_pp_eval_sum H dS twoS pps))))

def bs6_lags_loop (H H2 : BBin) (psi cond S3 S4 : BS6Iv) (Zs : BS6IvList) (pps : BS6PPEvalList)
    (twoS : BSignPair) : BU → BBin → BS6IvList
  | BU.z, _ => BS6IvList.nil
  | BU.s f, d =>
      bs6_strict_iv (bs6_lag_one H H2 psi cond S3 S4 Zs pps twoS d) (fun ld =>
        bs6_force_bin (bsucc d) (fun nd =>
          BS6IvList.cons ld (bs6_lags_loop H H2 psi cond S3 S4 Zs pps twoS f nd)))

def bs6_lags_32 (H N : BBin) (fam : BS6Fam) : BS6IvList :=
  bs6_force_bin H (fun vH =>
    bs6_force_bin (bmul vH vH) (fun H2 =>
      bs6_strict_iv bs6_ln2 (fun ln2 =>
        bs6_strict_iv (bs6_ln_int_with ln2 bs6_c3) (fun ln3 =>
          bs6_strict_iv bs6_pi (fun pi =>
            bs6_strict_iv (bs6_lnpi_with ln2 pi) (fun lnpi =>
              bs6_strict_iv (bs6_gamma_with ln2) (fun gamma =>
                bs6_strict_iv (bs6_psi_with ln2 pi gamma fam.a) (fun psi =>
                  bs6_strict_iv (bs6_iv_sub (bs6_ln_prime_fast ln2 ln3 fam.q) lnpi) (fun cond =>
                    bs6_strict_iv (bs6_hurwitz (bs6_bu_of bs6_c3) fam.a) (fun S3 =>
                      bs6_strict_iv (bs6_hurwitz (bs6_bu_of bs6_c4) fam.a) (fun S4 =>
                        bs6_strict_sp (bsign_mul (bs6_nn (bsucc N)) bs6_Sint_sp) (fun supCap =>
                          bs6_strict_ivs (bs6_Z_list vH fam.a (bs6_bu_of (bsucc N))) (fun Zs =>
                            bs6_strict_pps (bs6_prep_pp ln2 ln3 vH supCap fam.chi bs6_pp_table) (fun pps =>
                              bs6_strict_sp (bsign_mul (bs6_nn bs6_c2) bs6_Sint_sp) (fun twoS =>
                                bs6_lags_loop vH H2 psi cond S3 S4 Zs pps twoS (bs6_bu_of N) BBin.zero)))))))))))))))

def bs6_lags (H N : BBin) (fam : BS6Fam) : BS6IvList :=
  bs6_map_to_out (bs6_lags_32 H N fam)

def bs6_absdiff (i j : BBin) : BBin := badd (bs6_msub i j) (bs6_msub j i)

def bs6_row_go (sel : BS6Iv → BSignPair) (ls : BS6IvList) (i : BBin) : BU → BBin → BVec
  | BU.z, _ => BVec.vnil
  | BU.s f, j =>
      bs6_force_bin (bsucc j) (fun nj =>
        BVec.vcons (sel (bs6_nth_iv bs6_iv_zero ls (bs6_absdiff i j))) (bs6_row_go sel ls i f nj))

def bs6_mat_go (sel : BS6Iv → BSignPair) (ls : BS6IvList) (n : BU) : BU → BBin → BMat
  | BU.z, _ => BMat.mnil
  | BU.s f, i =>
      bs6_force_bin (bsucc i) (fun ni =>
        BMat.mcons (bs6_row_go sel ls i n BBin.zero) (bs6_mat_go sel ls n f ni))

def bs6_assemble_mat (sel : BS6Iv → BSignPair) (ls : BS6IvList) (N : BBin) : BMat :=
  bs6_strict_ivs ls (fun vls => bs6_mat_go sel vls (bs6_bu_of N) (bs6_bu_of N) BBin.zero)

def bs6_assemble_barner_weil_lo (H N : BBin) (fam : BS6Fam) : BMat :=
  bs6_assemble_mat (fun iv => iv.1) (bs6_lags H N fam) N

def bs6_assemble_barner_weil_hi (H N : BBin) (fam : BS6Fam) : BMat :=
  bs6_assemble_mat (fun iv => iv.2) (bs6_lags H N fam) N

-- ============================================================================
-- SECTION 12: Universal soundness laws of the certified interval arithmetic
--   (all over `BSignPair`; no floats, no `Nat`/`Int`, no classical axioms)
-- ============================================================================

def BS6InIv (iv : BS6Iv) (v : BSignPair) : Prop := bsign_le iv.1 v ∧ bsign_le v iv.2

-- cleared-denominator rational containment:  num/den (scaled by S) lies in iv
def BS6RatInIv (S : BSignPair) (iv : BS6Iv) (num den : BSignPair) : Prop :=
  bsign_le (bsign_mul iv.1 den) (bsign_mul num S) ∧ bsign_le (bsign_mul num S) (bsign_mul iv.2 den)

theorem bs6_equiv_le {a b : BSignPair} (h : bsign_equiv a b) : bsign_le a b :=
  ⟨BBin.zero, bsign_equiv_trans _ a _
    (by unfold bsign_equiv bsign_add bsign_nonneg_of; dsimp only; rw [badd_zero_right, badd_zero_right]) h⟩

theorem bs6_iv_add_sound (a b : BS6Iv) (x y : BSignPair)
    (hx : BS6InIv a x) (hy : BS6InIv b y) :
    BS6InIv (bs6_iv_add a b) (bsign_add x y) :=
  ⟨bsign_le_add_mono _ _ _ _ hx.1 hy.1, bsign_le_add_mono _ _ _ _ hx.2 hy.2⟩

theorem bs6_iv_neg_sound (a : BS6Iv) (x : BSignPair) (hx : BS6InIv a x) :
    BS6InIv (bs6_iv_neg a) (bsign_neg x) :=
  ⟨bsign_le_neg_antitone _ _ hx.2, bsign_le_neg_antitone _ _ hx.1⟩

theorem bs6_iv_sub_sound (a b : BS6Iv) (x y : BSignPair)
    (hx : BS6InIv a x) (hy : BS6InIv b y) :
    BS6InIv (bs6_iv_sub a b) (bsign_add x (bsign_neg y)) :=
  bs6_iv_add_sound a (bs6_iv_neg b) x (bsign_neg y) hx (bs6_iv_neg_sound b y hy)

-- multiplication by a nonnegative integer is monotone
theorem bs6_mul_le_nn_left (k a b : BSignPair) (hk : bsign_le bsign_zero k)
    (h : bsign_le a b) : bsign_le (bsign_mul k a) (bsign_mul k b) := by
  rcases hk with ⟨d, hd⟩
  have hd' : bsign_equiv (bsign_nonneg_of d) k := hd
  exact bsign_le_congr_both (bsign_mul_congr _ _ _ _ hd' (bsign_equiv_refl a))
    (bsign_mul_congr _ _ _ _ hd' (bsign_equiv_refl b)) (bsign_mul_nonneg_mono d a b h)

theorem bs6_mul_le_nn_right (k a b : BSignPair) (hk : bsign_le bsign_zero k)
    (h : bsign_le a b) : bsign_le (bsign_mul a k) (bsign_mul b k) := by
  rw [bsign_mul_comm a k, bsign_mul_comm b k]
  exact bs6_mul_le_nn_left k a b hk h

theorem bs6_iv_scale_nonneg_sound (k : BSignPair) (a : BS6Iv) (x : BSignPair)
    (hk : bsign_le bsign_zero k) (hx : BS6InIv a x) :
    BS6InIv (bs6_iv_scale_nn k a) (bsign_mul k x) :=
  ⟨bs6_mul_le_nn_left k _ _ hk hx.1, bs6_mul_le_nn_left k _ _ hk hx.2⟩

def bs6_iv_mul_raw (a b : BS6Iv) : BS6Iv := (bsign_mul a.1 b.1, bsign_mul a.2 b.2)

theorem bs6_iv_mul_nonneg_sound (a b : BS6Iv) (x y : BSignPair)
    (ha0 : bsign_le bsign_zero a.1) (hb0 : bsign_le bsign_zero b.1)
    (hx : BS6InIv a x) (hy : BS6InIv b y) :
    BS6InIv (bs6_iv_mul_raw a b) (bsign_mul x y) := by
  have hx0 : bsign_le bsign_zero x := bsign_le_trans _ _ _ ha0 hx.1
  have hy0 : bsign_le bsign_zero y := bsign_le_trans _ _ _ hb0 hy.1
  have ha20 : bsign_le bsign_zero a.2 := bsign_le_trans _ _ _ hx0 hx.2
  refine ⟨?_, ?_⟩
  · exact bsign_le_trans _ _ _ (bs6_mul_le_nn_right b.1 a.1 x hb0 hx.1)
      (bs6_mul_le_nn_left x b.1 y hx0 hy.1)
  · exact bsign_le_trans _ _ _ (bs6_mul_le_nn_right y x a.2 hy0 hx.2)
      (bs6_mul_le_nn_left a.2 y b.2 ha20 hy.2)

-- rescaled nonnegative interval multiplication soundness:
-- if lo * S <= a.1 * b.1 and a.2 * b.2 <= hi * S, then lo * S <= x * y <= hi * S
theorem bs6_iv_mul_nonneg_scaled_sound (S lo hi : BSignPair) (a b : BS6Iv) (x y : BSignPair)
    (ha0 : bsign_le bsign_zero a.1) (hb0 : bsign_le bsign_zero b.1)
    (hx : BS6InIv a x) (hy : BS6InIv b y)
    (hfl : bsign_le (bsign_mul lo S) (bsign_mul a.1 b.1))
    (hce : bsign_le (bsign_mul a.2 b.2) (bsign_mul hi S)) :
    bsign_le (bsign_mul lo S) (bsign_mul x y) ∧ bsign_le (bsign_mul x y) (bsign_mul hi S) := by
  have hraw := bs6_iv_mul_nonneg_sound a b x y ha0 hb0 hx hy
  exact ⟨bsign_le_trans _ _ _ hfl hraw.1, bsign_le_trans _ _ _ hraw.2 hce⟩

-- alternating / Euler-Maclaurin bracket:  P_even <= T <= P_odd  ==>  T in [lo, hi]
theorem bs6_alt_series_bracket_sound (lo hi Pe Po T : BSignPair)
    (h1 : bsign_le Pe T) (h2 : bsign_le T Po)
    (h3 : bsign_le lo Pe) (h4 : bsign_le Po hi) :
    BS6InIv (lo, hi) T :=
  ⟨bsign_le_trans _ _ _ h3 h1, bsign_le_trans _ _ _ h2 h4⟩

-- positive series with remainder:  S_partial + R,  0 <= R <= R_bound
theorem bs6_geom_series_pos_bracket_sound (lo hi Sp R Rb : BSignPair)
    (hR0 : bsign_le bsign_zero R) (hR : bsign_le R Rb)
    (hlo : bsign_le lo Sp) (hhi : bsign_le (bsign_add Sp Rb) hi) :
    BS6InIv (lo, hi) (bsign_add Sp R) := by
  refine ⟨?_, ?_⟩
  · have h := bsign_le_add_mono Sp Sp bsign_zero R (bsign_le_refl Sp) hR0
    rw [bsign_add_zero_right] at h
    exact bsign_le_trans _ _ _ hlo h
  · exact bsign_le_trans _ _ _ (bsign_le_add_mono Sp Sp R Rb (bsign_le_refl Sp) hR) hhi

-- ---------------------------------------------------------------------------
-- decidable order check with a COMPUTED slack witness; soundness never trusts the witness
-- ---------------------------------------------------------------------------
def bs6_le_diff (x y : BSignPair) : BBin := bs6_msub (badd y.pos x.neg) (badd x.pos y.neg)

def bs6_le_chk (x y : BSignPair) : BBit :=
  bs6_equiv_chk (bsign_add x (bsign_nonneg_of (bs6_le_diff x y))) y

theorem bs6_le_chk_sound {x y : BSignPair} (h : bs6_le_chk x y = BBit.b1) : bsign_le x y :=
  ⟨bs6_le_diff x y, bs6_equiv_chk_sound h⟩

def bs6_rat_chk (S : BSignPair) (iv : BS6Iv) (num den : BSignPair) : BBit :=
  band (bs6_le_chk (bsign_mul iv.1 den) (bsign_mul num S))
       (bs6_le_chk (bsign_mul num S) (bsign_mul iv.2 den))

theorem bs6_rat_floor_ceil_chk_sound (S : BSignPair) (iv : BS6Iv) (num den : BSignPair)
    (h : bs6_rat_chk S iv num den = BBit.b1) : BS6RatInIv S iv num den := by
  obtain ⟨c1, c2⟩ := bs6_band_sound _ _ h
  exact ⟨bs6_le_chk_sound c1, bs6_le_chk_sound c2⟩

-- ---------------------------------------------------------------------------
-- integer square-root brackets
-- ---------------------------------------------------------------------------
theorem bs6_not_one_le_zero : ¬ bsign_le bsign_one bsign_zero :=
  bsign_pos_not_le_zero BPos.one

theorem bs6_le_total (a b : BSignPair) : bsign_le a b ∨ bsign_le b a := by
  rcases bsign_trichotomy (bsign_add b (bsign_neg a)) with h0 | ⟨p, hp⟩ | ⟨p, hn⟩
  · refine Or.inl ⟨BBin.zero, ?_⟩
    unfold bsign_equiv bsign_add bsign_neg bsign_nonneg_of bsign_zero at *
    dsimp only at *
    bs6_ac at h0 ⊢
    first | exact h0 | exact h0.symm
  · refine Or.inl ⟨BBin.pos p, ?_⟩
    unfold bsign_equiv bsign_add bsign_neg bsign_nonneg_of at *
    dsimp only at *
    bs6_ac at hp ⊢
    first | exact hp | exact hp.symm
  · refine Or.inr ⟨BBin.pos p, ?_⟩
    unfold bsign_equiv bsign_add bsign_neg bsign_nonneg_of at *
    dsimp only at *
    bs6_ac at hn ⊢
    first | exact hn | exact hn.symm

-- strict square monotonicity:  0 <= a,  a + p ~ b  (p >= 1)  ==>  a*a + 1 <= b*b
theorem bs6_sq_strict (a b : BSignPair) (p : BPos) (ha : bsign_le bsign_zero a)
    (h : bsign_equiv (bsign_add a (bsign_nonneg_of (BBin.pos p))) b) :
    bsign_le (bsign_add (bsign_mul a a) bsign_one) (bsign_mul b b) := by
  have hb : bsign_equiv (bsign_mul b b)
      (bsign_mul (bsign_add a (bsign_nonneg_of (BBin.pos p))) (bsign_add a (bsign_nonneg_of (BBin.pos p)))) :=
    bsign_equiv_symm _ _ (bsign_mul_congr _ _ _ _ h h)
  have e : bsign_mul (bsign_add a (bsign_nonneg_of (BBin.pos p))) (bsign_add a (bsign_nonneg_of (BBin.pos p))) =
      bsign_add (bsign_mul a a) (bsign_add (bsign_add (bsign_mul a (bsign_nonneg_of (BBin.pos p)))
        (bsign_mul (bsign_nonneg_of (BBin.pos p)) a)) (bsign_mul (bsign_nonneg_of (BBin.pos p)) (bsign_nonneg_of (BBin.pos p)))) := by
    bs6_ring
  have hX : bsign_le bsign_zero (bsign_add (bsign_mul a (bsign_nonneg_of (BBin.pos p)))
        (bsign_mul (bsign_nonneg_of (BBin.pos p)) a)) := by
    have hpn : bsign_le bsign_zero (bsign_nonneg_of (BBin.pos p)) := bsign_zero_le_nonneg _
    have h1 := bs6_mul_le_nn_left a bsign_zero (bsign_nonneg_of (BBin.pos p)) ha hpn
    have h2 := bs6_mul_le_nn_right a bsign_zero (bsign_nonneg_of (BBin.pos p)) ha hpn
    rw [bsign_mul_zero_right] at h1
    rw [bsign_mul_zero_left] at h2
    have := bsign_le_add_mono _ _ _ _ h1 h2
    rw [bsign_add_zero_right] at this
    exact this
  have hpp : bsign_le bsign_one (bsign_mul (bsign_nonneg_of (BBin.pos p)) (bsign_nonneg_of (BBin.pos p))) := by
    rw [bsign_nonneg_mul]
    exact bsign_pos_ge_one (bpos_mul p p)
  have hsum : bsign_le bsign_one (bsign_add (bsign_add (bsign_mul a (bsign_nonneg_of (BBin.pos p)))
        (bsign_mul (bsign_nonneg_of (BBin.pos p)) a)) (bsign_mul (bsign_nonneg_of (BBin.pos p)) (bsign_nonneg_of (BBin.pos p)))) := by
    have h3 := bsign_le_add_mono _ _ _ _ hX (bsign_le_refl (bsign_mul (bsign_nonneg_of (BBin.pos p)) (bsign_nonneg_of (BBin.pos p))))
    rw [bsign_add_zero_left] at h3
    exact bsign_le_trans _ _ _ hpp h3
  have h4 := bsign_le_add_mono _ _ _ _ (bsign_le_refl (bsign_mul a a)) hsum
  rw [← e] at h4
  exact bsign_le_congr_both (bsign_equiv_refl _) (bsign_equiv_symm _ _ hb) h4

theorem bs6_add_zero_equiv (a : BSignPair) :
    bsign_equiv (bsign_add a (bsign_nonneg_of BBin.zero)) a := by
  unfold bsign_equiv bsign_add bsign_nonneg_of
  dsimp only
  rw [badd_zero_right, badd_zero_right]

theorem bs6_no_gap_add (Q pm : BSignPair) (hpm : bsign_le bsign_one pm)
    (h : bsign_le (bsign_add Q pm) Q) : False := by
  have h3 : bsign_le (bsign_add pm Q) (bsign_add bsign_zero Q) := by
    rw [bsign_add_zero_left, bsign_add_comm]
    exact h
  have h4 := bs6_le_cancel_add_right _ _ _ h3
  exact bs6_not_one_le_zero (bsign_le_trans _ _ _ hpm h4)

-- 0 <= r, lo*lo <= r*r  ==>  lo <= r
theorem bs6_ge_of_sq_le (lo r : BSignPair) (hr0 : bsign_le bsign_zero r)
    (hl : bsign_le (bsign_mul lo lo) (bsign_mul r r)) : bsign_le lo r := by
  rcases bs6_le_total lo r with h | h
  · exact h
  · rcases h with ⟨d, hd⟩
    cases d with
    | zero =>
      exact bs6_equiv_le (bsign_equiv_symm _ _
        (bsign_equiv_trans _ _ _ (bsign_equiv_symm _ _ (bs6_add_zero_equiv r)) hd))
    | pos p =>
      exfalso
      have h1 := bs6_sq_strict r lo p hr0 hd
      have h2 := bsign_le_trans _ _ _ h1 hl
      exact bs6_no_gap_add (bsign_mul r r) bsign_one (bsign_le_refl _) h2

-- 0 <= hi, r*r <= hi*hi  ==>  r <= hi
theorem bs6_le_of_sq_le (hi r : BSignPair) (hh0 : bsign_le bsign_zero hi)
    (hh : bsign_le (bsign_mul r r) (bsign_mul hi hi)) : bsign_le r hi := by
  rcases bs6_le_total r hi with h | h
  · exact h
  · rcases h with ⟨d, hd⟩
    cases d with
    | zero =>
      exact bs6_equiv_le (bsign_equiv_symm _ _
        (bsign_equiv_trans _ _ _ (bsign_equiv_symm _ _ (bs6_add_zero_equiv hi)) hd))
    | pos p =>
      exfalso
      have h1 := bs6_sq_strict hi r p hh0 hd
      have h2 := bsign_le_trans _ _ _ h1 hh
      exact bs6_no_gap_add (bsign_mul hi hi) bsign_one (bsign_le_refl _) h2

theorem bs6_isqrt_bracket_sound (lo hi r x : BSignPair)
    (hlo0 : bsign_le bsign_zero lo) (hlh : bsign_le lo hi) (hr0 : bsign_le bsign_zero r)
    (hl : bsign_le (bsign_mul lo lo) x) (hh : bsign_le x (bsign_mul hi hi))
    (hrx : bsign_equiv (bsign_mul r r) x) : BS6InIv (lo, hi) r := by
  have hh0 : bsign_le bsign_zero hi := bsign_le_trans _ _ _ hlo0 hlh
  refine ⟨?_, ?_⟩
  · exact bs6_ge_of_sq_le lo r hr0
      (bsign_le_congr_both (bsign_equiv_refl _) (bsign_equiv_symm _ _ hrx) hl)
  · exact bs6_le_of_sq_le hi r hh0
      (bsign_le_congr_both (bsign_equiv_symm _ _ hrx) (bsign_equiv_refl _) hh)

-- cleared-denominator inverse square root:  inv_lo^2 * pm <= S2 <= inv_hi^2 * pm,  r^2 * pm ~ S2,  pm >= 1
theorem bs6_inv_sqrt_bracket_sound (ilo ihi r pm S2 : BSignPair)
    (hpm : bsign_le bsign_one pm) (hlo0 : bsign_le bsign_zero ilo) (hlh : bsign_le ilo ihi)
    (hr0 : bsign_le bsign_zero r)
    (hl : bsign_le (bsign_mul (bsign_mul ilo ilo) pm) S2)
    (hh : bsign_le S2 (bsign_mul (bsign_mul ihi ihi) pm))
    (hrx : bsign_equiv (bsign_mul (bsign_mul r r) pm) S2) : BS6InIv (ilo, ihi) r := by
  have hpm0 : bsign_le bsign_zero pm :=
    bsign_le_trans _ _ _ (bsign_zero_le_nonneg bone) hpm
  have hih0 : bsign_le bsign_zero ihi := bsign_le_trans _ _ _ hlo0 hlh
  refine ⟨?_, ?_⟩
  · rcases bs6_le_total ilo r with h | h
    · exact h
    · rcases h with ⟨d, hd⟩
      cases d with
      | zero =>
        exact bs6_equiv_le (bsign_equiv_symm _ _
          (bsign_equiv_trans _ _ _ (bsign_equiv_symm _ _ (bs6_add_zero_equiv r)) hd))
      | pos p =>
        exfalso
        have h1 := bs6_sq_strict r ilo p hr0 hd
        have h2 := bs6_mul_le_nn_right pm _ _ hpm0 h1
        have e : bsign_mul (bsign_add (bsign_mul r r) bsign_one) pm =
            bsign_add (bsign_mul (bsign_mul r r) pm) pm := by
          rw [bsign_mul_add_right, bsign_mul_one_left]
        rw [e] at h2
        have h3 := bsign_le_trans _ _ _ h2 (bsign_le_trans _ _ _ hl (bs6_equiv_le (bsign_equiv_symm _ _ hrx)))
        exact bs6_no_gap_add _ pm hpm h3
  · rcases bs6_le_total r ihi with h | h
    · exact h
    · rcases h with ⟨d, hd⟩
      cases d with
      | zero =>
        exact bs6_equiv_le (bsign_equiv_symm _ _
          (bsign_equiv_trans _ _ _ (bsign_equiv_symm _ _ (bs6_add_zero_equiv ihi)) hd))
      | pos p =>
        exfalso
        have h1 := bs6_sq_strict ihi r p hih0 hd
        have h2 := bs6_mul_le_nn_right pm _ _ hpm0 h1
        have e : bsign_mul (bsign_add (bsign_mul ihi ihi) bsign_one) pm =
            bsign_add (bsign_mul (bsign_mul ihi ihi) pm) pm := by
          rw [bsign_mul_add_right, bsign_mul_one_left]
        rw [e] at h2
        have h3 := bsign_le_trans _ _ _ h2
          (bsign_le_trans _ _ _ (bs6_equiv_le hrx) hh)
        exact bs6_no_gap_add _ pm hpm h3

-- ============================================================================
-- SECTION 13: In-Lean Kernel Verification of Prime Powers, Inverse Sqrt,
--   Dirichlet Characters, Support Closure & Hurwitz `pi^4 / 6` (all plain `rfl`!)
-- ============================================================================

-- 1. Trial-division prime-power (von Mangoldt) table up to n <= 16 verified inside Lean 4:
def bs6_pp_expected : BS6PPList :=
  BS6PPList.cons bs6_c2 bs6_c2 bs6_c1
  (BS6PPList.cons bs6_c3 bs6_c3 bs6_c1
  (BS6PPList.cons bs6_c4 bs6_c2 bs6_c2
  (BS6PPList.cons bs6_c5 bs6_c5 bs6_c1
  (BS6PPList.cons bs6_c7 bs6_c7 bs6_c1
  (BS6PPList.cons bs6_c8 bs6_c2 bs6_c3
  (BS6PPList.cons bs6_c9 bs6_c3 bs6_c2
  (BS6PPList.cons bs6_c11 bs6_c11 bs6_c1
  (BS6PPList.cons bs6_c13 bs6_c13 bs6_c1
  (BS6PPList.cons bs6_c16 bs6_c2 bs6_c4 BS6PPList.nil)))))))))

theorem bs6_pp_table_ok : bs6_pp_table = bs6_pp_expected := rfl

-- 2. Cleared-denominator inverse square-root bracket verification across all prime powers:
def bs6_invsqrt_chk (n : BBin) : BBit :=
  let lo := bs6_nn (bs6_invsqrt_lo n)
  let hi := bs6_nn (bsucc (bs6_invsqrt_lo n))
  band (bs6_le_chk (bsign_mul (bsign_mul lo lo) (bs6_nn n)) (bsign_mul bs6_Sint_sp bs6_Sint_sp))
    (band (bs6_le_chk (bsign_mul bs6_Sint_sp bs6_Sint_sp) (bsign_mul (bsign_mul hi hi) (bs6_nn n)))
      (band (bs6_le_chk lo hi) (bs6_le_chk bsign_one (bs6_nn n))))

def bs6_invsqrt_pp_chk : BS6PPList → BBit
  | BS6PPList.nil => BBit.b1
  | BS6PPList.cons n _ _ rest => band (bs6_invsqrt_chk n) (bs6_invsqrt_pp_chk rest)

theorem bs6_invsqrt_table_ok : bs6_invsqrt_pp_chk bs6_pp_table = BBit.b1 := rfl

theorem bs6_invsqrt_entry_sound (n : BBin) (h : bs6_invsqrt_chk n = BBit.b1) (r : BSignPair)
    (hr0 : bsign_le bsign_zero r)
    (hrx : bsign_equiv (bsign_mul (bsign_mul r r) (bs6_nn n)) (bsign_mul bs6_Sint_sp bs6_Sint_sp)) :
    BS6InIv (bs6_invsqrt_iv n) r := by
  obtain ⟨c1, c2⟩ := bs6_band_sound _ _ h
  obtain ⟨c3, c4⟩ := bs6_band_sound _ _ c2
  obtain ⟨c5, c6⟩ := bs6_band_sound _ _ c4
  exact bs6_inv_sqrt_bracket_sound _ _ r (bs6_nn n) (bsign_mul bs6_Sint_sp bs6_Sint_sp)
    (bs6_le_chk_sound c6) (bsign_zero_le_nonneg _) (bs6_le_chk_sound c5) hr0
    (bs6_le_chk_sound c1) (bs6_le_chk_sound c3) hrx

-- 3. Executable primitive Dirichlet character verification (period, multiplicativity, parity, primitivity):
def bs6_chi_period_go (chi : BBin → BSignPair) (q : BBin) : BU → BBin → BBit
  | BU.z, _ => BBit.b1
  | BU.s f, n =>
      band (bs6_equiv_chk (chi n) (chi (badd n q)))
           (bs6_chi_period_go chi q f (bsucc n))

def bs6_chi_mult_row (chi : BBin → BSignPair) (m : BBin) : BU → BBin → BBit
  | BU.z, _ => BBit.b1
  | BU.s f, n =>
      band (bs6_equiv_chk (chi (bmul m n)) (bsign_mul (chi m) (chi n)))
           (bs6_chi_mult_row chi m f (bsucc n))

def bs6_chi_mult_grid (chi : BBin → BSignPair) (cnt : BU) : BU → BBin → BBit
  | BU.z, _ => BBit.b1
  | BU.s f, m =>
      band (bs6_chi_mult_row chi m cnt bone)
           (bs6_chi_mult_grid chi cnt f (bsucc m))

def bs6_chi_full_chk (fam : BS6Fam) (prim_witness : BBin) : BBit :=
  let par_target := match fam.a with
    | BBit.b0 => bsign_one
    | BBit.b1 => bsign_neg1
  band (bs6_chi_period_go fam.chi fam.q (bs6_bu_of bs6_c12) bone)
    (band (bs6_chi_mult_grid fam.chi (bs6_bu_of bs6_c10) (bs6_bu_of bs6_c10) bone)
      (band (bs6_equiv_chk (fam.chi (bs6_msub fam.q bone)) par_target)
        (band (bs6_equiv_chk (fam.chi bone) bsign_one)
              (bs6_equiv_chk (fam.chi prim_witness) bsign_neg1))))

theorem bs6_chi_m3_valid : bs6_chi_full_chk bs6_fam_m3 bs6_c2 = BBit.b1 := rfl
theorem bs6_chi_m4_valid : bs6_chi_full_chk bs6_fam_m4 bs6_c3 = BBit.b1 := rfl
theorem bs6_chi_5_valid  : bs6_chi_full_chk bs6_fam_5  bs6_c2 = BBit.b1 := rfl

-- 4. B-spline support closure: (N + 1) * S_int <= H * (ln 17).1 => 0 omitted prime powers!
def bs6_support_chk (H N : BBin) : BBit :=
  bs6_le_chk (bsign_mul (bs6_nn (bsucc N)) bs6_Sint_sp)
    (bsign_mul (bs6_nn H) (bs6_ln_int (bsucc bs6_NMAX)).1)

-- 5. Exact cancellation of divergent 1/alpha, 1/alpha^2 Laplace moments:
def bs6_pmom_go (d : BBin) (e : BU) : BS6ComboList → BSignPair
  | BS6ComboList.nil => bsign_zero
  | BS6ComboList.cons sg ck k rest =>
      let z := bs6_norm (bs6_sval d sg k)
      let tl := bs6_pmom_go d e rest
      match z.pos with
      | BBin.pos _ => tl
      | BBin.zero => bsign_add (bsign_mul ck (bs6_nn (bs6_bpow z.neg e))) tl

def bs6_pmom_expect (d : BBin) : BBin :=
  match d with
  | BBin.zero => bs6_c8
  | BBin.pos p =>
      match p with
      | BPos.one => bs6_c2
      | BPos.x0 _ => BBin.zero
      | BPos.x1 _ => BBin.zero

def bs6_lagdata_chk_d (d : BBin) : BBit :=
  band (bs6_equiv_chk (bs6_pmom_go d (bs6_bu_of bs6_c3) bs6_combos) (bs6_nn (bs6_pmom_expect d)))
       (bs6_equiv_chk (bs6_pmom_go d (bs6_bu_of bs6_c2) bs6_combos) bsign_zero)

def bs6_lagdata_chk_go : BU → BBin → BBit
  | BU.z, _ => BBit.b1
  | BU.s f, d => band (bs6_lagdata_chk_d d) (bs6_lagdata_chk_go f (bsucc d))

def bs6_lagdata_chk (N : BBin) : BBit := bs6_lagdata_chk_go (bs6_bu_of N) BBin.zero

-- 6. Geometric tail ratio y^4 <= 2/3 & Hurwitz identity S_4(0) + S_4(1) = pi^4 / 6:
def bs6_Zratio_chk (H : BBin) : BBit :=
  bs6_le_chk (bsign_mul (bs6_nn bs6_c3) (bs6_ivpow (bs6_y H) (bs6_bu_of bs6_c4)).2)
    (bsign_mul (bs6_nn bs6_c2) bs6_Sint_sp)

def bs6_hur_pi4_chk : BBit :=
  bs6_strict_iv (bs6_iv_add (bs6_hurwitz (bs6_bu_of bs6_c4) BBit.b0) (bs6_hurwitz (bs6_bu_of bs6_c4) BBit.b1)) (fun tot =>
    bs6_strict_iv bs6_pi (fun pi =>
      bs6_strict_iv (bs6_iv_mulnn pi pi) (fun p2 =>
        bs6_strict_iv (bs6_iv_mulnn p2 p2) (fun p4 =>
          bs6_strict_iv (bs6_iv_divint p4 bs6_c6) (fun rhs =>
            band (bs6_le_chk tot.1 rhs.2) (bs6_le_chk rhs.1 tot.2))))))

theorem bs6_ln2_wf_ok       : bs6_iv_wf bs6_ln2 = BBit.b1 := rfl
theorem bs6_pi_wf_ok        : bs6_iv_wf bs6_pi = BBit.b1 := rfl
theorem bs6_lnpi_wf_ok      : bs6_iv_wf bs6_lnpi = BBit.b1 := rfl
theorem bs6_gamma_wf_ok     : bs6_iv_wf bs6_gamma = BBit.b1 := rfl
theorem bs6_hur_pi4_ok      : bs6_hur_pi4_chk = BBit.b1 := rfl
theorem bs6_support_h4n4_ok : bs6_support_chk bs6_c4 bs6_c4 = BBit.b1 := rfl
theorem bs6_support_h3n6_ok : bs6_support_chk bs6_c3 bs6_c6 = BBit.b1 := rfl
theorem bs6_lagdata_h4n4_ok : bs6_lagdata_chk bs6_c4 = BBit.b1 := rfl
theorem bs6_lagdata_h3n6_ok : bs6_lagdata_chk bs6_c6 = BBit.b1 := rfl
theorem bs6_Zratio_h4_ok    : bs6_Zratio_chk bs6_c4 = BBit.b1 := rfl
theorem bs6_Zratio_h3_ok    : bs6_Zratio_chk bs6_c3 = BBit.b1 := rfl

def s6q0 : BPos → BPos := BPos.x0
def s6q1 : BPos → BPos := BPos.x1
def s6p (p : BPos) : BSignPair := bsign_nonneg_of (BBin.pos p)
def s6n (p : BPos) : BSignPair := bsign_neg (bsign_nonneg_of (BBin.pos p))
def s6zz : BSignPair := ⟨BBin.zero, BBin.zero⟩
def s6zp (p : BPos) : BSignPair := ⟨BBin.pos p, BBin.zero⟩
def s6zn (q : BPos) : BSignPair := ⟨BBin.zero, BBin.pos q⟩

theorem bs6_eq_tr {α : Type} {a b c : α} (h1 : a = b) (h2 : b = c) : a = c :=
  @Eq.rec α b (fun x _ => a = x) h1 c h2

theorem bs6_eq_sym {α : Type} {a b : α} (h : a = b) : b = a :=
  @Eq.rec α a (fun x _ => x = a) rfl b h

theorem bs6_eq_cg {α β : Type} (f : α → β) {a b : α} (h : a = b) : f a = f b :=
  @Eq.rec α a (fun x _ => f a = f x) rfl b h

def s6_ln2_v : BS6Iv := ((s6zp (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one)))))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one)))))))))))))))))))))))))))))))))
def s6_ln3_v : BS6Iv := ((s6zp (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))))))))))))))))
def s6_pi_v : BS6Iv := ((s6zp (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 BPos.one)))))))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 BPos.one)))))))))))))))))))))))))))))))))))
def s6_lnpi_v : BS6Iv := ((s6zp (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one))))))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one))))))))))))))))))))))))))))))))))
def s6_gamma_v : BS6Iv := ((s6zp (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one)))))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one)))))))))))))))))))))))))))))))))
def s6_psi0_v : BS6Iv := ((s6zn (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))))))))))))))))), (s6zn (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))))))))))))))))))
def s6_psi1_v : BS6Iv := ((s6zn (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))))))))))))))), (s6zn (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))))))))))))))))
def s6_cond_m3_v : BS6Iv := ((s6zn (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 BPos.one)))))))))))))))))))))))))))), (s6zn (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 BPos.one)))))))))))))))))))))))))))))
def s6_cond_m4_v : BS6Iv := ((s6zp (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 BPos.one)))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 BPos.one)))))))))))))))))))))))))))))))
def s6_cond_5_v : BS6Iv := ((s6zp (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 BPos.one))))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 BPos.one))))))))))))))))))))))))))))))))
def s6_S3a0_v : BS6Iv := ((s6zp (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one)))))))))))))))))))))))))))))))))))), (s6zp (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one)))))))))))))))))))))))))))))))))))))
def s6_S3a1_v : BS6Iv := ((s6zp (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one))))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one))))))))))))))))))))))))))))))))
def s6_S4a0_v : BS6Iv := ((s6zp (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))))))))))))))))))))
def s6_S4a1_v : BS6Iv := ((s6zp (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 BPos.one)))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 BPos.one)))))))))))))))))))))))))))))))
def s6_sup4_v : BSignPair := (s6zp (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one)))))))))))))))))))))))))))))))))))
def s6_sup6_v : BSignPair := (s6zp (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 BPos.one)))))))))))))))))))))))))))))))))))
def s6_twoS_v : BSignPair := (s6zp (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))))))))))))))))
def s6_Zh4a0_v : BS6IvList := (BS6IvList.cons ((s6zp (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 BPos.one)))))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 BPos.one))))))))))))))))))))))))))))))))) (BS6IvList.cons ((s6zp (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one)))))))))))))))))))))))))))))))), (s6zp (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one))))))))))))))))))))))))))))))))) (BS6IvList.cons ((s6zp (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one)))))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one))))))))))))))))))))))))))))))))) (BS6IvList.cons ((s6zp (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one))))))))))))))))))))))))))))))))) (BS6IvList.cons ((s6zp (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one)))))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))))))))))))))) BS6IvList.nil)))))
def s6_Zh4a1_v : BS6IvList := (BS6IvList.cons ((s6zp (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one)))))))))))))))))))))))))), (s6zp (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))))))))) (BS6IvList.cons ((s6zp (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one))))))))))))))))))))))))), (s6zp (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one)))))))))))))))))))))))))) (BS6IvList.cons ((s6zp (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))))))), (s6zp (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one)))))))))))))))))))))))))) (BS6IvList.cons ((s6zp (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one)))))))))))))))))))))))), (s6zp (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one))))))))))))))))))))))))) (BS6IvList.cons ((s6zp (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 BPos.one))))))))))))))))))))))), (s6zp (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 BPos.one)))))))))))))))))))))))) BS6IvList.nil)))))
def s6_Zh3a0_v : BS6IvList := (BS6IvList.cons ((s6zp (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one)))))))))))))))))))))))))))))))), (s6zp (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one))))))))))))))))))))))))))))))))) (BS6IvList.cons ((s6zp (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one)))))))))))))))))))))))))))))))), (s6zp (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one))))))))))))))))))))))))))))))))) (BS6IvList.cons ((s6zp (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))))))))))))))))))))))))))))), (s6zp (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one))))))))))))))))))))))))))))))))) (BS6IvList.cons ((s6zp (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one)))))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))))))))))))))) (BS6IvList.cons ((s6zp (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one))))))))))))))))))))))))))))))), (s6zp (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one)))))))))))))))))))))))))))))))) (BS6IvList.cons ((s6zp (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 BPos.one))))))))))))))))))))))))))))))), (s6zp (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 BPos.one)))))))))))))))))))))))))))))))) (BS6IvList.cons ((s6zp (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one))))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))))))))))))))))))))))))))))) BS6IvList.nil)))))))
def s6_Zh3a1_v : BS6IvList := (BS6IvList.cons ((s6zp (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 BPos.one))))))))))))))))))))))))), (s6zp (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 BPos.one)))))))))))))))))))))))))) (BS6IvList.cons ((s6zp (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one))))))))))))))))))))))))), (s6zp (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one)))))))))))))))))))))))))) (BS6IvList.cons ((s6zp (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one)))))))))))))))))))))))), (s6zp (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one))))))))))))))))))))))))) (BS6IvList.cons ((s6zp (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one))))))))))))))))))))))), (s6zp (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one)))))))))))))))))))))))) (BS6IvList.cons ((s6zp (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))))), (s6zp (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one)))))))))))))))))))))))) (BS6IvList.cons ((s6zp (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one)))))))))))))))))))))), (s6zp (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one))))))))))))))))))))))) (BS6IvList.cons ((s6zp (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one))))))))))))))))))))), (s6zp (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one)))))))))))))))))))))) BS6IvList.nil)))))))
def s6_pps_h4n4_m4_v : BS6PPEvalList := (BS6PPEvalList.cons (BBin.pos (s6q1 BPos.one)) ((s6zp (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one)))))))))))))))))))))))))))))))))))) ((s6zp (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one)))))))))))))))))))))))))))))))), (s6zp (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one))))))))))))))))))))))))))))))))) (s6zn BPos.one) BS6PPEvalList.nil)
def s6_pps_h4n4_m3_v : BS6PPEvalList := (BS6PPEvalList.cons (BBin.pos (s6q0 BPos.one)) ((s6zp (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one)))))))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one))))))))))))))))))))))))))))))))))) ((s6zp (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 BPos.one))))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 BPos.one)))))))))))))))))))))))))))))))) (s6zn BPos.one) BS6PPEvalList.nil)
def s6_pps_h4n4_5_v : BS6PPEvalList := (BS6PPEvalList.cons (BBin.pos (s6q0 BPos.one)) ((s6zp (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one)))))))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one))))))))))))))))))))))))))))))))))) ((s6zp (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 BPos.one))))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 BPos.one)))))))))))))))))))))))))))))))) (s6zn BPos.one) (BS6PPEvalList.cons (BBin.pos (s6q1 BPos.one)) ((s6zp (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one)))))))))))))))))))))))))))))))))))) ((s6zp (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one)))))))))))))))))))))))))))))))), (s6zp (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one))))))))))))))))))))))))))))))))) (s6zn BPos.one) BS6PPEvalList.nil))
def s6_pps_h3n6_m4_v : BS6PPEvalList := (BS6PPEvalList.cons (BBin.pos (s6q1 BPos.one)) ((s6zp (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 BPos.one)))))))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 BPos.one))))))))))))))))))))))))))))))))))) ((s6zp (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one)))))))))))))))))))))))))))))))), (s6zp (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one))))))))))))))))))))))))))))))))) (s6zn BPos.one) (BS6PPEvalList.cons (BBin.pos (s6q1 (s6q0 BPos.one))) ((s6zp (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one))))))))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))))))))))))))))))))))))))))))))) ((s6zp (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 BPos.one)))))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 BPos.one))))))))))))))))))))))))))))))))) (s6zp BPos.one) (BS6PPEvalList.cons (BBin.pos (s6q1 (s6q1 BPos.one))) ((s6zp (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 BPos.one))))))))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 BPos.one)))))))))))))))))))))))))))))))))))) ((s6zp (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 BPos.one)))))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 BPos.one))))))))))))))))))))))))))))))))) (s6zn BPos.one) (BS6PPEvalList.cons (BBin.pos (s6q1 (s6q0 (s6q0 BPos.one)))) ((s6zp (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 BPos.one))))))))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 BPos.one)))))))))))))))))))))))))))))))))))) ((s6zp (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 BPos.one))))))))))))))))))))))))))))))), (s6zp (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 BPos.one)))))))))))))))))))))))))))))))) (s6zp BPos.one) BS6PPEvalList.nil))))
def s6_pps_h3n6_m3_v : BS6PPEvalList := (BS6PPEvalList.cons (BBin.pos (s6q0 BPos.one)) ((s6zp (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one)))))))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))))))))))))))))) ((s6zp (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 BPos.one))))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 BPos.one)))))))))))))))))))))))))))))))) (s6zn BPos.one) (BS6PPEvalList.cons (BBin.pos (s6q0 (s6q0 BPos.one))) ((s6zp (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one)))))))))))))))))))))))))))))))))))) ((s6zp (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one))))))))))))))))))))))))))))))), (s6zp (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one)))))))))))))))))))))))))))))))) (s6zp BPos.one) (BS6PPEvalList.cons (BBin.pos (s6q1 (s6q0 BPos.one))) ((s6zp (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one))))))))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))))))))))))))))))))))))))))))))) ((s6zp (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 BPos.one)))))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 BPos.one))))))))))))))))))))))))))))))))) (s6zn BPos.one) (BS6PPEvalList.cons (BBin.pos (s6q1 (s6q1 BPos.one))) ((s6zp (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 BPos.one))))))))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 BPos.one)))))))))))))))))))))))))))))))))))) ((s6zp (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 BPos.one)))))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 BPos.one))))))))))))))))))))))))))))))))) (s6zp BPos.one) (BS6PPEvalList.cons (BBin.pos (s6q0 (s6q0 (s6q0 BPos.one)))) ((s6zp (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one))))))))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one)))))))))))))))))))))))))))))))))))) ((s6zp (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 BPos.one)))))))))))))))))))))))))))))), (s6zp (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 BPos.one))))))))))))))))))))))))))))))) (s6zn BPos.one) BS6PPEvalList.nil)))))
def s6_pps_h3n6_5_v : BS6PPEvalList := (BS6PPEvalList.cons (BBin.pos (s6q0 BPos.one)) ((s6zp (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one)))))))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))))))))))))))))) ((s6zp (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 BPos.one))))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 BPos.one)))))))))))))))))))))))))))))))) (s6zn BPos.one) (BS6PPEvalList.cons (BBin.pos (s6q1 BPos.one)) ((s6zp (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 BPos.one)))))))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 BPos.one))))))))))))))))))))))))))))))))))) ((s6zp (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one)))))))))))))))))))))))))))))))), (s6zp (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one))))))))))))))))))))))))))))))))) (s6zn BPos.one) (BS6PPEvalList.cons (BBin.pos (s6q0 (s6q0 BPos.one))) ((s6zp (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one)))))))))))))))))))))))))))))))))))) ((s6zp (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one))))))))))))))))))))))))))))))), (s6zp (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one)))))))))))))))))))))))))))))))) (s6zp BPos.one) (BS6PPEvalList.cons (BBin.pos (s6q1 (s6q1 BPos.one))) ((s6zp (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 BPos.one))))))))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 BPos.one)))))))))))))))))))))))))))))))))))) ((s6zp (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 BPos.one)))))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 BPos.one))))))))))))))))))))))))))))))))) (s6zn BPos.one) (BS6PPEvalList.cons (BBin.pos (s6q0 (s6q0 (s6q0 BPos.one)))) ((s6zp (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one))))))))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one)))))))))))))))))))))))))))))))))))) ((s6zp (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 BPos.one)))))))))))))))))))))))))))))), (s6zp (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 BPos.one))))))))))))))))))))))))))))))) (s6zn BPos.one) (BS6PPEvalList.cons (BBin.pos (s6q1 (s6q0 (s6q0 BPos.one)))) ((s6zp (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 BPos.one))))))))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 BPos.one)))))))))))))))))))))))))))))))))))) ((s6zp (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 BPos.one))))))))))))))))))))))))))))))), (s6zp (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 BPos.one)))))))))))))))))))))))))))))))) (s6zp BPos.one) BS6PPEvalList.nil))))))
def s6_lags32_h4n4_m4_v : BS6IvList := (BS6IvList.cons ((s6zp (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))))))))))))))))))))))))))), (s6zp (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one))))))))))))))))))))))))))))))) (BS6IvList.cons ((s6zn (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one)))))))))))))))))))))))))))), (s6zn (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one))))))))))))))))))))))))))))) (BS6IvList.cons ((s6zn (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one)))))))))))))))))))))))))))), (s6zn (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one))))))))))))))))))))))))))))) (BS6IvList.cons ((s6zn (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one))))))))))))))))))))))))))), (s6zn (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one)))))))))))))))))))))))))))) BS6IvList.nil))))
def s6_lags32_h4n4_m3_v : BS6IvList := (BS6IvList.cons ((s6zp (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 BPos.one))))))))))))))))))))))))))))), (s6zp (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 BPos.one)))))))))))))))))))))))))))))) (BS6IvList.cons ((s6zn (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 BPos.one)))))))))))))))))))))))))))), (s6zn (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 BPos.one))))))))))))))))))))))))))))) (BS6IvList.cons ((s6zn (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))))))))), (s6zn (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one)))))))))))))))))))))))))))) (BS6IvList.cons ((s6zp (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one)))))))))))))))))))))))))))), (s6zp (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one))))))))))))))))))))))))))))) BS6IvList.nil))))
def s6_lags32_h4n4_5_v : BS6IvList := (BS6IvList.cons ((s6zp (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))))))))))))))))))))))))))), (s6zp (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one))))))))))))))))))))))))))))))) (BS6IvList.cons ((s6zn (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))))))))))), (s6zn (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one)))))))))))))))))))))))))))))) (BS6IvList.cons ((s6zn (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one)))))))))))))))))))))))))))), (s6zn (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one))))))))))))))))))))))))))))) (BS6IvList.cons ((s6zp (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 BPos.one))))))))))))))))))))))))))), (s6zp (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 BPos.one)))))))))))))))))))))))))))) BS6IvList.nil))))
def s6_lags32_h3n6_m4_v : BS6IvList := (BS6IvList.cons ((s6zp (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one)))))))))))))))))))))))))))))), (s6zp (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one))))))))))))))))))))))))))))))) (BS6IvList.cons ((s6zn (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one))))))))))))))))))))))))))))), (s6zn (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one)))))))))))))))))))))))))))))) (BS6IvList.cons ((s6zn (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one)))))))))))))))))))))))))))), (s6zn (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one))))))))))))))))))))))))))))) (BS6IvList.cons ((s6zp (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one))))))))))))))))))))))))))))), (s6zp (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one)))))))))))))))))))))))))))))) (BS6IvList.cons ((s6zn (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 BPos.one))))))))))))))))))))))))), (s6zn (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 BPos.one)))))))))))))))))))))))))) (BS6IvList.cons ((s6zn (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 BPos.one))))))))))))))))))))))))))))), (s6zn (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 BPos.one)))))))))))))))))))))))))))))) BS6IvList.nil))))))
def s6_lags32_h3n6_m3_v : BS6IvList := (BS6IvList.cons ((s6zp (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one))))))))))))))))))))))))))))), (s6zp (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one)))))))))))))))))))))))))))))) (BS6IvList.cons ((s6zn (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))))))))))), (s6zn (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one)))))))))))))))))))))))))))))) (BS6IvList.cons ((s6zp (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one)))))))))))))))))))))))))))), (s6zp (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one))))))))))))))))))))))))))))) (BS6IvList.cons ((s6zn (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one)))))))))))))))))))))))))), (s6zn (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))))))))) (BS6IvList.cons ((s6zn (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 BPos.one))))))))))))))))))))))))))), (s6zn (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 BPos.one)))))))))))))))))))))))))))) (BS6IvList.cons ((s6zp (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 BPos.one)))))))))))))))))))))))))))), (s6zp (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 BPos.one))))))))))))))))))))))))))))) BS6IvList.nil))))))
def s6_lags32_h3n6_5_v : BS6IvList := (BS6IvList.cons ((s6zp (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one)))))))))))))))))))))))))))))), (s6zp (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))))))))))))) (BS6IvList.cons ((s6zn (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one))))))))))))))))))))))))))))), (s6zn (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one)))))))))))))))))))))))))))))) (BS6IvList.cons ((s6zp (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one)))))))))))))))))))))))), (s6zp (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one))))))))))))))))))))))))) (BS6IvList.cons ((s6zp (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))))))))))), (s6zp (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one)))))))))))))))))))))))))))))) (BS6IvList.cons ((s6zn (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))))))))))), (s6zn (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one)))))))))))))))))))))))))))))) (BS6IvList.cons ((s6zn (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one)))))))))))))))))))))))))), (s6zn (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one))))))))))))))))))))))))))) BS6IvList.nil))))))
def s6_lags_h4n4_m4_v : BS6IvList := (BS6IvList.cons ((s6zp (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))))))))))))))))))), (s6zp (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one))))))))))))))))))))))) (BS6IvList.cons ((s6zn (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one)))))))))))))))))))), (s6zn (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one))))))))))))))))))))) (BS6IvList.cons ((s6zn (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one)))))))))))))))))))), (s6zn (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one))))))))))))))))))))) (BS6IvList.cons ((s6zn (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one))))))))))))))))))), (s6zn (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one)))))))))))))))))))) BS6IvList.nil))))
def s6_lags_h4n4_m3_v : BS6IvList := (BS6IvList.cons ((s6zp (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 BPos.one))))))))))))))))))))), (s6zp (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 BPos.one)))))))))))))))))))))) (BS6IvList.cons ((s6zn (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 BPos.one)))))))))))))))))))), (s6zn (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 BPos.one))))))))))))))))))))) (BS6IvList.cons ((s6zn (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))), (s6zn (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one)))))))))))))))))))) (BS6IvList.cons ((s6zp (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one)))))))))))))))))))), (s6zp (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one))))))))))))))))))))) BS6IvList.nil))))
def s6_lags_h4n4_5_v : BS6IvList := (BS6IvList.cons ((s6zp (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))))))))))))))))))), (s6zp (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one))))))))))))))))))))))) (BS6IvList.cons ((s6zn (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))), (s6zn (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one)))))))))))))))))))))) (BS6IvList.cons ((s6zn (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one)))))))))))))))))))), (s6zn (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one))))))))))))))))))))) (BS6IvList.cons ((s6zp (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 BPos.one))))))))))))))))))), (s6zp (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 BPos.one)))))))))))))))))))) BS6IvList.nil))))
def s6_lags_h3n6_m4_v : BS6IvList := (BS6IvList.cons ((s6zp (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one)))))))))))))))))))))), (s6zp (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one))))))))))))))))))))))) (BS6IvList.cons ((s6zn (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one))))))))))))))))))))), (s6zn (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one)))))))))))))))))))))) (BS6IvList.cons ((s6zn (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one)))))))))))))))))))), (s6zn (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one))))))))))))))))))))) (BS6IvList.cons ((s6zp (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one))))))))))))))))))))), (s6zp (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one)))))))))))))))))))))) (BS6IvList.cons ((s6zn (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 BPos.one))))))))))))))))), (s6zn (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 BPos.one)))))))))))))))))) (BS6IvList.cons ((s6zn (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 BPos.one))))))))))))))))))))), (s6zn (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 BPos.one)))))))))))))))))))))) BS6IvList.nil))))))
def s6_lags_h3n6_m3_v : BS6IvList := (BS6IvList.cons ((s6zp (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one))))))))))))))))))))), (s6zp (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one)))))))))))))))))))))) (BS6IvList.cons ((s6zn (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))), (s6zn (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one)))))))))))))))))))))) (BS6IvList.cons ((s6zp (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one)))))))))))))))))))), (s6zp (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one))))))))))))))))))))) (BS6IvList.cons ((s6zn (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one)))))))))))))))))), (s6zn (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))) (BS6IvList.cons ((s6zn (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 BPos.one))))))))))))))))))), (s6zn (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 BPos.one)))))))))))))))))))) (BS6IvList.cons ((s6zp (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 BPos.one)))))))))))))))))))), (s6zp (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 BPos.one))))))))))))))))))))) BS6IvList.nil))))))
def s6_lags_h3n6_5_v : BS6IvList := (BS6IvList.cons ((s6zp (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one)))))))))))))))))))))), (s6zp (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))))) (BS6IvList.cons ((s6zn (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one))))))))))))))))))))), (s6zn (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one)))))))))))))))))))))) (BS6IvList.cons ((s6zp (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one)))))))))))))))), (s6zp (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one))))))))))))))))) (BS6IvList.cons ((s6zp (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))), (s6zp (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one)))))))))))))))))))))) (BS6IvList.cons ((s6zn (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))), (s6zn (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one)))))))))))))))))))))) (BS6IvList.cons ((s6zn (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one)))))))))))))))))), (s6zn (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one))))))))))))))))))) BS6IvList.nil))))))

theorem s6_ln2_st {α : Type} (k : BS6Iv → α) : bs6_strict_iv bs6_ln2 k = k s6_ln2_v := rfl
theorem s6_ln3_st {α : Type} (k : BS6Iv → α) : bs6_strict_iv (bs6_ln_int_with s6_ln2_v bs6_c3) k = k s6_ln3_v := rfl
theorem s6_pi_st {α : Type} (k : BS6Iv → α) : bs6_strict_iv bs6_pi k = k s6_pi_v := rfl
theorem s6_lnpi_st {α : Type} (k : BS6Iv → α) : bs6_strict_iv (bs6_lnpi_with s6_ln2_v s6_pi_v) k = k s6_lnpi_v := rfl
theorem s6_gamma_st {α : Type} (k : BS6Iv → α) : bs6_strict_iv (bs6_gamma_with s6_ln2_v) k = k s6_gamma_v := rfl
theorem s6_psi0_st {α : Type} (k : BS6Iv → α) : bs6_strict_iv (bs6_psi_with s6_ln2_v s6_pi_v s6_gamma_v BBit.b0) k = k s6_psi0_v := rfl
theorem s6_psi1_st {α : Type} (k : BS6Iv → α) : bs6_strict_iv (bs6_psi_with s6_ln2_v s6_pi_v s6_gamma_v BBit.b1) k = k s6_psi1_v := rfl
theorem s6_cond_m3_st {α : Type} (k : BS6Iv → α) : bs6_strict_iv (bs6_iv_sub (bs6_ln_prime_fast s6_ln2_v s6_ln3_v bs6_c3) s6_lnpi_v) k = k s6_cond_m3_v := rfl
theorem s6_cond_m4_st {α : Type} (k : BS6Iv → α) : bs6_strict_iv (bs6_iv_sub (bs6_ln_prime_fast s6_ln2_v s6_ln3_v bs6_c4) s6_lnpi_v) k = k s6_cond_m4_v := rfl
theorem s6_cond_5_st {α : Type} (k : BS6Iv → α) : bs6_strict_iv (bs6_iv_sub (bs6_ln_prime_fast s6_ln2_v s6_ln3_v bs6_c5) s6_lnpi_v) k = k s6_cond_5_v := rfl
theorem s6_S3a0_st {α : Type} (k : BS6Iv → α) : bs6_strict_iv (bs6_hurwitz (bs6_bu_of bs6_c3) BBit.b0) k = k s6_S3a0_v := rfl
theorem s6_S3a1_st {α : Type} (k : BS6Iv → α) : bs6_strict_iv (bs6_hurwitz (bs6_bu_of bs6_c3) BBit.b1) k = k s6_S3a1_v := rfl
theorem s6_S4a0_st {α : Type} (k : BS6Iv → α) : bs6_strict_iv (bs6_hurwitz (bs6_bu_of bs6_c4) BBit.b0) k = k s6_S4a0_v := rfl
theorem s6_S4a1_st {α : Type} (k : BS6Iv → α) : bs6_strict_iv (bs6_hurwitz (bs6_bu_of bs6_c4) BBit.b1) k = k s6_S4a1_v := rfl
theorem s6_sup4_st {α : Type} (k : BSignPair → α) : bs6_strict_sp (bsign_mul (bs6_nn (bsucc bs6_c4)) bs6_Sint_sp) k = k s6_sup4_v := rfl
theorem s6_sup6_st {α : Type} (k : BSignPair → α) : bs6_strict_sp (bsign_mul (bs6_nn (bsucc bs6_c6)) bs6_Sint_sp) k = k s6_sup6_v := rfl
theorem s6_twoS_st {α : Type} (k : BSignPair → α) : bs6_strict_sp (bsign_mul (bs6_nn bs6_c2) bs6_Sint_sp) k = k s6_twoS_v := rfl
theorem s6_Zh4a0_st {α : Type} (k : BS6IvList → α) : bs6_strict_ivs (bs6_Z_list bs6_c4 BBit.b0 (bs6_bu_of (bsucc bs6_c4))) k = k s6_Zh4a0_v := rfl
theorem s6_Zh4a1_st {α : Type} (k : BS6IvList → α) : bs6_strict_ivs (bs6_Z_list bs6_c4 BBit.b1 (bs6_bu_of (bsucc bs6_c4))) k = k s6_Zh4a1_v := rfl
theorem s6_Zh3a0_st {α : Type} (k : BS6IvList → α) : bs6_strict_ivs (bs6_Z_list bs6_c3 BBit.b0 (bs6_bu_of (bsucc bs6_c6))) k = k s6_Zh3a0_v := rfl
theorem s6_Zh3a1_st {α : Type} (k : BS6IvList → α) : bs6_strict_ivs (bs6_Z_list bs6_c3 BBit.b1 (bs6_bu_of (bsucc bs6_c6))) k = k s6_Zh3a1_v := rfl

def s6_h4n4_m4_M : BMat := (BMat.mcons (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))))))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one)))))))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one)))))))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one))))))))))))))))))) BVec.vnil)))) (BMat.mcons (BVec.vcons (s6n (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one)))))))))))))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))))))))))))))))))) (BVec.vcons (s6n (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one)))))))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one)))))))))))))))))))) BVec.vnil)))) (BMat.mcons (BVec.vcons (s6n (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one)))))))))))))))))))) (BVec.vcons (s6n (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one)))))))))))))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))))))))))))))))))) (BVec.vcons (s6n (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one)))))))))))))))))))) BVec.vnil)))) (BMat.mcons (BVec.vcons (s6n (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one))))))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one)))))))))))))))))))) (BVec.vcons (s6n (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one)))))))))))))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))))))))))))))))))) BVec.vnil)))) BMat.mnil))))
def s6_h4n4_m4_E : BMat := (BMat.mcons (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 BPos.one))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 BPos.one)))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one)))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one)))))))))) BVec.vnil)))) (BMat.mcons (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 BPos.one)))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 BPos.one))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 BPos.one))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))) BVec.vnil)))) (BMat.mcons (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one)))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 BPos.one))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 BPos.one))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 BPos.one)))))))))) BVec.vnil)))) (BMat.mcons (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one)))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 BPos.one)))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 BPos.one))))))))) BVec.vnil)))) BMat.mnil))))
def s6_h4n4_m4_SL : BMat := (BMat.mcons (BVec.vcons (s6p BPos.one) (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one)))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))) (BVec.vcons bsign_zero BVec.vnil)))) (BMat.mcons (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one)))))))))) (BVec.vcons (s6p BPos.one) (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one))))))))))) BVec.vnil)))) (BMat.mcons (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))) (BVec.vcons bsign_zero (BVec.vcons (s6p BPos.one) (BVec.vcons bsign_zero BVec.vnil)))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s6p BPos.one) BVec.vnil)))) BMat.mnil))))
def s6_h4n4_m4_SH : BMat := (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one))))))))) BVec.vnil)))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q1 (s6q0 BPos.one))) (BVec.vcons bsign_zero BVec.vnil)))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q1 (s6q0 BPos.one))) (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one)))))))))) BVec.vnil)))) (BMat.mcons (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one))))))))) (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one)))))))))) (BVec.vcons bsign_zero BVec.vnil)))) BMat.mnil))))
def s6_h4n4_m4_rows : BMat := (BMat.mcons (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one))))))))))) (BVec.vcons (s6n (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one)))))))))) (BVec.vcons (s6n (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one)))))))))) (BVec.vcons (s6n (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 BPos.one)))))))) BVec.vnil)))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 BPos.one))))))))))) (BVec.vcons (s6n (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 BPos.one)))))))))) (BVec.vcons (s6n (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one)))))))))) BVec.vnil)))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one))))))))))) (BVec.vcons (s6n (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))) BVec.vnil)))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 BPos.one)))))))))) BVec.vnil)))) BMat.mnil))))
def s6_h4n4_m4_d : BVec := (BVec.vcons (s6p BPos.one) (BVec.vcons (s6p BPos.one) (BVec.vcons (s6p BPos.one) (BVec.vcons (s6p BPos.one) BVec.vnil))))
def s6_h4n4_m4_h : BVec := (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one))))))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 BPos.one)))))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 BPos.one)))))))))))) BVec.vnil))))
def s6_h4n4_m4_mu : BVec := (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 BPos.one)))))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one))))))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 BPos.one))))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 BPos.one))))))))))) BVec.vnil))))
def s6_h4n4_m3_M : BMat := (BMat.mcons (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 BPos.one))))))))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 BPos.one)))))))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one)))))))))))))))))))) BVec.vnil)))) (BMat.mcons (BVec.vcons (s6n (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 BPos.one)))))))))))))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 BPos.one))))))))))))))))))))) (BVec.vcons (s6n (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 BPos.one)))))))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))) BVec.vnil)))) (BMat.mcons (BVec.vcons (s6n (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))) (BVec.vcons (s6n (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 BPos.one)))))))))))))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 BPos.one))))))))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 BPos.one)))))))))))))))))))) BVec.vnil)))) (BMat.mcons (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one)))))))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 BPos.one)))))))))))))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 BPos.one))))))))))))))))))))) BVec.vnil)))) BMat.mnil))))
def s6_h4n4_m3_E : BMat := (BMat.mcons (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 BPos.one))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 BPos.one)))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 BPos.one)))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one)))))))))) BVec.vnil)))) (BMat.mcons (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 BPos.one)))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 BPos.one))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one)))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one)))))))))) BVec.vnil)))) (BMat.mcons (BVec.vcons (s6p (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 BPos.one)))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one)))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 BPos.one))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one)))))))))) BVec.vnil)))) (BMat.mcons (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one)))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one)))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one)))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 BPos.one))))))))) BVec.vnil)))) BMat.mnil))))
def s6_h4n4_m3_SL : BMat := (BMat.mcons (BVec.vcons (s6p BPos.one) (BVec.vcons (s6p (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 BPos.one)))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one)))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one))))))))) BVec.vnil)))) (BMat.mcons (BVec.vcons (s6p (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 BPos.one)))))))))) (BVec.vcons (s6p BPos.one) (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))) (BMat.mcons (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one)))))))))) (BVec.vcons bsign_zero (BVec.vcons (s6p BPos.one) (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 BPos.one)))))) BVec.vnil)))) (BMat.mcons (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one))))))))) (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 BPos.one)))))) (BVec.vcons (s6p BPos.one) BVec.vnil)))) BMat.mnil))))
def s6_h4n4_m3_SH : BMat := (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 BPos.one)))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 BPos.one)))))))))) BVec.vnil)))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 BPos.one)))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 BPos.one)))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))) BMat.mnil))))
def s6_h4n4_m3_rows : BMat := (BMat.mcons (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one))))))))))) (BVec.vcons (s6n (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one)))))))))) (BVec.vcons (s6n (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one)))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))))))) BVec.vnil)))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one))))))))))) (BVec.vcons (s6n (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 BPos.one)))))))) BVec.vnil)))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))))))) (BVec.vcons (s6n (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))) BVec.vnil)))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one))))))))) BVec.vnil)))) BMat.mnil))))
def s6_h4n4_m3_d : BVec := (BVec.vcons (s6p BPos.one) (BVec.vcons (s6p BPos.one) (BVec.vcons (s6p BPos.one) (BVec.vcons (s6p BPos.one) BVec.vnil))))
def s6_h4n4_m3_h : BVec := (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one)))))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one)))))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 BPos.one)))))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one)))))))))))) BVec.vnil))))
def s6_h4n4_m3_mu : BVec := (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one))))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one)))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one))))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one)))))))))) BVec.vnil))))
def s6_h4n4_5_M : BMat := (BMat.mcons (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))))))))))))))))))) (BVec.vcons (s6n (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one)))))))))))))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 BPos.one))))))))))))))))))) BVec.vnil)))) (BMat.mcons (BVec.vcons (s6n (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))))))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))) (BVec.vcons (s6n (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one)))))))))))))))))))) BVec.vnil)))) (BMat.mcons (BVec.vcons (s6n (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one)))))))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))))))))))))))))))) (BVec.vcons (s6n (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))) BVec.vnil)))) (BMat.mcons (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 BPos.one))))))))))))))))))) (BVec.vcons (s6n (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one)))))))))))))))))))) (BVec.vcons (s6n (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))))))))))))))))))) BVec.vnil)))) BMat.mnil))))
def s6_h4n4_5_E : BMat := (BMat.mcons (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one)))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 BPos.one)))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 BPos.one))))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one))))))))))) BVec.vnil)))) (BMat.mcons (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 BPos.one)))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one)))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one)))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))) BVec.vnil)))) (BMat.mcons (BVec.vcons (s6p (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 BPos.one))))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one)))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one)))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one))))))))))) BVec.vnil)))) (BMat.mcons (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one))))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one))))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one)))))))))) BVec.vnil)))) BMat.mnil))))
def s6_h4n4_5_SL : BMat := (BMat.mcons (BVec.vcons (s6p BPos.one) (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one))))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))))) BVec.vnil)))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s6p BPos.one) (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one)))))))) BVec.vnil)))) (BMat.mcons (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s6p BPos.one) (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 BPos.one)))))))))) BVec.vnil)))) (BMat.mcons (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one)))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 BPos.one)))))))))) (BVec.vcons (s6p BPos.one) BVec.vnil)))) BMat.mnil))))
def s6_h4n4_5_SH : BMat := (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))) (BMat.mcons (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))) (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))) (BVec.vcons bsign_zero BVec.vnil)))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))) BMat.mnil))))
def s6_h4n4_5_rows : BMat := (BMat.mcons (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 BPos.one))))))))))) (BVec.vcons (s6n (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one)))))))))) (BVec.vcons (s6n (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 BPos.one))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one))))))))) BVec.vnil)))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one))))))))))) (BVec.vcons (s6n (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one))))))))))) (BVec.vcons (s6n (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 BPos.one))))))))) BVec.vnil)))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))) (BVec.vcons (s6n (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one))))))))))) BVec.vnil)))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one)))))))))) BVec.vnil)))) BMat.mnil))))
def s6_h4n4_5_d : BVec := (BVec.vcons (s6p BPos.one) (BVec.vcons (s6p BPos.one) (BVec.vcons (s6p BPos.one) (BVec.vcons (s6p BPos.one) BVec.vnil))))
def s6_h4n4_5_h : BVec := (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one))))))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 BPos.one))))))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one))))))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one))))))))))))) BVec.vnil))))
def s6_h4n4_5_mu : BVec := (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 BPos.one)))))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one))))))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one)))))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))))))))) BVec.vnil))))
def s6_h3n6_m4_M : BMat := (BMat.mcons (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one)))))))))))))))))))))) (BVec.vcons (s6n (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one))))))))))))))))))))) (BVec.vcons (s6n (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one)))))))))))))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one))))))))))))))))))))) (BVec.vcons (s6n (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 BPos.one))))))))))))))))) (BVec.vcons (s6n (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 BPos.one))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6n (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one))))))))))))))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one)))))))))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one))))))))))))))))))))) (BVec.vcons (s6n (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one)))))))))))))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one))))))))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 BPos.one))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6n (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one)))))))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one))))))))))))))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one)))))))))))))))))))))) (BVec.vcons (s6n (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one))))))))))))))))))))) (BVec.vcons (s6n (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one)))))))))))))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one))))))))))))))))))))) (BVec.vcons (s6n (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one)))))))))))))))))))) (BVec.vcons (s6n (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one))))))))))))))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one)))))))))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one))))))))))))))))))))) (BVec.vcons (s6n (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one)))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6n (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 BPos.one))))))))))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one))))))))))))))))))))) (BVec.vcons (s6n (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one)))))))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one))))))))))))))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one)))))))))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6n (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 BPos.one))))))))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 BPos.one))))))))))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one))))))))))))))))))))) (BVec.vcons (s6n (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one)))))))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one))))))))))))))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one)))))))))))))))))))))) BVec.vnil)))))) BMat.mnil))))))
def s6_h3n6_m4_E : BMat := (BMat.mcons (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one)))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 BPos.one))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one)))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 BPos.one))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one)))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 BPos.one))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 BPos.one)))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 BPos.one)))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 BPos.one))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 BPos.one)))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one)))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one)))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one)))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one)))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one)))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 BPos.one)))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one)))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one)))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one))))))) BVec.vnil)))))) BMat.mnil))))))
def s6_h3n6_m4_SL : BMat := (BMat.mcons (BVec.vcons (s6p BPos.one) (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one))))))))))) (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one))))))) (BVec.vcons (s6p BPos.one) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 BPos.one)))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one)))))))) (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 BPos.one)))))))))) (BVec.vcons (s6p BPos.one) (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one)))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))))))) (BVec.vcons bsign_zero (BVec.vcons (s6p BPos.one) (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one))))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one)))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one)))))))))) (BVec.vcons bsign_zero (BVec.vcons (s6p BPos.one) (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s6p BPos.one) BVec.vnil)))))) BMat.mnil))))))
def s6_h3n6_m4_SH : BMat := (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 BPos.one)))))))))) (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one)))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 BPos.one)))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 BPos.one)))))))))) (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 BPos.one)))))))) (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 BPos.one)))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one))))))) (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one)))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))))))) (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 BPos.one)))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))))) (BVec.vcons bsign_zero BVec.vnil)))))) BMat.mnil))))))
def s6_h3n6_m4_rows : BMat := (BMat.mcons (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one))))))))))) (BVec.vcons (s6n (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 BPos.one)))))))))) (BVec.vcons (s6n (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one)))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 BPos.one)))))))))) (BVec.vcons (s6n (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one))))))) (BVec.vcons (s6n (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one))))))))))) (BVec.vcons (s6n (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one))))))))))) (BVec.vcons (s6n (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 BPos.one)))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))) (BVec.vcons (s6n (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 BPos.one)))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one)))))))))) (BVec.vcons (s6n (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 BPos.one)))))))))) (BVec.vcons (s6n (s6q1 (s6q1 (s6q1 (s6q1 BPos.one))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one))))))))) (BVec.vcons (s6n (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one)))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one)))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 BPos.one)))))))) (BVec.vcons (s6n (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 BPos.one))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one))))))))) BVec.vnil)))))) BMat.mnil))))))
def s6_h3n6_m4_d : BVec := (BVec.vcons (s6p BPos.one) (BVec.vcons (s6p BPos.one) (BVec.vcons (s6p BPos.one) (BVec.vcons (s6p BPos.one) (BVec.vcons (s6p BPos.one) (BVec.vcons (s6p BPos.one) BVec.vnil))))))
def s6_h3n6_m4_h : BVec := (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 BPos.one)))))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one))))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one)))))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 BPos.one))))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 BPos.one))))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 BPos.one))))))))))) BVec.vnil))))))
def s6_h3n6_m4_mu : BVec := (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one)))))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one))))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 BPos.one)))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one)))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one)))))))))) BVec.vnil))))))
def s6_h3n6_m3_M : BMat := (BMat.mcons (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one))))))))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one)))))))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one)))))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 BPos.one))))))))))))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 BPos.one)))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6n (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one))))))))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one)))))))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one)))))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 BPos.one))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one)))))))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one))))))))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one)))))))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one)))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6n (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one)))))))))))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one)))))))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one))))))))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one)))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6n (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 BPos.one))))))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one)))))))))))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one)))))))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one))))))))))))))))))))) (BVec.vcons (s6n (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 BPos.one)))))))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 BPos.one))))))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one)))))))))))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one)))))))))))))))))))) (BVec.vcons (s6n (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one))))))))))))))))))))) BVec.vnil)))))) BMat.mnil))))))
def s6_h3n6_m3_E : BMat := (BMat.mcons (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 BPos.one))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one)))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one)))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 BPos.one))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 BPos.one))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one)))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 BPos.one)))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 BPos.one)))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one)))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one)))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one)))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one)))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one)))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 BPos.one)))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one)))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 BPos.one))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 BPos.one))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 BPos.one)))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one)))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 BPos.one))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one))))))) BVec.vnil)))))) BMat.mnil))))))
def s6_h3n6_m3_SL : BMat := (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one)))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 BPos.one)))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q0 BPos.one)) (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 BPos.one)))) (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q0 BPos.one)) (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 BPos.one)))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one)))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one))))))))) (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 BPos.one)))))) (BVec.vcons bsign_zero BVec.vnil)))))) BMat.mnil))))))
def s6_h3n6_m3_SH : BMat := (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one)))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 BPos.one)))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one)))))))))) (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one)))))))))) (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 BPos.one))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 BPos.one)))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 BPos.one))))))) (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one)))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 BPos.one)))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one)))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 BPos.one)))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 BPos.one)))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one)))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one)))))))))) (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 BPos.one)))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one)))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) BMat.mnil))))))
def s6_h3n6_m3_rows : BMat := (BMat.mcons (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))) (BVec.vcons (s6n (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 BPos.one)))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))))))) (BVec.vcons (s6n (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 BPos.one))))))) (BVec.vcons (s6n (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 BPos.one))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 BPos.one)))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one)))))))))) (BVec.vcons (s6n (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 BPos.one)))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one))))))))))) (BVec.vcons (s6n (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 BPos.one)))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one)))))))) (BVec.vcons (s6n (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 BPos.one)))))))) (BVec.vcons (s6n (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 BPos.one)))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one)))))))) (BVec.vcons (s6n (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 BPos.one)))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one)))))))) (BVec.vcons (s6n (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one))))))) BVec.vnil)))))) BMat.mnil))))))
def s6_h3n6_m3_d : BVec := (BVec.vcons (s6p BPos.one) (BVec.vcons (s6p BPos.one) (BVec.vcons (s6p BPos.one) (BVec.vcons (s6p BPos.one) (BVec.vcons (s6p BPos.one) (BVec.vcons (s6p BPos.one) BVec.vnil))))))
def s6_h3n6_m3_h : BVec := (BVec.vcons (s6p (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one)))))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one)))))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one)))))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one)))))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one)))))))))))) BVec.vnil))))))
def s6_h3n6_m3_mu : BVec := (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 BPos.one)))))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one)))))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one)))))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one)))))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 BPos.one)))))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 BPos.one)))))))))))) BVec.vnil))))))
def s6_h3n6_5_M : BMat := (BMat.mcons (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one)))))))))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one))))))))))))))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one)))))))))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))) (BVec.vcons (s6n (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one)))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6n (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one))))))))))))))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one)))))))))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one))))))))))))))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one)))))))))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))) (BVec.vcons (s6n (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one)))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one))))))))))))))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one)))))))))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one))))))))))))))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one)))))))))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one)))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one))))))))))))))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one)))))))))))))))))))))) (BVec.vcons (s6n (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one))))))))))))))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one)))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6n (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one)))))))))))))))) (BVec.vcons (s6n (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one))))))))))))))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one)))))))))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6n (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one)))))))))))))))))) (BVec.vcons (s6n (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))))))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one)))))))))))))))) (BVec.vcons (s6n (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one))))))))))))))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one)))))))))))))))))))))) BVec.vnil)))))) BMat.mnil))))))
def s6_h3n6_5_E : BMat := (BMat.mcons (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 BPos.one)))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one)))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one)))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6p (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 BPos.one)))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 BPos.one))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one)))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one)))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 BPos.one))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one)))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one)))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 BPos.one)))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one)))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 BPos.one)))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 BPos.one)))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one)))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 BPos.one)))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))))) BVec.vnil)))))) BMat.mnil))))))
def s6_h3n6_5_SL : BMat := (BMat.mcons (BVec.vcons (s6p BPos.one) (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one))))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one))))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one))))))))))) (BVec.vcons (s6p BPos.one) (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 BPos.one)))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s6p BPos.one) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 BPos.one)))))))) (BVec.vcons bsign_zero (BVec.vcons (s6p BPos.one) (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one)))))))) (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one)))))))) (BVec.vcons (s6p BPos.one) (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s6p BPos.one) BVec.vnil)))))) BMat.mnil))))))
def s6_h3n6_5_SH : BMat := (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one)))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one)))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))))))) (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one)))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one)))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))))))) (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one)))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one)))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one)))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one)))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one)))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one)))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 BPos.one)))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 BPos.one)))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one)))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one)))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one)))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 BPos.one)))))) (BVec.vcons bsign_zero BVec.vnil)))))) BMat.mnil))))))
def s6_h3n6_5_rows : BMat := (BMat.mcons (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 BPos.one))))))))))) (BVec.vcons (s6n (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one))))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q1 BPos.one))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 BPos.one)))))))))) (BVec.vcons (s6n (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one)))))))))) (BVec.vcons (s6n (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 BPos.one))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))) (BVec.vcons (s6n (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one))))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 BPos.one)))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one))))))))) (BVec.vcons (s6n (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 BPos.one))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 BPos.one))))))))) (BVec.vcons (s6n (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q0 BPos.one))))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one))))))))))) (BVec.vcons (s6n (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 BPos.one)))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one)))))))) (BVec.vcons (s6n (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 BPos.one))))))))) (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 BPos.one))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 BPos.one)))))))) (BVec.vcons (s6n (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 BPos.one))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s6p (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 BPos.one)))))))) BVec.vnil)))))) BMat.mnil))))))
def s6_h3n6_5_d : BVec := (BVec.vcons (s6p BPos.one) (BVec.vcons (s6p BPos.one) (BVec.vcons (s6p BPos.one) (BVec.vcons (s6p BPos.one) (BVec.vcons (s6p BPos.one) (BVec.vcons (s6p BPos.one) BVec.vnil))))))
def s6_h3n6_5_h : BVec := (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one))))))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 BPos.one)))))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one)))))))))))) (BVec.vcons (s6p (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 BPos.one)))))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 BPos.one)))))))))))) (BVec.vcons (s6p (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q1 (s6q0 (s6q0 (s6q1 BPos.one)))))))))))) BVec.vnil))))))
def s6_h3n6_5_mu : BVec := (BVec.vcons (s6p (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q1 (s6q0 BPos.one))))))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 BPos.one)))))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q0 (s6q1 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 (s6q0 BPos.one)))))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 (s6q1 (s6q1 BPos.one)))))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q0 (s6q1 (s6q1 (s6q0 BPos.one)))))))))))) (BVec.vcons (s6p (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q0 (s6q1 (s6q0 (s6q0 (s6q1 (s6q1 BPos.one)))))))))))) BVec.vnil))))))

theorem s6_pps_h4n4_m4_exp_st {α : Type} (k : BS6PPEvalList → α) :
    bs6_strict_pps (bs6_prep_pp s6_ln2_v s6_ln3_v bs6_c4 s6_sup4_v bs6_chi_m4 bs6_pp_expected) k = k s6_pps_h4n4_m4_v := rfl
theorem s6_pps_h4n4_m4_st {α : Type} (k : BS6PPEvalList → α) :
    bs6_strict_pps (bs6_prep_pp s6_ln2_v s6_ln3_v bs6_c4 s6_sup4_v bs6_chi_m4 bs6_pp_table) k = k s6_pps_h4n4_m4_v :=
  bs6_eq_tr (bs6_eq_cg (fun tbl => bs6_strict_pps (bs6_prep_pp s6_ln2_v s6_ln3_v bs6_c4 s6_sup4_v bs6_chi_m4 tbl) k) bs6_pp_table_ok) (s6_pps_h4n4_m4_exp_st k)
theorem s6_lags32_h4n4_m4_eq : bs6_lags_32 bs6_c4 bs6_c4 bs6_fam_m4 = s6_lags32_h4n4_m4_v :=
  bs6_eq_tr (s6_ln2_st _)
  (bs6_eq_tr (s6_ln3_st _)
  (bs6_eq_tr (s6_pi_st _)
  (bs6_eq_tr (s6_lnpi_st _)
  (bs6_eq_tr (s6_gamma_st _)
  (bs6_eq_tr (s6_psi1_st _)
  (bs6_eq_tr (s6_cond_m4_st _)
  (bs6_eq_tr (s6_S3a1_st _)
  (bs6_eq_tr (s6_S4a1_st _)
  (bs6_eq_tr (s6_sup4_st _)
  (bs6_eq_tr (s6_Zh4a1_st _)
  (bs6_eq_tr (s6_pps_h4n4_m4_st _)
  (bs6_eq_tr (s6_twoS_st _) rfl))))))))))))
theorem s6_lags_h4n4_m4_eq : bs6_lags bs6_c4 bs6_c4 bs6_fam_m4 = s6_lags_h4n4_m4_v :=
  bs6_eq_tr (bs6_eq_cg bs6_map_to_out s6_lags32_h4n4_m4_eq) rfl
theorem s6_h4n4_m4_cert : BS6Cert (bs6_assemble_barner_weil_lo bs6_c4 bs6_c4 bs6_fam_m4) (bs6_assemble_barner_weil_hi bs6_c4 bs6_c4 bs6_fam_m4) s6_h4n4_m4_M s6_h4n4_m4_E s6_h4n4_m4_SL s6_h4n4_m4_SH s6_h4n4_m4_d s6_h4n4_m4_h s6_h4n4_m4_mu s6_h4n4_m4_rows :=
  @Eq.rec BS6IvList s6_lags_h4n4_m4_v
    (fun l _ => BS6Cert (bs6_assemble_mat (fun iv => iv.1) l bs6_c4) (bs6_assemble_mat (fun iv => iv.2) l bs6_c4) s6_h4n4_m4_M s6_h4n4_m4_E s6_h4n4_m4_SL s6_h4n4_m4_SH s6_h4n4_m4_d s6_h4n4_m4_h s6_h4n4_m4_mu s6_h4n4_m4_rows)
    rfl (bs6_lags bs6_c4 bs6_c4 bs6_fam_m4) (bs6_eq_sym s6_lags_h4n4_m4_eq)
theorem bs6_chi4_in_lean_assembled_weil_pd (W : BMat) (c : BVec)
    (hW : BS6InBox (bs6_assemble_barner_weil_lo bs6_c4 bs6_c4 bs6_fam_m4) (bs6_assemble_barner_weil_hi bs6_c4 bs6_c4 bs6_fam_m4) W) (hlen : BSameVecLen s6_h4n4_m4_h c) (hnz : ¬ bvec_all_zero c) :
    bsign_le bsign_one (bs6_quad_eval W c) ∧ ¬ bsign_equiv (bs6_quad_eval W c) bsign_zero :=
  bs6_interval_gram_bridge_cert (bs6_assemble_barner_weil_lo bs6_c4 bs6_c4 bs6_fam_m4) (bs6_assemble_barner_weil_hi bs6_c4 bs6_c4 bs6_fam_m4) W s6_h4n4_m4_M s6_h4n4_m4_E s6_h4n4_m4_SL s6_h4n4_m4_SH
    s6_h4n4_m4_d s6_h4n4_m4_h s6_h4n4_m4_mu s6_h4n4_m4_rows c s6_h4n4_m4_cert hW hlen hnz

theorem s6_pps_h4n4_m3_exp_st {α : Type} (k : BS6PPEvalList → α) :
    bs6_strict_pps (bs6_prep_pp s6_ln2_v s6_ln3_v bs6_c4 s6_sup4_v bs6_chi_m3 bs6_pp_expected) k = k s6_pps_h4n4_m3_v := rfl
theorem s6_pps_h4n4_m3_st {α : Type} (k : BS6PPEvalList → α) :
    bs6_strict_pps (bs6_prep_pp s6_ln2_v s6_ln3_v bs6_c4 s6_sup4_v bs6_chi_m3 bs6_pp_table) k = k s6_pps_h4n4_m3_v :=
  bs6_eq_tr (bs6_eq_cg (fun tbl => bs6_strict_pps (bs6_prep_pp s6_ln2_v s6_ln3_v bs6_c4 s6_sup4_v bs6_chi_m3 tbl) k) bs6_pp_table_ok) (s6_pps_h4n4_m3_exp_st k)
theorem s6_lags32_h4n4_m3_eq : bs6_lags_32 bs6_c4 bs6_c4 bs6_fam_m3 = s6_lags32_h4n4_m3_v :=
  bs6_eq_tr (s6_ln2_st _)
  (bs6_eq_tr (s6_ln3_st _)
  (bs6_eq_tr (s6_pi_st _)
  (bs6_eq_tr (s6_lnpi_st _)
  (bs6_eq_tr (s6_gamma_st _)
  (bs6_eq_tr (s6_psi1_st _)
  (bs6_eq_tr (s6_cond_m3_st _)
  (bs6_eq_tr (s6_S3a1_st _)
  (bs6_eq_tr (s6_S4a1_st _)
  (bs6_eq_tr (s6_sup4_st _)
  (bs6_eq_tr (s6_Zh4a1_st _)
  (bs6_eq_tr (s6_pps_h4n4_m3_st _)
  (bs6_eq_tr (s6_twoS_st _) rfl))))))))))))
theorem s6_lags_h4n4_m3_eq : bs6_lags bs6_c4 bs6_c4 bs6_fam_m3 = s6_lags_h4n4_m3_v :=
  bs6_eq_tr (bs6_eq_cg bs6_map_to_out s6_lags32_h4n4_m3_eq) rfl
theorem s6_h4n4_m3_cert : BS6Cert (bs6_assemble_barner_weil_lo bs6_c4 bs6_c4 bs6_fam_m3) (bs6_assemble_barner_weil_hi bs6_c4 bs6_c4 bs6_fam_m3) s6_h4n4_m3_M s6_h4n4_m3_E s6_h4n4_m3_SL s6_h4n4_m3_SH s6_h4n4_m3_d s6_h4n4_m3_h s6_h4n4_m3_mu s6_h4n4_m3_rows :=
  @Eq.rec BS6IvList s6_lags_h4n4_m3_v
    (fun l _ => BS6Cert (bs6_assemble_mat (fun iv => iv.1) l bs6_c4) (bs6_assemble_mat (fun iv => iv.2) l bs6_c4) s6_h4n4_m3_M s6_h4n4_m3_E s6_h4n4_m3_SL s6_h4n4_m3_SH s6_h4n4_m3_d s6_h4n4_m3_h s6_h4n4_m3_mu s6_h4n4_m3_rows)
    rfl (bs6_lags bs6_c4 bs6_c4 bs6_fam_m3) (bs6_eq_sym s6_lags_h4n4_m3_eq)
theorem bs6_chi3_in_lean_assembled_weil_pd (W : BMat) (c : BVec)
    (hW : BS6InBox (bs6_assemble_barner_weil_lo bs6_c4 bs6_c4 bs6_fam_m3) (bs6_assemble_barner_weil_hi bs6_c4 bs6_c4 bs6_fam_m3) W) (hlen : BSameVecLen s6_h4n4_m3_h c) (hnz : ¬ bvec_all_zero c) :
    bsign_le bsign_one (bs6_quad_eval W c) ∧ ¬ bsign_equiv (bs6_quad_eval W c) bsign_zero :=
  bs6_interval_gram_bridge_cert (bs6_assemble_barner_weil_lo bs6_c4 bs6_c4 bs6_fam_m3) (bs6_assemble_barner_weil_hi bs6_c4 bs6_c4 bs6_fam_m3) W s6_h4n4_m3_M s6_h4n4_m3_E s6_h4n4_m3_SL s6_h4n4_m3_SH
    s6_h4n4_m3_d s6_h4n4_m3_h s6_h4n4_m3_mu s6_h4n4_m3_rows c s6_h4n4_m3_cert hW hlen hnz

theorem s6_pps_h4n4_5_exp_st {α : Type} (k : BS6PPEvalList → α) :
    bs6_strict_pps (bs6_prep_pp s6_ln2_v s6_ln3_v bs6_c4 s6_sup4_v bs6_chi_5 bs6_pp_expected) k = k s6_pps_h4n4_5_v := rfl
theorem s6_pps_h4n4_5_st {α : Type} (k : BS6PPEvalList → α) :
    bs6_strict_pps (bs6_prep_pp s6_ln2_v s6_ln3_v bs6_c4 s6_sup4_v bs6_chi_5 bs6_pp_table) k = k s6_pps_h4n4_5_v :=
  bs6_eq_tr (bs6_eq_cg (fun tbl => bs6_strict_pps (bs6_prep_pp s6_ln2_v s6_ln3_v bs6_c4 s6_sup4_v bs6_chi_5 tbl) k) bs6_pp_table_ok) (s6_pps_h4n4_5_exp_st k)
theorem s6_lags32_h4n4_5_eq : bs6_lags_32 bs6_c4 bs6_c4 bs6_fam_5 = s6_lags32_h4n4_5_v :=
  bs6_eq_tr (s6_ln2_st _)
  (bs6_eq_tr (s6_ln3_st _)
  (bs6_eq_tr (s6_pi_st _)
  (bs6_eq_tr (s6_lnpi_st _)
  (bs6_eq_tr (s6_gamma_st _)
  (bs6_eq_tr (s6_psi0_st _)
  (bs6_eq_tr (s6_cond_5_st _)
  (bs6_eq_tr (s6_S3a0_st _)
  (bs6_eq_tr (s6_S4a0_st _)
  (bs6_eq_tr (s6_sup4_st _)
  (bs6_eq_tr (s6_Zh4a0_st _)
  (bs6_eq_tr (s6_pps_h4n4_5_st _)
  (bs6_eq_tr (s6_twoS_st _) rfl))))))))))))
theorem s6_lags_h4n4_5_eq : bs6_lags bs6_c4 bs6_c4 bs6_fam_5 = s6_lags_h4n4_5_v :=
  bs6_eq_tr (bs6_eq_cg bs6_map_to_out s6_lags32_h4n4_5_eq) rfl
theorem s6_h4n4_5_cert : BS6Cert (bs6_assemble_barner_weil_lo bs6_c4 bs6_c4 bs6_fam_5) (bs6_assemble_barner_weil_hi bs6_c4 bs6_c4 bs6_fam_5) s6_h4n4_5_M s6_h4n4_5_E s6_h4n4_5_SL s6_h4n4_5_SH s6_h4n4_5_d s6_h4n4_5_h s6_h4n4_5_mu s6_h4n4_5_rows :=
  @Eq.rec BS6IvList s6_lags_h4n4_5_v
    (fun l _ => BS6Cert (bs6_assemble_mat (fun iv => iv.1) l bs6_c4) (bs6_assemble_mat (fun iv => iv.2) l bs6_c4) s6_h4n4_5_M s6_h4n4_5_E s6_h4n4_5_SL s6_h4n4_5_SH s6_h4n4_5_d s6_h4n4_5_h s6_h4n4_5_mu s6_h4n4_5_rows)
    rfl (bs6_lags bs6_c4 bs6_c4 bs6_fam_5) (bs6_eq_sym s6_lags_h4n4_5_eq)
theorem bs6_chi5_in_lean_assembled_weil_pd (W : BMat) (c : BVec)
    (hW : BS6InBox (bs6_assemble_barner_weil_lo bs6_c4 bs6_c4 bs6_fam_5) (bs6_assemble_barner_weil_hi bs6_c4 bs6_c4 bs6_fam_5) W) (hlen : BSameVecLen s6_h4n4_5_h c) (hnz : ¬ bvec_all_zero c) :
    bsign_le bsign_one (bs6_quad_eval W c) ∧ ¬ bsign_equiv (bs6_quad_eval W c) bsign_zero :=
  bs6_interval_gram_bridge_cert (bs6_assemble_barner_weil_lo bs6_c4 bs6_c4 bs6_fam_5) (bs6_assemble_barner_weil_hi bs6_c4 bs6_c4 bs6_fam_5) W s6_h4n4_5_M s6_h4n4_5_E s6_h4n4_5_SL s6_h4n4_5_SH
    s6_h4n4_5_d s6_h4n4_5_h s6_h4n4_5_mu s6_h4n4_5_rows c s6_h4n4_5_cert hW hlen hnz

theorem s6_pps_h3n6_m4_exp_st {α : Type} (k : BS6PPEvalList → α) :
    bs6_strict_pps (bs6_prep_pp s6_ln2_v s6_ln3_v bs6_c3 s6_sup6_v bs6_chi_m4 bs6_pp_expected) k = k s6_pps_h3n6_m4_v := rfl
theorem s6_pps_h3n6_m4_st {α : Type} (k : BS6PPEvalList → α) :
    bs6_strict_pps (bs6_prep_pp s6_ln2_v s6_ln3_v bs6_c3 s6_sup6_v bs6_chi_m4 bs6_pp_table) k = k s6_pps_h3n6_m4_v :=
  bs6_eq_tr (bs6_eq_cg (fun tbl => bs6_strict_pps (bs6_prep_pp s6_ln2_v s6_ln3_v bs6_c3 s6_sup6_v bs6_chi_m4 tbl) k) bs6_pp_table_ok) (s6_pps_h3n6_m4_exp_st k)
theorem s6_lags32_h3n6_m4_eq : bs6_lags_32 bs6_c3 bs6_c6 bs6_fam_m4 = s6_lags32_h3n6_m4_v :=
  bs6_eq_tr (s6_ln2_st _)
  (bs6_eq_tr (s6_ln3_st _)
  (bs6_eq_tr (s6_pi_st _)
  (bs6_eq_tr (s6_lnpi_st _)
  (bs6_eq_tr (s6_gamma_st _)
  (bs6_eq_tr (s6_psi1_st _)
  (bs6_eq_tr (s6_cond_m4_st _)
  (bs6_eq_tr (s6_S3a1_st _)
  (bs6_eq_tr (s6_S4a1_st _)
  (bs6_eq_tr (s6_sup6_st _)
  (bs6_eq_tr (s6_Zh3a1_st _)
  (bs6_eq_tr (s6_pps_h3n6_m4_st _)
  (bs6_eq_tr (s6_twoS_st _) rfl))))))))))))
theorem s6_lags_h3n6_m4_eq : bs6_lags bs6_c3 bs6_c6 bs6_fam_m4 = s6_lags_h3n6_m4_v :=
  bs6_eq_tr (bs6_eq_cg bs6_map_to_out s6_lags32_h3n6_m4_eq) rfl
theorem s6_h3n6_m4_cert : BS6Cert (bs6_assemble_barner_weil_lo bs6_c3 bs6_c6 bs6_fam_m4) (bs6_assemble_barner_weil_hi bs6_c3 bs6_c6 bs6_fam_m4) s6_h3n6_m4_M s6_h3n6_m4_E s6_h3n6_m4_SL s6_h3n6_m4_SH s6_h3n6_m4_d s6_h3n6_m4_h s6_h3n6_m4_mu s6_h3n6_m4_rows :=
  @Eq.rec BS6IvList s6_lags_h3n6_m4_v
    (fun l _ => BS6Cert (bs6_assemble_mat (fun iv => iv.1) l bs6_c6) (bs6_assemble_mat (fun iv => iv.2) l bs6_c6) s6_h3n6_m4_M s6_h3n6_m4_E s6_h3n6_m4_SL s6_h3n6_m4_SH s6_h3n6_m4_d s6_h3n6_m4_h s6_h3n6_m4_mu s6_h3n6_m4_rows)
    rfl (bs6_lags bs6_c3 bs6_c6 bs6_fam_m4) (bs6_eq_sym s6_lags_h3n6_m4_eq)
theorem bs6_chi4_n6_in_lean_assembled_weil_pd (W : BMat) (c : BVec)
    (hW : BS6InBox (bs6_assemble_barner_weil_lo bs6_c3 bs6_c6 bs6_fam_m4) (bs6_assemble_barner_weil_hi bs6_c3 bs6_c6 bs6_fam_m4) W) (hlen : BSameVecLen s6_h3n6_m4_h c) (hnz : ¬ bvec_all_zero c) :
    bsign_le bsign_one (bs6_quad_eval W c) ∧ ¬ bsign_equiv (bs6_quad_eval W c) bsign_zero :=
  bs6_interval_gram_bridge_cert (bs6_assemble_barner_weil_lo bs6_c3 bs6_c6 bs6_fam_m4) (bs6_assemble_barner_weil_hi bs6_c3 bs6_c6 bs6_fam_m4) W s6_h3n6_m4_M s6_h3n6_m4_E s6_h3n6_m4_SL s6_h3n6_m4_SH
    s6_h3n6_m4_d s6_h3n6_m4_h s6_h3n6_m4_mu s6_h3n6_m4_rows c s6_h3n6_m4_cert hW hlen hnz

theorem s6_pps_h3n6_m3_exp_st {α : Type} (k : BS6PPEvalList → α) :
    bs6_strict_pps (bs6_prep_pp s6_ln2_v s6_ln3_v bs6_c3 s6_sup6_v bs6_chi_m3 bs6_pp_expected) k = k s6_pps_h3n6_m3_v := rfl
theorem s6_pps_h3n6_m3_st {α : Type} (k : BS6PPEvalList → α) :
    bs6_strict_pps (bs6_prep_pp s6_ln2_v s6_ln3_v bs6_c3 s6_sup6_v bs6_chi_m3 bs6_pp_table) k = k s6_pps_h3n6_m3_v :=
  bs6_eq_tr (bs6_eq_cg (fun tbl => bs6_strict_pps (bs6_prep_pp s6_ln2_v s6_ln3_v bs6_c3 s6_sup6_v bs6_chi_m3 tbl) k) bs6_pp_table_ok) (s6_pps_h3n6_m3_exp_st k)
theorem s6_lags32_h3n6_m3_eq : bs6_lags_32 bs6_c3 bs6_c6 bs6_fam_m3 = s6_lags32_h3n6_m3_v :=
  bs6_eq_tr (s6_ln2_st _)
  (bs6_eq_tr (s6_ln3_st _)
  (bs6_eq_tr (s6_pi_st _)
  (bs6_eq_tr (s6_lnpi_st _)
  (bs6_eq_tr (s6_gamma_st _)
  (bs6_eq_tr (s6_psi1_st _)
  (bs6_eq_tr (s6_cond_m3_st _)
  (bs6_eq_tr (s6_S3a1_st _)
  (bs6_eq_tr (s6_S4a1_st _)
  (bs6_eq_tr (s6_sup6_st _)
  (bs6_eq_tr (s6_Zh3a1_st _)
  (bs6_eq_tr (s6_pps_h3n6_m3_st _)
  (bs6_eq_tr (s6_twoS_st _) rfl))))))))))))
theorem s6_lags_h3n6_m3_eq : bs6_lags bs6_c3 bs6_c6 bs6_fam_m3 = s6_lags_h3n6_m3_v :=
  bs6_eq_tr (bs6_eq_cg bs6_map_to_out s6_lags32_h3n6_m3_eq) rfl
theorem s6_h3n6_m3_cert : BS6Cert (bs6_assemble_barner_weil_lo bs6_c3 bs6_c6 bs6_fam_m3) (bs6_assemble_barner_weil_hi bs6_c3 bs6_c6 bs6_fam_m3) s6_h3n6_m3_M s6_h3n6_m3_E s6_h3n6_m3_SL s6_h3n6_m3_SH s6_h3n6_m3_d s6_h3n6_m3_h s6_h3n6_m3_mu s6_h3n6_m3_rows :=
  @Eq.rec BS6IvList s6_lags_h3n6_m3_v
    (fun l _ => BS6Cert (bs6_assemble_mat (fun iv => iv.1) l bs6_c6) (bs6_assemble_mat (fun iv => iv.2) l bs6_c6) s6_h3n6_m3_M s6_h3n6_m3_E s6_h3n6_m3_SL s6_h3n6_m3_SH s6_h3n6_m3_d s6_h3n6_m3_h s6_h3n6_m3_mu s6_h3n6_m3_rows)
    rfl (bs6_lags bs6_c3 bs6_c6 bs6_fam_m3) (bs6_eq_sym s6_lags_h3n6_m3_eq)
theorem bs6_chi3_n6_in_lean_assembled_weil_pd (W : BMat) (c : BVec)
    (hW : BS6InBox (bs6_assemble_barner_weil_lo bs6_c3 bs6_c6 bs6_fam_m3) (bs6_assemble_barner_weil_hi bs6_c3 bs6_c6 bs6_fam_m3) W) (hlen : BSameVecLen s6_h3n6_m3_h c) (hnz : ¬ bvec_all_zero c) :
    bsign_le bsign_one (bs6_quad_eval W c) ∧ ¬ bsign_equiv (bs6_quad_eval W c) bsign_zero :=
  bs6_interval_gram_bridge_cert (bs6_assemble_barner_weil_lo bs6_c3 bs6_c6 bs6_fam_m3) (bs6_assemble_barner_weil_hi bs6_c3 bs6_c6 bs6_fam_m3) W s6_h3n6_m3_M s6_h3n6_m3_E s6_h3n6_m3_SL s6_h3n6_m3_SH
    s6_h3n6_m3_d s6_h3n6_m3_h s6_h3n6_m3_mu s6_h3n6_m3_rows c s6_h3n6_m3_cert hW hlen hnz

theorem s6_pps_h3n6_5_exp_st {α : Type} (k : BS6PPEvalList → α) :
    bs6_strict_pps (bs6_prep_pp s6_ln2_v s6_ln3_v bs6_c3 s6_sup6_v bs6_chi_5 bs6_pp_expected) k = k s6_pps_h3n6_5_v := rfl
theorem s6_pps_h3n6_5_st {α : Type} (k : BS6PPEvalList → α) :
    bs6_strict_pps (bs6_prep_pp s6_ln2_v s6_ln3_v bs6_c3 s6_sup6_v bs6_chi_5 bs6_pp_table) k = k s6_pps_h3n6_5_v :=
  bs6_eq_tr (bs6_eq_cg (fun tbl => bs6_strict_pps (bs6_prep_pp s6_ln2_v s6_ln3_v bs6_c3 s6_sup6_v bs6_chi_5 tbl) k) bs6_pp_table_ok) (s6_pps_h3n6_5_exp_st k)
theorem s6_lags32_h3n6_5_eq : bs6_lags_32 bs6_c3 bs6_c6 bs6_fam_5 = s6_lags32_h3n6_5_v :=
  bs6_eq_tr (s6_ln2_st _)
  (bs6_eq_tr (s6_ln3_st _)
  (bs6_eq_tr (s6_pi_st _)
  (bs6_eq_tr (s6_lnpi_st _)
  (bs6_eq_tr (s6_gamma_st _)
  (bs6_eq_tr (s6_psi0_st _)
  (bs6_eq_tr (s6_cond_5_st _)
  (bs6_eq_tr (s6_S3a0_st _)
  (bs6_eq_tr (s6_S4a0_st _)
  (bs6_eq_tr (s6_sup6_st _)
  (bs6_eq_tr (s6_Zh3a0_st _)
  (bs6_eq_tr (s6_pps_h3n6_5_st _)
  (bs6_eq_tr (s6_twoS_st _) rfl))))))))))))
theorem s6_lags_h3n6_5_eq : bs6_lags bs6_c3 bs6_c6 bs6_fam_5 = s6_lags_h3n6_5_v :=
  bs6_eq_tr (bs6_eq_cg bs6_map_to_out s6_lags32_h3n6_5_eq) rfl
theorem s6_h3n6_5_cert : BS6Cert (bs6_assemble_barner_weil_lo bs6_c3 bs6_c6 bs6_fam_5) (bs6_assemble_barner_weil_hi bs6_c3 bs6_c6 bs6_fam_5) s6_h3n6_5_M s6_h3n6_5_E s6_h3n6_5_SL s6_h3n6_5_SH s6_h3n6_5_d s6_h3n6_5_h s6_h3n6_5_mu s6_h3n6_5_rows :=
  @Eq.rec BS6IvList s6_lags_h3n6_5_v
    (fun l _ => BS6Cert (bs6_assemble_mat (fun iv => iv.1) l bs6_c6) (bs6_assemble_mat (fun iv => iv.2) l bs6_c6) s6_h3n6_5_M s6_h3n6_5_E s6_h3n6_5_SL s6_h3n6_5_SH s6_h3n6_5_d s6_h3n6_5_h s6_h3n6_5_mu s6_h3n6_5_rows)
    rfl (bs6_lags bs6_c3 bs6_c6 bs6_fam_5) (bs6_eq_sym s6_lags_h3n6_5_eq)
theorem bs6_chi5_n6_in_lean_assembled_weil_pd (W : BMat) (c : BVec)
    (hW : BS6InBox (bs6_assemble_barner_weil_lo bs6_c3 bs6_c6 bs6_fam_5) (bs6_assemble_barner_weil_hi bs6_c3 bs6_c6 bs6_fam_5) W) (hlen : BSameVecLen s6_h3n6_5_h c) (hnz : ¬ bvec_all_zero c) :
    bsign_le bsign_one (bs6_quad_eval W c) ∧ ¬ bsign_equiv (bs6_quad_eval W c) bsign_zero :=
  bs6_interval_gram_bridge_cert (bs6_assemble_barner_weil_lo bs6_c3 bs6_c6 bs6_fam_5) (bs6_assemble_barner_weil_hi bs6_c3 bs6_c6 bs6_fam_5) W s6_h3n6_5_M s6_h3n6_5_E s6_h3n6_5_SL s6_h3n6_5_SH
    s6_h3n6_5_d s6_h3n6_5_h s6_h3n6_5_mu s6_h3n6_5_rows c s6_h3n6_5_cert hW hlen hnz

end SiliconBigBang
