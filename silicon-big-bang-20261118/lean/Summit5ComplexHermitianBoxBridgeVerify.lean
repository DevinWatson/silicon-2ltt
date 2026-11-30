/-
  Pure-Silicon Mathematical "Big Bang" -- Summit 5: Complex Hermitian Interval-Matrix Gershgorin +
  Exact Complex Gram-Reconstruction Bridge over `BSignPair` (`lean/Summit5ComplexHermitianBoxBridgeVerify.lean`).

  Prelude only. Zero built-in arithmetic: only `BBit`, `BPos`, `BBin`, `BSignPair`, `BVec`, `BMat`.

  Master theorem `bs5_complex_hermitian_box_bridge_cert`: for integer-scaled data passing the `rfl`-checkable
  certificate `BS5ComplexCert`, EVERY pair of integer matrices (A, B) with A_Lo <= A <= A_Hi and B_Lo <= B <= B_Hi
  entrywise (NO symmetry / skew hypothesis) satisfies, for ALL integer vector pairs (x, y) not both zero,
      1 <= x^T A x + y^T A y + y^T B x - x^T B y   (= Re z*Hz for z = x + i y, H = A + i B)
  and that value is not equivalent to zero.
  Mechanism: complex Hermitian -> real 2n x 2n block matrix [[A, -B],[B, A]] acting on (x ; y); the Summit-4 style
  pair lemma 4ab m <= 4ab w + 2e(a^2+b^2) with tau_i = row sum + column sum of the half-width block E; exact Gram
  reconstruction M = sum_r d_r (phi_r phi_r^T + psi_r psi_r^T) + diag(h), phi_r = (u_r ; v_r), psi_r = (-v_r ; u_r),
  i.e. the complex Gram  P = sum_r d_r (u_r + i v_r)(u_r + i v_r)^*, whose real form is
  sum_r d_r ((u_r.x + v_r.y)^2 + (u_r.y - v_r.x)^2) >= 0.

  Mandatory Scope Note: finite and fixed-width evaluations say nothing about the zeros of
  zeta(s) or L(s, chi) over Q; no route to RH is claimed.
-/
import BigBangScratchVerify
import Frontier3LDLTCheckerVerify

namespace SiliconBigBang

-- ============================================================================
-- SECTION 1: AC toolkit on `BBin` / `BSignPair` and ordered-group moves
-- ============================================================================

theorem bs5_badd_left_comm (x y z : BBin) : badd x (badd y z) = badd y (badd x z) := by
  rw [← badd_assoc, badd_comm x y, badd_assoc]

theorem bs5_badd_zero_left (x : BBin) : badd BBin.zero x = x := rfl

macro "bs5_ac" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [bsign_equiv, bsign_add, bsign_neg, bsign_nonneg_of, badd_zero_right,
      bs5_badd_zero_left, badd_assoc, badd_comm, bs5_badd_left_comm] $[$loc]?)

theorem bs5_add_left_comm (x y z : BSignPair) :
    bsign_add x (bsign_add y z) = bsign_add y (bsign_add x z) := by
  rw [← bsign_add_assoc, bsign_add_comm x y, bsign_add_assoc]

theorem bs5_mul_left_comm (x y z : BSignPair) :
    bsign_mul x (bsign_mul y z) = bsign_mul y (bsign_mul x z) := by
  rw [← bsign_mul_assoc, bsign_mul_comm x y, bsign_mul_assoc]

def bs5_dbl (z : BSignPair) : BSignPair := bsign_add z z

def bs5_two : BSignPair := bsign_add bsign_one bsign_one

def bs5_four : BSignPair := bs5_dbl (bs5_dbl bsign_one)

macro "bs5_ring" : tactic =>
  `(tactic| simp only [bs5_dbl, bsign_mul_add_distrib, bsign_mul_add_right, bsign_mul_neg_left,
      bsign_mul_neg_right, bsign_neg_add, bsign_neg_invol, bsign_mul_zero_left, bsign_mul_zero_right,
      bsign_add_zero_left, bsign_add_zero_right, bsign_mul_one_left, bsign_mul_one_right,
      bsign_add_assoc, bsign_add_comm, bs5_add_left_comm, bsign_mul_assoc, bsign_mul_comm,
      bs5_mul_left_comm])

theorem bs5_two_mul (z : BSignPair) : bsign_mul bs5_two z = bs5_dbl z := by
  unfold bs5_two bs5_dbl
  rw [bsign_mul_add_right, bsign_mul_one_left]

theorem bs5_dbl_mono {a b : BSignPair} (h : bsign_le a b) : bsign_le (bs5_dbl a) (bs5_dbl b) :=
  bsign_le_add_mono _ _ _ _ h h

theorem bs5_dbl_congr {a b : BSignPair} (h : bsign_equiv a b) :
    bsign_equiv (bs5_dbl a) (bs5_dbl b) :=
  bsign_add_congr _ _ _ _ h h

theorem bs5_le_congr_eq {a a' b b' : BSignPair} (ha : a = a') (hb : b = b')
    (h : bsign_le a b) : bsign_le a' b' := by
  subst ha; subst hb; exact h

theorem bs5_equiv_congr_eq {a a' b b' : BSignPair} (ha : a = a') (hb : b = b')
    (h : bsign_equiv a b) : bsign_equiv a' b' := by
  subst ha; subst hb; exact h

theorem bs5_G1 (a b c : BSignPair) (h : bsign_le (bsign_add a (bsign_neg b)) c) :
    bsign_le a (bsign_add c b) := by
  rcases h with ⟨d, hd⟩
  refine ⟨d, ?_⟩
  bs5_ac at hd ⊢
  exact hd

-- `0 <= c + (-b)  ->  b <= c`
theorem bs5_G1z (b c : BSignPair) (h : bsign_le bsign_zero (bsign_add c (bsign_neg b))) :
    bsign_le b c := by
  rcases h with ⟨d, hd⟩
  refine ⟨d, ?_⟩
  unfold bsign_zero at hd
  bs5_ac at hd ⊢
  exact hd

-- `0 <= c + b  ->  -b <= c`
theorem bs5_G5 (b c : BSignPair) (h : bsign_le bsign_zero (bsign_add c b)) :
    bsign_le (bsign_neg b) c := by
  rcases h with ⟨d, hd⟩
  refine ⟨d, ?_⟩
  unfold bsign_zero at hd
  bs5_ac at hd ⊢
  exact hd

-- `a <= b + c  ->  -b <= (-a) + c`
theorem bs5_G3 (a b c : BSignPair) (h : bsign_le a (bsign_add b c)) :
    bsign_le (bsign_neg b) (bsign_add (bsign_neg a) c) := by
  rcases h with ⟨d, hd⟩
  refine ⟨d, ?_⟩
  bs5_ac at hd ⊢
  exact hd

theorem bs5_le_cancel_add_right (x y r : BSignPair)
    (h : bsign_le (bsign_add x r) (bsign_add y r)) : bsign_le x y := by
  rcases h with ⟨d, hd⟩
  refine ⟨d, ?_⟩
  bs5_ac at hd ⊢
  refine badd_cancel_right _ _ (badd r.pos r.neg) ?_
  simp only [badd_comm, bs5_badd_left_comm] at hd ⊢
  exact hd

-- 2*|x*y| <= x^2 + y^2 (as `2xy <= x^2+y^2` and `-(2xy) <= x^2+y^2`)
theorem bs5_dbl_xy_le (x y : BSignPair) :
    bsign_le (bs5_dbl (bsign_mul x y)) (bsign_add (bsign_mul x x) (bsign_mul y y)) := by
  have h := bsign_sq_nonneg (bsign_add x (bsign_neg y))
  have e : bsign_mul (bsign_add x (bsign_neg y)) (bsign_add x (bsign_neg y)) =
      bsign_add (bsign_add (bsign_mul x x) (bsign_mul y y)) (bsign_neg (bs5_dbl (bsign_mul x y))) := by
    bs5_ring
  rw [e] at h
  exact bs5_G1z _ _ h

theorem bs5_neg_dbl_xy_le (x y : BSignPair) :
    bsign_le (bsign_neg (bs5_dbl (bsign_mul x y))) (bsign_add (bsign_mul x x) (bsign_mul y y)) := by
  have h := bsign_sq_nonneg (bsign_add x y)
  have e : bsign_mul (bsign_add x y) (bsign_add x y) =
      bsign_add (bsign_add (bsign_mul x x) (bsign_mul y y)) (bs5_dbl (bsign_mul x y)) := by
    bs5_ring
  rw [e] at h
  exact bs5_G5 _ _ h

theorem bs5_two_abs_mul_le_sq_add_sq (x y : BSignPair) :
    bsign_le (bsign_mul bs5_two (bsign_mul x y)) (bsign_add (bsign_mul x x) (bsign_mul y y)) ∧
    bsign_le (bsign_neg (bsign_mul bs5_two (bsign_mul x y)))
             (bsign_add (bsign_mul x x) (bsign_mul y y)) := by
  rw [bs5_two_mul]
  exact ⟨bs5_dbl_xy_le x y, bs5_neg_dbl_xy_le x y⟩



-- ============================================================================
-- SECTION 2: Pair lemma  (m - e <= w <= m + e  =>  4 ab m <= 4 ab w + 2 e (a^2+b^2))
-- ============================================================================

theorem bs5_sign_cases (P : BSignPair) :
    (∃ u : BBin, bsign_equiv P (bsign_nonneg_of u)) ∨
    (∃ u : BBin, bsign_equiv P (bsign_neg (bsign_nonneg_of u))) := by
  rcases bsign_trichotomy P with h0 | ⟨p, hp⟩ | ⟨p, hn⟩
  · exact Or.inl ⟨BBin.zero, h0⟩
  · exact Or.inl ⟨BBin.pos p, hp⟩
  · exact Or.inr ⟨BBin.pos p, hn⟩

-- Key bound: `X <= Y + e`, `2U <= S`, `U = +u >= 0`, `e = +eps >= 0`
--   =>  4 U X <= 4 U Y + 2 e S.
theorem bs5_pair_K (u eps : BBin) (X Y S : BSignPair)
    (hx : bsign_le X (bsign_add Y (bsign_nonneg_of eps)))
    (hS : bsign_le (bs5_dbl (bsign_nonneg_of u)) S) :
    bsign_le (bs5_dbl (bs5_dbl (bsign_mul (bsign_nonneg_of u) X)))
      (bsign_add (bs5_dbl (bs5_dbl (bsign_mul (bsign_nonneg_of u) Y)))
                 (bs5_dbl (bsign_mul (bsign_nonneg_of eps) S))) := by
  have h1 := bsign_mul_nonneg_mono u X (bsign_add Y (bsign_nonneg_of eps)) hx
  have h1' := bs5_dbl_mono (bs5_dbl_mono h1)
  have h2 := bsign_mul_nonneg_mono eps _ _ hS
  have h2' := bs5_dbl_mono h2
  have h3 := bsign_le_add_mono _ _ _ _
    (bsign_le_refl (bs5_dbl (bs5_dbl (bsign_mul (bsign_nonneg_of u) Y)))) h2'
  have eq : bs5_dbl (bs5_dbl (bsign_mul (bsign_nonneg_of u) (bsign_add Y (bsign_nonneg_of eps)))) =
      bsign_add (bs5_dbl (bs5_dbl (bsign_mul (bsign_nonneg_of u) Y)))
                (bs5_dbl (bsign_mul (bsign_nonneg_of eps) (bs5_dbl (bsign_nonneg_of u)))) := by
    bs5_ring
  rw [eq] at h1'
  exact bsign_le_trans _ _ _ h1' h3

theorem bs5_pair_core (P m w : BSignPair) (eps : BBin) (S : BSignPair)
    (hS1 : bsign_le (bs5_dbl P) S) (hS2 : bsign_le (bs5_dbl (bsign_neg P)) S)
    (hlo : bsign_le (bsign_add m (bsign_neg (bsign_nonneg_of eps))) w)
    (hhi : bsign_le w (bsign_add m (bsign_nonneg_of eps))) :
    bsign_le (bs5_dbl (bs5_dbl (bsign_mul P m)))
      (bsign_add (bs5_dbl (bs5_dbl (bsign_mul P w)))
                 (bs5_dbl (bsign_mul (bsign_nonneg_of eps) S))) := by
  rcases bs5_sign_cases P with ⟨u, hPU⟩ | ⟨u, hPU⟩
  · -- `P ~ +u`
    have hS' : bsign_le (bs5_dbl (bsign_nonneg_of u)) S :=
      bsign_le_congr_both (bs5_dbl_congr hPU) (bsign_equiv_refl _) hS1
    have hmain := bs5_pair_K u eps m w S (bs5_G1 _ _ _ hlo) hS'
    refine bsign_le_congr_both ?_ ?_ hmain
    · exact bs5_dbl_congr (bs5_dbl_congr (bsign_equiv_symm _ _
        (bsign_mul_congr _ _ _ _ hPU (bsign_equiv_refl m))))
    · exact bsign_add_congr _ _ _ _
        (bs5_dbl_congr (bs5_dbl_congr (bsign_equiv_symm _ _
          (bsign_mul_congr _ _ _ _ hPU (bsign_equiv_refl w)))))
        (bsign_equiv_refl _)
  · -- `P ~ -u`
    have hnP : bsign_equiv (bsign_neg P) (bsign_nonneg_of u) := by
      have := bsign_equiv_neg_congr _ _ hPU
      rw [bsign_neg_invol] at this
      exact this
    have hS' : bsign_le (bs5_dbl (bsign_nonneg_of u)) S :=
      bsign_le_congr_both (bs5_dbl_congr hnP) (bsign_equiv_refl _) hS2
    have hmain := bs5_pair_K u eps w m S hhi hS'
    have hflip := bs5_G3 _ _ _ hmain
    refine bsign_le_congr_both ?_ ?_ hflip
    · -- `-(4 U m) ~ 4 (P m)`
      have h1 := bsign_mul_congr _ _ _ _ hPU (bsign_equiv_refl m)
      have h2 := bs5_dbl_congr (bs5_dbl_congr h1)
      have e : bs5_dbl (bs5_dbl (bsign_mul (bsign_neg (bsign_nonneg_of u)) m)) =
          bsign_neg (bs5_dbl (bs5_dbl (bsign_mul (bsign_nonneg_of u) m))) := by
        bs5_ring
      rw [e] at h2
      exact bsign_equiv_symm _ _ h2
    · have h1 := bsign_mul_congr _ _ _ _ hPU (bsign_equiv_refl w)
      have h2 := bs5_dbl_congr (bs5_dbl_congr h1)
      have e : bs5_dbl (bs5_dbl (bsign_mul (bsign_neg (bsign_nonneg_of u)) w)) =
          bsign_neg (bs5_dbl (bs5_dbl (bsign_mul (bsign_nonneg_of u) w))) := by
        bs5_ring
      rw [e] at h2
      exact bsign_add_congr _ _ _ _ (bsign_equiv_symm _ _ h2) (bsign_equiv_refl _)

theorem bs5_pair (a b m w : BSignPair) (eps : BBin)
    (hlo : bsign_le (bsign_add m (bsign_neg (bsign_nonneg_of eps))) w)
    (hhi : bsign_le w (bsign_add m (bsign_nonneg_of eps))) :
    bsign_le (bs5_dbl (bs5_dbl (bsign_mul (bsign_mul a b) m)))
      (bsign_add (bs5_dbl (bs5_dbl (bsign_mul (bsign_mul a b) w)))
                 (bs5_dbl (bsign_mul (bsign_nonneg_of eps)
                   (bsign_add (bsign_mul a a) (bsign_mul b b))))) := by
  have hS2 : bsign_le (bs5_dbl (bsign_neg (bsign_mul a b)))
      (bsign_add (bsign_mul a a) (bsign_mul b b)) := by
    have := bs5_neg_dbl_xy_le a b
    have e : bs5_dbl (bsign_neg (bsign_mul a b)) = bsign_neg (bs5_dbl (bsign_mul a b)) := by
      bs5_ring
    rw [e]; exact this
  exact bs5_pair_core _ m w eps _ (bs5_dbl_xy_le a b) hS2 hlo hhi


-- ============================================================================
-- SECTION 3: Copied Gram / diagonal / quadratic-form infrastructure (`bs5_*`)
-- ============================================================================

def bs5_vscale (s : BSignPair) : BVec → BVec
  | BVec.vnil       => BVec.vnil
  | BVec.vcons x xs => BVec.vcons (bsign_mul s x) (bs5_vscale s xs)

def bs5_vadd : BVec → BVec → BVec
  | BVec.vnil,       ys               => ys
  | xs,              BVec.vnil        => xs
  | BVec.vcons x xs, BVec.vcons y ys  => BVec.vcons (bsign_add x y) (bs5_vadd xs ys)

theorem bs5_dot_comm (u v : BVec) : bvec_dot u v = bvec_dot v u := by
  induction u generalizing v with
  | vnil => cases v <;> rfl
  | vcons x xs ih =>
    cases v with
    | vnil => rfl
    | vcons y ys => dsimp only [bvec_dot]; rw [bsign_mul_comm x y, ih ys]

theorem bs5_dot_scale_left (s : BSignPair) (u c : BVec) :
    bvec_dot (bs5_vscale s u) c = bsign_mul s (bvec_dot u c) := by
  induction u generalizing c with
  | vnil => dsimp only [bs5_vscale, bvec_dot]; rw [bsign_mul_zero_right]
  | vcons x xs ih =>
    cases c with
    | vnil => dsimp only [bs5_vscale, bvec_dot]; rw [bsign_mul_zero_right]
    | vcons z zs =>
      dsimp only [bs5_vscale, bvec_dot]
      rw [bsign_mul_assoc s x z, ih zs, ← bsign_mul_add_distrib]

theorem bs5_dot_add_left (u v c : BVec) :
    bvec_dot (bs5_vadd u v) c = bsign_add (bvec_dot u c) (bvec_dot v c) := by
  induction u generalizing v c with
  | vnil => dsimp only [bs5_vadd, bvec_dot]; rw [bsign_add_zero_left]
  | vcons x xs ih =>
    cases v with
    | vnil => dsimp only [bs5_vadd, bvec_dot]; rw [bsign_add_zero_right]
    | vcons y ys =>
      cases c with
      | vnil => dsimp only [bs5_vadd, bvec_dot]; rfl
      | vcons z zs =>
        dsimp only [bs5_vadd, bvec_dot]
        rw [bsign_mul_add_right, ih ys zs, bsign_add_four_swap]

def bs5_outer (w : BSignPair) : BVec → BVec → BMat
  | BVec.vnil,       _   => BMat.mnil
  | BVec.vcons x xs, psi => BMat.mcons (bs5_vscale (bsign_mul w x) psi) (bs5_outer w xs psi)

def bs5_madd : BMat → BMat → BMat
  | BMat.mnil,       B               => B
  | A,               BMat.mnil       => A
  | BMat.mcons r rs, BMat.mcons s ss => BMat.mcons (bs5_vadd r s) (bs5_madd rs ss)

-- `sum_i u_i (row_i . c)`
def bs5_quad_row : BMat → BVec → BVec → BSignPair
  | BMat.mnil,       _,               _ => bsign_zero
  | _,               BVec.vnil,       _ => bsign_zero
  | BMat.mcons r rs, BVec.vcons x xs, c =>
      bsign_add (bsign_mul x (bvec_dot r c)) (bs5_quad_row rs xs c)

def bs5_quad_eval (W : BMat) (c : BVec) : BSignPair := bs5_quad_row W c c

def bs5_gram : BVec → BMat → BMat
  | BVec.vnil,        _                  => BMat.mnil
  | _,                BMat.mnil          => BMat.mnil
  | BVec.vcons dk ds, BMat.mcons phi phs => bs5_madd (bs5_outer dk phi phi) (bs5_gram ds phs)

theorem bs5_quad_row_add (A B : BMat) (u c : BVec) :
    bs5_quad_row (bs5_madd A B) u c = bsign_add (bs5_quad_row A u c) (bs5_quad_row B u c) := by
  induction A generalizing B u with
  | mnil => dsimp only [bs5_madd, bs5_quad_row]; rw [bsign_add_zero_left]
  | mcons r rs ih =>
    cases B with
    | mnil => dsimp only [bs5_madd, bs5_quad_row]; rw [bsign_add_zero_right]
    | mcons s ss =>
      cases u with
      | vnil => dsimp only [bs5_madd, bs5_quad_row]; rfl
      | vcons x xs =>
        dsimp only [bs5_madd, bs5_quad_row]
        rw [bs5_dot_add_left, bsign_mul_add_distrib, ih ss xs, bsign_add_four_swap]

theorem bs5_quad_row_outer (w : BSignPair) (phi psi u c : BVec) :
    bs5_quad_row (bs5_outer w phi psi) u c =
    bsign_mul w (bsign_mul (bvec_dot u phi) (bvec_dot psi c)) := by
  induction phi generalizing u with
  | vnil =>
    dsimp only [bs5_outer, bs5_quad_row]
    have h0 : bvec_dot u BVec.vnil = bsign_zero := by cases u <;> rfl
    rw [h0, bsign_mul_zero_left, bsign_mul_zero_right]
  | vcons p ps ih =>
    cases u with
    | vnil =>
      dsimp only [bs5_outer, bs5_quad_row, bvec_dot]
      rw [bsign_mul_zero_left, bsign_mul_zero_right]
    | vcons x xs =>
      dsimp only [bs5_outer, bs5_quad_row, bvec_dot]
      rw [bs5_dot_scale_left, ih xs]
      rw [← bsign_mul_assoc x (bsign_mul w p) _, ← bsign_mul_assoc x w p, bsign_mul_comm x w,
          bsign_mul_assoc w x p, bsign_mul_assoc w (bsign_mul x p) (bvec_dot psi c)]
      rw [← bsign_mul_add_distrib, ← bsign_mul_add_right]

theorem bs5_gram_eq_sos (d : BVec) (rows : BMat) (c : BVec) :
    bs5_quad_row (bs5_gram d rows) c c = bldlt_sos_eval d rows c := by
  induction d generalizing rows with
  | vnil => rfl
  | vcons dk ds ih =>
    cases rows with
    | mnil => rfl
    | mcons phi phs =>
      dsimp only [bs5_gram, bldlt_sos_eval]
      rw [bs5_quad_row_add, bs5_quad_row_outer, bs5_dot_comm c phi, ih phs]

theorem bs5_gram_nonneg (d : BVec) (rows : BMat) (c : BVec) (hd : bvec_all_nonneg d) :
    bsign_le bsign_zero (bs5_quad_row (bs5_gram d rows) c c) := by
  rw [bs5_gram_eq_sos]
  exact bldlt_sos_nonneg_universal d rows c hd

-- diagonal matrix and its quadratic form `sum_k h_k c_k^2`
def bs5_dsq : BVec → BVec → BSignPair
  | BVec.vnil,        _               => bsign_zero
  | _,                BVec.vnil       => bsign_zero
  | BVec.vcons dk ds, BVec.vcons ck cs =>
      bsign_add (bsign_mul dk (bsign_mul ck ck)) (bs5_dsq ds cs)

def bs5_pzc : BMat → BMat
  | BMat.mnil       => BMat.mnil
  | BMat.mcons r rs => BMat.mcons (BVec.vcons bsign_zero r) (bs5_pzc rs)

def bs5_diag : BVec → BMat
  | BVec.vnil       => BMat.mnil
  | BVec.vcons d ds => BMat.mcons (BVec.vcons d BVec.vnil) (bs5_pzc (bs5_diag ds))

theorem bs5_quad_row_pzc (M : BMat) (xs : BVec) (ck : BSignPair) (cs : BVec) :
    bs5_quad_row (bs5_pzc M) xs (BVec.vcons ck cs) = bs5_quad_row M xs cs := by
  induction M generalizing xs with
  | mnil => rfl
  | mcons r rs ih =>
    cases xs with
    | vnil => rfl
    | vcons x xs =>
      dsimp only [bs5_pzc, bs5_quad_row, bvec_dot]
      rw [bsign_mul_zero_left, bsign_add_zero_left, ih xs]

theorem bs5_quad_diag_eq (d c : BVec) :
    bs5_quad_row (bs5_diag d) c c = bs5_dsq d c := by
  induction d generalizing c with
  | vnil => rfl
  | vcons dk ds ih =>
    cases c with
    | vnil => rfl
    | vcons ck cs =>
      dsimp only [bs5_diag, bs5_quad_row, bvec_dot, bs5_dsq]
      rw [bsign_add_zero_right, bs5_quad_row_pzc, ih cs, bsign_mul_comm ck (bsign_mul dk ck),
          bsign_mul_assoc dk ck ck]

def bs5_center (d : BVec) (rows : BMat) (h : BVec) : BMat :=
  bs5_madd (bs5_gram d rows) (bs5_diag h)

-- entrywise equivalence (structural, same shape)
-- NOTE: all four constructor pairs are listed explicitly (no `_` wildcard row), so Lean emits no `_sparseCasesOn`
-- auxiliary (which would pull `Nat.land` / `Nat.shiftRight` / `Nat.bitwise` into the .sat4 dependency closure).
def bs5_vequiv : BVec → BVec → Prop
  | BVec.vnil,       BVec.vnil       => True
  | BVec.vnil,       BVec.vcons _ _  => False
  | BVec.vcons _ _,  BVec.vnil       => False
  | BVec.vcons x xs, BVec.vcons y ys => bsign_equiv x y ∧ bs5_vequiv xs ys

def bs5_mequiv : BMat → BMat → Prop
  | BMat.mnil,       BMat.mnil       => True
  | BMat.mnil,       BMat.mcons _ _  => False
  | BMat.mcons _ _,  BMat.mnil       => False
  | BMat.mcons r rs, BMat.mcons s ss => bs5_vequiv r s ∧ bs5_mequiv rs ss

theorem bs5_dot_congr_left {r s : BVec} (c : BVec) (h : bs5_vequiv r s) :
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

theorem bs5_quad_row_congr {A B : BMat} (u c : BVec) (h : bs5_mequiv A B) :
    bsign_equiv (bs5_quad_row A u c) (bs5_quad_row B u c) := by
  induction A generalizing B u with
  | mnil => cases B with | mnil => exact bsign_equiv_refl _ | mcons _ _ => exact False.elim h
  | mcons r rs ih =>
    cases B with
    | mnil => exact False.elim h
    | mcons s ss =>
      cases u with
      | vnil => exact bsign_equiv_refl _
      | vcons x xs =>
        dsimp only [bs5_quad_row]
        exact bsign_add_congr _ _ _ _
          (bsign_mul_congr _ _ _ _ (bsign_equiv_refl x) (bs5_dot_congr_left c h.1))
          (ih xs h.2)


-- ============================================================================
-- SECTION 4: Row lemma, matrix lemma, residual = tau-weighted diagonal
-- ============================================================================

def bs5_vsum : BVec → BSignPair
  | BVec.vnil       => bsign_zero
  | BVec.vcons x xs => bsign_add x (bs5_vsum xs)

def bs5_rowsum : BMat → BVec
  | BMat.mnil       => BVec.vnil
  | BMat.mcons r rs => BVec.vcons (bs5_vsum r) (bs5_rowsum rs)

def bs5_colsum : BMat → BVec
  | BMat.mnil       => BVec.vnil
  | BMat.mcons r rs => bs5_vadd r (bs5_colsum rs)

-- `tau_i = (sum_j E_ij) + (sum_j E_ji)`: row sum plus column sum
def bs5_tau (E : BMat) : BVec := bs5_vadd (bs5_rowsum E) (bs5_colsum E)

def BS5VW : BVec → BVec → BVec → Prop
  | BVec.vnil,       BVec.vnil,       BVec.vnil       => True
  | BVec.vnil,       BVec.vnil,       BVec.vcons _ _  => False
  | BVec.vnil,       BVec.vcons _ _,  BVec.vnil       => False
  | BVec.vnil,       BVec.vcons _ _,  BVec.vcons _ _  => False
  | BVec.vcons _ _,  BVec.vnil,       BVec.vnil       => False
  | BVec.vcons _ _,  BVec.vnil,       BVec.vcons _ _  => False
  | BVec.vcons _ _,  BVec.vcons _ _,  BVec.vnil       => False
  | BVec.vcons w ws, BVec.vcons m ms, BVec.vcons e es =>
      ((∃ eps : BBin, e = bsign_nonneg_of eps) ∧
       bsign_le (bsign_add m (bsign_neg e)) w ∧ bsign_le w (bsign_add m e)) ∧ BS5VW ws ms es

def BS5MW (c : BVec) : BMat → BMat → BMat → Prop
  | BMat.mnil,       BMat.mnil,       BMat.mnil       => True
  | BMat.mnil,       BMat.mnil,       BMat.mcons _ _  => False
  | BMat.mnil,       BMat.mcons _ _,  BMat.mnil       => False
  | BMat.mnil,       BMat.mcons _ _,  BMat.mcons _ _  => False
  | BMat.mcons _ _,  BMat.mnil,       BMat.mnil       => False
  | BMat.mcons _ _,  BMat.mnil,       BMat.mcons _ _  => False
  | BMat.mcons _ _,  BMat.mcons _ _,  BMat.mnil       => False
  | BMat.mcons w ws, BMat.mcons m ms, BMat.mcons e es =>
      BS5VW w m e ∧ BSameVecLen e c ∧ BS5MW c ws ms es

inductive BS5Rows : BMat → BVec → Prop where
  | nil  : BS5Rows BMat.mnil BVec.vnil
  | cons {r : BVec} {rs : BMat} {x : BSignPair} {xs : BVec} :
      BS5Rows rs xs → BS5Rows (BMat.mcons r rs) (BVec.vcons x xs)

def bs5_vres (x : BSignPair) (e c : BVec) : BSignPair :=
  bsign_add (bsign_mul (bsign_mul x x) (bs5_vsum e)) (bs5_dsq e c)

def bs5_resid : BMat → BVec → BVec → BSignPair
  | BMat.mnil,       _,               _ => bsign_zero
  | _,               BVec.vnil,       _ => bsign_zero
  | BMat.mcons e es, BVec.vcons x xs, c => bsign_add (bs5_vres x e c) (bs5_resid es xs c)

theorem bs5_row (x : BSignPair) {e c : BVec} (hl : BSameVecLen e c) :
    ∀ {w m : BVec}, BS5VW w m e →
    bsign_le (bs5_dbl (bs5_dbl (bsign_mul x (bvec_dot m c))))
      (bsign_add (bs5_dbl (bs5_dbl (bsign_mul x (bvec_dot w c)))) (bs5_dbl (bs5_vres x e c))) := by
  induction hl with
  | nil =>
    intro w m h
    cases w with
    | vcons _ _ => cases m <;> exact False.elim h
    | vnil =>
      cases m with
      | vcons _ _ => exact False.elim h
      | vnil =>
        refine bs5_le_congr_eq ?_ ?_ (bsign_le_refl bsign_zero)
        · simp only [bvec_dot, bs5_dbl, bsign_mul_zero_right, bsign_add_zero_left]
        · simp only [bvec_dot, bs5_vres, bs5_vsum, bs5_dsq, bs5_dbl, bsign_mul_zero_right,
            bsign_add_zero_left]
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
        have hp := bs5_pair x c0 m0 w0 eps hlo hhi
        have hi := ih hrest
        have hsum := bsign_le_add_mono _ _ _ _ hp hi
        refine bs5_le_congr_eq ?_ ?_ hsum
        · simp only [bvec_dot]
          bs5_ring
        · simp only [bvec_dot, bs5_vres, bs5_vsum, bs5_dsq]
          bs5_ring

theorem bs5_mat (c : BVec) {u : BVec} {E : BMat} (hr : BS5Rows E u) :
    ∀ {W M : BMat}, BS5MW c W M E →
    bsign_le (bs5_dbl (bs5_dbl (bs5_quad_row M u c)))
      (bsign_add (bs5_dbl (bs5_dbl (bs5_quad_row W u c))) (bs5_dbl (bs5_resid E u c))) := by
  induction hr with
  | nil =>
    intro W M h
    cases W with
    | mcons _ _ => cases M <;> exact False.elim h
    | mnil =>
      cases M with
      | mcons _ _ => exact False.elim h
      | mnil =>
        refine bs5_le_congr_eq ?_ ?_ (bsign_le_refl bsign_zero)
        · simp only [bs5_quad_row, bs5_dbl, bsign_add_zero_left]
        · simp only [bs5_quad_row, bs5_resid, bs5_dbl, bsign_add_zero_left]
  | @cons e es x xs hs ih =>
    intro W M h
    cases W with
    | mnil => cases M <;> exact False.elim h
    | mcons w ws =>
      cases M with
      | mnil => exact False.elim h
      | mcons m ms =>
        obtain ⟨hv, hl, hrest⟩ := h
        have hrow := bs5_row x hl hv
        have hi := ih hrest
        have hsum := bsign_le_add_mono _ _ _ _ hrow hi
        refine bs5_le_congr_eq ?_ ?_ hsum
        · simp only [bs5_quad_row]
          bs5_ring
        · simp only [bs5_quad_row, bs5_resid]
          bs5_ring

theorem bs5_dsq_add_left (r s c : BVec) :
    bs5_dsq (bs5_vadd r s) c = bsign_add (bs5_dsq r c) (bs5_dsq s c) := by
  induction r generalizing s c with
  | vnil => dsimp only [bs5_vadd, bs5_dsq]; rw [bsign_add_zero_left]
  | vcons x xs ih =>
    cases s with
    | vnil => dsimp only [bs5_vadd, bs5_dsq]; rw [bsign_add_zero_right]
    | vcons y ys =>
      cases c with
      | vnil => dsimp only [bs5_vadd, bs5_dsq]; rfl
      | vcons z zs =>
        dsimp only [bs5_vadd, bs5_dsq]
        rw [ih ys zs]
        bs5_ring

theorem bs5_resid_eq (c : BVec) {u : BVec} {E : BMat} (hr : BS5Rows E u) :
    bs5_resid E u c = bsign_add (bs5_dsq (bs5_rowsum E) u) (bs5_dsq (bs5_colsum E) c) := by
  induction hr with
  | nil => rfl
  | @cons e es x xs hs ih =>
    simp only [bs5_resid, bs5_vres, bs5_rowsum, bs5_colsum, bs5_dsq, bs5_dsq_add_left, ih]
    bs5_ring

theorem bs5_resid_tau (c : BVec) {E : BMat} (hr : BS5Rows E c) :
    bs5_resid E c c = bs5_dsq (bs5_tau E) c := by
  rw [bs5_resid_eq c hr, bs5_tau, bs5_dsq_add_left]


-- ============================================================================
-- SECTION 5: Margin lemma, positivity of squares, final arithmetic
-- ============================================================================

def BS5Mar : BVec → BVec → BVec → Prop
  | BVec.vnil,       BVec.vnil,       BVec.vnil       => True
  | BVec.vcons h hs, BVec.vcons t ts, BVec.vcons m ms =>
      (bsign_equiv (bsign_add h h) (bsign_add (bsign_add t bs5_two) m) ∧
       ∃ u : BBin, m = bsign_nonneg_of u) ∧ BS5Mar hs ts ms
  | BVec.vnil, BVec.vnil, BVec.vcons _ _ => False
  | BVec.vnil, BVec.vcons _ _, BVec.vnil => False
  | BVec.vnil, BVec.vcons _ _, BVec.vcons _ _ => False
  | BVec.vcons _ _, BVec.vnil, BVec.vnil => False
  | BVec.vcons _ _, BVec.vnil, BVec.vcons _ _ => False
  | BVec.vcons _ _, BVec.vcons _ _, BVec.vnil => False

theorem bs5_mar_nonneg {h t m : BVec} (hm : BS5Mar h t m) : bvec_all_nonneg m := by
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

theorem bs5_margin (c : BVec) {h : BVec} (hl : BSameVecLen h c) :
    ∀ {t m : BVec}, BS5Mar h t m →
    bsign_equiv (bs5_dbl (bs5_dsq h c))
      (bsign_add (bsign_add (bs5_dsq t c) (bs5_dbl (bvec_dot c c))) (bs5_dsq m c)) := by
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
        have e1 : bs5_dbl (bs5_dsq (BVec.vcons h0 hs) (BVec.vcons c0 cs)) =
            bsign_add (bsign_mul (bsign_add h0 h0) (bsign_mul c0 c0)) (bs5_dbl (bs5_dsq hs cs)) := by
          simp only [bs5_dsq]
          bs5_ring
        have h2 := bsign_add_congr _ _ _ _
          (bsign_mul_congr _ _ _ _ hm1 (bsign_equiv_refl (bsign_mul c0 c0))) hi
        have e2 : bsign_add (bsign_mul (bsign_add (bsign_add t0 bs5_two) m0) (bsign_mul c0 c0))
              (bsign_add (bsign_add (bs5_dsq ts cs) (bs5_dbl (bvec_dot cs cs))) (bs5_dsq ms cs)) =
            bsign_add (bsign_add (bs5_dsq (BVec.vcons t0 ts) (BVec.vcons c0 cs))
                (bs5_dbl (bvec_dot (BVec.vcons c0 cs) (BVec.vcons c0 cs))))
              (bs5_dsq (BVec.vcons m0 ms) (BVec.vcons c0 cs)) := by
          simp only [bs5_dsq, bvec_dot, bs5_two]
          bs5_ring
        exact bs5_equiv_congr_eq e1.symm e2 h2

theorem bs5_dsq_nonneg (d c : BVec) (hd : bvec_all_nonneg d) :
    bsign_le bsign_zero (bs5_dsq d c) := by
  induction d generalizing c with
  | vnil => exact bsign_le_refl bsign_zero
  | vcons dk ds ih =>
    cases c with
    | vnil => exact bsign_le_refl bsign_zero
    | vcons ck cs =>
      rcases hd with ⟨⟨u, hu⟩, hds⟩
      dsimp only [bs5_dsq]
      have hm := bsign_mul_nonneg_mono u bsign_zero (bsign_mul ck ck) (bsign_sq_nonneg ck)
      rw [bsign_mul_zero_right] at hm
      have hh := bsign_le_congr_both (bsign_equiv_refl _)
        (bsign_mul_congr _ _ _ _ (bsign_equiv_symm _ _ hu) (bsign_equiv_refl _)) hm
      have hs := bsign_le_add_mono _ _ _ _ hh (ih cs hds)
      rw [bsign_add_zero_right] at hs
      exact hs

theorem bs5_dot_self_nonneg (c : BVec) : bsign_le bsign_zero (bvec_dot c c) := by
  induction c with
  | vnil => exact bsign_le_refl bsign_zero
  | vcons x xs ih =>
    dsimp only [bvec_dot]
    have hs := bsign_le_add_mono _ _ _ _ (bsign_sq_nonneg x) ih
    rw [bsign_add_zero_left] at hs
    exact hs

theorem bs5_dot_self_pos (c : BVec) (hnz : ¬ bvec_all_zero c) :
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
      have hs := bsign_le_add_mono _ _ _ _ hhead (bs5_dot_self_nonneg xs)
      rw [bsign_add_zero_right] at hs
      exact hs
    · have ht := ih hnz'
      have hs := bsign_le_add_mono _ _ _ _ (bsign_sq_nonneg x) ht
      rw [bsign_add_zero_left] at hs
      exact hs

theorem bs5_not_le_zero (Q : BSignPair)
    (h : bsign_le (bs5_dbl (bs5_dbl bsign_one)) (bs5_dbl (bs5_dbl Q))) :
    ¬ bsign_le Q bsign_zero := by
  intro hq
  have h1 := bs5_dbl_mono (bs5_dbl_mono hq)
  have h2 := bsign_le_trans _ _ _ h h1
  exact bsign_pos_not_le_zero (BPos.x0 (BPos.x0 BPos.one)) h2

theorem bs5_cancel4 (Q : BSignPair)
    (h : bsign_le (bs5_dbl (bs5_dbl bsign_one)) (bs5_dbl (bs5_dbl Q))) :
    bsign_le bsign_one Q ∧ ¬ bsign_equiv Q bsign_zero := by
  have hnle := bs5_not_le_zero Q h
  rcases bsign_trichotomy Q with h0 | ⟨p, hp⟩ | ⟨p, hn⟩
  · exact absurd (bsign_le_congr_both (bsign_equiv_refl _) h0 (bsign_le_refl Q)) hnle
  · exact ⟨bsign_le_congr_both (bsign_equiv_refl _) (bsign_equiv_symm _ _ hp) (bsign_pos_ge_one p),
      fun hz => hnle (bsign_le_congr_both (bsign_equiv_refl _) hz (bsign_le_refl Q))⟩
  · exfalso
    have hle : bsign_le (bsign_neg (bsign_nonneg_of (BBin.pos p))) bsign_zero :=
      bsign_le_neg_antitone bsign_zero (bsign_nonneg_of (BBin.pos p))
        (bsign_zero_le_nonneg _)
    exact hnle (bsign_le_congr_both (bsign_equiv_symm _ _ hn) (bsign_equiv_refl _) hle)

theorem bs5_final_arith (QM QW QG Hs R C Ms : BSignPair)
    (h1 : bsign_le (bs5_dbl (bs5_dbl QM)) (bsign_add (bs5_dbl (bs5_dbl QW)) (bs5_dbl R)))
    (h2 : bsign_equiv QM (bsign_add QG Hs)) (h3 : bsign_le bsign_zero QG)
    (h4 : bsign_equiv (bs5_dbl Hs) (bsign_add (bsign_add R (bs5_dbl C)) Ms))
    (h5 : bsign_le bsign_zero Ms) (h6 : bsign_le bsign_one C) :
    bsign_le (bs5_dbl (bs5_dbl bsign_one)) (bs5_dbl (bs5_dbl QW)) := by
  -- a: 4 <= 4C
  have ha := bs5_dbl_mono (bs5_dbl_mono h6)
  -- b: 4C <= 4C + 2Ms
  have hb : bsign_le (bs5_dbl (bs5_dbl C)) (bsign_add (bs5_dbl (bs5_dbl C)) (bs5_dbl Ms)) := by
    have := bsign_le_add_mono _ _ _ _ (bsign_le_refl (bs5_dbl (bs5_dbl C))) (bs5_dbl_mono h5)
    exact bs5_le_congr_eq (by simp only [bs5_dbl, bsign_add_zero_right]) rfl this
  -- c: Hs <= QM
  have hc : bsign_le Hs (bsign_add QG Hs) := by
    have := bsign_le_add_mono _ _ _ _ h3 (bsign_le_refl Hs)
    rw [bsign_add_zero_left] at this
    exact this
  have hc' : bsign_le (bs5_dbl (bs5_dbl Hs)) (bs5_dbl (bs5_dbl QM)) :=
    bsign_le_congr_both (bsign_equiv_refl _)
      (bs5_dbl_congr (bs5_dbl_congr (bsign_equiv_symm _ _ h2)))
      (bs5_dbl_mono (bs5_dbl_mono hc))
  have hd : bsign_le (bs5_dbl (bs5_dbl Hs)) (bsign_add (bs5_dbl (bs5_dbl QW)) (bs5_dbl R)) :=
    bsign_le_trans _ _ _ hc' h1
  have hH : bsign_equiv (bs5_dbl (bs5_dbl Hs))
      (bsign_add (bsign_add (bs5_dbl (bs5_dbl C)) (bs5_dbl Ms)) (bs5_dbl R)) := by
    have := bs5_dbl_congr h4
    refine bs5_equiv_congr_eq rfl ?_ this
    bs5_ring
  have he := bsign_le_congr_both hH (bsign_equiv_refl _) hd
  have hcancel := bs5_le_cancel_add_right _ _ _ he
  exact bsign_le_trans _ _ _ ha (bsign_le_trans _ _ _ hb hcancel)


-- ============================================================================
-- SECTION 6: Core bridge theorem over structural predicates
-- ============================================================================

theorem bs5_bridge_core (W M E : BMat) (d h mu : BVec) (rows : BMat) (c : BVec)
    (hM : bs5_mequiv M (bs5_center d rows h)) (hd : bvec_all_nonneg d)
    (hmw : BS5MW c W M E) (hrows : BS5Rows E c)
    (hmar : BS5Mar h (bs5_tau E) mu) (hlen : BSameVecLen h c) (hnz : ¬ bvec_all_zero c) :
    bsign_le bsign_one (bs5_quad_eval W c) ∧ ¬ bsign_equiv (bs5_quad_eval W c) bsign_zero := by
  have h1 := bs5_mat c hrows hmw
  rw [bs5_resid_tau c hrows] at h1
  have h2 : bsign_equiv (bs5_quad_row M c c)
      (bsign_add (bs5_quad_row (bs5_gram d rows) c c) (bs5_dsq h c)) := by
    have := bs5_quad_row_congr c c hM
    unfold bs5_center at this
    rw [bs5_quad_row_add, bs5_quad_diag_eq] at this
    exact this
  have h3 := bs5_gram_nonneg d rows c hd
  have h4 := bs5_margin c hlen hmar
  have h5 := bs5_dsq_nonneg mu c (bs5_mar_nonneg hmar)
  have h6 := bs5_dot_self_pos c hnz
  have hfin := bs5_final_arith _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6
  exact bs5_cancel4 _ hfin

-- ============================================================================
-- SECTION 7: `rfl`-checkable certificate checkers (BBit-valued) and soundness
-- ============================================================================

theorem bs5_band_sound (a b : BBit) (h : band a b = BBit.b1) : a = BBit.b1 ∧ b = BBit.b1 := by
  cases a with
  | b0 => exact absurd h (fun h' => by cases h')
  | b1 => exact ⟨rfl, h⟩

def bs5_bpos_eq : BPos → BPos → BBit
  | BPos.one,  BPos.one  => BBit.b1
  | BPos.one,  BPos.x0 _ => BBit.b0
  | BPos.one,  BPos.x1 _ => BBit.b0
  | BPos.x0 _, BPos.one  => BBit.b0
  | BPos.x0 p, BPos.x0 q => bs5_bpos_eq p q
  | BPos.x0 _, BPos.x1 _ => BBit.b0
  | BPos.x1 _, BPos.one  => BBit.b0
  | BPos.x1 _, BPos.x0 _ => BBit.b0
  | BPos.x1 p, BPos.x1 q => bs5_bpos_eq p q

theorem bs5_bpos_eq_sound (p : BPos) : ∀ {q : BPos}, bs5_bpos_eq p q = BBit.b1 → p = q := by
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

def bs5_bbin_eq : BBin → BBin → BBit
  | BBin.zero,  BBin.zero  => BBit.b1
  | BBin.zero,  BBin.pos _ => BBit.b0
  | BBin.pos _, BBin.zero  => BBit.b0
  | BBin.pos p, BBin.pos q => bs5_bpos_eq p q

theorem bs5_bbin_eq_sound {a b : BBin} (h : bs5_bbin_eq a b = BBit.b1) : a = b := by
  cases a with
  | zero =>
    cases b with
    | zero => rfl
    | pos _ => cases h
  | pos p =>
    cases b with
    | zero => cases h
    | pos q => exact congrArg BBin.pos (bs5_bpos_eq_sound p h)

def bs5_equiv_chk (x y : BSignPair) : BBit :=
  bs5_bbin_eq (badd x.pos y.neg) (badd y.pos x.neg)

theorem bs5_equiv_chk_sound {x y : BSignPair} (h : bs5_equiv_chk x y = BBit.b1) :
    bsign_equiv x y := bs5_bbin_eq_sound h

def bs5_nn_chk (x : BSignPair) : BBit :=
  match x.neg with
  | BBin.zero  => BBit.b1
  | BBin.pos _ => BBit.b0

theorem bs5_nn_chk_sound {x : BSignPair} (h : bs5_nn_chk x = BBit.b1) :
    ∃ u : BBin, x = bsign_nonneg_of u := by
  cases x with
  | mk p n =>
    cases n with
    | zero => exact ⟨p, rfl⟩
    | pos _ => cases h

def bs5_vequiv_chk : BVec → BVec → BBit
  | BVec.vnil,       BVec.vnil       => BBit.b1
  | BVec.vcons x xs, BVec.vcons y ys => band (bs5_equiv_chk x y) (bs5_vequiv_chk xs ys)
  | BVec.vnil, BVec.vcons _ _ => BBit.b0
  | BVec.vcons _ _, BVec.vnil => BBit.b0

theorem bs5_vequiv_sound : ∀ {r s : BVec}, bs5_vequiv_chk r s = BBit.b1 → bs5_vequiv r s := by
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
      obtain ⟨h1, h2⟩ := bs5_band_sound _ _ h
      exact ⟨bs5_equiv_chk_sound h1, ih h2⟩

def bs5_mequiv_chk : BMat → BMat → BBit
  | BMat.mnil,       BMat.mnil       => BBit.b1
  | BMat.mcons r rs, BMat.mcons s ss => band (bs5_vequiv_chk r s) (bs5_mequiv_chk rs ss)
  | BMat.mnil, BMat.mcons _ _ => BBit.b0
  | BMat.mcons _ _, BMat.mnil => BBit.b0

theorem bs5_mequiv_sound : ∀ {A B : BMat}, bs5_mequiv_chk A B = BBit.b1 → bs5_mequiv A B := by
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
      obtain ⟨h1, h2⟩ := bs5_band_sound _ _ h
      exact ⟨bs5_vequiv_sound h1, ih h2⟩

def bs5_vnn_chk : BVec → BBit
  | BVec.vnil       => BBit.b1
  | BVec.vcons x xs => band (bs5_nn_chk x) (bs5_vnn_chk xs)

theorem bs5_vnn_sound : ∀ {d : BVec}, bs5_vnn_chk d = BBit.b1 → bvec_all_nonneg d := by
  intro d
  induction d with
  | vnil => intro _; exact trivial
  | vcons x xs ih =>
    intro h
    obtain ⟨h1, h2⟩ := bs5_band_sound _ _ h
    obtain ⟨u, hu⟩ := bs5_nn_chk_sound h1
    subst hu
    exact ⟨⟨u, bsign_equiv_refl _⟩, ih h2⟩

def bs5_vlen_chk : BVec → BVec → BBit
  | BVec.vnil,       BVec.vnil       => BBit.b1
  | BVec.vcons _ xs, BVec.vcons _ ys => bs5_vlen_chk xs ys
  | BVec.vnil, BVec.vcons _ _ => BBit.b0
  | BVec.vcons _ _, BVec.vnil => BBit.b0

theorem bs5_vlen_sound : ∀ {a b : BVec}, bs5_vlen_chk a b = BBit.b1 → BSameVecLen a b := by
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

theorem bs5_len_trans {a b c : BVec} (h1 : BSameVecLen a b) (h2 : BSameVecLen b c) :
    BSameVecLen a c := by
  induction h1 generalizing c with
  | nil => cases h2; exact BSameVecLen.nil
  | cons _ ih =>
    cases h2 with
    | cons h2' => exact BSameVecLen.cons (ih h2')

def bs5_lens_chk (n : BVec) : BMat → BBit
  | BMat.mnil       => BBit.b1
  | BMat.mcons r rs => band (bs5_vlen_chk r n) (bs5_lens_chk n rs)

def bs5_rows_chk : BMat → BVec → BBit
  | BMat.mnil,       BVec.vnil       => BBit.b1
  | BMat.mcons _ rs, BVec.vcons _ xs => bs5_rows_chk rs xs
  | BMat.mnil, BVec.vcons _ _ => BBit.b0
  | BMat.mcons _ _, BVec.vnil => BBit.b0

theorem bs5_rows_sound : ∀ {E : BMat} {v : BVec}, bs5_rows_chk E v = BBit.b1 → BS5Rows E v := by
  intro E
  induction E with
  | mnil =>
    intro v h
    cases v with
    | vnil => exact BS5Rows.nil
    | vcons _ _ => cases h
  | mcons r rs ih =>
    intro v h
    cases v with
    | vnil => cases h
    | vcons x xs => exact BS5Rows.cons (ih h)

theorem bs5_rows_trans {E : BMat} {a b : BVec} (h1 : BS5Rows E a) (h2 : BSameVecLen a b) :
    BS5Rows E b := by
  induction h1 generalizing b with
  | nil => cases h2; exact BS5Rows.nil
  | cons _ ih =>
    cases h2 with
    | cons h2' => exact BS5Rows.cons (ih h2')

-- `E` is `|h| x |h|`
def bs5_shape_chk (h : BVec) (E : BMat) : BBit :=
  band (bs5_rows_chk E h) (bs5_lens_chk h E)

def bs5_mar_chk : BVec → BVec → BVec → BBit
  | BVec.vnil,       BVec.vnil,       BVec.vnil       => BBit.b1
  | BVec.vcons h hs, BVec.vcons t ts, BVec.vcons m ms =>
      band (bs5_equiv_chk (bsign_add h h) (bsign_add (bsign_add t bs5_two) m))
        (band (bs5_nn_chk m) (bs5_mar_chk hs ts ms))
  | BVec.vnil, BVec.vnil, BVec.vcons _ _ => BBit.b0
  | BVec.vnil, BVec.vcons _ _, BVec.vnil => BBit.b0
  | BVec.vnil, BVec.vcons _ _, BVec.vcons _ _ => BBit.b0
  | BVec.vcons _ _, BVec.vnil, BVec.vnil => BBit.b0
  | BVec.vcons _ _, BVec.vnil, BVec.vcons _ _ => BBit.b0
  | BVec.vcons _ _, BVec.vcons _ _, BVec.vnil => BBit.b0

theorem bs5_mar_sound : ∀ {h t m : BVec}, bs5_mar_chk h t m = BBit.b1 → BS5Mar h t m := by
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
        obtain ⟨c1, c2⟩ := bs5_band_sound _ _ hc
        obtain ⟨c3, c4⟩ := bs5_band_sound _ _ c2
        exact ⟨⟨bs5_equiv_chk_sound c1, bs5_nn_chk_sound c3⟩, ih c4⟩

-- interval box with slack witnesses
def bs5_box_row_chk : BVec → BVec → BVec → BVec → BVec → BVec → BBit
  | BVec.vnil, BVec.vnil, BVec.vnil, BVec.vnil, BVec.vnil, BVec.vnil => BBit.b1
  | BVec.vcons lo los, BVec.vcons hi his, BVec.vcons m ms, BVec.vcons e es,
    BVec.vcons sl sls, BVec.vcons sh shs =>
      band (bs5_equiv_chk (bsign_add (bsign_add m (bsign_neg e)) sl) lo)
        (band (bs5_equiv_chk (bsign_add hi sh) (bsign_add m e))
          (band (bs5_nn_chk e)
            (band (bs5_nn_chk sl)
              (band (bs5_nn_chk sh) (bs5_box_row_chk los his ms es sls shs)))))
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

def BS5InBoxV : BVec → BVec → BVec → Prop
  | BVec.vnil,       BVec.vnil,       BVec.vnil       => True
  | BVec.vcons lo los, BVec.vcons hi his, BVec.vcons w ws =>
      (bsign_le lo w ∧ bsign_le w hi) ∧ BS5InBoxV los his ws
  | BVec.vnil, BVec.vnil, BVec.vcons _ _ => False
  | BVec.vnil, BVec.vcons _ _, BVec.vnil => False
  | BVec.vnil, BVec.vcons _ _, BVec.vcons _ _ => False
  | BVec.vcons _ _, BVec.vnil, BVec.vnil => False
  | BVec.vcons _ _, BVec.vnil, BVec.vcons _ _ => False
  | BVec.vcons _ _, BVec.vcons _ _, BVec.vnil => False

theorem bs5_box_row_sound (lo : BVec) : ∀ {hi m e sl sh w : BVec},
    bs5_box_row_chk lo hi m e sl sh = BBit.b1 → BS5InBoxV lo hi w → BS5VW w m e := by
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
    obtain ⟨c1, c2⟩ := bs5_band_sound _ _ hchk
    obtain ⟨c3, c4⟩ := bs5_band_sound _ _ c2
    obtain ⟨c5, c6⟩ := bs5_band_sound _ _ c4
    obtain ⟨c7, c8⟩ := bs5_band_sound _ _ c6
    obtain ⟨c9, c10⟩ := bs5_band_sound _ _ c8
    obtain ⟨eps, he⟩ := bs5_nn_chk_sound c5
    obtain ⟨sg, hsl⟩ := bs5_nn_chk_sound c7
    obtain ⟨tg, hsh⟩ := bs5_nn_chk_sound c9
    have h1 := bs5_equiv_chk_sound c1
    have h3 := bs5_equiv_chk_sound c3
    subst hsl
    subst hsh
    subst he
    obtain ⟨⟨hlw, hwh⟩, hin'⟩ := hin
    refine ⟨⟨⟨eps, rfl⟩, ?_, ?_⟩, ih c10 hin'⟩
    · exact bsign_le_trans _ _ _ ⟨sg, h1⟩ hlw
    · exact bsign_le_trans _ _ _ hwh ⟨tg, h3⟩

def bs5_box_chk : BMat → BMat → BMat → BMat → BMat → BMat → BBit
  | BMat.mnil, BMat.mnil, BMat.mnil, BMat.mnil, BMat.mnil, BMat.mnil => BBit.b1
  | BMat.mcons lo los, BMat.mcons hi his, BMat.mcons m ms, BMat.mcons e es,
    BMat.mcons sl sls, BMat.mcons sh shs =>
      band (bs5_box_row_chk lo hi m e sl sh) (bs5_box_chk los his ms es sls shs)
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

def BS5InBox : BMat → BMat → BMat → Prop
  | BMat.mnil,         BMat.mnil,         BMat.mnil       => True
  | BMat.mcons lo los, BMat.mcons hi his, BMat.mcons w ws =>
      BS5InBoxV lo hi w ∧ BS5InBox los his ws
  | BMat.mnil, BMat.mnil, BMat.mcons _ _ => False
  | BMat.mnil, BMat.mcons _ _, BMat.mnil => False
  | BMat.mnil, BMat.mcons _ _, BMat.mcons _ _ => False
  | BMat.mcons _ _, BMat.mnil, BMat.mnil => False
  | BMat.mcons _ _, BMat.mnil, BMat.mcons _ _ => False
  | BMat.mcons _ _, BMat.mcons _ _, BMat.mnil => False

theorem bs5_box_sound (c h : BVec) (hl : BSameVecLen h c) (lo : BMat) :
    ∀ {hi m e sl sh w : BMat},
    bs5_box_chk lo hi m e sl sh = BBit.b1 → BS5InBox lo hi w → bs5_lens_chk h e = BBit.b1 →
    BS5MW c w m e := by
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
    obtain ⟨c1, c2⟩ := bs5_band_sound _ _ hchk
    obtain ⟨l1, l2⟩ := bs5_band_sound _ _ hlc
    exact ⟨bs5_box_row_sound l c1 hin.1, bs5_len_trans (bs5_vlen_sound l1) hl, ih c2 hin.2 l2⟩

-- ============================================================================
-- SECTION 8: Public certificate predicates and the MASTER THEOREM
-- ============================================================================

def BS5BoxWit (Lo Hi M E SL SH : BMat) : Prop := bs5_box_chk Lo Hi M E SL SH = BBit.b1
def BS5MarginWit (h tau mu : BVec) : Prop := bs5_mar_chk h tau mu = BBit.b1
def BS5CenterEq (M : BMat) (d : BVec) (rows : BMat) (h : BVec) : Prop :=
  bs5_mequiv_chk M (bs5_center d rows h) = BBit.b1
def BS5NonnegVec (d : BVec) : Prop := bs5_vnn_chk d = BBit.b1
def BS5Shape (h : BVec) (E : BMat) : Prop := bs5_shape_chk h E = BBit.b1

theorem bs5_interval_gram_bridge (Lo Hi W M E SL SH : BMat) (d h mu : BVec) (rows : BMat)
    (c : BVec)
    (hM : BS5CenterEq M d rows h) (hd : BS5NonnegVec d)
    (hbox : BS5BoxWit Lo Hi M E SL SH) (hmar : BS5MarginWit h (bs5_tau E) mu)
    (hshape : BS5Shape h E) (hW : BS5InBox Lo Hi W)
    (hlen : BSameVecLen h c) (hnz : ¬ bvec_all_zero c) :
    bsign_le bsign_one (bs5_quad_eval W c) ∧ ¬ bsign_equiv (bs5_quad_eval W c) bsign_zero := by
  obtain ⟨hr, hln⟩ := bs5_band_sound _ _ hshape
  have hmw : BS5MW c W M E := bs5_box_sound c h hlen Lo hbox hW hln
  exact bs5_bridge_core W M E d h mu rows c (bs5_mequiv_sound hM) (bs5_vnn_sound hd) hmw
    (bs5_rows_trans (bs5_rows_sound hr) hlen) (bs5_mar_sound hmar) hlen hnz


-- ============================================================================
-- SECTION 9: One-shot certificate predicate for concrete data (`rfl`-dischargeable)
-- ============================================================================

def bs5_cert_chk (Lo Hi M E SL SH : BMat) (d h mu : BVec) (rows : BMat) : BBit :=
  band (bs5_mequiv_chk M (bs5_center d rows h))
    (band (bs5_vnn_chk d)
      (band (bs5_box_chk Lo Hi M E SL SH)
        (band (bs5_mar_chk h (bs5_tau E) mu) (bs5_shape_chk h E))))

def BS5Cert (Lo Hi M E SL SH : BMat) (d h mu : BVec) (rows : BMat) : Prop :=
  bs5_cert_chk Lo Hi M E SL SH d h mu rows = BBit.b1

theorem bs5_cert_unpack {Lo Hi M E SL SH : BMat} {d h mu : BVec} {rows : BMat}
    (hc : BS5Cert Lo Hi M E SL SH d h mu rows) :
    BS5CenterEq M d rows h ∧ BS5NonnegVec d ∧ BS5BoxWit Lo Hi M E SL SH ∧
    BS5MarginWit h (bs5_tau E) mu ∧ BS5Shape h E := by
  obtain ⟨c1, c2⟩ := bs5_band_sound _ _ hc
  obtain ⟨c3, c4⟩ := bs5_band_sound _ _ c2
  obtain ⟨c5, c6⟩ := bs5_band_sound _ _ c4
  obtain ⟨c7, c8⟩ := bs5_band_sound _ _ c6
  exact ⟨c1, c3, c5, c7, c8⟩

-- Universal-in-`W`, universal-in-`c` form: once `BS5Cert ... := rfl` is checked for concrete data,
-- EVERY integer matrix `W` inside the box `[Lo, Hi]` is strictly positive definite.
theorem bs5_interval_gram_bridge_cert (Lo Hi W M E SL SH : BMat) (d h mu : BVec) (rows : BMat)
    (c : BVec) (hc : BS5Cert Lo Hi M E SL SH d h mu rows)
    (hW : BS5InBox Lo Hi W) (hlen : BSameVecLen h c) (hnz : ¬ bvec_all_zero c) :
    bsign_le bsign_one (bs5_quad_eval W c) ∧ ¬ bsign_equiv (bs5_quad_eval W c) bsign_zero := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := bs5_cert_unpack hc
  exact bs5_interval_gram_bridge Lo Hi W M E SL SH d h mu rows c c1 c2 c3 c4 c5 hW hlen hnz


-- ============================================================================
-- SECTION 10: Complex Hermitian -> real 2n x 2n block reduction
--   H = A + iB, z = x + iy.   Re z*Hz = x^T A x + y^T A y + y^T B x - x^T B y
--   = (x;y)^T [[A, -B],[B, A]] (x;y).   No symmetry / skew hypothesis on A, B is used.
-- ============================================================================

def bs5_vapp : BVec → BVec → BVec
  | BVec.vnil,       ys => ys
  | BVec.vcons x xs, ys => BVec.vcons x (bs5_vapp xs ys)

def bs5_vneg : BVec → BVec
  | BVec.vnil       => BVec.vnil
  | BVec.vcons x xs => BVec.vcons (bsign_neg x) (bs5_vneg xs)

def bs5_mneg : BMat → BMat
  | BMat.mnil       => BMat.mnil
  | BMat.mcons r rs => BMat.mcons (bs5_vneg r) (bs5_mneg rs)

-- row-wise concatenation `[S | T]`
def bs5_hcat : BMat → BMat → BMat
  | BMat.mnil,       _               => BMat.mnil
  | BMat.mcons _ _,  BMat.mnil       => BMat.mnil
  | BMat.mcons r rs, BMat.mcons s ss => BMat.mcons (bs5_vapp r s) (bs5_hcat rs ss)

-- vertical stacking
def bs5_mapp : BMat → BMat → BMat
  | BMat.mnil,       N => N
  | BMat.mcons r rs, N => BMat.mcons r (bs5_mapp rs N)

def bs5_blk (TL TR BL BR : BMat) : BMat := bs5_mapp (bs5_hcat TL TR) (bs5_hcat BL BR)

-- Re z*Hz  =  x^T A x + y^T A y + y^T B x - x^T B y
def bs5_cquad_re (A B : BMat) (x y : BVec) : BSignPair :=
  bsign_add (bsign_add (bs5_quad_row A x x) (bs5_quad_row A y y))
            (bsign_add (bs5_quad_row B y x) (bsign_neg (bs5_quad_row B x y)))

-- ---- length / zero-vector lemmas ------------------------------------------------

theorem bs5_len_app : ∀ {a b : BVec}, BSameVecLen a b → ∀ {a' b' : BVec}, BSameVecLen a' b' →
    BSameVecLen (bs5_vapp a a') (bs5_vapp b b') := by
  intro a b h
  induction h with
  | nil => intro a' b' h'; exact h'
  | cons _ ih => intro a' b' h'; exact BSameVecLen.cons (ih h')

theorem bs5_not_allzero_app (x y : BVec) (h : ¬ (bvec_all_zero x ∧ bvec_all_zero y)) :
    ¬ bvec_all_zero (bs5_vapp x y) := by
  intro hz
  apply h
  have key : ∀ (x : BVec) (y : BVec), bvec_all_zero (bs5_vapp x y) →
      bvec_all_zero x ∧ bvec_all_zero y := by
    intro x
    induction x with
    | vnil => intro y hy; exact ⟨trivial, hy⟩
    | vcons a as ih =>
      intro y hy
      have hr := ih y hy.2
      exact ⟨⟨hy.1, hr.1⟩, hr.2⟩
  exact key x y hz

-- ---- structural row count / row length predicates ----------------------------------

def BS5Lens (n : BVec) : BMat → Prop
  | BMat.mnil       => True
  | BMat.mcons r rs => BSameVecLen r n ∧ BS5Lens n rs

theorem bs5_lens_sound (n : BVec) : ∀ {M : BMat}, bs5_lens_chk n M = BBit.b1 → BS5Lens n M := by
  intro M
  induction M with
  | mnil => intro _; exact trivial
  | mcons r rs ih =>
    intro h
    obtain ⟨h1, h2⟩ := bs5_band_sound _ _ h
    exact ⟨bs5_vlen_sound h1, ih h2⟩

theorem bs5_lens_trans {h x : BVec} (hx : BSameVecLen h x) : ∀ {M : BMat}, BS5Lens h M → BS5Lens x M := by
  intro M
  induction M with
  | mnil => intro _; exact trivial
  | mcons r rs ih => intro hm; exact ⟨bs5_len_trans hm.1 hx, ih hm.2⟩

theorem bs5_inboxv_len : ∀ {lo hi w : BVec}, BS5InBoxV lo hi w → BSameVecLen w lo := by
  intro lo
  induction lo with
  | vnil =>
    intro hi w h
    cases hi with
    | vcons _ _ => cases w <;> exact False.elim h
    | vnil =>
      cases w with
      | vcons _ _ => exact False.elim h
      | vnil => exact BSameVecLen.nil
  | vcons l ls ih =>
    intro hi w h
    cases hi with
    | vnil => cases w <;> exact False.elim h
    | vcons a as =>
      cases w with
      | vnil => exact False.elim h
      | vcons c cs => exact BSameVecLen.cons (ih h.2)

theorem bs5_inbox_lens (n : BVec) : ∀ {lo hi w : BMat}, BS5InBox lo hi w → BS5Lens n lo → BS5Lens n w := by
  intro lo
  induction lo with
  | mnil =>
    intro hi w h _
    cases hi with
    | mcons _ _ => cases w <;> exact False.elim h
    | mnil =>
      cases w with
      | mcons _ _ => exact False.elim h
      | mnil => exact trivial
  | mcons l ls ih =>
    intro hi w h hl
    cases hi with
    | mnil => cases w <;> exact False.elim h
    | mcons a as =>
      cases w with
      | mnil => exact False.elim h
      | mcons c cs => exact ⟨bs5_len_trans (bs5_inboxv_len h.1) hl.1, ih h.2 hl.2⟩

theorem bs5_inbox_rows {u : BVec} {lo : BMat} (hr : BS5Rows lo u) :
    ∀ {hi w : BMat}, BS5InBox lo hi w → BS5Rows hi u ∧ BS5Rows w u := by
  induction hr with
  | nil =>
    intro hi w h
    cases hi with
    | mcons _ _ => cases w <;> exact False.elim h
    | mnil =>
      cases w with
      | mcons _ _ => exact False.elim h
      | mnil => exact ⟨BS5Rows.nil, BS5Rows.nil⟩
  | cons hs ih =>
    intro hi w h
    cases hi with
    | mnil => cases w <;> exact False.elim h
    | mcons a as =>
      cases w with
      | mnil => exact False.elim h
      | mcons c cs =>
        have := ih h.2
        exact ⟨BS5Rows.cons this.1, BS5Rows.cons this.2⟩

theorem bs5_rows_mneg {u : BVec} {M : BMat} (hr : BS5Rows M u) : BS5Rows (bs5_mneg M) u := by
  induction hr with
  | nil => exact BS5Rows.nil
  | cons _ ih => exact BS5Rows.cons ih

theorem bs5_rows_hcat {u : BVec} {S : BMat} (hr : BS5Rows S u) :
    ∀ {T : BMat}, BS5Rows T u → BS5Rows (bs5_hcat S T) u := by
  induction hr with
  | nil =>
    intro T hT
    cases hT
    exact BS5Rows.nil
  | cons _ ih =>
    intro T hT
    cases hT with
    | cons hT' => exact BS5Rows.cons (ih hT')

-- ---- box lemmas for the block data ------------------------------------------------------

theorem bs5_inboxv_app : ∀ {lo hi w : BVec}, BS5InBoxV lo hi w →
    ∀ {lo' hi' w' : BVec}, BS5InBoxV lo' hi' w' →
    BS5InBoxV (bs5_vapp lo lo') (bs5_vapp hi hi') (bs5_vapp w w') := by
  intro lo
  induction lo with
  | vnil =>
    intro hi w h lo' hi' w' h'
    cases hi with
    | vcons _ _ => cases w <;> exact False.elim h
    | vnil =>
      cases w with
      | vcons _ _ => exact False.elim h
      | vnil => exact h'
  | vcons l ls ih =>
    intro hi w h lo' hi' w' h'
    cases hi with
    | vnil => cases w <;> exact False.elim h
    | vcons a as =>
      cases w with
      | vnil => exact False.elim h
      | vcons c cs => exact ⟨h.1, ih h.2 h'⟩

theorem bs5_inboxv_neg : ∀ {lo hi w : BVec}, BS5InBoxV lo hi w →
    BS5InBoxV (bs5_vneg hi) (bs5_vneg lo) (bs5_vneg w) := by
  intro lo
  induction lo with
  | vnil =>
    intro hi w h
    cases hi with
    | vcons _ _ => cases w <;> exact False.elim h
    | vnil =>
      cases w with
      | vcons _ _ => exact False.elim h
      | vnil => exact trivial
  | vcons l ls ih =>
    intro hi w h
    cases hi with
    | vnil => cases w <;> exact False.elim h
    | vcons a as =>
      cases w with
      | vnil => exact False.elim h
      | vcons c cs =>
        exact ⟨⟨bsign_le_neg_antitone _ _ h.1.2, bsign_le_neg_antitone _ _ h.1.1⟩, ih h.2⟩

theorem bs5_inbox_mneg : ∀ {lo hi w : BMat}, BS5InBox lo hi w →
    BS5InBox (bs5_mneg hi) (bs5_mneg lo) (bs5_mneg w) := by
  intro lo
  induction lo with
  | mnil =>
    intro hi w h
    cases hi with
    | mcons _ _ => cases w <;> exact False.elim h
    | mnil =>
      cases w with
      | mcons _ _ => exact False.elim h
      | mnil => exact trivial
  | mcons l ls ih =>
    intro hi w h
    cases hi with
    | mnil => cases w <;> exact False.elim h
    | mcons a as =>
      cases w with
      | mnil => exact False.elim h
      | mcons c cs => exact ⟨bs5_inboxv_neg h.1, ih h.2⟩

theorem bs5_inbox_mapp : ∀ {lo hi w : BMat}, BS5InBox lo hi w →
    ∀ {lo' hi' w' : BMat}, BS5InBox lo' hi' w' →
    BS5InBox (bs5_mapp lo lo') (bs5_mapp hi hi') (bs5_mapp w w') := by
  intro lo
  induction lo with
  | mnil =>
    intro hi w h lo' hi' w' h'
    cases hi with
    | mcons _ _ => cases w <;> exact False.elim h
    | mnil =>
      cases w with
      | mcons _ _ => exact False.elim h
      | mnil => exact h'
  | mcons l ls ih =>
    intro hi w h lo' hi' w' h'
    cases hi with
    | mnil => cases w <;> exact False.elim h
    | mcons a as =>
      cases w with
      | mnil => exact False.elim h
      | mcons c cs => exact ⟨h.1, ih h.2 h'⟩

theorem bs5_inbox_hcat {u : BVec} {lo : BMat} (hr : BS5Rows lo u) :
    ∀ {lo' : BMat}, BS5Rows lo' u → ∀ {hi w hi' w' : BMat},
    BS5InBox lo hi w → BS5InBox lo' hi' w' →
    BS5InBox (bs5_hcat lo lo') (bs5_hcat hi hi') (bs5_hcat w w') := by
  induction hr with
  | nil =>
    intro lo' hr' hi w hi' w' h h'
    cases hr'
    cases hi with
    | mcons _ _ => cases w <;> exact False.elim h
    | mnil =>
      cases w with
      | mcons _ _ => exact False.elim h
      | mnil => exact trivial
  | cons hs ih =>
    intro lo' hr' hi w hi' w' h h'
    cases hr' with
    | cons hs' =>
      cases hi with
      | mnil => cases w <;> exact False.elim h
      | mcons a as =>
        cases w with
        | mnil => exact False.elim h
        | mcons c cs =>
          cases hi' with
          | mnil => cases w' <;> exact False.elim h'
          | mcons a' as' =>
            cases w' with
            | mnil => exact False.elim h'
            | mcons c' cs' => exact ⟨bs5_inboxv_app h.1 h'.1, ih hs' h.2 h'.2⟩

-- the 2n x 2n box of [[A,-B],[B,A]] from the boxes of A and B
theorem bs5_inbox_blk {n : BVec} {A_Lo A_Hi A B_Lo B_Hi B : BMat}
    (rA : BS5Rows A_Lo n) (rB : BS5Rows B_Lo n)
    (hA : BS5InBox A_Lo A_Hi A) (hB : BS5InBox B_Lo B_Hi B) :
    BS5InBox (bs5_blk A_Lo (bs5_mneg B_Hi) B_Lo A_Lo)
             (bs5_blk A_Hi (bs5_mneg B_Lo) B_Hi A_Hi)
             (bs5_blk A (bs5_mneg B) B A) := by
  have rBH := (bs5_inbox_rows rB hB).1
  have hn := bs5_inbox_mneg hB
  unfold bs5_blk
  exact bs5_inbox_mapp (bs5_inbox_hcat rA (bs5_rows_mneg rBH) hA hn)
    (bs5_inbox_hcat rB rA hB hA)

-- ---- quadratic form of the block matrix --------------------------------------------------

theorem bs5_dot_app : ∀ {r x : BVec}, BSameVecLen r x → ∀ (s y : BVec),
    bvec_dot (bs5_vapp r s) (bs5_vapp x y) = bsign_add (bvec_dot r x) (bvec_dot s y) := by
  intro r x h
  induction h with
  | nil =>
    intro s y
    dsimp only [bs5_vapp, bvec_dot]
    rw [bsign_add_zero_left]
  | @cons a b rs xs hs ih =>
    intro s y
    dsimp only [bs5_vapp, bvec_dot]
    rw [ih s y, bsign_add_assoc]

theorem bs5_quad_mapp (c : BVec) (N : BMat) (y : BVec) {M : BMat} {x : BVec} (hr : BS5Rows M x) :
    bs5_quad_row (bs5_mapp M N) (bs5_vapp x y) c =
    bsign_add (bs5_quad_row M x c) (bs5_quad_row N y c) := by
  induction hr with
  | nil =>
    dsimp only [bs5_mapp, bs5_vapp, bs5_quad_row]
    rw [bsign_add_zero_left]
  | @cons r rs a as hs ih =>
    dsimp only [bs5_mapp, bs5_vapp, bs5_quad_row]
    rw [ih, bsign_add_assoc]

theorem bs5_quad_hcat (x y : BVec) {u : BVec} {TL : BMat} (hr : BS5Rows TL u) :
    ∀ {TR : BMat}, BS5Rows TR u → BS5Lens x TL →
    bs5_quad_row (bs5_hcat TL TR) u (bs5_vapp x y) =
    bsign_add (bs5_quad_row TL u x) (bs5_quad_row TR u y) := by
  induction hr with
  | nil =>
    intro TR hT _
    cases hT
    dsimp only [bs5_hcat, bs5_quad_row]
    rfl
  | @cons r rs a as hs ih =>
    intro TR hT hl
    cases hT with
    | @cons s ss _ _ hs' =>
      dsimp only [bs5_hcat, bs5_quad_row]
      rw [bs5_dot_app hl.1 s y, bsign_mul_add_distrib, ih hs' hl.2, bsign_add_four_swap]

theorem bs5_quad_mneg (y : BVec) : ∀ (M : BMat) (u : BVec),
    bs5_quad_row (bs5_mneg M) u y = bsign_neg (bs5_quad_row M u y) := by
  have hdot : ∀ (r c : BVec), bvec_dot (bs5_vneg r) c = bsign_neg (bvec_dot r c) := by
    intro r
    induction r with
    | vnil => intro c; cases c <;> rfl
    | vcons a as ih =>
      intro c
      cases c with
      | vnil => rfl
      | vcons b bs =>
        dsimp only [bs5_vneg, bvec_dot]
        rw [bsign_mul_neg_left, ih bs, bsign_neg_add]
  intro M
  induction M with
  | mnil => intro u; rfl
  | mcons r rs ih =>
    intro u
    cases u with
    | vnil => rfl
    | vcons a as =>
      dsimp only [bs5_mneg, bs5_quad_row]
      rw [hdot, ih as, bsign_mul_neg_right, bsign_neg_add]

theorem bs5_quad_blk_eq (x y : BVec) {A B : BMat}
    (rAx : BS5Rows A x) (rBx : BS5Rows B x) (rAy : BS5Rows A y) (rBy : BS5Rows B y)
    (lAx : BS5Lens x A) (lBx : BS5Lens x B) :
    bs5_quad_eval (bs5_blk A (bs5_mneg B) B A) (bs5_vapp x y) = bs5_cquad_re A B x y := by
  unfold bs5_quad_eval bs5_blk bs5_cquad_re
  rw [bs5_quad_mapp _ _ _ (bs5_rows_hcat rAx (bs5_rows_mneg rBx)),
      bs5_quad_hcat x y rAx (bs5_rows_mneg rBx) lAx, bs5_quad_hcat x y rBy rAy lBx,
      bs5_quad_mneg]
  bs5_ring

-- ============================================================================
-- SECTION 11: Complex certificate (one-shot `rfl` predicate) and the universal theorem
-- ============================================================================

-- Gram rows `phi_r = (u_r ; v_r)`, `psi_r = (-v_r ; u_r)`, each with weight `d_r`
def bs5_grows (U V : BMat) : BMat := bs5_mapp (bs5_hcat U V) (bs5_hcat (bs5_mneg V) U)

def bs5_cert_main (A_Lo A_Hi B_Lo B_Hi A_M B_M E_re E_im SL_re SH_re SL_im SH_im : BMat)
    (d h mu : BVec) (U V : BMat) : BBit :=
  bs5_cert_chk (bs5_blk A_Lo (bs5_mneg B_Hi) B_Lo A_Lo)
    (bs5_blk A_Hi (bs5_mneg B_Lo) B_Hi A_Hi)
    (bs5_blk A_M (bs5_mneg B_M) B_M A_M)
    (bs5_blk E_re E_im E_im E_re)
    (bs5_blk SL_re SH_im SL_im SL_re)
    (bs5_blk SH_re SL_im SH_im SH_re)
    (bs5_vapp d d) (bs5_vapp h h) (bs5_vapp mu mu) (bs5_grows U V)

def bs5_complex_cert_chk (A_Lo A_Hi B_Lo B_Hi A_M B_M E_re E_im SL_re SH_re SL_im SH_im : BMat)
    (d h mu : BVec) (U V : BMat) : BBit :=
  band (bs5_cert_main A_Lo A_Hi B_Lo B_Hi A_M B_M E_re E_im SL_re SH_re SL_im SH_im d h mu U V)
    (band (bs5_shape_chk h A_Lo) (bs5_shape_chk h B_Lo))

def BS5ComplexCert (A_Lo A_Hi B_Lo B_Hi A_M B_M E_re E_im SL_re SH_re SL_im SH_im : BMat)
    (d h mu : BVec) (U V : BMat) : Prop :=
  bs5_complex_cert_chk A_Lo A_Hi B_Lo B_Hi A_M B_M E_re E_im SL_re SH_re SL_im SH_im d h mu U V = BBit.b1

theorem bs5_complex_hermitian_box_bridge_cert
    (A_Lo A_Hi B_Lo B_Hi A_M B_M E_re E_im SL_re SH_re SL_im SH_im : BMat)
    (d h mu : BVec) (U V : BMat) (A B : BMat) (x y : BVec)
    (hc : BS5ComplexCert A_Lo A_Hi B_Lo B_Hi A_M B_M E_re E_im SL_re SH_re SL_im SH_im d h mu U V)
    (hA : BS5InBox A_Lo A_Hi A) (hB : BS5InBox B_Lo B_Hi B)
    (hx : BSameVecLen h x) (hy : BSameVecLen h y)
    (hnz : ¬ (bvec_all_zero x ∧ bvec_all_zero y)) :
    bsign_le bsign_one (bs5_cquad_re A B x y) ∧ ¬ bsign_equiv (bs5_cquad_re A B x y) bsign_zero := by
  obtain ⟨c1, c2⟩ := bs5_band_sound _ _ hc
  obtain ⟨c3, c4⟩ := bs5_band_sound _ _ c2
  obtain ⟨rA1, lA1⟩ := bs5_band_sound _ _ c3
  obtain ⟨rB1, lB1⟩ := bs5_band_sound _ _ c4
  have rAh := bs5_rows_sound rA1
  have rBh := bs5_rows_sound rB1
  have lAh := bs5_lens_sound h lA1
  have lBh := bs5_lens_sound h lB1
  have rAh' := (bs5_inbox_rows rAh hA).2
  have rBh' := (bs5_inbox_rows rBh hB).2
  have lAh' := bs5_inbox_lens h hA lAh
  have lBh' := bs5_inbox_lens h hB lBh
  have hlen : BSameVecLen (bs5_vapp h h) (bs5_vapp x y) := bs5_len_app hx hy
  have hW := bs5_inbox_blk rAh rBh hA hB
  have hmain := bs5_interval_gram_bridge_cert _ _ _ _ _ _ _ _ _ _ _ (bs5_vapp x y) c1 hW hlen
    (bs5_not_allzero_app x y hnz)
  rw [bs5_quad_blk_eq x y (bs5_rows_trans rAh' hx) (bs5_rows_trans rBh' hx)
    (bs5_rows_trans rAh' hy) (bs5_rows_trans rBh' hy)
    (bs5_lens_trans hx lAh') (bs5_lens_trans hx lBh')] at hmain
  exact hmain

-- @@SUMMIT5_CONCRETE_BEGIN
-- Concrete certificates GENERATED by `s5_lean_emit.py` (do not hand-edit).
-- Each box is the OUTWARD-rounded (floor / ceiling) integer enclosure, at scale 2^-T, of the true complex Hermitian
-- Barner-Weil matrix H = A + iB of the named family (principal submatrix on an index set, exact lags at scale 2^-384).
-- `BS5ComplexCert ... := rfl` is a decidable integer check (exact complex Gram residual + Gershgorin witnesses);
-- the universal theorem then covers EVERY pair of integer matrices (A, B) in the two boxes (no symmetry imposed)
-- and EVERY integer pair (x, y) with (x, y) != (0, 0): Re z*Hz >= 1 in units 2^-T, hence > 0.
-- Finite-width positivity says nothing about the zeros of L(s, chi); no route to RH or GRH is claimed.

-- short literal aliases (definitionally BPos.x0 / BPos.x1 / bsign_nonneg_of (BBin.pos _) / its negation)
def s5q0 : BPos → BPos := BPos.x0
def s5q1 : BPos → BPos := BPos.x1
def s5p (p : BPos) : BSignPair := bsign_nonneg_of (BBin.pos p)
def s5n (p : BPos) : BSignPair := bsign_neg (bsign_nonneg_of (BBin.pos p))

-- s5_chi_5: complex Dirichlet character mod 5, principal submatrix idx=[0, 4, 7, 9, 12, 15] ; n = 6, scale 2^-32, sigma = 98304
def s5_chi_5_A_Lo : BMat := (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 BPos.one))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 BPos.one))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))))))))))))))))))) BVec.vnil)))))) BMat.mnil))))))
def s5_chi_5_A_Hi : BMat := (BMat.mcons (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 BPos.one))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 BPos.one))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))))))))))))))))))) BVec.vnil)))))) BMat.mnil))))))
def s5_chi_5_B_Lo : BMat := (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))))) (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) BMat.mnil))))))
def s5_chi_5_B_Hi : BMat := (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))))) (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) BMat.mnil))))))
def s5_chi_5_A_M : BMat := (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 BPos.one))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 BPos.one))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))))))))))))))))))) BVec.vnil)))))) BMat.mnil))))))
def s5_chi_5_B_M : BMat := (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons bsign_zero BVec.vnil)))))) BMat.mnil))))))
def s5_chi_5_E_re : BMat := (BMat.mcons (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 BPos.one))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))) (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))) (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))) (BVec.vcons (s5p BPos.one) BVec.vnil)))))) BMat.mnil))))))
def s5_chi_5_E_im : BMat := (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons bsign_zero BVec.vnil)))))) BMat.mnil))))))
def s5_chi_5_SL_re : BMat := (BMat.mcons (BVec.vcons (s5p BPos.one) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))) (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p BPos.one) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))) (BVec.vcons (s5p BPos.one) BVec.vnil)))))) BMat.mnil))))))
def s5_chi_5_SH_re : BMat := (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))) (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) BMat.mnil))))))
def s5_chi_5_SL_im : BMat := (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one)))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one)))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one)))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))) (BVec.vcons bsign_zero BVec.vnil)))))) BMat.mnil))))))
def s5_chi_5_SH_im : BMat := (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one)))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))) (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))))) (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one)))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) BMat.mnil))))))
def s5_chi_5_U : BMat := (BMat.mcons (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one)))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one)))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one)))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one)))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))) BVec.vnil)))))) BMat.mnil))))))
def s5_chi_5_V : BMat := (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 BPos.one)))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one)))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))) (BVec.vcons (s5p BPos.one) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) BMat.mnil))))))
def s5_chi_5_d : BVec := (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p BPos.one) BVec.vnil))))))
def s5_chi_5_h : BVec := (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))))))) BVec.vnil))))))
def s5_chi_5_mu : BVec := (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one)))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))) BVec.vnil))))))
theorem s5_chi_5_cert : BS5ComplexCert s5_chi_5_A_Lo s5_chi_5_A_Hi s5_chi_5_B_Lo s5_chi_5_B_Hi s5_chi_5_A_M s5_chi_5_B_M s5_chi_5_E_re s5_chi_5_E_im s5_chi_5_SL_re s5_chi_5_SH_re s5_chi_5_SL_im s5_chi_5_SH_im s5_chi_5_d s5_chi_5_h s5_chi_5_mu s5_chi_5_U s5_chi_5_V := rfl
theorem s5_chi_5_strict_pos_universal (A B : BMat) (x y : BVec)
    (hA : BS5InBox s5_chi_5_A_Lo s5_chi_5_A_Hi A) (hB : BS5InBox s5_chi_5_B_Lo s5_chi_5_B_Hi B)
    (hx : BSameVecLen s5_chi_5_h x) (hy : BSameVecLen s5_chi_5_h y)
    (hnz : ¬ (bvec_all_zero x ∧ bvec_all_zero y)) :
    bsign_le bsign_one (bs5_cquad_re A B x y) ∧ ¬ bsign_equiv (bs5_cquad_re A B x y) bsign_zero :=
  bs5_complex_hermitian_box_bridge_cert s5_chi_5_A_Lo s5_chi_5_A_Hi s5_chi_5_B_Lo s5_chi_5_B_Hi s5_chi_5_A_M s5_chi_5_B_M s5_chi_5_E_re s5_chi_5_E_im s5_chi_5_SL_re s5_chi_5_SH_re s5_chi_5_SL_im s5_chi_5_SH_im s5_chi_5_d s5_chi_5_h s5_chi_5_mu s5_chi_5_U s5_chi_5_V A B x y
    s5_chi_5_cert hA hB hx hy hnz

-- s5_chi_7: complex Dirichlet character mod 7, principal submatrix idx=[0, 4, 7, 9, 12, 15] ; n = 6, scale 2^-32, sigma = 98304
def s5_chi_7_A_Lo : BMat := (BMat.mcons (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))))))) BVec.vnil)))))) BMat.mnil))))))
def s5_chi_7_A_Hi : BMat := (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))))))) BVec.vnil)))))) BMat.mnil))))))
def s5_chi_7_B_Lo : BMat := (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) BMat.mnil))))))
def s5_chi_7_B_Hi : BMat := (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) BMat.mnil))))))
def s5_chi_7_A_M : BMat := (BMat.mcons (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))))))) BVec.vnil)))))) BMat.mnil))))))
def s5_chi_7_B_M : BMat := (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons bsign_zero BVec.vnil)))))) BMat.mnil))))))
def s5_chi_7_E_re : BMat := (BMat.mcons (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))) (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p BPos.one) BVec.vnil)))))) BMat.mnil))))))
def s5_chi_7_E_im : BMat := (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons bsign_zero BVec.vnil)))))) BMat.mnil))))))
def s5_chi_7_SL_re : BMat := (BMat.mcons (BVec.vcons (s5p BPos.one) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one)))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one)))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s5p BPos.one) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one)))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one)))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one)))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one)))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))))) (BVec.vcons (s5p BPos.one) (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))))) (BVec.vcons (s5p BPos.one) BVec.vnil)))))) BMat.mnil))))))
def s5_chi_7_SH_re : BMat := (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one)))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) BMat.mnil))))))
def s5_chi_7_SL_im : BMat := (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) BMat.mnil))))))
def s5_chi_7_SH_im : BMat := (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))) (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one)))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))) (BVec.vcons bsign_zero BVec.vnil)))))) BMat.mnil))))))
def s5_chi_7_U : BMat := (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one)))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one)))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one)))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one)))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one)))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one)))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one)))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))))) BVec.vnil)))))) BMat.mnil))))))
def s5_chi_7_V : BMat := (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one)))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one)))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 BPos.one))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 BPos.one))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one)))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one)))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) BMat.mnil))))))
def s5_chi_7_d : BVec := (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p BPos.one) BVec.vnil))))))
def s5_chi_7_h : BVec := (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 BPos.one))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))))) BVec.vnil))))))
def s5_chi_7_mu : BVec := (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))))))) BVec.vnil))))))
theorem s5_chi_7_cert : BS5ComplexCert s5_chi_7_A_Lo s5_chi_7_A_Hi s5_chi_7_B_Lo s5_chi_7_B_Hi s5_chi_7_A_M s5_chi_7_B_M s5_chi_7_E_re s5_chi_7_E_im s5_chi_7_SL_re s5_chi_7_SH_re s5_chi_7_SL_im s5_chi_7_SH_im s5_chi_7_d s5_chi_7_h s5_chi_7_mu s5_chi_7_U s5_chi_7_V := rfl
theorem s5_chi_7_strict_pos_universal (A B : BMat) (x y : BVec)
    (hA : BS5InBox s5_chi_7_A_Lo s5_chi_7_A_Hi A) (hB : BS5InBox s5_chi_7_B_Lo s5_chi_7_B_Hi B)
    (hx : BSameVecLen s5_chi_7_h x) (hy : BSameVecLen s5_chi_7_h y)
    (hnz : ¬ (bvec_all_zero x ∧ bvec_all_zero y)) :
    bsign_le bsign_one (bs5_cquad_re A B x y) ∧ ¬ bsign_equiv (bs5_cquad_re A B x y) bsign_zero :=
  bs5_complex_hermitian_box_bridge_cert s5_chi_7_A_Lo s5_chi_7_A_Hi s5_chi_7_B_Lo s5_chi_7_B_Hi s5_chi_7_A_M s5_chi_7_B_M s5_chi_7_E_re s5_chi_7_E_im s5_chi_7_SL_re s5_chi_7_SH_re s5_chi_7_SL_im s5_chi_7_SH_im s5_chi_7_d s5_chi_7_h s5_chi_7_mu s5_chi_7_U s5_chi_7_V A B x y
    s5_chi_7_cert hA hB hx hy hnz

-- s5_chi_9: complex Dirichlet character mod 9, principal submatrix idx=[0, 4, 7, 9, 12, 15] ; n = 6, scale 2^-32, sigma = 98304
def s5_chi_9_A_Lo : BMat := (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 BPos.one))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 BPos.one))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))))))) BVec.vnil)))))) BMat.mnil))))))
def s5_chi_9_A_Hi : BMat := (BMat.mcons (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 BPos.one))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 BPos.one))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))))))) BVec.vnil)))))) BMat.mnil))))))
def s5_chi_9_B_Lo : BMat := (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) BMat.mnil))))))
def s5_chi_9_B_Hi : BMat := (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) BMat.mnil))))))
def s5_chi_9_A_M : BMat := (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 BPos.one))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 BPos.one))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))))))) BVec.vnil)))))) BMat.mnil))))))
def s5_chi_9_B_M : BMat := (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))) (BVec.vcons bsign_zero BVec.vnil)))))) BMat.mnil))))))
def s5_chi_9_E_re : BMat := (BMat.mcons (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one)))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one)))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one)))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))) (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))) (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one)))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))) (BVec.vcons (s5p BPos.one) BVec.vnil)))))) BMat.mnil))))))
def s5_chi_9_E_im : BMat := (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))) (BVec.vcons bsign_zero BVec.vnil)))))) BMat.mnil))))))
def s5_chi_9_SL_re : BMat := (BMat.mcons (BVec.vcons (s5p BPos.one) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s5p BPos.one) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))) (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p BPos.one) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p BPos.one) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p BPos.one) (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p BPos.one) BVec.vnil)))))) BMat.mnil))))))
def s5_chi_9_SH_re : BMat := (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one))))))))))))) (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one)))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 BPos.one))))))))))))) (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 BPos.one))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))) (BVec.vcons bsign_zero BVec.vnil)))))) BMat.mnil))))))
def s5_chi_9_SL_im : BMat := (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one)))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))) (BVec.vcons bsign_zero BVec.vnil)))))) BMat.mnil))))))
def s5_chi_9_SH_im : BMat := (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one)))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) BMat.mnil))))))
def s5_chi_9_U : BMat := (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one)))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one)))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))) BVec.vnil)))))) BMat.mnil))))))
def s5_chi_9_V : BMat := (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q0 BPos.one))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))) (BVec.vcons (s5n (s5q0 BPos.one)) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one)))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one)))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) BMat.mnil))))))
def s5_chi_9_d : BVec := (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p BPos.one) BVec.vnil))))))
def s5_chi_9_h : BVec := (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))))) BVec.vnil))))))
def s5_chi_9_mu : BVec := (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))) BVec.vnil))))))
theorem s5_chi_9_cert : BS5ComplexCert s5_chi_9_A_Lo s5_chi_9_A_Hi s5_chi_9_B_Lo s5_chi_9_B_Hi s5_chi_9_A_M s5_chi_9_B_M s5_chi_9_E_re s5_chi_9_E_im s5_chi_9_SL_re s5_chi_9_SH_re s5_chi_9_SL_im s5_chi_9_SH_im s5_chi_9_d s5_chi_9_h s5_chi_9_mu s5_chi_9_U s5_chi_9_V := rfl
theorem s5_chi_9_strict_pos_universal (A B : BMat) (x y : BVec)
    (hA : BS5InBox s5_chi_9_A_Lo s5_chi_9_A_Hi A) (hB : BS5InBox s5_chi_9_B_Lo s5_chi_9_B_Hi B)
    (hx : BSameVecLen s5_chi_9_h x) (hy : BSameVecLen s5_chi_9_h y)
    (hnz : ¬ (bvec_all_zero x ∧ bvec_all_zero y)) :
    bsign_le bsign_one (bs5_cquad_re A B x y) ∧ ¬ bsign_equiv (bs5_cquad_re A B x y) bsign_zero :=
  bs5_complex_hermitian_box_bridge_cert s5_chi_9_A_Lo s5_chi_9_A_Hi s5_chi_9_B_Lo s5_chi_9_B_Hi s5_chi_9_A_M s5_chi_9_B_M s5_chi_9_E_re s5_chi_9_E_im s5_chi_9_SL_re s5_chi_9_SH_re s5_chi_9_SL_im s5_chi_9_SH_im s5_chi_9_d s5_chi_9_h s5_chi_9_mu s5_chi_9_U s5_chi_9_V A B x y
    s5_chi_9_cert hA hB hx hy hnz

-- s5_chi_11: complex Dirichlet character mod 11, principal submatrix idx=[0, 4, 7, 9, 12, 15] ; n = 6, scale 2^-32, sigma = 98304
def s5_chi_11_A_Lo : BMat := (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))))))) BVec.vnil)))))) BMat.mnil))))))
def s5_chi_11_A_Hi : BMat := (BMat.mcons (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))))))) BVec.vnil)))))) BMat.mnil))))))
def s5_chi_11_B_Lo : BMat := (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) BMat.mnil))))))
def s5_chi_11_B_Hi : BMat := (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) BMat.mnil))))))
def s5_chi_11_A_M : BMat := (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))))))))) BVec.vnil)))))) BMat.mnil))))))
def s5_chi_11_B_M : BMat := (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one)))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one)))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one)))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one)))))))))))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons bsign_zero BVec.vnil)))))) BMat.mnil))))))
def s5_chi_11_E_re : BMat := (BMat.mcons (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one)))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one)))))))))))) (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one)))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one)))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one)))))) (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one)))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p BPos.one) BVec.vnil)))))) BMat.mnil))))))
def s5_chi_11_E_im : BMat := (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one)))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one)))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 BPos.one))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one)))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons bsign_zero BVec.vnil)))))) BMat.mnil))))))
def s5_chi_11_SL_re : BMat := (BMat.mcons (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))) (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))))) (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))) (BVec.vcons (s5p BPos.one) (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))) (BVec.vcons (s5p BPos.one) BVec.vnil)))))) BMat.mnil))))))
def s5_chi_11_SH_re : BMat := (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))) (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one)))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 BPos.one))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) BMat.mnil))))))
def s5_chi_11_SL_im : BMat := (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))))) (BVec.vcons bsign_zero BVec.vnil)))))) BMat.mnil))))))
def s5_chi_11_SH_im : BMat := (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))) (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one)))))))))))))) (BVec.vcons bsign_zero BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one)))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))))) (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) BMat.mnil))))))
def s5_chi_11_U : BMat := (BMat.mcons (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 BPos.one))))))))))) (BVec.vcons (s5n (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one)))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 BPos.one))))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one)))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one)))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one)))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))) BVec.vnil)))))) BMat.mnil))))))
def s5_chi_11_V : BMat := (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 BPos.one))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one))))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q1 BPos.one))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one)))))))) (BVec.vcons (s5n (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))) (BVec.vcons (s5n BPos.one) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one))))))) (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one))))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 BPos.one)))))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 BPos.one)))))))) (BVec.vcons (s5n (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one)))))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons (s5n (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one)))))))) BVec.vnil)))))) (BMat.mcons (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero (BVec.vcons bsign_zero BVec.vnil)))))) BMat.mnil))))))
def s5_chi_11_d : BVec := (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p BPos.one) (BVec.vcons (s5p BPos.one) BVec.vnil))))))
def s5_chi_11_h : BVec := (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 BPos.one))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 BPos.one))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))))))) (BVec.vcons (s5p (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 BPos.one))))))))))))))))) BVec.vnil))))))
def s5_chi_11_mu : BVec := (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q1 (s5q1 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q0 (s5q1 BPos.one))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q1 (s5q1 (s5q0 (s5q0 (s5q0 BPos.one))))))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 BPos.one))))))))))))) (BVec.vcons (s5p (s5q0 (s5q0 (s5q0 (s5q1 (s5q1 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 (s5q1 (s5q0 (s5q0 (s5q1 (s5q0 BPos.one)))))))))))))))) BVec.vnil))))))
theorem s5_chi_11_cert : BS5ComplexCert s5_chi_11_A_Lo s5_chi_11_A_Hi s5_chi_11_B_Lo s5_chi_11_B_Hi s5_chi_11_A_M s5_chi_11_B_M s5_chi_11_E_re s5_chi_11_E_im s5_chi_11_SL_re s5_chi_11_SH_re s5_chi_11_SL_im s5_chi_11_SH_im s5_chi_11_d s5_chi_11_h s5_chi_11_mu s5_chi_11_U s5_chi_11_V := rfl
theorem s5_chi_11_strict_pos_universal (A B : BMat) (x y : BVec)
    (hA : BS5InBox s5_chi_11_A_Lo s5_chi_11_A_Hi A) (hB : BS5InBox s5_chi_11_B_Lo s5_chi_11_B_Hi B)
    (hx : BSameVecLen s5_chi_11_h x) (hy : BSameVecLen s5_chi_11_h y)
    (hnz : ¬ (bvec_all_zero x ∧ bvec_all_zero y)) :
    bsign_le bsign_one (bs5_cquad_re A B x y) ∧ ¬ bsign_equiv (bs5_cquad_re A B x y) bsign_zero :=
  bs5_complex_hermitian_box_bridge_cert s5_chi_11_A_Lo s5_chi_11_A_Hi s5_chi_11_B_Lo s5_chi_11_B_Hi s5_chi_11_A_M s5_chi_11_B_M s5_chi_11_E_re s5_chi_11_E_im s5_chi_11_SL_re s5_chi_11_SH_re s5_chi_11_SL_im s5_chi_11_SH_im s5_chi_11_d s5_chi_11_h s5_chi_11_mu s5_chi_11_U s5_chi_11_V A B x y
    s5_chi_11_cert hA hB hx hy hnz

end SiliconBigBang
