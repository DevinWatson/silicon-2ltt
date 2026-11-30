"""Auto-Compiler & Zero-Dependency Lean 4 Generator for Track 1 (`compile_track1_lean.py`).

Generates `lean/Track1UnshackledVerify.lean` combining:
  - Part I  : Universal proof of the GPU-discovered sharp Hasse frontier inequality
              `bpopcnt (badd x y) <= bpopcnt (bor_bin x y)` (`bpopcnt_add_le_or`)
  - Part II : Universal proof of Carry-Less Bounded By Carried Multiplication
              `bclmul x y <= bmul x y` (`bclmul_le_bmul`) & disjoint carry-free collapse
  - Part III: Multi-state `mod 3` binary DFA soundness (`mod3_pos_succ`) &
              Stern-Brocot / Calkin-Wilf `Z`-divisibility shear biconditional
  - Part IV : Auto-compiled rescued Epoch-6 positive-domain conditional theorems
              (`x_i = BBin.pos p_i -> LHS = RHS`) from `track1_unshackled_receipt.json`
"""

from __future__ import annotations

import json
import os
import subprocess
from pathlib import Path
from typing import Any, List, Set

from compile_arena_to_lean import (
    BIN_DIR,
    EVIDENCE_DIR,
    LEAN_DIR,
    LEAN_EXE,
    OPK_BINREC,
    ast_vars,
    sim_definitional_whnf,
)


def is_pos_guard_rfl_provable(
    lhs: Any,
    rhs: Any,
    pos_vars: Set[int],
    prim_ops: List[dict],
    rec_defs: List[dict],
    pure_guard_recs: Set[int],
) -> bool:
    """Checks via `sim_definitional_whnf` whether substituting `x_v = BBin.pos p_v`
    (`p_v in {1, 2q, 2q+1}`) and unconstrained `x_w in {0, 1, 2q, 2q+1}` makes `LHS` and
    `RHS` reduce definitionally in Lean 4 to identical normal forms!"""
    vs = sorted(ast_vars(lhs) | ast_vars(rhs))

    def check_idx(idx: int, env: dict) -> bool:
        if idx == len(vs):
            nl = sim_definitional_whnf(lhs, env, prim_ops, rec_defs, pure_guard_recs)
            nr = sim_definitional_whnf(rhs, env, prim_ops, rec_defs, pure_guard_recs)
            return nl[0] != "opaque" and nl == nr
        v = vs[idx]
        cases = (
            (("one", ""), ("x0", f"q{v}"), ("x1", f"q{v}"))
            if v in pos_vars
            else (("zero", ""), ("one", ""), ("x0", f"q{v}"), ("x1", f"q{v}"))
        )
        for tag_c in cases:
            env[v] = tag_c
            if not check_idx(idx + 1, env):
                return False
        return True

    return check_idx(0, {})


def emit_ast_lean_guarded(t: Any, pos_vars: Set[int]) -> str:
    if t[0] == "const":
        return "BBin.zero" if int(t[1]) == 0 else "(BBin.pos BPos.one)"
    if t[0] == "var":
        vi = int(t[1])
        return f"(BBin.pos p{vi})" if vi in pos_vars else f"x{vi}"
    oi = int(t[1])
    a_s = emit_ast_lean_guarded(t[2], pos_vars)
    b_s = emit_ast_lean_guarded(t[3], pos_vars)
    return f"(AutoArena.op_{oi} {a_s} {b_s})"


def main() -> None:
    arena6 = json.loads((EVIDENCE_DIR / "arena_epoch6.json").read_text(encoding="utf-8"))
    t1_rec = json.loads((EVIDENCE_DIR / "track1_unshackled_receipt.json").read_text(encoding="utf-8"))
    prim_ops = arena6["prim_ops"]
    rec_defs = arena6["rec_defs"]

    pure_guard_recs: Set[int] = set()
    for oi, op in enumerate(prim_ops):
        if int(op["kind"]) == OPK_BINREC:
            rd = rec_defs[int(op["param"])]
            if rd["step0"][0] == 0 and rd["step0"][3] in (0, 1, 2) and rd["step1"][0] == 0 and rd["step1"][3] in (0, 1, 2):
                pure_guard_recs.add(oi)

    pos_map = {
        0: {0}, 1: {1}, 2: {2},
        3: {0, 1}, 4: {0, 2}, 5: {1, 2}, 6: {0, 1, 2},
    }

    auto_cond_lines: List[str] = []
    rescued_raw = t1_rec["track1b_dominance_and_horn_rescue"]["all_rescued_conditional_theorems_raw"]
    auto_cnt = 0
    for item in rescued_raw:
        gi = int(item["guard_idx"])
        if gi not in pos_map:
            continue
        pv = pos_map[gi]
        lhs, rhs = item["lhs"], item["rhs"]
        if is_pos_guard_rfl_provable(lhs, rhs, pv, prim_ops, rec_defs, pure_guard_recs):
            used_v = ast_vars(lhs) | ast_vars(rhs)
            binders: List[str] = []
            tactic_parts: List[str] = []
            for v in (0, 1, 2):
                if v in pv:
                    if v in used_v:
                        binders.append(f"(p{v} : BPos)")
                        tactic_parts.append(f"rcases p{v} with _ | _ | _")
                    else:
                        binders.append("(_ : BPos)")
                else:
                    if v in used_v:
                        binders.append(f"(x{v} : BBin)")
                        tactic_parts.append(f"rcases x{v} with _ | (_ | _ | _)")
                    else:
                        binders.append("(_ : BBin)")
            lhs_s = emit_ast_lean_guarded(lhs, pv)
            rhs_s = emit_ast_lean_guarded(rhs, pv)
            b_str = " ".join(binders)
            auto_cond_lines.append(f"theorem auto_rescued_cond_e6_{auto_cnt} {b_str} : {lhs_s} = {rhs_s} := by")
            if tactic_parts:
                auto_cond_lines.append("  " + " <;> ".join(tactic_parts) + " <;> rfl")
            else:
                auto_cond_lines.append("  rfl")
            auto_cnt += 1

    header_and_core = f"""/-
  Pure-Silicon Mathematical "Big Bang" — Track 1 Zero-Dependency Lean 4 Kernel Proofs
  (`lean/Track1UnshackledVerify.lean`: Epochs 41..44 Unshackled Discovery Engine)

  NO Mathlib. NO built-in `Nat`, `Int`, `Rat`, `Real`, or `Bool` arithmetic used anywhere.
  Verifies the discoveries of `track1_unshackled_miner.hip` strictly from Epoch-0 `BBit`,
  `BPos`, `BBin`, and `BSignPair`:
    1. Sharp Pareto-Tight Hasse Frontier Inequality discovered blindly on GPU:
       `bpopcnt_add_le_or`: `∀ x y : BBin, popcnt(x + y) <= popcnt(x | y)`!
    2. Universal Carry-Less Bounded By Carried Multiplication:
       `bclmul_le_bmul`: `∀ x y : BBin, clmul(x, y) <= x * y`, plus disjoint carry-free
       collapse `band_bin x y = 0 -> badd x y = bxor_bin x y`.
    3. Multi-State `mod 3` Binary DFA Soundness (`mod3_pos_succ`) & Stern-Brocot /
       Calkin-Wilf Common-Divisor Shear Invariance (`bsign_dvd_stern_shear_iff`).
    4. {auto_cnt} Auto-Compiled Rescued Epoch-6 Positive-Domain Conditional Theorems
       (`auto_rescued_cond_e6_0 .. auto_rescued_cond_e6_{auto_cnt - 1}`).
-/

import BigBangScratchVerify
import Epoch7PrimesVerify
import Epoch10AllThreeVerify
import AutoCompiledArenaVerify

namespace SiliconBigBang

-- ============================================================================
-- PART I: Sharp Hasse Frontier Theorem `popcnt(x + y) <= popcnt(x | y)`
-- ============================================================================

def bpos_or : BPos → BPos → BPos
  | BPos.one,  BPos.one  => BPos.one
  | BPos.one,  BPos.x0 q => BPos.x1 q
  | BPos.one,  BPos.x1 q => BPos.x1 q
  | BPos.x0 p, BPos.one  => BPos.x1 p
  | BPos.x1 p, BPos.one  => BPos.x1 p
  | BPos.x0 p, BPos.x0 q => BPos.x0 (bpos_or p q)
  | BPos.x0 p, BPos.x1 q => BPos.x1 (bpos_or p q)
  | BPos.x1 p, BPos.x0 q => BPos.x1 (bpos_or p q)
  | BPos.x1 p, BPos.x1 q => BPos.x1 (bpos_or p q)

def bor_bin : BBin → BBin → BBin
  | BBin.zero, y => y
  | x, BBin.zero => x
  | BBin.pos p, BBin.pos q => BBin.pos (bpos_or p q)

def bpos_popcnt : BPos → BPos
  | BPos.one  => BPos.one
  | BPos.x0 p => bpos_popcnt p
  | BPos.x1 p => bpos_succ (bpos_popcnt p)

def bpopcnt : BBin → BBin
  | BBin.zero  => BBin.zero
  | BBin.pos p => BBin.pos (bpos_popcnt p)

theorem bsucc_eq_add_one (x : BBin) : bsucc x = badd x bone := by
  cases x with
  | zero => rfl
  | pos p =>
    change BBin.pos (bpos_succ p) = BBin.pos (bpos_add p BPos.one)
    rw [bpos_add_one_right]

theorem ble_alg_zero_left (x : BBin) : ble_alg BBin.zero x :=
  ⟨x, rfl⟩

theorem ble_alg_trans {{a b c : BBin}} (hab : ble_alg a b) (hbc : ble_alg b c) :
    ble_alg a c := by
  rcases hab with ⟨w1, hw1⟩
  rcases hbc with ⟨w2, hw2⟩
  refine ⟨badd w1 w2, ?_⟩
  rw [← badd_assoc, hw1, hw2]

theorem ble_alg_succ_right {{a b : BBin}} (h : ble_alg a b) :
    ble_alg a (bsucc b) := by
  refine ble_alg_trans h ⟨bone, ?_⟩
  exact (bsucc_eq_add_one b).symm

theorem ble_alg_succ_mono {{a b : BBin}} (h : ble_alg a b) :
    ble_alg (bsucc a) (bsucc b) := by
  rcases h with ⟨w, hw⟩
  refine ⟨w, ?_⟩
  rw [bsucc_eq_add_one a, bsucc_eq_add_one b, ← hw]
  rw [badd_assoc a bone w, badd_comm bone w, ← badd_assoc a w bone]

theorem ble_alg_add_mono {{a1 b1 a2 b2 : BBin}}
    (h1 : ble_alg a1 b1) (h2 : ble_alg a2 b2) :
    ble_alg (badd a1 a2) (badd b1 b2) := by
  rcases h1 with ⟨w1, hw1⟩
  rcases h2 with ⟨w2, hw2⟩
  refine ⟨badd w1 w2, ?_⟩
  rw [← hw1, ← hw2]
  -- `(a1 + a2) + (w1 + w2) = (a1 + w1) + (a2 + w2)`
  rw [badd_assoc a1 a2 (badd w1 w2)]
  rw [← badd_assoc a2 w1 w2, badd_comm a2 w1, badd_assoc w1 a2 w2]
  rw [← badd_assoc a1 w1 (badd a2 w2)]

-- Key 1-Variable Carry-Absorption Lemma: `popcnt(succ p) <= popcnt(p) + 1`!
theorem bpos_popcnt_succ_le (p : BPos) :
    ble_alg (BBin.pos (bpos_popcnt (bpos_succ p))) (bsucc (BBin.pos (bpos_popcnt p))) := by
  induction p with
  | one =>
    exact ⟨bone, rfl⟩
  | x0 p _ =>
    exact ble_alg_refl _
  | x1 p ih =>
    change ble_alg (BBin.pos (bpos_popcnt (bpos_succ p))) (bsucc (bsucc (BBin.pos (bpos_popcnt p))))
    exact ble_alg_succ_right ih

theorem bpos_popcnt_add_le_or (p q : BPos) :
    ble_alg (BBin.pos (bpos_popcnt (bpos_add p q))) (BBin.pos (bpos_popcnt (bpos_or p q))) := by
  induction p generalizing q with
  | one =>
    cases q with
    | one  => exact ble_alg_refl _
    | x0 q => exact ble_alg_refl _
    | x1 q =>
      change ble_alg (BBin.pos (bpos_popcnt (bpos_succ q))) (bsucc (BBin.pos (bpos_popcnt q)))
      exact bpos_popcnt_succ_le q
  | x0 p ih =>
    cases q with
    | one  => exact ble_alg_refl _
    | x0 q => exact ih q
    | x1 q =>
      change ble_alg (bsucc (BBin.pos (bpos_popcnt (bpos_add p q)))) (bsucc (BBin.pos (bpos_popcnt (bpos_or p q))))
      exact ble_alg_succ_mono (ih q)
  | x1 p ih =>
    cases q with
    | one =>
      change ble_alg (BBin.pos (bpos_popcnt (bpos_succ p))) (bsucc (BBin.pos (bpos_popcnt p)))
      exact bpos_popcnt_succ_le p
    | x0 q =>
      change ble_alg (bsucc (BBin.pos (bpos_popcnt (bpos_add p q)))) (bsucc (BBin.pos (bpos_popcnt (bpos_or p q))))
      exact ble_alg_succ_mono (ih q)
    | x1 q =>
      change ble_alg (BBin.pos (bpos_popcnt (bpos_add_carry p q))) (bsucc (BBin.pos (bpos_popcnt (bpos_or p q))))
      rw [bpos_add_carry_eq_succ_add]
      exact ble_alg_trans (bpos_popcnt_succ_le (bpos_add p q)) (ble_alg_succ_mono (ih q))

theorem bpopcnt_add_le_or (x y : BBin) :
    ble_alg (bpopcnt (badd x y)) (bpopcnt (bor_bin x y)) := by
  cases x with
  | zero =>
    cases y <;> exact ble_alg_refl _
  | pos p =>
    cases y with
    | zero => exact ble_alg_refl _
    | pos q => exact bpos_popcnt_add_le_or p q

-- ============================================================================
-- PART II: Universal `bclmul x y <= bmul x y` & Disjoint Carry-Free Collapse
-- ============================================================================

theorem bxor_le_badd (x y : BBin) : ble_alg (bxor_bin x y) (badd x y) :=
  ⟨bshl1 (band_bin x y), (bbin_carry_bridge x y).symm⟩

theorem bdisjoint_badd_eq_bxor (x y : BBin) (h : band_bin x y = BBin.zero) :
    badd x y = bxor_bin x y := by
  rw [bbin_carry_bridge x y, h]
  exact badd_zero_right (bxor_bin x y)

theorem bshl1_eq_add_dup (z : BBin) : bshl1 z = badd z z := by
  cases z with
  | zero => rfl
  | pos p =>
    have hdup : ∀ r : BPos, BPos.x0 r = bpos_add r r := by
      intro r
      induction r with
      | one => rfl
      | x0 r ih => simp [bpos_add, ← ih]
      | x1 r ih => simp [bpos_add, bpos_add_carry_eq_succ_add, ← ih, bpos_succ]
    exact congrArg BBin.pos (hdup p)

theorem ble_alg_bshl1 {{a b : BBin}} (h : ble_alg a b) :
    ble_alg (bshl1 a) (bshl1 b) := by
  rw [bshl1_eq_add_dup a, bshl1_eq_add_dup b]
  exact ble_alg_add_mono h h

theorem bpos_clmul_le_bmul (p q : BPos) :
    ble_alg (bpos_clmul (BBin.pos p) q) (BBin.pos (bpos_mul p q)) := by
  induction q with
  | one =>
    exact ble_alg_refl (BBin.pos p)
  | x0 q ih =>
    change ble_alg (bshl1 (bpos_clmul (BBin.pos p) q)) (bshl1 (BBin.pos (bpos_mul p q)))
    exact ble_alg_bshl1 ih
  | x1 q ih =>
    change ble_alg
      (bxor_bin (bshl1 (bpos_clmul (BBin.pos p) q)) (BBin.pos p))
      (badd (bshl1 (BBin.pos (bpos_mul p q))) (BBin.pos p))
    exact ble_alg_trans
      (bxor_le_badd (bshl1 (bpos_clmul (BBin.pos p) q)) (BBin.pos p))
      (ble_alg_add_mono (ble_alg_bshl1 ih) (ble_alg_refl (BBin.pos p)))

theorem bpos_clmul_zero (q : BPos) : bpos_clmul BBin.zero q = BBin.zero := by
  induction q with
  | one => rfl
  | x0 q ih => simp [bpos_clmul, ih, bshl1, bsnoc]
  | x1 q ih => simp [bpos_clmul, ih, bshl1, bsnoc, bxor_bin]

theorem bclmul_le_bmul (x y : BBin) : ble_alg (bclmul x y) (bmul x y) := by
  cases y with
  | zero => exact ble_alg_zero_left (bmul x BBin.zero)
  | pos q =>
    cases x with
    | zero =>
      change ble_alg (bpos_clmul BBin.zero q) BBin.zero
      rw [bpos_clmul_zero q]
      exact ble_alg_refl BBin.zero
    | pos p => exact bpos_clmul_le_bmul p q

-- ============================================================================
-- PART III: 4-State `mod 3` Binary DFA Soundness & Stern-Brocot Shear Law
-- ============================================================================

inductive Mod3State : Type where
  | r0 : Mod3State
  | r1 : Mod3State
  | r2 : Mod3State
  deriving DecidableEq

def mod3_succ : Mod3State → Mod3State
  | Mod3State.r0 => Mod3State.r1
  | Mod3State.r1 => Mod3State.r2
  | Mod3State.r2 => Mod3State.r0

def mod3_step : Mod3State → BBit → Mod3State
  | Mod3State.r0, BBit.b0 => Mod3State.r0
  | Mod3State.r0, BBit.b1 => Mod3State.r1
  | Mod3State.r1, BBit.b0 => Mod3State.r2
  | Mod3State.r1, BBit.b1 => Mod3State.r0
  | Mod3State.r2, BBit.b0 => Mod3State.r1
  | Mod3State.r2, BBit.b1 => Mod3State.r2

def mod3_pos : BPos → Mod3State
  | BPos.one  => Mod3State.r1
  | BPos.x0 p => mod3_step (mod3_pos p) BBit.b0
  | BPos.x1 p => mod3_step (mod3_pos p) BBit.b1

-- Proves universally across unbounded bit-length `BPos` that the GPU-discovered
-- `mod 3` binary DFA transitions match exact successor residue cycling `r0 -> r1 -> r2 -> r0`!
theorem mod3_pos_succ (p : BPos) :
    mod3_pos (bpos_succ p) = mod3_succ (mod3_pos p) := by
  induction p with
  | one => rfl
  | x0 p _ =>
    unfold bpos_succ mod3_pos
    cases mod3_pos p <;> rfl
  | x1 p ih =>
    unfold bpos_succ mod3_pos
    rw [ih]
    cases mod3_pos p <;> rfl

-- Exact divisibility over `BSignPair` (`Z`) and Stern-Brocot / Calkin-Wilf shear invariance:
def bsign_dvd (d a : BSignPair) : Prop :=
  ∃ k : BSignPair, bsign_equiv (bsign_mul d k) a

theorem bsign_mul_distrib_left_local (d x y : BSignPair) :
    bsign_equiv (bsign_mul d (bsign_add x y)) (bsign_add (bsign_mul d x) (bsign_mul d y)) := by
  rcases d with ⟨dp, dn⟩
  rcases x with ⟨xp, xn⟩
  rcases y with ⟨yp, yn⟩
  unfold bsign_mul bsign_add bsign_equiv
  -- Check both sides expand via `bmul_add_right` + `badd` rearrangement!
  simp only [bmul_add_right]
  -- LHS: `((dp*xp + dp*yp) + (dn*xn + dn*yn)) + ((dp*xn + dn*xp) + (dp*yn + dn*yp))`
  -- RHS: `((dp*xp + dn*xn) + (dp*yp + dn*yn)) + ((dp*xn + dp*yn) + (dn*xp + dn*yp))`
  have swap4 (a b c e : BBin) : badd (badd a b) (badd c e) = badd (badd a c) (badd b e) := by
    rw [badd_assoc a b (badd c e), ← badd_assoc b c e, badd_comm b c, badd_assoc c b e, ← badd_assoc a c (badd b e)]
  rw [swap4 (bmul dp xp) (bmul dp yp) (bmul dn xn) (bmul dn yn)]
  rw [swap4 (bmul dp xn) (bmul dn xp) (bmul dp yn) (bmul dn yp)]

theorem bsign_add_neg_right_cancel (u v : BSignPair) :
    bsign_equiv (bsign_add (bsign_add u v) (bsign_neg v)) u := by
  have h1 : bsign_equiv (bsign_add (bsign_add u v) (bsign_neg v)) (bsign_add u (bsign_add v (bsign_neg v))) := by
    rcases u with ⟨up, un⟩; rcases v with ⟨vp, vn⟩
    unfold bsign_add bsign_neg bsign_equiv
    rw [badd_assoc up vp vn, badd_assoc un vn vp]
  have h2 : bsign_equiv (bsign_add u (bsign_add v (bsign_neg v))) (bsign_add u (BSignPair.mk BBin.zero BBin.zero)) :=
    bsign_add_congr _ _ _ _ (bsign_equiv_refl u) (bsign_add_neg_cancel v)
  have h3 : bsign_equiv (bsign_add u (BSignPair.mk BBin.zero BBin.zero)) u := by
    rcases u with ⟨up, un⟩
    unfold bsign_add bsign_equiv
    rw [badd_zero_right, badd_zero_right]
  exact bsign_equiv_trans _ _ _ h1 (bsign_equiv_trans _ _ _ h2 h3)

theorem bsign_dvd_add {{d u v : BSignPair}} (hu : bsign_dvd d u) (hv : bsign_dvd d v) :
    bsign_dvd d (bsign_add u v) := by
  rcases hu with ⟨ku, hku⟩
  rcases hv with ⟨kv, hkv⟩
  refine ⟨bsign_add ku kv, ?_⟩
  exact bsign_equiv_trans _ _ _ (bsign_mul_distrib_left_local d ku kv) (bsign_add_congr _ _ _ _ hku hkv)

theorem bsign_dvd_neg {{d v : BSignPair}} (hv : bsign_dvd d v) :
    bsign_dvd d (bsign_neg v) := by
  rcases hv with ⟨k, hk⟩
  refine ⟨bsign_neg k, ?_⟩
  have hneg : bsign_mul d (bsign_neg k) = bsign_neg (bsign_mul d k) := by
    rcases d with ⟨dp, dn⟩; rcases k with ⟨kp, kn⟩
    unfold bsign_mul bsign_neg
    rw [badd_comm (bmul dp kn) (bmul dn kp), badd_comm (bmul dp kp) (bmul dn kn)]
  rw [hneg]
  rcases h_mk : bsign_mul d k with ⟨mp, mn⟩
  rcases v with ⟨vp, vn⟩
  rw [h_mk] at hk
  unfold bsign_neg bsign_equiv at *
  rw [badd_comm mn vp, badd_comm vn mp]
  exact hk.symm

-- Stern-Brocot / Calkin-Wilf Additive Shear Divisibility Biconditional:
-- `d | u ∧ d | v  <->  d | (u + v) ∧ d | v`!
theorem bsign_dvd_stern_shear_iff (d u v : BSignPair) :
    (bsign_dvd d u ∧ bsign_dvd d v) ↔ (bsign_dvd d (bsign_add u v) ∧ bsign_dvd d v) := by
  constructor
  · rintro ⟨hu, hv⟩
    exact ⟨bsign_dvd_add hu hv, hv⟩
  · rintro ⟨huv, hv⟩
    refine ⟨?_, hv⟩
    rcases bsign_dvd_add huv (bsign_dvd_neg hv) with ⟨k, hk⟩
    exact ⟨k, bsign_equiv_trans _ _ _ hk (bsign_add_neg_right_cancel u v)⟩

-- ============================================================================
-- PART IV: {auto_cnt} Auto-Compiled Rescued Epoch-6 Conditional Theorems
-- ============================================================================
"""

    full_src = header_and_core + "\n".join(auto_cond_lines) + "\n\nend SiliconBigBang\n"
    out_path = LEAN_DIR / "Track1UnshackledVerify.lean"
    out_path.write_text(full_src, encoding="utf-8")

    BIN_DIR.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ)
    env["LEAN_PATH"] = str(BIN_DIR)
    cmd = [
        str(LEAN_EXE),
        "-o",
        str(BIN_DIR / "Track1UnshackledVerify.olean"),
        str(out_path),
    ]
    res = subprocess.run(cmd, capture_output=True, text=True, env=env)
    if res.returncode != 0 or res.stdout.strip() or res.stderr.strip():
        raise AssertionError(
            f"Track1UnshackledVerify.lean failed (rc={res.returncode}):\n{res.stdout}\n{res.stderr}"
        )
    print(
        f"[PASS] lean.exe verified Track1UnshackledVerify.lean (0 errors, 0 warnings, {auto_cnt} auto-compiled rescued conditional E6 theorems + 4 universal Track-1 theorems)!",
        flush=True,
    )


if __name__ == "__main__":
    main()
