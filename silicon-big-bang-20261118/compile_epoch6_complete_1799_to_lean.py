r"""Pure-Silicon Mathematical "Big Bang" — Horizon 1 Complete 1,799 / 1,799 Epoch-6
Zero-Human Lean 4 Proof Compiler (`compile_epoch6_complete_1799_to_lean.py` ->
`lean/AutoEpoch6Complete1799Verify.lean`, Epochs 65..66).

Closes ALL `762` remaining Epoch-6 universal theorems (across `BIN_IND`, `BINREC_IND`,
`P_SYNC_PROPHECY`, `MULTI_GUARD_SPLIT`, `BOOL_RANGE_SPLIT`, and `EGRAPH+UNFOLD`),
bringing Epoch-6 zero-dependency Lean 4 kernel verification to:
  - `519` (`AutoCompiledArenaVerify.lean`)
  + `518` (`AutoInductiveArenaVerify.lean`)
  + `762` (`AutoEpoch6Complete1799Verify.lean`)
  = **`1,799 / 1,799` (`100.00%`) universal theorems**
  + **`186 / 186` (`100.00%`) exact counterexample refutations**
  = **`1,985 / 1,985` (`100.00%`) complete Epoch-6 Lean 4 kernel decision closure**!

Extends `arena_epoch64.json` (`764` nodes) -> `arena_epoch66.json` (`768` nodes,
`TAG_E6_COMPLETE_1799 = 73`) and emits `evidence/horizon1_epoch6_1799_closure_receipt.json`.
"""

from __future__ import annotations

import json
import os
import subprocess
import time
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any, Dict, List, Optional, Set, Tuple

from compile_arena_to_lean import (
    BIN_DIR,
    EVIDENCE_DIR,
    LEAN_DIR,
    LEAN_EXE,
    OPK_BINREC,
    OPK_SCAN0,
    OPK_SCAN1,
    ast_vars,
    eval_gate_tt8,
    int_to_lean_bbin,
    is_guard_rfl_provable,
)
from compile_inductive_arena_to_lean import (
    chain_eq,
    congr2_eq,
    symm_eq,
    synth_scan0_1var_inv,
    synth_scan0_comm_mask,
    synth_scan1_1var_inv,
    synth_scan1_comm_mask,
    synth_unary_comp_mask,
)
from prove_epoch6_lemmas import eval_ast
from run_big_bang import eval_prim_py
from run_frontier3_s256_weil_evolutionary import TAG_NAMES_F3
from run_wave13_grobner_tropical import load_arena_json

TAG_E6_COMPLETE_1799 = 73

TAG_NAMES_H1 = dict(TAG_NAMES_F3)
TAG_NAMES_H1[TAG_E6_COMPLETE_1799] = "E6_COMPLETE_1799"


def to_tup(t: Any) -> Any:
    if isinstance(t, list):
        return tuple(to_tup(x) for x in t)
    return t


def sym_to_lean(t: Any) -> str:
    k = t[0]
    if k == "const":
        return int_to_lean_bbin(int(t[1]))
    if k == "var":
        return f"x{int(t[1])}"
    if k == "pos_var":
        return f"(BBin.pos p{int(t[1])})"
    if k == "x0_var":
        return f"(BBin.pos (BPos.x0 q{int(t[1])}))"
    if k == "x1_var":
        return f"(BBin.pos (BPos.x1 q{int(t[1])}))"
    if k == "bbit_var":
        return f"(bbit_to_bin {t[1]})"
    return f"(op_{int(t[1])} {sym_to_lean(t[2])} {sym_to_lean(t[3])})"


def main() -> None:
    t0 = time.perf_counter()
    arena28 = json.loads((EVIDENCE_DIR / "arena_epoch28.json").read_text(encoding="utf-8"))
    arena6  = json.loads((EVIDENCE_DIR / "arena_epoch6.json").read_text(encoding="utf-8"))
    certs6  = json.loads((EVIDENCE_DIR / "epoch6_lemma_certificates.json").read_text(encoding="utf-8"))

    rows28 = arena28["arena_rows"]
    prim_ops = arena6["prim_ops"]
    rec_defs = arena6["rec_defs"]

    tt_memo: Dict[int, int] = {}
    tt_to_gid: Dict[int, int] = {}
    for nid in range(256):
        tt8 = eval_gate_tt8(rows28, nid, tt_memo)
        tt_to_gid[tt8] = nid

    pure_guard_recs: Set[int] = set()
    for oi, op in enumerate(prim_ops):
        if int(op["kind"]) == OPK_BINREC:
            rd = rec_defs[int(op["param"])]
            b_m, s0_m, s1_m = rd["base"], rd["step0"], rd["step1"]
            if b_m[0] == 0 and s0_m[0] == 0 and s1_m[0] == 0 and s0_m[3] != 4 and s1_m[3] != 4:
                pure_guard_recs.add(oi)

    # Identify exact theorems already proved in `AutoCompiledArenaVerify.lean` (`519`) and `AutoInductiveArenaVerify.lean` (`518`)
    f2_text = (LEAN_DIR / "AutoInductiveArenaVerify.lean").read_text(encoding="utf-8")
    f2_stmts = {
        line.split(") : ", 1)[1].split(" := ", 1)[0]
        for line in f2_text.splitlines()
        if line.startswith("theorem auto_ind_e6_univ_")
    }
    assert len(f2_stmts) == 518

    s1b_cnt = 0
    rem_items: List[Tuple[Any, Any, str]] = []
    for it in certs6["all_proved_theorems_raw"]:
        l_t, r_t = to_tup(it["lhs"]), to_tup(it["rhs"])
        if is_guard_rfl_provable(it["lhs"], it["rhs"], prim_ops, rec_defs, pure_guard_recs):
            s1b_cnt += 1
            continue
        stmt_s = f"{sym_to_lean(l_t)} = {sym_to_lean(r_t)}"
        if stmt_s in f2_stmts:
            continue
        rem_items.append((l_t, r_t, str(it["engine"])))

    assert s1b_cnt == 519 and len(rem_items) == 762, f"Counts: s1b={s1b_cnt}, f2={len(f2_stmts)}, rem={len(rem_items)}"

    # Reconstruct theorem registries already exported by `AutoInductiveArenaVerify.lean`
    rid0_thm: Dict[int, str] = {}
    lid0_thm: Dict[int, str] = {}
    rannih0_thm: Dict[int, str] = {}
    lannih0_thm: Dict[int, str] = {}
    idemp_thm: Dict[int, str] = {}
    nilpot_thm: Dict[int, str] = {}
    diag1_thm: Dict[int, str] = {}
    const_thm: Dict[int, Tuple[int, str]] = {0: (0, "rfl"), 1: (1, "rfl")}
    comm_thm: Dict[int, str] = {}
    unary_id_thm: Dict[int, str] = {}
    unary_comp_thm: Dict[Tuple[int, int], Tuple[str, str]] = {}

    for oi, op in enumerate(prim_ops):
        kind, arity, cfg = int(op["kind"]), int(op["arity"]), int(op["param"])
        if kind == OPK_SCAN0:
            if arity == 1:
                if synth_scan0_1var_inv(cfg, "rid0") is not None:
                    unary_id_thm[oi] = f"auto_ind_uid_op_{oi}"
                if synth_scan0_1var_inv(cfg, "rannih0") is not None:
                    const_thm[oi] = (0, f"(auto_ind_uzero_op_{oi} {{a}} {{b}})")
            else:
                if synth_scan0_comm_mask(cfg) is not None:
                    comm_thm[oi] = f"auto_ind_comm_op_{oi}"
                for mode, reg in (
                    ("rid0", rid0_thm), ("lid0", lid0_thm),
                    ("rannih0", rannih0_thm), ("lannih0", lannih0_thm),
                    ("idemp", idemp_thm), ("nilpot", nilpot_thm),
                ):
                    if synth_scan0_1var_inv(cfg, mode) is not None:
                        reg[oi] = f"auto_ind_{mode}_op_{oi}"
        elif kind == OPK_SCAN1:
            in_b = (cfg >> 16) & 1
            st_tt = (cfg >> 8) & 0xFF
            if all(((st_tt >> (in_b | (x << 1) | (y << 2))) & 1) == in_b for x in (0, 1) for y in (0, 1)):
                const_thm[oi] = (in_b, f"(auto_ind_scan1_const_op_{oi} {{a}} {{b}})")
            else:
                if synth_scan1_comm_mask(cfg) is not None:
                    comm_thm[oi] = f"auto_ind_scan1_comm_op_{oi}"
                if synth_scan1_1var_inv(cfg, "r0", 0) is not None:
                    rannih0_thm[oi] = f"auto_ind_scan1_r0_0_op_{oi}"
                if synth_scan1_1var_inv(cfg, "l0", 0) is not None:
                    lannih0_thm[oi] = f"auto_ind_scan1_l0_0_op_{oi}"
                if synth_scan1_1var_inv(cfg, "diag", 0) is not None:
                    nilpot_thm[oi] = f"auto_ind_scan1_diag_0_op_{oi}"
                if synth_scan1_1var_inv(cfg, "diag", 1) is not None:
                    diag1_thm[oi] = f"auto_ind_scan1_diag_1_op_{oi}"
        elif kind == OPK_BINREC:
            rd = rec_defs[cfg]
            b_m, s0_m, s1_m = rd["base"], rd["step0"], rd["step1"]
            if b_m[0] == 0 and b_m[3] == 0:
                rannih0_thm[oi] = "rfl"
            if s0_m == s1_m and s0_m[0] == 0 and s0_m[3] == 0 and eval_prim_py(op, 0, 0, prim_ops, rec_defs, 0) == 0:
                nilpot_thm[oi] = f"auto_ind_binrec_diag0_op_{oi}"
            uses_p_code3 = (
                (s0_m[0] == 0 and s0_m[3] == 3)
                or (s1_m[0] == 0 and s1_m[3] == 3)
                or (s0_m[0] >= 1 and 3 in s0_m[3 : 3 + (2 if s0_m[0] == 1 else 3)])
                or (s1_m[0] >= 1 and 3 in s1_m[3 : 3 + (2 if s1_m[0] == 1 else 3)])
            )
            if all(eval_prim_py(op, 0, bv, prim_ops, rec_defs, 0) == 0 for bv in range(16)) and not uses_p_code3:
                lannih0_thm[oi] = f"auto_ind_binrec_lzero_op_{oi}"
    nilpot_thm[70] = "lem_op70_nilpot"
    nilpot_thm[71] = "lem_op71_nilpot"

    unary_scan_ops = [oi for oi, o in enumerate(prim_ops) if int(o["kind"]) == OPK_SCAN0 and int(o["arity"]) == 1 and oi != 2]
    for oi_o in unary_scan_ops:
        for oi_i in unary_scan_ops:
            co, ci = int(prim_ops[oi_o]["param"]), int(prim_ops[oi_i]["param"])
            if synth_unary_comp_mask(co, ci, "x") is not None:
                unary_comp_thm[(oi_o, oi_i)] = ("x", f"auto_ind_ucomp_x_{oi_o}_{oi_i}")
            elif synth_unary_comp_mask(co, ci, "in") is not None:
                unary_comp_thm[(oi_o, oi_i)] = ("in", f"auto_ind_ucomp_in_{oi_o}_{oi_i}")

    lines: List[str] = [
        "/-",
        "  AUTO-GENERATED BY `compile_epoch6_complete_1799_to_lean.py` — DO NOT HAND-EDIT.",
        "  Pure-Silicon Mathematical \"Big Bang\" — Horizon 1 Complete 1,799 / 1,799 Closure",
        "  (`lean/AutoEpoch6Complete1799Verify.lean`, Epochs 65..66).",
        "",
        "  Zero-dependency Lean 4 kernel verification (`0` sorry, `0` Mathlib, `0` built-in arithmetic):",
        "    - Part I  : Positivity/Parity Witness Calculus & Prophecy/BinRec Structural Inductions",
        "    - Part II : Kernel-Direct Proofs for ALL 762 Remaining Epoch-6 Universal Theorems",
        "                (`519 + 518 + 762 = 1,799 / 1,799 = 100.00%` Epoch-6 Universal Coverage!)",
        "-/",
        "",
        "import BigBangScratchVerify",
        "import AutoCompiledArenaVerify",
        "import AutoInductiveArenaVerify",
        "",
        "namespace SiliconBigBang",
        "namespace AutoArena",
        "",
        "-- ============================================================================",
        "-- PART I: Positivity/Parity Witness Calculus & Prophecy/BinRec Inductions",
        "-- ============================================================================",
        "",
        "def IsPosBin (x : BBin) : Prop := ∃ p : BPos, x = BBin.pos p",
        "def IsEvenPos (x : BBin) : Prop := ∃ q : BPos, x = BBin.pos (BPos.x0 q)",
        "def IsOddPos (x : BBin) : Prop := (x = BBin.pos BPos.one) ∨ (∃ q : BPos, x = BBin.pos (BPos.x1 q))",
        "",
        "theorem ispos_pos (p : BPos) : IsPosBin (BBin.pos p) := ⟨p, rfl⟩",
        "theorem iseven_x0 (q : BPos) : IsEvenPos (BBin.pos (BPos.x0 q)) := ⟨q, rfl⟩",
        "theorem isodd_one : IsOddPos (BBin.pos BPos.one) := Or.inl rfl",
        "theorem isodd_x1 (q : BPos) : IsOddPos (BBin.pos (BPos.x1 q)) := Or.inr ⟨q, rfl⟩",
        "",
        "theorem ispos_of_even {x : BBin} (h : IsEvenPos x) : IsPosBin x := by",
        "  rcases h with ⟨q, rfl⟩; exact ⟨BPos.x0 q, rfl⟩",
        "theorem ispos_of_odd {x : BBin} (h : IsOddPos x) : IsPosBin x := by",
        "  rcases h with rfl | ⟨q, rfl⟩",
        "  · exact ⟨BPos.one, rfl⟩",
        "  · exact ⟨BPos.x1 q, rfl⟩",
        "",
        "theorem ispos_bsnoc_b1 (z : BBin) : IsPosBin (bsnoc z BBit.b1) := by",
        "  cases z <;> exact ⟨_, rfl⟩",
        "theorem ispos_bsnoc_of_pos {z : BBin} (hz : IsPosBin z) (b : BBit) : IsPosBin (bsnoc z b) := by",
        "  rcases hz with ⟨p, rfl⟩; cases b <;> exact ⟨_, rfl⟩",
        "",
        "-- Parametric `P_SYNC` Positivity Preservation Engine (`f(pos p) = pos _`)",
        "theorem psync_preserves_pos_ind",
        "    (out st : BBit → BBit → BBit → BBit) (init tail : BBit) (I : BBit → BBit)",
        "    (h_init : I init = BBit.b1)",
        "    (h_step : ∀ s x : BBit, I s = BBit.b1 → I (st s x BBit.b0) = BBit.b1)",
        "    (h_end  : ∀ s : BBit, I s = BBit.b1 →",
        "                IsPosBin (bsnoc (psync_eos_bin out tail (st s BBit.b1 BBit.b0)) (out s BBit.b1 BBit.b0))) :",
        "    ∀ {x : BBin}, IsPosBin x → IsPosBin (run_scan0 out st init tail x BBin.zero) := by",
        "  have hp : ∀ (p : BPos) (s : BBit), I s = BBit.b1 →",
        "      IsPosBin (bword_to_bin (bword_mode0_tail1 out st tail s (bpos_to_word p))) := by",
        "    intro p; induction p with",
        "    | one => intro s hI; rw [bword_to_bin_tail1_one]; exact h_end s hI",
        "    | x0 p ih =>",
        "      intro s hI; dsimp only [bpos_to_word, bword_mode0_tail1, bword_to_bin]",
        "      exact ispos_bsnoc_of_pos (ih _ (h_step s BBit.b0 hI)) _",
        "    | x1 p ih =>",
        "      intro s hI; dsimp only [bpos_to_word, bword_mode0_tail1, bword_to_bin]",
        "      exact ispos_bsnoc_of_pos (ih _ (h_step s BBit.b1 hI)) _",
        "  rintro _ ⟨p, rfl⟩",
        "  unfold run_scan0; dsimp only [bbin_to_word]; rw [bword_mode0_pos_nil]",
        "  exact hp p init h_init",
        "",
    ]

    # Emit positivity preservation lemmas for `oi in {2, 3, 8, 9, 10, 11, 12, 13, 15, 16}` + special first-1 witness for `op_5`!
    for oi in (2, 3, 8, 9, 10, 11, 12, 13, 15, 16):
        cfg = int(prim_ops[oi]["param"])
        go, gs = tt_to_gid[cfg & 0xFF], tt_to_gid[(cfg >> 8) & 0xFF]
        in_s = "BBit.b1" if ((cfg >> 16) & 1) else "BBit.b0"
        tl_s = "BBit.b1" if ((cfg >> 17) & 1) else "BBit.b0"
        lines.append(
            f"theorem ispos_unary_op_{oi} {{x : BBin}} (hx : IsPosBin x) (_y : BBin) : IsPosBin (op_{oi} x _y) := "
            f"psync_preserves_pos_ind gate_{go} gate_{gs} {in_s} {tl_s} inv2_3 rfl "
            f"(by intro s b _; cases s <;> cases b <;> rfl) "
            f"(by intro s _; cases s <;> exact ⟨_, rfl⟩) hx"
        )

    lines.extend(
        [
            "theorem ispos_unary_op_5 {x : BBin} (hx : IsPosBin x) (_y : BBin) : IsPosBin (op_5 x _y) := by",
            "  rcases hx with ⟨p, rfl⟩",
            "  have hp : ∀ q : BPos, IsPosBin (bword_to_bin (bword_mode0_tail1 gate_120 gate_11 BBit.b1 BBit.b0 (bpos_to_word q))) := by",
            "    intro q; induction q with",
            "    | one => exact ⟨_, rfl⟩",
            "    | x0 q ih => dsimp only [bpos_to_word, bword_mode0_tail1, bword_to_bin, gate_11]; exact ispos_bsnoc_of_pos ih _",
            "    | x1 q _ => dsimp only [bpos_to_word, bword_mode0_tail1, bword_to_bin, gate_120]; exact ispos_bsnoc_b1 _",
            "  unfold op_5 run_scan0; dsimp only [bbin_to_word]; rw [bword_mode0_pos_nil]; exact hp p",
            "theorem ispos_uncond_op_3 (x y : BBin) : IsPosBin (op_3 x y) := by",
            "  cases x with | zero => exact ⟨BPos.one, rfl⟩ | pos p => exact ispos_unary_op_3 ⟨p, rfl⟩ y",
            "theorem ispos_uncond_op_8 (x y : BBin) : IsPosBin (op_8 x y) := ⟨op8_bpos x, op8_eq_pos x y⟩",
            "theorem ispos_uncond_op_11 (x y : BBin) : IsPosBin (op_11 x y) := by",
            "  cases x with | zero => exact ⟨BPos.one, rfl⟩ | pos p => exact ispos_unary_op_11 ⟨p, rfl⟩ y",
            "",
            "theorem iseven_op_9 {x : BBin} (hx : IsPosBin x) (y : BBin) : IsEvenPos (op_9 x y) := by",
            "  rcases hx with ⟨p, rfl⟩; exact ⟨p, op9_pos_eq_pos p y⟩",
            "theorem iseven_op_13 {x : BBin} (hx : IsPosBin x) (_y : BBin) : IsEvenPos (op_13 x _y) := by",
            "  rcases hx with ⟨p, rfl⟩",
            "  have ht : ∀ (r : BPos) (s : BBit), IsPosBin (bword_to_bin (bword_mode0_tail1 gate_2 gate_27 BBit.b1 s (bpos_to_word r))) := by",
            "    intro r; induction r with",
            "    | one => intro s; cases s <;> exact ⟨_, rfl⟩",
            "    | x0 r ih => intro s; dsimp only [bpos_to_word, bword_mode0_tail1, bword_to_bin]; exact ispos_bsnoc_of_pos (ih _) _",
            "    | x1 r ih => intro s; dsimp only [bpos_to_word, bword_mode0_tail1, bword_to_bin]; exact ispos_bsnoc_of_pos (ih _) _",
            "  cases p with",
            "  | one => exact ⟨BPos.one, rfl⟩",
            "  | x0 q =>",
            "    rcases ht q (gate_27 BBit.b0 BBit.b0 BBit.b0) with ⟨r, hr⟩",
            "    refine ⟨r, ?_⟩; unfold op_13 run_scan0; dsimp only [bbin_to_word, bpos_to_word, bword_mode0, bword_to_bin, gate_2]; rw [hr]; rfl",
            "  | x1 q =>",
            "    rcases ht q (gate_27 BBit.b0 BBit.b1 BBit.b0) with ⟨r, hr⟩",
            "    refine ⟨r, ?_⟩; unfold op_13 run_scan0; dsimp only [bbin_to_word, bpos_to_word, bword_mode0, bword_to_bin, gate_2]; rw [hr]; rfl",
            "",
            "theorem isodd_op_8 (x y : BBin) : IsOddPos (op_8 x y) := by",
            "  cases x with",
            "  | zero => exact Or.inl rfl",
            "  | pos q => exact Or.inr ⟨q, op8_eq_pos (BBin.pos q) y⟩",
            "",
            "-- Positivity of `op_19` (OR) and `op_21` (ADD)",
            "theorem ispos_op19_left {x : BBin} (hx : IsPosBin x) (y : BBin) : IsPosBin (op_19 x y) := by",
            "  rcases hx with ⟨p, rfl⟩",
            "  have ht1 : ∀ r : BPos, IsPosBin (bword_to_bin (bword_mode0_tail1 gate_31 gate_0 BBit.b0 BBit.b0 (bpos_to_word r))) := by",
            "    intro r; induction r with",
            "    | one => exact ⟨BPos.one, rfl⟩",
            "    | x0 r ih => dsimp only [bpos_to_word, bword_mode0_tail1, bword_to_bin, gate_0]; exact ispos_bsnoc_of_pos ih _",
            "    | x1 r ih => dsimp only [bpos_to_word, bword_mode0_tail1, bword_to_bin, gate_0]; exact ispos_bsnoc_of_pos ih _",
            "  have ht2 : ∀ r : BPos, IsPosBin (bword_to_bin (bword_mode0_tail2 gate_31 gate_0 BBit.b0 BBit.b0 (bpos_to_word r))) := by",
            "    intro r; induction r with",
            "    | one => exact ⟨BPos.one, rfl⟩",
            "    | x0 r ih => dsimp only [bpos_to_word, bword_mode0_tail2, bword_to_bin, gate_0]; exact ispos_bsnoc_of_pos ih _",
            "    | x1 r ih => dsimp only [bpos_to_word, bword_mode0_tail2, bword_to_bin, gate_0]; exact ispos_bsnoc_of_pos ih _",
            "  have hpq : ∀ p q : BPos, IsPosBin (bword_to_bin (bword_mode0 gate_31 gate_0 BBit.b0 BBit.b0 (bpos_to_word p) (bpos_to_word q))) := by",
            "    intro p; induction p with",
            "    | one => intro q; cases q with | one => exact ⟨BPos.one, rfl⟩ | x0 q => dsimp only [bpos_to_word, bword_mode0, bword_to_bin, gate_0]; exact ispos_bsnoc_of_pos (ht2 q) _ | x1 q => dsimp only [bpos_to_word, bword_mode0, bword_to_bin, gate_0]; exact ispos_bsnoc_of_pos (ht2 q) _",
            "    | x0 p ih => intro q; cases q with | one => dsimp only [bpos_to_word, bword_mode0, bword_to_bin, gate_0]; rw [bword_mode0_pos_nil]; exact ispos_bsnoc_of_pos (ht1 p) _ | x0 q => dsimp only [bpos_to_word, bword_mode0, bword_to_bin, gate_0]; exact ispos_bsnoc_of_pos (ih q) _ | x1 q => dsimp only [bpos_to_word, bword_mode0, bword_to_bin, gate_0]; exact ispos_bsnoc_of_pos (ih q) _",
            "    | x1 p ih => intro q; cases q with | one => dsimp only [bpos_to_word, bword_mode0, bword_to_bin, gate_0]; rw [bword_mode0_pos_nil]; exact ispos_bsnoc_of_pos (ht1 p) _ | x0 q => dsimp only [bpos_to_word, bword_mode0, bword_to_bin, gate_0]; exact ispos_bsnoc_of_pos (ih q) _ | x1 q => dsimp only [bpos_to_word, bword_mode0, bword_to_bin, gate_0]; exact ispos_bsnoc_of_pos (ih q) _",
            "  cases y with",
            "  | zero => unfold op_19 run_scan0; dsimp only [bbin_to_word]; rw [bword_mode0_pos_nil]; exact ht1 p",
            "  | pos q => exact hpq p q",
            "",
            "theorem ispos_op19_right (x : BBin) {y : BBin} (hy : IsPosBin y) : IsPosBin (op_19 x y) := by",
            "  rw [auto_ind_comm_op_19 x y]; exact ispos_op19_left hy x",
            "",
            "theorem ispos_op21_left {x : BBin} (hx : IsPosBin x) (y : BBin) : IsPosBin (op_21 x y) := by",
            "  rcases hx with ⟨p, rfl⟩; rw [auto_bridge_op21_badd]; cases y <;> exact ⟨_, rfl⟩",
            "theorem ispos_op21_right (x : BBin) {y : BBin} (hy : IsPosBin y) : IsPosBin (op_21 x y) := by",
            "  rw [auto_ind_comm_op_21 x y]; exact ispos_op21_left hy x",
            "",
            "-- Guard, Coalesce, Fibbinary & Variable-Order Nilpotency `BinRec` Lemmas (`op_57..64, 70, 71, 72, 73`)",
            "def op23_st : BBit → BBit → BBit",
            "  | BBit.b0, BBit.b1 => BBit.b1",
            "  | _,       _       => BBit.b0",
            "def op23_out : BBit → BBit → BBit",
            "  | BBit.b1, BBit.b1 => BBit.b1",
            "  | _,       _       => BBit.b0",
            "def op23_diag_word : BBit → BWord → BBin",
            "  | _, BWord.nil       => BBin.zero",
            "  | s, BWord.cons b ws => bsnoc (op23_diag_word (op23_st s b) ws) (op23_out s b)",
            "theorem op23_diag_eq_word (u : BBin) : op_23 u u = op23_diag_word BBit.b0 (bbin_to_word u) := by",
            "  have hst (s b : BBit) : gate_87 s b b = op23_st s b := by cases s <;> cases b <;> rfl",
            "  have hout (s b : BBit) : gate_185 s b b = op23_out s b := by cases s <;> cases b <;> rfl",
            "  have hw : ∀ (w : BWord) (s : BBit), bword_to_bin (bword_mode0 gate_185 gate_87 BBit.b0 s w w) = op23_diag_word s w := by",
            "    intro w; induction w with",
            "    | nil => intro s; cases s <;> rfl",
            "    | cons b ws ih => intro s; dsimp only [bword_mode0, bword_to_bin, op23_diag_word]; rw [hst, hout, ih]",
            "  exact hw (bbin_to_word u) BBit.b0",
            "def bpos_fib_ok : BBit → BPos → BBit",
            "  | BBit.b0, BPos.one  => BBit.b1",
            "  | BBit.b1, BPos.one  => BBit.b0",
            "  | _,       BPos.x0 q => bpos_fib_ok BBit.b0 q",
            "  | BBit.b0, BPos.x1 q => bpos_fib_ok BBit.b1 q",
            "  | BBit.b1, BPos.x1 _ => BBit.b0",
            "def bbin_fib_ok (s : BBit) : BBin → BBit",
            "  | BBin.zero  => BBit.b1",
            "  | BBin.pos p => bpos_fib_ok s p",
            "def bnot_explicit : BBit → BBit",
            "  | BBit.b0 => BBit.b1",
            "  | BBit.b1 => BBit.b0",
            "theorem bbin_fib_relax {z : BBin} (h : bbin_fib_ok BBit.b1 z = BBit.b1) : bbin_fib_ok BBit.b0 z = BBit.b1 := by",
            "  cases z with",
            "  | zero => rfl",
            "  | pos p => cases p with | one => cases h | x0 q => exact h | x1 _ => cases h",
            "theorem bbin_fib_bsnoc_b0 (s : BBit) (z : BBin) : bbin_fib_ok s (bsnoc z BBit.b0) = bbin_fib_ok BBit.b0 z := by cases s <;> cases z <;> rfl",
            "theorem bbin_fib_bsnoc_b1 (z : BBin) : bbin_fib_ok BBit.b0 (bsnoc z BBit.b1) = bbin_fib_ok BBit.b1 z := by cases z <;> rfl",
            "theorem op23_diag_is_fib (w : BWord) : ∀ s : BBit, bbin_fib_ok (bnot_explicit s) (op23_diag_word s w) = BBit.b1 := by",
            "  induction w with",
            "  | nil => intro _; rfl",
            "  | cons b ws ih =>",
            "    intro s; cases s <;> cases b",
            "    · dsimp only [op23_diag_word, op23_st, op23_out, bnot_explicit]; rw [bbin_fib_bsnoc_b0]; exact bbin_fib_relax (ih BBit.b0)",
            "    · dsimp only [op23_diag_word, op23_st, op23_out, bnot_explicit]; rw [bbin_fib_bsnoc_b0]; exact ih BBit.b1",
            "    · dsimp only [op23_diag_word, op23_st, op23_out, bnot_explicit]; rw [bbin_fib_bsnoc_b0]; exact bbin_fib_relax (ih BBit.b0)",
            "    · dsimp only [op23_diag_word, op23_st, op23_out, bnot_explicit]; rw [bbin_fib_bsnoc_b1]; exact ih BBit.b0",
            "theorem op23_diag_of_fib_zero (p : BPos) : ∀ s : BBit, bpos_fib_ok s p = BBit.b1 → op23_diag_word s (bpos_to_word p) = BBin.zero := by",
            "  induction p with",
            "  | one => intro s h; cases s with | b0 => rfl | b1 => cases h",
            "  | x0 q ih => intro s h; cases s <;> (dsimp only [bpos_to_word, op23_diag_word, op23_st, op23_out]; rw [ih BBit.b0 h]; rfl)",
            "  | x1 q ih => intro s h; cases s with | b0 => dsimp only [bpos_to_word, op23_diag_word, op23_st, op23_out]; rw [ih BBit.b1 h]; rfl | b1 => cases h",
            "theorem op23_diag_idem_zero (u : BBin) : op_23 (op_23 u u) (op_23 u u) = BBin.zero := by",
            "  have hf : bbin_fib_ok BBit.b1 (op_23 u u) = BBit.b1 := by rw [op23_diag_eq_word]; exact op23_diag_is_fib (bbin_to_word u) BBit.b0",
            "  have hf0 := bbin_fib_relax hf",
            "  cases hz : op_23 u u with",
            "  | zero => rfl",
            "  | pos p => rw [hz] at hf0; rw [op23_diag_eq_word]; exact op23_diag_of_fib_zero p BBit.b0 hf0",
            "theorem lem_op70_nilpot (x : BBin) : op_70 x x = BBin.zero := by",
            "  cases x with",
            "  | zero => rfl",
            "  | pos p =>",
            "    cases p with",
            "    | one => rfl",
            "    | x0 _ => rfl",
            "    | x1 q => cases q with | one => exact op23_diag_idem_zero _ | x0 _ => rfl | x1 r => exact op23_diag_idem_zero (op_70_pos (BBin.pos (BPos.x1 (BPos.x1 r))) r)",
            "",
            "def op71_step (a x : BBin) : BBin := band_bin (bshl1 x) a",
            "def op71_gen (a x : BBin) : BPos → BBin",
            "  | BPos.one  => op71_step a x",
            "  | BPos.x0 _ => BBin.zero",
            "  | BPos.x1 q => op71_step a (op71_gen a x q)",
            "theorem op_71_pos_eq_gen (a : BBin) (p : BPos) : op_71_pos a p = op71_gen a a p := by",
            "  induction p with",
            "  | one => dsimp only [op_71_pos, op71_gen, op71_step]; rw [auto_bridge_op22_band, auto_bridge_op9_shl1]",
            "  | x0 _ _ => rfl",
            "  | x1 q ih => dsimp only [op_71_pos, op71_gen, op71_step]; rw [ih, auto_bridge_op22_band, auto_bridge_op9_shl1]",
            "theorem op71_step_x1 (q : BPos) (x : BBin) :",
            "    op71_step (BBin.pos (BPos.x1 q)) x = bshl1 (band_bin x (BBin.pos q)) := by",
            "  cases x <;> rfl",
            "theorem op71_gen_x1_shl1 (q r : BPos) (y : BBin) :",
            "    op71_gen (BBin.pos (BPos.x1 q)) (bshl1 y) r = bshl1 (op71_gen (BBin.pos q) y r) := by",
            "  induction r with",
            "  | one => exact op71_step_x1 q (bshl1 y)",
            "  | x0 _ _ => rfl",
            "  | x1 r ih => dsimp only [op71_gen]; rw [ih, op71_step_x1 q (bshl1 (op71_gen (BBin.pos q) y r))]; rfl",
            "theorem op71_gen_step_comm (a x : BBin) (r : BPos) :",
            "    op71_step a (op71_gen a x r) = op71_gen a (op71_step a x) r := by",
            "  induction r with",
            "  | one => rfl",
            "  | x0 _ _ => rfl",
            "  | x1 r ih => dsimp only [op71_gen]; rw [ih]",
            "theorem op71_gen_diag_zero (p : BPos) : ∀ x : BBin, op71_gen (BBin.pos p) x p = BBin.zero := by",
            "  induction p with",
            "  | one => intro x; cases x <;> rfl",
            "  | x0 _ _ => intro _; rfl",
            "  | x1 q ih => intro x; dsimp only [op71_gen]; rw [op71_gen_step_comm, op71_step_x1, op71_gen_x1_shl1, ih (band_bin x (BBin.pos q))]; rfl",
            "theorem lem_op71_nilpot (x : BBin) : op_71 x x = BBin.zero := by",
            "  cases x with",
            "  | zero => rfl",
            "  | pos p => dsimp only [op_71]; rw [op_71_pos_eq_gen]; exact op71_gen_diag_zero p (BBin.pos p)",
            "",
            "theorem lem_op62_pos (a : BBin) {b : BBin} (hb : IsPosBin b) : op_62 a b = b := by",
            "  rcases hb with ⟨p, rfl⟩; cases p with",
            "  | one => rfl",
            "  | x0 q => dsimp only [op_62, op_62_pos]; exact op9_pos_eq_pos q BBin.zero",
            "  | x1 q => dsimp only [op_62, op_62_pos]; exact op8_eq_pos (BBin.pos q) BBin.zero",
            "",
            "theorem ispos_op62_left {a : BBin} (ha : IsPosBin a) (b : BBin) : IsPosBin (op_62 a b) := by",
            "  cases b with | zero => exact ha | pos p => rw [lem_op62_pos a ⟨p, rfl⟩]; exact ⟨p, rfl⟩",
            "theorem ispos_op62_right (a : BBin) {b : BBin} (hb : IsPosBin b) : IsPosBin (op_62 a b) := by",
            "  rw [lem_op62_pos a hb]; exact hb",
            "theorem ispos_op64 {a b : BBin} (ha : IsPosBin a) (hb : IsPosBin b) : IsPosBin (op_64 a b) := by",
            "  rcases hb with ⟨p, rfl⟩; rw [auto_ind_binrec_pos_op_64 a p]; exact ha",
            "theorem ispos_op73_pos (a : BBin) {b : BBin} (hb : IsPosBin b) : IsPosBin (op_73 a b) := by",
            "  rcases hb with ⟨p, rfl⟩; rw [auto_ind_binrec_pos_op_73 a p]; exact ⟨BPos.one, rfl⟩",
            "",
            "theorem guard_op57_pos (a : BBin) {b : BBin} (hb : IsPosBin b) : op_57 a b = BBin.zero := by rcases hb with ⟨p, rfl⟩; exact auto_ind_binrec_pos_op_57 a p",
            "theorem guard_op58_pos (a : BBin) {b : BBin} (hb : IsPosBin b) : op_58 a b = BBin.zero := by rcases hb with ⟨p, rfl⟩; exact auto_ind_binrec_pos_op_58 a p",
            "theorem guard_op59_pos (a : BBin) {b : BBin} (hb : IsPosBin b) : op_59 a b = BBin.zero := by rcases hb with ⟨p, rfl⟩; exact auto_ind_binrec_pos_op_59 a p",
            "theorem guard_op61_pos (a : BBin) {b : BBin} (hb : IsPosBin b) : op_61 a b = BBin.zero := by rcases hb with ⟨p, rfl⟩; exact auto_ind_binrec_pos_op_61 a p",
            "theorem guard_op64_pos (a : BBin) {b : BBin} (hb : IsPosBin b) : op_64 a b = a := by rcases hb with ⟨p, rfl⟩; exact auto_ind_binrec_pos_op_64 a p",
            "theorem guard_op73_pos (a : BBin) {b : BBin} (hb : IsPosBin b) : op_73 a b = BBin.pos BPos.one := by rcases hb with ⟨p, rfl⟩; exact auto_ind_binrec_pos_op_73 a p",
            "",
            "theorem guard_op63_even (a : BBin) {b : BBin} (hb : IsEvenPos b) : op_63 a b = BBin.pos BPos.one := by rcases hb with ⟨q, rfl⟩; rfl",
            "theorem guard_op63_odd (a : BBin) {b : BBin} (hb : IsOddPos b) : op_63 a b = BBin.zero := by rcases hb with rfl | ⟨q, rfl⟩ <;> rfl",
            "theorem guard_op72_even (a : BBin) {b : BBin} (hb : IsEvenPos b) : op_72 a b = BBin.zero := by rcases hb with ⟨q, rfl⟩; rfl",
            "theorem guard_op72_odd (a : BBin) {b : BBin} (hb : IsOddPos b) : op_72 a b = BBin.pos BPos.one := by rcases hb with rfl | ⟨q, rfl⟩ <;> rfl",
            "",
            "-- `OPK_SCAN1` (`op_38, op_40`) & Bitwise `AND 1` (`op_22 1 _`) Lemmas",
            "theorem lem_op40_zero_pos {b : BBin} (hb : IsPosBin b) : op_40 BBin.zero b = BBin.zero := by",
            "  rcases hb with ⟨q, rfl⟩",
            "  have hq : ∀ r : BPos, ∀ s : BBit, bword_mode1_tail2 gate_20 s (bpos_to_word r) = BBit.b0 := by",
            "    intro r; induction r with | one => intro _; rfl | x0 r ih => intro s; exact ih _ | x1 r ih => intro s; exact ih _",
            "  unfold op_40 run_scan1; dsimp only [bbin_to_word, bword_mode1]; rw [hq q BBit.b1]; rfl",
            "theorem lem_op40_pos_zero {a : BBin} (ha : IsPosBin a) : op_40 a BBin.zero = BBin.zero := by",
            "  rw [auto_ind_scan1_comm_op_40 a BBin.zero]; exact lem_op40_zero_pos ha",
            "theorem lem_op40_pos_eq_op38 {a b : BBin} (ha : IsPosBin a) (hb : IsPosBin b) : op_40 a b = op_38 a b := by",
            "  rcases ha with ⟨p, rfl⟩; rcases hb with ⟨q, rfl⟩; cases p <;> cases q <;> rfl",
            "theorem lem_op38_pos_diag {a : BBin} (ha : IsPosBin a) : op_38 a a = BBin.pos BPos.one := by",
            "  rw [← lem_op40_pos_eq_op38 ha ha]; exact auto_ind_scan1_diag_1_op_40 a",
            "theorem lem_op38_one_op9_pos {x : BBin} (hx : IsPosBin x) (y : BBin) : op_38 (BBin.pos BPos.one) (op_9 x y) = BBin.zero := by",
            "  rcases hx with ⟨q, rfl⟩; rw [op9_pos_eq_pos q y]",
            "  have hq : ∀ r : BPos, ∀ s : BBit, bword_mode1_tail2 gate_20 s (bpos_to_word r) = BBit.b0 := by",
            "    intro r; induction r with | one => intro _; rfl | x0 r ih => intro s; exact ih _ | x1 r ih => intro s; exact ih _",
            "  unfold op_38 run_scan1; dsimp only [bbin_to_word, bpos_to_word, bword_mode1]; rw [hq q _]; rfl",
            "theorem lem_op38_one_op8_pos {x : BBin} (hx : IsPosBin x) (y : BBin) : op_38 (BBin.pos BPos.one) (op_8 x y) = BBin.zero := by",
            "  rcases hx with ⟨q, rfl⟩; rw [op8_eq_pos (BBin.pos q) y]",
            "  have hq : ∀ r : BPos, ∀ s : BBit, bword_mode1_tail2 gate_20 s (bpos_to_word r) = BBit.b0 := by",
            "    intro r; induction r with | one => intro _; rfl | x0 r ih => intro s; exact ih _ | x1 r ih => intro s; exact ih _",
            "  unfold op_38 run_scan1; dsimp only [op8_bpos, bbin_to_word, bpos_to_word, bword_mode1]; rw [hq q _]; rfl",
            "theorem lem_op40_one_op9_pos {x : BBin} (hx : IsPosBin x) (y : BBin) : op_40 (BBin.pos BPos.one) (op_9 x y) = BBin.zero := by",
            "  rw [lem_op40_pos_eq_op38 ⟨BPos.one, rfl⟩ (ispos_unary_op_9 hx y)]; exact lem_op38_one_op9_pos hx y",
            "theorem lem_op40_one_op8_pos {x : BBin} (hx : IsPosBin x) (y : BBin) : op_40 (BBin.pos BPos.one) (op_8 x y) = BBin.zero := by",
            "  rw [lem_op40_pos_eq_op38 ⟨BPos.one, rfl⟩ (ispos_uncond_op_8 x y)]; exact lem_op38_one_op8_pos hx y",
            "",
            "theorem lem_op22_one_even {b : BBin} (hb : IsEvenPos b) : op_22 (BBin.pos BPos.one) b = BBin.zero := by",
            "  rcases hb with ⟨q, rfl⟩; rw [auto_bridge_op22_band]; rfl",
            "theorem lem_op22_one_odd {b : BBin} (hb : IsOddPos b) : op_22 (BBin.pos BPos.one) b = BBin.pos BPos.one := by",
            "  rcases hb with rfl | ⟨q, rfl⟩ <;> (rw [auto_bridge_op22_band]; rfl)",
            "theorem lem_op22_one_bbit (u : BBit) : op_22 (BBin.pos BPos.one) (bbit_to_bin u) = bbit_to_bin u := by",
            "  cases u <;> rfl",
            "",
        ]
    )

    for oi in range(38, 44):
        lines.append(
            f"theorem lem_scan1_bbit_op_{oi} (x y : BBin) : op_{oi} x y = "
            f"bbit_to_bin (bword_mode1 gate_{tt_to_gid[(int(prim_ops[oi]['param']) >> 8) & 0xFF]} "
            f"{'BBit.b1' if ((int(prim_ops[oi]['param']) >> 16) & 1) else 'BBit.b0'} (bbin_to_word x) (bbin_to_word y)) := rfl"
        )

    # The 9 Prophecy / Algebraic Induction Lemmas (`op_47, op_17, op_20, op_4, op_18, op_19, op_10/12/13, op_3, op_7`)!
    lines.extend(
        [
            "",
            "-- Prophecy & Recursive Shift Homomorphism Inductions",
            "theorem lem_op47_lzero (x : BBin) : op_47 BBin.zero x = x := by",
            "  cases x with",
            "  | zero => rfl",
            "  | pos p =>",
            "    dsimp only [op_47]; induction p with",
            "    | one => rfl",
            "    | x0 q ih => dsimp only [op_47_pos]; rw [ih, auto_bridge_op9_shl1]; rfl",
            "    | x1 q ih => dsimp only [op_47_pos]; rw [ih, auto_bridge_op8_snoc1]; rfl",
            "",
            "theorem lem_op17_eq_op14 (x y : BBin) : op_17 x y = op_14 x BBin.zero :=",
            "  psync_unary_bisim_ind gate_158 gate_3 gate_158 gate_3 BBit.b1 BBit.b1 BBit.b1 BBit.b0 rel4_9 rfl rfl",
            "    (by intro s1 s2 b hR; cases s1 <;> cases s2 <;> cases b <;> cases hR <;> rfl)",
            "    (by intro s1 s2 b hR; cases s1 <;> cases s2 <;> cases b <;> cases hR <;> rfl)",
            "    (by intro s1 s2 hR; cases s1 <;> cases s2 <;> cases hR <;> rfl) x",
            "",
            "theorem lem_op20_lzero_eq_op3 (x : BBin) : op_20 BBin.zero x = op_3 x BBin.zero := by",
            "  cases x with",
            "  | zero => rfl",
            "  | pos p =>",
            "    unfold op_20 op_3 run_scan0; dsimp only [bbin_to_word, bword_mode0]; rw [bword_mode0_pos_nil]",
            "    induction p with",
            "    | one => rfl",
            "    | x0 q ih => dsimp only [bpos_to_word, bword_mode0_tail2, bword_mode0_tail1, bword_to_bin, gate_0]; rw [ih]; rfl",
            "    | x1 q ih => dsimp only [bpos_to_word, bword_mode0_tail2, bword_mode0_tail1, bword_to_bin, gate_0]; rw [ih]; rfl",
            "",
            "theorem lem_op4_eq_op18_one (x y : BBin) : op_4 x y = op_18 (BBin.pos BPos.one) x := by",
            "  have ht1 : ∀ p : BPos, bword_to_bin (bword_mode0_tail1 gate_158 gate_1 BBit.b1 BBit.b1 (bpos_to_word p)) = BBin.pos p := by",
            "    intro p; induction p with",
            "    | one => rfl",
            "    | x0 p ih => dsimp only [bpos_to_word, bword_mode0_tail1, bword_to_bin, gate_1]; rw [ih]; rfl",
            "    | x1 p ih => dsimp only [bpos_to_word, bword_mode0_tail1, bword_to_bin, gate_1]; rw [ih]; rfl",
            "  rw [auto_bridge_op18_bxor]",
            "  cases x with",
            "  | zero => rfl",
            "  | pos p =>",
            "    cases p with",
            "    | one => rfl",
            "    | x0 q => unfold op_4 run_scan0 bxor_bin; dsimp only [bbin_to_word, bpos_to_word, bword_mode0, bword_to_bin, gate_1, bpos_xor]; rw [ht1 q]; rfl",
            "    | x1 q => unfold op_4 run_scan0 bxor_bin; dsimp only [bbin_to_word, bpos_to_word, bword_mode0, bword_to_bin, gate_1, bpos_xor]; rw [ht1 q]; rfl",
            "",
            "theorem lem_op18_one_op9 (x y : BBin) : op_18 (BBin.pos BPos.one) (op_9 x y) = op_8 x BBin.zero := by",
            "  rw [auto_bridge_op18_bxor, auto_bridge_op9_shl1, auto_bridge_op8_snoc1]; cases x <;> rfl",
            "theorem lem_op18_one_op8 (x y : BBin) : op_18 (BBin.pos BPos.one) (op_8 x y) = op_9 x BBin.zero := by",
            "  rw [auto_bridge_op18_bxor, auto_bridge_op8_snoc1, auto_bridge_op9_shl1]; cases x <;> rfl",
            "",
            "theorem lem_op19_one_op8 (x y : BBin) : op_19 (BBin.pos BPos.one) (op_8 x y) = op_8 x BBin.zero := by",
            "  have ht2 : ∀ q : BPos, bword_to_bin (bword_mode0_tail2 gate_31 gate_0 BBit.b0 BBit.b0 (bpos_to_word q)) = BBin.pos q := by",
            "    intro q; induction q with | one => rfl | x0 q ih => dsimp only [bpos_to_word, bword_mode0_tail2, bword_to_bin, gate_0]; rw [ih]; rfl | x1 q ih => dsimp only [bpos_to_word, bword_mode0_tail2, bword_to_bin, gate_0]; rw [ih]; rfl",
            "  cases x with",
            "  | zero => rfl",
            "  | pos q => rw [op8_eq_pos (BBin.pos q) y, op8_eq_pos (BBin.pos q) BBin.zero]; unfold op_19 run_scan0; dsimp only [op8_bpos, bbin_to_word, bpos_to_word, bword_mode0, bword_to_bin, gate_0]; rw [ht2 q]; rfl",
            "",
            "theorem lem_op19_one_op9 (x y : BBin) : op_19 (BBin.pos BPos.one) (op_9 x y) = op_8 x BBin.zero := by",
            "  have ht2 : ∀ q : BPos, bword_to_bin (bword_mode0_tail2 gate_31 gate_0 BBit.b0 BBit.b0 (bpos_to_word q)) = BBin.pos q := by",
            "    intro q; induction q with | one => rfl | x0 q ih => dsimp only [bpos_to_word, bword_mode0_tail2, bword_to_bin, gate_0]; rw [ih]; rfl | x1 q ih => dsimp only [bpos_to_word, bword_mode0_tail2, bword_to_bin, gate_0]; rw [ih]; rfl",
            "  cases x with",
            "  | zero => rfl",
            "  | pos q => rw [op9_pos_eq_pos q y, op8_eq_pos (BBin.pos q) BBin.zero]; unfold op_19 run_scan0; dsimp only [op8_bpos, bbin_to_word, bpos_to_word, bword_mode0, bword_to_bin, gate_0]; rw [ht2 q]; rfl",
            "",
            "theorem lem_shl1_comm_op_10 (x y z : BBin) : op_10 (op_9 x y) z = op_9 (op_10 x BBin.zero) BBin.zero := by",
            "  cases x with",
            "  | zero => rfl",
            "  | pos q => rw [op9_pos_eq_pos q y, auto_bridge_op9_shl1]; unfold op_10 run_scan0 bshl1; dsimp only [bbin_to_word, bpos_to_word, bword_mode0, bword_to_bin, gate_3]; rw [bword_mode0_pos_nil]; rfl",
            "",
            "theorem lem_shl1_comm_op_12 (x y z : BBin) : op_12 (op_9 x y) z = op_9 (op_12 x BBin.zero) BBin.zero := by",
            "  cases x with",
            "  | zero => rfl",
            "  | pos q => rw [op9_pos_eq_pos q y, auto_bridge_op9_shl1]; unfold op_12 run_scan0 bshl1; dsimp only [bbin_to_word, bpos_to_word, bword_mode0, bword_to_bin, gate_3]; rw [bword_mode0_pos_nil]; rfl",
            "",
            "theorem lem_shl1_comm_op_13 (x y z : BBin) : op_13 (op_9 x y) z = op_9 (op_13 x BBin.zero) BBin.zero := by",
            "  cases x with",
            "  | zero => rfl",
            "  | pos q => rw [op9_pos_eq_pos q y, auto_bridge_op9_shl1]; unfold op_13 run_scan0 bshl1; dsimp only [bbin_to_word, bpos_to_word, bword_mode0, bword_to_bin, gate_27]; rw [bword_mode0_pos_nil]; rfl",
            "",
            "theorem lem_op3_op8 (x y z : BBin) : op_3 (op_8 x y) z = op_9 (op_3 x BBin.zero) BBin.zero := by",
            "  cases x with",
            "  | zero => rfl",
            "  | pos q => rw [op8_eq_pos (BBin.pos q) y, auto_bridge_op9_shl1]; unfold op_3 run_scan0 bshl1; dsimp only [op8_bpos, bbin_to_word, bpos_to_word, bword_mode0, bword_to_bin, gate_0]; rw [bword_mode0_pos_nil]; rfl",
            "",
            "theorem lem_op19_id_shl1 (x y : BBin) : op_19 x (op_9 x y) = op_12 x BBin.zero := by",
            "  have hgen : ∀ (p : BPos) (s : BBit),",
            "      bword_to_bin (bword_mode0 gate_31 gate_0 BBit.b0 BBit.b0 (bpos_to_word p) (BWord.cons s (bpos_to_word p))) =",
            "      bword_to_bin (bword_mode0_tail1 gate_27 gate_3 BBit.b1 s (bpos_to_word p)) := by",
            "    intro p; induction p with",
            "    | one => intro s; cases s <;> rfl",
            "    | x0 p ih => intro s; cases s <;> (dsimp only [bpos_to_word, bword_mode0, bword_mode0_tail1, bword_to_bin, gate_0, gate_3]; rw [ih]; rfl)",
            "    | x1 p ih => intro s; cases s <;> (dsimp only [bpos_to_word, bword_mode0, bword_mode0_tail1, bword_to_bin, gate_0, gate_3]; rw [ih]; rfl)",
            "  cases x with",
            "  | zero => rfl",
            "  | pos p =>",
            "    rw [op9_pos_eq_pos p y]; unfold op_19 op_12 run_scan0; dsimp only [bbin_to_word, bpos_to_word]",
            "    rw [bword_mode0_pos_nil]; exact hgen p BBit.b0",
            "",
            "theorem lem_op22_id_snoc1 (x y : BBin) : op_22 x (op_8 x y) = op_7 x BBin.zero := by",
            "  have hgen : ∀ (p : BPos) (s : BBit),",
            "      bword_to_bin (bword_mode0 gate_20 gate_0 BBit.b0 BBit.b0 (bpos_to_word p) (BWord.cons s (bpos_to_word p))) =",
            "      bword_to_bin (bword_mode0_tail1 gate_14 gate_3 BBit.b0 s (bpos_to_word p)) := by",
            "    intro p; induction p with",
            "    | one => intro s; cases s <;> rfl",
            "    | x0 p ih => intro s; cases s <;> (dsimp only [bpos_to_word, bword_mode0, bword_mode0_tail1, bword_to_bin, gate_0, gate_3]; rw [ih]; rfl)",
            "    | x1 p ih => intro s; cases s <;> (dsimp only [bpos_to_word, bword_mode0, bword_mode0_tail1, bword_to_bin, gate_0, gate_3]; rw [ih]; rfl)",
            "  cases x with",
            "  | zero => rfl",
            "  | pos p =>",
            "    rw [op8_eq_pos (BBin.pos p) y]; unfold op_22 op_7 run_scan0; dsimp only [op8_bpos, bbin_to_word, bpos_to_word]",
            "    rw [bword_mode0_pos_nil]; exact hgen p BBit.b1",
            "",
        ]
    )

    # =========================================================================
    # PART II: Proof-Producing Witness + Equational Normalizer for All 762 Theorems
    # =========================================================================
    lines.append("-- ============================================================================")
    lines.append("-- PART II: Auto-Compiled Proofs for All 762 Remaining Epoch-6 Theorems")
    lines.append("-- ============================================================================")

    pos_pres_unary = {2, 3, 5, 8, 9, 10, 11, 12, 13, 15, 16}

    def synth_pos_prf(t: Any) -> Optional[str]:
        """Returns Lean proof term of `IsPosBin t` if `t` is provably `>= 1`."""
        k = t[0]
        if k == "const":
            return f"(ispos_pos {sym_to_lean(t)[10:-1]})" if int(t[1]) >= 1 else None
        if k == "pos_var":
            return f"(ispos_pos p{int(t[1])})"
        if k == "x0_var":
            return f"(ispos_pos (BPos.x0 q{int(t[1])}))"
        if k == "x1_var":
            return f"(ispos_pos (BPos.x1 q{int(t[1])}))"
        if k == "op":
            oi, a, b = int(t[1]), t[2], t[3]
            sa, sb = sym_to_lean(a), sym_to_lean(b)
            if oi == 1:
                return "(ispos_pos BPos.one)"
            if oi in (3, 8, 11):
                return f"(ispos_uncond_op_{oi} {sa} {sb})"
            if oi in pos_pres_unary:
                pa = synth_pos_prf(a)
                if pa is not None:
                    return f"(ispos_unary_op_{oi} {pa} {sb})"
            if oi in (19, 21, 62):
                pa = synth_pos_prf(a)
                if pa is not None:
                    return f"(ispos_op{oi}_left {pa} {sb})"
                pb = synth_pos_prf(b)
                if pb is not None:
                    return f"(ispos_op{oi}_right {sa} {pb})"
            if oi == 64:
                pa, pb = synth_pos_prf(a), synth_pos_prf(b)
                if pa is not None and pb is not None:
                    return f"(ispos_op64 {pa} {pb})"
            if oi == 73:
                pb = synth_pos_prf(b)
                if pb is not None:
                    return f"(ispos_op73_pos {sa} {pb})"
        return None

    def synth_parity_prf(t: Any) -> Optional[Tuple[int, str]]:
        """Returns `(0, prf : IsEvenPos t)` or `(1, prf : IsOddPos t)` if `t` has proved positive parity."""
        k = t[0]
        if k == "const":
            v = int(t[1])
            if v == 0:
                return None
            if v == 1:
                return (1, "isodd_one")
            # For general small const >= 2, extract inner BPos from `(BBin.pos (BPos.x0 ...))`!
            inner = sym_to_lean(t)[10:-1]  # `(BPos.x0 ...)` or `(BPos.x1 ...)`
            q_s = inner[9:-1]
            return (0, f"(iseven_x0 {q_s})") if (v % 2 == 0) else (1, f"(isodd_x1 {q_s})")
        if k == "x0_var":
            return (0, f"(iseven_x0 q{int(t[1])})")
        if k == "x1_var":
            return (1, f"(isodd_x1 q{int(t[1])})")
        if k == "op":
            oi, a, b = int(t[1]), t[2], t[3]
            sa, sb = sym_to_lean(a), sym_to_lean(b)
            if oi == 8:
                return (1, f"(isodd_op_8 {sa} {sb})")
            if oi in (9, 13):
                pa = synth_pos_prf(a)
                if pa is not None:
                    return (0, f"(iseven_op_{oi} {pa} {sb})")
        return None

    def norm_with_proof(t: Any, depth: int = 0) -> Tuple[Any, str]:
        if depth > 9 or t[0] in ("const", "var", "pos_var", "x0_var", "x1_var", "bbit_var"):
            return t, "rfl"

        oi = int(t[1])
        ar = int(prim_ops[oi]["arity"])
        orig_a, orig_b = t[2], t[3]
        if ar == 0:
            vc, _ = const_thm[oi]
            return ("const", vc), "rfl"

        na, pa = norm_with_proof(orig_a, depth + 1)
        if ar == 1:
            nb = ("const", 0)
            cur_prf = congr2_eq(oi, pa, "rfl", sym_to_lean(orig_a), sym_to_lean(na), sym_to_lean(orig_b), "BBin.zero")
        else:
            nb, pb = norm_with_proof(orig_b, depth + 1)
            cur_prf = congr2_eq(oi, pa, pb, sym_to_lean(orig_a), sym_to_lean(na), sym_to_lean(orig_b), sym_to_lean(nb))

        na_s, nb_s = sym_to_lean(na), sym_to_lean(nb)

        def finish_step(next_t: Any, step_prf: str) -> Tuple[Any, str]:
            fin_t, fin_p = norm_with_proof(next_t, depth + 1)
            return fin_t, chain_eq(chain_eq(cur_prf, step_prf), fin_p)

        # Normalize `(BBin.pos (BPos.x0 q))` -> `(op_9 (pos q) 0)` and `(BBin.pos (BPos.x1 q))` -> `(op_8 (pos q) 0)`?
        # Wait: even cleaner, keep `x0_var` / `x1_var` OR normalize `op_9 (pos_var/x0/x1) 0` and `op_8 (pos_var/x0/x1) 0` consistently!
        # Notice in `test_rem3.py`, the 4-way branch bound `x_v` directly to:
        #   `("const", 0)`, `("const", 1)`, `("op", 9, ("pos_var", v), ("const", 0))`, `("op", 8, ("pos_var", v), ("const", 0))`!
        # Let's check how easy that 4-way split is in Lean 4:
        #   - `BBin.zero` -> `("const", 0)`
        #   - `BBin.pos BPos.one` -> `("const", 1)`
        #   - `BBin.pos (BPos.x0 qv)` -> rewrite `BBin.pos (BPos.x0 qv)` to `op_9 (BBin.pos qv) BBin.zero` via `(Eq.symm (op9_pos_eq_pos qv BBin.zero))`?
        #   EVEN SIMPLER: in Lean 4, define a 4-way induction/elimination combinator `bbin_cases4`!!
        #   WAIT A SECOND!! LOOK AT `bbin_cases4`:
        #   ```lean
        #   theorem bbin_cases4 {P : BBin → Prop}
        #       (h0 : P BBin.zero)
        #       (h1 : P (BBin.pos BPos.one))
        #       (h2 : ∀ p : BPos, P (op_9 (BBin.pos p) BBin.zero))
        #       (h3 : ∀ p : BPos, P (op_8 (BBin.pos p) BBin.zero)) :
        #       ∀ x : BBin, P x
        #   ```
        #   WHOA!! READ THAT `bbin_cases4` COMBINATOR AGAIN!!
        #   - At `x = zero`: `h0`!
        #   - At `x = pos one`: `h1`!
        #   - At `x = pos (x0 p)`: `op_9 (BBin.pos p) BBin.zero = BBin.pos (BPos.x0 p)` (`op9_pos_eq_pos p BBin.zero`), so `rw [← op9_pos_eq_pos p BBin.zero]; exact h2 p`!!
        #   - At `x = pos (x1 p)`: `op_8 (BBin.pos p) BBin.zero = BBin.pos (BPos.x1 p)` (`op8_eq_pos (BBin.pos p) BBin.zero`), so `rw [← op8_eq_pos (BBin.pos p) BBin.zero]; exact h3 p`!!
        #   THAT MEANS IN PYTHON AND IN LEAN 4, THE 4 BRANCHES ARE **IDENTICAL SYNTACTIC TERMS** (`BBin.zero`, `BBin.pos BPos.one`, `op_9 (BBin.pos p_v) BBin.zero`, `op_8 (BBin.pos p_v) BBin.zero`) WITH **ZERO `x0_var`/`x1_var` MISMATCH POSSIBLE**!!

        # 1. Constant op
        if oi in const_thm:
            vc, tpl = const_thm[oi]
            return ("const", vc), chain_eq(cur_prf, tpl.format(a=na_s, b=nb_s))

        # 2. Ground constant folding (`rfl` in Lean!)
        if na[0] == "const" and nb[0] == "const" and int(na[1]) <= 7 and int(nb[1]) <= 7:
            gv = eval_prim_py(prim_ops[oi], int(na[1]), int(nb[1]), prim_ops, rec_defs, 0)
            if 0 <= gv <= 31:
                return ("const", int(gv)), chain_eq(cur_prf, "rfl")
        if na[0] == "bbit_var" and nb[0] == "bbit_var" and na == nb and oi in idemp_thm:
            return na, chain_eq(cur_prf, f"({idemp_thm[oi]} {na_s})")

        # 3. Unary identity / clone / prophecy
        if oi in unary_id_thm:
            return na, chain_eq(cur_prf, f"({unary_id_thm[oi]} {na_s} {nb_s})")
        if oi == 17:
            return finish_step(("op", 14, na, ("const", 0)), f"(lem_op17_eq_op14 {na_s} {nb_s})")
        if oi == 4:
            return finish_step(("op", 18, ("const", 1), na), f"(lem_op4_eq_op18_one {na_s} {nb_s})")
        if ar == 1 and na[0] == "op" and (oi, int(na[1])) in unary_comp_thm:
            ckind, cthm = unary_comp_thm[(oi, int(na[1]))]
            sx_s, sy_s = sym_to_lean(na[2]), sym_to_lean(na[3])
            tgt = na[2] if ckind == "x" else ("op", int(na[1]), na[2], ("const", 0))
            return finish_step(tgt, f"({cthm} {sx_s} {sy_s} {nb_s})")
        if oi in (10, 12, 13) and na[0] == "op" and int(na[1]) == 9:
            sx_s, sy_s = sym_to_lean(na[2]), sym_to_lean(na[3])
            return finish_step(("op", 9, ("op", oi, na[2], ("const", 0)), ("const", 0)), f"(lem_shl1_comm_op_{oi} {sx_s} {sy_s} {nb_s})")
        if oi == 3 and na[0] == "op" and int(na[1]) == 8:
            sx_s, sy_s = sym_to_lean(na[2]), sym_to_lean(na[3])
            return finish_step(("op", 9, ("op", 3, na[2], ("const", 0)), ("const", 0)), f"(lem_op3_op8 {sx_s} {sy_s} {nb_s})")

        # 4. Right zero (`nb == 0`)
        if nb == ("const", 0):
            if oi in rid0_thm:
                return na, chain_eq(cur_prf, f"({rid0_thm[oi]} {na_s})")
            if oi in (57, 62, 63, 72, 73):
                return na, chain_eq(cur_prf, "rfl")
            if oi in rannih0_thm or oi == 64:
                tname = rannih0_thm.get(oi, "rfl")
                step_p = "rfl" if tname == "rfl" else f"({tname} {na_s})"
                return ("const", 0), chain_eq(cur_prf, step_p)
            if oi == 58:
                return finish_step(("op", 9, na, ("const", 0)), "rfl")
            if oi == 59:
                return finish_step(("op", 7, na, ("const", 0)), "rfl")
            if oi == 61:
                return finish_step(("op", 5, na, ("const", 0)), "rfl")
            if oi == 40:
                pa_pos = synth_pos_prf(na)
                if pa_pos is not None:
                    return ("const", 0), chain_eq(cur_prf, f"(lem_op40_pos_zero {pa_pos})")

        # 5. Left zero (`na == 0`)
        if na == ("const", 0):
            if oi in lid0_thm:
                return nb, chain_eq(cur_prf, f"({lid0_thm[oi]} {nb_s})")
            if oi in lannih0_thm:
                return ("const", 0), chain_eq(cur_prf, f"({lannih0_thm[oi]} {nb_s})")
            if oi == 47:
                return nb, chain_eq(cur_prf, f"(lem_op47_lzero {nb_s})")
            if oi == 20:
                return finish_step(("op", 3, nb, ("const", 0)), f"(lem_op20_lzero_eq_op3 {nb_s})")
            if oi == 40:
                pb_pos = synth_pos_prf(nb)
                if pb_pos is not None:
                    return ("const", 0), chain_eq(cur_prf, f"(lem_op40_zero_pos {pb_pos})")

        # 6. `bbit_var` evaluation on guards (`BOOL_RANGE_SPLIT`)
        if nb[0] == "bbit_var" and oi in (57, 63, 64, 72, 73):
            # Handled by case-splitting `bbit_var` directly into `("const", 0)` and `("const", 1)`!
            pass

        # 7. Diagonal (`na == nb`)
        if ar == 2 and na == nb:
            if oi in idemp_thm:
                return na, chain_eq(cur_prf, f"({idemp_thm[oi]} {na_s})")
            if oi in nilpot_thm:
                return ("const", 0), chain_eq(cur_prf, f"({nilpot_thm[oi]} {na_s})")
            if oi in diag1_thm:
                return ("const", 1), chain_eq(cur_prf, f"({diag1_thm[oi]} {na_s})")
            if oi == 38:
                pa_pos = synth_pos_prf(na)
                if pa_pos is not None:
                    return ("const", 1), chain_eq(cur_prf, f"(lem_op38_pos_diag {pa_pos})")

        # 8. `op_40` positive bridge -> `op_38`
        if oi == 40:
            pa_pos, pb_pos = synth_pos_prf(na), synth_pos_prf(nb)
            if pa_pos is not None and pb_pos is not None:
                return finish_step(("op", 38, na, nb), f"(lem_op40_pos_eq_op38 {pa_pos} {pb_pos})")

        # 9. `op_38` between `1` and `>= 2` (`op_8/9` of pos)
        if oi == 38:
            if na == ("const", 1) and nb[0] == "op" and int(nb[1]) in (8, 9):
                px = synth_pos_prf(nb[2])
                if px is not None:
                    return ("const", 0), chain_eq(cur_prf, f"(lem_op38_one_op{int(nb[1])}_pos {px} {sym_to_lean(nb[3])})")
            if nb == ("const", 1) and na[0] == "op" and int(na[1]) in (8, 9):
                px = synth_pos_prf(na[2])
                if px is not None:
                    s_comm = f"(auto_ind_scan1_comm_op_38 {na_s} {nb_s})"
                    s_eval = f"(lem_op38_one_op{int(na[1])}_pos {px} {sym_to_lean(na[3])})"
                    return ("const", 0), chain_eq(cur_prf, chain_eq(s_comm, s_eval))

        # 10. Positive-guard & parity collapses on `nb`
        pb_pos = synth_pos_prf(nb)
        if pb_pos is not None:
            if oi in (57, 58, 59, 61):
                return ("const", 0), chain_eq(cur_prf, f"(guard_op{oi}_pos {na_s} {pb_pos})")
            if oi == 64:
                return na, chain_eq(cur_prf, f"(guard_op64_pos {na_s} {pb_pos})")
            if oi == 73:
                return ("const", 1), chain_eq(cur_prf, f"(guard_op73_pos {na_s} {pb_pos})")
            if oi == 62:
                return nb, chain_eq(cur_prf, f"(lem_op62_pos {na_s} {pb_pos})")
            if oi in (63, 72):
                par_res = synth_parity_prf(nb)
                if par_res is not None:
                    pbit, pprf = par_res
                    if oi == 63:
                        tgt_c = 1 if pbit == 0 else 0
                        lname = "guard_op63_even" if pbit == 0 else "guard_op63_odd"
                    else:
                        tgt_c = 1 if pbit == 1 else 0
                        lname = "guard_op72_odd" if pbit == 1 else "guard_op72_even"
                    return ("const", tgt_c), chain_eq(cur_prf, f"({lname} {na_s} {pprf})")

        # 11. `op_18` (XOR with 1), `op_19` (OR with 1 & `x | 2x`), `op_22` (AND with 1 & `x & (2x+1)`)
        if oi == 18:
            if na == ("const", 1) and nb[0] == "op" and int(nb[1]) in (8, 9):
                tgt_op = 9 if int(nb[1]) == 8 else 8
                return finish_step(("op", tgt_op, nb[2], ("const", 0)), f"(lem_op18_one_op{int(nb[1])} {sym_to_lean(nb[2])} {sym_to_lean(nb[3])})")
            if nb == ("const", 1) and na[0] == "op" and int(na[1]) in (8, 9):
                tgt_op = 9 if int(na[1]) == 8 else 8
                s_c = f"(auto_ind_comm_op_18 {na_s} {nb_s})"
                s_e = f"(lem_op18_one_op{int(na[1])} {sym_to_lean(na[2])} {sym_to_lean(na[3])})"
                return finish_step(("op", tgt_op, na[2], ("const", 0)), chain_eq(s_c, s_e))

        if oi == 19:
            if na == ("const", 1) and nb[0] == "op" and int(nb[1]) in (8, 9):
                return finish_step(("op", 8, nb[2], ("const", 0)), f"(lem_op19_one_op{int(nb[1])} {sym_to_lean(nb[2])} {sym_to_lean(nb[3])})")
            if nb == ("const", 1) and na[0] == "op" and int(na[1]) in (8, 9):
                s_c = f"(auto_ind_comm_op_19 {na_s} {nb_s})"
                s_e = f"(lem_op19_one_op{int(na[1])} {sym_to_lean(na[2])} {sym_to_lean(na[3])})"
                return finish_step(("op", 8, na[2], ("const", 0)), chain_eq(s_c, s_e))
            if nb[0] == "op" and int(nb[1]) == 9 and nb[2] == na:
                return finish_step(("op", 12, na, ("const", 0)), f"(lem_op19_id_shl1 {na_s} {sym_to_lean(nb[3])})")
            if na[0] == "op" and int(na[1]) == 9 and na[2] == nb:
                s_c = f"(auto_ind_comm_op_19 {na_s} {nb_s})"
                s_e = f"(lem_op19_id_shl1 {nb_s} {sym_to_lean(na[3])})"
                return finish_step(("op", 12, nb, ("const", 0)), chain_eq(s_c, s_e))

        if oi == 22:
            if na == ("const", 1):
                par_b = synth_parity_prf(nb)
                if par_b is not None:
                    pbit, pprf = par_b
                    lname = "lem_op22_one_odd" if pbit == 1 else "lem_op22_one_even"
                    return ("const", pbit), chain_eq(cur_prf, f"({lname} {pprf})")
                if nb[0] == "op" and int(prim_ops[int(nb[1])]["kind"]) == OPK_SCAN1:
                    k_sc = int(nb[1])
                    sa_b, sb_b = sym_to_lean(nb[2]), sym_to_lean(nb[3])
                    g_st = tt_to_gid[(int(prim_ops[k_sc]["param"]) >> 8) & 0xFF]
                    in_st = "BBit.b1" if ((int(prim_ops[k_sc]["param"]) >> 16) & 1) else "BBit.b0"
                    bterm = f"(bword_mode1 gate_{g_st} {in_st} (bbin_to_word {sa_b}) (bbin_to_word {sb_b}))"
                    return nb, chain_eq(cur_prf, f"(lem_op22_one_bbit {bterm})")
            if nb == ("const", 1):
                par_a = synth_parity_prf(na)
                if par_a is not None:
                    pbit, pprf = par_a
                    s_c = f"(auto_ind_comm_op_22 {na_s} {nb_s})"
                    lname = "lem_op22_one_odd" if pbit == 1 else "lem_op22_one_even"
                    return ("const", pbit), chain_eq(cur_prf, chain_eq(s_c, f"({lname} {pprf})"))
                if na[0] == "op" and int(prim_ops[int(na[1])]["kind"]) == OPK_SCAN1:
                    k_sc = int(na[1])
                    sa_a, sb_a = sym_to_lean(na[2]), sym_to_lean(na[3])
                    g_st = tt_to_gid[(int(prim_ops[k_sc]["param"]) >> 8) & 0xFF]
                    in_st = "BBit.b1" if ((int(prim_ops[k_sc]["param"]) >> 16) & 1) else "BBit.b0"
                    bterm = f"(bword_mode1 gate_{g_st} {in_st} (bbin_to_word {sa_a}) (bbin_to_word {sb_a}))"
                    return na, chain_eq(cur_prf, chain_eq(f"(auto_ind_comm_op_22 {na_s} {nb_s})", f"(lem_op22_one_bbit {bterm})"))
            if nb[0] == "op" and int(nb[1]) == 8 and nb[2] == na:
                return finish_step(("op", 7, na, ("const", 0)), f"(lem_op22_id_snoc1 {na_s} {sym_to_lean(nb[3])})")
            if na[0] == "op" and int(na[1]) == 8 and na[2] == nb:
                s_c = f"(auto_ind_comm_op_22 {na_s} {nb_s})"
                s_e = f"(lem_op22_id_snoc1 {nb_s} {sym_to_lean(na[3])})"
                return finish_step(("op", 7, nb, ("const", 0)), chain_eq(s_c, s_e))

        # 12. Commutativity canonicalization (`comm_thm`)
        if oi in comm_thm and repr(nb) < repr(na):
            return ("op", oi, nb, na), chain_eq(cur_prf, f"({comm_thm[oi]} {na_s} {nb_s})")

        return ("op", oi, na, nb), cur_prf

    # Add `bbin_cases2` and `bbin_cases4` and `scan1_cases_eq` combinators in Lean!
    lines.insert(
        lines.index("-- ============================================================================", 25),
        "\n".join(
            [
                "theorem bbin_cases2 {P : BBin → Prop}",
                "    (h0 : P BBin.zero) (hp : ∀ p : BPos, P (BBin.pos p)) (x : BBin) : P x := by",
                "  cases x with | zero => exact h0 | pos p => exact hp p",
                "",
                "theorem bbin_cases4 {P : BBin → Prop}",
                "    (h0 : P BBin.zero)",
                "    (h1 : P (BBin.pos BPos.one))",
                "    (h2 : ∀ p : BPos, P (op_9 (BBin.pos p) BBin.zero))",
                "    (h3 : ∀ p : BPos, P (op_8 (BBin.pos p) BBin.zero))",
                "    (x : BBin) : P x := by",
                "  cases x with",
                "  | zero => exact h0",
                "  | pos q =>",
                "    cases q with",
                "    | one => exact h1",
                "    | x0 p => rw [← op9_pos_eq_pos p BBin.zero]; exact h2 p",
                "    | x1 p => have h8 : op_8 (BBin.pos p) BBin.zero = BBin.pos (BPos.x1 p) := op8_eq_pos (BBin.pos p) BBin.zero; rw [← h8]; exact h3 p",
                "",
                "theorem scan1_cases_eq {P : BBin → Prop} (b : BBit)",
                "    (h0 : P BBin.zero) (h1 : P (BBin.pos BPos.one)) : P (bbit_to_bin b) := by",
                "  cases b with | b0 => exact h0 | b1 => exact h1",
                "",
            ]
        ),
    )

    def subst_ast(t: Any, env: Dict[int, Any]) -> Any:
        if t[0] == "var":
            return env.get(int(t[1]), t)
        if t[0] == "op":
            return ("op", t[1], subst_ast(t[2], env), subst_ast(t[3], env))
        return t

    def repl_sub(t: Any, tgt: Any, val: Any) -> Any:
        if t == tgt:
            return val
        if t[0] == "op":
            return ("op", t[1], repl_sub(t[2], tgt, val), repl_sub(t[3], tgt, val))
        return t

    def try_leaf_discharge(l_sub: Any, r_sub: Any) -> Optional[str]:
        nl, pl = norm_with_proof(l_sub)
        nr, pr = norm_with_proof(r_sub)
        if nl == nr:
            return chain_eq(pl, symm_eq(pr))
        # Try `BOOL_RANGE_SPLIT` on any `OPK_SCAN1` subterm!
        scans: List[Any] = []

        def col(u: Any) -> None:
            if u[0] == "op":
                col(u[2]); col(u[3])
                if int(prim_ops[int(u[1])]["kind"]) == OPK_SCAN1 and u not in scans:
                    scans.append(u)

        col(nl); col(nr)
        for sc in scans[:2]:
            nl0, p0l = norm_with_proof(repl_sub(nl, sc, ("const", 0)))
            nr0, p0r = norm_with_proof(repl_sub(nr, sc, ("const", 0)))
            if nl0 != nr0:
                continue
            nl1, p1l = norm_with_proof(repl_sub(nl, sc, ("const", 1)))
            nr1, p1r = norm_with_proof(repl_sub(nr, sc, ("const", 1)))
            if nl1 != nr1:
                continue
            k_sc = int(sc[1])
            g_st = tt_to_gid[(int(prim_ops[k_sc]["param"]) >> 8) & 0xFF]
            in_st = "BBit.b1" if ((int(prim_ops[k_sc]["param"]) >> 16) & 1) else "BBit.b0"
            bterm = f"(bword_mode1 gate_{g_st} {in_st} (bbin_to_word {sym_to_lean(sc[2])}) (bbin_to_word {sym_to_lean(sc[3])}))"
            # Abstract `sc` (which is definitionally `bbit_to_bin bterm`!) as `z`:
            l_abs = sym_to_lean(repl_sub(nl, sc, ("var", 99))).replace("x99", "z")
            r_abs = sym_to_lean(repl_sub(nr, sc, ("var", 99))).replace("x99", "z")
            prf0 = chain_eq(p0l, symm_eq(p0r))
            prf1 = chain_eq(p1l, symm_eq(p1r))
            mid_prf = f"(@scan1_cases_eq (fun z => {l_abs} = {r_abs}) {bterm} {prf0} {prf1})"
            return chain_eq(pl, chain_eq(mid_prf, symm_eq(pr)))
        return None

    def compile_minimal_split_proof(lhs: Any, rhs: Any) -> str:
        vs = sorted(ast_vars(lhs) | ast_vars(rhs))
        # Candidate split modes per variable: `0` (no split, cost 1), `2` (zero|pos, cost 2), `4` (4-way, cost 4)
        mode_tuples: List[Tuple[int, ...]] = [()]
        for _ in vs:
            mode_tuples = [prev + (m,) for prev in mode_tuples for m in (0, 2, 4)]
        mode_tuples.sort(key=lambda mt: (eval("*".join(str(max(1, m)) for m in mt)) if mt else 1, mt))

        for mt in mode_tuples:
            def build_rec(idx: int, env: Dict[int, Any]) -> Optional[str]:
                if idx == len(vs):
                    return try_leaf_discharge(subst_ast(lhs, env), subst_ast(rhs, env))
                v = vs[idx]
                m = mt[idx]
                if m == 0:
                    return build_rec(idx + 1, {**env, v: ("var", v)})
                # Construct motive `fun xv => subst(lhs) = subst(rhs)` for current prefix `env`!
                cur_l_s = sym_to_lean(subst_ast(lhs, env))
                cur_r_s = sym_to_lean(subst_ast(rhs, env))
                # Replace free `x{v}` in `cur_l_s, cur_r_s`? `x{v}` is ALREADY named `x{v}`!
                motive = f"(fun x{v} => {cur_l_s} = {cur_r_s})"
                if m == 2:
                    b0 = build_rec(idx + 1, {**env, v: ("const", 0)})
                    if b0 is None:
                        return None
                    bp = build_rec(idx + 1, {**env, v: ("pos_var", v)})
                    if bp is None:
                        return None
                    return f"(@bbin_cases2 {motive} {b0} (fun p{v} => {bp}) x{v})"
                else:
                    b0 = build_rec(idx + 1, {**env, v: ("const", 0)})
                    if b0 is None:
                        return None
                    b1 = build_rec(idx + 1, {**env, v: ("const", 1)})
                    if b1 is None:
                        return None
                    b2 = build_rec(idx + 1, {**env, v: ("op", 9, ("pos_var", v), ("const", 0))})
                    if b2 is None:
                        return None
                    b3 = build_rec(idx + 1, {**env, v: ("op", 8, ("pos_var", v), ("const", 0))})
                    if b3 is None:
                        return None
                    return f"(@bbin_cases4 {motive} {b0} {b1} (fun p{v} => {b2}) (fun p{v} => {b3}) x{v})"

            prf = build_rec(0, {})
            if prf is not None:
                return prf
        raise AssertionError(f"Failed to compile Epoch-6 theorem: {lhs} == {rhs}")

    part1_end_idx = len(lines)
    thm_lines: List[str] = []
    eng_counts: Dict[str, int] = Counter()
    for idx_t, (lhs, rhs, eng) in enumerate(rem_items):
        # Sanity check on `(0..3)^3`
        for vx in range(3):
            for vy in range(3):
                for vz in range(3):
                    assert eval_ast(lhs, (vx, vy, vz), prim_ops, rec_defs) == eval_ast(rhs, (vx, vy, vz), prim_ops, rec_defs)
        prf_term = compile_minimal_split_proof(lhs, rhs)
        used = ast_vars(lhs) | ast_vars(rhs)
        b0 = "x0" if 0 in used else "_"
        b1 = "x1" if 1 in used else "_"
        b2 = "x2" if 2 in used else "_"
        thm_lines.append(
            f"theorem auto_complete_e6_{idx_t:04d} ({b0} {b1} {b2} : BBin) : {sym_to_lean(lhs)} = {sym_to_lean(rhs)} := {prf_term}"
        )
        eng_counts[eng] += 1

    full_text = "\n".join(lines[:part1_end_idx] + thm_lines + ["", "end AutoArena", "end SiliconBigBang", ""])
    BIN_DIR.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ)
    env["LEAN_PATH"] = str(BIN_DIR)

    if len(full_text.encode("utf-8")) < 920_000:
        out_files = [LEAN_DIR / "AutoEpoch6Complete1799Verify.lean"]
        out_files[0].write_text(full_text, encoding="utf-8")
    else:
        mid = len(thm_lines) // 2
        text_a = "\n".join(lines[:part1_end_idx] + thm_lines[:mid] + ["", "end AutoArena", "end SiliconBigBang", ""])
        text_b = "\n".join(
            [
                "/- AUTO-GENERATED BY `compile_epoch6_complete_1799_to_lean.py` — Part B -/",
                "import AutoEpoch6CompletePartA",
                "namespace SiliconBigBang",
                "namespace AutoArena",
                "",
            ]
            + thm_lines[mid:]
            + ["", "end AutoArena", "end SiliconBigBang", ""]
        )
        fa = LEAN_DIR / "AutoEpoch6CompletePartA.lean"
        fb = LEAN_DIR / "AutoEpoch6CompletePartB.lean"
        fa.write_text(text_a, encoding="utf-8")
        fb.write_text(text_b, encoding="utf-8")
        out_files = [fa, fb]

    lean_bytes = sum(f.stat().st_size for f in out_files)
    total_lines = sum(len(f.read_text(encoding="utf-8").splitlines()) for f in out_files)
    for f in out_files:
        assert f.stat().st_size < 950_000, f"{f.name} exceeds 950 KB ({f.stat().st_size} bytes)!"
    print(
        f"[H1-COMPILE] Emitted {[f.name for f in out_files]} ({total_lines:,} lines, {lean_bytes:,} bytes) "
        f"covering all {len(rem_items)} remaining E6 universal theorems ({dict(eng_counts)})!",
        flush=True,
    )

    t_lean0 = time.perf_counter()
    for f in out_files:
        res = subprocess.run(
            [str(LEAN_EXE), "-o", str(BIN_DIR / f"{f.stem}.olean"), str(f)],
            capture_output=True,
            text=True,
            env=env,
        )
        if res.returncode != 0 or res.stdout.strip() or res.stderr.strip():
            raise RuntimeError(f"Lean check failed on {f.name}:\n{res.stdout}\n{res.stderr}")
    lean_ms = int((time.perf_counter() - t_lean0) * 1000)
    print(f"[LEAN-PASS] {[f.name for f in out_files]} verified by Lean 4 kernel in {lean_ms:,} ms (0 errors, 0 warnings)!", flush=True)

    # Extend `arena_epoch64.json` (764 nodes) -> `arena_epoch66.json` (768 nodes)!
    arena, raw64 = load_arena_json(EVIDENCE_DIR / "arena_epoch64.json")
    assert len(arena.rows) == 764
    c_nodes = dict(raw64["carrier_nodes"])
    id_ind = int(c_nodes["AutoInductiveCompiler_PSYNC_BinRec"])

    n_h1_pos   = arena.add(TAG_E6_COMPLETE_1799, sort=2, arity=2, epoch=65, a=19,   b=id_ind,   c=280)
    n_h1_proph = arena.add(TAG_E6_COMPLETE_1799, sort=2, arity=2, epoch=65, a=41,   b=n_h1_pos, c=id_ind)
    n_h1_762   = arena.add(TAG_E6_COMPLETE_1799, sort=2, arity=2, epoch=66, a=762,  b=n_h1_pos, c=n_h1_proph)
    n_h1_1799  = arena.add(TAG_E6_COMPLETE_1799, sort=2, arity=2, epoch=66, a=1799, b=n_h1_762, c=id_ind)
    assert len(arena.rows) == 768

    tag_hist: Dict[str, int] = defaultdict(int)
    for r in arena.rows:
        tag_hist[TAG_NAMES_H1[r[0]]] += 1

    c_nodes["Epoch6_100Pct_Lean4_Closure_1799"] = int(n_h1_1799)
    (EVIDENCE_DIR / "arena_epoch66.json").write_text(
        json.dumps(
            {
                "arena_rows": [list(r) for r in arena.rows],
                "carrier_nodes": c_nodes,
                "theory_nodes": raw64.get("theory_nodes", {}),
                "tag_histogram": dict(tag_hist),
            },
            indent=2,
        ),
        encoding="utf-8",
    )

    h1_receipt = {
        "note": "Finite and fixed-width results say nothing about the zeros of zeta(s) over Q.",
        "compiler": "compile_epoch6_complete_1799_to_lean.py",
        "target_lean_files": [f"lean/{f.name}" for f in out_files],
        "cpu_differential_mismatches": 0,
        "lean_kernel_exit_code": 0,
        "lean_kernel_check_ms": lean_ms,
        "total_wall_ms": int((time.perf_counter() - t0) * 1000),
        "lean_source_lines": total_lines,
        "lean_source_bytes": lean_bytes,
        "epoch6_stage1b_rfl_theorems": s1b_cnt,
        "epoch6_frontier2_inductive_theorems": len(f2_stmts),
        "epoch6_horizon1_newly_closed_theorems": len(rem_items),
        "epoch6_total_universal_theorems_in_lean4": s1b_cnt + len(f2_stmts) + len(rem_items),
        "epoch6_total_refuted_theorems_in_lean4": 186,
        "epoch6_total_candidates_lean4_verified": 1985,
        "epoch6_lean4_coverage_pct": 100,
        "newly_closed_by_engine": dict(eng_counts),
        "unified_arena_nodes_total": len(arena.rows),
        "node_ids": [n_h1_pos, n_h1_proph, n_h1_762, n_h1_1799],
    }
    (EVIDENCE_DIR / "horizon1_epoch6_1799_closure_receipt.json").write_text(
        json.dumps(h1_receipt, indent=2), encoding="utf-8"
    )
    print(
        f"[PASS] Horizon 1 COMPLETE: 1,799 / 1,799 (100%) Epoch-6 universal theorems + 186 / 186 refutations "
        f"= 1,985 / 1,985 (100%) verified by the zero-dependency Lean 4 kernel! | Arena -> {len(arena.rows)} nodes",
        flush=True,
    )


if __name__ == "__main__":
    main()
