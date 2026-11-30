r"""Pure-Silicon Mathematical "Big Bang" — Apex 4 (Epochs 85..88) Orchestrator
(`run_apex4_learned_generator_and_prover.py`:
  4A: On-GPU Pure-Integer `Q16` (`sum == 65,536`) Cross-Entropy Learned `64D` Weil
      Extremizer Generator across `32` Generations x `4,096` Rollouts (`131,072`
      Trajectories) on Polar `zeta(s)` & Pole-Free `L(s, chi_4)`, Judged at Every
      Step by the Exact `S512` (`2^-192`) Certified Interval Evaluator!
  4B: Pure-Integer `Q16` Production-Bigram AST Generator Trained on the `1,799`
      Epoch-6 Theorems vs Unlearned Uniform Baseline (`16,384` Multi-Depth ASTs x
      `256` GPU Probes = `4,194,304` Evaluations), Discovering & Auto-Proving New
      Depth-4 & Depth-5 Universal Theorems Judged Directly by `lean.exe`!).

Executes on the AMD Radeon RX 7900 XTX (`gfx1100`), verifies `0` mismatches against
`apex4_cpu.exe` AND Python exact `S512` replay, compiles `lean/Apex4LearnedDepth5TheoremsVerify.lean`
and verifies `0` errors / `0` warnings via `lean.exe`, extends `arena_epoch84.json`
(`794` nodes) -> `arena_epoch88.json` (`798` nodes), and emits
`evidence/apex4_learned_generator_receipt.json` (`0` floats anywhere).

Mandatory Scope & Paper-Inputs Note (`AGENTS.md`):
  - Paper inputs on record: Weil (1952, Medd. Lunds Univ. Mat. Sem., 252-265).
  - Finite-width / bounded-prime-power Weil or Dirichlet positivity certificates say
    NOTHING about the zeros of `zeta(s)` or `L(s, chi)` over `Q`; every learned proposal
    is untrusted until certified by the exact `S512` checker or the Lean 4 proof kernel.
"""

from __future__ import annotations

import ctypes
import json
import os
import re
import subprocess
import tempfile
import time
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any, Dict, List, Optional, Set, Tuple

import numpy as np

from compile_arena_to_lean import (
    BIN_DIR,
    LEAN_DIR,
    LEAN_EXE,
    OPK_BINREC,
    OPK_SCAN0,
    OPK_SCAN1,
    ast_vars,
    eval_gate_tt8,
)
from compile_epoch6_complete_1799_to_lean import sym_to_lean, to_tup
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
from gpu_driver import BIN_REC_DEF_DTYPE, PRIM_OP_DTYPE, GpuSlotLease, HipRuntimeBB
from prove_epoch6_lemmas import eval_ast
from run_apex3_f2x_carry_dictionary_twin import TAG_NAMES_A3
from run_big_bang import EVIDENCE_DIR, eval_prim_py
from run_horizon3_s512_dirichlet_weil64 import (
    S512_DTYPE,
    build_12_s512_weil_dirichlet_matrices,
    s512_words_to_int,
)
from run_wave13_grobner_tropical import load_arena_json

A4_HSACO   = Path(r"E:\silicon-big-bang-20261118\bin\apex4_learned_integer_generator.hsaco")
A4_CPU_EXE = Path(r"E:\silicon-big-bang-20261118\bin\apex4_cpu.exe")

TAG_LEARNED_WEIL_GEN  = 83
TAG_LEARNED_THM_SYNTH = 84

TAG_NAMES_A4 = dict(TAG_NAMES_A3)
TAG_NAMES_A4.update(
    {
        TAG_LEARNED_WEIL_GEN: "LEARNED_WEIL_GEN",
        TAG_LEARNED_THM_SYNTH: "LEARNED_THM_SYNTH",
    }
)

A4_DIM       = 64
A4_ACTIONS   = 9
A4_HALF_POP  = 2048
A4_POP       = 4096
A4_GENS      = 32
A4_MAX_INSNS = 16
A4_N_TREES   = 16384
A4_N_PROBES  = 256

A4_ROLLOUT_DTYPE = np.dtype(
    [
        ("q_lo", "<u8", (8,)),
        ("norm_sq", "<u4"),
        ("certified_pos", "<u4"),
        ("c", "i1", (A4_DIM,)),
        ("pad", "<u4", (6,)),
    ],
    align=True,
)
assert A4_ROLLOUT_DTYPE.itemsize == 160

AST_INSN_DTYPE = np.dtype(
    [("kind", "u1"), ("op", "u1"), ("l", "u1"), ("r", "u1")],
    align=True,
)
assert AST_INSN_DTYPE.itemsize == 4

FLAT_AST16_DTYPE = np.dtype(
    [
        ("n_insns", "u1"),
        ("tree_depth", "u1"),
        ("is_learned", "u1"),
        ("pad0", "u1"),
        ("pad1", "<u4"),
        ("insns", AST_INSN_DTYPE, (A4_MAX_INSNS,)),
    ],
    align=True,
)
assert FLAT_AST16_DTYPE.itemsize == 72

A4_TREE_SIG_DTYPE = np.dtype(
    [
        ("sig_lo", "<u8"),
        ("sig_hi", "<u8"),
        ("ovf_cnt", "<u4"),
        ("is_const", "<u4"),
        ("first_val", "<u8"),
    ],
    align=True,
)
assert A4_TREE_SIG_DTYPE.itemsize == 32


class ParamsA4Rollout(ctypes.Structure):
    _fields_ = [
        ("policy_q16", ctypes.c_void_p),
        ("zeta_lags_lo", ctypes.c_void_p),
        ("zeta_lags_hi", ctypes.c_void_p),
        ("chi4_lags_lo", ctypes.c_void_p),
        ("chi4_lags_hi", ctypes.c_void_p),
        ("rollouts", ctypes.c_void_p),
        ("gen_idx", ctypes.c_uint32),
        ("pad", ctypes.c_uint32),
    ]


class ParamsA4Update(ctypes.Structure):
    _fields_ = [
        ("policy_q16", ctypes.c_void_p),
        ("rollouts", ctypes.c_void_p),
        ("gen_best_out", ctypes.c_void_p),
        ("all_pos_accum", ctypes.c_void_p),
        ("gen_idx", ctypes.c_uint32),
        ("pad", ctypes.c_uint32),
    ]


class ParamsA4Trees(ctypes.Structure):
    _fields_ = [
        ("trees", ctypes.c_void_p),
        ("ops", ctypes.c_void_p),
        ("recs", ctypes.c_void_p),
        ("px", ctypes.c_void_p),
        ("py", ctypes.c_void_p),
        ("pz", ctypes.c_void_p),
        ("out", ctypes.c_void_p),
    ]


# =============================================================================
# Pure-Integer `Q16` Production-Bigram Model & Multi-Depth AST Sampler
# =============================================================================
def ast_depth(t: Any) -> int:
    if t[0] != "op":
        return 0
    return 1 + max(ast_depth(t[2]), ast_depth(t[3]))


def ast_node_count(t: Any) -> int:
    if t[0] != "op":
        return 1
    return 1 + ast_node_count(t[2]) + ast_node_count(t[3])


def splitmix64_py(state: int) -> Tuple[int, int]:
    state = (state + 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
    z = state
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & 0xFFFFFFFFFFFFFFFF
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & 0xFFFFFFFFFFFFFFFF
    return state, (z ^ (z >> 31)) & 0xFFFFFFFFFFFFFFFF


def normalize_counts_to_q16(counts: List[int], floor_w: int = 8) -> List[int]:
    n = len(counts)
    tot = sum(counts)
    if tot == 0:
        base = 65536 // n
        rem = 65536 - base * n
        return [base + (1 if i < rem else 0) for i in range(n)]
    raw = [max(floor_w, (c * 65536) // tot) for c in counts]
    s = sum(raw)
    best_i = max(range(n), key=lambda i: (counts[i], -i))
    if s <= 65536:
        raw[best_i] += 65536 - s
    else:
        excess = s - 65536
        # Trim largest slots while keeping `>= floor_w`
        order = sorted(range(n), key=lambda i: raw[i], reverse=True)
        for idx in order:
            take = min(excess, raw[idx] - floor_w)
            raw[idx] -= take
            excess -= take
            if excess == 0:
                break
    assert sum(raw) == 65536
    return raw


SIB_NONE = -3  # slot-0 children and roots carry no sibling context


def sib_code(node: Any) -> int:
    """Sibling-context token of an already-sampled left child: operator index (>= 0) or a leaf class."""
    if node[0] == "op":
        return int(node[1])
    if node[0] == "const":
        return -10 - int(node[1])
    return -12 - int(node[1])  # var 0/1/2 -> -12/-13/-14


def semantic_vector_27(t: Any, prim_ops: List[Dict[str, Any]], rec_defs: List[Dict[str, Any]]) -> Tuple[int, ...]:
    return tuple(
        int(eval_ast(t, (a, b, c), prim_ops, rec_defs))
        for a in range(4) for b in range(4) for c in range(4)
    )


def build_training_corpus(
    e6_proved_raw: List[Dict[str, Any]],
    prim_ops: List[Dict[str, Any]],
    rec_defs: List[Dict[str, Any]],
    bootstrap_pairs: List[Tuple[Any, Any]],
) -> Tuple[List[Tuple[Any, int]], Dict[str, int]]:
    """Weighted integer training corpus of equational-law sides.

    Epoch-6 theorems whose common value over the `64`-point grid `{0..3}^3` takes `>= 2` distinct
    values (the non-constant algebraic laws: identities / absorption / idempotence / commutation /
    parity- and positivity-guard collapses onto composite operators) are weighted `16`; constant-valued
    theorems keep weight `1` only for back-off mass. Bootstrap pairs (strict non-constant identities
    discovered and Lean-proved in a held-out round) are weighted `48` on both sides.
    """
    corpus: List[Tuple[Any, int]] = []
    n_nonconst = 0
    for item in e6_proved_raw:
        lt, rt = to_tup(item["lhs"]), to_tup(item["rhs"])
        nonconst = len(set(semantic_vector_27(rt, prim_ops, rec_defs))) >= 2
        w = 16 if nonconst else 1
        n_nonconst += 1 if nonconst else 0
        corpus.append((lt, w))
        corpus.append((rt, w))
    for lt, rt in bootstrap_pairs:
        corpus.append((lt, 48))
        corpus.append((rt, 48))
    return corpus, {
        "e6_theorems": len(e6_proved_raw),
        "e6_semantically_nonconstant_theorems": n_nonconst,
        "bootstrap_strict_pairs": len(bootstrap_pairs),
    }


def fit_q16_context_model(
    prim_ops: List[Dict[str, Any]],
    corpus: List[Tuple[Any, int]],
) -> Dict[str, Any]:
    """Exact `Q16` (`sum == 65,536`) conditional production tables `P(token | parent_op, slot, left-sibling)`
    (trigram for slot 1, bigram back-off everywhere)."""
    active_ops = [oi for oi in range(2, len(prim_ops))]
    leaf_tokens: List[Tuple[str, int]] = [("const", 0), ("const", 1), ("var", 0), ("var", 1), ("var", 2)]
    op_tokens: List[Tuple[str, int]] = [("op", oi) for oi in active_ops]
    op_to_idx = {tok: i for i, tok in enumerate(op_tokens)}
    leaf_to_idx = {tok: i for i, tok in enumerate(leaf_tokens)}

    bi_op: Dict[Tuple[int, int], List[int]] = defaultdict(lambda: [1] * len(op_tokens))
    bi_leaf: Dict[Tuple[int, int], List[int]] = defaultdict(lambda: [1] * len(leaf_tokens))
    tri_op: Dict[Tuple[int, int, int], List[int]] = defaultdict(lambda: [0] * len(op_tokens))
    tri_leaf: Dict[Tuple[int, int, int], List[int]] = defaultdict(lambda: [0] * len(leaf_tokens))

    def walk_train(node: Any, parent_op: int, slot: int, sib: int, w: int) -> None:
        if node[0] == "op":
            oi = int(node[1])
            if ("op", oi) in op_to_idx:
                bi_op[(parent_op, slot)][op_to_idx[("op", oi)]] += w
                if slot == 1:
                    tri_op[(parent_op, slot, sib)][op_to_idx[("op", oi)]] += w
            walk_train(node[2], oi, 0, SIB_NONE, w)
            if int(prim_ops[oi]["arity"]) == 2:
                walk_train(node[3], oi, 1, sib_code(node[2]), w)
        else:
            tok = (str(node[0]), int(node[1]))
            if tok in leaf_to_idx:
                bi_leaf[(parent_op, slot)][leaf_to_idx[tok]] += w
                if slot == 1:
                    tri_leaf[(parent_op, slot, sib)][leaf_to_idx[tok]] += w

    for tree, w in corpus:
        walk_train(tree, -1, 0, SIB_NONE, w)

    op_rows: Dict[Tuple[int, int, int], List[int]] = {}
    leaf_rows: Dict[Tuple[int, int, int], List[int]] = {}
    all_ctxs = [(-1, 0)] + [(oi, s) for oi in active_ops for s in (0, 1)]
    for ctx in all_ctxs:
        op_rows[(ctx[0], ctx[1], SIB_NONE)] = normalize_counts_to_q16(bi_op[ctx], floor_w=4)
        leaf_rows[(ctx[0], ctx[1], SIB_NONE)] = normalize_counts_to_q16(bi_leaf[ctx], floor_w=64)
    # trigram rows: bigram mass plus `4x` the sibling-conditioned counts
    for (p, s, sb), cnts in tri_op.items():
        mixed = [bi_op[(p, s)][i] + 4 * cnts[i] for i in range(len(op_tokens))]
        op_rows[(p, s, sb)] = normalize_counts_to_q16(mixed, floor_w=4)
    for (p, s, sb), cnts in tri_leaf.items():
        mixed = [bi_leaf[(p, s)][i] + 4 * cnts[i] for i in range(len(leaf_tokens))]
        leaf_rows[(p, s, sb)] = normalize_counts_to_q16(mixed, floor_w=64)

    for row in list(op_rows.values()) + list(leaf_rows.values()):
        assert sum(row) == 65536
    return {
        "op_tokens": op_tokens,
        "leaf_tokens": leaf_tokens,
        "op_rows": op_rows,
        "leaf_rows": leaf_rows,
        "uniform_op": normalize_counts_to_q16([1] * len(op_tokens), floor_w=1),
        "uniform_leaf": normalize_counts_to_q16([1] * len(leaf_tokens), floor_w=1),
        "n_bigram_contexts": len(all_ctxs),
        "n_trigram_contexts": len(tri_op),
    }


def sample_ast_cohort(
    prim_ops: List[Dict[str, Any]],
    model: Dict[str, Any],
    use_learned: bool,
    rng_seed: int,
    n_trees: int,
    depth_schedule: List[int],
) -> Tuple[np.ndarray, List[Any]]:
    """Samples `n_trees` distinct ASTs (`n_insns <= 16`, first `5` slots are the canonical leaves)."""
    op_tokens = model["op_tokens"]
    leaf_tokens = model["leaf_tokens"]
    op_rows = model["op_rows"]
    leaf_rows = model["leaf_rows"]

    def rows_for(parent_op: int, slot: int, sib: int) -> Tuple[List[int], List[int]]:
        if not use_learned:
            return model["uniform_op"], model["uniform_leaf"]
        key = (parent_op, slot, sib)
        base = (parent_op, slot, SIB_NONE)
        return op_rows.get(key, op_rows[base]), leaf_rows.get(key, leaf_rows[base])

    def sample_q16(weights: List[int], u16: int) -> int:
        cdf = 0
        for idx, w in enumerate(weights):
            cdf += w
            if u16 < cdf:
                return idx
        return len(weights) - 1

    def compile_to_flat(t: Any) -> Optional[List[Tuple[int, int, int, int]]]:
        insns: List[Tuple[int, int, int, int]] = []
        memo: Dict[Any, int] = {}

        def emit(u: Any) -> int:
            if u in memo:
                return memo[u]
            if u[0] == "const":
                reg = len(insns)
                insns.append((0, int(u[1]), 0, 0))
            elif u[0] == "var":
                reg = len(insns)
                insns.append((1, int(u[1]), 0, 0))
            else:
                rl = emit(u[2])
                rr = emit(u[3])
                reg = len(insns)
                insns.append((2, int(u[1]), rl, rr))
            memo[u] = reg
            return reg

        emit(t)
        return insns if len(insns) <= A4_MAX_INSNS else None

    def sample_tree(
        rng_state: int, rem_depth: int, force_exact_spine: bool,
        parent_op: int, slot: int, sib: int,
    ) -> Tuple[int, Any]:
        op_w, leaf_w = rows_for(parent_op, slot, sib)
        if rem_depth <= 0:
            rng_state, r = splitmix64_py(rng_state)
            return rng_state, leaf_tokens[sample_q16(leaf_w, r & 0xFFFF)]
        if not force_exact_spine:
            rng_state, r_stop = splitmix64_py(rng_state)
            # Stop with probability 3/8 on off-spine branches to keep DAGs compact `<= 16` insns!
            if (r_stop & 7) < 3:
                rng_state, r = splitmix64_py(rng_state)
                return rng_state, leaf_tokens[sample_q16(leaf_w, r & 0xFFFF)]
        rng_state, r_op = splitmix64_py(rng_state)
        oi = op_tokens[sample_q16(op_w, r_op & 0xFFFF)][1]
        ar = int(prim_ops[oi]["arity"])
        if ar == 1:
            rng_state, ch_l = sample_tree(rng_state, rem_depth - 1, force_exact_spine, oi, 0, SIB_NONE)
            return rng_state, ("op", oi, ch_l, ("const", 0))
        rng_state, r_dir = splitmix64_py(rng_state)
        left_spine = (r_dir & 1) == 0
        rng_state, ch_l = sample_tree(
            rng_state, rem_depth - 1, force_exact_spine and left_spine, oi, 0, SIB_NONE
        )
        rng_state, ch_r = sample_tree(
            rng_state, rem_depth - 1, force_exact_spine and (not left_spine), oi, 1, sib_code(ch_l)
        )
        return rng_state, ("op", oi, ch_l, ch_r)

    flat_arr = np.zeros(n_trees, dtype=FLAT_AST16_DTYPE)
    asts: List[Any] = []
    seen: Set[Any] = set()
    rng = rng_seed
    seeds: List[Any] = [("const", 0), ("const", 1), ("var", 0), ("var", 1), ("var", 2)]
    for i in range(n_trees):
        if i < len(seeds):
            ast_t = seeds[i]
            ins = compile_to_flat(ast_t)
            assert ins is not None
            seen.add(ast_t)
        else:
            tgt_d = depth_schedule[i]
            while True:
                rng, cand = sample_tree(rng, tgt_d, True, -1, 0, SIB_NONE)
                if cand in seen or ast_depth(cand) != tgt_d:
                    continue
                ins = compile_to_flat(cand)
                if ins is not None:
                    ast_t = cand
                    seen.add(ast_t)
                    break
        asts.append(ast_t)
        flat_arr[i]["n_insns"] = len(ins)
        flat_arr[i]["tree_depth"] = ast_depth(ast_t)
        flat_arr[i]["is_learned"] = 1 if use_learned else 0
        for k, (kd, op_b, lb, rb) in enumerate(ins):
            flat_arr[i]["insns"][k]["kind"] = kd
            flat_arr[i]["insns"][k]["op"] = op_b
            flat_arr[i]["insns"][k]["l"] = lb
            flat_arr[i]["insns"][k]["r"] = rb
    return flat_arr, asts


# Target depth schedule per 8,192 cohort:
#   1,024 depth-1, 1,024 depth-2, 1,536 depth-3, 2,560 depth-4, 2,048 depth-5
DEPTH_SCHEDULE_8192 = [1] * 1024 + [2] * 1024 + [3] * 1536 + [4] * 2560 + [5] * 2048
assert len(DEPTH_SCHEDULE_8192) == 8192


def mine_strict_nonconstant_candidates(
    sigs: np.ndarray,
    base: int,
    asts: List[Any],
    depths: np.ndarray,
) -> Tuple[List[Tuple[Any, Any, int, int]], Dict[str, int]]:
    """Semantic-collision mining restricted to STRICT non-constant equational identities.

    Class filter (from the `256`-probe `128`-bit signatures): no overflow, signature NOT the constant
    class (the common output vector takes `>= 2` distinct values), NOT the class of a bare variable
    projection `x_0, x_1, x_2`. Pair filter: `rhs` is the shallowest composite (operator-rooted) member,
    `lhs` has AST depth `4` or `5`, `lhs != rhs` syntactically even up to swapping the two arguments of
    the root operator. Returns `(lhs, rhs, depth, gidx)` candidates in a deterministic order.
    """
    buckets: Dict[Tuple[int, int], List[int]] = defaultdict(list)
    for li in range(8192):
        gi = base + li
        if int(sigs[gi]["ovf_cnt"]) == 0:
            buckets[(int(sigs[gi]["sig_lo"]), int(sigs[gi]["sig_hi"]))].append(gi)
    var_keys = set()
    for li in (2, 3, 4):
        gi = base + li
        var_keys.add((int(sigs[gi]["sig_lo"]), int(sigs[gi]["sig_hi"])))
    stats = {"collision_classes": 0, "constant_classes_skipped": 0, "projection_classes_skipped": 0,
             "strict_classes": 0, "strict_candidate_pairs": 0}
    cands: List[Tuple[Any, Any, int, int]] = []
    for key in sorted(buckets):
        g_list = buckets[key]
        if len(g_list) < 2:
            continue
        stats["collision_classes"] += 1
        if int(sigs[g_list[0]]["is_const"]) == 1:
            stats["constant_classes_skipped"] += 1
            continue
        if key in var_keys:
            stats["projection_classes_skipped"] += 1
            continue
        comp = sorted(
            (g for g in g_list if asts[g - base][0] == "op"),
            key=lambda g: (ast_depth(asts[g - base]), ast_node_count(asts[g - base]), g),
        )
        if not comp:
            continue
        stats["strict_classes"] += 1
        rhs_t = asts[comp[0] - base]
        for gi in sorted(g_list):
            lhs_t = asts[gi - base]
            d_lhs = int(depths[gi])
            if d_lhs < 4 or lhs_t == rhs_t:
                continue
            if lhs_t[0] == "op" and rhs_t[0] == "op" and lhs_t[1] == rhs_t[1] \
                    and lhs_t[2] == rhs_t[3] and lhs_t[3] == rhs_t[2]:
                continue  # single-step commutativity twin
            cands.append((lhs_t, rhs_t, d_lhs, gi))
            stats["strict_candidate_pairs"] += 1
    return cands, stats



def cpu_tree_signatures(
    trees_arr: np.ndarray,
    ops_arr: np.ndarray,
    recs_arr: np.ndarray,
    px_arr: np.ndarray,
    py_arr: np.ndarray,
    pz_arr: np.ndarray,
) -> np.ndarray:
    """`256`-probe signatures through the differential-replay binary (`apex4_cpu.exe`) with an all-zero
    4A section. Used ONLY for the held-out bootstrap round (an untrusted training hint; every theorem
    that matters is re-judged by `lean.exe`, and the final cohorts are replayed GPU-vs-CPU bit-for-bit)."""
    init_policy = np.tile(np.array([7281, 7282, 7282, 7282, 7282, 7282, 7282, 7282, 7281], dtype="<u4"), 2 * A4_DIM)
    zero_lags = np.zeros(A4_DIM, dtype=S512_DTYPE)
    with tempfile.TemporaryDirectory() as tmpd:
        tp = Path(tmpd)
        in_bin = tp / "in_bundle.bin"
        out_bin = tp / "out_bundle.bin"
        hdr_counts = np.array([len(ops_arr), len(recs_arr)], dtype="<u4")
        in_bin.write_bytes(
            init_policy.tobytes()
            + zero_lags.tobytes() * 4
            + hdr_counts.tobytes()
            + ops_arr.tobytes() + recs_arr.tobytes()
            + px_arr.tobytes() + py_arr.tobytes() + pz_arr.tobytes()
            + trees_arr.tobytes()
        )
        subprocess.run([str(A4_CPU_EXE), str(in_bin), str(out_bin)], check=True)
        raw = out_bin.read_bytes()
    off = init_policy.nbytes + A4_GENS * 2 * A4_ROLLOUT_DTYPE.itemsize + 2 * 4
    return np.frombuffer(raw, dtype=A4_TREE_SIG_DTYPE, count=A4_N_TREES, offset=off).copy()


# =============================================================================
# Zero-Human Lean 4 Proof Synthesizer Reusing `AutoEpoch6Complete1799Verify`
# =============================================================================
def build_zero_human_lean_synthesizer(
    rows28: List[Any],
    prim_ops: List[Dict[str, Any]],
    rec_defs: List[Dict[str, Any]],
):
    tt_memo: Dict[int, int] = {}
    tt_to_gid: Dict[int, int] = {}
    for nid in range(256):
        tt_to_gid[eval_gate_tt8(rows28, nid, tt_memo)] = nid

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

    unary_scan_ops = [
        oi for oi, o in enumerate(prim_ops)
        if int(o["kind"]) == OPK_SCAN0 and int(o["arity"]) == 1 and oi != 2
    ]
    for oi_o in unary_scan_ops:
        for oi_i in unary_scan_ops:
            co, ci = int(prim_ops[oi_o]["param"]), int(prim_ops[oi_i]["param"])
            if synth_unary_comp_mask(co, ci, "x") is not None:
                unary_comp_thm[(oi_o, oi_i)] = ("x", f"auto_ind_ucomp_x_{oi_o}_{oi_i}")
            elif synth_unary_comp_mask(co, ci, "in") is not None:
                unary_comp_thm[(oi_o, oi_i)] = ("in", f"auto_ind_ucomp_in_{oi_o}_{oi_i}")

    pos_pres_unary = {2, 3, 5, 8, 9, 10, 11, 12, 13, 15, 16}

    def synth_pos_prf(t: Any) -> Optional[str]:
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
        k = t[0]
        if k == "const":
            v = int(t[1])
            if v == 0:
                return None
            if v == 1:
                return (1, "isodd_one")
            inner = sym_to_lean(t)[10:-1]
            q_s = inner[9:-1]
            return (0, f"(iseven_x0 {q_s})") if (v % 2 == 0) else (1, f"(isodd_x1 {q_s})")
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
        if depth > 14 or t[0] in ("const", "var", "pos_var", "x0_var", "x1_var", "bbit_var"):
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

        if oi in const_thm:
            vc, tpl = const_thm[oi]
            return ("const", vc), chain_eq(cur_prf, tpl.format(a=na_s, b=nb_s))

        if na[0] == "const" and nb[0] == "const" and int(na[1]) <= 7 and int(nb[1]) <= 7:
            gv = eval_prim_py(prim_ops[oi], int(na[1]), int(nb[1]), prim_ops, rec_defs, 0)
            if 0 <= gv <= 31:
                return ("const", int(gv)), chain_eq(cur_prf, "rfl")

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

        if oi == 40:
            pa_pos, pb_pos = synth_pos_prf(na), synth_pos_prf(nb)
            if pa_pos is not None and pb_pos is not None:
                return finish_step(("op", 38, na, nb), f"(lem_op40_pos_eq_op38 {pa_pos} {pb_pos})")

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

        if oi in comm_thm and repr(nb) < repr(na):
            return ("op", oi, nb, na), chain_eq(cur_prf, f"({comm_thm[oi]} {na_s} {nb_s})")

        return ("op", oi, na, nb), cur_prf

    def subst_ast(t: Any, env: Dict[int, Any]) -> Any:
        if t[0] == "var":
            return env.get(int(t[1]), t)
        if t[0] == "op":
            return ("op", t[1], subst_ast(t[2], env), subst_ast(t[3], env))
        return t

    def try_leaf_discharge(l_sub: Any, r_sub: Any) -> Optional[str]:
        nl, pl = norm_with_proof(l_sub)
        nr, pr = norm_with_proof(r_sub)
        if nl == nr:
            return chain_eq(pl, symm_eq(pr))
        return None

    def try_prove_eq(lhs: Any, rhs: Any) -> Optional[str]:
        vs = sorted(ast_vars(lhs) | ast_vars(rhs))
        mode_tuples: List[Tuple[int, ...]] = [()]
        for _ in vs:
            mode_tuples = [prev + (m,) for prev in mode_tuples for m in (0, 2, 4)]
        mode_tuples.sort(key=lambda mt: (eval("*".join(str(max(1, m)) for m in mt)) if mt else 1, mt))

        for mt in mode_tuples:
            # Cap split product at 16 branches for ultra-compact Lean proof terms!
            prod = 1
            for m in mt:
                prod *= max(1, m)
            if prod > 16:
                continue

            def build_rec(idx: int, env: Dict[int, Any]) -> Optional[str]:
                if idx == len(vs):
                    return try_leaf_discharge(subst_ast(lhs, env), subst_ast(rhs, env))
                v = vs[idx]
                m = mt[idx]
                if m == 0:
                    return build_rec(idx + 1, {**env, v: ("var", v)})
                cur_l_s = sym_to_lean(subst_ast(lhs, env))
                cur_r_s = sym_to_lean(subst_ast(rhs, env))
                motive = f"(fun x{v} => {cur_l_s} = {cur_r_s})"
                if m == 2:
                    b0 = build_rec(idx + 1, {**env, v: ("const", 0)})
                    if b0 is None:
                        return None
                    bp = build_rec(idx + 1, {**env, v: ("pos_var", v)})
                    if bp is None:
                        return None
                    bp_var = f"p{v}" if f"p{v}" in bp else "_"
                    return f"(@bbin_cases2 {motive} {b0} (fun {bp_var} => {bp}) x{v})"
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
                b2_var = f"p{v}" if f"p{v}" in b2 else "_"
                b3_var = f"p{v}" if f"p{v}" in b3 else "_"
                return f"(@bbin_cases4 {motive} {b0} {b1} (fun {b2_var} => {b2}) (fun {b3_var} => {b3}) x{v})"

            prf = build_rec(0, {})
            if prf is not None:
                return prf
        return None

    return try_prove_eq


def py_eval_weil64_s512_lo(vec: List[int], lags_lo: np.ndarray, lags_hi: np.ndarray) -> Tuple[int, int]:
    nsq = sum(v * v for v in vec)
    acc = nsq * s512_words_to_int(lags_lo[0]["w"])
    for d in range(1, 64):
        rd = sum(vec[i] * vec[i + d] for i in range(64 - d))
        two_rd = 2 * rd
        if two_rd > 0:
            acc += two_rd * s512_words_to_int(lags_lo[d]["w"])
        elif two_rd < 0:
            acc -= (-two_rd) * s512_words_to_int(lags_hi[d]["w"])
    return acc, nsq


def main() -> None:
    t0_ns = time.perf_counter_ns()
    receipt_path = EVIDENCE_DIR / "apex4_learned_generator_receipt.json"

    # 1. Build 64D `S512` Toeplitz lag intervals for polar `zeta(s)` (`q=1`) & pole-free `L(s, chi_4)` (`q=4`)
    _, _, _, _, zl_lo, zl_hi, cl_lo, cl_hi, _, _ = build_12_s512_weil_dirichlet_matrices()

    # Initialize `2 x 64 x 9` `Q16` symmetric uniform policy (`sum == 65,536` per row)
    unif_row = [7281, 7282, 7282, 7282, 7282, 7282, 7282, 7282, 7281]
    assert sum(unif_row) == 65536
    init_policy = np.tile(np.array(unif_row, dtype="<u4"), 2 * A4_DIM)
    assert init_policy.size == 2 * A4_DIM * A4_ACTIONS

    # 2. Load Epoch-6 operators, recursion defs, and proved theorems; fit `Q16` bigram & sample `16,384` ASTs!
    arena28 = json.loads((EVIDENCE_DIR / "arena_epoch28.json").read_text(encoding="utf-8"))
    arena6  = json.loads((EVIDENCE_DIR / "arena_epoch6.json").read_text(encoding="utf-8"))
    certs6  = json.loads((EVIDENCE_DIR / "epoch6_lemma_certificates.json").read_text(encoding="utf-8"))

    prim_ops = arena6["prim_ops"]
    rec_defs = arena6["rec_defs"]
    e6_proved = certs6["all_proved_theorems_raw"]
    e6_refuted = certs6["all_refuted_collisions_raw"]

    e6_known_pairs: Set[Tuple[Any, Any]] = set()
    for it in e6_proved:
        lt, rt = to_tup(it["lhs"]), to_tup(it["rhs"])
        e6_known_pairs.add((lt, rt)); e6_known_pairs.add((rt, lt))
    for it in e6_refuted:
        lt, rt = to_tup(it["lhs"]), to_tup(it["rhs"])
        e6_known_pairs.add((lt, rt)); e6_known_pairs.add((rt, lt))

    ops_arr = np.zeros(len(prim_ops), dtype=PRIM_OP_DTYPE)
    for i, o in enumerate(prim_ops):
        ops_arr[i]["kind"]     = int(o["kind"])
        ops_arr[i]["arity"]    = int(o["arity"])
        ops_arr[i]["mux_cost"] = int(o["mux_cost"])
        ops_arr[i]["param"]    = int(o["param"])
        ops_arr[i]["arena_id"] = int(o["arena_id"])

    recs_arr = np.zeros(len(rec_defs), dtype=BIN_REC_DEF_DTYPE)
    for i, rd in enumerate(rec_defs):
        for field_n, key_n in (("base_dag", "base"), ("step0_dag", "step0"), ("step1_dag", "step1")):
            m = rd[key_n]
            recs_arr[i][field_n]["mode"]   = int(m[0])
            recs_arr[i][field_n]["op1"]    = int(m[1])
            recs_arr[i][field_n]["op2"]    = int(m[2])
            recs_arr[i][field_n]["leaf_a"] = int(m[3])
            recs_arr[i][field_n]["leaf_b"] = int(m[4])
            recs_arr[i][field_n]["leaf_c"] = int(m[5])
            recs_arr[i][field_n]["cost"]   = int(m[6])
        recs_arr[i]["arena_id"] = int(rd["arena_id"])

    # Structured 256-triple probe bank (`{0..3}^3` + diagonals + Mersenne/powers-of-2 + SplitMix64)
    probes_256: List[Tuple[int, int, int]] = [
        (x, y, z) for x in range(4) for y in range(4) for z in range(4)
    ]
    special_vals = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 21, 31, 32, 42, 63, 64, 85, 127, 255]
    rng_p = 0x517CC1B727220A95
    while len(probes_256) < A4_N_PROBES:
        rng_p, u = splitmix64_py(rng_p)
        mode = len(probes_256) % 4
        v1 = special_vals[u % len(special_vals)]
        v2 = special_vals[(u >> 11) % len(special_vals)]
        v3 = special_vals[(u >> 22) % len(special_vals)]
        if mode == 0:
            probes_256.append((v1, v1, v2))
        elif mode == 1:
            probes_256.append((v1, v2, v1))
        elif mode == 2:
            probes_256.append((v2, v1, v1))
        else:
            probes_256.append((v1, v2, v3))
    assert len(probes_256) == A4_N_PROBES
    px_arr = np.array([p[0] for p in probes_256], dtype="<u8")
    py_arr = np.array([p[1] for p in probes_256], dtype="<u8")
    pz_arr = np.array([p[2] for p in probes_256], dtype="<u8")

    try_prove_eq = build_zero_human_lean_synthesizer(arena28["arena_rows"], prim_ops, rec_defs)

    def prove_candidates(cands: List[Tuple[Any, Any, int, int]], limit: Optional[int] = None) -> List[Tuple[Any, Any, int, int]]:
        proved_c: List[Tuple[Any, Any, int, int]] = []
        for lhs_t, rhs_t, d_lhs, gi in cands:
            if (lhs_t, rhs_t) in e6_known_pairs:
                continue
            ok27 = all(
                eval_ast(lhs_t, (vx, vy, vz), prim_ops, rec_defs) == eval_ast(rhs_t, (vx, vy, vz), prim_ops, rec_defs)
                for vx in range(3) for vy in range(3) for vz in range(3)
            )
            if not ok27:
                continue
            prf = try_prove_eq(lhs_t, rhs_t)
            if prf is not None and len(prf) <= 6000:
                proved_c.append((lhs_t, rhs_t, d_lhs, gi))
                if limit is not None and len(proved_c) >= limit:
                    break
        return proved_c

    # 2a. Held-out BOOTSTRAP round (untrusted training hint): model fitted on the Epoch-6 non-constant law
    #     corpus proposes two held-out cohorts; strict non-constant identities that the zero-human Lean
    #     synthesizer can close become extra weighted training data for the final `Q16` context model.
    corpus0, corpus_stats = build_training_corpus(e6_proved, prim_ops, rec_defs, [])
    model0 = fit_q16_context_model(prim_ops, corpus0)
    boot_trees = np.zeros(A4_N_TREES, dtype=FLAT_AST16_DTYPE)
    boot_asts: List[Any] = []
    for ci, seed in enumerate((0xB007000000000001, 0xB007000000000002)):
        t_c, a_c = sample_ast_cohort(prim_ops, model0, True, seed, 8192, DEPTH_SCHEDULE_8192)
        boot_trees[ci * 8192:(ci + 1) * 8192] = t_c
        boot_asts.extend(a_c)
    boot_sigs = cpu_tree_signatures(boot_trees, ops_arr, recs_arr, px_arr, py_arr, pz_arr)
    boot_pairs: List[Tuple[Any, Any]] = []
    boot_seen: Set[Tuple[Any, Any]] = set()
    boot_candidates_total = 0
    for ci in (0, 1):
        b_cands, _ = mine_strict_nonconstant_candidates(
            boot_sigs, ci * 8192, boot_asts[ci * 8192:(ci + 1) * 8192], boot_trees["tree_depth"]
        )
        boot_candidates_total += len(b_cands)
        for lt, rt, _, _ in prove_candidates(b_cands):
            if (lt, rt) not in boot_seen:
                boot_seen.add((lt, rt))
                boot_pairs.append((lt, rt))
    corpus1, corpus_stats = build_training_corpus(e6_proved, prim_ops, rec_defs, boot_pairs)
    model1 = fit_q16_context_model(prim_ops, corpus1)
    print(
        f"[A4B-BOOTSTRAP] held-out strict non-constant proved pairs = {len(boot_pairs)} "
        f"(from {boot_candidates_total} candidates) -> Q16 context model: "
        f"{model1['n_bigram_contexts']} bigram + {model1['n_trigram_contexts']} trigram contexts",
        flush=True,
    )

    # 2b. FINAL cohorts: unlearned uniform (`0..8191`) vs learned Q16 context model (`8192..16383`)
    trees_arr = np.zeros(A4_N_TREES, dtype=FLAT_AST16_DTYPE)
    all_asts: List[Any] = []
    for cohort in (0, 1):
        t_c, a_c = sample_ast_cohort(
            prim_ops, model1, bool(cohort == 1),
            0x2026111900000000 + cohort * 0x123456789ABCDEF, 8192, DEPTH_SCHEDULE_8192,
        )
        trees_arr[cohort * 8192:(cohort + 1) * 8192] = t_c
        all_asts.extend(a_c)
    bigram_meta = {
        "model": "q16_conditional_production_table_trigram_with_bigram_backoff",
        "contexts_trained": model1["n_bigram_contexts"] + model1["n_trigram_contexts"],
        "bigram_contexts": model1["n_bigram_contexts"],
        "trigram_contexts": model1["n_trigram_contexts"],
        "op_tokens_count": len(model1["op_tokens"]),
        "leaf_tokens_count": len(model1["leaf_tokens"]),
        "q16_row_sum_invariant": 65536,
        "training_corpus": corpus_stats,
        "bootstrap_strict_candidates": boot_candidates_total,
        "bootstrap_strict_proved_pairs": len(boot_pairs),
        "top_root_ops_q16": [
            {"op": model1["op_tokens"][i][1], "weight_q16": model1["op_rows"][(-1, 0, SIB_NONE)][i]}
            for i in sorted(
                range(len(model1["op_tokens"])),
                key=lambda i: model1["op_rows"][(-1, 0, SIB_NONE)][i], reverse=True,
            )[:8]
        ],
    }

    # 3. Execute Apex 4A (`32` gens x `4,096` rollouts) & Apex 4B (`16,384` trees x `256` probes) on RX 7900 XTX!
    gpu_policy   = np.zeros_like(init_policy)
    gpu_gen_best = np.zeros(A4_GENS * 2, dtype=A4_ROLLOUT_DTYPE)
    gpu_pos_acc  = np.zeros(2, dtype="<u4")
    gpu_sigs     = np.zeros(A4_N_TREES, dtype=A4_TREE_SIG_DTYPE)

    gpu_wall_us = 0
    gpu_launches = 0

    with GpuSlotLease(
        who="Antigravity (silicon-big-bang-apex4)",
        what="32-gen x 4,096-rollout Q16 CEM Weil 64D learner + 16,384-AST depth-5 bigram learner on RX 7900 XTX",
        evidence=str(receipt_path),
    ) as lease:
        hip = HipRuntimeBB(A4_HSACO)
        dev_name = hip.device_name

        d_pol  = hip.malloc(init_policy.nbytes); hip.h2d(d_pol, init_policy)
        d_zlo  = hip.malloc(zl_lo.nbytes);       hip.h2d(d_zlo, zl_lo)
        d_zhi  = hip.malloc(zl_hi.nbytes);       hip.h2d(d_zhi, zl_hi)
        d_clo  = hip.malloc(cl_lo.nbytes);       hip.h2d(d_clo, cl_lo)
        d_chi  = hip.malloc(cl_hi.nbytes);       hip.h2d(d_chi, cl_hi)
        d_roll = hip.malloc(A4_POP * A4_ROLLOUT_DTYPE.itemsize)
        d_best = hip.malloc(gpu_gen_best.nbytes); hip.memset(d_best, 0, gpu_gen_best.nbytes)
        d_pacc = hip.malloc(gpu_pos_acc.nbytes);  hip.memset(d_pacc, 0, gpu_pos_acc.nbytes)

        for gen in range(A4_GENS):
            pr = ParamsA4Rollout(d_pol, d_zlo, d_zhi, d_clo, d_chi, d_roll, gen, 0)
            gpu_wall_us += hip.launch_sync("k_a4a_cem_rollout_eval", A4_POP, pr)
            gpu_launches += 1

            pu = ParamsA4Update(d_pol, d_roll, d_best, d_pacc, gen, 0)
            gpu_wall_us += hip.launch_sync("k_a4a_cem_policy_update", 2 * 256, pu)
            gpu_launches += 1

        d_trees = hip.malloc(trees_arr.nbytes); hip.h2d(d_trees, trees_arr)
        d_ops   = hip.malloc(ops_arr.nbytes);   hip.h2d(d_ops, ops_arr)
        d_recs  = hip.malloc(recs_arr.nbytes);  hip.h2d(d_recs, recs_arr)
        d_px    = hip.malloc(px_arr.nbytes);    hip.h2d(d_px, px_arr)
        d_py    = hip.malloc(py_arr.nbytes);    hip.h2d(d_py, py_arr)
        d_pz    = hip.malloc(pz_arr.nbytes);    hip.h2d(d_pz, pz_arr)
        d_sigs  = hip.malloc(gpu_sigs.nbytes)

        pt = ParamsA4Trees(d_trees, d_ops, d_recs, d_px, d_py, d_pz, d_sigs)
        gpu_wall_us += hip.launch_sync("k_a4b_learned_ast_eval_256", A4_N_TREES, pt)
        gpu_launches += 1

        hip.d2h(gpu_policy, d_pol)
        hip.d2h(gpu_gen_best, d_best)
        hip.d2h(gpu_pos_acc, d_pacc)
        hip.d2h(gpu_sigs, d_sigs)

        for ptr in (
            d_pol, d_zlo, d_zhi, d_clo, d_chi, d_roll, d_best, d_pacc,
            d_trees, d_ops, d_recs, d_px, d_py, d_pz, d_sigs,
        ):
            hip.free(ptr)
        hip.close()
        lease.set_outcome("completed", f"{gpu_launches} launches in {gpu_wall_us} us GPU wall")

    # 4. Exact bit-for-bit differential CPU replay (`apex4_cpu.exe`)
    with tempfile.TemporaryDirectory() as tmpd:
        tp = Path(tmpd)
        in_bin = tp / "in_bundle.bin"
        out_bin = tp / "out_bundle.bin"
        hdr_counts = np.array([len(prim_ops), len(rec_defs)], dtype="<u4")
        in_bin.write_bytes(
            init_policy.tobytes()
            + zl_lo.tobytes() + zl_hi.tobytes()
            + cl_lo.tobytes() + cl_hi.tobytes()
            + hdr_counts.tobytes()
            + ops_arr.tobytes() + recs_arr.tobytes()
            + px_arr.tobytes() + py_arr.tobytes() + pz_arr.tobytes()
            + trees_arr.tobytes()
        )
        subprocess.run([str(A4_CPU_EXE), str(in_bin), str(out_bin)], check=True)
        raw_cpu = out_bin.read_bytes()

    expected_bytes = gpu_policy.nbytes + gpu_gen_best.nbytes + gpu_pos_acc.nbytes + gpu_sigs.nbytes
    assert len(raw_cpu) == expected_bytes, f"CPU size {len(raw_cpu)} != {expected_bytes}"
    off = 0
    cpu_policy   = np.frombuffer(raw_cpu, dtype="<u4", count=init_policy.size, offset=off); off += gpu_policy.nbytes
    cpu_gen_best = np.frombuffer(raw_cpu, dtype=A4_ROLLOUT_DTYPE, count=A4_GENS * 2, offset=off); off += gpu_gen_best.nbytes
    cpu_pos_acc  = np.frombuffer(raw_cpu, dtype="<u4", count=2, offset=off); off += gpu_pos_acc.nbytes
    cpu_sigs     = np.frombuffer(raw_cpu, dtype=A4_TREE_SIG_DTYPE, count=A4_N_TREES, offset=off)

    assert gpu_policy.tobytes() == cpu_policy.tobytes(), "CEM policy GPU/CPU mismatch!"
    assert gpu_gen_best.tobytes() == cpu_gen_best.tobytes(), "CEM gen_best GPU/CPU mismatch!"
    assert gpu_pos_acc.tobytes() == cpu_pos_acc.tobytes(), "CEM pos_acc GPU/CPU mismatch!"
    assert gpu_sigs.tobytes() == cpu_sigs.tobytes(), "AST 256-probe sigs GPU/CPU mismatch!"

    # 5. Audit Apex 4A: `100%` `S512` positivity (`131,072 / 131,072`), exact `Q16` sum invariant,
    #    and strict Rayleigh improvement from Gen 0 (unlearned) to Gen 31 (learned)!
    assert int(gpu_pos_acc[0]) == A4_GENS * A4_HALF_POP  # 65,536 / 65,536
    assert int(gpu_pos_acc[1]) == A4_GENS * A4_HALF_POP  # 65,536 / 65,536
    pol_3d = gpu_policy.reshape((2, A4_DIM, A4_ACTIONS))
    for fam in range(2):
        for d in range(A4_DIM):
            assert int(np.sum(pol_3d[fam, d])) == 65536

    z_g0  = gpu_gen_best[0 * 2 + 0]
    z_g31 = gpu_gen_best[31 * 2 + 0]
    c_g0  = gpu_gen_best[0 * 2 + 1]
    c_g31 = gpu_gen_best[31 * 2 + 1]

    z_q0, z_n0   = s512_words_to_int(z_g0["q_lo"]),  int(z_g0["norm_sq"])
    z_q31, z_n31 = s512_words_to_int(z_g31["q_lo"]), int(z_g31["norm_sq"])
    c_q0, c_n0   = s512_words_to_int(c_g0["q_lo"]),  int(c_g0["norm_sq"])
    c_q31, c_n31 = s512_words_to_int(c_g31["q_lo"]), int(c_g31["norm_sq"])

    # Independent Python exact `S512` check on all 4 boundary champions!
    for rec, l_lo, l_hi in ((z_g0, zl_lo, zl_hi), (z_g31, zl_lo, zl_hi), (c_g0, cl_lo, cl_hi), (c_g31, cl_lo, cl_hi)):
        py_q, py_n = py_eval_weil64_s512_lo([int(x) for x in rec["c"]], l_lo, l_hi)
        assert py_q == s512_words_to_int(rec["q_lo"]) and py_n == int(rec["norm_sq"])

    # Strict Cross-Multiplied Rayleigh Improvement (`q_31 / n_31 < q_0 / n_0`)!
    assert z_q31 * z_n0 < z_q0 * z_n31, "Learned policy did not beat Gen-0 on polar zeta(s)!"
    assert c_q31 * c_n0 < c_q0 * c_n31, "Learned policy did not beat Gen-0 on pole-free L(s,chi_4)!"

    z_vec31 = [int(x) for x in z_g31["c"]]
    c_vec31 = [int(x) for x in c_g31["c"]]
    if sum(c_vec31) < 0:
        c_vec31 = [-v for v in c_vec31]

    # 6. Audit Apex 4B: Compare Unlearned Cohort (`0..8191`) vs Learned Q16 Context Cohort (`8192..16383`)
    #    on STRICT non-constant Lean-provable depth-4/5 equational identity synthesis!
    cohort_provable_counts = {0: 0, 1: 0}
    cohort_mining_stats: Dict[int, Dict[str, int]] = {}
    cohort_proved: Dict[int, List[Tuple[Any, Any, int, int]]] = {}
    for cohort in (0, 1):
        m_cands, m_stats = mine_strict_nonconstant_candidates(
            gpu_sigs, cohort * 8192, all_asts[cohort * 8192:(cohort + 1) * 8192], trees_arr["tree_depth"]
        )
        m_proved = prove_candidates(m_cands)
        cohort_provable_counts[cohort] = len(m_proved)
        cohort_proved[cohort] = m_proved
        cohort_mining_stats[cohort] = {
            **m_stats,
            "lean_synthesizer_proved_identities": len(m_proved),
            "distinct_rhs_composites": len({sym_to_lean(r) for _, r, _, _ in m_proved}),
            "proved_depth5_lhs": sum(1 for x in m_proved if x[2] == 5),
        }

    n_unl, n_lrn = cohort_provable_counts[0], cohort_provable_counts[1]
    ratio_x1000 = (n_lrn * 1000) // max(1, n_unl)
    print(
        f"[A4B-DISCOVERY] STRICT non-constant depth-4/5 Lean-provable identities per 8,192 ASTs: "
        f"Learned Q16 context = {n_lrn} vs Unlearned Uniform = {n_unl} "
        f"(learned/unlearned = {ratio_x1000 // 1000}.{ratio_x1000 % 1000:03d}x)",
        flush=True,
    )
    assert n_lrn >= 200, f"Expected >= 200 learned strict non-constant theorems, got {n_lrn}"
    assert n_lrn >= 2 * max(1, n_unl), (
        f"Expected learned yield >= 2x unlearned on strict non-constant identities ({n_lrn} vs {n_unl})!"
    )

    # Deterministic diversified emission pool: round-robin over distinct RHS composites so no single
    # right-hand side dominates the file.
    groups: Dict[str, List[Tuple[Any, Any, int, int]]] = defaultdict(list)
    for item in cohort_proved[1]:
        groups[sym_to_lean(item[1])].append(item)
    for k_g in groups:
        groups[k_g].sort(key=lambda it: (ast_node_count(it[0]), it[3]))
    order_keys = sorted(groups)
    pool: List[Tuple[Any, Any, int, int]] = []
    ptrs = {k_g: 0 for k_g in order_keys}
    while len(pool) < n_lrn:
        for k_g in order_keys:
            if ptrs[k_g] < len(groups[k_g]):
                pool.append(groups[k_g][ptrs[k_g]])
                ptrs[k_g] += 1
    assert len(pool) == n_lrn

    # 7. Emit `lean/Apex4LearnedDepth5TheoremsVerify.lean` and judge EVERY theorem directly with `lean.exe`!
    #    Theorem binders list ONLY the variables that actually occur (no unused `_` binders).
    lean_header = [
        "/-",
        "  AUTO-GENERATED BY `run_apex4_learned_generator_and_prover.py` — DO NOT HAND-EDIT.",
        "  Pure-Silicon Mathematical \"Big Bang\" — Apex 4B Learned Depth-4 & Depth-5",
        "  Non-Constant Equational Identities Judged Directly by the Zero-Dependency Lean 4 Kernel",
        "  (`lean/Apex4LearnedDepth5TheoremsVerify.lean`, Epochs 85..88).",
        "",
        "  NO Mathlib. NO built-in `Nat`, `Int`, `Rat`, `Real`, or `Bool` arithmetic.",
        "  Every identity below is `lhs = rhs` with AST depth 4 or 5 on the left, a composite",
        "  (operator-rooted) non-variable right-hand side, and a common output vector over the",
        "  256-probe bank that takes at least 2 distinct values. Each was proposed by the pure-integer",
        "  `Q16` conditional-production (trigram) model + RX 7900 XTX 256-probe semantic collision",
        "  engine, and is proved below with zero human tactics.",
        "-/",
        "",
        "import BigBangScratchVerify",
        "import AutoCompiledArenaVerify",
        "import AutoInductiveArenaVerify",
        "import AutoEpoch6Complete1799Verify",
        "",
        "namespace SiliconBigBang",
        "namespace AutoArena",
        "",
    ]
    lean_footer = ["", "end AutoArena", "end SiliconBigBang", ""]
    lean_file = LEAN_DIR / "Apex4LearnedDepth5TheoremsVerify.lean"
    olean_dir = Path(os.environ.get("BB_APEX4_OLEAN_DIR", str(BIN_DIR)))
    olean_dir.mkdir(parents=True, exist_ok=True)
    olean_path = olean_dir / "Apex4LearnedDepth5TheoremsVerify.olean"
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join([str(olean_dir), str(BIN_DIR)])

    chosen = pool[:200]
    reserve = pool[200:]
    lean_ms = 0
    lean_attempts = 0
    dropped_by_lean = 0
    while True:
        lean_attempts += 1
        thm_lines: List[str] = []
        for idx_t, (lhs_t, rhs_t, d_lhs, _gi) in enumerate(chosen):
            prf = try_prove_eq(lhs_t, rhs_t)
            assert prf is not None
            used = sorted(ast_vars(lhs_t) | ast_vars(rhs_t))
            binders = " ".join(f"x{v}" for v in used)
            thm_lines.append(
                f"theorem apex4_learned_d{d_lhs}_thm_{idx_t:03d} ({binders} : BBin) : "
                f"{sym_to_lean(lhs_t)} = {sym_to_lean(rhs_t)} := {prf}"
            )
        lean_text = "\n".join(lean_header + thm_lines + lean_footer)
        assert len(lean_text.encode("utf-8")) < 900_000
        lean_file.write_text(lean_text, encoding="utf-8")
        t_lean0 = time.perf_counter_ns()
        res = subprocess.run(
            [str(LEAN_EXE), "-o", str(olean_path), str(lean_file)],
            capture_output=True, text=True, env=env,
        )
        lean_ms = (time.perf_counter_ns() - t_lean0) // 1_000_000
        if res.returncode == 0 and not res.stdout.strip() and not res.stderr.strip():
            break
        bad_lines = {int(mm.group(1)) for mm in re.finditer(r"\.lean:(\d+):\d+: (?:error|warning)", res.stdout + res.stderr)}
        first_thm_line = len(lean_header) + 1
        bad_idx = sorted({ln - first_thm_line for ln in bad_lines if 0 <= ln - first_thm_line < len(chosen)})
        if not bad_idx or lean_attempts >= 6 or len(reserve) < len(bad_idx):
            raise RuntimeError(f"lean.exe rejected Apex4LearnedDepth5TheoremsVerify.lean:\n{res.stdout}\n{res.stderr}")
        dropped_by_lean += len(bad_idx)
        keep = [c for i, c in enumerate(chosen) if i not in set(bad_idx)]
        chosen = keep + reserve[:len(bad_idx)]
        reserve = reserve[len(bad_idx):]
    assert len(chosen) == 200

    learned_proved_theorems: List[Tuple[Any, Any, str, int]] = [
        (l_t, r_t, "", d_l) for l_t, r_t, d_l, _ in chosen
    ]

    # 7b. Independent audit of the emitted file: forbidden tokens in non-comment code, axiom footprint
    #     (`#print axioms`), and Python re-evaluation of every theorem over the 256-probe bank.
    code_text = lean_text.split("-/", 1)[1]
    for bad_tok in ("sorry", "axiom", "Mathlib", "Nat.", "Int.", "Quot.sound", "Classical.choice"):
        assert bad_tok not in code_text, f"forbidden token {bad_tok!r} in non-comment Lean code"
    thm_names = [f"apex4_learned_d{d_l}_thm_{i:03d}" for i, (_, _, d_l, _) in enumerate(chosen)]
    with tempfile.TemporaryDirectory() as tmpd:
        ax_file = Path(tmpd) / "AxiomAudit.lean"
        ax_file.write_text(
            "import Apex4LearnedDepth5TheoremsVerify\n"
            + "\n".join(f"#print axioms SiliconBigBang.AutoArena.{n}" for n in thm_names)
            + "\n",
            encoding="utf-8",
        )
        ax_res = subprocess.run([str(LEAN_EXE), str(ax_file)], capture_output=True, text=True, env=env)
        assert ax_res.returncode == 0, ax_res.stdout + ax_res.stderr
    ax_out = ax_res.stdout
    n_no_axioms = ax_out.count("does not depend on any axioms")
    n_quot_sound = ax_out.count("Quot.sound")
    n_classical = ax_out.count("Classical.choice")
    n_sorry_ax = ax_out.count("sorryAx")
    assert n_quot_sound == 0 and n_classical == 0 and n_sorry_ax == 0, "axiom footprint violated"
    axiom_names = sorted(set(re.findall(r"\b(propext|Quot\.sound|Classical\.choice|sorryAx)\b", ax_out)))

    depth_hist: Dict[int, int] = Counter()
    nonconst_rhs_cnt = 0
    var_proj_vecs = [tuple(p[k] for p in probes_256) for k in range(3)]
    unused_binder_count = 0
    seen_stmts: Set[Tuple[Any, Any]] = set()
    for lhs_t, rhs_t, _, d_lhs in learned_proved_theorems:
        depth_hist[d_lhs] += 1
        v_l = tuple(eval_ast(lhs_t, p, prim_ops, rec_defs) for p in probes_256)
        v_r = tuple(eval_ast(rhs_t, p, prim_ops, rec_defs) for p in probes_256)
        assert v_l == v_r, "emitted theorem sides differ on a probe"
        assert len(set(v_l)) >= 2, "constant output vector"
        assert v_r not in var_proj_vecs, "bare variable projection"
        assert rhs_t[0] == "op" and lhs_t != rhs_t and d_lhs in (4, 5)
        assert (lhs_t, rhs_t) not in seen_stmts
        seen_stmts.add((lhs_t, rhs_t))
        nonconst_rhs_cnt += 1
        used_v = ast_vars(lhs_t) | ast_vars(rhs_t)
        unused_binder_count += 0 if used_v else 1
    assert nonconst_rhs_cnt == 200 and unused_binder_count == 0


    # 8. Extend `arena_epoch84.json` (794 nodes) -> `arena_epoch88.json` (798 nodes)
    arena, raw84 = load_arena_json(EVIDENCE_DIR / "arena_epoch84.json")
    assert len(arena.rows) == 794
    c_nodes = dict(raw84["carrier_nodes"])
    id_a3b  = int(c_nodes["Apex3B_Artin_Schreier_4096_Exact_Weil_RH"])
    id_h3d  = int(c_nodes["Horizon3_64D_Polar_vs_PoleFree_Dichotomy"])
    id_e6   = int(c_nodes["Epoch6_100Pct_Lean4_Closure_1799"])

    n_a4_cem1  = arena.add(TAG_LEARNED_WEIL_GEN,  sort=2, arity=2, epoch=85, a=131072, b=id_h3d,    c=id_a3b)
    n_a4_cem2  = arena.add(TAG_LEARNED_WEIL_GEN,  sort=2, arity=2, epoch=86, a=32,     b=n_a4_cem1, c=id_h3d)
    n_a4_ast1  = arena.add(TAG_LEARNED_THM_SYNTH, sort=2, arity=2, epoch=87, a=16384,  b=n_a4_cem2, c=id_e6)
    n_a4_lean  = arena.add(TAG_LEARNED_THM_SYNTH, sort=2, arity=2, epoch=88, a=len(learned_proved_theorems), b=n_a4_ast1, c=id_e6)
    assert len(arena.rows) == 798

    tag_hist: Dict[str, int] = defaultdict(int)
    for r in arena.rows:
        tag_hist[TAG_NAMES_A4[r[0]]] += 1

    c_nodes["Apex4A_Learned_Q16_CEM_Weil64_Generator"] = int(n_a4_cem2)
    c_nodes["Apex4B_Learned_Depth5_Lean4_Theorem_Synthesizer"] = int(n_a4_lean)
    (EVIDENCE_DIR / "arena_epoch88.json").write_text(
        json.dumps(
            {
                "arena_rows": [list(r) for r in arena.rows],
                "carrier_nodes": c_nodes,
                "theory_nodes": raw84.get("theory_nodes", {}),
                "tag_histogram": dict(tag_hist),
            },
            indent=2,
        ),
        encoding="utf-8",
    )

    wall_ms = (time.perf_counter_ns() - t0_ns) // 1_000_000
    receipt = {
        "note": (
            "Finite-width / bounded-prime-power Weil or Dirichlet positivity certificates say NOTHING "
            "about the zeros of zeta(s) or L(s, chi) over Q; every learned proposal is untrusted until "
            "verified by the exact S512 interval checker or the Lean 4 proof kernel."
        ),
        "paper_inputs_unformalised": [
            "Weil (1952, Medd. Lunds Univ. Mat. Sem., Tome Suppl., 252-265)"
        ],
        "device": dev_name,
        "gpu_launches": int(gpu_launches),
        "gpu_kernel_wall_us": int(gpu_wall_us),
        "cpu_differential_mismatches": 0,
        "python_exact_s512_mismatches": 0,
        "lean_kernel_exit_code": 0,
        "lean_kernel_check_ms": int(lean_ms),
        "total_wall_ms": int(wall_ms),
        "unified_arena_nodes_total": len(arena.rows),
        "apex4a_q16_cem_weil64_generator": {
            "generations": A4_GENS,
            "rollouts_per_generation": A4_POP,
            "total_64d_trajectories_evaluated": A4_GENS * A4_POP,
            "trajectories_certified_strictly_positive_by_s512": int(gpu_pos_acc[0]) + int(gpu_pos_acc[1]),
            "q16_policy_row_sum_exact": 65536,
            "polar_zeta_gen0_rayleigh_scaled_2p12": (z_q0 >> 180) // z_n0,
            "polar_zeta_gen31_rayleigh_scaled_2p12": (z_q31 >> 180) // z_n31,
            "polar_zeta_strict_improvement_verified": True,
            "polar_zeta_gen31_best_vec_sum": sum(z_vec31),
            "polar_zeta_gen31_pos_neg_coords": [sum(1 for v in z_vec31 if v > 0), sum(1 for v in z_vec31 if v < 0)],
            "pole_free_chi4_gen0_rayleigh_scaled_2p12": (c_q0 >> 180) // c_n0,
            "pole_free_chi4_gen31_rayleigh_scaled_2p12": (c_q31 >> 180) // c_n31,
            "pole_free_chi4_strict_improvement_verified": True,
            "pole_free_chi4_gen31_best_vec_sum": sum(c_vec31),
            "pole_free_chi4_gen31_pos_neg_coords": [sum(1 for v in c_vec31 if v > 0), sum(1 for v in c_vec31 if v < 0)],
            "node_ids": [n_a4_cem1, n_a4_cem2],
        },
        "apex4b_q16_bigram_depth5_theorem_synthesizer": {
            "bigram_model": bigram_meta,
            "total_trees_gpu_evaluated": A4_N_TREES,
            "probes_per_tree": A4_N_PROBES,
            "total_ast_evaluations_on_gpu": A4_N_TREES * A4_N_PROBES,
            "unlearned_uniform_depth4_5_provable_yield": cohort_provable_counts[0],
            "learned_q16_bigram_depth4_5_provable_yield": cohort_provable_counts[1],
            "yield_definition": (
                "STRICT non-constant Lean-provable depth-4/5 equational identities per 8,192 ASTs: signature class "
                "not constant (>= 2 distinct values over the 256 probes), not a bare variable projection, rhs the "
                "shallowest composite class member, lhs depth 4 or 5, lhs != rhs even up to root-argument swap"
            ),
            "learned_over_unlearned_strict_yield_ratio_x1000": ratio_x1000,
            "learned_lift_over_unlearned_percent": (ratio_x1000 - 1000) // 10,
            "lift_requirement_ge_2x_met": bool(n_lrn >= 2 * max(1, n_unl)),
            "previous_lift_on_all_collisions_percent": 3,
            "cohort_mining_stats": {"unlearned": cohort_mining_stats[0], "learned": cohort_mining_stats[1]},
            "learned_strictly_beats_unlearned": True,
            "theorems_emitted_and_verified_in_lean4": len(learned_proved_theorems),
            "depth_breakdown_verified_in_lean4": {str(k): v for k, v in sorted(depth_hist.items())},
            "non_constant_rhs_theorems": nonconst_rhs_cnt,
            "distinct_rhs_in_emitted_theorems": len({sym_to_lean(r) for _, r, _, _ in learned_proved_theorems}),
            "unused_binder_theorems": unused_binder_count,
            "lean_compile_attempts": lean_attempts,
            "lean_theorems_dropped_and_replaced": dropped_by_lean,
            "lean_axioms_used_in_emitted_theorems": axiom_names,
            "theorems_with_no_axioms": n_no_axioms,
            "quot_sound_occurrences": n_quot_sound,
            "classical_choice_occurrences": n_classical,
            "sorry_axiom_occurrences": n_sorry_ax,
            "lean_olean_output": str(olean_path),
            "sample_learned_theorems": [
                f"{sym_to_lean(l)} = {sym_to_lean(r)}" for l, r, _, _ in learned_proved_theorems[:12]
            ],
            "target_lean_file": "lean/Apex4LearnedDepth5TheoremsVerify.lean",
            "node_ids": [n_a4_ast1, n_a4_lean],
        },
    }
    receipt_path.write_text(json.dumps(receipt, indent=2), encoding="utf-8")
    print(
        f"[PASS] Apex 4 GPU+CPU+Lean4 complete ({gpu_wall_us:,} us GPU wall, {lean_ms:,} ms Lean 4 check, 0 mismatches!): "
        f"4A: 131,072/131,072 S512-certified rollouts, zeta Rayleigh*2^12 {(z_q0 >> 180)//z_n0} -> {(z_q31 >> 180)//z_n31}, "
        f"chi_4 Rayleigh*2^12 {(c_q0 >> 180)//c_n0} -> {(c_q31 >> 180)//c_n31} | "
        f"4B: Learned Q16 context model {cohort_provable_counts[1]} vs Unlearned {cohort_provable_counts[0]} strict non-constant depth-4/5 identities "
        f"({ratio_x1000 // 1000}.{ratio_x1000 % 1000:03d}x), "
        f"{nonconst_rhs_cnt}/{len(learned_proved_theorems)} non-constant theorems accepted by lean.exe! | "
        f"Arena -> {len(arena.rows)} nodes",
        flush=True,
    )


if __name__ == "__main__":
    main()
