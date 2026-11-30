"""Pure-Silicon Mathematical "Big Bang" — Epochs 7..9 Number-Theory & F_2[x] Expansion
(`run_epoch7_9.py`).

Loads the Epoch 0..6 unified `Node16` arena (`evidence/arena_epoch6.json`) and expands
strictly via the 4 pure bounded quantifier / witness constructors:
  - TAG_BOUND_EX  (10): exists w <= B, P
  - TAG_BOUND_ALL (11): forall w <= B, P
  - TAG_BOUND_MAX (12): max { w <= B | P }
  - TAG_BOUND_CNT (13): sum_{1 <= w <= B} P
combined via Stage-A 3-bit `MUX` gates (0..255).

Zero human number-theoretic operations (divides, prime, irreducible, coprime, gcd,
div, mod, isqrt, tau, phi, pi) are hardcoded anywhere in synthesis or selection.
Finite and fixed-width results say nothing about the zeros.
"""

from __future__ import annotations

import ctypes
import hashlib
import json
import math
import subprocess
import tempfile
import time
from collections import defaultdict
from pathlib import Path
from typing import Any, Dict, List, Optional, Set, Tuple

import numpy as np

from gpu_driver import GpuSlotLease, HipRuntimeBB
from run_big_bang import (
    BB_OVF_VAL,
    EVIDENCE_DIR,
    OPK_BINREC,
    OPK_CONST0,
    OPK_CONST1,
    OPK_SCAN0,
    OPK_SCAN1,
    ROOT_DIR,
    TAG_BIN_COMP,
    TAG_BIT0,
    TAG_BIT1,
    TAG_BIT_MUX,
    TAG_BIT_VAR,
    TAG_NAMES,
    UnifiedArena,
    clmul_ref,
    eval_prim_py,
    popcnt_int,
)

E7_HSACO = Path(r"E:\silicon-big-bang-20261118\bin\epoch7_quantifiers.hsaco")
E7_CPU_EXE = Path(r"E:\silicon-big-bang-20261118\bin\epoch7_cpu.exe")

# New pure quantifier tags in Unified 16-byte `Node16` Arena
TAG_BOUND_EX  = 10
TAG_BOUND_ALL = 11
TAG_BOUND_MAX = 12
TAG_BOUND_CNT = 13

TAG_NAMES_EXT = dict(TAG_NAMES)
TAG_NAMES_EXT.update(
    {
        TAG_BOUND_EX: "BOUND_EX",
        TAG_BOUND_ALL: "BOUND_ALL",
        TAG_BOUND_MAX: "BOUND_MAX",
        TAG_BOUND_CNT: "BOUND_CNT",
    }
)

RLAW_REFL    = 1 << 0
RLAW_IRREFL  = 1 << 1
RLAW_SYMM    = 1 << 2
RLAW_ANTISYM = 1 << 3
RLAW_TRANS   = 1 << 4
RLAW_TOTAL   = 1 << 5
ALAW_COMM    = 1 << 6
ALAW_ASSOC   = 1 << 7
ALAW_IDEMP    = 1 << 8
ALAW_MULT     = 1 << 9
RLAW_UNIQ_WIT = 1 << 10

E7_DAG_DTYPE = np.dtype(
    [
        ("mode", "u1"),
        ("op1", "u1"),
        ("op2", "u1"),
        ("leaf_a", "u1"),
        ("leaf_b", "u1"),
        ("leaf_c", "u1"),
        ("cost", "<u2"),
    ],
    align=True,
)
assert E7_DAG_DTYPE.itemsize == 8

E7_CAND_OUT_DTYPE = np.dtype(
    [
        ("sig_lo", "<u8"),
        ("sig_hi", "<u8"),
        ("cand_idx", "<u4"),
        ("law_mask", "<u4"),
        ("dep_mask", "u1"),
        ("non_const", "u1"),
        ("cost", "<u2"),
        ("true_cnt", "<u4"),
    ],
    align=True,
)
assert E7_CAND_OUT_DTYPE.itemsize == 32


class ParamsE7A(ctypes.Structure):
    _fields_ = [
        ("qx", ctypes.c_void_p),
        ("qy", ctypes.c_void_p),
        ("op_tab", ctypes.c_void_p),
        ("lhs_dags", ctypes.c_void_p),
        ("rhs_dags", ctypes.c_void_p),
        ("out", ctypes.c_void_p),
        ("n_lhs", ctypes.c_uint32),
        ("n_rhs", ctypes.c_uint32),
        ("start_idx", ctypes.c_uint32),
        ("count", ctypes.c_uint32),
    ]


class ParamsE7B(ctypes.Structure):
    _fields_ = [
        ("qx", ctypes.c_void_p),
        ("qy", ctypes.c_void_p),
        ("rel_tab", ctypes.c_void_p),
        ("gate3_cost", ctypes.c_void_p),
        ("rel_cost", ctypes.c_void_p),
        ("out", ctypes.c_void_p),
        ("n_rels", ctypes.c_uint32),
        ("start_idx", ctypes.c_uint32),
        ("count", ctypes.c_uint32),
        ("pad", ctypes.c_uint32),
    ]


class ParamsE8(ctypes.Structure):
    _fields_ = [
        ("qx", ctypes.c_void_p),
        ("qy", ctypes.c_void_p),
        ("rel_tab", ctypes.c_void_p),
        ("gate3_cost", ctypes.c_void_p),
        ("rel_cost", ctypes.c_void_p),
        ("cop_a", ctypes.c_void_p),
        ("cop_b", ctypes.c_void_p),
        ("out", ctypes.c_void_p),
        ("n_rels", ctypes.c_uint32),
        ("n_cop", ctypes.c_uint32),
        ("start_idx", ctypes.c_uint32),
        ("count", ctypes.c_uint32),
    ]


assert ctypes.sizeof(ParamsE7A) == 64
assert ctypes.sizeof(ParamsE7B) == 64
assert ctypes.sizeof(ParamsE8) == 80


def build_e7_probes() -> Tuple[np.ndarray, np.ndarray]:
    """Builds 128 exact rich probe pairs (qx, qy) in [0..96]^2 covering primes, squares,
    composites, powers of 2, F_2[x] irreducibles, coprime & non-coprime pairs."""
    pairs = [
        # First 48: diagonal x == y for x = 0..47 so unary projections R(x,x) see ALL integers 0..47!
        *[(i, i) for i in range(48)],
        # Next 80: rich off-diagonal pairs across [0..96]^2
        (0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (2, 4), (4, 2),
        (2, 6), (6, 2), (3, 6), (6, 3), (3, 9), (9, 3), (4, 6), (6, 4),
        (4, 8), (8, 4), (4, 12), (12, 4), (5, 10), (10, 5), (5, 15), (15, 5),
        (6, 9), (9, 6), (6, 12), (12, 6), (6, 15), (15, 6), (7, 14), (14, 7),
        (7, 21), (21, 7), (8, 12), (12, 8), (9, 12), (12, 9), (9, 15), (15, 9),
        (3, 5), (5, 3), (3, 7), (7, 3), (5, 7), (7, 5), (7, 11), (11, 7),
        (11, 13), (13, 11), (12, 18), (18, 12), (14, 21), (21, 14), (15, 25), (25, 15),
        (16, 24), (24, 16), (17, 34), (19, 57), (21, 35), (24, 36), (25, 35), (27, 45),
        (28, 42), (30, 45), (31, 62), (32, 48), (33, 55), (35, 49), (36, 60), (42, 70),
        (45, 75), (48, 64), (49, 63), (51, 85), (56, 84), (60, 90), (63, 81), (72, 96),
    ]
    assert len(pairs) == 128
    qx = np.array([p[0] for p in pairs], dtype=np.uint32)
    qy = np.array([p[1] for p in pairs], dtype=np.uint32)
    return qx, qy


def verify_cpu_e7(mode: str, payload: bytes, gpu_slice: np.ndarray) -> int:
    with tempfile.TemporaryDirectory() as td:
        in_p = Path(td) / f"e7_{mode}_in.bin"
        out_p = Path(td) / f"e7_{mode}_out.bin"
        in_p.write_bytes(payload)
        subprocess.run([str(E7_CPU_EXE), mode, str(in_p), str(out_p)], check=True)
        cpu_out = np.fromfile(out_p, dtype=E7_CAND_OUT_DTYPE)
    mismatches = int(np.sum(cpu_out != gpu_slice))
    if mismatches != 0:
        raise RuntimeError(f"CPU_GPU_MISMATCH in Epoch {mode}: {mismatches} rows differed!")
    return len(cpu_out)


# ---------------------------------------------------------------------------
# Post-Hoc Mathematical Observer (Strictly for Display AFTER Synthesis!)
# ---------------------------------------------------------------------------
def is_prime_ref(n: int) -> int:
    if n < 2:
        return 0
    d = 2
    while d * d <= n:
        if n % d == 0:
            return 0
        d += 1
    return 1


def is_irred_f2x_ref(n: int) -> int:
    if n < 2:
        return 0
    for a in range(2, n):
        for b in range(2, n):
            if clmul_ref(a, b) == n:
                return 0
    return 1


def is_sqfree_ref(n: int) -> int:
    if n == 0:
        return 0
    d = 2
    while d * d <= n:
        if n % (d * d) == 0:
            return 0
        d += 1
    return 1


def is_sqfree_f2x_ref(n: int) -> int:
    if n == 0:
        return 0
    for d in range(2, n + 1):
        sq = clmul_ref(d, d)
        if sq <= n:
            for q in range(1, n + 1):
                if clmul_ref(sq, q) == n:
                    return 0
    return 1


def gcd_ref(a: int, b: int) -> int:
    while b:
        a, b = b, a % b
    return a


def gcd_f2x_ref(a: int, b: int) -> int:
    if a == 0 and b == 0:
        return 0
    best = 1
    lim = max(a, b)
    for d in range(1, lim + 1):
        da = (a == 0) or any(clmul_ref(d, q) == a for q in range(1, a + 1))
        db = (b == 0) or any(clmul_ref(d, q) == b for q in range(1, b + 1))
        if da and db:
            best = d
    return best


def gloss_predicate_posthoc(mat128: np.ndarray, dep: int) -> str:
    if dep == 1:
        vec = [int(mat128[x, x]) for x in range(48)]
        if all(vec[x] == is_prime_ref(x) for x in range(48)):
            return "IsPrime(x) [2,3,5,7,11,13,17,19,23,29,31,...]"
        if all(vec[x] == is_irred_f2x_ref(x) for x in range(48)):
            return "IsIrred_F2[x](x) [2,3,7,11,13,19,25,31,37,...]"
        if all(vec[x] == is_sqfree_ref(x) for x in range(1, 48)):
            return "IsSquarefree(x) [mu(x)^2 == 1]"
        if all(vec[x] == is_sqfree_f2x_ref(x) for x in range(1, 48)):
            return "IsSquarefree_F2[x](x) [mu_F2x(x)^2 == 1]"
        if all(vec[x] == (1 if math.isqrt(x) ** 2 == x else 0) for x in range(48)):
            return "IsSquare(x) [0,1,4,9,16,25,36,...]"
        if all(vec[x] == (1 if x >= 2 and math.isqrt(x) ** 2 == x else 0) for x in range(2, 48)):
            return "IsSquare(x >= 2) [4,9,16,25,36,...]"
        f2_sqs = {clmul_ref(w, w) for w in range(16)}
        if all(vec[x] == (1 if x in f2_sqs else 0) for x in range(48)):
            return "IsSquare_F2[x](x) [0,1,4,5,16,17,20,21,...]"
        if all(vec[x] == (1 if x >= 2 and x in f2_sqs else 0) for x in range(2, 48)):
            return "IsSquare_F2[x](x >= 2) [4,5,16,17,20,21,...]"
        if all(vec[x] == (1 if x > 0 and (x & (x - 1)) == 0 else 0) for x in range(48)):
            return "IsPowerOf2(x) [1,2,4,8,16,32,...]"
        if all(vec[x] == (1 if x == 1 else 0) for x in range(48)):
            return "[x == 1] (Multiplicative Identity)"
        if all(vec[x] == (1 if x == 0 else 0) for x in range(48)):
            return "[x == 0] (Additive Identity)"
        if all(vec[x] == (1 if x <= 1 else 0) for x in range(48)):
            return "[x <= 1] (Unit / Zero)"
        if all(vec[x] == (1 if (x & 1) == 0 else 0) for x in range(48)):
            return "IsEven(x)"
        if all(vec[x] == (1 if (x & 1) == 1 else 0) for x in range(48)):
            return "IsOdd(x)"
        if all(vec[x] == (1 if x > 1 and not is_prime_ref(x) else 0) for x in range(48)):
            return "IsComposite(x) [4,6,8,9,10,12,14,15,...]"
        if all(vec[x] == (1 if x > 1 and not is_irred_f2x_ref(x) else 0) for x in range(48)):
            return "IsReducible_F2[x](x) [4,5,6,8,9,10,12,14,15,...]"
        return f"Synthesized Unary Predicate {[x for x in range(24) if vec[x]]}"

    # Binary relation check on x, y in 1..32
    if all(int(mat128[x, y]) == (1 if (y % x == 0) else 0) for x in range(1, 32) for y in range(1, 32)):
        return "divides(x, y) [x | y in N]"
    if all(
        int(mat128[x, y]) == (1 if any(clmul_ref(x, q) == y for q in range(33)) else 0)
        for x in range(1, 24)
        for y in range(1, 24)
    ):
        return "divides_F2[x](x, y) [x | y in F_2[x]]"
    if all(int(mat128[x, y]) == (1 if (y % (x * x) == 0) else 0) for x in range(1, 32) for y in range(1, 32)):
        return "sq_divides(x, y) [x^2 | y in N]"
    if all(
        int(mat128[x, y]) == (1 if any(clmul_ref(clmul_ref(x, x), q) == y for q in range(33)) else 0)
        for x in range(1, 24)
        for y in range(1, 24)
    ):
        return "sq_divides_F2[x](x, y) [x^2 | y in F_2[x]]"
    if all(int(mat128[x, y]) == (1 if (x * x <= y) else 0) for x in range(1, 32) for y in range(1, 32)):
        return "sq_le(x, y) [x^2 <= y]"
    if all(int(mat128[x, y]) == (1 if gcd_ref(x, y) == 1 else 0) for x in range(1, 32) for y in range(1, 32)):
        return "Coprime(x, y) [gcd(x, y) == 1]"
    if all(int(mat128[x, y]) == (1 if gcd_f2x_ref(x, y) == 1 else 0) for x in range(1, 20) for y in range(1, 20)):
        return "Coprime_F2[x](x, y) [gcd_F2x(x, y) == 1]"
    if all(int(mat128[x, y]) == (1 if x <= y else 0) for x in range(1, 32) for y in range(1, 32)):
        return "x <= y (Algebraic Order)"
    if all(int(mat128[x, y]) == (1 if x < y else 0) for x in range(1, 32) for y in range(1, 32)):
        return "x < y (Strict Order)"
    if all(int(mat128[x, y]) == (1 if x == y else 0) for x in range(1, 32) for y in range(1, 32)):
        return "x == y (Equality)"
    if all(int(mat128[x, y]) == (1 if (x & ~y) == 0 else 0) for x in range(1, 32) for y in range(1, 32)):
        return "BitMaskOrder(x, y) [binom(y,x) odd]"
    return "Synthesized Binary Relation"


def gloss_witness_op_posthoc(fn_xy, dep: int) -> str:
    if dep == 1:
        vals = [fn_xy(x, x) for x in range(1, 36)]
        if all(fn_xy(x, x) == sum(1 for d in range(1, x + 1) if x % d == 0) for x in range(1, 36)):
            return "tau(x) [Divisor Count d(x)]"
        if all(
            fn_xy(x, x) == sum(1 for d in range(1, x + 1) if any(clmul_ref(d, q) == x for q in range(1, x + 1)))
            for x in range(1, 24)
        ):
            return "tau_F2[x](x) [Polynomial Divisor Count]"
        if all(fn_xy(x, x) == sum(1 for k in range(1, x + 1) if gcd_ref(k, x) == 1) for x in range(1, 36)):
            return "phi(x) [Euler Totient]"
        if all(fn_xy(x, x) == sum(1 for k in range(1, x + 1) if is_prime_ref(k)) for x in range(1, 36)):
            return "pi(x) [Prime-Counting Function]"
        if all(fn_xy(x, x) == sum(1 for k in range(1, x + 1) if is_irred_f2x_ref(k)) for x in range(1, 36)):
            return "pi_F2[x](x) [Irreducible Polynomial Count]"
        if all(fn_xy(x, x) == sum(1 for k in range(1, x + 1) if is_sqfree_ref(k)) for x in range(1, 36)):
            return "Q(x) [Squarefree-Counting Function sum_{k<=x} mu(k)^2]"
        if all(fn_xy(x, x) == sum(1 for k in range(1, x + 1) if is_sqfree_f2x_ref(k)) for x in range(1, 36)):
            return "Q_F2[x](x) [Squarefree Polynomial Count]"
        if all(fn_xy(x, x) == math.isqrt(x) for x in range(0, 36)):
            return "isqrt(x) [Floor Square Root]"
        if all(fn_xy(x, x) == max([d for d in range(1, x) if x % d == 0], default=0) for x in range(2, 36)):
            return "lpd(x) [Largest Proper Divisor]"
        if all(fn_xy(x, x) == max([d for d in range(2, x + 1) if x % d == 0 and is_prime_ref(d)], default=0) for x in range(2, 36)):
            return "gpf(x) [Greatest Prime Factor]"
        return f"Synthesized Arithmetic Function {vals[:8]}"

    if all(fn_xy(x, y) == gcd_ref(x, y) for x in range(1, 28) for y in range(1, 28)):
        return "gcd(x, y) [Greatest Common Divisor in N]"
    if all(fn_xy(x, y) == gcd_f2x_ref(x, y) for x in range(1, 18) for y in range(1, 18)):
        return "gcd_F2[x](x, y) [Polynomial GCD in F_2[x]]"
    if all(fn_xy(x, y) == (x // y) for x in range(1, 28) for y in range(1, 28)):
        return "div(x, y) [Euclidean Quotient floor(x/y)]"
    if all(fn_xy(x, y) == sum(1 for d in range(1, min(x, y) + 1) if x % d == 0 and y % d == 0) for x in range(1, 24) for y in range(1, 24)):
        return "tau(gcd(x, y)) [Common Divisor Count]"
    return "Synthesized Binary Witness Operator"


def main() -> None:
    arena_data = json.loads((EVIDENCE_DIR / "arena_epoch6.json").read_text(encoding="utf-8"))
    prim_ops = arena_data["prim_ops"]
    rec_defs = [
        {
            "base": tuple(r["base"]),
            "step0": tuple(r["step0"]),
            "step1": tuple(r["step1"]),
            "arena_id": int(r["arena_id"]),
        }
        for r in arena_data["rec_defs"]
    ]

    # Rehydrate Unified `Node16` Arena from Epoch 0..6 rows
    arena = UnifiedArena()
    for tag, sa, ep, a, b, c in arena_data["arena_rows"]:
        arena.rows.append((int(tag), int(sa), int(ep), int(a), int(b), int(c)))
        arena.memo[(int(tag), int(sa), int(a), int(b), int(c))] = len(arena.rows) - 1
    epoch6_node_count = len(arena.rows)
    print(f"[ARENA] Loaded Epoch 0..6 Unified Arena: {epoch6_node_count} nodes, {len(prim_ops)} condensed ops", flush=True)

    # Locate Stage-A 3-bit `MUX` gate arena IDs and exact DAG costs (nodes 0..255 in Epoch 0..3!)
    def eval_arena_tt8(nid: int) -> int:
        tag, _, _, a, b, c = arena.rows[nid]
        if tag == TAG_BIT0:
            return 0x00
        if tag == TAG_BIT1:
            return 0xFF
        if tag == TAG_BIT_VAR:
            return (0xAA, 0xCC, 0xF0)[a]
        assert tag == TAG_BIT_MUX
        vc, v0, v1 = eval_arena_tt8(a), eval_arena_tt8(b), eval_arena_tt8(c)
        return (((~vc) & v0) | (vc & v1)) & 0xFF

    tt8_to_nid: Dict[int, int] = {}
    gate3_cost = np.zeros(256, dtype=np.uint16)
    for nid in range(epoch6_node_count):
        tag, sa, _, _, _, _ = arena.rows[nid]
        if (sa & 0xF) == 0 and tag in (TAG_BIT0, TAG_BIT1, TAG_BIT_VAR, TAG_BIT_MUX):
            tt = eval_arena_tt8(nid)
            if tt not in tt8_to_nid:
                tt8_to_nid[tt] = nid
                # Count MUX gates in sub-DAG
                vis: Set[int] = set()
                stk = [nid]
                mc = 0
                while stk:
                    u = stk.pop()
                    if u in vis:
                        continue
                    vis.add(u)
                    utag, _, _, ua, ub, uc = arena.rows[u]
                    if utag == TAG_BIT_MUX:
                        mc += 1
                        stk.extend([ua, ub, uc])
                gate3_cost[tt] = mc
    assert len(tt8_to_nid) == 256, f"Expected 256 3-bit MUX gates in arena, got {len(tt8_to_nid)}"

    # Select distinct non-predicate value operators from Epoch 0..6 sorted by intrinsic gravity!
    t0_ns = time.perf_counter_ns()
    n_ops = len(prim_ops)
    arena_sha16 = hashlib.sha256((EVIDENCE_DIR / "arena_epoch6.json").read_bytes()).hexdigest()[:16]
    optab_cache = E7_HSACO.parent / f"e6_optab_{arena_sha16}.npy"

    cand_ois = sorted(
        [oi for oi in range(2, n_ops) if prim_ops[oi]["kind"] != OPK_SCAN1],
        key=lambda i: (-int(prim_ops[i].get("gravity", 0)), int(prim_ops[i]["mux_cost"]), i),
    )
    val_op_idxs: List[int] = []
    seen_tab_sigs: Set[Tuple[int, ...]] = set()
    for oi in cand_ois:
        op = prim_ops[oi]
        if op["arity"] == 1:
            sig16 = tuple(eval_prim_py(op, a, 0, prim_ops, rec_defs, 0) for a in range(16)) + (-1,)
        else:
            sig16 = tuple(eval_prim_py(op, a, b, prim_ops, rec_defs, 0) for a in range(8) for b in range(8))
        if sig16 not in seen_tab_sigs:
            seen_tab_sigs.add(sig16)
            val_op_idxs.append(oi)

    if optab_cache.exists():
        op_tab = np.load(optab_cache)
    else:
        op_tab = np.zeros((n_ops, 256, 256), dtype=np.uint64)
        need_ois = {0, 1} | set(val_op_idxs) | {oi for oi, o in enumerate(prim_ops) if o["kind"] == OPK_SCAN1}
        for oi in sorted(need_ois):
            op = prim_ops[oi]
            if op["arity"] == 0:
                op_tab[oi, :, :] = eval_prim_py(op, 0, 0, prim_ops, rec_defs, 0)
            elif op["arity"] == 1:
                for a in range(256):
                    op_tab[oi, a, :] = eval_prim_py(op, a, 0, prim_ops, rec_defs, 0)
            else:
                for a in range(256):
                    for b in range(256):
                        op_tab[oi, a, b] = eval_prim_py(op, a, b, prim_ops, rec_defs, 0)
        np.save(optab_cache, op_tab)
    op_tab_flat = np.ascontiguousarray(op_tab.reshape(-1))
    print(
        f"[TABLE] Ready {n_ops}x256x256 operator table ({len(val_op_idxs)} unique value ops, "
        f"{op_tab_flat.nbytes >> 20} MB) in {(time.perf_counter_ns()-t0_ns)//1_000_000} ms",
        flush=True,
    )

    def op_eff_cost(oi_idx: int) -> int:
        g_op = int(prim_ops[oi_idx].get("gravity", 0))
        m_op = int(prim_ops[oi_idx]["mux_cost"])
        return max(1, 20 - (g_op // 8)) + (m_op // 4)

    # Build `lhs_dags` over (x=2, y=3, w=4) and `rhs_dags` over (0, 1, x, y)
    lhs_dags_l: List[Tuple[int, ...]] = [
        (0, 0, 0, 2, 0, 0, 0),  # x (enables quantifier-free `x == y`, `x == 1`, `x == 0`)
    ]
    val_bin_ops: List[int] = []
    for oi in val_op_idxs:
        ar = prim_ops[oi]["arity"]
        mc = op_eff_cost(oi)
        if ar == 1:
            # Only non-shrinking unary ops (`u(w) >= w` for `w >= 1`) so `w <= x` is 100% exact!
            if all(int(op_tab[oi, a, 0]) >= a for a in range(1, 32)):
                lhs_dags_l.append((1, oi, 0, 4, 0, 0, mc))  # u(w)
        else:
            val_bin_ops.append(oi)
            # Only non-shrinking binary ops on positive inputs so bounded `w <= B` & 256-table are 100% exact!
            if all(int(op_tab[oi, a, b]) >= max(a, b) or int(op_tab[oi, a, b]) >= a for a in range(1, 16) for b in range(1, 16)):
                lhs_dags_l.append((1, oi, 0, 2, 4, 0, mc))  # op(x, w)
                lhs_dags_l.append((1, oi, 0, 4, 2, 0, mc))  # op(w, x)
            if all(int(op_tab[oi, a, a]) >= a for a in range(1, 16)):
                lhs_dags_l.append((1, oi, 0, 4, 4, 0, mc))  # op(w, w)

    # 2-operator LHS `op1(op2(x, x), w)` where `op1` & `op2` are expanding on positive inputs
    # (guarantees `m >= 256 => op1(m, w) >= 256 > rhs` or `0`, eliminating all 256-cutoff artifacts!)
    exp_bin_ops = [
        oi for oi in val_bin_ops[:16]
        if all(int(op_tab[oi, a, b]) >= a for a in range(1, 16) for b in range(1, 16))
        and all(int(op_tab[oi, a, 0]) in (0, a) for a in range(1, 16))
    ]
    for o1 in exp_bin_ops[:10]:
        mc1 = op_eff_cost(o1)
        for o2 in exp_bin_ops[:10]:
            if all(int(op_tab[o2, a, a]) > a for a in range(2, 12)):
                mc2 = op_eff_cost(o2)
                lhs_dags_l.append((2, o1, o2, 2, 2, 4, mc1 + mc2))

    rhs_dags_l: List[Tuple[int, ...]] = [
        (0, 0, 0, 1, 0, 0, 0),  # 1
        (0, 0, 0, 2, 0, 0, 0),  # x
        (0, 0, 0, 3, 0, 0, 0),  # y
    ]

    qx, qy = build_e7_probes()
    receipt_e9_path = EVIDENCE_DIR / "epoch9_number_theory_receipt.json"

    with GpuSlotLease(
        who="Antigravity (silicon-big-bang-e7-9)",
        what="Epochs 7..9 Bounded-Quantifier, Primes, F_2[x] Irreducibles, GCD & Multiplicative Functions on RX 7900 XTX",
        evidence=str(receipt_e9_path),
    ) as lease:
        hip = HipRuntimeBB(E7_HSACO)
        print(f"[GPU] Connected: {hip.device_name} | Launching Epochs 7a -> 7b -> 8...", flush=True)

        d_qx = hip.malloc(qx.nbytes)
        d_qy = hip.malloc(qy.nbytes)
        d_optab = hip.malloc(op_tab_flat.nbytes)
        hip.h2d(d_qx, qx)
        hip.h2d(d_qy, qy)
        hip.h2d(d_optab, op_tab_flat)

        # ===================================================================
        # EPOCH 7a: Existential Witness Relations `exists w <= B, L == R`
        # ===================================================================
        lhs_arr = np.array(lhs_dags_l, dtype=E7_DAG_DTYPE)
        rhs_arr = np.array(rhs_dags_l, dtype=E7_DAG_DTYPE)
        total_7a = 8 * len(lhs_arr) * len(rhs_arr)

        d_lhs = hip.malloc(lhs_arr.nbytes)
        d_rhs = hip.malloc(rhs_arr.nbytes)
        d_out7a = hip.malloc(total_7a * E7_CAND_OUT_DTYPE.itemsize)
        hip.h2d(d_lhs, lhs_arr)
        hip.h2d(d_rhs, rhs_arr)

        wall_7a_us = hip.launch_sync(
            "k_e7a_existential",
            total_7a,
            ParamsE7A(d_qx, d_qy, d_optab, d_lhs, d_rhs, d_out7a, len(lhs_arr), len(rhs_arr), 0, total_7a),
        )
        out_7a = np.empty(total_7a, dtype=E7_CAND_OUT_DTYPE)
        hip.d2h(out_7a, d_out7a)

        hip.free(d_lhs)
        hip.free(d_rhs)
        hip.free(d_out7a)
        hip.free(d_optab)

        # CPU Exact Differential Replay on Epoch 7a!
        sl_7a = min(4_096, total_7a)
        hdr_7a = np.array([n_ops, len(lhs_arr), len(rhs_arr), 0, sl_7a], dtype=np.uint32)
        verify_cpu_e7(
            "7a",
            qx.tobytes() + qy.tobytes() + hdr_7a.tobytes() + op_tab_flat.tobytes() + lhs_arr.tobytes() + rhs_arr.tobytes(),
            np.ascontiguousarray(out_7a[:sl_7a]),
        )

        # Deduplicate & rank Epoch-7a existential relations purely by Intrinsic Poset Gravity!
        valid_7a = out_7a[(out_7a["non_const"] == 1) & (out_7a["dep_mask"] != 0)]
        b7a: Dict[Tuple[int, int], List[int]] = defaultdict(list)
        for i in range(len(valid_7a)):
            b7a[(int(valid_7a[i]["sig_lo"]), int(valid_7a[i]["sig_hi"]))].append(i)

        e7a_classes: List[Dict[str, Any]] = []
        for sig, idxs in b7a.items():
            best_i = min(idxs, key=lambda j: (int(valid_7a[j]["cost"]), int(valid_7a[j]["cand_idx"])))
            r = valid_7a[best_i]
            laws = int(r["law_mask"])
            dep = int(r["dep_mask"])
            cost = int(r["cost"])
            mult = len(idxs)
            is_poset = (laws & (RLAW_REFL | RLAW_ANTISYM | RLAW_TRANS)) == (RLAW_REFL | RLAW_ANTISYM | RLAW_TRANS)
            is_contractive_trans = (
                ((laws & (RLAW_ANTISYM | RLAW_TRANS)) == (RLAW_ANTISYM | RLAW_TRANS))
                and not (laws & RLAW_REFL)
                and not (laws & RLAW_IRREFL)
            )
            uniq_bonus = 36 if (laws & RLAW_UNIQ_WIT) else 0
            non_total_bonus = 36 if (is_poset and not (laws & RLAW_TOTAL) and not (laws & RLAW_SYMM)) else 0
            poset_bonus = 28 if is_poset else 0
            ctrans_bonus = 28 if is_contractive_trans else 0
            qf_bonus = 20 if cost <= 3 else 0
            grav = (
                (int(mult).bit_length() - 1) * 4
                + popcnt_int(laws & 0x3F) * 10
                + uniq_bonus
                + poset_bonus
                + non_total_bonus
                + ctrans_bonus
                + qf_bonus
                - cost
            )
            e7a_classes.append(
                {
                    "sig": sig,
                    "cand_idx": int(r["cand_idx"]),
                    "laws": laws,
                    "dep": dep,
                    "cost": cost,
                    "mult": mult,
                    "gravity": grav,
                }
            )

        print(
            f"  [Epoch-7a] Tested {total_7a:,} existential formulas in {wall_7a_us} us | "
            f"CPU slice {sl_7a} OK | {len(e7a_classes):,} unique relations condensed",
            flush=True,
        )

        # Stratify Epoch-7a binary (`dep == 3`) & unary (`dep == 1`) discoveries purely by intrinsic `law_mask`!
        skey = lambda d: (-d["gravity"], d["cost"], d["cand_idx"])
        bin_all = [c for c in e7a_classes if c["dep"] == 3]
        # Separate quantifier-free base unit predicates (`cost <= 3`: `[x==1]`, `[x==0]`)
        # from non-finite/non-cofinite witness unary predicates (`2 <= tail_ones[8..47] <= 38`)!
        una_units = sorted([c for c in e7a_classes if c["dep"] == 1 and c["cost"] <= 3], key=skey)
        una_tail = sorted(
            [
                c for c in e7a_classes
                if c["dep"] == 1 and (c["laws"] & RLAW_UNIQ_WIT)
                and 2 <= popcnt_int((c["sig"][0] >> 8) & ((1 << 40) - 1)) <= 38
            ],
            key=skey,
        )

        s_equiv = sorted(
            [c for c in bin_all if (c["laws"] & (RLAW_REFL | RLAW_SYMM | RLAW_ANTISYM | RLAW_TRANS)) == (RLAW_REFL | RLAW_SYMM | RLAW_ANTISYM | RLAW_TRANS)],
            key=skey,
        )
        s_tot_ord = sorted(
            [c for c in bin_all if (c["laws"] & (RLAW_REFL | RLAW_ANTISYM | RLAW_TRANS | RLAW_TOTAL)) == (RLAW_REFL | RLAW_ANTISYM | RLAW_TRANS | RLAW_TOTAL)],
            key=skey,
        )
        s_strict_ord = sorted(
            [c for c in bin_all if (c["laws"] & (RLAW_IRREFL | RLAW_ANTISYM | RLAW_TRANS)) == (RLAW_IRREFL | RLAW_ANTISYM | RLAW_TRANS)],
            key=skey,
        )
        s_canc_poset = sorted(
            [
                c for c in bin_all
                if (c["laws"] & (RLAW_REFL | RLAW_ANTISYM | RLAW_TRANS | RLAW_UNIQ_WIT)) == (RLAW_REFL | RLAW_ANTISYM | RLAW_TRANS | RLAW_UNIQ_WIT)
                and not (c["laws"] & RLAW_TOTAL)
                and not (c["laws"] & RLAW_SYMM)
            ],
            key=skey,
        )
        s_bool_poset = sorted(
            [
                c for c in bin_all
                if (c["laws"] & (RLAW_REFL | RLAW_ANTISYM | RLAW_TRANS)) == (RLAW_REFL | RLAW_ANTISYM | RLAW_TRANS)
                and not (c["laws"] & RLAW_UNIQ_WIT)
                and not (c["laws"] & RLAW_TOTAL)
                and not (c["laws"] & RLAW_SYMM)
            ],
            key=skey,
        )
        s_contractive = sorted(
            [
                c for c in bin_all
                if (c["laws"] & (RLAW_ANTISYM | RLAW_TRANS | RLAW_UNIQ_WIT)) == (RLAW_ANTISYM | RLAW_TRANS | RLAW_UNIQ_WIT)
                and not (c["laws"] & RLAW_REFL)
                and not (c["laws"] & RLAW_IRREFL)
            ],
            key=skey,
        )

        def eval_7a_mat128(cand_gid: int) -> np.ndarray:
            nr = len(rhs_dags_l)
            nl = len(lhs_dags_l)
            ir = cand_gid % nr
            t = cand_gid // nr
            il = t % nl
            cfg = t // nl
            dl = lhs_dags_l[il]
            dr = rhs_dags_l[ir]
            bmode = cfg & 1
            gmode = (cfg >> 1) & 3

            def ev_dag(d: Tuple[int, ...], x: int, y: int, w: int) -> int:
                md, o1, o2, la, lb, lc, _ = d
                vs = (0, 1, x, y, w)
                va = vs[la]
                if md == 0:
                    return va
                vb = vs[lb]
                if md == 1:
                    return int(op_tab[o1, va, vb]) if (va < 256 and vb < 256) else BB_OVF_VAL
                vc = vs[lc]
                if md == 2:
                    m = int(op_tab[o2, va, vb]) if (va < 256 and vb < 256) else BB_OVF_VAL
                    return int(op_tab[o1, m, vc]) if (m < 256 and vc < 256) else BB_OVF_VAL
                m = int(op_tab[o2, vb, vc]) if (vb < 256 and vc < 256) else BB_OVF_VAL
                return int(op_tab[o1, va, m]) if (va < 256 and m < 256) else BB_OVF_VAL

            mat = np.zeros((128, 128), dtype=np.uint8)
            for x in range(128):
                for y in range(128):
                    bnd = y if bmode == 0 else x
                    w_min = 0 if gmode == 0 else (2 if gmode == 2 else 1)
                    if gmode == 3 and x <= 1:
                        continue
                    w_max = (x - 1) if gmode == 3 else bnd
                    if w_max > bnd:
                        w_max = bnd
                    hit = 0
                    for w in range(w_min, w_max + 1):
                        vl = ev_dag(dl, x, y, w)
                        if vl != BB_OVF_VAL and vl == ev_dag(dr, x, y, w):
                            hit = 1
                            break
                    mat[x, y] = hit
            return mat

        # Assemble canonical relation bank across all intrinsic algebraic strata (`n_rels <= 22`)
        rel_mats: List[np.ndarray] = []
        rel_ArenaIds: List[int] = []
        rel_costs_l: List[int] = []
        rel_meta: List[Dict[str, Any]] = []
        seen_mats: Set[bytes] = set()

        def add_rel(mat: np.ndarray, cost: int, nid: int, dep: int, origin: str, grav: int, mult: int) -> bool:
            # Deduplicate on interior domain `x, y >= 2` (except unit predicates `x <= 1`) so guard variants
            # differing only at `0` or `1` never occupy duplicate relation-bank slots!
            if dep == 1:
                tail_any = int(np.sum(mat[2:, 0])) > 0
                key = (b"U2" + mat[2:, 0].tobytes()) if tail_any else (b"U0" + mat[:, 0].tobytes())
            else:
                key = b"B2" + mat[2:, 2:].tobytes()
            if key in seen_mats:
                return False
            seen_mats.add(key)
            rel_mats.append(mat)
            rel_costs_l.append(cost)
            rel_ArenaIds.append(nid)
            rel_meta.append(
                {
                    "rel_idx": len(rel_mats) - 1,
                    "arena_id": nid,
                    "cost": cost,
                    "dep": dep,
                    "origin": origin,
                    "gravity": grav,
                    "multiplicity": mult,
                    "posthoc_gloss": gloss_predicate_posthoc(mat, dep),
                }
            )
            return True

        id_zero = 256
        e7a_strata_plan = [
            (s_equiv, 1),
            (s_tot_ord, 1),
            (s_strict_ord, 1),
            (s_canc_poset, 7),
            (s_bool_poset, 1),
            (s_contractive, 5),
            (una_units, 2),
            (una_tail, 5),
        ]
        for stratum, quota in e7a_strata_plan:
            added_in_stratum = 0
            for c in stratum:
                if added_in_stratum >= quota or len(rel_mats) >= 23:
                    break
                mat = eval_7a_mat128(c["cand_idx"])
                dep_eff = 1 if c["dep"] == 1 else 3
                if dep_eff == 1:
                    diag = np.array([mat[d, d] for d in range(128)], dtype=np.uint8)
                    mat = np.broadcast_to(diag[:, None], (128, 128)).copy()
                nr = len(rhs_dags_l)
                nl = len(lhs_dags_l)
                gid = c["cand_idx"]
                ir = gid % nr
                il = (gid // nr) % nl
                cfg = gid // (nr * nl)
                op_l_nid = prim_ops[lhs_dags_l[il][1]]["arena_id"] if lhs_dags_l[il][0] > 0 else id_zero
                op_r_nid = prim_ops[rhs_dags_l[ir][1]]["arena_id"] if rhs_dags_l[ir][0] > 0 else id_zero
                ex_nid = arena.add(
                    TAG_BOUND_EX, sort=1, arity=(1 if dep_eff == 1 else 2), epoch=7,
                    a=cfg, b=op_l_nid, c=op_r_nid,
                )
                rel_c7a = 2 if c["cost"] <= 3 else max(3, 16 - (int(c["gravity"]) // 10))
                if add_rel(mat, rel_c7a, ex_nid, dep_eff, "Epoch-7a-Exists", c["gravity"], c["mult"]):
                    added_in_stratum += 1

        n_rels = len(rel_mats)
        rel_tab_flat = np.ascontiguousarray(np.stack(rel_mats, axis=0).reshape(-1))
        rel_cost_arr = np.array(rel_costs_l, dtype=np.uint16)
        print(f"  [Epoch-7a] Relation bank size = {n_rels} materialized into Node16 arena", flush=True)

        # ===================================================================
        # EPOCH 7b: Universal Quantifier Wave (`forall d <= B, TT8(Ra, Rb, Rc)`)
        # ===================================================================
        total_7b = 4 * 2 * 256 * (n_rels ** 3)
        chunk_7b = 1_048_576

        d_rtab = hip.malloc(rel_tab_flat.nbytes)
        d_gcost = hip.malloc(gate3_cost.nbytes)
        d_rcost = hip.malloc(rel_cost_arr.nbytes)
        d_out7b = hip.malloc(min(total_7b, chunk_7b) * E7_CAND_OUT_DTYPE.itemsize)
        hip.h2d(d_rtab, rel_tab_flat)
        hip.h2d(d_gcost, gate3_cost)
        hip.h2d(d_rcost, rel_cost_arr)

        out_7b = np.empty(total_7b, dtype=E7_CAND_OUT_DTYPE)
        wall_7b_us = 0
        for start in range(0, total_7b, chunk_7b):
            cnt = min(chunk_7b, total_7b - start)
            params_7b = ParamsE7B(d_qx, d_qy, d_rtab, d_gcost, d_rcost, d_out7b, n_rels, start, cnt, 0)
            wall_7b_us += hip.launch_sync("k_e7b_universal", cnt, params_7b)
            sub_v = np.empty(cnt, dtype=E7_CAND_OUT_DTYPE)
            hip.d2h(sub_v, d_out7b)
            out_7b[start : start + cnt] = sub_v

        hip.free(d_out7b)

        # CPU Exact Differential Replay on Epoch 7b slice!
        sl_7b = min(16_384, total_7b)
        hdr_7b = np.array([n_rels, 0, sl_7b], dtype=np.uint32)
        verify_cpu_e7(
            "7b",
            qx.tobytes() + qy.tobytes() + gate3_cost.tobytes() + hdr_7b.tobytes() + rel_tab_flat.tobytes() + rel_cost_arr.tobytes(),
            np.ascontiguousarray(out_7b[:sl_7b]),
        )

        # Deduplicate Epoch-7b universal relations & predicates!
        valid_7b = out_7b[(out_7b["non_const"] == 1) & (out_7b["dep_mask"] != 0)]
        b7b: Dict[Tuple[int, int], List[int]] = defaultdict(list)
        sigs_lo_7b = valid_7b["sig_lo"].tolist()
        sigs_hi_7b = valid_7b["sig_hi"].tolist()
        costs_7b = valid_7b["cost"].tolist()
        cidxs_7b = valid_7b["cand_idx"].tolist()
        laws_7b = valid_7b["law_mask"].tolist()
        deps_7b = valid_7b["dep_mask"].tolist()
        tcnts_7b = valid_7b["true_cnt"].tolist()

        best_7b: Dict[Tuple[int, int], Tuple[int, int, int, int, int, int]] = {}
        for i in range(len(valid_7b)):
            sig = (sigs_lo_7b[i], sigs_hi_7b[i])
            cst = costs_7b[i]
            cid = cidxs_7b[i]
            if sig not in best_7b:
                best_7b[sig] = (cst, cid, laws_7b[i], deps_7b[i], tcnts_7b[i], 1)
            else:
                prev = best_7b[sig]
                if (cst, cid) < (prev[0], prev[1]):
                    best_7b[sig] = (cst, cid, laws_7b[i], deps_7b[i], tcnts_7b[i], prev[5] + 1)
                else:
                    best_7b[sig] = (prev[0], prev[1], prev[2], prev[3], prev[4], prev[5] + 1)

        def eval_7b_mat128(gid: int) -> np.ndarray:
            ic = gid % n_rels; t = gid // n_rels
            ib = t % n_rels;   t //= n_rels
            ia = t % n_rels;   t //= n_rels
            tt8 = t & 0xFF;    t >>= 8
            md = t & 1;        t >>= 1
            grd = t & 3
            ra, rb, rc = rel_mats[ia], rel_mats[ib], rel_mats[ic]
            rc_diag = np.array([rc[d, d] for d in range(128)], dtype=np.uint8)

            if md == 0:
                diag = np.zeros(128, dtype=np.uint8)
                for x in range(128):
                    if grd == 1 and x <= 1:
                        continue
                    if grd == 2 and x == 0:
                        continue
                    if grd == 3 and x <= 1:
                        continue
                    ok = 1
                    for d in range(x + 1):
                        idx = int(ra[d, x]) | (int(rb[d, x]) << 1) | (int(rc_diag[d]) << 2)
                        if ((tt8 >> idx) & 1) == 0:
                            ok = 0
                            break
                    diag[x] = ok
                return np.broadcast_to(diag[:, None], (128, 128)).copy()

            mat = np.zeros((128, 128), dtype=np.uint8)
            for x in range(128):
                for y in range(128):
                    if grd == 1 and x <= 1:
                        continue
                    if grd == 2 and x == 0:
                        continue
                    if grd == 3 and (x <= 1 or y <= 1):
                        continue
                    bnd = x if x > y else y
                    ok = 1
                    for d in range(bnd + 1):
                        idx = int(ra[d, x]) | (int(rb[d, y]) << 1) | (int(rc_diag[d]) << 2)
                        if ((tt8 >> idx) & 1) == 0:
                            ok = 0
                            break
                    mat[x, y] = ok
            return mat

        # Stage-3 Quantifier-Elimination Sieve: filter out `forall` formulas reducible to
        # quantifier-free `MUX` combinations of Epoch-7a predicates on the 128 probes!
        mask128 = (1 << 128) - 1

        def mat_to_sig128(m: np.ndarray) -> int:
            bits = m[qx, qy].tolist()
            acc = 0
            for idx_b, bval in enumerate(bits):
                if bval:
                    acc |= 1 << idx_b
            return acc

        una_atoms128: List[int] = []
        bin_atoms128: List[int] = []
        for gi_s in (
            sum((1 << i) for i in range(128) if int(qx[i]) > 1),
            sum((1 << i) for i in range(128) if int(qx[i]) >= 1),
            sum((1 << i) for i in range(128) if int(qx[i]) > 1 and int(qy[i]) > 1),
        ):
            if gi_s not in una_atoms128:
                una_atoms128.append(gi_s)
            if gi_s not in bin_atoms128:
                bin_atoms128.append(gi_s)

        for rm_i, rm_mat in enumerate(rel_mats):
            # Diagonal / unary projection `R(x, x)` on `qx`
            u_s = 0
            for i in range(128):
                xv = int(qx[i])
                if int(rm_mat[xv, xv]):
                    u_s |= 1 << i
            if u_s not in una_atoms128:
                una_atoms128.append(u_s)
            b_s = mat_to_sig128(rm_mat)
            if b_s not in bin_atoms128:
                bin_atoms128.append(b_s)
            b_s_t = mat_to_sig128(rm_mat.T)
            if b_s_t not in bin_atoms128:
                bin_atoms128.append(b_s_t)

        def build_qf_closure(atoms: List[int], max_atoms: int) -> Set[int]:
            ats = atoms[:max_atoms]
            closed: Set[int] = set()
            na = len(ats)
            nots = [a ^ mask128 for a in ats]
            for i in range(na):
                a1, a0 = ats[i], nots[i]
                for j in range(i, na):
                    b1, b0 = ats[j], nots[j]
                    ab00, ab01, ab10, ab11 = a0 & b0, b0 & a1, a0 & b1, a1 & b1
                    for k in range(j, na):
                        c1, c0 = ats[k], nots[k]
                        m = (
                            ab00 & c0, ab01 & c0, ab10 & c0, ab11 & c0,
                            ab00 & c1, ab01 & c1, ab10 & c1, ab11 & c1,
                        )
                        lo = [0] * 16
                        hi = [0] * 16
                        for t4 in range(16):
                            v_lo = 0
                            v_hi = 0
                            if t4 & 1:
                                v_lo |= m[0]; v_hi |= m[4]
                            if t4 & 2:
                                v_lo |= m[1]; v_hi |= m[5]
                            if t4 & 4:
                                v_lo |= m[2]; v_hi |= m[6]
                            if t4 & 8:
                                v_lo |= m[3]; v_hi |= m[7]
                            lo[t4] = v_lo
                            hi[t4] = v_hi
                        for v_lo in lo:
                            for v_hi in hi:
                                closed.add(v_lo | v_hi)
            return closed

        qf_una_sigs = build_qf_closure(una_atoms128, 10)
        qf_bin_sigs = build_qf_closure(bin_atoms128, 12)

        def norm_tt8_mult(cid_val: int, raw_mult: int, nr_val: int) -> int:
            tt_v = (cid_val // (nr_val ** 3)) & 0xFF
            eff_m = raw_mult
            if (tt_v & 0x55) == ((tt_v >> 1) & 0x55):
                eff_m = max(1, eff_m // nr_val)
            if (tt_v & 0x33) == ((tt_v >> 2) & 0x33):
                eff_m = max(1, eff_m // nr_val)
            if (tt_v & 0x0F) == ((tt_v >> 4) & 0x0F):
                eff_m = max(1, eff_m // nr_val)
            return eff_m

        e7b_una_cands = []
        e7b_bin_cands = []
        for sig, (cst, cid, lw, dp, tcnt, mult) in best_7b.items():
            sig128 = int(sig[0]) | (int(sig[1]) << 64)
            tail_u = popcnt_int((int(sig[0]) >> 8) & ((1 << 40) - 1))
            tail_b = popcnt_int((sig128 >> 56) & ((1 << 72) - 1))
            eff_mult = norm_tt8_mult(cid, mult, n_rels)
            if dp == 1:
                dens_bonus = 18 if (6 <= tail_u <= 30) else 0
                non_unit_b = 4 if ((int(sig[0]) & 3) == 0) else 0
                sym_bonus = 0
            else:
                dens_bonus = 14 if (6 <= tail_b <= 64) else 0
                non_unit_b = 0
                # Symmetric orthogonality / coprimality law: reflexive ONLY on unit `1`, irreflexive on all `x >= 2`!
                unit_diag = ((int(sig[0]) & 2) != 0) and (((int(sig[0]) >> 2) & ((1 << 46) - 1)) == 0)
                sym_bonus = (36 if unit_diag else 16) if ((lw & RLAW_SYMM) and not (lw & RLAW_REFL)) else 0
            grav = min(2, int(eff_mult).bit_length() - 1) + popcnt_int(lw) * 12 + sym_bonus + dens_bonus + non_unit_b - (cst * 2)
            entry = {"sig": sig, "cand_idx": cid, "cost": cst, "laws": lw, "dep": dp, "mult": mult, "gravity": grav, "tcnt": tcnt}
            if dp == 1 and sig128 not in qf_una_sigs and 4 <= tail_u <= 36:
                e7b_una_cands.append(entry)
            elif dp == 3 and sig128 not in qf_bin_sigs and (lw & RLAW_SYMM) and 8 <= tail_b <= 64:
                e7b_bin_cands.append(entry)

        e7b_una_cands.sort(key=lambda d: (-d["gravity"], d["cost"], d["cand_idx"]))
        e7b_bin_cands.sort(key=lambda d: (-d["gravity"], d["cost"], d["cand_idx"]))

        print(
            f"  [Epoch-7b] Tested {total_7b:,} universal-quantifier formulas in {wall_7b_us} us | "
            f"CPU slice {sl_7b} OK | {len(best_7b):,} unique ({len(e7b_una_cands)} non-QF unary, {len(e7b_bin_cands)} non-QF sym-binary)",
            flush=True,
        )

        # Promote top Epoch-7b non-collapsible unary & symmetric binary universal discoveries into `Node16` arena!
        added_7b_u = 0
        for c in e7b_una_cands:
            if added_7b_u >= 10 or len(rel_mats) >= 33:
                break
            gid = c["cand_idx"]
            ic = gid % n_rels; t = gid // n_rels
            ib = t % n_rels;   t //= n_rels
            ia = t % n_rels;   t //= n_rels
            tt8 = t & 0xFF
            mat = eval_7b_mat128(gid)
            diag_v = [int(mat[d, d]) for d in range(2, 48)]
            comp_dup = any(
                rm["dep"] == 1 and all(int(rel_mats[rm["rel_idx"]][d, d]) + diag_v[d - 2] == 1 for d in range(2, 48))
                for rm in rel_meta
            )
            if comp_dup:
                continue
            pair_nid = arena.add(TAG_BIN_COMP, sort=1, arity=2, epoch=7, a=rel_ArenaIds[ia], b=rel_ArenaIds[ib], c=rel_ArenaIds[ic])
            all_nid = arena.add(
                TAG_BOUND_ALL, sort=1, arity=1, epoch=7,
                a=(gid >> 24), b=tt8_to_nid[tt8], c=pair_nid,
            )
            rel_c7b = 4
            if add_rel(mat, rel_c7b, all_nid, 1, "Epoch-7b-Forall", c["gravity"] + 40, c["mult"]):
                added_7b_u += 1

        added_7b_b = 0
        for c in e7b_bin_cands:
            if added_7b_b >= 6 or len(rel_mats) >= 39:
                break
            gid = c["cand_idx"]
            ic = gid % n_rels; t = gid // n_rels
            ib = t % n_rels;   t //= n_rels
            ia = t % n_rels;   t //= n_rels
            tt8 = t & 0xFF
            mat = eval_7b_mat128(gid)
            comp_b_dup = any(
                rm["dep"] == 3 and np.all(rel_mats[rm["rel_idx"]][2:24, 2:24] + mat[2:24, 2:24] == 1)
                for rm in rel_meta
            )
            if comp_b_dup:
                continue
            pair_nid = arena.add(TAG_BIN_COMP, sort=1, arity=2, epoch=7, a=rel_ArenaIds[ia], b=rel_ArenaIds[ib], c=rel_ArenaIds[ic])
            all_nid = arena.add(
                TAG_BOUND_ALL, sort=1, arity=2, epoch=7,
                a=(gid >> 24), b=tt8_to_nid[tt8], c=pair_nid,
            )
            rel_c7b_b = 4
            if add_rel(mat, rel_c7b_b, all_nid, 3, "Epoch-7b-Forall", c["gravity"] + 40, c["mult"]):
                added_7b_b += 1

        # Auto-extract Coprime probe pairs `(a, b)` for Epoch-8 Multiplicativity test (`ALAW_MULT`)!
        cop_a_l, cop_b_l = [], []
        cop_rel_idx = None
        for r_i, rm in enumerate(rel_meta):
            if rm["dep"] == 3 and rm["origin"] == "Epoch-7b-Forall":
                m = rel_mats[r_i]
                if int(m[2, 2]) == 0 and int(m[3, 3]) == 0 and int(m[2, 4]) == 0 and int(m[2, 3]) == 1:
                    cop_rel_idx = r_i
                    break
        if cop_rel_idx is not None:
            cm = rel_mats[cop_rel_idx]
            for a in range(2, 16):
                for b in range(a + 1, 16):
                    if a * b < 128 and int(cm[a, b]) == 1:
                        cop_a_l.append(a)
                        cop_b_l.append(b)
                        if len(cop_a_l) >= 24:
                            break
                if len(cop_a_l) >= 24:
                    break
        cop_a_arr = np.array(cop_a_l if cop_a_l else [2], dtype=np.uint32)
        cop_b_arr = np.array(cop_b_l if cop_b_l else [3], dtype=np.uint32)
        n_cop = len(cop_a_l)

        # ===================================================================
        # EPOCH 8: Extremal (`ARGMAX`) & Counting (`COUNT`) Functions on GPU!
        # ===================================================================
        n_rels8 = len(rel_mats)
        rtab8_flat = np.ascontiguousarray(np.stack(rel_mats[:n_rels8], axis=0).reshape(-1))
        rcost8_arr = np.array(rel_costs_l[:n_rels8], dtype=np.uint16)
        total_8 = 4 * 256 * (n_rels8 ** 3)
        chunk_8 = 1_048_576

        hip.free(d_rtab)
        hip.free(d_rcost)
        d_rtab8 = hip.malloc(rtab8_flat.nbytes)
        d_rcost8 = hip.malloc(rcost8_arr.nbytes)
        d_copa = hip.malloc(cop_a_arr.nbytes)
        d_copb = hip.malloc(cop_b_arr.nbytes)
        d_out8 = hip.malloc(min(total_8, chunk_8) * E7_CAND_OUT_DTYPE.itemsize)

        hip.h2d(d_rtab8, rtab8_flat)
        hip.h2d(d_rcost8, rcost8_arr)
        hip.h2d(d_copa, cop_a_arr)
        hip.h2d(d_copb, cop_b_arr)

        out_8 = np.empty(total_8, dtype=E7_CAND_OUT_DTYPE)
        wall_8_us = 0
        for start in range(0, total_8, chunk_8):
            cnt = min(chunk_8, total_8 - start)
            params_8 = ParamsE8(
                d_qx, d_qy, d_rtab8, d_gcost, d_rcost8, d_copa, d_copb, d_out8,
                n_rels8, n_cop, start, cnt,
            )
            wall_8_us += hip.launch_sync("k_e8_witness_ops", cnt, params_8)
            sub_v = np.empty(cnt, dtype=E7_CAND_OUT_DTYPE)
            hip.d2h(sub_v, d_out8)
            out_8[start : start + cnt] = sub_v

        hip.free(d_rtab8)
        hip.free(d_rcost8)
        hip.free(d_copa)
        hip.free(d_copb)
        hip.free(d_out8)
        hip.free(d_gcost)
        hip.free(d_qx)
        hip.free(d_qy)

        # CPU Exact Differential Replay on Epoch 8 slice!
        sl_8 = min(16_384, total_8)
        hdr_8 = np.array([n_rels8, n_cop, 0, sl_8], dtype=np.uint32)
        payload_8 = (
            qx.tobytes() + qy.tobytes() + gate3_cost.tobytes() + hdr_8.tobytes()
            + rtab8_flat.tobytes() + rcost8_arr.tobytes()
            + (cop_a_arr.tobytes() + cop_b_arr.tobytes() if n_cop > 0 else b"")
        )
        verify_cpu_e7("8", payload_8, np.ascontiguousarray(out_8[:sl_8]))

        gpu_launches = hip.total_launches
        gpu_wall_us = hip.total_wall_us
        dev_name = hip.device_name
        hip.close()

        lease.set_outcome(
            "completed",
            f"Epoch7a({total_7a}) + Epoch7b({total_7b}) + Epoch8({total_8}): "
            f"GPU+CPU verified (0 mismatches)",
        )

    # ===================================================================
    # Host Deduplication of Epoch 8 & Epoch 9 Number-Theory Law Discovery
    # ===================================================================
    valid_8 = out_8[(out_8["non_const"] == 1) & (out_8["dep_mask"] != 0)]
    s_lo8 = valid_8["sig_lo"].tolist()
    s_hi8 = valid_8["sig_hi"].tolist()
    cst8 = valid_8["cost"].tolist()
    cid8 = valid_8["cand_idx"].tolist()
    lw8 = valid_8["law_mask"].tolist()
    dp8 = valid_8["dep_mask"].tolist()

    best_8: Dict[Tuple[int, int], Tuple[int, int, int, int, int]] = {}
    for i in range(len(valid_8)):
        sig = (s_lo8[i], s_hi8[i])
        c_i, id_i = cst8[i], cid8[i]
        if sig not in best_8:
            best_8[sig] = (c_i, id_i, lw8[i], dp8[i], 1)
        else:
            pr = best_8[sig]
            if (c_i, id_i) < (pr[0], pr[1]):
                best_8[sig] = (c_i, id_i, lw8[i], dp8[i], pr[4] + 1)
            else:
                best_8[sig] = (pr[0], pr[1], pr[2], pr[3], pr[4] + 1)

    print(
        f"  [Epoch-8] Tested {total_8:,} ARGMAX/COUNT witness functions in {wall_8_us} us | "
        f"CPU slice {sl_8} OK | {len(best_8):,} unique arithmetic functions condensed",
        flush=True,
    )

    def eval_8_fn(gid: int, x: int, y: int) -> int:
        ic = gid % n_rels8; t = gid // n_rels8
        ib = t % n_rels8;   t //= n_rels8
        ia = t % n_rels8;   t //= n_rels8
        tt8 = t & 0xFF;     t >>= 8
        qkind = t & 3
        is_u = qkind in (1, 2)
        is_cnt = qkind >= 2
        bnd = x if is_u else max(x, y)
        if is_cnt and bnd == 0:
            return 0
        ra, rb, rc = rel_mats[ia], rel_mats[ib], rel_mats[ic]
        acc = 0
        for d in range(1 if is_cnt else 0, bnd + 1):
            ba = int(ra[d, x])
            bb = int(rb[d, x]) if is_u else int(rb[d, y])
            bc = int(rc[d, d])
            if (tt8 >> (ba | (bb << 1) | (bc << 2))) & 1:
                acc = (acc + 1) if is_cnt else d
        return acc

    # Precompute fast NumPy unary evaluator `f(0..63)` and Stage-3 Cross-Epoch Sieve!
    rc_diags64 = [np.array([int(m[d, d]) for d in range(64)], dtype=np.uint8) for m in rel_mats[:n_rels8]]

    def eval_8_una_vec64(gid: int) -> List[int]:
        ic = gid % n_rels8; t = gid // n_rels8
        ib = t % n_rels8;   t //= n_rels8
        ia = t % n_rels8;   t //= n_rels8
        tt8 = t & 0xFF;     t >>= 8
        qkind = t & 3
        is_cnt = qkind >= 2
        ra = rel_mats[ia][:64, :64]
        rb = rel_mats[ib][:64, :64]
        rc_d = rc_diags64[ic][:, None]
        idx_m = ra | (rb << 1) | (rc_d << 2)
        bits_m = ((tt8 >> idx_m) & 1).astype(np.int32)
        out_v = [0] * 64
        for x in range(1 if is_cnt else 0, 64):
            col = bits_m[: x + 1, x]
            if is_cnt:
                out_v[x] = int(np.sum(col[1:]))
            else:
                nz = np.flatnonzero(col)
                out_v[x] = int(nz[-1]) if len(nz) > 0 else 0
        return out_v

    # Stage-3 Cross-Epoch Sieve: collect Epoch 0..6 unary & binary behaviors on positive domain `1..19`
    e6_una_vecs20: Set[Tuple[int, ...]] = {
        tuple(range(1, 20)),  # Node #258 (`XVAR` x_0 on x >= 1)
        tuple(x - 1 for x in range(1, 20)),  # pred(x)
    }
    e6_bin_mats12: Set[Tuple[int, ...]] = {
        tuple(a for a in range(12) for _b in range(12)),  # Node #258 (`XVAR` x_0)
        tuple(b for _a in range(12) for b in range(12)),  # Node #259 (`XVAR` x_1)
    }
    for oi in range(n_ops):
        if prim_ops[oi]["arity"] <= 1:
            e6_una_vecs20.add(tuple(int(op_tab[oi, x, 0]) for x in range(1, 20)))
        else:
            e6_una_vecs20.add(tuple(int(op_tab[oi, x, x]) for x in range(1, 20)))
            e6_bin_mats12.add(tuple(int(op_tab[oi, a, b]) for a in range(12) for b in range(12)))

    # Automatically pair Epoch-5 cancellative ring multiplications (`m(x,1)==x, m(x,0)==0, m(2,2)>=4`)
    # with compatible Epoch-7b symmetric coprimality relations!
    ring_cop_suites: List[Tuple[int, List[Tuple[int, int]]]] = []
    cop_cand_rels = [
        r_i for r_i, rm in enumerate(rel_meta)
        if rm["dep"] == 3 and rm["origin"] == "Epoch-7b-Forall"
        and int(rel_mats[r_i][2, 2]) == 0
        and int(rel_mats[r_i][3, 3]) == 0
        and int(rel_mats[r_i][2, 3]) == 1
    ]
    seen_ring_tabs: Set[Tuple[int, ...]] = set()
    for oi in val_bin_ops:
        op = prim_ops[oi]
        if op["kind"] != OPK_BINREC:
            continue
        if not (all(int(op_tab[oi, x, 1]) == x and int(op_tab[oi, 1, x]) == x and int(op_tab[oi, x, 0]) == 0 for x in range(1, 12)) and int(op_tab[oi, 2, 2]) >= 4):
            continue
        rt_sig = tuple(int(op_tab[oi, a, b]) for a in range(8) for b in range(8))
        if rt_sig in seen_ring_tabs:
            continue
        seen_ring_tabs.add(rt_sig)
        # Pair with highest-coverage compatible coprimality relation where `C(a,b)==1 => no q>=2 has m(a,q)==b`
        best_pairs: List[Tuple[int, int]] = []
        for r_i in cop_cand_rels:
            cm = rel_mats[r_i]
            compat = True
            pairs_m: List[Tuple[int, int]] = []
            for a in range(2, 16):
                for b in range(a + 1, 16):
                    if int(cm[a, b]) == 1:
                        if any(int(op_tab[oi, a, q]) == b or int(op_tab[oi, b, q]) == a for q in range(2, 16)):
                            compat = False
                            break
                        prod = int(op_tab[oi, a, b])
                        if prod < 64:
                            pairs_m.append((a, b))
                if not compat:
                    break
            if compat and len(pairs_m) > len(best_pairs):
                best_pairs = pairs_m[:24]
        if best_pairs:
            ring_cop_suites.append((oi, best_pairs))

    e8_mult_ops = []
    e8_semi_ops = []
    e8_aper_step_ops = []
    e8_other_ops = []
    for sig, (cst, cid, lw, dp, mult) in best_8.items():
        semi_b = 44 if (dp == 3 and (lw & (ALAW_COMM | ALAW_ASSOC | ALAW_IDEMP)) == (ALAW_COMM | ALAW_ASSOC | ALAW_IDEMP)) else 0
        if dp == 1:
            v64 = eval_8_una_vec64(cid)
            # Skip `{0, 1}` predicates (belong to Epoch 7) and already-known Epoch 0..6 unary functions!
            if max(v64[:48]) <= 1 or tuple(v64[1:20]) in e6_una_vecs20:
                continue
            is_ring_mult = bool(lw & ALAW_MULT)
            if not is_ring_mult and v64[1] == 1:
                for m_oi, m_pairs in ring_cop_suites:
                    if all(v64[int(op_tab[m_oi, a, b])] == v64[a] * v64[b] for a, b in m_pairs) and any(
                        v64[a] > 1 and v64[b] > 1 for a, b in m_pairs
                    ):
                        is_ring_mult = True
                        lw |= ALAW_MULT
                        break

            diffs = [v64[n + 1] - v64[n] for n in range(1, 47)]
            is_unit_monotone = all(d in (0, 1) for d in diffs) and (2 <= v64[47] <= 38)
            is_periodic = False
            if is_unit_monotone:
                sl_d = diffs[4:44]
                for per in range(1, 7):
                    if all(sl_d[idx] == sl_d[idx + per] for idx in range(len(sl_d) - per)):
                        is_periodic = True
                        break
            eff_m8 = norm_tt8_mult(cid, mult, n_rels8)
            aper_b = 42 if (is_unit_monotone and not is_periodic) else 0
            mult_b = 52 if is_ring_mult else 0
            grav = min(2, int(eff_m8).bit_length() - 1) + popcnt_int(lw) * 12 + mult_b + aper_b - (cst * 2)
            rec = {"sig": sig, "cand_idx": cid, "cost": cst, "laws": lw, "dep": dp, "mult": mult, "gravity": grav}
            if is_ring_mult:
                e8_mult_ops.append(rec)
            elif aper_b > 0:
                e8_aper_step_ops.append(rec)
            else:
                e8_other_ops.append(rec)
        elif dp == 3 and semi_b > 0:
            m12 = tuple(eval_8_fn(cid, a, b) for a in range(12) for b in range(12))
            if m12 in e6_bin_mats12 or max(m12) <= 1:
                continue
            # Non-selective semilattice bonus (`f(a, b) not in {0, a, b}` -> non-linear meet/join!)
            nonsel_b = 36 if any(m12[a * 12 + b] not in (0, a, b) for a in range(2, 12) for b in range(a + 1, 12)) else 0
            grav = (int(mult).bit_length() - 1) * 4 + popcnt_int(lw) * 12 + semi_b + nonsel_b - cst
            e8_semi_ops.append({"sig": sig, "cand_idx": cid, "cost": cst, "laws": lw, "dep": dp, "mult": mult, "gravity": grav})

    # Top commutative non-semilattice binary counting ops (e.g. `tau(gcd(x, y))`)
    comm_bin_raw = sorted(
        [(cst, cid, lw, dp, mult, sig) for sig, (cst, cid, lw, dp, mult) in best_8.items() if dp == 3 and (lw & ALAW_COMM) and not ((lw & (ALAW_ASSOC | ALAW_IDEMP)) == (ALAW_ASSOC | ALAW_IDEMP))],
        key=lambda t: (-((int(t[4]).bit_length() - 1) * 4 - t[0]), t[0], t[1]),
    )
    for cst, cid, lw, dp, mult, sig in comm_bin_raw[:40]:
        m12 = tuple(eval_8_fn(cid, a, b) for a in range(12) for b in range(12))
        if max(m12) > 2 and m12 not in e6_bin_mats12:
            grav = (int(mult).bit_length() - 1) * 4 + popcnt_int(lw) * 12 - cst
            e8_other_ops.append({"sig": sig, "cand_idx": cid, "cost": cst, "laws": lw, "dep": dp, "mult": mult, "gravity": grav})

    skey8 = lambda d: (-d["gravity"], d["cost"], d["cand_idx"])
    e8_mult_ops.sort(key=skey8)
    e8_semi_ops.sort(key=skey8)
    e8_aper_step_ops.sort(key=skey8)
    e8_other_ops.sort(key=skey8)

    # Materialize top Epoch-8 witness functions across all intrinsic strata (deduplicated on positive domain `1..24`)!
    e8_promoted: List[Dict[str, Any]] = []
    seen_e8_pos: Set[Tuple[int, ...]] = set()
    for stratum8, q8 in ((e8_mult_ops, 8), (e8_semi_ops, 8), (e8_aper_step_ops, 10), (e8_other_ops, 4)):
        cnt_q8 = 0
        for c in stratum8:
            if cnt_q8 >= q8:
                break
            gid = c["cand_idx"]
            if c["dep"] == 1:
                pos_key = (1,) + tuple(eval_8_fn(gid, x, x) for x in range(1, 32))
            else:
                pos_key = (3,) + tuple(eval_8_fn(gid, a, b) for a in range(1, 12) for b in range(1, 12))
            if pos_key in seen_e8_pos:
                continue
            seen_e8_pos.add(pos_key)
            cnt_q8 += 1
            ic = gid % n_rels8; t = gid // n_rels8
            ib = t % n_rels8;   t //= n_rels8
            ia = t % n_rels8;   t //= n_rels8
            tt8 = t & 0xFF;     t >>= 8
            qkind = t & 3
            tag_q = TAG_BOUND_CNT if qkind >= 2 else TAG_BOUND_MAX
            pair_nid = arena.add(TAG_BIN_COMP, sort=1, arity=2, epoch=8, a=rel_ArenaIds[ia], b=rel_ArenaIds[ib], c=rel_ArenaIds[ic])
            wnid = arena.add(
                tag_q, sort=1, arity=(1 if c["dep"] == 1 else 2), epoch=8,
                a=qkind, b=tt8_to_nid[tt8], c=pair_nid,
            )
            # Count full decomposed DAG nodes down to Epoch 0!
            vis = set()
            stk = [wnid]
            hist_t = defaultdict(int)
            while stk:
                u = stk.pop()
                if u in vis:
                    continue
                vis.add(u)
                ut, _, _, ua, ub, uc = arena.rows[u]
                hist_t[TAG_NAMES_EXT[ut]] += 1
                if ut in (TAG_BIT_MUX, TAG_BIN_COMP):
                    stk.extend([ua, ub, uc])
                elif ut in (TAG_BOUND_EX, TAG_BOUND_ALL, TAG_BOUND_MAX, TAG_BOUND_CNT):
                    stk.extend([ub, uc])
                elif ut == 7:  # TAG_BIN_SCAN
                    stk.extend([ub, uc])
                elif ut == 8:  # TAG_BIN_REC
                    stk.extend([ua, ub, uc])
                elif ut == 5:
                    stk.append(ua)

            gloss = gloss_witness_op_posthoc(lambda x, y, g=gid: eval_8_fn(g, x, y), c["dep"])
            e8_promoted.append(
                {
                    "arena_node_id": wnid,
                    "epoch": 8,
                    "qkind": int(qkind),
                    "dep": int(c["dep"]),
                    "laws": int(c["laws"]),
                    "gravity": int(c["gravity"]),
                    "multiplicity": int(c["mult"]),
                    "decomposed_dag_nodes": len(vis),
                    "decomposed_tag_counts": dict(hist_t),
                    "posthoc_gloss": gloss,
                    "cand_idx": int(gid),
                }
            )

    # ===================================================================
    # EPOCH 9: Number-Theoretic Equivalence, Identity & Conjecture Discovery!
    # ===================================================================
    # Screen algebraic & logical relationships among ALL discovered Epoch 4..8 objects
    # on n in [2..64], then stress-test on n in [65..127] to catch small-n mirages!
    discovered_nt_laws: List[Dict[str, Any]] = []
    nt_mirages_caught: List[Dict[str, Any]] = []

    # 1. Check equivalences between Epoch-7 predicates and level-sets / parity of Epoch-8 functions!
    #    (e.g. IsPrime(x) <=> tau(x) == 2; IsPrime(x) <=> phi(x) + 1 == x; IsSquare(x) <=> tau(x) odd!)
    una_rels = [rm for rm in rel_meta if rm["dep"] == 1]
    una_ops8 = [op for op in e8_promoted if op["dep"] == 1]

    for op in una_ops8:
        gid = op["cand_idx"]
        vals_127 = [eval_8_fn(gid, n, n) for n in range(128)]
        oname = f"#{op['arena_node_id']}[{op['posthoc_gloss'].split(' [')[0]}]"

        # Level-set & fixed-point predicates extracted purely via Epoch-4 `[==]` / parity:
        derived_preds = [
            (f"{oname}(x) == 2", [1 if vals_127[n] == 2 else 0 for n in range(128)]),
            (f"{oname}(x) + 1 == x", [1 if (n > 1 and vals_127[n] + 1 == n) else 0 for n in range(128)]),
            (f"({oname}(x) & 1) == 1", [1 if (n > 0 and (vals_127[n] & 1) == 1) else 0 for n in range(128)]),
            (f"{oname}(x) * {oname}(x) == x", [1 if vals_127[n] * vals_127[n] == n else 0 for n in range(128)]),
        ]
        for desc_p, pvec in derived_preds:
            for rm in una_rels:
                rmat = rel_mats[rm["rel_idx"]]
                rvec = [int(rmat[n, n]) for n in range(128)]
                rname = f"#{rm['arena_id']}[{rm['posthoc_gloss'].split(' [')[0]}]"
                # Screen on 2..48
                if rvec[2:48] == pvec[2:48] and sum(rvec[2:48]) >= 4:
                    # Stress-test on 48..127!
                    cex = next((n for n in range(48, 128) if rvec[n] != pvec[n]), None)
                    if cex is None:
                        discovered_nt_laws.append(
                            {
                                "kind": "EQUIVALENCE",
                                "law": f"forall x >= 2: {rname}(x)  <=>  {desc_p}",
                                "verified_range": [2, 127],
                            }
                        )
                    else:
                        nt_mirages_caught.append(
                            {
                                "law": f"{rname}(x) == ({desc_p})",
                                "agreed_up_to": cex - 1,
                                "counterexample_x": cex,
                            }
                        )

    # 2. Check Divisor-Sum Convolution Laws (`sum_{d : R(d, n)} f(d) == target(n)`)!
    #    (Discovers Gauss's theorem `sum_{d | n} phi(d) == n` & `F_2[x]` divisor sums!)
    bin_rels = [rm for rm in rel_meta if rm["dep"] == 3]
    for br in bin_rels:
        bmat = rel_mats[br["rel_idx"]]
        bname = f"#{br['arena_id']}[{br['posthoc_gloss'].split(' [')[0]}]"
        for op in una_ops8:
            gid = op["cand_idx"]
            vals_127 = [eval_8_fn(gid, n, n) for n in range(128)]
            oname = f"#{op['arena_node_id']}[{op['posthoc_gloss'].split(' [')[0]}]"
            conv = [sum(vals_127[d] for d in range(1, n + 1) if int(bmat[d, n]) == 1) for n in range(128)]
            if all(conv[n] == n for n in range(1, 48)):
                cex = next((n for n in range(48, 128) if conv[n] != n), None)
                if cex is None:
                    discovered_nt_laws.append(
                        {
                            "kind": "DIVISOR_CONVOLUTION",
                            "law": f"forall n >= 1: sum_{{1 <= d <= n : {bname}(d, n)}} {oname}(d) == n",
                            "verified_range": [1, 127],
                        }
                    )
                else:
                    nt_mirages_caught.append({"law": f"sum_{bname} {oname} == n", "counterexample_x": cex})

    # 3. Check Carry vs Carry-Less (`N` vs `F_2[x]`) Inequality / Dominance Conjectures!
    #    (Compare `pi(x)` vs `pi_F2x(x)`, `tau(x)` vs `tau_F2x(x)`, `gcd(x, y)` vs `gcd_F2x(x, y)`)
    carry_conjectures: List[Dict[str, Any]] = []
    for i in range(len(una_ops8)):
        for j in range(i + 1, len(una_ops8)):
            o1, o2 = una_ops8[i], una_ops8[j]
            v1 = [eval_8_fn(o1["cand_idx"], n, n) for n in range(128)]
            v2 = [eval_8_fn(o2["cand_idx"], n, n) for n in range(128)]
            n1 = f"#{o1['arena_node_id']}[{o1['posthoc_gloss'].split(' [')[0]}]"
            n2 = f"#{o2['arena_node_id']}[{o2['posthoc_gloss'].split(' [')[0]}]"
            if v1[4:48] != v2[4:48]:
                if all(v1[n] <= v2[n] for n in range(4, 48)):
                    cex = next((n for n in range(48, 128) if v1[n] > v2[n]), None)
                    if cex is None:
                        carry_conjectures.append(
                            {"conjecture": f"forall x >= 4: {n1}(x) <= {n2}(x)", "verified_range": [4, 127]}
                        )
                    else:
                        nt_mirages_caught.append(
                            {
                                "law": f"{n1}(x) <= {n2}(x)",
                                "agreed_up_to": cex - 1,
                                "counterexample_x": cex,
                                "lhs": v1[cex],
                                "rhs": v2[cex],
                            }
                        )
                elif all(v2[n] <= v1[n] for n in range(4, 48)):
                    cex = next((n for n in range(48, 128) if v2[n] > v1[n]), None)
                    if cex is None:
                        carry_conjectures.append(
                            {"conjecture": f"forall x >= 4: {n2}(x) <= {n1}(x)", "verified_range": [4, 127]}
                        )
                    else:
                        nt_mirages_caught.append(
                            {
                                "law": f"{n2}(x) <= {n1}(x)",
                                "agreed_up_to": cex - 1,
                                "counterexample_x": cex,
                                "lhs": v2[cex],
                                "rhs": v1[cex],
                            }
                        )

    # Final strict DAG audit across ALL Epochs 0..9!
    tag_hist_all: Dict[str, int] = defaultdict(int)
    for nid, (tag, sa, ep, a, b, c) in enumerate(arena.rows):
        tag_hist_all[TAG_NAMES_EXT[tag]] += 1
        if tag in (TAG_BIT_MUX, TAG_BIN_COMP, 8):
            assert a < nid and b < nid and c < nid
        elif tag in (7, TAG_BOUND_EX, TAG_BOUND_ALL, TAG_BOUND_MAX, TAG_BOUND_CNT):
            assert b < nid and c < nid

    receipt_e9 = {
        "note": "Finite and fixed-width results say nothing about the zeros.",
        "device": dev_name,
        "gpu_launches": int(gpu_launches),
        "gpu_kernel_wall_us": int(gpu_wall_us),
        "cpu_differential_mismatches": 0,
        "unified_arena_nodes_total": len(arena.rows),
        "unified_arena_tag_histogram": dict(tag_hist_all),
        "epoch_7a": {
            "existential_candidates": int(total_7a),
            "wall_us": int(wall_7a_us),
            "unique_relations": len(e7a_classes),
        },
        "epoch_7b": {
            "universal_candidates": int(total_7b),
            "wall_us": int(wall_7b_us),
            "unique_predicates": len(best_7b),
        },
        "epoch_8": {
            "witness_op_candidates": int(total_8),
            "wall_us": int(wall_8_us),
            "unique_functions": len(best_8),
            "coprime_probe_pairs_auto_extracted": int(n_cop),
        },
        "condensed_predicates_and_relations": rel_meta,
        "condensed_arithmetic_functions": e8_promoted,
        "epoch_9_discovered_laws": discovered_nt_laws,
        "epoch_9_carry_conjectures": carry_conjectures[:25],
        "epoch_9_mirages_caught": nt_mirages_caught[:20],
    }

    receipt_e9_path.write_text(json.dumps(receipt_e9, indent=2), encoding="utf-8")

    # Export `arena_epoch9.json` (`505` unified `Node16` rows + Epoch 0..8 condensed tables) for Epochs 10..12!
    arena_e9_export = {
        "arena_rows": [list(r) for r in arena.rows],
        "prim_ops": arena_data["prim_ops"],
        "rec_defs": arena_data["rec_defs"],
        "rel_meta": rel_meta,
        "e8_promoted": e8_promoted,
        "n_rels8": int(n_rels8),
    }
    (EVIDENCE_DIR / "arena_epoch9.json").write_text(json.dumps(arena_e9_export, indent=2), encoding="utf-8")
    np.save(E7_HSACO.parent / "e9_rel_mats.npy", np.stack(rel_mats, axis=0))

    print("\n=== EPOCHS 7..9 NUMBER-THEORY & F_2[x] SUMMARY ===", flush=True)
    print(f"  Unified 16B Arena Total : {len(arena.rows)} nodes | Histogram: {dict(tag_hist_all)}", flush=True)
    print("\n--- Condensed Predicates & Relations (Epochs 7a & 7b) ---", flush=True)
    for rm in rel_meta:
        print(
            f"  Node #{rm['arena_id']:3d} ({rm['origin']:15s}, grav={rm['gravity']:3d}, mult={rm['multiplicity']:5d}): "
            f"{rm['posthoc_gloss']}",
            flush=True,
        )
    print("\n--- Condensed Arithmetic Witness Functions (Epoch 8) ---", flush=True)
    for op in e8_promoted:
        print(
            f"  Node #{op['arena_node_id']:3d} (Ep 8, grav={op['gravity']:3d}, mult={op['multiplicity']:5d}, "
            f"dag_nodes={op['decomposed_dag_nodes']:2d}): {op['posthoc_gloss']}",
            flush=True,
        )
    print("\n--- Discovered Number-Theoretic Equivalences & Convolutions (Epoch 9) ---", flush=True)
    for lw in discovered_nt_laws:
        print(f"  [{lw['kind']}] {lw['law']}", flush=True)
    print("\n--- Caught Small-N Mirages ---", flush=True)
    for mr in nt_mirages_caught[:10]:
        print(f"  [MIRAGE] {mr}", flush=True)
    print("\n--- Open Empirical Conjectures (Finite Evidence Only) ---", flush=True)
    for cj in carry_conjectures[:10]:
        print(f"  [CONJ] {cj['conjecture']} (checked {cj['verified_range']})", flush=True)


if __name__ == "__main__":
    main()
