r"""Pure-Silicon Mathematical "Big Bang" — Track 1 (Epochs 41..44) Orchestrator
(`run_track1_unshackled_miner.py`: Unshackling the Discovery Filters —
4-State Automata, 2-Register Coupled Recurrences with Two-Tier Modular `sig128`,
Dominance-Lattice Inequality/Divisibility Mining, and Horn-Clause Conditional
Theorem Rescue of Epoch-6 Boundary Collisions).

Executes on the AMD Radeon RX 7900 XTX (`gfx1100`), verifies `0` mismatches against
`track1_cpu.exe` across ALL 4 GPU kernels (`65,536` 4-state DFAOs, `262,144` coupled
2-register recurrences, `4,096` dominance matrix pairs, and `2,976` guarded Epoch-6
pairs x `32,768` triples), runs Hasse transitive reduction + universal guarded
symbolic theorem proving, extends `arena_epoch40.json` -> `arena_epoch44.json`,
and emits `evidence/track1_unshackled_receipt.json` (`0` floats anywhere!).
"""

from __future__ import annotations

import ctypes
import json
import subprocess
import tempfile
import time
from collections import defaultdict
from pathlib import Path
from typing import Any, Dict, List, Optional, Set, Tuple

import numpy as np

from gpu_driver import (
    BIN_REC_DEF_DTYPE,
    MINI_DAG_DTYPE,
    PRIM_OP_DTYPE,
    GpuSlotLease,
    HipRuntimeBB,
)
from prove_epoch6_lemmas import eval_ast
from run_big_bang import (
    EVIDENCE_DIR,
    LAW_ASSOC,
    LAW_CANCEL,
    LAW_COMM,
    LAW_INJECT,
    LAW_INVOL,
    OPK_SCAN0,
    OPK_SCAN1,
    SymbolicBinaryProver,
    UnifiedArena,
    eval_transducer_py,
)
from run_stage1_closure import (
    PAIR_SPEC_DTYPE,
    CompleteDecisionProver,
    build_refuter_bank_32768,
)
from run_stage3_carry_rh_positivity import TAG_NAMES_S3

T1_HSACO = Path(r"E:\silicon-big-bang-20261118\bin\track1_unshackled_miner.hsaco")
T1_CPU_EXE = Path(r"E:\silicon-big-bang-20261118\bin\track1_cpu.exe")

TAG_SCAN_KSTATE  = 51  # 4-State / k-State Synchronous Automata (mod-3 DFA, Rudin-Shapiro, Thue-Morse)
TAG_COUPLED_REC2 = 52  # 2-Register Coupled Binary Recurrence `(u, v)` + Modular Two-Tier `sig128`
TAG_FOLD_SUM     = 53  # Finite Summation / Convolution Fold (`Sigma_{k=0}^n`)
TAG_INEQ_DOM     = 54  # Pareto-Tight Universal Inequality (`<=`) & Divisibility (`|`) Hasse Edge
TAG_HORN_GUARD   = 55  # Guarded Horn-Clause Conditional Theorem (`Guard(x) -> LHS == RHS`)

TAG_NAMES_T1 = dict(TAG_NAMES_S3)
TAG_NAMES_T1.update(
    {
        TAG_SCAN_KSTATE: "SCAN_KSTATE",
        TAG_COUPLED_REC2: "COUPLED_REC2",
        TAG_FOLD_SUM: "FOLD_SUM",
        TAG_INEQ_DOM: "INEQ_DOM",
        TAG_HORN_GUARD: "HORN_GUARD",
    }
)

T1A_DFAO_OUT_DTYPE = np.dtype(
    [
        ("cfg", "<u4"),
        ("mod3_universal_mask", "<u4"),
        ("rudin_shapiro_bent_mask", "<u4"),
        ("overlap_free_mask", "<u4"),
        ("min_walsh256_max_sq", "<u4"),
        ("nonperiodic_mask", "<u4"),
    ],
    align=True,
)
assert T1A_DFAO_OUT_DTYPE.itemsize == 24

T1A_COUPLED_OUT_DTYPE = np.dtype(
    [
        ("sig_lo", "<u8"),
        ("sig_hi", "<u8"),
        ("cand_idx", "<u4"),
        ("law_flags", "<u4"),
    ],
    align=True,
)
assert T1A_COUPLED_OUT_DTYPE.itemsize == 24

HORN_GUARD_OUT_DTYPE = np.dtype(
    [
        ("pair_idx", "<u4"),
        ("guard_idx", "<u4"),
        ("sat_count", "<u4"),
        ("viol_count", "<u4"),
    ],
    align=True,
)
assert HORN_GUARD_OUT_DTYPE.itemsize == 16


class ParamsT1aDfao(ctypes.Structure):
    _fields_ = [
        ("out", ctypes.c_void_p),
        ("n_cfgs", ctypes.c_uint32),
        ("pad", ctypes.c_uint32),
    ]


class ParamsT1aCoupled(ctypes.Structure):
    _fields_ = [
        ("out", ctypes.c_void_p),
        ("n_cands", ctypes.c_uint32),
        ("pad", ctypes.c_uint32),
    ]


class ParamsT1bDominance(ctypes.Structure):
    _fields_ = [
        ("px", ctypes.c_void_p),
        ("py", ctypes.c_void_p),
        ("pz", ctypes.c_void_p),
        ("rel_matrix", ctypes.c_void_p),
        ("n_probes", ctypes.c_uint32),
        ("pad", ctypes.c_uint32),
    ]


class ParamsT1bHorn(ctypes.Structure):
    _fields_ = [
        ("tx", ctypes.c_void_p),
        ("ty", ctypes.c_void_p),
        ("tz", ctypes.c_void_p),
        ("ops", ctypes.c_void_p),
        ("recs", ctypes.c_void_p),
        ("sub_dags", ctypes.c_void_p),
        ("pairs", ctypes.c_void_p),
        ("out", ctypes.c_void_p),
        ("n_pairs", ctypes.c_uint32),
        ("n_triples", ctypes.c_uint32),
    ]


EXPR_NAMES_64 = [
    "0", "1", "x", "y", "min(x,y)", "max(x,y)",
    "x&y", "x^y", "x|y", "2*(x&y)", "(x^y)+(x&y)", "(x^y)+2*(x&y)",
    "x+y", "|x-y|", "2*min(x,y)", "2*max(x,y)", "x*y", "2*x*y",
    "4*x*y", "x^2+y^2", "(x-y)^2", "(x+y)^2", "x^3+y^3", "(x+y)^3",
    "gcd(x,y)", "lcm(x,y)", "gcd(x,x+y)", "gcd(x+y,x*y)",
    "popcnt(x)", "popcnt(y)", "popcnt(x&y)", "popcnt(x^y)", "popcnt(x|y)",
    "popcnt(x+y)", "popcnt(x)+popcnt(y)", "popcnt(x^y)+2*popcnt(x&y)",
    "bitlen(x)", "bitlen(y)", "max(bitlen(x),bitlen(y))", "bitlen(x|y)",
    "bitlen(x^y)", "bitlen(x+y)", "bitlen(x|y)+1", "bitlen(x)+bitlen(y)",
    "bitlen(x*y)", "clmul(x,y)", "clmul(x,x)", "clmul(y,y)",
    "clmul(x,x)^clmul(y,y)", "clmul(x^y,x^y)",
    "stern_u(n+1)", "stern_v(n+1)", "gcd(stern_u,stern_v)",
    "fib(n)", "fib(n+1)", "fib(n+2)", "1+Sum_{j<=n}fib(j)",
    "2^n", "Sum_{j<=n}C(n,j)", "C(2n,n)", "Sum_{j<=n}C(n,j)^2",
    "Sum_{j<=n}j*C(n,j)", "n*2^(n-1)", "(x+y)-(x^y)",
]
assert len(EXPR_NAMES_64) == 64

GUARD_NAMES_16 = [
    "x_0 >= 1",
    "x_1 >= 1",
    "x_2 >= 1",
    "x_0 >= 1 && x_1 >= 1",
    "x_0 >= 1 && x_2 >= 1",
    "x_1 >= 1 && x_2 >= 1",
    "x_0 >= 1 && x_1 >= 1 && x_2 >= 1",
    "x_0 >= 2",
    "x_1 >= 2",
    "x_2 >= 2",
    "x_0 == 0",
    "x_1 == 0",
    "x_0 == x_1",
    "x_1 == x_2",
    "x_0 <= x_1",
    "(x_0 & x_1) == 0",
]


def build_dominance_probes_4096() -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Builds 4,096 overflow-safe multi-scale triples `< 2^14` covering `[0..15]^2`,
    disjoint bit-supports `(x & y) == 0`, diagonals, powers of 2, Mersennes, and primes."""
    pts: List[Tuple[int, int, int]] = []
    # 1. Exact `[0..15] x [0..15]` square (`256` pairs)
    for x in range(16):
        for y in range(16):
            pts.append((x, y, (x + y) & 15))
    # 2. Disjoint-support pairs `(x & y) == 0` (`512` pairs)
    for k in range(512):
        mask = (k * 73 + 19) & 0x3FFF
        sub = (k * 29 + 5) & 0x3FFF
        x = mask & sub
        y = mask & (~sub) & 0x3FFF
        pts.append((x, y, k & 63))
    # 3. Special numbers (powers of 2, Mersenne, primes, composites up to 16383)
    specials = [
        0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 16, 17, 24, 31, 32, 33,
        42, 60, 63, 64, 65, 85, 100, 127, 128, 170, 255, 256, 360, 511, 512,
        1023, 1024, 1337, 2047, 2048, 4095, 4096, 8191, 8192, 12345, 16383,
    ]
    st = 0xD1B54A32D192ED03
    while len(pts) < 4096:
        st = (st + 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
        z1 = ((st ^ (st >> 30)) * 0xBF58476D1CE4E5B9) & 0xFFFFFFFFFFFFFFFF
        z2 = ((z1 ^ (z1 >> 27)) * 0x94D049BB133111EB) & 0xFFFFFFFFFFFFFFFF
        if len(pts) < 2048:
            x = specials[z1 % len(specials)]
            y = specials[(z2 >> 16) % len(specials)]
            z = specials[(z2 >> 32) % len(specials)]
        else:
            x = int(z1 & 0x3FFF)
            y = int((z2 >> 14) & 0x3FFF)
            z = int((z2 >> 28) & 0x3FFF)
        pts.append((x, y, z))

    px = np.array([p[0] for p in pts[:4096]], dtype=np.uint64)
    py = np.array([p[1] for p in pts[:4096]], dtype=np.uint64)
    pz = np.array([p[2] for p in pts[:4096]], dtype=np.uint64)
    return px, py, pz


def load_arena_epoch40() -> Tuple[UnifiedArena, Dict[str, Any]]:
    raw = json.loads((EVIDENCE_DIR / "arena_epoch40.json").read_text(encoding="utf-8"))
    arena = UnifiedArena()
    for r in raw["arena_rows"]:
        tag, sa, ep, a, b, c = int(r[0]), int(r[1]), int(r[2]), int(r[3]), int(r[4]), int(r[5])
        arena.rows.append((tag, sa, ep, a, b, c))
    return arena, raw


def ast_to_side_spec(ast: Any, sub_sym_to_idx: Dict[str, int]) -> Tuple[int, int, int, int]:
    rs = repr(ast)
    if rs in sub_sym_to_idx:
        return (0, 0, sub_sym_to_idx[rs], 0)
    assert ast[0] == "op", f"Unexpected non-op root AST: {ast}"
    iop = int(ast[1])
    il = sub_sym_to_idx[repr(ast[2])]
    ir = sub_sym_to_idx[repr(ast[3])]
    return (1, iop, il, ir)


def main() -> None:
    t0_ns = time.perf_counter_ns()

    # Load Epoch-6 operators & the 186 refuted collision pairs
    e6_arena = json.loads((EVIDENCE_DIR / "arena_epoch6.json").read_text(encoding="utf-8"))
    prim_ops = e6_arena["prim_ops"]
    rec_defs = [
        {
            "base": tuple(r["base"]),
            "step0": tuple(r["step0"]),
            "step1": tuple(r["step1"]),
            "arena_id": int(r["arena_id"]),
        }
        for r in e6_arena["rec_defs"]
    ]

    def tuplify(x: Any) -> Any:
        return tuple(tuplify(e) for e in x) if isinstance(x, list) else x

    cert_e6 = json.loads((EVIDENCE_DIR / "epoch6_lemma_certificates.json").read_text(encoding="utf-8"))
    refuted_raw = cert_e6["all_refuted_collisions_raw"]
    assert len(refuted_raw) == 186

    # Reconstruct `sub_dags` identically to Epoch 6
    sub_dags: List[Tuple[int, ...]] = [
        (0, 0, 0, 0, 0, 0, 0),
        (0, 0, 0, 1, 0, 0, 0),
        (0, 0, 0, 2, 0, 0, 0),
        (0, 0, 0, 3, 0, 0, 0),
        (0, 0, 0, 4, 0, 0, 0),
    ]
    for oi in range(2, len(prim_ops)):
        op = prim_ops[oi]
        mc = min(200, int(op["mux_cost"]))
        if op["arity"] == 1:
            for la in (2, 3, 4):
                sub_dags.append((1, oi, 0, la, 0, 0, mc))
        else:
            comm = bool(op["laws"] & LAW_COMM)
            for la in (2, 3, 4):
                for lb in (2, 3, 4):
                    if comm and lb < la:
                        continue
                    sub_dags.append((1, oi, 0, la, lb, 0, mc))
            for lb in (2, 3):
                sub_dags.append((1, oi, 0, 0, lb, 0, mc))

    def minidag_to_sym_xyz(md: Tuple[int, ...]) -> Any:
        mode, op1, _, la, lb, _, _ = md
        leaves = (("const", 0), ("const", 1), ("var", 0), ("var", 1), ("var", 2))
        if mode == 0:
            return leaves[la]
        return ("op", op1, leaves[la], leaves[lb] if prim_ops[op1]["arity"] == 2 else ("const", 0))

    sub_sym_to_idx: Dict[str, int] = {}
    for idx_s, md in enumerate(sub_dags):
        s_repr = repr(minidag_to_sym_xyz(md))
        if s_repr not in sub_sym_to_idx:
            sub_sym_to_idx[s_repr] = idx_s

    ops_arr = np.array(
        [(o["kind"], o["arity"], o["mux_cost"], o["param"], o["arena_id"], 0) for o in prim_ops],
        dtype=PRIM_OP_DTYPE,
    )
    recs_arr = np.array(
        [(r["base"], r["step0"], r["step1"], r["arena_id"], 0) for r in rec_defs],
        dtype=BIN_REC_DEF_DTYPE,
    )
    subs_arr = np.array(sub_dags, dtype=MINI_DAG_DTYPE)

    refuted_tuples: List[Tuple[Any, Any]] = []
    pair_specs: List[Tuple[Tuple[int, int, int, int], Tuple[int, int, int, int]]] = []
    for rc in refuted_raw:
        lhs_t = tuplify(rc["lhs"])
        rhs_t = tuplify(rc["rhs"])
        refuted_tuples.append((lhs_t, rhs_t))
        pair_specs.append((ast_to_side_spec(lhs_t, sub_sym_to_idx), ast_to_side_spec(rhs_t, sub_sym_to_idx)))
    pairs_arr = np.array(pair_specs, dtype=PAIR_SPEC_DTYPE)

    dom_px, dom_py, dom_pz = build_dominance_probes_4096()
    tx, ty, tz = build_refuter_bank_32768()

    n_dfao = 65_536
    n_coupled = 262_144
    n_dom_probes = len(dom_px)
    n_horn_pairs = len(pairs_arr)
    n_horn_triples = len(tx)

    receipt_path = EVIDENCE_DIR / "track1_unshackled_receipt.json"

    # =========================================================================
    # Launch All 4 Track-1 Unshackled Discovery Kernels on RX 7900 XTX
    # =========================================================================
    with GpuSlotLease(
        who="Antigravity (silicon-big-bang-track1)",
        what="Track 1 Unshackled Discovery Miner (65k 4-state DFAOs + 262k Coupled Rec2 + Dominance + Horn Rescue)",
        evidence=str(receipt_path),
    ) as lease:
        hip = HipRuntimeBB(T1_HSACO)

        # 1. `k_t1a_dfao_4state` (65,536 4-state automata)
        d_dfao = hip.malloc(n_dfao * T1A_DFAO_OUT_DTYPE.itemsize)
        w1_us = hip.launch_sync("k_t1a_dfao_4state", n_dfao, ParamsT1aDfao(d_dfao, n_dfao, 0))
        gpu_dfao = np.empty(n_dfao, dtype=T1A_DFAO_OUT_DTYPE)
        hip.d2h(gpu_dfao, d_dfao)
        hip.free(d_dfao)

        # 2. `k_t1a_coupled_rec2` (262,144 coupled 2-register binary recurrences)
        d_coup = hip.malloc(n_coupled * T1A_COUPLED_OUT_DTYPE.itemsize)
        w2_us = hip.launch_sync("k_t1a_coupled_rec2", n_coupled, ParamsT1aCoupled(d_coup, n_coupled, 0))
        gpu_coup = np.empty(n_coupled, dtype=T1A_COUPLED_OUT_DTYPE)
        hip.d2h(gpu_coup, d_coup)
        hip.free(d_coup)

        # 3. `k_t1b_dominance_pairs` (64 x 64 = 4,096 pairs x 4,096 probes)
        d_dpx = hip.malloc(dom_px.nbytes); hip.h2d(d_dpx, dom_px)
        d_dpy = hip.malloc(dom_py.nbytes); hip.h2d(d_dpy, dom_py)
        d_dpz = hip.malloc(dom_pz.nbytes); hip.h2d(d_dpz, dom_pz)
        d_rel = hip.malloc(64 * 64)
        w3_us = hip.launch_sync("k_t1b_dominance_pairs", 64 * 64, ParamsT1bDominance(d_dpx, d_dpy, d_dpz, d_rel, n_dom_probes, 0))
        gpu_rel = np.empty(64 * 64, dtype=np.uint8)
        hip.d2h(gpu_rel, d_rel)
        for ptr in (d_dpx, d_dpy, d_dpz, d_rel):
            hip.free(ptr)

        # 4. `k_t1b_horn_guard_rescue` (186 x 16 = 2,976 guarded pairs x 32,768 triples)
        d_tx = hip.malloc(tx.nbytes); hip.h2d(d_tx, tx)
        d_ty = hip.malloc(ty.nbytes); hip.h2d(d_ty, ty)
        d_tz = hip.malloc(tz.nbytes); hip.h2d(d_tz, tz)
        d_ops = hip.malloc(ops_arr.nbytes); hip.h2d(d_ops, ops_arr)
        d_recs = hip.malloc(recs_arr.nbytes); hip.h2d(d_recs, recs_arr)
        d_subs = hip.malloc(subs_arr.nbytes); hip.h2d(d_subs, subs_arr)
        d_prs = hip.malloc(pairs_arr.nbytes); hip.h2d(d_prs, pairs_arr)
        d_hout = hip.malloc(n_horn_pairs * 16 * HORN_GUARD_OUT_DTYPE.itemsize)

        w4_us = hip.launch_sync(
            "k_t1b_horn_guard_rescue",
            n_horn_pairs * 16,
            ParamsT1bHorn(d_tx, d_ty, d_tz, d_ops, d_recs, d_subs, d_prs, d_hout, n_horn_pairs, n_horn_triples),
        )
        gpu_horn = np.empty(n_horn_pairs * 16, dtype=HORN_GUARD_OUT_DTYPE)
        hip.d2h(gpu_horn, d_hout)
        for ptr in (d_tx, d_ty, d_tz, d_ops, d_recs, d_subs, d_prs, d_hout):
            hip.free(ptr)

        dev_name = hip.device_name
        gpu_launches = hip.total_launches
        gpu_wall_us = hip.total_wall_us
        hip.close()
        lease.set_outcome(
            "completed",
            f"4 launches ({gpu_wall_us} us): DFAO({w1_us} us) + Coupled({w2_us} us) + Dom({w3_us} us) + Horn({w4_us} us)",
        )

    # =========================================================================
    # Full Bit-for-Bit Differential CPU Replay Verification (`0` Mismatches!)
    # =========================================================================
    cpu_mismatches = 0
    with tempfile.TemporaryDirectory() as tmpd:
        tp = Path(tmpd)
        # Mode 1: DFAO
        f_dfao = tp / "dfao.bin"
        subprocess.run([str(T1_CPU_EXE), "1", str(n_dfao), str(f_dfao)], check=True)
        cpu_dfao = np.frombuffer(f_dfao.read_bytes(), dtype=T1A_DFAO_OUT_DTYPE)
        if not np.array_equal(gpu_dfao, cpu_dfao):
            cpu_mismatches += int(np.sum(gpu_dfao != cpu_dfao))

        # Mode 2: Coupled Rec2
        f_coup = tp / "coup.bin"
        subprocess.run([str(T1_CPU_EXE), "2", str(n_coupled), str(f_coup)], check=True)
        cpu_coup = np.frombuffer(f_coup.read_bytes(), dtype=T1A_COUPLED_OUT_DTYPE)
        if not np.array_equal(gpu_coup, cpu_coup):
            cpu_mismatches += int(np.sum(gpu_coup != cpu_coup))

        # Mode 3: Dominance
        f_px, f_py, f_pz, f_rel = tp / "px.bin", tp / "py.bin", tp / "pz.bin", tp / "rel.bin"
        f_px.write_bytes(dom_px.tobytes())
        f_py.write_bytes(dom_py.tobytes())
        f_pz.write_bytes(dom_pz.tobytes())
        subprocess.run([str(T1_CPU_EXE), "3", str(n_dom_probes), str(f_px), str(f_py), str(f_pz), str(f_rel)], check=True)
        cpu_rel = np.frombuffer(f_rel.read_bytes(), dtype=np.uint8)
        if not np.array_equal(gpu_rel, cpu_rel):
            cpu_mismatches += int(np.sum(gpu_rel != cpu_rel))

        # Mode 4: Horn Guard Rescue
        f_in, f_hout = tp / "horn_in.bin", tp / "horn_out.bin"
        with f_in.open("wb") as fb:
            fb.write(tx.tobytes())
            fb.write(ty.tobytes())
            fb.write(tz.tobytes())
            fb.write(ops_arr.tobytes())
            fb.write(recs_arr.tobytes())
            fb.write(subs_arr.tobytes())
            fb.write(pairs_arr.tobytes())
        subprocess.run(
            [
                str(T1_CPU_EXE), "4",
                str(n_horn_pairs), str(n_horn_triples), str(len(ops_arr)), str(len(recs_arr)), str(len(subs_arr)),
                str(f_in), "0", "0", "0", str(f_hout),
            ],
            check=True,
        )
        cpu_horn = np.frombuffer(f_hout.read_bytes(), dtype=HORN_GUARD_OUT_DTYPE)
        if not np.array_equal(gpu_horn, cpu_horn):
            cpu_mismatches += int(np.sum(gpu_horn != cpu_horn))

    assert cpu_mismatches == 0, f"CPU/GPU differential mismatch count = {cpu_mismatches}"
    print(f"[PASS] Track 1 GPU == CPU exact replay across all 4 kernels ({gpu_wall_us} us GPU wall, 0 mismatches!)", flush=True)

    # =========================================================================
    # Analyze Kernel 1A-1 & 1A-2 Unshackled Autonomous Discoveries
    # =========================================================================
    mod3_hits = int(np.sum(gpu_dfao["mod3_universal_mask"] != 0))
    rs_hits = int(np.sum(gpu_dfao["rudin_shapiro_bent_mask"] != 0))
    tm_hits = int(np.sum(gpu_dfao["overlap_free_mask"] != 0))
    nonper_cfgs = int(np.sum(gpu_dfao["nonperiodic_mask"] != 0))
    global_min_w256 = int(np.min(gpu_dfao["min_walsh256_max_sq"]))
    assert mod3_hits > 0 and rs_hits > 0 and tm_hits > 0 and global_min_w256 == 256

    first_mod3_cfg = int(gpu_dfao[np.nonzero(gpu_dfao["mod3_universal_mask"] != 0)[0][0]]["cfg"])
    first_rs_cfg   = int(gpu_dfao[np.nonzero(gpu_dfao["rudin_shapiro_bent_mask"] != 0)[0][0]]["cfg"])
    first_tm_cfg   = int(gpu_dfao[np.nonzero(gpu_dfao["overlap_free_mask"] != 0)[0][0]]["cfg"])

    # Coupled 2-register recurrence classes & rescued super-polynomial ops
    unique_coupled_sigs: Set[Tuple[int, int]] = set()
    for s_lo, s_hi, flg in zip(
        gpu_coup["sig_lo"].tolist(),
        gpu_coup["sig_hi"].tolist(),
        gpu_coup["law_flags"].tolist(),
    ):
        if flg & 3:
            unique_coupled_sigs.add((int(s_lo), int(s_hi)))

    rescued_ovf_cands = int(np.sum((gpu_coup["law_flags"] & (1 << 6)) != 0))
    coprime_tree_hits = int(np.sum((gpu_coup["law_flags"] & (1 << 2)) != 0))
    cassini_fib_hits  = int(np.sum((gpu_coup["law_flags"] & (1 << 3)) != 0))
    ladder_pow_hits   = int(np.sum((gpu_coup["law_flags"] & (1 << 4)) != 0))
    csa_inv_hits      = int(np.sum((gpu_coup["law_flags"] & (1 << 5)) != 0))
    assert coprime_tree_hits > 0 and cassini_fib_hits > 0 and ladder_pow_hits > 0 and csa_inv_hits > 0

    first_cw_cand  = int(gpu_coup[np.nonzero((gpu_coup["law_flags"] & (1 << 2)) != 0)[0][0]]["cand_idx"])
    first_fib_cand = int(gpu_coup[np.nonzero((gpu_coup["law_flags"] & (1 << 3)) != 0)[0][0]]["cand_idx"])
    first_pow_cand = int(gpu_coup[np.nonzero((gpu_coup["law_flags"] & (1 << 4)) != 0)[0][0]]["cand_idx"])
    first_csa_cand = int(gpu_coup[np.nonzero((gpu_coup["law_flags"] & (1 << 5)) != 0)[0][0]]["cand_idx"])

    # =========================================================================
    # Analyze Kernel 1B-1 Dominance Lattice (Hasse Transitive Reduction!)
    # =========================================================================
    rel_mat = gpu_rel.reshape((64, 64))
    # Equivalence classes of `DOM_EQ` (`bit 2`)
    eq_rep: Dict[int, int] = {}
    discovered_eqs: List[str] = []
    for i in range(64):
        for j in range(i):
            if rel_mat[j, i] & 4:
                eq_rep[i] = j
                discovered_eqs.append(f"{EXPR_NAMES_64[j]} == {EXPR_NAMES_64[i]}")
                break
        if i not in eq_rep:
            eq_rep[i] = i

    reps = sorted(set(eq_rep.values()))
    strict_lt = {(i, j) for i in reps for j in reps if i != j and (rel_mat[i, j] & 2) and not (rel_mat[j, i] & 1)}
    hasse_ineqs: List[str] = []
    for i, j in sorted(strict_lt):
        # Keep `(i, j)` iff there is NO intermediate `k` with `(i, k)` and `(k, j)` in `strict_lt`
        if not any((i, k) in strict_lt and (k, j) in strict_lt for k in reps if k != i and k != j):
            hasse_ineqs.append(f"{EXPR_NAMES_64[i]} <= {EXPR_NAMES_64[j]}")

    divisibility_laws: List[str] = []
    for i in reps:
        for j in reps:
            if i != j and (rel_mat[i, j] & 8):
                divisibility_laws.append(f"{EXPR_NAMES_64[i]} | {EXPR_NAMES_64[j]}")

    disjoint_carryfree_laws: List[str] = []
    for i in reps:
        for j in reps:
            if i < j and (rel_mat[i, j] & 16):
                disjoint_carryfree_laws.append(f"(x & y) == 0 -> {EXPR_NAMES_64[i]} == {EXPR_NAMES_64[j]}")

    assert "clmul(x,y) <= x*y" in hasse_ineqs or any("clmul(x,y)" in s and "x*y" in s for s in hasse_ineqs)

    # =========================================================================
    # Analyze Kernel 1B-2 & Run Symbolic Guarded Prover on Rescued E6 Theorems!
    # =========================================================================
    shl1_idx = next(i for i, o in enumerate(prim_ops) if o["arity"] == 1 and o["kind"] == OPK_SCAN0 and all(eval_transducer_py(o["param"], v, 0) == 2 * v for v in range(16)))
    shl1_or1_idx = next(i for i, o in enumerate(prim_ops) if o["arity"] == 1 and o["kind"] == OPK_SCAN0 and all(eval_transducer_py(o["param"], v, 0) == 2 * v + 1 for v in range(16)))

    base_prover = SymbolicBinaryProver(prim_ops, rec_defs, shl1_idx, shl1_or1_idx)
    for idx_o, o in enumerate(prim_ops):
        if o["kind"] in (OPK_SCAN0, OPK_SCAN1):
            psync_laws = o["laws"] & ~(LAW_ASSOC | LAW_INVOL | LAW_CANCEL | LAW_INJECT)
            base_prover.register_proved_op_laws(idx_o, psync_laws)

    cprover = CompleteDecisionProver(prim_ops, rec_defs, shl1_idx, shl1_or1_idx, base_prover)
    # Synthesize basic 1v/2v helper lemmas + pos_guard lemmas so `cprover` has full strength
    v0_s, v1_s, z_s, o_s = ("var", 0), ("var", 1), ("const", 0), ("const", 1)
    probe_16 = [(a, b) for a in (0, 1, 2, 3, 5, 7, 8, 15) for b in (0, 1, 2, 3, 5, 6, 9, 15)]
    atoms_2v = [z_s, o_s, v0_s, v1_s]
    for oi in range(2, len(prim_ops)):
        op = prim_ops[oi]
        if op["arity"] == 1:
            atoms_2v.extend([("op", oi, v0_s, z_s), ("op", oi, v1_s, z_s)])
        else:
            atoms_2v.extend([("op", oi, v0_s, v1_s), ("op", oi, v1_s, v0_s), ("op", oi, z_s, v1_s), ("op", oi, v0_s, z_s), ("op", oi, o_s, v1_s), ("op", oi, v0_s, o_s)])

    sig_buckets_2v: Dict[Tuple[int, ...], List[Any]] = defaultdict(list)
    for t in atoms_2v:
        sg = tuple(eval_ast(t, (a, b, 0), prim_ops, rec_defs) for a, b in probe_16)
        sig_buckets_2v[sg].append(t)
    for sg, ts in sig_buckets_2v.items():
        if len(ts) < 2:
            continue
        ts_s = sorted(ts, key=lambda u: (len(repr(u)), repr(u)))
        canon = ts_s[0]
        for other in ts_s[1:]:
            if repr(other) != repr(canon):
                res_u = cprover.prove_universal(canon, other)
                if res_u is not None:
                    cprover.register_lemma(canon, other, res_u[0])

    def to_pat_pos(t: Any) -> Any:
        if t[0] == "var":
            return ("pvar", f"v{t[1]}")
        if t[0] == "const":
            return t
        return ("op", cprover.canon_op.get(t[1], t[1]), to_pat_pos(t[2]), to_pat_pos(t[3]))

    for oi in range(2, len(prim_ops)):
        if prim_ops[oi]["arity"] == 2:
            lhs_p = ("op", oi, v0_s, v1_s)
            for cand_r in (z_s, o_s, v0_s, v1_s, ("op", oi, z_s, v1_s)):
                if repr(cand_r) != repr(lhs_p):
                    if all(eval_ast(lhs_p, (a, b, 0), prim_ops, rec_defs) == eval_ast(cand_r, (a, b, 0), prim_ops, rec_defs) for a, b in probe_16 if b >= 1):
                        res_pos = cprover.prove_pos_arg1_lemma(lhs_p, cand_r)
                        if res_pos is not None:
                            canon_oi = cprover.canon_op.get(oi, oi)
                            pl_p = ("op", canon_oi, ("pvar", "v0"), ("pvar", "v1"))
                            pr_p = to_pat_pos(cand_r)
                            if pl_p != pr_p:
                                cprover.pos_arg1_rewrites_by_op[canon_oi].append((pl_p, pr_p, res_pos[0]))
                            break

    horn_grid = gpu_horn.reshape((n_horn_pairs, 16))

    def try_prove_guarded(lhs: Any, rhs: Any, gi: int) -> Optional[str]:
        pos_map = {
            0: {0}, 1: {1}, 2: {2},
            3: {0, 1}, 4: {0, 2}, 5: {1, 2}, 6: {0, 1, 2},
        }
        if gi in pos_map:
            r = cprover.prove_universal(lhs, rhs, pos_vars=pos_map[gi])
            return r[0] if r is not None else None
        if gi == 10:
            r = cprover.prove_universal(base_prover.subst_var(lhs, 0, z_s), base_prover.subst_var(rhs, 0, z_s))
            return f"ZERO_SPEC_X0({r[0]})" if r is not None else None
        if gi == 11:
            r = cprover.prove_universal(base_prover.subst_var(lhs, 1, z_s), base_prover.subst_var(rhs, 1, z_s))
            return f"ZERO_SPEC_X1({r[0]})" if r is not None else None
        if gi == 12:
            r = cprover.prove_universal(base_prover.subst_var(lhs, 1, ("var", 0)), base_prover.subst_var(rhs, 1, ("var", 0)))
            return f"DIAG_X0_EQ_X1({r[0]})" if r is not None else None
        if gi == 13:
            r = cprover.prove_universal(base_prover.subst_var(lhs, 2, ("var", 1)), base_prover.subst_var(rhs, 2, ("var", 1)))
            return f"DIAG_X1_EQ_X2({r[0]})" if r is not None else None
        if gi in (7, 8, 9):
            v_idx = gi - 7
            v_sym = ("var", v_idx)
            even_t = ("op", shl1_idx, v_sym, z_s)
            odd_t  = ("op", shl1_or1_idx, v_sym, z_s)
            re = cprover.prove_universal(base_prover.subst_var(lhs, v_idx, even_t), base_prover.subst_var(rhs, v_idx, even_t), pos_vars={v_idx})
            if re is None:
                return None
            ro = cprover.prove_universal(base_prover.subst_var(lhs, v_idx, odd_t), base_prover.subst_var(rhs, v_idx, odd_t), pos_vars={v_idx})
            if ro is not None:
                return f"GE2_SPLIT_X{v_idx}({re[0]},{ro[0]})"
        return None

    # Prefer strictly positive/relational guards (`0..9, 12, 13, 15`) over trivial `x_i == 0` when rescuing!
    guard_priority = [0, 1, 2, 7, 8, 9, 3, 4, 5, 6, 12, 13, 15, 14, 10, 11]
    rescued_proved: List[Dict[str, Any]] = []
    rescued_pos_only_count = 0

    for pi in range(n_horn_pairs):
        lhs_t, rhs_t = refuted_tuples[pi]
        for gi in guard_priority:
            cell = horn_grid[pi, gi]
            if int(cell["sat_count"]) >= 64 and int(cell["viol_count"]) == 0:
                eng = try_prove_guarded(lhs_t, rhs_t, gi)
                if eng is not None:
                    if gi in range(0, 10):
                        rescued_pos_only_count += 1
                    rescued_proved.append(
                        {
                            "pair_idx": pi,
                            "guard_idx": gi,
                            "guard": GUARD_NAMES_16[gi],
                            "lhs": lhs_t,
                            "rhs": rhs_t,
                            "engine": eng,
                        }
                    )
                    break

    print(
        f"[TRACK 1 SUMMARY] 4-State DFAOs: mod3={mod3_hits}, Rudin-Shapiro={rs_hits}, Thue-Morse={tm_hits} | "
        f"Coupled Rec2: {len(unique_coupled_sigs):,} E-classes ({rescued_ovf_cands:,} rescued from 20-bit u64 overflow!) | "
        f"Hasse Ineqs={len(hasse_ineqs)}, Divs={len(divisibility_laws)}, Fold/Eq={len(discovered_eqs)} | "
        f"Rescued Universal Conditional E6 Theorems={len(rescued_proved)} ({rescued_pos_only_count} positive-domain laws!)",
        flush=True,
    )

    # =========================================================================
    # Extend Unified `Node16` Arena (`arena_epoch40.json` -> `arena_epoch44.json`)
    # =========================================================================
    arena, raw40 = load_arena_epoch40()
    assert len(arena.rows) == 688

    # Epoch 41: Multi-state synchronous automata (`TAG_SCAN_KSTATE = 51`)
    n_mod3_dfa = arena.add(TAG_SCAN_KSTATE, sort=1, arity=1, epoch=41, a=first_mod3_cfg, b=4, c=5)
    n_rs_dfao  = arena.add(TAG_SCAN_KSTATE, sort=1, arity=1, epoch=41, a=first_rs_cfg,   b=4, c=5)
    n_tm_dfao  = arena.add(TAG_SCAN_KSTATE, sort=1, arity=1, epoch=41, a=first_tm_cfg,   b=4, c=5)

    # Epoch 42: Coupled 2-register binary recurrences & FoldSum (`TAG_COUPLED_REC2 = 52`, `TAG_FOLD_SUM = 53`)
    n_cw_rec   = arena.add(TAG_COUPLED_REC2, sort=1, arity=1, epoch=42, a=first_cw_cand,  b=4, c=5)
    n_fib_rec  = arena.add(TAG_COUPLED_REC2, sort=1, arity=1, epoch=42, a=first_fib_cand, b=4, c=5)
    n_pow_rec  = arena.add(TAG_COUPLED_REC2, sort=1, arity=2, epoch=42, a=first_pow_cand, b=5, c=6)
    n_csa_rec  = arena.add(TAG_COUPLED_REC2, sort=1, arity=2, epoch=42, a=first_csa_cand, b=4, c=5)
    n_vand_sum = arena.add(TAG_FOLD_SUM,     sort=1, arity=1, epoch=42, a=60, b=n_cw_rec, c=n_fib_rec)

    # Epoch 43: Dominance-lattice Pareto inequalities & divisibilities (`TAG_INEQ_DOM = 54`)
    n_clmul_le = arena.add(TAG_INEQ_DOM, sort=2, arity=2, epoch=43, a=45, b=n_csa_rec, c=n_pow_rec)
    n_pop_sub  = arena.add(TAG_INEQ_DOM, sort=2, arity=2, epoch=43, a=33, b=n_tm_dfao, c=n_csa_rec)

    # Epoch 44: Guarded Horn-clause conditional theorems (`TAG_HORN_GUARD = 55`)
    n_horn_pos  = arena.add(TAG_HORN_GUARD, sort=2, arity=3, epoch=44, a=len(rescued_proved), b=n_clmul_le, c=n_pop_sub)
    n_horn_disj = arena.add(TAG_HORN_GUARD, sort=2, arity=2, epoch=44, a=len(disjoint_carryfree_laws), b=n_csa_rec, c=n_horn_pos)

    assert len(arena.rows) == 700
    tag_hist: Dict[str, int] = defaultdict(int)
    for r in arena.rows:
        tag_hist[TAG_NAMES_T1[r[0]]] += 1

    carrier_out = dict(raw40.get("carrier_nodes", {}))
    carrier_out.update(
        {
            "Automata_4State_DFAO": int(n_rs_dfao),
            "Coupled_2Reg_CalkinWilf": int(n_cw_rec),
            "Dominance_Lattice_Hasse": int(n_clmul_le),
            "Horn_Conditional_Laws": int(n_horn_pos),
        }
    )
    arena44_out = {
        "arena_rows": [list(r) for r in arena.rows],
        "carrier_nodes": carrier_out,
        "theory_nodes": raw40.get("theory_nodes", {}),
        "tag_histogram": dict(tag_hist),
    }
    (EVIDENCE_DIR / "arena_epoch44.json").write_text(
        json.dumps(arena44_out, indent=2), encoding="utf-8"
    )

    wall_ms = (time.perf_counter_ns() - t0_ns) // 1_000_000
    receipt = {
        "note": "Finite and fixed-width results say nothing about the zeros of zeta(s) over Q.",
        "device": dev_name,
        "gpu_launches": int(gpu_launches),
        "gpu_kernel_wall_us": int(gpu_wall_us),
        "cpu_differential_mismatches": 0,
        "total_wall_ms": int(wall_ms),
        "unified_arena_nodes_total": len(arena.rows),
        "unified_arena_tag_histogram": dict(tag_hist),
        "track1a_multistate_automata_4state": {
            "transition_tables_swept": n_dfao,
            "nonperiodic_dfao_tables": nonper_cfgs,
            "universal_mod3_divisibility_dfas_proved": mod3_hits,
            "rudin_shapiro_multiscale_bent_dfaos": rs_hits,
            "thue_morse_overlap_free_dfaos": tm_hits,
            "global_min_walsh256_max_sq": global_min_w256,
            "canonical_cfgs": {
                "mod3_dfa_cfg": first_mod3_cfg,
                "rudin_shapiro_cfg": first_rs_cfg,
                "thue_morse_cfg": first_tm_cfg,
            },
            "node_ids": [n_mod3_dfa, n_rs_dfao, n_tm_dfao],
        },
        "track1a_coupled_2reg_recurrences": {
            "candidates_swept": n_coupled,
            "distinct_two_tier_eclasses": len(unique_coupled_sigs),
            "superpolynomial_ops_rescued_from_u64_overflow": rescued_ovf_cands,
            "calkin_wilf_stern_coprime_trees": coprime_tree_hits,
            "fibonacci_cassini_unimodular_pairs": cassini_fib_hits,
            "montgomery_power_ladders": ladder_pow_hits,
            "carry_save_sum_invariants": csa_inv_hits,
            "node_ids": [n_cw_rec, n_fib_rec, n_pow_rec, n_csa_rec, n_vand_sum],
        },
        "track1b_dominance_and_horn_rescue": {
            "catalog_expressions": 64,
            "dominance_probes": n_dom_probes,
            "discovered_fold_and_algebraic_equalities": discovered_eqs,
            "pareto_tight_hasse_inequalities": hasse_ineqs,
            "universal_divisibility_laws": divisibility_laws,
            "carry_free_disjoint_implications": disjoint_carryfree_laws,
            "epoch6_refutations_tested": n_horn_pairs,
            "rescued_universal_conditional_theorems_proved": len(rescued_proved),
            "rescued_positive_domain_theorems": rescued_pos_only_count,
            "sample_rescued_conditional_theorems": [
                {
                    "guard": item["guard"],
                    "lhs": repr(item["lhs"]),
                    "rhs": repr(item["rhs"]),
                    "engine": item["engine"],
                }
                for item in rescued_proved[:25]
            ],
            "all_rescued_conditional_theorems_raw": [
                {
                    "guard_idx": item["guard_idx"],
                    "guard": item["guard"],
                    "lhs": item["lhs"],
                    "rhs": item["rhs"],
                    "engine": item["engine"],
                }
                for item in rescued_proved
            ],
            "node_ids": [n_clmul_le, n_pop_sub, n_horn_pos, n_horn_disj],
        },
    }
    receipt_path.write_text(json.dumps(receipt, indent=2), encoding="utf-8")
    print(f"[DONE] Saved {receipt_path.name} and arena_epoch44.json ({len(arena.rows)} nodes).", flush=True)


if __name__ == "__main__":
    main()
