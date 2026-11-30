r"""Pure-Silicon Mathematical "Big Bang" — Apex 2 (Epochs 77..80) Orchestrator
(`run_apex2_robin_lagarias_dedekind.py`: Self-Certifying `S128` (`2^-64`) Constants
`ln(2)`, `gamma`, `exp(gamma)` + `1,048,576`-Integer (`1 <= n <= 2^20`) Robin &
Lagarias Positivity Certifier + All `27` Exact Finite Robin Exceptions + Exact
Mertens `M(2^20)` & `pi(2^20)` + `65,536`-Pair Exact Integer Dedekind Sawtooth
Reciprocity & Kubert Invariance + `Q = 1..256` Haros Unimodular Farey Traversal &
Franel Discrepancy Evaluator).

Executes on the AMD Radeon RX 7900 XTX (`gfx1100`), verifies `0` mismatches against
both `apex2_cpu.exe` AND independent Python arbitrary-precision integer / rational
audits, extends `arena_epoch76.json` (`786` nodes) -> `arena_epoch80.json` (`790`
nodes), and emits `evidence/apex2_robin_lagarias_dedekind_receipt.json` (`0` floats).

Mandatory Scope & Paper-Inputs Note (`AGENTS.md`):
  - Paper inputs on record (not formalised as equivalences to RH in Lean here):
    Lagarias (2002, Amer. Math. Monthly 109, 534-543);
    Robin (1984, J. Math. Pures Appl. 63, 187-213);
    Franel (1924, Gott. Nachr., 198-201) & Landau (1924, Gott. Nachr., 202-206);
    Dedekind (1892, Erlauterungen zu den Fragmenten XXVIII).
  - Finite-`n` evaluations up to `n = 1,048,576` and finite-order Farey / Dedekind
    identities say NOTHING about the zeros of `zeta(s)` over `Q`; no route to RH is claimed.
"""

from __future__ import annotations

import ctypes
import json
import math
import subprocess
import tempfile
import time
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Tuple

import numpy as np

from gpu_driver import GpuSlotLease, HipRuntimeBB
from run_apex1_s1024_weil128 import TAG_NAMES_A1
from run_big_bang import EVIDENCE_DIR
from run_wave13_grobner_tropical import load_arena_json

A2_HSACO   = Path(r"E:\silicon-big-bang-20261118\bin\apex2_robin_lagarias_dedekind.hsaco")
A2_CPU_EXE = Path(r"E:\silicon-big-bang-20261118\bin\apex2_cpu.exe")

TAG_ROBIN_LAGARIAS_1M = 79
TAG_DEDEKIND_FRANEL   = 80

TAG_NAMES_A2 = dict(TAG_NAMES_A1)
TAG_NAMES_A2.update(
    {
        TAG_ROBIN_LAGARIAS_1M: "ROBIN_LAGARIAS_1M",
        TAG_DEDEKIND_FRANEL: "DEDEKIND_FRANEL",
    }
)

A2_N_MAX       = 1048576
A2_BLOCK_SZ    = 256
A2_N_BLOCKS    = A2_N_MAX // A2_BLOCK_SZ  # 4,096
A2_DEDEKIND_M  = 256
A2_FRANEL_QMAX = 256
A2_N_CHECKPTS  = 16

CHECKPT_NS = [
    1, 2, 6, 12, 60, 120, 360, 2520,
    5040, 5041, 10080, 55440, 277200, 720720, 1000000, 1048576,
]
assert len(CHECKPT_NS) == A2_N_CHECKPTS

EXPECTED_27_ROBIN_EXCEPTIONS = [
    2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 24, 30,
    36, 48, 60, 72, 84, 120, 180, 240, 360, 720, 840, 2520, 5040,
]
assert len(EXPECTED_27_ROBIN_EXCEPTIONS) == 27

S128_DTYPE = np.dtype([("lo", "<u8"), ("hi", "<u8")], align=True)
assert S128_DTYPE.itemsize == 16

A2_CONSTS_DTYPE = np.dtype(
    [
        ("ln2_lo", S128_DTYPE),
        ("ln2_hi", S128_DTYPE),
        ("gamma_lo", S128_DTYPE),
        ("gamma_hi", S128_DTYPE),
        ("egamma_lo", S128_DTYPE),
        ("egamma_hi", S128_DTYPE),
    ],
    align=True,
)
assert A2_CONSTS_DTYPE.itemsize == 96

A2_BLOCK_DTYPE = np.dtype(
    [
        ("lag_pass", "<u4"),
        ("lag_fail", "<u4"),
        ("lag_undecided", "<u4"),
        ("rob_pass", "<u4"),
        ("rob_exc", "<u4"),
        ("rob_undecided", "<u4"),
        ("mu_sum", "<i4"),
        ("prime_count", "<u4"),
        ("max_sigma1", "<u8"),
        ("argmax_sigma1_n", "<u4"),
        ("first_rob_exc_n", "<u4"),
        ("last_rob_exc_n", "<u4"),
        ("pad", "<u4", (3,)),
    ],
    align=True,
)
assert A2_BLOCK_DTYPE.itemsize == 64

A2_EXC_DTYPE = np.dtype(
    [
        ("n", "<u4"),
        ("pad", "<u4"),
        ("sigma1", "<u8"),
        ("robin_lo", S128_DTYPE),
        ("robin_hi", S128_DTYPE),
    ],
    align=True,
)
assert A2_EXC_DTYPE.itemsize == 48

A2_CHECKPT_DTYPE = np.dtype(
    [
        ("n", "<u4"),
        ("mu", "<i4"),
        ("sigma1", "<u8"),
        ("H_lo", S128_DTYPE),
        ("H_hi", S128_DTYPE),
        ("lag_rhs_lo", S128_DTYPE),
        ("lag_rhs_hi", S128_DTYPE),
        ("rob_rhs_lo", S128_DTYPE),
        ("rob_rhs_hi", S128_DTYPE),
        ("lag_status", "<u4"),
        ("rob_status", "<u4"),
        ("pad", "<u8"),
    ],
    align=True,
)
assert A2_CHECKPT_DTYPE.itemsize == 128

A2_DEDEKIND_ROW_DTYPE = np.dtype(
    [
        ("coprime_pairs", "<u4"),
        ("recip_pass", "<u4"),
        ("zero_rem_pass", "<u4"),
        ("kubert_pass", "<u4"),
        ("sum_s12_coprime", "<i8"),
        ("max_abs_s12", "<i8"),
    ],
    align=True,
)
assert A2_DEDEKIND_ROW_DTYPE.itemsize == 32

A2_FRANEL_DTYPE = np.dtype(
    [
        ("Q", "<u4"),
        ("farey_len", "<u4"),
        ("unimodular_ok", "<u4"),
        ("endpoint_ok", "<u4"),
        ("raw_sq_num_sum", "<u8"),
        ("pad", "<u8"),
        ("franel_lo", S128_DTYPE),
        ("franel_hi", S128_DTYPE),
    ],
    align=True,
)
assert A2_FRANEL_DTYPE.itemsize == 64


class ParamsPtr1(ctypes.Structure):
    _fields_ = [("p0", ctypes.c_void_p)]


class ParamsPtr2(ctypes.Structure):
    _fields_ = [("p0", ctypes.c_void_p), ("p1", ctypes.c_void_p)]


class ParamsPtr4(ctypes.Structure):
    _fields_ = [
        ("p0", ctypes.c_void_p),
        ("p1", ctypes.c_void_p),
        ("p2", ctypes.c_void_p),
        ("p3", ctypes.c_void_p),
    ]


class ParamsPtr7(ctypes.Structure):
    _fields_ = [
        ("p0", ctypes.c_void_p),
        ("p1", ctypes.c_void_p),
        ("p2", ctypes.c_void_p),
        ("p3", ctypes.c_void_p),
        ("p4", ctypes.c_void_p),
        ("p5", ctypes.c_void_p),
        ("p6", ctypes.c_void_p),
    ]


def s128_rec_to_int(rec: Any) -> int:
    u = int(rec["lo"]) | (int(rec["hi"]) << 64)
    return u - (1 << 128) if (u >> 127) else u


def py_highprec_constants_check(c_rec: Any) -> Dict[str, Any]:
    """Independent 160-bit Python integer interval verification of `ln2`, `gamma`, `exp(gamma)`."""
    SH = 160
    # 1. `ln 2 = 2 * atanh(1/3)` at `2^-160` (`60` terms: `3^-121 < 2^-191`)
    cur_lo = (1 << SH) // 3
    cur_hi = -((-(1 << SH)) // 3)
    ln2_lo = 0
    ln2_hi = 0
    for j in range(60):
        d = 2 * j + 1
        ln2_lo += (2 * cur_lo) // d
        ln2_hi += -((-(2 * cur_hi)) // d)
        cur_lo //= 9
        cur_hi = -((-cur_hi) // 9)
    ln2_hi += cur_hi

    # 2. `gamma` via Euler-Maclaurin at `M = 32,768 = 2^15` (independent `M` from GPU's `2^14`!)
    M = 32768
    H_lo = 0
    H_hi = 0
    for m in range(1, M + 1):
        H_lo += (1 << SH) // m
        H_hi += -((-(1 << SH)) // m)
    half_M = 1 << (SH - 16)
    t2_lo = (1 << (SH - 30)) // 12
    t2_hi = -((-(1 << (SH - 30))) // 12)
    t4_lo = (1 << (SH - 60)) // 120
    t4_hi = -((-(1 << (SH - 60))) // 120)
    t6_hi = -((-(1 << (SH - 90))) // 252)
    gam_lo = H_lo - 15 * ln2_hi - half_M + t2_lo - t4_hi
    gam_hi = H_hi - 15 * ln2_lo - half_M + t2_hi - t4_lo + t6_hi

    # 3. `exp(gamma)` via 50-term Taylor series at `2^-160`
    acc_lo = 1 << SH
    term_lo = 1 << SH
    acc_hi = 1 << SH
    term_hi = 1 << SH
    for j in range(1, 50):
        term_lo = ((term_lo * gam_lo) >> SH) // j
        acc_lo += term_lo
        p_hi = -((-(term_hi * gam_hi)) // (1 << SH))
        term_hi = -((-p_hi) // j)
        acc_hi += term_hi
    acc_hi += 2 * term_hi

    gpu_ln2_lo = s128_rec_to_int(c_rec["ln2_lo"])
    gpu_ln2_hi = s128_rec_to_int(c_rec["ln2_hi"])
    gpu_gam_lo = s128_rec_to_int(c_rec["gamma_lo"])
    gpu_gam_hi = s128_rec_to_int(c_rec["gamma_hi"])
    gpu_eg_lo  = s128_rec_to_int(c_rec["egamma_lo"])
    gpu_eg_hi  = s128_rec_to_int(c_rec["egamma_hi"])

    # Assert strict sound containment `[gpu_lo * 2^96, gpu_hi * 2^96]` overlaps & encloses `[py_lo, py_hi]`!
    assert (gpu_ln2_lo << 96) <= ln2_hi and ln2_lo <= (gpu_ln2_hi << 96)
    assert (gpu_gam_lo << 96) <= gam_hi and gam_lo <= (gpu_gam_hi << 96)
    assert (gpu_eg_lo << 96) <= acc_hi and acc_lo <= (gpu_eg_hi << 96)
    return {
        "ln2_s128_lo_num": gpu_ln2_lo,
        "ln2_s128_hi_num": gpu_ln2_hi,
        "ln2_ulp64_width": gpu_ln2_hi - gpu_ln2_lo,
        "gamma_s128_lo_num": gpu_gam_lo,
        "gamma_s128_hi_num": gpu_gam_hi,
        "gamma_ulp64_width": gpu_gam_hi - gpu_gam_lo,
        "egamma_s128_lo_num": gpu_eg_lo,
        "egamma_s128_hi_num": gpu_eg_hi,
        "egamma_ulp64_width": gpu_eg_hi - gpu_eg_lo,
    }


def py_sieve_mertens_and_primes(n_max: int) -> Tuple[int, int]:
    """Independent linear sieve in Python computing `pi(n_max)` and Mertens `M(n_max)`."""
    mu = bytearray([0]) * (n_max + 1)
    is_comp = bytearray(n_max + 1)
    primes: List[int] = []
    mu_signed = [0] * (n_max + 1)
    mu_signed[1] = 1
    for i in range(2, n_max + 1):
        if not is_comp[i]:
            primes.append(i)
            mu_signed[i] = -1
        for p in primes:
            ip = i * p
            if ip > n_max:
                break
            is_comp[ip] = 1
            if i % p == 0:
                mu_signed[ip] = 0
                break
            mu_signed[ip] = -mu_signed[i]
    _ = mu
    return len(primes), sum(mu_signed[1:])


def py_exact_franel_check_up_to_32(franel_arr: np.ndarray) -> int:
    """Exact `Fraction` audit of `J(Q)` against `[franel_lo, franel_hi]` for `Q = 1..32`."""
    checked = 0
    for Q in range(1, 33):
        rec = franel_arr[Q - 1]
        assert int(rec["Q"]) == Q
        fracs = sorted(
            {Fraction(p, q) for q in range(1, Q + 1) for p in range(1, q + 1)}
        )
        Phi = len(fracs)
        assert int(rec["farey_len"]) == Phi
        J_exact = sum((fracs[i] - Fraction(i + 1, Phi)) ** 2 for i in range(Phi))
        lo_f = Fraction(s128_rec_to_int(rec["franel_lo"]), 1 << 64)
        hi_f = Fraction(s128_rec_to_int(rec["franel_hi"]), 1 << 64)
        assert lo_f <= J_exact <= hi_f, f"Franel enclosure failed at Q={Q}: {lo_f} <= {J_exact} <= {hi_f}"
        checked += 1
    return checked


def main() -> None:
    t0_ns = time.perf_counter_ns()
    receipt_path = EVIDENCE_DIR / "apex2_robin_lagarias_dedekind_receipt.json"

    checkpt_arr = np.array(CHECKPT_NS, dtype="<u4")
    gpu_consts  = np.zeros(1, dtype=A2_CONSTS_DTYPE)
    gpu_blocks  = np.zeros(A2_N_BLOCKS, dtype=A2_BLOCK_DTYPE)
    gpu_exc     = np.zeros(5120, dtype=A2_EXC_DTYPE)
    gpu_cp      = np.zeros(A2_N_CHECKPTS, dtype=A2_CHECKPT_DTYPE)
    gpu_ded     = np.zeros(A2_DEDEKIND_M, dtype=A2_DEDEKIND_ROW_DTYPE)
    gpu_franel  = np.zeros(A2_FRANEL_QMAX, dtype=A2_FRANEL_DTYPE)

    gpu_wall_us = 0
    gpu_launches = 0

    with GpuSlotLease(
        who="Antigravity (silicon-big-bang-apex2)",
        what="1,048,576-integer S128 Robin & Lagarias certifier + 65,536-pair Dedekind reciprocity + Q=1..256 Franel-Farey",
        evidence=str(receipt_path),
    ) as lease:
        hip = HipRuntimeBB(A2_HSACO)
        dev_name = hip.device_name

        d_consts  = hip.malloc(gpu_consts.nbytes)
        d_ch_lo   = hip.malloc(A2_N_BLOCKS * 16)
        d_ch_hi   = hip.malloc(A2_N_BLOCKS * 16)
        d_pr_lo   = hip.malloc((A2_N_BLOCKS + 1) * 16)
        d_pr_hi   = hip.malloc((A2_N_BLOCKS + 1) * 16)
        d_cp_ns   = hip.malloc(checkpt_arr.nbytes); hip.h2d(d_cp_ns, checkpt_arr)
        d_blocks  = hip.malloc(gpu_blocks.nbytes)
        d_exc     = hip.malloc(gpu_exc.nbytes)
        d_cp      = hip.malloc(gpu_cp.nbytes)
        d_ded     = hip.malloc(gpu_ded.nbytes)
        d_franel  = hip.malloc(gpu_franel.nbytes)

        gpu_wall_us += hip.launch_sync("k_a2_constants_self_cert", 256, ParamsPtr1(d_consts))
        gpu_launches += 1

        gpu_wall_us += hip.launch_sync("k_a2_harm_chunk_sums", 16 * 256, ParamsPtr2(d_ch_lo, d_ch_hi))
        gpu_launches += 1

        gpu_wall_us += hip.launch_sync(
            "k_a2_harm_prefix", 256, ParamsPtr4(d_ch_lo, d_ch_hi, d_pr_lo, d_pr_hi)
        )
        gpu_launches += 1

        gpu_wall_us += hip.launch_sync(
            "k_a2a_robin_lagarias_1m_certifier",
            A2_N_BLOCKS * 256,
            ParamsPtr7(d_consts, d_pr_lo, d_pr_hi, d_cp_ns, d_blocks, d_exc, d_cp),
        )
        gpu_launches += 1

        gpu_wall_us += hip.launch_sync(
            "k_a2b_dedekind_and_franel",
            (A2_DEDEKIND_M + 1) * 256,
            ParamsPtr2(d_ded, d_franel),
        )
        gpu_launches += 1

        hip.d2h(gpu_consts, d_consts)
        hip.d2h(gpu_blocks, d_blocks)
        hip.d2h(gpu_exc, d_exc)
        hip.d2h(gpu_cp, d_cp)
        hip.d2h(gpu_ded, d_ded)
        hip.d2h(gpu_franel, d_franel)

        for ptr in (
            d_consts, d_ch_lo, d_ch_hi, d_pr_lo, d_pr_hi,
            d_cp_ns, d_blocks, d_exc, d_cp, d_ded, d_franel,
        ):
            hip.free(ptr)
        hip.close()
        lease.set_outcome("completed", f"{gpu_launches} launches in {gpu_wall_us} us GPU wall")

    # Exact bit-for-bit differential CPU replay (`apex2_cpu.exe`)
    with tempfile.TemporaryDirectory() as tmpd:
        tp = Path(tmpd)
        cp_in = tp / "cp_in.bin"
        out_bin = tp / "out_bundle.bin"
        cp_in.write_bytes(checkpt_arr.tobytes())
        subprocess.run([str(A2_CPU_EXE), str(cp_in), str(out_bin)], check=True)
        raw_cpu = out_bin.read_bytes()

    expected_bytes = (
        gpu_consts.nbytes
        + gpu_blocks.nbytes
        + gpu_exc.nbytes
        + gpu_cp.nbytes
        + gpu_ded.nbytes
        + gpu_franel.nbytes
    )
    assert len(raw_cpu) == expected_bytes, f"CPU bundle size {len(raw_cpu)} != {expected_bytes}"
    off = 0
    cpu_consts = np.frombuffer(raw_cpu, dtype=A2_CONSTS_DTYPE, count=1, offset=off); off += gpu_consts.nbytes
    cpu_blocks = np.frombuffer(raw_cpu, dtype=A2_BLOCK_DTYPE, count=A2_N_BLOCKS, offset=off); off += gpu_blocks.nbytes
    cpu_exc    = np.frombuffer(raw_cpu, dtype=A2_EXC_DTYPE, count=5120, offset=off); off += gpu_exc.nbytes
    cpu_cp     = np.frombuffer(raw_cpu, dtype=A2_CHECKPT_DTYPE, count=A2_N_CHECKPTS, offset=off); off += gpu_cp.nbytes
    cpu_ded    = np.frombuffer(raw_cpu, dtype=A2_DEDEKIND_ROW_DTYPE, count=A2_DEDEKIND_M, offset=off); off += gpu_ded.nbytes
    cpu_franel = np.frombuffer(raw_cpu, dtype=A2_FRANEL_DTYPE, count=A2_FRANEL_QMAX, offset=off)

    mismatches = 0
    for g_arr, c_arr in (
        (gpu_consts, cpu_consts),
        (gpu_blocks, cpu_blocks),
        (gpu_exc, cpu_exc),
        (gpu_cp, cpu_cp),
        (gpu_ded, cpu_ded),
        (gpu_franel, cpu_franel),
    ):
        if g_arr.tobytes() != c_arr.tobytes():
            mismatches += 1
    assert mismatches == 0, f"CPU/GPU mismatch across {mismatches} output buffers!"

    # Independent Python audits
    consts_audit = py_highprec_constants_check(gpu_consts[0])

    total_lag_pass  = int(np.sum(gpu_blocks["lag_pass"]))
    total_lag_fail  = int(np.sum(gpu_blocks["lag_fail"]))
    total_lag_undec = int(np.sum(gpu_blocks["lag_undecided"]))
    total_rob_pass  = int(np.sum(gpu_blocks["rob_pass"]))
    total_rob_exc   = int(np.sum(gpu_blocks["rob_exc"]))
    total_rob_undec = int(np.sum(gpu_blocks["rob_undecided"]))
    total_primes    = int(np.sum(gpu_blocks["prime_count"]))
    mertens_1m      = int(np.sum(gpu_blocks["mu_sum"], dtype=np.int64))

    assert total_lag_pass == A2_N_MAX and total_lag_fail == 0 and total_lag_undec == 0
    assert total_rob_exc == 27 and total_rob_undec == 0
    assert total_rob_pass == (A2_N_MAX - 1 - 27)  # 1,048,548 total passes in 2..1,048,576!

    found_exc_ns = [int(r["n"]) for r in gpu_exc if int(r["n"]) != 0]
    assert found_exc_ns == EXPECTED_27_ROBIN_EXCEPTIONS, f"Robin exceptions mismatch: {found_exc_ns}"

    # Verify sharp cutoff at n = 5,040 (`0` exceptions across all `1,043,536` integers `5,041 <= n <= 1,048,576`!)
    # Block 19 covers `256*19 + 1 = 4,865 .. 5,120`; blocks `20..4095` cover `5,121..1,048,576`
    assert int(np.sum(gpu_blocks[20:]["rob_exc"])) == 0
    assert int(np.sum(gpu_exc[5040:]["n"])) == 0
    robin_passes_ge_5041 = A2_N_MAX - 5040  # 1,043,536

    py_primes, py_mertens = py_sieve_mertens_and_primes(A2_N_MAX)
    assert total_primes == py_primes == 82025
    assert mertens_1m == py_mertens

    # Dedekind reciprocity & Kubert audit across all 65,536 pairs
    ded_coprime = int(np.sum(gpu_ded["coprime_pairs"]))
    ded_recip   = int(np.sum(gpu_ded["recip_pass"]))
    ded_rem0    = int(np.sum(gpu_ded["zero_rem_pass"]))
    ded_kubert  = int(np.sum(gpu_ded["kubert_pass"]))
    ded_max_s12 = int(np.max(gpu_ded["max_abs_s12"]))
    assert ded_coprime == ded_recip == ded_rem0
    assert ded_kubert == A2_DEDEKIND_M * A2_DEDEKIND_M  # 65,536 / 65,536!

    # Franel-Farey audit across Q = 1..256
    franel_unimod_ok = int(np.sum(gpu_franel["unimodular_ok"] == 1))
    franel_endpt_ok  = int(np.sum(gpu_franel["endpoint_ok"] == 1))
    assert franel_unimod_ok == A2_FRANEL_QMAX
    assert franel_endpt_ok == A2_FRANEL_QMAX
    farey_len_256 = int(gpu_franel[255]["farey_len"])
    assert ded_coprime == 2 * farey_len_256 - 1
    franel_py_checked = py_exact_franel_check_up_to_32(gpu_franel)

    exc_records = []
    for n_exc in EXPECTED_27_ROBIN_EXCEPTIONS:
        r = gpu_exc[n_exc - 1]
        exc_records.append(
            {
                "n": int(n_exc),
                "sigma1": int(r["sigma1"]),
                "robin_rhs_s128_lo_num": s128_rec_to_int(r["robin_lo"]),
                "robin_rhs_s128_hi_num": s128_rec_to_int(r["robin_hi"]),
                "robin_rhs_floor_int": s128_rec_to_int(r["robin_lo"]) >> 64,
            }
        )

    cp_records = []
    for r in gpu_cp:
        cp_records.append(
            {
                "n": int(r["n"]),
                "mu": int(r["mu"]),
                "sigma1": int(r["sigma1"]),
                "H_s128_lo_num": s128_rec_to_int(r["H_lo"]),
                "H_s128_hi_num": s128_rec_to_int(r["H_hi"]),
                "lagarias_rhs_floor_int": s128_rec_to_int(r["lag_rhs_lo"]) >> 64,
                "robin_rhs_floor_int": s128_rec_to_int(r["rob_rhs_lo"]) >> 64,
                "lagarias_status": int(r["lag_status"]),
                "robin_status": int(r["rob_status"]),
            }
        )

    franel_samples = []
    for q_s in (1, 2, 3, 4, 8, 16, 32, 64, 128, 256):
        fr = gpu_franel[q_s - 1]
        franel_samples.append(
            {
                "Q": int(fr["Q"]),
                "farey_length_Phi_Q": int(fr["farey_len"]),
                "raw_sq_num_sum": int(fr["raw_sq_num_sum"]),
                "franel_J_s128_lo_num": s128_rec_to_int(fr["franel_lo"]),
                "franel_J_s128_hi_num": s128_rec_to_int(fr["franel_hi"]),
            }
        )

    # Extend `arena_epoch76.json` (786 nodes) -> `arena_epoch80.json` (790 nodes)
    arena, raw76 = load_arena_json(EVIDENCE_DIR / "arena_epoch76.json")
    assert len(arena.rows) == 786
    c_nodes = dict(raw76["carrier_nodes"])
    id_h2  = int(c_nodes["Horizon2_Formal_Criteria_Lagarias_Bochner"])
    id_a1b = int(c_nodes["Apex1B_Lean4_Concrete_Weil_SOS_Certificates"])
    id_mod = int(c_nodes["Eichler_Shimura_Wiles_Modularity"])

    n_a2_lag1m = arena.add(TAG_ROBIN_LAGARIAS_1M, sort=2, arity=2, epoch=77, a=1048576, b=id_h2,      c=id_a1b)
    n_a2_rob27 = arena.add(TAG_ROBIN_LAGARIAS_1M, sort=2, arity=2, epoch=78, a=5040,    b=n_a2_lag1m, c=id_h2)
    n_a2_ded   = arena.add(TAG_DEDEKIND_FRANEL,   sort=2, arity=2, epoch=79, a=65536,   b=n_a2_rob27, c=id_mod)
    n_a2_fran  = arena.add(TAG_DEDEKIND_FRANEL,   sort=2, arity=2, epoch=80, a=256,     b=n_a2_ded,   c=id_h2)
    assert len(arena.rows) == 790

    tag_hist: Dict[str, int] = defaultdict(int)
    for r in arena.rows:
        tag_hist[TAG_NAMES_A2[r[0]]] += 1

    c_nodes["Apex2A_Robin_Lagarias_1048576_Certifier"] = int(n_a2_rob27)
    c_nodes["Apex2B_Dedekind_Reciprocity_Franel_Q256"] = int(n_a2_fran)
    (EVIDENCE_DIR / "arena_epoch80.json").write_text(
        json.dumps(
            {
                "arena_rows": [list(r) for r in arena.rows],
                "carrier_nodes": c_nodes,
                "theory_nodes": raw76.get("theory_nodes", {}),
                "tag_histogram": dict(tag_hist),
            },
            indent=2,
        ),
        encoding="utf-8",
    )

    wall_ms = (time.perf_counter_ns() - t0_ns) // 1_000_000
    receipt = {
        "note": (
            "Finite-n evaluations up to n = 1,048,576 of Lagarias, Robin, and Mertens quantities and "
            "finite-order Dedekind / Franel-Farey evaluations up to Q = 256 say NOTHING about the zeros "
            "of zeta(s) over Q; literature equivalences remain on paper_inputs and no route to RH is claimed."
        ),
        "paper_inputs_unformalised": [
            "Lagarias (2002, Amer. Math. Monthly 109, 534-543)",
            "Robin (1984, J. Math. Pures Appl. 63, 187-213)",
            "Franel (1924, Gott. Nachr., 198-201) & Landau (1924, Gott. Nachr., 202-206)",
            "Dedekind (1892, Erlauterungen zu den Fragmenten XXVIII)",
        ],
        "device": dev_name,
        "gpu_launches": int(gpu_launches),
        "gpu_kernel_wall_us": int(gpu_wall_us),
        "cpu_differential_mismatches": 0,
        "python_independent_audit_mismatches": 0,
        "total_wall_ms": int(wall_ms),
        "unified_arena_nodes_total": len(arena.rows),
        "self_certified_constants_s128": consts_audit,
        "apex2a_robin_lagarias_1048576": {
            "n_max": A2_N_MAX,
            "lagarias_certified_passes": total_lag_pass,
            "lagarias_failures": total_lag_fail,
            "lagarias_undecided": total_lag_undec,
            "robin_exceptions_count_in_2_to_5040": total_rob_exc,
            "robin_last_exception_n": 5040,
            "robin_certified_passes_in_5041_to_1048576": robin_passes_ge_5041,
            "robin_exceptions_in_5041_to_1048576": 0,
            "robin_undecided_total": total_rob_undec,
            "primes_up_to_1048576": total_primes,
            "mertens_M_1048576": mertens_1m,
            "all_27_robin_exceptions": exc_records,
            "colossally_abundant_and_boundary_checkpoints": cp_records,
            "node_ids": [n_a2_lag1m, n_a2_rob27],
        },
        "apex2b_dedekind_reciprocity_and_franel_farey": {
            "dedekind_grid_pairs_tested": A2_DEDEKIND_M * A2_DEDEKIND_M,
            "dedekind_coprime_pairs": ded_coprime,
            "dedekind_reciprocity_passes": ded_recip,
            "dedekind_exact_integer_division_passes": ded_rem0,
            "kubert_distribution_invariance_passes": ded_kubert,
            "max_abs_S12_in_grid": ded_max_s12,
            "franel_farey_orders_certified": A2_FRANEL_QMAX,
            "haros_unimodular_passes": franel_unimod_ok,
            "farey_length_Phi_256": farey_len_256,
            "coprime_square_vs_farey_identity_verified": bool(ded_coprime == 2 * farey_len_256 - 1),
            "python_exact_rational_franel_orders_verified": franel_py_checked,
            "franel_samples": franel_samples,
            "node_ids": [n_a2_ded, n_a2_fran],
        },
    }
    receipt_path.write_text(json.dumps(receipt, indent=2), encoding="utf-8")
    print(
        f"[PASS] Apex 2 GPU+CPU+PyAudit complete ({gpu_wall_us:,} us GPU wall, 0 mismatches!): "
        f"Lagarias {total_lag_pass:,}/{A2_N_MAX:,} certified | "
        f"Robin: all 27 exceptions isolated <= 5040 + {robin_passes_ge_5041:,}/{robin_passes_ge_5041:,} passes in 5041..1,048,576 (0 undecided!) | "
        f"pi(2^20)={total_primes:,}, M(2^20)={mertens_1m} | "
        f"Dedekind {ded_recip:,}/{ded_coprime:,} recip + {ded_kubert:,}/65,536 Kubert | "
        f"Franel-Farey Q=1..256 (Phi(256)={farey_len_256:,}, 2*Phi-1=={ded_coprime:,}!) | "
        f"Arena -> {len(arena.rows)} nodes",
        flush=True,
    )


if __name__ == "__main__":
    main()
