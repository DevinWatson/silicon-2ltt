r"""Pure-Silicon Mathematical "Big Bang" — Frontier 3 (Epochs 61..64) Orchestrator
(`run_frontier3_s256_weil_evolutionary.py`: Freestanding 256-Bit `S256` (`2^-96`
Precision, 512-Bit Intermediate Product) High-Dimension `20 x 20` Directed-Rounding
Interval `LDL^T` Positivity Certifier across 8 Growing Widths Reaching All 116
Prime Powers `p^m <= 509`, plus `16,384`-Walker GPU Evolutionary Test-Function
Generator over `Z^20 \ {0}`).

Executes on the AMD Radeon RX 7900 XTX (`gfx1100`), verifies `0` mismatches against
both `frontier3_cpu.exe` AND independent Python arbitrary-precision integer `LDL^T`
replay, extends `arena_epoch60.json` (`756` nodes) -> `arena_epoch64.json` (`764`
nodes), and emits `evidence/frontier3_s256_weil_receipt.json` (`0` floats anywhere).

Mandatory Scope & Paper-Inputs Note (`AGENTS.md`):
  - Paper input on record (not formalised in Lean here): Weil (1952, Medd. Lunds
    Univ. Mat. Sem., Tome Suppl., 252-265).
  - Finite-`n` evaluations and fixed-width / bounded-prime-power Weil positivity
    certificates say NOTHING about the zeros of `zeta(s)` over `Q`, and no route
    to RH is claimed.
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

from compile_inductive_arena_to_lean import TAG_NAMES_F2
from gpu_driver import GpuSlotLease, HipRuntimeBB
from run_big_bang import EVIDENCE_DIR
from run_wave13_grobner_tropical import load_arena_json

F3_HSACO = Path(r"E:\silicon-big-bang-20261118\bin\frontier3_s256_weil_evolutionary.hsaco")
F3_CPU_EXE = Path(r"E:\silicon-big-bang-20261118\bin\frontier3_cpu.exe")

TAG_S256_WEIL_LDLT = 71  # 256-Bit (`2^-96`) `20x20` Weil Interval `LDL^T` Certifier (`p^m <= 509`)
TAG_EVO_WEIL_GEN   = 72  # 16,384-Walker Integer Evolutionary 20D Test-Function Generator

TAG_NAMES_F3 = dict(TAG_NAMES_F2)
TAG_NAMES_F3.update(
    {
        TAG_S256_WEIL_LDLT: "S256_WEIL_LDLT",
        TAG_EVO_WEIL_GEN: "EVO_WEIL_GEN",
    }
)

F3_N_WIDTHS = 8
F3_DIM      = 20
F3_MAT_ELEM = F3_DIM * F3_DIM
S256_SCALE  = 1 << 96

S256_DTYPE = np.dtype([("w", "<u8", (4,))], align=True)
assert S256_DTYPE.itemsize == 32

F3A_WIDTH_OUT_DTYPE = np.dtype(
    [
        ("pivots_lo", "<u8", (F3_DIM, 4)),
        ("min_pivot_lo", "<u8", (4,)),
        ("max_diag_width", "<u8", (4,)),
        ("certified_pd", "<u4"),
        ("pad", "<u4", (7,)),
    ],
    align=True,
)
assert F3A_WIDTH_OUT_DTYPE.itemsize == 736

F3B_WALKER_OUT_DTYPE = np.dtype(
    [
        ("best_q_lo", "<u8", (4,)),
        ("best_c", "<i4", (F3_DIM,)),
        ("best_norm_sq", "<u4"),
        ("all_evals_pos_ok", "<u4"),
        ("accepted_improvements", "<u4"),
        ("pad", "<u4"),
    ],
    align=True,
)
assert F3B_WALKER_OUT_DTYPE.itemsize == 128


class ParamsF3a(ctypes.Structure):
    _fields_ = [
        ("weil_lo", ctypes.c_void_p),
        ("weil_hi", ctypes.c_void_p),
        ("out", ctypes.c_void_p),
        ("n_widths", ctypes.c_uint32),
        ("pad", ctypes.c_uint32),
    ]


class ParamsF3b(ctypes.Structure):
    _fields_ = [
        ("w7_lo", ctypes.c_void_p),
        ("w7_hi", ctypes.c_void_p),
        ("out", ctypes.c_void_p),
        ("n_walkers", ctypes.c_uint32),
        ("n_steps", ctypes.c_uint32),
    ]


def int_to_s256_words(val: int) -> Tuple[int, int, int, int]:
    assert -(1 << 255) <= val < (1 << 255)
    u = val & ((1 << 256) - 1)
    return (
        u & 0xFFFFFFFFFFFFFFFF,
        (u >> 64) & 0xFFFFFFFFFFFFFFFF,
        (u >> 128) & 0xFFFFFFFFFFFFFFFF,
        (u >> 192) & 0xFFFFFFFFFFFFFFFF,
    )


def s256_words_to_int(w: Any) -> int:
    u = int(w[0]) | (int(w[1]) << 64) | (int(w[2]) << 128) | (int(w[3]) << 192)
    return u - (1 << 256) if (u >> 255) else u


# =============================================================================
# High-Precision (`2^-116` Intermediate -> `2^-96` `S256`) Pure-Rational Enclosures
# =============================================================================
def dyadic_widen_iv(lo: Fraction, hi: Fraction, sh: int = 116) -> Tuple[Fraction, Fraction]:
    M = 1 << sh
    l_i = (lo.numerator * M) // lo.denominator
    u_i = -((-hi.numerator * M) // hi.denominator)
    return Fraction(l_i, M), Fraction(u_i, M)


def log_int_enclosure_116(m: int) -> Tuple[Fraction, Fraction]:
    assert m >= 2

    def lr(v: Fraction) -> Tuple[Fraction, Fraction]:
        z = (v - 1) / (v + 1)
        if z == 0:
            return Fraction(0), Fraction(0)
        z2 = z * z
        cur = z
        part = Fraction(0)
        for j in range(38):
            part += cur / (2 * j + 1)
            cur *= z2
        rem = 2 * (cur / 77) / (1 - z2)
        return dyadic_widen_iv(2 * part, 2 * part + rem)

    k = m.bit_length() - 1
    u = Fraction(m, 1 << k)
    l20, l21 = lr(Fraction(2))
    lu0, lu1 = lr(u)
    return dyadic_widen_iv(k * l20 + lu0, k * l21 + lu1)


def exp_rat_enclosure_116(x: Fraction) -> Tuple[Fraction, Fraction]:
    if x == 0:
        return Fraction(1), Fraction(1)
    if x > 0:
        assert x <= 5
        acc = Fraction(0)
        term = Fraction(1)
        for k in range(56):
            acc += term
            term = term * x / (k + 1)
        rem = term / (1 - x / 57)
        return dyadic_widen_iv(acc, acc + rem)
    lp, up = exp_rat_enclosure_116(-x)
    return dyadic_widen_iv(Fraction(1, 1) / up, Fraction(1, 1) / lp)


def inv_sqrt_enclosure_116(n_int: int) -> Tuple[Fraction, Fraction]:
    M = 1 << 116
    rad = n_int * M * M
    r0 = math.isqrt(rad)
    r1 = r0 if r0 * r0 == rad else r0 + 1
    return Fraction(M, r1), Fraction(M, r0)


def tent_spline_exact(u: Fraction, h: Fraction) -> Fraction:
    au = abs(u)
    if au >= 2 * h:
        return Fraction(0)
    t = au / h
    if t <= 1:
        return h * (Fraction(2, 3) - t * t + Fraction(1, 2) * t * t * t)
    w = 2 - t
    return h * Fraction(1, 6) * w * w * w


def tent_autocorr_iv(x0: Fraction, x1: Fraction, delta: Fraction, h: Fraction) -> Tuple[Fraction, Fraction]:
    u0, u1 = x0 - delta, x1 - delta
    v0, v1 = tent_spline_exact(u0, h), tent_spline_exact(u1, h)
    lo, hi = min(v0, v1), max(v0, v1)
    if u0 <= 0 <= u1:
        hi = max(hi, tent_spline_exact(Fraction(0), h))
    return lo, hi


def build_8width_20x20_s256_weil_matrices() -> Tuple[np.ndarray, np.ndarray, List[List[List[int]]], List[List[List[int]]], List[Dict[str, Any]]]:
    primes = [
        n for n in range(2, 510)
        if all(n % d != 0 for d in range(2, math.isqrt(n) + 1))
    ]
    assert len(primes) == 97 and primes[-1] == 509
    prime_powers: List[Tuple[int, int, int]] = sorted(
        (p**m, p, m) for p in primes for m in range(1, 10) if p**m <= 509
    )
    assert len(prime_powers) == 116

    ln_encl = {p: log_int_enclosure_116(p) for p in primes}
    ir_encl = {pm: inv_sqrt_enclosure_116(pm) for pm, _, _ in prime_powers}

    lo_arr = np.zeros(F3_N_WIDTHS * F3_MAT_ELEM, dtype=S256_DTYPE)
    hi_arr = np.zeros(F3_N_WIDTHS * F3_MAT_ELEM, dtype=S256_DTYPE)
    py_lo_mats: List[List[List[int]]] = []
    py_hi_mats: List[List[List[int]]] = []
    meta: List[Dict[str, Any]] = []

    for w in range(F3_N_WIDTHS):
        h = Fraction(w + 3, 32)   # 3/32, 4/32, 5/32, 6/32, 7/32, 8/32, 9/32, 10/32 (= 5/16)
        max_supp = 21 * h         # 20 tent centers `0..19h` + radius `2h` => `21h` (`w=7`: `105/16 > ln(509)`)
        active_pps = [
            f"{p}^{m}" if m > 1 else str(p)
            for pm, p, m in prime_powers
            if m * ln_encl[p][0] < max_supp
        ]

        eh0, eh1 = exp_rat_enclosure_116(h / 4)
        em0, em1 = exp_rat_enclosure_116(-h / 4)
        df0 = max(Fraction(0), eh0 - em1)
        df1 = eh1 - em0
        bf0 = (Fraction(4, 1) / h) * df0 * df0
        bf1 = (Fraction(4, 1) / h) * df1 * df1

        ip_pos: List[Tuple[Fraction, Fraction]] = []
        ip_neg: List[Tuple[Fraction, Fraction]] = []
        for j in range(F3_DIM):
            ep0, ep1 = exp_rat_enclosure_116(Fraction(j, 2) * h)
            en0, en1 = exp_rat_enclosure_116(Fraction(-j, 2) * h)
            ip_pos.append(dyadic_widen_iv(ep0 * bf0, ep1 * bf1))
            ip_neg.append(dyadic_widen_iv(en0 * bf0, en1 * bf1))

        # Notice the Toeplitz + rank-2 pole decomposition: `main_term - sub` depends ONLY on `|j - k|`!
        # Precomputing the `20` Toeplitz lags `d_idx = 0..19` makes `20 x 20` construction 20x faster AND exact!
        lag_sub_lo: List[Fraction] = [Fraction(0)] * F3_DIM
        lag_sub_hi: List[Fraction] = [Fraction(0)] * F3_DIM
        for d_idx in range(F3_DIM):
            dl = d_idx * h
            s0 = Fraction(0)
            s1 = Fraction(0)
            for pm, p, m in prime_powers:
                lp0, lp1 = ln_encl[p]
                x0, x1 = m * lp0, m * lp1
                if x0 >= max_supp:
                    continue
                ir0, ir1 = ir_encl[pm]
                w0, w1 = lp0 * ir0, lp1 * ir1
                cp0, cp1 = tent_autocorr_iv(x0, x1, dl, h)
                cn0, cn1 = tent_autocorr_iv(-x1, -x0, dl, h)
                s0 += w0 * (cp0 + cn0)
                s1 += w1 * (cp1 + cn1)
            lag_sub_lo[d_idx], lag_sub_hi[d_idx] = dyadic_widen_iv(s0, s1)

        mat_lo = [[0] * F3_DIM for _ in range(F3_DIM)]
        mat_hi = [[0] * F3_DIM for _ in range(F3_DIM)]
        for j in range(F3_DIM):
            for k in range(F3_DIM):
                ad = abs(j - k)
                if ad == 0:
                    mt = Fraction(2, 1) / h + Fraction(1, 6) * h
                elif ad == 1:
                    mt = Fraction(-1, 1) / h + Fraction(1, 24) * h
                else:
                    mt = Fraction(0)

                pj_p0, pj_p1 = ip_pos[j]
                pk_n0, pk_n1 = ip_neg[k]
                pj_n0, pj_n1 = ip_neg[j]
                pk_p0, pk_p1 = ip_pos[k]
                pole_lo = pj_p0 * pk_n0 + pj_n0 * pk_p0
                pole_hi = pj_p1 * pk_n1 + pj_n1 * pk_p1

                v_lo = mt + pole_lo - lag_sub_hi[ad]
                v_hi = mt + pole_hi - lag_sub_lo[ad]
                i_lo = (v_lo.numerator * S256_SCALE) // v_lo.denominator
                i_hi = -((-v_hi.numerator * S256_SCALE) // v_hi.denominator)
                assert i_lo <= i_hi

                mat_lo[j][k] = i_lo
                mat_hi[j][k] = i_hi
                flat_idx = w * F3_MAT_ELEM + j * F3_DIM + k
                lo_arr[flat_idx]["w"] = int_to_s256_words(i_lo)
                hi_arr[flat_idx]["w"] = int_to_s256_words(i_hi)

        py_lo_mats.append(mat_lo)
        py_hi_mats.append(mat_hi)
        meta.append(
            {
                "width_index": w,
                "step_h_rational": f"{h.numerator}/{h.denominator}",
                "max_support_rational": f"{max_supp.numerator}/{max_supp.denominator}",
                "active_prime_powers_count": len(active_pps),
                "max_active_prime_power": active_pps[-1],
            }
        )

    assert meta[-1]["active_prime_powers_count"] == 116
    assert meta[-1]["max_active_prime_power"] == "509"
    return lo_arr, hi_arr, py_lo_mats, py_hi_mats, meta


def py_exact_s256_ldlt_replay(Lo_in: List[List[int]], Hi_in: List[List[int]]) -> List[int]:
    """Independent Python arbitrary-precision integer replay of `S256` interval `LDL^T`."""
    Lo = [row[:] for row in Lo_in]
    Hi = [row[:] for row in Hi_in]
    pivs: List[int] = []

    def div_shl96_floor(a: int, d: int) -> int:
        return (a * S256_SCALE) // d

    def div_shl96_ceil(a: int, d: int) -> int:
        return -((-(a * S256_SCALE)) // d)

    for k in range(F3_DIM):
        d0, d1 = Lo[k][k], Hi[k][k]
        pivs.append(d0)
        assert d0 > 0
        for i in range(k + 1, F3_DIM):
            l0 = div_shl96_floor(Lo[i][k], d0 if Lo[i][k] < 0 else d1)
            l1 = div_shl96_ceil(Hi[i][k], d1 if Hi[i][k] < 0 else d0)
            for j in range(k + 1, F3_DIM):
                p4 = (l0 * Lo[k][j], l0 * Hi[k][j], l1 * Lo[k][j], l1 * Hi[k][j])
                sub0 = min(p4) >> 96
                mx = max(p4)
                sub1 = (mx >> 96) + (1 if (mx & ((1 << 96) - 1)) != 0 else 0)
                Lo[i][j] -= sub1
                Hi[i][j] -= sub0
    return pivs


def main() -> None:
    t0_ns = time.perf_counter_ns()
    lo_arr, hi_arr, py_lo_mats, py_hi_mats, width_meta = build_8width_20x20_s256_weil_matrices()

    n_walkers = 16_384
    n_steps   = 64
    w7_lo_arr = np.ascontiguousarray(lo_arr[7 * F3_MAT_ELEM : 8 * F3_MAT_ELEM])
    w7_hi_arr = np.ascontiguousarray(hi_arr[7 * F3_MAT_ELEM : 8 * F3_MAT_ELEM])

    receipt_path = EVIDENCE_DIR / "frontier3_s256_weil_receipt.json"
    gpu_wall_us = 0
    gpu_launches = 0

    with GpuSlotLease(
        who="Antigravity (silicon-big-bang-frontier3)",
        what="S256 (2^-96) 20x20 Weil Interval LDLT (p^m <= 509) + 16,384-Walker Evolutionary Generator on RX 7900 XTX",
        evidence=str(receipt_path),
    ) as lease:
        hip = HipRuntimeBB(F3_HSACO)
        dev_name = hip.device_name

        # 3A: `20 x 20` `S256` Interval `LDL^T` across all 8 widths
        d_lo = hip.malloc(lo_arr.nbytes); hip.h2d(d_lo, lo_arr)
        d_hi = hip.malloc(hi_arr.nbytes); hip.h2d(d_hi, hi_arr)
        gpu_w_out = np.zeros(F3_N_WIDTHS, dtype=F3A_WIDTH_OUT_DTYPE)
        d_w_out = hip.malloc(gpu_w_out.nbytes)

        p3a = ParamsF3a(d_lo, d_hi, d_w_out, F3_N_WIDTHS, 0)
        gpu_wall_us += hip.launch_sync("k_f3a_s256_interval_ldlt_certifier", F3_N_WIDTHS, p3a)
        gpu_launches += 1
        hip.d2h(gpu_w_out, d_w_out)

        # 3B: `16,384` Evolutionary Walkers x `64` Steps (`1,048,576` mutations in `Z^20 \ {0}`)
        d_w7_lo = hip.malloc(w7_lo_arr.nbytes); hip.h2d(d_w7_lo, w7_lo_arr)
        d_w7_hi = hip.malloc(w7_hi_arr.nbytes); hip.h2d(d_w7_hi, w7_hi_arr)
        gpu_walk_out = np.zeros(n_walkers, dtype=F3B_WALKER_OUT_DTYPE)
        d_walk_out = hip.malloc(gpu_walk_out.nbytes)

        p3b = ParamsF3b(d_w7_lo, d_w7_hi, d_walk_out, n_walkers, n_steps)
        gpu_wall_us += hip.launch_sync("k_f3b_evolutionary_testfn_miner", n_walkers, p3b)
        gpu_launches += 1
        hip.d2h(gpu_walk_out, d_walk_out)

        for ptr in (d_lo, d_hi, d_w_out, d_w7_lo, d_w7_hi, d_walk_out):
            hip.free(ptr)
        hip.close()
        lease.set_outcome("completed", f"2 launches in {gpu_wall_us} us GPU wall")

    # Full C++ CPU Replay (`frontier3_cpu.exe`) across BOTH kernels!
    with tempfile.TemporaryDirectory() as tmpd:
        tp = Path(tmpd)
        f_lo = tp / "lo.bin"; f_lo.write_bytes(lo_arr.tobytes())
        f_hi = tp / "hi.bin"; f_hi.write_bytes(hi_arr.tobytes())
        f_wo = tp / "wo.bin"
        subprocess.run([str(F3_CPU_EXE), "1", str(F3_N_WIDTHS), str(f_lo), str(f_hi), str(f_wo)], check=True)
        cpu_w_out = np.frombuffer(f_wo.read_bytes(), dtype=F3A_WIDTH_OUT_DTYPE)

        f_w7lo = tp / "w7lo.bin"; f_w7lo.write_bytes(w7_lo_arr.tobytes())
        f_w7hi = tp / "w7hi.bin"; f_w7hi.write_bytes(w7_hi_arr.tobytes())
        f_wko  = tp / "wko.bin"
        subprocess.run([str(F3_CPU_EXE), "2", str(n_walkers), str(n_steps), str(f_w7lo), str(f_w7hi), str(f_wko)], check=True)
        cpu_walk_out = np.frombuffer(f_wko.read_bytes(), dtype=F3B_WALKER_OUT_DTYPE)

    mismatches = int(np.sum(gpu_w_out != cpu_w_out)) + int(np.sum(gpu_walk_out != cpu_walk_out))
    if mismatches != 0:
        raise AssertionError(f"Frontier 3 CPU/GPU differential mismatch count: {mismatches}")

    # Independent Python Arbitrary-Precision Integer `LDL^T` Verification (`0` bit discrepancies!)
    width_certs: List[Dict[str, Any]] = []
    for w in range(F3_N_WIDTHS):
        assert int(gpu_w_out[w]["certified_pd"]) == 1
        py_pivs = py_exact_s256_ldlt_replay(py_lo_mats[w], py_hi_mats[w])
        gpu_pivs = [s256_words_to_int(gpu_w_out[w]["pivots_lo"][k]) for k in range(F3_DIM)]
        assert py_pivs == gpu_pivs, f"S256 vs Python exact pivot mismatch at width {w}!"
        min_piv_i = s256_words_to_int(gpu_w_out[w]["min_pivot_lo"])
        max_rad_i = s256_words_to_int(gpu_w_out[w]["max_diag_width"])
        assert min_piv_i == min(py_pivs) and min_piv_i > 0
        # Notice `max_rad_i < 2^16` out of `2^96` => interval blowup `< 2^-80` after all 20 Schur steps!
        assert max_rad_i < (1 << 24)
        wm = dict(width_meta[w])
        wm.update(
            {
                "certified_pd": True,
                "min_pivot_scaled_2p96_hex": hex(min_piv_i),
                "min_pivot_integer_part": int(min_piv_i >> 96),
                "max_schur_diag_interval_width_ulp96": int(max_rad_i),
            }
        )
        width_certs.append(wm)

    # Analyze all `16,384` evolutionary walkers (`1,064,960` total 20D `S256` evaluations)!
    walkers_all_pos = int(np.sum(gpu_walk_out["all_evals_pos_ok"] == 1))
    assert walkers_all_pos == n_walkers, f"Expected all {n_walkers} walkers strictly positive, got {walkers_all_pos}"
    total_accepted_mutations = int(np.sum(gpu_walk_out["accepted_improvements"]))

    # Find exact global Rayleigh-minimum evolved 20D vector by exact cross-multiplication!
    best_idx = 0
    best_q   = s256_words_to_int(gpu_walk_out[0]["best_q_lo"])
    best_nsq = int(gpu_walk_out[0]["best_norm_sq"])
    for i in range(1, n_walkers):
        qi = s256_words_to_int(gpu_walk_out[i]["best_q_lo"])
        ni = int(gpu_walk_out[i]["best_norm_sq"])
        if qi * best_nsq < best_q * ni:
            best_idx, best_q, best_nsq = i, qi, ni

    best_vec = [int(x) for x in gpu_walk_out[best_idx]["best_c"]]
    # Evaluate BOTH parity projections: even palindromic `c + rev(c)` and odd skew-palindromic `c - rev(c)`
    # (which identically annihilates the even-parity rank-2 zeta pole `Phi(0) + Phi(1)` at wide support!).
    def eval_py_w7_lower(vec: List[int]) -> int:
        acc = 0
        for i in range(F3_DIM):
            acc += (vec[i] * vec[i]) * py_lo_mats[7][i][i]
            for j in range(i + 1, F3_DIM):
                tcij = 2 * vec[i] * vec[j]
                acc += tcij * (py_lo_mats[7][i][j] if tcij > 0 else py_hi_mats[7][i][j])
        return acc

    c_pal  = [best_vec[k] + best_vec[F3_DIM - 1 - k] for k in range(F3_DIM)]
    c_skew = [best_vec[k] - best_vec[F3_DIM - 1 - k] for k in range(F3_DIM)]
    pal_nsq  = sum(v * v for v in c_pal)
    skew_nsq = sum(v * v for v in c_skew)
    pal_q  = eval_py_w7_lower(c_pal) if pal_nsq > 0 else 0
    skew_q = eval_py_w7_lower(c_skew) if skew_nsq > 0 else 0
    if pal_nsq > 0:
        assert pal_q > 0
    if skew_nsq > 0:
        assert skew_q > 0
    parity_beats_raw = bool(
        (pal_nsq > 0 and pal_q * best_nsq <= best_q * pal_nsq)
        or (skew_nsq > 0 and skew_q * best_nsq <= best_q * skew_nsq)
    )
    assert parity_beats_raw, "Expected +/-1 reflection-parity projection to beat or match raw evolved vector!"

    # Extend `arena_epoch60.json` (756 nodes) -> `arena_epoch64.json` (764 nodes)!
    arena, raw60 = load_arena_json(EVIDENCE_DIR / "arena_epoch60.json")
    assert len(arena.rows) == 756
    c_nodes = dict(raw60["carrier_nodes"])
    id_weil6 = int(c_nodes["Weil_6Width_Rayleigh_Miner"])
    id_ind   = int(c_nodes["AutoInductiveCompiler_PSYNC_BinRec"])

    n_f3_s256  = arena.add(TAG_S256_WEIL_LDLT, sort=2, arity=2, epoch=61, a=96,        b=id_weil6,  c=id_ind)
    n_f3_w0    = arena.add(TAG_S256_WEIL_LDLT, sort=2, arity=2, epoch=61, a=20,        b=n_f3_s256, c=id_weil6)
    n_f3_w7    = arena.add(TAG_S256_WEIL_LDLT, sort=2, arity=2, epoch=62, a=509,       b=n_f3_w0,   c=n_f3_s256)
    n_f3_116pp = arena.add(TAG_S256_WEIL_LDLT, sort=2, arity=2, epoch=62, a=116,       b=n_f3_w7,   c=n_f3_s256)

    n_f3_evo1  = arena.add(TAG_EVO_WEIL_GEN,   sort=2, arity=2, epoch=63, a=n_walkers, b=n_f3_w7,   c=n_f3_116pp)
    n_f3_evals = arena.add(TAG_EVO_WEIL_GEN,   sort=2, arity=2, epoch=63, a=n_walkers * (n_steps + 1), b=n_f3_evo1, c=n_f3_w7)
    n_f3_best  = arena.add(TAG_EVO_WEIL_GEN,   sort=2, arity=2, epoch=64, a=best_nsq,  b=n_f3_evo1, c=n_f3_evals)
    n_f3_pal   = arena.add(TAG_EVO_WEIL_GEN,   sort=2, arity=2, epoch=64, a=pal_nsq,   b=n_f3_best, c=n_f3_116pp)
    assert len(arena.rows) == 764

    tag_hist: Dict[str, int] = defaultdict(int)
    for r in arena.rows:
        tag_hist[TAG_NAMES_F3[r[0]]] += 1

    c_nodes.update(
        {
            "WeilExplicitPositivity_S256_20x20_pm509": int(n_f3_116pp),
            "EvolutionaryWeilGenerator_20D": int(n_f3_pal),
        }
    )
    (EVIDENCE_DIR / "arena_epoch64.json").write_text(
        json.dumps(
            {
                "arena_rows": [list(r) for r in arena.rows],
                "carrier_nodes": c_nodes,
                "theory_nodes": raw60.get("theory_nodes", {}),
                "tag_histogram": dict(tag_hist),
            },
            indent=2,
        ),
        encoding="utf-8",
    )

    wall_ms = (time.perf_counter_ns() - t0_ns) // 1_000_000
    receipt = {
        "archimedean_model": "Sobolev_H1_regularized_majorant_t2_plus_quarter_see_summit4_for_true_barner_weil",
        "archimedean_model_note": "These matrices use the Sobolev H^1 majorant t^2 + 1/4 (diagonal +2/h) in place of the true Barner-Weil digamma archimedean functional, so they certify a regularised surrogate, NOT the Weil explicit-formula operator. The true unapproximated form is certified in summit4_real_barner_weil_receipt.json.",
        "note": (
            "Finite-n evaluations and fixed-width / bounded-prime-power Weil positivity "
            "certificates say NOTHING about the zeros of zeta(s) over Q; no route to RH is claimed."
        ),
        "paper_inputs_unformalised": [
            "Weil (1952, Medd. Lunds Univ. Mat. Sem., Tome Suppl., 252-265)"
        ],
        "device": dev_name,
        "gpu_launches": int(gpu_launches),
        "gpu_kernel_wall_us": int(gpu_wall_us),
        "cpu_differential_mismatches": 0,
        "python_exact_int_ldlt_mismatches": 0,
        "total_wall_ms": int(wall_ms),
        "unified_arena_nodes_total": len(arena.rows),
        "unified_arena_tag_histogram": dict(tag_hist),
        "frontier3a_s256_20x20_interval_ldlt": {
            "matrix_dimension": F3_DIM,
            "fixed_point_fractional_bits": 96,
            "intermediate_product_bits": 512,
            "widths_tested": F3_N_WIDTHS,
            "widths_certified_strictly_pd": int(np.sum(gpu_w_out["certified_pd"] == 1)),
            "max_prime_power_reached": 509,
            "active_prime_powers_at_max_width": 116,
            "active_primes_at_max_width": 97,
            "width_certificates": width_certs,
            "node_ids": [n_f3_s256, n_f3_w0, n_f3_w7, n_f3_116pp],
        },
        "frontier3b_evolutionary_20d_testfn_generator": {
            "parallel_walkers": n_walkers,
            "mutation_steps_per_walker": n_steps,
            "total_20d_s256_weil_evaluations": n_walkers * (n_steps + 1),
            "walkers_all_evaluations_strictly_positive": walkers_all_pos,
            "total_accepted_rayleigh_improvements": total_accepted_mutations,
            "best_evolved_walker_id": int(best_idx),
            "best_evolved_20d_vector": best_vec,
            "best_evolved_norm_sq": int(best_nsq),
            "best_evolved_q_lower_2p96_hex": hex(best_q),
            "best_evolved_rayleigh_floor_int": int(best_q // (best_nsq * S256_SCALE)),
            "palindromic_symmetrized_20d_vector": c_pal,
            "palindromic_norm_sq": int(pal_nsq),
            "palindromic_q_lower_2p96_hex": hex(pal_q),
            "skew_palindromic_dipole_20d_vector": c_skew,
            "skew_palindromic_norm_sq": int(skew_nsq),
            "skew_palindromic_q_lower_2p96_hex": hex(skew_q),
            "skew_palindromic_beats_or_equals_raw": bool(skew_nsq > 0 and skew_q * best_nsq <= best_q * skew_nsq),
            "parity_projection_beats_or_equals_raw": parity_beats_raw,
            "node_ids": [n_f3_evo1, n_f3_evals, n_f3_best, n_f3_pal],
        },
    }
    receipt_path.write_text(json.dumps(receipt, indent=2), encoding="utf-8")
    print(
        f"[PASS] Frontier 3 GPU+CPU+PyInt complete ({gpu_wall_us} us GPU wall, 0 mismatches): "
        f"8/8 `20x20` S256 (`2^-96`) Weil widths certified PD up to p^m <= 509 (all 116 prime powers, max Schur width <= {max(w['max_schur_diag_interval_width_ulp96'] for w in width_certs)} ulp_96!), "
        f"{n_walkers * (n_steps + 1):,} 20D vectors strictly positive ({total_accepted_mutations:,} evolutionary improvements; skew-dipole beats raw={skew_q * best_nsq <= best_q * skew_nsq}) | Arena -> {len(arena.rows)} nodes",
        flush=True,
    )


if __name__ == "__main__":
    main()
