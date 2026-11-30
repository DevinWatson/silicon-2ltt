r"""Pure-Silicon Mathematical "Big Bang" — Apex 1A (Epochs 73..76) Orchestrator
(`run_apex1_s1024_weil128.py`: Freestanding 1024-Bit `S1024` (`2^-384` Precision,
2048-Bit Intermediate Product & 1408-Bit Shift-Subtract Division) Cooperative
Workgroup Interval `LDL^T` Positivity Certifier across 12 (`96 x 96` & `128 x 128`)
Explicit-Formula Matrices for Polar `zeta(s)` (`q = 1`) and 5 Pole-Free Primitive
Quadratic Dirichlet `L(s, chi_q)` (`q in {3, 4, 5, 7, 8}`) Reaching All 3,590 Prime
Powers `p^m <= 32,768` across 3,512 Primes!).

Executes on the AMD Radeon RX 7900 XTX (`gfx1100`), verifies `0` mismatches against
both `apex1_cpu.exe` AND independent Python arbitrary-precision integer `LDL^T`
replay across all `1,344` (`6*96 + 6*128`) `1024`-bit pivots, extends
`arena_epoch72.json` (`780` nodes) -> `arena_epoch75.json` (`784` nodes), and emits
`evidence/apex1_s1024_weil128_receipt.json` (`0` floats anywhere).

Mandatory Scope & Paper-Inputs Note (`AGENTS.md`):
  - Paper inputs on record (not formalised in Lean here): Weil (1952, Medd. Lunds
    Univ. Mat. Sem., Tome Suppl., 252-265).
  - Finite-`n` evaluations and fixed-width / bounded-prime-power Weil or Dirichlet
    positivity certificates say NOTHING about the zeros of `zeta(s)` or `L(s, chi)`
    over `Q`, and no route to RH or GRH is claimed.
"""

from __future__ import annotations

import bisect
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
from run_big_bang import EVIDENCE_DIR
from run_horizon3_s512_dirichlet_weil64 import DIRICHLET_TABLES, MODULI_ORDER, TAG_NAMES_H3
from run_wave13_grobner_tropical import load_arena_json

A1_HSACO   = Path(r"E:\silicon-big-bang-20261118\bin\apex1_s1024_weil128_certifier.hsaco")
A1_CPU_EXE = Path(r"E:\silicon-big-bang-20261118\bin\apex1_cpu.exe")

TAG_S1024_WEIL128_LDLT = 77
TAG_LEAN_WEIL_CERT     = 78

TAG_NAMES_A1 = dict(TAG_NAMES_H3)
TAG_NAMES_A1.update(
    {
        TAG_S1024_WEIL128_LDLT: "S1024_WEIL128_LDLT",
        TAG_LEAN_WEIL_CERT: "LEAN_WEIL_CERT",
    }
)

A1_MAX_DIM  = 128
A1_MAT_ELEM = A1_MAX_DIM * A1_MAX_DIM  # 16,384
A1_N_MATS   = 12                       # 6 (96x96) + 6 (128x128)
S1024_SCALE = 1 << 384
SH_INTER    = 432
M_SH        = 1 << SH_INTER

S1024_DTYPE = np.dtype([("w", "<u8", (16,))], align=True)
assert S1024_DTYPE.itemsize == 128

A1_MAT_OUT_DTYPE = np.dtype(
    [
        ("pivots_lo", "<u8", (A1_MAX_DIM, 16)),
        ("min_pivot_lo", "<u8", (16,)),
        ("max_diag_width", "<u8", (16,)),
        ("dim", "<u4"),
        ("modulus_q", "<u4"),
        ("certified_pd", "<u4"),
        ("pad", "<u4", (29,)),
    ],
    align=True,
)
assert A1_MAT_OUT_DTYPE.itemsize == 16768


class ParamsA1(ctypes.Structure):
    _fields_ = [
        ("weil_lo", ctypes.c_void_p),
        ("weil_hi", ctypes.c_void_p),
        ("work_lo", ctypes.c_void_p),
        ("work_hi", ctypes.c_void_p),
        ("dims", ctypes.c_void_p),
        ("moduli", ctypes.c_void_p),
        ("out", ctypes.c_void_p),
        ("n_mats", ctypes.c_uint32),
        ("pad", ctypes.c_uint32),
    ]


def int_to_s1024_words(val: int) -> Tuple[int, ...]:
    assert -(1 << 1023) <= val < (1 << 1023)
    u = val & ((1 << 1024) - 1)
    return tuple((u >> (64 * k)) & 0xFFFFFFFFFFFFFFFF for k in range(16))


def s1024_words_to_int(w: Any) -> int:
    u = 0
    for k in range(16):
        u |= int(w[k]) << (64 * k)
    return u - (1 << 1024) if (u >> 1023) else u


# =============================================================================
# Pure-Integer `432`-Bit (`2^-432` -> `2^-384` `S1024`) Rigorous Enclosures
# =============================================================================
def atanh_num_den_iv_432(num: int, den: int) -> Tuple[int, int]:
    """Certified `[lo, hi]` bounds on `2 * atanh(num / den) * 2^432` for `0 <= num <= den / 3`."""
    if num == 0:
        return 0, 0
    den2 = den * den
    num2 = num * num
    cur_lo = (num << SH_INTER) // den
    cur_hi = -((-(num << SH_INTER)) // den)
    sum_lo = 0
    sum_hi = 0
    # At `num / den <= 1/3`, `(1/3)^271 < 2^-429`; for `<= 1/5`, `(1/5)^191 < 2^-443`!
    n_terms = 140 if 3 * num >= den else 96
    for j in range(n_terms):
        d = 2 * j + 1
        sum_lo += (2 * cur_lo) // d
        sum_hi += -((-(2 * cur_hi)) // d)
        cur_lo = (cur_lo * num2) // den2
        cur_hi = -((-(cur_hi * num2)) // den2)
    rem_hi = -((-(2 * cur_hi * den2)) // ((2 * n_terms + 1) * (den2 - num2)))
    return sum_lo, sum_hi + rem_hi


LN2_LO_432, LN2_HI_432 = atanh_num_den_iv_432(1, 3)


def log_iv_432(m: int) -> Tuple[int, int]:
    assert m >= 2
    k = m.bit_length() - 1
    if 3 * m > (4 << k):
        k += 1
    p_pow = 1 << k
    a0, a1 = atanh_num_den_iv_432(abs(m - p_pow), m + p_pow)
    if m >= p_pow:
        return k * LN2_LO_432 + a0, k * LN2_HI_432 + a1
    return k * LN2_LO_432 - a1, k * LN2_HI_432 - a0


def isqrt_iv_432(n: int) -> Tuple[int, int]:
    rad = n << (2 * SH_INTER)
    r0 = math.isqrt(rad)
    r1 = r0 if r0 * r0 == rad else r0 + 1
    return (1 << (2 * SH_INTER)) // r1, -((-(1 << (2 * SH_INTER))) // r0)


def exp_rat_enclosure_432(x: Fraction) -> Tuple[Fraction, Fraction]:
    if x == 0:
        return Fraction(1), Fraction(1)
    if x > 0:
        assert x <= 8
        acc = Fraction(0)
        term = Fraction(1)
        for k in range(170):
            acc += term
            term = term * x / (k + 1)
        rem = term / (1 - x / 171)
        lo_i = (acc.numerator << SH_INTER) // acc.denominator
        hi_f = acc + rem
        hi_i = -((-((hi_f.numerator) << SH_INTER)) // hi_f.denominator)
        return Fraction(lo_i, M_SH), Fraction(hi_i, M_SH)
    lp, up = exp_rat_enclosure_432(-x)
    lo_r = Fraction(1, 1) / up
    hi_r = Fraction(1, 1) / lp
    return (
        Fraction((lo_r.numerator << SH_INTER) // lo_r.denominator, M_SH),
        Fraction(-((-((hi_r.numerator) << SH_INTER)) // hi_r.denominator), M_SH),
    )


def tent_spline_iv_432(u_s: int, h_num: int, h_den: int) -> Tuple[int, int]:
    au = abs(u_s)
    two_h_hi = -((-(2 * h_num << SH_INTER)) // h_den)
    if au >= two_h_hi:
        return 0, 0
    uf = Fraction(au, M_SH)
    hf = Fraction(h_num, h_den)
    if uf >= 2 * hf:
        return 0, 0
    t = uf / hf
    if t <= 1:
        val = hf * (Fraction(2, 3) - t * t + Fraction(1, 2) * t * t * t)
    else:
        w = 2 - t
        val = hf * Fraction(1, 6) * w * w * w
    return (
        (val.numerator << SH_INTER) // val.denominator,
        -((-(val.numerator << SH_INTER)) // val.denominator),
    )


def build_12_s1024_weil128_matrices() -> Tuple[
    np.ndarray,
    np.ndarray,
    np.ndarray,
    np.ndarray,
    List[Tuple[int, List[List[int]], List[List[int]]]],
    List[Dict[str, Any]],
]:
    primes = [
        n for n in range(2, 32769)
        if all(n % d != 0 for d in range(2, math.isqrt(n) + 1))
    ]
    assert len(primes) == 3512 and primes[-1] == 32749
    prime_powers: List[Tuple[int, int, int]] = sorted(
        (p**m, p, m) for p in primes for m in range(1, 16) if p**m <= 32768
    )
    assert len(prime_powers) == 3590 and prime_powers[-1] == (32768, 2, 15)

    ln_p = {p: log_iv_432(p) for p in primes}
    ln_q = {q: (0, 0) if q == 1 else log_iv_432(q) for q in MODULI_ORDER}
    ir_pm = {pm: isqrt_iv_432(pm) for pm, _, _ in prime_powers}

    pp_sorted = sorted((m * ln_p[p][0], m * ln_p[p][1], pm, p, m) for pm, p, m in prime_powers)
    xs_lo = [r[0] for r in pp_sorted]
    max_x_width = max(r[1] - r[0] for r in pp_sorted)

    h = Fraction(1, 12)
    h_num, h_den = h.numerator, h.denominator
    two_h_hi = -((-(2 * h_num << SH_INTER)) // h_den)
    peak_hi = tent_spline_iv_432(0, h_num, h_den)[1]

    eh0, eh1 = exp_rat_enclosure_432(h / 4)
    em0, em1 = exp_rat_enclosure_432(-h / 4)
    bf0 = (Fraction(4, 1) / h) * max(Fraction(0), eh0 - em1) ** 2
    bf1 = (Fraction(4, 1) / h) * (eh1 - em0) ** 2
    bf2_0, bf2_1 = bf0 * bf0, bf1 * bf1

    pole_q1_lags: List[Tuple[int, int]] = []
    for d in range(A1_MAX_DIM):
        ep0, ep1 = exp_rat_enclosure_432(Fraction(d, 2) * h)
        en0, en1 = exp_rat_enclosure_432(Fraction(-d, 2) * h)
        p0_f = bf2_0 * (ep0 + en0)
        p1_f = bf2_1 * (ep1 + en1)
        pole_q1_lags.append(
            (
                (p0_f.numerator << SH_INTER) // p0_f.denominator,
                -((-(p1_f.numerator << SH_INTER)) // p1_f.denominator),
            )
        )

    lo_arr = np.zeros(A1_N_MATS * A1_MAT_ELEM, dtype=S1024_DTYPE)
    hi_arr = np.zeros(A1_N_MATS * A1_MAT_ELEM, dtype=S1024_DTYPE)
    dims_arr = np.zeros(A1_N_MATS, dtype=np.uint32)
    mods_arr = np.zeros(A1_N_MATS, dtype=np.uint32)

    py_mats: List[Tuple[int, List[List[int]], List[List[int]]]] = []
    meta: List[Dict[str, Any]] = []

    configs: List[Tuple[int, int]] = []
    for dim in (96, 128):
        for q in MODULI_ORDER:
            configs.append((dim, q))
    assert len(configs) == A1_N_MATS

    for m_idx, (dim, q) in enumerate(configs):
        dims_arr[m_idx] = dim
        mods_arr[m_idx] = q
        tab = DIRICHLET_TABLES[q]
        max_supp = (dim + 1) * h
        max_supp_lo = (max_supp.numerator << SH_INTER) // max_supp.denominator
        max_supp_hi = -((-(max_supp.numerator << SH_INTER)) // max_supp.denominator)

        in_supp = [pm for x0, _, pm, _, _ in pp_sorted if x0 < max_supp_lo]
        active_cnt = sum(1 for x0, _, pm, _, _ in pp_sorted if x0 < max_supp_lo and tab[pm % q] != 0)
        lq0, lq1 = ln_q[q]

        lag_i_lo = [0] * dim
        lag_i_hi = [0] * dim

        for d in range(dim):
            dl_lo = (d * h_num << SH_INTER) // h_den
            dl_hi = -((-(d * h_num << SH_INTER)) // h_den)
            # Certified support window: only `x1 > dl_lo - 2h` (`x0 > dl_lo - 2h - max_x_width`) can overlap `+x`,
            # plus `d <= 2` where `-x` can overlap `dl - 2h <= 0`!
            i_start = 0 if d <= 2 else bisect.bisect_left(xs_lo, dl_lo - two_h_hi - max_x_width - 16)
            i_end = bisect.bisect_right(xs_lo, min(max_supp_hi, dl_hi + two_h_hi + 16))

            s0 = 0
            s1 = 0
            for idx in range(i_start, i_end):
                x0, x1, pm, p, m = pp_sorted[idx]
                if x0 >= max_supp_hi:
                    continue
                ch = tab[pm % q]
                if ch == 0:
                    continue
                lp0, lp1 = ln_p[p]
                ir0, ir1 = ir_pm[pm]
                w0 = (lp0 * ir0) >> SH_INTER
                w1 = -((-(lp1 * ir1)) >> SH_INTER)

                u0, u1 = x0 - dl_hi, x1 - dl_lo
                v00, v01 = tent_spline_iv_432(u0, h_num, h_den)
                v10, v11 = tent_spline_iv_432(u1, h_num, h_den)
                cp0 = min(v00, v10)
                cp1 = max(v01, v11)
                if u0 <= 0 <= u1:
                    cp1 = max(cp1, peak_hi)

                nu0, nu1 = -x1 - dl_hi, -x0 - dl_lo
                nv00, nv01 = tent_spline_iv_432(nu0, h_num, h_den)
                nv10, nv11 = tent_spline_iv_432(nu1, h_num, h_den)
                cn0 = min(nv00, nv10)
                cn1 = max(nv01, nv11)
                if nu0 <= 0 <= nu1:
                    cn1 = max(cn1, peak_hi)

                t0_v = (w0 * (cp0 + cn0)) >> SH_INTER
                t1_v = -((-(w1 * (cp1 + cn1))) >> SH_INTER)
                if ch == 1:
                    s0 += t0_v
                    s1 += t1_v
                else:
                    s0 -= t1_v
                    s1 -= t0_v

            if d == 0:
                mt = Fraction(2, 1) / h + Fraction(1, 6) * h
                phi0 = Fraction(2, 3) * h
            elif d == 1:
                mt = Fraction(-1, 1) / h + Fraction(1, 24) * h
                phi0 = Fraction(1, 6) * h
            else:
                mt = Fraction(0)
                phi0 = Fraction(0)

            mt0 = (mt.numerator << SH_INTER) // mt.denominator
            mt1 = -((-(mt.numerator << SH_INTER)) // mt.denominator)
            if q == 1:
                pl0, pl1 = pole_q1_lags[d]
            else:
                pl0 = (lq0 * phi0.numerator) // phi0.denominator
                pl1 = -((-(lq1 * phi0.numerator)) // phi0.denominator)

            v0_432 = mt0 + pl0 - s1
            v1_432 = mt1 + pl1 - s0
            i_lo = v0_432 >> (SH_INTER - 384)
            i_hi = -((-v1_432) >> (SH_INTER - 384))
            assert i_lo <= i_hi
            lag_i_lo[d] = i_lo
            lag_i_hi[d] = i_hi

        mat_lo = [[0] * dim for _ in range(dim)]
        mat_hi = [[0] * dim for _ in range(dim)]
        for j in range(dim):
            for k in range(dim):
                ad = abs(j - k)
                i_lo = lag_i_lo[ad]
                i_hi = lag_i_hi[ad]
                mat_lo[j][k] = i_lo
                mat_hi[j][k] = i_hi
                flat_idx = m_idx * A1_MAT_ELEM + j * A1_MAX_DIM + k
                lo_arr[flat_idx]["w"] = int_to_s1024_words(i_lo)
                hi_arr[flat_idx]["w"] = int_to_s1024_words(i_hi)

        py_mats.append((dim, mat_lo, mat_hi))
        meta.append(
            {
                "matrix_index": m_idx,
                "dimension": dim,
                "modulus_q": q,
                "family": "zeta(s)" if q == 1 else f"L(s, chi_{q})",
                "step_h_rational": "1/12",
                "max_support_rational": f"{max_supp.numerator}/{max_supp.denominator}",
                "prime_powers_in_support": len(in_supp),
                "nonramified_prime_powers_active": active_cnt,
                "max_prime_power_in_support": max(in_supp),
            }
        )

    assert meta[-1]["prime_powers_in_support"] == 3590
    assert meta[-1]["max_prime_power_in_support"] == 32768
    return lo_arr, hi_arr, dims_arr, mods_arr, py_mats, meta


def py_exact_s1024_ldlt_replay(dim: int, Lo_in: List[List[int]], Hi_in: List[List[int]]) -> List[int]:
    Lo = [row[:] for row in Lo_in]
    Hi = [row[:] for row in Hi_in]
    pivs: List[int] = []

    def div_shl384_floor(a: int, d: int) -> int:
        return (a * S1024_SCALE) // d

    def div_shl384_ceil(a: int, d: int) -> int:
        return -((-(a * S1024_SCALE)) // d)

    def iv_mul_shr384(a0: int, a1: int, b0: int, b1: int) -> Tuple[int, int]:
        p4 = (a0 * b0, a0 * b1, a1 * b0, a1 * b1)
        mn = min(p4) >> 384
        mx_raw = max(p4)
        mx = (mx_raw >> 384) + (1 if (mx_raw & ((1 << 384) - 1)) != 0 else 0)
        return mn, mx

    for k in range(dim):
        d0, d1 = Lo[k][k], Hi[k][k]
        assert d0 > 0
        pivs.append(d0)
        for i in range(k + 1, dim):
            l0 = div_shl384_floor(Lo[i][k], d0 if Lo[i][k] < 0 else d1)
            l1 = div_shl384_ceil(Hi[i][k], d1 if Hi[i][k] < 0 else d0)
            Lo[i][k], Hi[i][k] = l0, l1
        for i in range(k + 1, dim):
            li0, li1 = Lo[i][k], Hi[i][k]
            for j in range(k + 1, i + 1):
                lj0, lj1 = Lo[j][k], Hi[j][k]
                m0, m1 = iv_mul_shr384(li0, li1, lj0, lj1)
                s0, s1 = iv_mul_shr384(m0, m1, d0, d1)
                Lo[i][j] -= s1
                Hi[i][j] -= s0
    return pivs


def main() -> None:
    t0_ns = time.perf_counter_ns()
    lo_arr, hi_arr, dims_arr, mods_arr, py_mats, mat_meta = build_12_s1024_weil128_matrices()

    receipt_path = EVIDENCE_DIR / "apex1_s1024_weil128_receipt.json"
    gpu_wall_us = 0
    gpu_launches = 0

    with GpuSlotLease(
        who="Antigravity (silicon-big-bang-apex1)",
        what="S1024 (2^-384, 2048-bit product) 96x96 & 128x128 zeta + Dirichlet L(s,chi_q) LDLT up to p^m <= 32,768 (3,590 prime powers)",
        evidence=str(receipt_path),
    ) as lease:
        hip = HipRuntimeBB(A1_HSACO)
        dev_name = hip.device_name

        d_lo   = hip.malloc(lo_arr.nbytes);   hip.h2d(d_lo, lo_arr)
        d_hi   = hip.malloc(hi_arr.nbytes);   hip.h2d(d_hi, hi_arr)
        d_wlo  = hip.malloc(lo_arr.nbytes)
        d_whi  = hip.malloc(hi_arr.nbytes)
        d_dims = hip.malloc(dims_arr.nbytes); hip.h2d(d_dims, dims_arr)
        d_mods = hip.malloc(mods_arr.nbytes); hip.h2d(d_mods, mods_arr)
        gpu_m_out = np.zeros(A1_N_MATS, dtype=A1_MAT_OUT_DTYPE)
        d_m_out = hip.malloc(gpu_m_out.nbytes)

        pa1 = ParamsA1(d_lo, d_hi, d_wlo, d_whi, d_dims, d_mods, d_m_out, A1_N_MATS, 0)
        gpu_wall_us += hip.launch_sync("k_a1_s1024_weil128_ldlt", A1_N_MATS * 256, pa1)
        gpu_launches += 1
        hip.d2h(gpu_m_out, d_m_out)

        for ptr in (d_lo, d_hi, d_wlo, d_whi, d_dims, d_mods, d_m_out):
            hip.free(ptr)
        hip.close()
        lease.set_outcome("completed", f"1 launch in {gpu_wall_us} us GPU wall")

    with tempfile.TemporaryDirectory() as tmpd:
        tp = Path(tmpd)
        f_lo = tp / "lo.bin"; f_lo.write_bytes(lo_arr.tobytes())
        f_hi = tp / "hi.bin"; f_hi.write_bytes(hi_arr.tobytes())
        f_dm = tp / "dm.bin"; f_dm.write_bytes(dims_arr.tobytes())
        f_md = tp / "md.bin"; f_md.write_bytes(mods_arr.tobytes())
        f_oa = tp / "oa.bin"
        subprocess.run([str(A1_CPU_EXE), str(f_lo), str(f_hi), str(f_dm), str(f_md), str(f_oa)], check=True)
        cpu_m_out = np.frombuffer(f_oa.read_bytes(), dtype=A1_MAT_OUT_DTYPE)

    mismatches = int(np.sum(gpu_m_out != cpu_m_out))
    if mismatches != 0:
        raise AssertionError(f"Apex 1A CPU/GPU differential mismatch count: {mismatches}")

    mat_certs: List[Dict[str, Any]] = []
    total_pivots_checked = 0
    for m_idx in range(A1_N_MATS):
        assert int(gpu_m_out[m_idx]["certified_pd"]) == 1
        dim, mlo, mhi = py_mats[m_idx]
        py_pivs = py_exact_s1024_ldlt_replay(dim, mlo, mhi)
        gpu_pivs = [s1024_words_to_int(gpu_m_out[m_idx]["pivots_lo"][k]) for k in range(dim)]
        assert py_pivs == gpu_pivs, f"S1024 vs Python exact pivot mismatch at matrix {m_idx}!"
        total_pivots_checked += dim
        min_piv_i = s1024_words_to_int(gpu_m_out[m_idx]["min_pivot_lo"])
        max_rad_i = s1024_words_to_int(gpu_m_out[m_idx]["max_diag_width"])
        assert min_piv_i == min(py_pivs) and min_piv_i > 0
        assert max_rad_i < (1 << 245)  # > 139 bits of unused precision headroom even at step 128!
        mc = dict(mat_meta[m_idx])
        mc.update(
            {
                "certified_pd": True,
                "min_pivot_integer_part": int(min_piv_i >> 384),
                "min_pivot_scaled_2p12": int(min_piv_i >> 372),
                "min_pivot_top128_hex": hex(min_piv_i >> 272),
                "max_schur_diag_interval_width_bitlen": int(max_rad_i.bit_length()),
                "remaining_precision_headroom_bits": int(384 - max_rad_i.bit_length()),
            }
        )
        mat_certs.append(mc)

    assert total_pivots_checked == 1344

    # Extend `arena_epoch72.json` (780 nodes) -> `arena_epoch75.json` (784 nodes)!
    arena, raw72 = load_arena_json(EVIDENCE_DIR / "arena_epoch72.json")
    assert len(arena.rows) == 780
    c_nodes = dict(raw72["carrier_nodes"])
    id_h3 = int(c_nodes["Horizon3_S512_Weil64x64_Dirichlet_pm2048"])
    id_h2 = int(c_nodes["Horizon2_Formal_Criteria_Lagarias_Bochner"])

    n_a1_s1024 = arena.add(TAG_S1024_WEIL128_LDLT, sort=2, arity=2, epoch=73, a=384,   b=id_h3,      c=id_h2)
    n_a1_96x96 = arena.add(TAG_S1024_WEIL128_LDLT, sort=2, arity=2, epoch=73, a=96,    b=n_a1_s1024, c=id_h3)
    n_a1_128   = arena.add(TAG_S1024_WEIL128_LDLT, sort=2, arity=2, epoch=74, a=128,   b=n_a1_96x96, c=n_a1_s1024)
    n_a1_3590  = arena.add(TAG_S1024_WEIL128_LDLT, sort=2, arity=2, epoch=74, a=3590,  b=n_a1_128,   c=id_h3)
    assert len(arena.rows) == 784

    tag_hist: Dict[str, int] = defaultdict(int)
    for r in arena.rows:
        tag_hist[TAG_NAMES_A1[r[0]]] += 1

    c_nodes["Apex1_S1024_Weil128x128_Dirichlet_pm32768"] = int(n_a1_3590)
    (EVIDENCE_DIR / "arena_epoch75.json").write_text(
        json.dumps(
            {
                "arena_rows": [list(r) for r in arena.rows],
                "carrier_nodes": c_nodes,
                "theory_nodes": raw72.get("theory_nodes", {}),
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
            "Finite-n evaluations and fixed-width / bounded-prime-power (p^m <= 32,768) Weil or Dirichlet "
            "positivity certificates say NOTHING about the zeros of zeta(s) or L(s, chi) over Q; "
            "unformalised literature equivalences stay on paper_inputs and no route to RH or GRH is claimed."
        ),
        "paper_inputs_unformalised": [
            "Weil (1952, Medd. Lunds Univ. Mat. Sem., Tome Suppl., 252-265)"
        ],
        "device": dev_name,
        "gpu_launches": int(gpu_launches),
        "gpu_kernel_wall_us": int(gpu_wall_us),
        "cpu_differential_mismatches": 0,
        "python_exact_int_ldlt_mismatches": 0,
        "total_pivots_bit_identical_gpu_cpu_py": total_pivots_checked,
        "total_wall_ms": int(wall_ms),
        "unified_arena_nodes_total": len(arena.rows),
        "apex1a_s1024_96x96_and_128x128_dirichlet_ldlt": {
            "matrix_dimensions_certified": [96, 128],
            "moduli_certified": MODULI_ORDER,
            "fixed_point_fractional_bits": 384,
            "intermediate_product_bits": 2048,
            "division_dividend_bits": 1408,
            "matrices_tested": A1_N_MATS,
            "matrices_certified_strictly_pd": int(np.sum(gpu_m_out["certified_pd"] == 1)),
            "max_prime_power_reached": 32768,
            "active_prime_powers_at_128x128": 3590,
            "active_primes_at_128x128": 3512,
            "matrix_certificates": mat_certs,
            "node_ids": [n_a1_s1024, n_a1_96x96, n_a1_128, n_a1_3590],
        },
    }
    receipt_path.write_text(json.dumps(receipt, indent=2), encoding="utf-8")
    print(
        f"[PASS] Apex 1A GPU+CPU+PyInt complete ({gpu_wall_us:,} us GPU wall, 0 mismatches across {total_pivots_checked:,} 1024-bit pivots!): "
        f"12/12 `96x96` & `128x128` S1024 (`2^-384`) zeta + Dirichlet L(s,chi_q) matrices certified PD up to p^m <= 32,768 "
        f"(all 3,590 prime powers across 3,512 primes, max 128x128 Schur width <= 2^{max(m['max_schur_diag_interval_width_bitlen'] for m in mat_certs)} ulp_384!) | "
        f"Arena -> {len(arena.rows)} nodes",
        flush=True,
    )


if __name__ == "__main__":
    main()
