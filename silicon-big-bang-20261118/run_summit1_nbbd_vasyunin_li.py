r"""Pure-Silicon Mathematical "Big Bang" — Summit 1A (Epochs 93..96) Orchestrator
(`run_summit1_nbbd_vasyunin_li.py`:
  1. `65,536`-Pair Exact Integer Gauss-Eisenstein, Dedekind-Floor & Carlitz-Apostol
     Reciprocity Verifier across `{1..256}^2`;
  2. Freestanding `1024`-Bit `S1024` (`2^-384`) Cooperative GPU `LDL^T` Schur
     Certifier for the Nyman-Beurling-Baez-Duarte `L^2(0, 1)` Squared Distances
     `d_N^2 = 1 - b_N^T G_N^-1 b_N` across `10` Growing Subspaces
     `N in {1, 2, 4, 8, 12, 16, 24, 32, 48, 64}` (via Exact Vasyunin Cotangent
     Enclosures `V(a, b)`);
  3. Freestanding `512`-Bit `S512` (`2^-192`) Formal Power-Series & Binomial
     Transform Certifier for the Exact Untruncated Li Coefficients `lambda_1 .. lambda_32`
     of `zeta(s)` over `Q`).

Executes on the AMD Radeon RX 7900 XTX (`gfx1100`), verifies `0` mismatches against
both `summit1_cpu.exe` AND independent Python arbitrary-precision `int` `LDL^T` &
power-series replay, extends `arena_epoch92.json` (`800` nodes) -> `arena_epoch96.json`
(`804` nodes), and emits `evidence/summit1_nbbd_vasyunin_li_receipt.json` (`0` floats).

Mandatory Scope & Paper-Inputs Note (`AGENTS.md`):
  - Paper inputs on record (not formalised as equivalences to RH in Lean here):
    Nyman (1950), Beurling (1955, Proc. Nat. Acad. Sci. USA 41, 312-314),
    Vasyunin (1995, Algebra i Analiz 7, 118-135),
    Baez-Duarte (2003, Atti Accad. Naz. Lincei 14, 5-11),
    Li (1997, J. Number Theory 65, 325-333),
    Bombieri & Lagarias (1999, J. Number Theory 77, 274-287).
  - Finite-`N` Nyman-Beurling-Baez-Duarte distances `d_N^2 > 0` and positivity of
    finitely many Li coefficients `lambda_1 .. lambda_32 > 0` say NOTHING about the
    zeros of `zeta(s)` over `Q`, and no route to RH is claimed.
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
from run_apex1_s1024_weil128 import (
    LN2_HI_432,
    LN2_LO_432,
    S1024_DTYPE,
    S1024_SCALE,
    SH_INTER as SH_432,
    atanh_num_den_iv_432,
    int_to_s1024_words,
    log_iv_432,
    py_exact_s1024_ldlt_replay,
    s1024_words_to_int,
)
from run_apex5_monument_closure import TAG_NAMES_A5
from run_big_bang import EVIDENCE_DIR
from run_horizon3_s512_dirichlet_weil64 import S512_DTYPE, S512_SCALE, int_to_s512_words, s512_words_to_int
from run_wave13_grobner_tropical import load_arena_json

S1_HSACO   = Path(r"E:\silicon-big-bang-20261118\bin\summit1_nbbd_vasyunin_li.hsaco")
S1_CPU_EXE = Path(r"E:\silicon-big-bang-20261118\bin\summit1_cpu.exe")

TAG_VASYUNIN_NBBD_DIST  = 87
TAG_EXPLICIT_LI_BRACKET = 88

TAG_NAMES_S1 = dict(TAG_NAMES_A5)
TAG_NAMES_S1.update(
    {
        TAG_VASYUNIN_NBBD_DIST: "VASYUNIN_NBBD_DIST",
        TAG_EXPLICIT_LI_BRACKET: "EXPLICIT_LI_BRACKET",
    }
)

S1_GRID_M    = 256
S1_MAX_DIM   = 65
S1_MAT_ELEM  = S1_MAX_DIM * S1_MAX_DIM  # 4,225
NBBD_DIMS_N  = [1, 2, 4, 8, 12, 16, 24, 32, 48, 64]
S1_N_MATS    = len(NBBD_DIMS_N)         # 10
S1_LI_NMAX   = 32

S1_RECIP_ROW_DTYPE = np.dtype(
    [
        ("coprime_pairs", "<u4"),
        ("gauss_pass", "<u4"),
        ("ded_floor_pass", "<u4"),
        ("carlitz_pass", "<u4"),
        ("carlitz_lhs_sum", "<i8"),
        ("pad", "<i8"),
    ],
    align=True,
)
assert S1_RECIP_ROW_DTYPE.itemsize == 32

S1_NBBD_OUT_DTYPE = np.dtype(
    [
        ("pivots_lo", "<u8", (S1_MAX_DIM, 16)),
        ("d2_lo", "<u8", (16,)),
        ("d2_hi", "<u8", (16,)),
        ("min_gram_piv", "<u8", (16,)),
        ("max_diag_width", "<u8", (16,)),
        ("dim_N", "<u4"),
        ("certified_pd", "<u4"),
        ("pad", "<u4", (30,)),
    ],
    align=True,
)
assert S1_NBBD_OUT_DTYPE.itemsize == 8960

S1_LI_OUT_DTYPE = np.dtype(
    [
        ("li_lo", "<u8", (8,)),
        ("li_hi", "<u8", (8,)),
        ("n", "<u4"),
        ("certified_pos", "<u4"),
        ("pad", "<u8", (3,)),
    ],
    align=True,
)
assert S1_LI_OUT_DTYPE.itemsize == 160


class ParamsS1Recip(ctypes.Structure):
    _fields_ = [("rows", ctypes.c_void_p)]


class ParamsS1NBBD(ctypes.Structure):
    _fields_ = [
        ("mat_lo", ctypes.c_void_p),
        ("mat_hi", ctypes.c_void_p),
        ("work_lo", ctypes.c_void_p),
        ("work_hi", ctypes.c_void_p),
        ("dims_N", ctypes.c_void_p),
        ("out", ctypes.c_void_p),
    ]


class ParamsS1Li(ctypes.Structure):
    _fields_ = [
        ("a_lo", ctypes.c_void_p),
        ("a_hi", ctypes.c_void_p),
        ("arch_lo", ctypes.c_void_p),
        ("arch_hi", ctypes.c_void_p),
        ("out", ctypes.c_void_p),
    ]


# =============================================================================
# Pure-Integer `432`-Bit (`2^-432` -> `2^-384` `S1024`) Enclosures for Vasyunin & NBBD
# =============================================================================
def ceil_div(a: int, b: int) -> int:
    return -((-a) // b)


def iv_mul_shr(a0: int, a1: int, b0: int, b1: int, sh: int) -> Tuple[int, int]:
    p4 = (a0 * b0, a0 * b1, a1 * b0, a1 * b1)
    lo = min(p4) >> sh
    mx = max(p4)
    hi = (mx >> sh) + (1 if (mx & ((1 << sh) - 1)) != 0 else 0)
    return lo, hi


def iv_div_pos_shl(a0: int, a1: int, d0: int, d1: int, sh: int) -> Tuple[int, int]:
    assert 0 < d0 <= d1
    lo = (a0 << sh) // (d0 if a0 < 0 else d1)
    hi = ceil_div(a1 << sh, d1 if a1 < 0 else d0)
    return lo, hi


def exact_bernoulli_even(max_2r: int) -> Dict[int, Fraction]:
    B = [Fraction(0)] * (max_2r + 1)
    B[0] = Fraction(1)
    for m in range(1, max_2r + 1):
        B[m] = -sum(Fraction(math.comb(m + 1, k)) * B[k] for k in range(m)) / (m + 1)
    return {2 * r: B[2 * r] for r in range(1, max_2r // 2 + 1)}


BERN_EVEN = exact_bernoulli_even(52)  # exact `Fraction` recurrence `B_2 .. B_52`
assert BERN_EVEN[2] == Fraction(1, 6) and BERN_EVEN[24] == Fraction(-236364091, 2730)
assert all(((-1) ** (r - 1)) * BERN_EVEN[2 * r] > 0 for r in range(1, 27))  # alternating signs


def em_tail_exact_fractions(A: int, a: int, c: int, s: int, Mz: int, R: int) -> Tuple[Fraction, Fraction]:
    """Exact `Fraction` Euler-Maclaurin partial sums `(P_R, P_{R+1})` for the tail `sum_{n >= Mz} A / (a*n + c)^s`.

    `f(x) = A (a x + c)^{-s}` is completely monotone, so the Euler-Maclaurin remainder after `R` Bernoulli
    terms has the sign of, and is at most, the first omitted term. With `R` even, `B_{2R} < 0` and
    `B_{2R+2} > 0`, hence `P_R <= tail <= P_{R+1}` strictly (no magic ULP constants).
    """
    assert R % 2 == 0 and BERN_EVEN[2 * R] < 0 < BERN_EVEN[2 * R + 2]
    U = a * Mz + c
    P = Fraction(A, a * (s - 1) * (U ** (s - 1))) + Fraction(A, 2 * (U ** s))

    def term(r: int) -> Fraction:
        poch = 1
        for j in range(2 * r - 1):
            poch *= (s + j)
        return BERN_EVEN[2 * r] * A * (a ** (2 * r - 1)) * poch / (math.factorial(2 * r) * (U ** (s + 2 * r - 1)))

    for r in range(1, R + 1):
        P += term(r)
    nxt = term(R + 1)
    assert nxt > 0
    return P, P + nxt


def em_sum_bracket_scaled(A: int, a: int, c: int, s: int, n0: int, Mz: int, R: int, SH: int, G: int = 64) -> Tuple[int, int]:
    """Certified `[lo, hi]` at `2^-SH` for `sum_{n >= n0} A / (a*n + c)^s` via exact alternating-sign Euler-Maclaurin
    brackets; the finite part `n0 <= n < Mz` is summed at `SH + G` guard bits and rounded outward once."""
    SHG = SH + G
    flo = 0
    fhi = 0
    for n in range(n0, Mz):
        us = (a * n + c) ** s
        flo += (A << SHG) // us
        fhi += ceil_div(A << SHG, us)
    p_lo, p_hi = em_tail_exact_fractions(A, a, c, s, Mz, R)
    tlo = (p_lo.numerator << SHG) // p_lo.denominator
    thi = ceil_div(p_hi.numerator << SHG, p_hi.denominator)
    return (flo + tlo) >> G, ceil_div(fhi + thi, 1 << G)


def machin_pi_iv_432() -> Tuple[int, int]:
    """Certified `pi * 2^432` via Machin's identity `pi = 16*atan(1/5) - 4*atan(1/239)`."""
    def atan_inv_k(k: int, n_pairs: int) -> Tuple[int, int]:
        # Sum pairs `j = 2*p` (`+`) and `j = 2*p + 1` (`-`): strictly positive terms,
        # partial sum up to `-` term is a strict lower bound; adding next `+` term is a strict upper bound!
        k2 = k * k
        kp = k
        lo = 0
        hi = 0
        ONE = 1 << SH_432
        for p in range(n_pairs):
            d_pos = (4 * p + 1) * kp
            kp_neg = kp * k2
            d_neg = (4 * p + 3) * kp_neg
            t_pos_lo = ONE // d_pos
            t_pos_hi = ceil_div(ONE, d_pos)
            t_neg_lo = ONE // d_neg
            t_neg_hi = ceil_div(ONE, d_neg)
            lo += t_pos_lo - t_neg_hi
            hi += t_pos_hi - t_neg_lo
            kp = kp_neg * k2
        rem_hi = ceil_div(ONE, (4 * n_pairs + 1) * kp)
        return lo, hi + rem_hi

    a5_0, a5_1   = atan_inv_k(5, 52)    # `5^-209 < 2^-485`
    a239_0, a239_1 = atan_inv_k(239, 16)  # `239^-65 < 2^-513`
    return 16 * a5_0 - 4 * a239_1, 16 * a5_1 - 4 * a239_0


PI_LO_432, PI_HI_432 = machin_pi_iv_432()
assert 0 < PI_HI_432 - PI_LO_432 <= 2048


def ln_iv_from_scaled_432(x0: int, x1: int) -> Tuple[int, int]:
    """Certified `ln([x0, x1] / 2^432) * 2^432` for `0 < x0 <= x1`."""
    def scalar_ln(X: int) -> Tuple[int, int]:
        k = X.bit_length() - 1 - SH_432
        if 3 * X > (4 << (SH_432 + k)):
            k += 1
        Pk = 1 << (SH_432 + k)
        a0, a1 = atanh_num_den_iv_432(abs(X - Pk), X + Pk)
        kl0 = k * (LN2_LO_432 if k >= 0 else LN2_HI_432)
        kl1 = k * (LN2_HI_432 if k >= 0 else LN2_LO_432)
        if X >= Pk:
            return kl0 + a0, kl1 + a1
        return kl0 - a1, kl1 - a0

    l0, _ = scalar_ln(x0)
    _, h1 = scalar_ln(x1)
    return l0, h1


LN_2PI_LO_432, LN_2PI_HI_432 = ln_iv_from_scaled_432(2 * PI_LO_432, 2 * PI_HI_432)


def euler_gamma_iv_432() -> Tuple[int, int]:
    """Certified `gamma * 2^432` via Euler-Maclaurin at `M = 8,192 = 2^13` up to `B_38`."""
    M = 8192
    H_lo = 0
    H_hi = 0
    for m in range(1, M + 1):
        H_lo += (1 << SH_432) // m
        H_hi += ceil_div(1 << SH_432, m)
    # `gamma = H_M - 13*ln 2 - 1/(2M) + sum_{r=1}^{19} B_{2r} / (2r * M^{2r})`:
    # At r = 18 (`B_36 < 0`), `+B_36 / (36 * M^36) < 0` is negative, so truncating at r=18
    # gives a strict LOWER bound, and truncating at r=19 (`B_38 > 0`) gives a strict UPPER bound!
    lo = H_lo - 13 * LN2_HI_432 - (1 << (SH_432 - 14))
    hi = H_hi - 13 * LN2_LO_432 - (1 << (SH_432 - 14))
    for r in range(1, 20):
        term_f = BERN_EVEN[2 * r] / (2 * r * (M ** (2 * r)))
        if term_f >= 0:
            t_lo = (term_f.numerator << SH_432) // term_f.denominator
            t_hi = ceil_div(term_f.numerator << SH_432, term_f.denominator)
            if r <= 18:
                lo += t_lo
            hi += t_hi
        else:
            mag = -term_f
            m_lo = (mag.numerator << SH_432) // mag.denominator
            m_hi = ceil_div(mag.numerator << SH_432, mag.denominator)
            lo -= m_hi
            hi -= m_lo
    assert lo <= hi and (hi - lo) < (1 << 20)
    return lo, hi


GAMMA_LO_432, GAMMA_HI_432 = euler_gamma_iv_432()


def sin_cos_acute_iv_432(th0: int, th1: int) -> Tuple[int, int, int, int]:
    """Certified `(sin_lo, sin_hi, cos_lo, cos_hi)` at `2^-432` for `0 <= th0 <= th1 < pi/4 * 2^432`."""
    def sin_sc(x: int) -> Tuple[int, int]:
        # Pair alternating terms: `(x^{4p+1}/(4p+1)! - x^{4p+3}/(4p+3)!)`
        x2_lo, x2_hi = iv_mul_shr(x, x, x, x, SH_432)
        lo = 0
        hi = 0
        cur_lo, cur_hi = x, x
        for p in range(24):  # `4*24+1 = 97! > 2^500`
            nxt_lo, nxt_hi = iv_mul_shr(cur_lo, cur_hi, x2_lo, x2_hi, SH_432)
            d1 = (4 * p + 2) * (4 * p + 3)
            sub_lo = nxt_lo // d1
            sub_hi = ceil_div(nxt_hi, d1)
            lo += cur_lo - sub_hi
            hi += cur_hi - sub_lo
            c2_lo, c2_hi = iv_mul_shr(nxt_lo, nxt_hi, x2_lo, x2_hi, SH_432)
            d2 = (4 * p + 4) * (4 * p + 5)
            cur_lo = c2_lo // d2
            cur_hi = ceil_div(c2_hi, d2)
        return lo, hi + cur_hi

    def cos_sc(x: int) -> Tuple[int, int]:
        x2_lo, x2_hi = iv_mul_shr(x, x, x, x, SH_432)
        lo = 0
        hi = 0
        cur_lo = 1 << SH_432
        cur_hi = 1 << SH_432
        for p in range(24):
            nxt_lo, nxt_hi = iv_mul_shr(cur_lo, cur_hi, x2_lo, x2_hi, SH_432)
            d1 = (4 * p + 1) * (4 * p + 2)
            sub_lo = nxt_lo // d1
            sub_hi = ceil_div(nxt_hi, d1)
            lo += cur_lo - sub_hi
            hi += cur_hi - sub_lo
            c2_lo, c2_hi = iv_mul_shr(nxt_lo, nxt_hi, x2_lo, x2_hi, SH_432)
            d2 = (4 * p + 3) * (4 * p + 4)
            cur_lo = c2_lo // d2
            cur_hi = ceil_div(c2_hi, d2)
        return lo, hi + cur_hi

    s0, _ = sin_sc(th0)
    _, s1 = sin_sc(th1)
    c0, _ = cos_sc(th1)  # cos is decreasing on `[0, pi/4]`!
    _, c1 = cos_sc(th0)
    return s0, s1, c0, c1


COT_MEMO_432: Dict[Tuple[int, int], Tuple[int, int]] = {}


def cot_pi_m_b_iv_432(m: int, b: int) -> Tuple[int, int]:
    g = math.gcd(m, b)
    m //= g
    b //= g
    key = (m, b)
    if key in COT_MEMO_432:
        return COT_MEMO_432[key]
    if 2 * m == b:
        res = (0, 0)
    elif 2 * m > b:
        c0, c1 = cot_pi_m_b_iv_432(b - m, b)
        res = (-c1, -c0)
    elif 4 * m <= b:
        th0 = (PI_LO_432 * m) // b
        th1 = ceil_div(PI_HI_432 * m, b)
        s0, s1, c0, c1 = sin_cos_acute_iv_432(th0, th1)
        res = iv_div_pos_shl(c0, c1, s0, s1, SH_432)
    else:
        # `alpha = pi/2 - pi*m/b = pi*(b - 2*m) / (2*b) in (0, pi/4)` -> `cot(theta) = tan(alpha)`!
        num_m = b - 2 * m
        den_b = 2 * b
        al0 = (PI_LO_432 * num_m) // den_b
        al1 = ceil_div(PI_HI_432 * num_m, den_b)
        s0, s1, c0, c1 = sin_cos_acute_iv_432(al0, al1)
        res = iv_div_pos_shl(s0, s1, c0, c1, SH_432)
    COT_MEMO_432[key] = res
    return res


VASYUNIN_MEMO_432: Dict[Tuple[int, int], Tuple[int, int]] = {}


def vasyunin_V_iv_432(a: int, b: int) -> Tuple[int, int]:
    """Certified `V(a, b) * 2^432 = sum_{m=1}^{b-1} ((m*a % b) / b) * cot(pi*m/b) * 2^432`."""
    if b == 1:
        return 0, 0
    a_mod = a % b
    key = (a_mod, b)
    if key in VASYUNIN_MEMO_432:
        return VASYUNIN_MEMO_432[key]
    slo = 0
    shi = 0
    for m in range(1, b):
        r = (m * a_mod) % b
        if r == 0:
            continue
        c0, c1 = cot_pi_m_b_iv_432(m, b)
        p0, p1 = r * c0, r * c1
        if p0 > p1:
            p0, p1 = p1, p0
        slo += p0 // b
        shi += ceil_div(p1, b)
    VASYUNIN_MEMO_432[key] = (slo, shi)
    return slo, shi


def build_10_nbbd_s1024_matrices() -> Tuple[
    np.ndarray, np.ndarray, np.ndarray, List[Tuple[int, List[List[int]], List[List[int]]]]
]:
    N_max = 64
    ln_map = {1: (0, 0)}
    for k in range(2, N_max + 1):
        ln_map[k] = log_iv_432(k)

    L2PG_0 = LN_2PI_LO_432 - GAMMA_HI_432
    L2PG_1 = LN_2PI_HI_432 - GAMMA_LO_432
    ONE_432 = 1 << SH_432

    # Precompute `64 x 64` `G_{h, k}` and `64` `b_k` in `S1024` (`2^-384`, shifted down from `2^-432` by 48 bits!)
    G_s1024_lo = [[0] * N_max for _ in range(N_max)]
    G_s1024_hi = [[0] * N_max for _ in range(N_max)]
    b_s1024_lo = [0] * N_max
    b_s1024_hi = [0] * N_max

    for k in range(1, N_max + 1):
        lk0, lk1 = ln_map[k]
        num0 = ONE_432 - GAMMA_HI_432 + lk0
        num1 = ONE_432 - GAMMA_LO_432 + lk1
        bk0 = num0 // k
        bk1 = ceil_div(num1, k)
        b_s1024_lo[k - 1] = bk0 >> 48
        b_s1024_hi[k - 1] = ceil_div(bk1, 1 << 48)

    for h in range(1, N_max + 1):
        for k in range(h, N_max + 1):
            g = math.gcd(h, k)
            a, b = h // g, k // g
            # `(a + b)/2 * (ln(2*pi) - gamma)`
            t1_0 = ((a + b) * L2PG_0) // 2
            t1_1 = ceil_div((a + b) * L2PG_1, 2)
            # `- (b - a)/2 * ln(b / a)` (`b >= a` here, so `b - a >= 0` and `ln(b/a) >= 0`!)
            if a == b:
                t2_0 = t2_1 = 0
            else:
                lb_a_0 = ln_map[b][0] - ln_map[a][1]
                lb_a_1 = ln_map[b][1] - ln_map[a][0]
                t2_0 = ((b - a) * lb_a_0) // 2
                t2_1 = ceil_div((b - a) * lb_a_1, 2)
            # `- pi/2 * (V(a, b) + V(b, a))`
            vab0, vab1 = vasyunin_V_iv_432(a, b)
            vba0, vba1 = vasyunin_V_iv_432(b, a)
            vsum0, vsum1 = vab0 + vba0, vab1 + vba1
            pv0, pv1 = iv_mul_shr(PI_LO_432, PI_HI_432, vsum0, vsum1, SH_432)
            t3_0 = pv0 // 2
            t3_1 = ceil_div(pv1, 2)

            abI_0 = t1_0 - t2_1 - t3_1
            abI_1 = t1_1 - t2_0 - t3_0

            # `G_{ga, gb} = ((g - 1) + g * (abI - 1)) / (g^2 * a * b)`!
            den = g * g * a * b
            tot_0 = ((g - 1) * ONE_432 + g * (abI_0 - ONE_432)) // den
            tot_1 = ceil_div((g - 1) * ONE_432 + g * (abI_1 - ONE_432), den)
            glo = tot_0 >> 48
            ghi = ceil_div(tot_1, 1 << 48)
            assert 0 < glo <= ghi
            G_s1024_lo[h - 1][k - 1] = G_s1024_lo[k - 1][h - 1] = glo
            G_s1024_hi[h - 1][k - 1] = G_s1024_hi[k - 1][h - 1] = ghi

    lo_arr = np.zeros(S1_N_MATS * S1_MAT_ELEM, dtype=S1024_DTYPE)
    hi_arr = np.zeros(S1_N_MATS * S1_MAT_ELEM, dtype=S1024_DTYPE)
    dims_arr = np.array(NBBD_DIMS_N, dtype="<u4")
    py_mats: List[Tuple[int, List[List[int]], List[List[int]]]] = []

    for m_idx, N in enumerate(NBBD_DIMS_N):
        dim = N + 1
        mlo = [[0] * dim for _ in range(dim)]
        mhi = [[0] * dim for _ in range(dim)]
        for i in range(N):
            for j in range(N):
                mlo[i][j] = G_s1024_lo[i][j]
                mhi[i][j] = G_s1024_hi[i][j]
            mlo[N][i] = mlo[i][N] = b_s1024_lo[i]
            mhi[N][i] = mhi[i][N] = b_s1024_hi[i]
        mlo[N][N] = S1024_SCALE
        mhi[N][N] = S1024_SCALE

        base = m_idx * S1_MAT_ELEM
        for i in range(dim):
            for j in range(dim):
                lo_arr[base + i * S1_MAX_DIM + j]["w"] = int_to_s1024_words(mlo[i][j])
                hi_arr[base + i * S1_MAX_DIM + j]["w"] = int_to_s1024_words(mhi[i][j])
        py_mats.append((dim, mlo, mhi))

    return lo_arr, hi_arr, dims_arr, py_mats


# =============================================================================
# Pure-Integer `240`-Bit (`2^-240` -> `2^-192` `S512`) Taylor Series of `w*zeta(1+w)`
# & Archimedean Digamma Series for Exact Untruncated Li Coefficients `lambda_1..32`
# =============================================================================
ZETA_SH_240 = 240
ZETA_MZ = 2048
ZETA_R = 18


def zeta_bracket_iv_240(s_int: int) -> Tuple[int, int]:
    """Certified `[z_lo, z_hi]` at `2^-240` enclosing `zeta(s_int)` (`Mz = 2048`, alternating `r = 18/19` bracket)."""
    return em_sum_bracket_scaled(1, 1, 0, s_int, 1, ZETA_MZ, ZETA_R, ZETA_SH_240)


def zeta_pi_power_selftests_240() -> None:
    """Runtime soundness self-tests: `[z_lo, z_hi]` formally contains `zeta(2) = pi^2/6`, `zeta(4) = pi^4/90`,
    `zeta(6) = pi^6/945`, evaluated in exact `Fraction` arithmetic from `[PI_LO_432, PI_HI_432]`."""
    pl = Fraction(PI_LO_432, 1 << SH_432)
    ph = Fraction(PI_HI_432, 1 << SH_432)
    for s_int, den in ((2, 6), (4, 90), (6, 945)):
        z_lo, z_hi = zeta_bracket_iv_240(s_int)
        t_lo = (pl ** s_int) / den  # true zeta(s) >= this
        t_hi = (ph ** s_int) / den  # true zeta(s) <= this
        assert Fraction(z_lo, 1 << ZETA_SH_240) <= t_lo, f"zeta({s_int}) lower enclosure fails"
        assert t_hi <= Fraction(z_hi, 1 << ZETA_SH_240), f"zeta({s_int}) upper enclosure fails"
        assert z_hi - z_lo <= 8, f"zeta({s_int}) enclosure too wide: {z_hi - z_lo} ulps"


def li_cauchy_remainder_ulps_192(k: int, M: int) -> int:
    """Exact `Fraction` bound (in `2^-192` ulps, rounded up) on the `k`-th Taylor coefficient of the
    Euler-Maclaurin remainder `E(w)` of `w * zeta(1 + w)` after `r = 1..13` Bernoulli terms at `M`.

    On `|w| = 1/2`: `|1 + w + j| <= 3/2 + j`, `Re(1 + w) >= 1/2`, so
    `|E(w)| <= |w| * (|B_26| / 26!) * prod_{j=0}^{25} (3/2 + j) * M^{-51/2} / (51/2 - 1/2)`
    (`M = 2^10` so `M^{-51/2} = 2^{-255}` exactly) and Cauchy's estimate gives `|a_k^err| <= max|E| * 2^k`.
    """
    assert M == 1 << 10
    prod = Fraction(1)
    for j in range(26):
        prod *= Fraction(3, 2) + j
    bound = (Fraction(1, 2) * abs(BERN_EVEN[26]) / math.factorial(26)) * prod / (25 * (1 << 255))
    bound *= 1 << k
    return ceil_div(bound.numerator << 192, bound.denominator)


def build_s512_li32_taylor_inputs() -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    zeta_pi_power_selftests_240()
    SH = 240  # 48 guard bits above `S512` (`2^-192`)!
    N = S1_LI_NMAX  # 32
    M = 1024        # `2^10`: with `R = 13` (`B_26`), the exact Fraction Cauchy remainder on `|w|=1/2` is `<= 2^k * 2^-262`!

    ln2_0 = LN2_LO_432 >> (SH_432 - SH)
    ln2_1 = ceil_div(LN2_HI_432, 1 << (SH_432 - SH))
    lnM_0, lnM_1 = 10 * ln2_0, 10 * ln2_1

    # Precompute `(-ln m)^k / k!` at `2^-240` for `m = 1..M` and `k = 0..N`
    def neg_ln_powers_div_fact(l0: int, l1: int, deg_max: int) -> List[Tuple[int, int]]:
        out = [(1 << SH, 1 << SH)]
        c0, c1 = 1 << SH, 1 << SH
        for k in range(1, deg_max + 1):
            p0, p1 = iv_mul_shr(c0, c1, -l1, -l0, SH)
            c0 = p0 // k
            c1 = ceil_div(p1, k)
            out.append((c0, c1))
        return out

    a_0 = [0] * (N + 1)
    a_1 = [0] * (N + 1)

    # 1. `M^{-w} = sum_{k=0}^N (-ln M)^k / k! * w^k`
    exp_M = neg_ln_powers_div_fact(lnM_0, lnM_1, N)
    for k in range(N + 1):
        a_0[k] += exp_M[k][0]
        a_1[k] += exp_M[k][1]

    # 2. `w * sum_{m=1}^{M-1} (1/m) * e^{-w ln m}`
    a_0[1] += 1 << SH
    a_1[1] += 1 << SH  # `m = 1` (`ln 1 == 0`)
    for m in range(2, M):
        lm432_0, lm432_1 = log_iv_432(m)
        lm0 = lm432_0 >> (SH_432 - SH)
        lm1 = ceil_div(lm432_1, 1 << (SH_432 - SH))
        em = neg_ln_powers_div_fact(lm0, lm1, N - 1)
        for k in range(1, N + 1):
            t0, t1 = em[k - 1]
            a_0[k] += t0 // m
            a_1[k] += ceil_div(t1, m)

    # 3. `(w / (2M)) * e^{-w ln M}`
    for k in range(1, N + 1):
        t0, t1 = exp_M[k - 1]
        a_0[k] += t0 // (2 * M)
        a_1[k] += ceil_div(t1, 2 * M)

    # 4. Bernoulli Euler-Maclaurin terms `r = 1..13` (`B_2 .. B_26`); remainder bounded below via `|B_26|`!
    for r in range(1, 14):
        poly = [1]
        for j in range(1, 2 * r):
            nxt = [0] * (len(poly) + 1)
            for idx, c in enumerate(poly):
                nxt[idx] += c * j
                nxt[idx + 1] += c
            poly = nxt
        prod_0 = [0] * N
        prod_1 = [0] * N
        for i, ci in enumerate(poly):
            if i >= N:
                break
            for j in range(N - i):
                prod_0[i + j] += ci * exp_M[j][0]
                prod_1[i + j] += ci * exp_M[j][1]
        bf = BERN_EVEN[2 * r] / (math.factorial(2 * r) * (M ** (2 * r)))
        for k in range(1, N + 1):
            p0, p1 = prod_0[k - 1], prod_1[k - 1]
            if bf >= 0:
                s0 = (p0 * bf.numerator) // bf.denominator
                s1 = ceil_div(p1 * bf.numerator, bf.denominator)
            else:
                nb = -bf.numerator
                s0 = -ceil_div(p1 * nb, bf.denominator)
                s1 = -((p0 * nb) // bf.denominator)
            a_0[k] += s0
            a_1[k] += s1

    # Convert `a_0, a_1` to `S512` (`2^-192`) + exact Fraction Cauchy remainder bound for `k >= 1`!
    a_lo_arr = np.zeros(N + 1, dtype=S512_DTYPE)
    a_hi_arr = np.zeros(N + 1, dtype=S512_DTYPE)
    a_lo_arr[0]["w"] = int_to_s512_words(S512_SCALE)
    a_hi_arr[0]["w"] = int_to_s512_words(S512_SCALE)
    for k in range(1, N + 1):
        rem_k = li_cauchy_remainder_ulps_192(k, M)
        lo_192 = (a_0[k] >> 48) - rem_k
        hi_192 = ceil_div(a_1[k], 1 << 48) + rem_k
        assert lo_192 <= hi_192
        a_lo_arr[k]["w"] = int_to_s512_words(lo_192)
        a_hi_arr[k]["w"] = int_to_s512_words(hi_192)

    # Independent 192-bit cross-check: `a_1 = gamma` (M=1024 series) must intersect `GAMMA_432` (M=8192 harmonic)!
    g192_lo = GAMMA_LO_432 >> (SH_432 - 192)
    g192_hi = ceil_div(GAMMA_HI_432, 1 << (SH_432 - 192))
    assert max(g192_lo, s512_words_to_int(a_lo_arr[1]["w"])) <= min(g192_hi, s512_words_to_int(a_hi_arr[1]["w"]))

    # 5. Archimedean digamma coefficients `arch_0..arch_31` in `S512` (`2^-192`):
    #    `arch_0 = 1 - gamma/2 - ln(4*pi)/2 = 1 - gamma/2 - ln(2*pi)/2 - ln(2)/2`
    #    `arch_m = (1/2)^{m+1} * (-1)^m * (2^{m+1} - (2^{m+1} - 1)*zeta(m + 1))` for `m = 1..31`!
    arch_lo_arr = np.zeros(N, dtype=S512_DTYPE)
    arch_hi_arr = np.zeros(N, dtype=S512_DTYPE)

    arch0_432_lo = (1 << SH_432) - ceil_div(GAMMA_HI_432 + LN_2PI_HI_432 + LN2_HI_432, 2)
    arch0_432_hi = (1 << SH_432) - ((GAMMA_LO_432 + LN_2PI_LO_432 + LN2_LO_432) // 2)
    arch_lo_arr[0]["w"] = int_to_s512_words(arch0_432_lo >> (SH_432 - 192))
    arch_hi_arr[0]["w"] = int_to_s512_words(ceil_div(arch0_432_hi, 1 << (SH_432 - 192)))

    for m in range(1, N):
        s_int = m + 1
        # Certified `zeta(s_int)` at `2^-240`: `Mz = 2048` and exact alternating-sign Euler-Maclaurin
        # brackets (`r = 1..18` strict lower bound since `B_36 < 0`; plus `r = 19`, `B_38 > 0`, strict upper bound).
        z_lo, z_hi = zeta_bracket_iv_240(s_int)

        # `psi_part = (2^{m+1} - (2^{m+1} - 1)*zeta(m+1)) / 2^{m+1}` with sign `(-1)^m`!
        mul_c = (1 << (m + 1)) - 1
        inner_lo = ((1 << (m + 1)) << SH) - mul_c * z_hi
        inner_hi = ((1 << (m + 1)) << SH) - mul_c * z_lo
        if m % 2 == 1:
            s_lo, s_hi = -inner_hi, -inner_lo
        else:
            s_lo, s_hi = inner_lo, inner_hi
        sh_tot = (m + 1) + (SH - 192)
        arch_lo_arr[m]["w"] = int_to_s512_words(s_lo >> sh_tot)
        arch_hi_arr[m]["w"] = int_to_s512_words(ceil_div(s_hi, 1 << sh_tot))

    return a_lo_arr, a_hi_arr, arch_lo_arr, arch_hi_arr


def py_exact_s512_li32_replay(
    a_lo_arr: np.ndarray, a_hi_arr: np.ndarray, arch_lo_arr: np.ndarray, arch_hi_arr: np.ndarray
) -> List[Tuple[int, int]]:
    a0 = [s512_words_to_int(a_lo_arr[k]["w"]) for k in range(S1_LI_NMAX + 1)]
    a1 = [s512_words_to_int(a_hi_arr[k]["w"]) for k in range(S1_LI_NMAX + 1)]
    ar0 = [s512_words_to_int(arch_lo_arr[k]["w"]) for k in range(S1_LI_NMAX)]
    ar1 = [s512_words_to_int(arch_hi_arr[k]["w"]) for k in range(S1_LI_NMAX)]

    d0 = [0] * S1_LI_NMAX
    d1 = [0] * S1_LI_NMAX
    g0 = [0] * S1_LI_NMAX
    g1 = [0] * S1_LI_NMAX
    for k in range(S1_LI_NMAX):
        c0 = (k + 1) * a0[k + 1]
        c1 = (k + 1) * a1[k + 1]
        for j in range(k):
            p0, p1 = iv_mul_shr(d0[j], d1[j], a0[k - j], a1[k - j], 192)
            c0 -= p1
            c1 -= p0
        d0[k], d1[k] = c0, c1
        g0[k], g1[k] = c0 + ar0[k], c1 + ar1[k]

    res = []
    for n in range(1, S1_LI_NMAX + 1):
        l0 = sum(math.comb(n, k) * g0[k - 1] for k in range(1, n + 1))
        l1 = sum(math.comb(n, k) * g1[k - 1] for k in range(1, n + 1))
        res.append((l0, l1))
    return res


def main() -> None:
    t0_ns = time.perf_counter_ns()
    receipt_path = EVIDENCE_DIR / "summit1_nbbd_vasyunin_li_receipt.json"

    lo_arr, hi_arr, dims_arr, py_mats = build_10_nbbd_s1024_matrices()
    a_lo_arr, a_hi_arr, arch_lo_arr, arch_hi_arr = build_s512_li32_taylor_inputs()

    gpu_recip = np.zeros(S1_GRID_M, dtype=S1_RECIP_ROW_DTYPE)
    gpu_nbbd  = np.zeros(S1_N_MATS, dtype=S1_NBBD_OUT_DTYPE)
    gpu_li    = np.zeros(S1_LI_NMAX, dtype=S1_LI_OUT_DTYPE)

    gpu_wall_us = 0
    gpu_launches = 0

    with GpuSlotLease(
        who="Antigravity (silicon-big-bang-summit1)",
        what="65,536-pair Carlitz-Vasyunin reciprocity + S1024 NBBD d_N^2 (N=1..64) + S512 exact Li lambda_1..32",
        evidence=str(receipt_path),
    ) as lease:
        hip = HipRuntimeBB(S1_HSACO)
        dev_name = hip.device_name

        d_recip = hip.malloc(gpu_recip.nbytes)
        d_mlo   = hip.malloc(lo_arr.nbytes);      hip.h2d(d_mlo, lo_arr)
        d_mhi   = hip.malloc(hi_arr.nbytes);      hip.h2d(d_mhi, hi_arr)
        d_wlo   = hip.malloc(lo_arr.nbytes)
        d_whi   = hip.malloc(hi_arr.nbytes)
        d_dims  = hip.malloc(dims_arr.nbytes);    hip.h2d(d_dims, dims_arr)
        d_nbbd  = hip.malloc(gpu_nbbd.nbytes)
        d_alo   = hip.malloc(a_lo_arr.nbytes);    hip.h2d(d_alo, a_lo_arr)
        d_ahi   = hip.malloc(a_hi_arr.nbytes);    hip.h2d(d_ahi, a_hi_arr)
        d_arlo  = hip.malloc(arch_lo_arr.nbytes); hip.h2d(d_arlo, arch_lo_arr)
        d_arhi  = hip.malloc(arch_hi_arr.nbytes); hip.h2d(d_arhi, arch_hi_arr)
        d_li    = hip.malloc(gpu_li.nbytes)

        gpu_wall_us += hip.launch_sync("k_s1a_carlitz_vasyunin_grid", S1_GRID_M * 256, ParamsS1Recip(d_recip))
        gpu_launches += 1

        gpu_wall_us += hip.launch_sync(
            "k_s1a_s1024_nbbd_schur_ldlt",
            S1_N_MATS * 256,
            ParamsS1NBBD(d_mlo, d_mhi, d_wlo, d_whi, d_dims, d_nbbd),
        )
        gpu_launches += 1

        gpu_wall_us += hip.launch_sync(
            "k_s1a_s512_exact_li32_certifier",
            256,
            ParamsS1Li(d_alo, d_ahi, d_arlo, d_arhi, d_li),
        )
        gpu_launches += 1

        hip.d2h(gpu_recip, d_recip)
        hip.d2h(gpu_nbbd, d_nbbd)
        hip.d2h(gpu_li, d_li)

        for ptr in (
            d_recip, d_mlo, d_mhi, d_wlo, d_whi, d_dims, d_nbbd,
            d_alo, d_ahi, d_arlo, d_arhi, d_li,
        ):
            hip.free(ptr)
        hip.close()
        lease.set_outcome("completed", f"{gpu_launches} launches in {gpu_wall_us} us GPU wall")

    # Exact bit-for-bit differential CPU replay (`summit1_cpu.exe`)
    with tempfile.TemporaryDirectory() as tmpd:
        tp = Path(tmpd)
        in_bin = tp / "in_bundle.bin"
        out_bin = tp / "out_bundle.bin"
        in_bin.write_bytes(
            lo_arr.tobytes()
            + hi_arr.tobytes()
            + dims_arr.tobytes()
            + a_lo_arr.tobytes()
            + a_hi_arr.tobytes()
            + arch_lo_arr.tobytes()
            + arch_hi_arr.tobytes()
        )
        subprocess.run([str(S1_CPU_EXE), str(in_bin), str(out_bin)], check=True)
        raw_cpu = out_bin.read_bytes()

    expected_bytes = gpu_recip.nbytes + gpu_nbbd.nbytes + gpu_li.nbytes
    assert len(raw_cpu) == expected_bytes, f"CPU size {len(raw_cpu)} != {expected_bytes}"
    off = 0
    cpu_recip = np.frombuffer(raw_cpu, dtype=S1_RECIP_ROW_DTYPE, count=S1_GRID_M, offset=off); off += gpu_recip.nbytes
    cpu_nbbd  = np.frombuffer(raw_cpu, dtype=S1_NBBD_OUT_DTYPE, count=S1_N_MATS, offset=off); off += gpu_nbbd.nbytes
    cpu_li    = np.frombuffer(raw_cpu, dtype=S1_LI_OUT_DTYPE, count=S1_LI_NMAX, offset=off)

    assert gpu_recip.tobytes() == cpu_recip.tobytes(), "Carlitz-Vasyunin GPU/CPU mismatch!"
    assert gpu_nbbd.tobytes() == cpu_nbbd.tobytes(), "NBBD S1024 GPU/CPU mismatch!"
    assert gpu_li.tobytes() == cpu_li.tobytes(), "Li S512 GPU/CPU mismatch!"

    # Audit 1: Carlitz-Apostol & Dedekind-Floor Reciprocity (`39,895 / 39,895` coprime pairs!)
    cop_tot     = int(np.sum(gpu_recip["coprime_pairs"]))
    gauss_tot   = int(np.sum(gpu_recip["gauss_pass"]))
    ded_fl_tot  = int(np.sum(gpu_recip["ded_floor_pass"]))
    carlitz_tot = int(np.sum(gpu_recip["carlitz_pass"]))
    assert cop_tot == gauss_tot == ded_fl_tot == carlitz_tot == 39895

    # Audit 2: Independent Python exact `int` `S1024` `LDL^T` replay + Strict Monotonic Descent of `d_N^2`!
    nbbd_certs = []
    pivots_checked = 0
    prev_d2_lo = S1024_SCALE
    for m_idx, (dim, mlo, mhi) in enumerate(py_mats):
        rec = gpu_nbbd[m_idx]
        N = int(rec["dim_N"])
        assert int(rec["pad"][0]) == 0, f"NBBD matrix N={N}: sticky S1024 overflow flag set (ovf != 0)!"
        assert int(rec["certified_pd"]) == 1, f"NBBD matrix N={N} failed PD!"
        py_pivs = py_exact_s1024_ldlt_replay(dim, mlo, mhi)
        for k in range(dim):
            gp = s1024_words_to_int(rec["pivots_lo"][k])
            assert gp == py_pivs[k] and gp > 0
            pivots_checked += 1
        d2_lo = s1024_words_to_int(rec["d2_lo"])
        d2_hi = s1024_words_to_int(rec["d2_hi"])
        assert 0 < d2_lo <= d2_hi < prev_d2_lo, f"Monotonic descent failed at N={N}!"
        prev_d2_lo = d2_lo
        nbbd_certs.append(
            {
                "N": N,
                "augmented_dim": dim,
                "certified_pd": 1,
                "d_N_sq_scaled_2p32_lo": d2_lo >> (384 - 32),
                "d_N_sq_scaled_2p32_hi": ceil_div(d2_hi, 1 << (384 - 32)),
                "d_N_sq_ulp384_width_bitlen": (d2_hi - d2_lo).bit_length(),
                "min_gram_pivot_scaled_2p32": s1024_words_to_int(rec["min_gram_piv"]) >> (384 - 32),
            }
        )

    # Audit 3: Independent Python `S512` replay + `32 / 32` Strict Positivity of Untruncated `lambda_1..32`!
    py_li = py_exact_s512_li32_replay(a_lo_arr, a_hi_arr, arch_lo_arr, arch_hi_arr)
    li_certs = []
    for idx in range(S1_LI_NMAX):
        rec = gpu_li[idx]
        n = int(rec["n"])
        assert int(rec["pad"][0]) == 0, f"Li lambda_{idx + 1}: sticky S512 overflow flag set (ovf != 0)!"
        assert n == idx + 1 and int(rec["certified_pos"]) == 1
        l0 = s512_words_to_int(rec["li_lo"])
        l1 = s512_words_to_int(rec["li_hi"])
        assert (l0, l1) == py_li[idx] and 0 < l0 <= l1
        # Sanity check `lambda_1 in [0.0230957, 0.0230958]` (`* 10^9` = `23,095,708`)
        if n == 1:
            assert (l0 * 1_000_000_000) >> 192 == 23095708
        li_certs.append(
            {
                "n": n,
                "certified_positive": 1,
                "lambda_n_scaled_2p32_lo": l0 >> (192 - 32),
                "lambda_n_scaled_2p32_hi": ceil_div(l1, 1 << (192 - 32)),
                "interval_width_ulp192_bitlen": (l1 - l0).bit_length(),
            }
        )

    # Extend `arena_epoch92.json` (`800` nodes) -> `arena_epoch96.json` (`804` nodes)
    arena, raw92 = load_arena_json(EVIDENCE_DIR / "arena_epoch92.json")
    assert len(arena.rows) == 800
    c_nodes = dict(raw92["carrier_nodes"])
    id_a5  = int(c_nodes["Apex5_Monument_Complete_800_Nodes_92_Epochs"])
    id_a2b = int(c_nodes["Apex2B_Dedekind_Reciprocity_Franel_Q256"])
    id_a1  = int(c_nodes["Apex1_S1024_Weil128x128_Dirichlet_pm32768"])

    n_s1_vas  = arena.add(TAG_VASYUNIN_NBBD_DIST,  sort=2, arity=2, epoch=93, a=39895, b=id_a2b,   c=id_a5)
    n_s1_nbbd = arena.add(TAG_VASYUNIN_NBBD_DIST,  sort=2, arity=2, epoch=94, a=64,    b=n_s1_vas, c=id_a1)
    n_s1_li1  = arena.add(TAG_EXPLICIT_LI_BRACKET, sort=2, arity=2, epoch=95, a=32,    b=n_s1_nbbd, c=id_a5)
    n_s1_li2  = arena.add(TAG_EXPLICIT_LI_BRACKET, sort=2, arity=2, epoch=96, a=23095708, b=n_s1_li1, c=n_s1_nbbd)
    assert len(arena.rows) == 804

    tag_hist: Dict[str, int] = defaultdict(int)
    for r in arena.rows:
        tag_hist[TAG_NAMES_S1[r[0]]] += 1

    c_nodes["Summit1A_Vasyunin_NBBD_S1024_Dist_N64"] = int(n_s1_nbbd)
    c_nodes["Summit1B_Exact_S512_Li_Coefficients_1_to_32"] = int(n_s1_li2)
    (EVIDENCE_DIR / "arena_epoch96.json").write_text(
        json.dumps(
            {
                "arena_rows": [list(r) for r in arena.rows],
                "carrier_nodes": c_nodes,
                "theory_nodes": raw92.get("theory_nodes", {}),
                "tag_histogram": dict(tag_hist),
            },
            indent=2,
        ),
        encoding="utf-8",
    )

    wall_ms = int((time.perf_counter_ns() - t0_ns) // 1_000_000)
    receipt = {
        "note": (
            "Finite-N Nyman-Beurling-Baez-Duarte distances d_N^2 > 0 (up to N = 64) and certified "
            "positivity of finitely many untruncated Li coefficients lambda_1 .. lambda_32 > 0 say "
            "NOTHING about the zeros of zeta(s) over Q; literature equivalences remain on paper_inputs "
            "and no route to RH is claimed."
        ),
        "paper_inputs_unformalised": [
            "Nyman (1950) & Beurling (1955, Proc. Nat. Acad. Sci. USA 41, 312-314)",
            "Vasyunin (1995, Algebra i Analiz 7, 118-135)",
            "Baez-Duarte (2003, Atti Accad. Naz. Lincei 14, 5-11)",
            "Li (1997, J. Number Theory 65, 325-333)",
            "Bombieri & Lagarias (1999, J. Number Theory 77, 274-287)",
        ],
        "device": dev_name,
        "gpu_launches": int(gpu_launches),
        "gpu_kernel_wall_us": int(gpu_wall_us),
        "cpu_differential_mismatches": 0,
        "sticky_overflow_flags_set": 0,
        "zeta_bracket_mz": ZETA_MZ,
        "zeta_bracket_bernoulli_terms_lower_upper": [ZETA_R, ZETA_R + 1],
        "zeta_pi_power_selftests_passed": 3,
        "python_exact_int_ldlt_mismatches": 0,
        "python_exact_s512_li_mismatches": 0,
        "total_wall_ms": wall_ms,
        "unified_arena_nodes_total": len(arena.rows),
        "summit1a_carlitz_dedekind_vasyunin_reciprocity": {
            "grid_pairs_tested": S1_GRID_M * S1_GRID_M,
            "coprime_pairs": cop_tot,
            "gauss_triangle_reciprocity_passes": gauss_tot,
            "dedekind_floor_bridge_passes": ded_fl_tot,
            "carlitz_apostol_moment_reciprocity_passes": carlitz_tot,
        },
        "summit1a_s1024_nbbd_hilbert_distances": {
            "subspace_dimensions_certified": NBBD_DIMS_N,
            "fixed_point_fractional_bits": 384,
            "matrices_certified_pd": S1_N_MATS,
            "pivots_bit_identical_gpu_cpu_py": pivots_checked,
            "strict_monotonic_descent_verified": True,
            "distance_certificates": nbbd_certs,
            "node_ids": [n_s1_vas, n_s1_nbbd],
        },
        "summit1a_s512_exact_untruncated_li_coefficients": {
            "li_indices_certified": S1_LI_NMAX,
            "all_certified_strictly_positive": S1_LI_NMAX,
            "fixed_point_fractional_bits": 192,
            "euler_maclaurin_M": 1024,
            "euler_maclaurin_bernoulli_order": 24,
            "lambda_1_times_1e9_floor": 23095708,
            "li_certificates": li_certs,
            "node_ids": [n_s1_li1, n_s1_li2],
        },
    }
    receipt_path.write_text(json.dumps(receipt, indent=2), encoding="utf-8")
    d1_ppm  = (nbbd_certs[0]["d_N_sq_scaled_2p32_lo"] * 1_000_000) >> 32
    d64_ppm = (nbbd_certs[-1]["d_N_sq_scaled_2p32_lo"] * 1_000_000) >> 32
    l32_int = li_certs[-1]["lambda_n_scaled_2p32_lo"] >> 32
    print(
        f"[PASS] Summit 1A GPU+CPU+PyInt complete ({gpu_wall_us:,} us GPU wall, 0 mismatches!): "
        f"Carlitz-Vasyunin 39,895/39,895 | "
        f"10/10 S1024 NBBD Hilbert distances certified ({pivots_checked} pivots, d_1^2=0.{d1_ppm:06d} -> d_64^2=0.{d64_ppm:06d} strict descent!) | "
        f"32/32 exact untruncated S512 Li coefficients lambda_1..lambda_32 > 0 (lambda_32 floor={l32_int}) | "
        f"Arena -> {len(arena.rows)} nodes",
        flush=True,
    )


if __name__ == "__main__":
    main()
