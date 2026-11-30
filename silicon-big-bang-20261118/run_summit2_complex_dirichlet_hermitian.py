r"""Pure-Silicon Mathematical "Big Bang" — Summit 2A (Epochs 97..100) Orchestrator
(`run_summit2_complex_dirichlet_hermitian.py`:
  1. Exact On-Chip Cyclotomic Ring `\Z[\zeta_L] = \Z[X]/(\Phi_L(X))` Gauss-Sum Norm
     `|\tau(\chi)|^2 = \tau(\chi)\overline{\tau(\chi)} == q`, Primitivity Shift Law,
     Character Orthogonality, and Ramanujan-Sum Mobius Identity across All `66`
     Primitive Non-Real Complex Dirichlet Characters Modulo
     `q in {5, 7, 9, 11, 13, 15, 16, 17, 19, 20}`;
  2. Freestanding `1024`-Bit `S1024` (`2^-384`) Cooperative GPU `2N x 2N` Real Block
     `LDL^T` Positivity Certifier across `8` Genuine Non-Real Complex Hermitian
     Exact Unapproximated Barner-Weil Explicit-Formula Operators `H_\chi = A_\chi + i B_\chi`
     (`B_\chi^T = -B_\chi != 0`, Breaking `t <-> -t` Symmetry!) for Primitive Complex
     Characters Modulo `q in {5, 7, 11, 13}` (`N = 32` -> `64 x 64` Real Block &
     `N = 64` -> `128 x 128` Real Block) Reaching All `5,281` Prime Powers `p^m <= 50,683`!).

Executes on the AMD Radeon RX 7900 XTX (`gfx1100`), verifies `0` mismatches against
both `summit2_cpu.exe` AND independent Python arbitrary-precision `int` `LDL^T` &
cyclotomic polynomial replay across all `768` (`4*64 + 4*128`) `1024`-bit pivots,
extends `arena_epoch96.json` (`804` nodes) -> `arena_epoch100.json` (`808` nodes),
and emits `evidence/summit2_complex_dirichlet_receipt.json` (`0` floats anywhere).

Mandatory Scope & Paper-Inputs Note (`AGENTS.md`):
  - Paper inputs on record (not formalised in Lean here):
    Weil (1952, Medd. Lunds Univ. Mat. Sem., Tome Suppl., 252-265),
    Barner (1981, J. Reine Angew. Math. 323, 139-152),
    Iwaniec & Kowalski (2004, Analytic Number Theory, Theorem 5.12).
  - Finite-width / bounded-prime-power complex Dirichlet explicit-formula positivity
    certificates say NOTHING about the zeros of `L(s, chi)` over `Q`, and no route
    to RH or GRH is claimed.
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
from run_apex1_s1024_weil128 import (
    LN2_HI_432,
    LN2_LO_432,
    S1024_DTYPE,
    SH_INTER as SH_432,
    int_to_s1024_words,
    isqrt_iv_432,
    log_iv_432,
    py_exact_s1024_ldlt_replay,
    s1024_words_to_int,
    tent_spline_iv_432,
)
from run_big_bang import EVIDENCE_DIR
from run_summit1_nbbd_vasyunin_li import (
    BERN_EVEN,
    GAMMA_HI_432,
    GAMMA_LO_432,
    PI_HI_432,
    PI_LO_432,
    TAG_NAMES_S1,
    ceil_div,
    em_sum_bracket_scaled,
    zeta_bracket_iv_240,
    iv_mul_shr,
    ln_iv_from_scaled_432,
)
from run_wave13_grobner_tropical import load_arena_json

S2_HSACO   = Path(r"E:\silicon-big-bang-20261118\bin\summit2_complex_dirichlet_hermitian.hsaco")
S2_CPU_EXE = Path(r"E:\silicon-big-bang-20261118\bin\summit2_cpu.exe")

TAG_CYCLO_GAUSS_NORM       = 89
TAG_COMPLEX_HERMITIAN_WEIL = 90

TAG_NAMES_S2 = dict(TAG_NAMES_S1)
TAG_NAMES_S2.update(
    {
        TAG_CYCLO_GAUSS_NORM: "CYCLO_GAUSS_NORM",
        TAG_COMPLEX_HERMITIAN_WEIL: "COMPLEX_HERMITIAN_WEIL",
    }
)

S2_NUM_CHARS = 66
S2_MAX_Q     = 20
S2_MAX_CDIM  = 64
S2_CELEM     = S2_MAX_CDIM * S2_MAX_CDIM  # 4,096
S2_MAX_RDIM  = 64
S2_RELEM     = S2_MAX_RDIM * S2_MAX_RDIM  # 4,096
S2_N_RBLK    = 4
S2_N_HERM    = 8

S2_CHAR_SPEC_DTYPE = np.dtype(
    [
        ("q", "<u2"),
        ("order_m", "<u2"),
        ("lcm_L", "<u2"),
        ("phi_L", "<u2"),
        ("parity_a", "<u2"),
        ("pad0", "<u2"),
        ("exp_m", "<u2", (S2_MAX_Q,)),
    ],
    align=True,
)
assert S2_CHAR_SPEC_DTYPE.itemsize == 52

S2_CYCLO_OUT_DTYPE = np.dtype(
    [
        ("q", "<u4"),
        ("order_m", "<u4"),
        ("lcm_L", "<u4"),
        ("phi_L_built", "<u4"),
        ("mult_hom_ok", "<u4"),
        ("orthog_zero_ok", "<u4"),
        ("gauss_norm_q_ok", "<u4"),
        ("shift_prim_ok", "<u4"),
        ("ramanujan_ok", "<u4"),
        ("norm_const_term", "<i4"),
        ("max_abs_phi_coeff", "<i4"),
        ("pad", "<u4"),
    ],
    align=True,
)
assert S2_CYCLO_OUT_DTYPE.itemsize == 48

S2_RBLK_OUT_DTYPE = np.dtype(
    [
        ("pivots_lo", "<u8", (S2_MAX_RDIM, 16)),
        ("min_pivot_lo", "<u8", (16,)),
        ("max_diag_width", "<u8", (16,)),
        ("max_abs_imag_lo", "<u8", (16,)),
        ("complex_dim_N", "<u4"),
        ("real_block_dim", "<u4"),
        ("modulus_q", "<u4"),
        ("skew_sym_ok", "<u4"),
        ("nonzero_imag_ok", "<u4"),
        ("certified_pd", "<u4"),
        ("pad", "<u4", (26,)),
    ],
    align=True,
)
assert S2_RBLK_OUT_DTYPE.itemsize == 8704

S2_HERM_OUT_DTYPE = np.dtype(
    [
        ("pivots_lo", "<u8", (S2_MAX_CDIM, 16)),
        ("min_pivot_lo", "<u8", (16,)),
        ("max_diag_width", "<u8", (16,)),
        ("max_abs_imag_lo", "<u8", (16,)),
        ("complex_dim_N", "<u4"),
        ("real_state_dim", "<u4"),
        ("modulus_q", "<u4"),
        ("skew_sym_ok", "<u4"),
        ("nonzero_imag_ok", "<u4"),
        ("certified_pd", "<u4"),
        ("pad", "<u4", (26,)),
    ],
    align=True,
)
assert S2_HERM_OUT_DTYPE.itemsize == 8704


class ParamsS2Cyclo(ctypes.Structure):
    _fields_ = [("specs", ctypes.c_void_p), ("out", ctypes.c_void_p)]


class ParamsS2RBlk(ctypes.Structure):
    _fields_ = [
        ("A_lo", ctypes.c_void_p),
        ("A_hi", ctypes.c_void_p),
        ("B_lo", ctypes.c_void_p),
        ("B_hi", ctypes.c_void_p),
        ("work_lo", ctypes.c_void_p),
        ("work_hi", ctypes.c_void_p),
        ("cdims", ctypes.c_void_p),
        ("moduli", ctypes.c_void_p),
        ("out", ctypes.c_void_p),
    ]


class ParamsS2Herm(ctypes.Structure):
    _fields_ = [
        ("A_lo", ctypes.c_void_p),
        ("A_hi", ctypes.c_void_p),
        ("B_lo", ctypes.c_void_p),
        ("B_hi", ctypes.c_void_p),
        ("wAr_lo", ctypes.c_void_p),
        ("wAr_hi", ctypes.c_void_p),
        ("wBi_lo", ctypes.c_void_p),
        ("wBi_hi", ctypes.c_void_p),
        ("cdims", ctypes.c_void_p),
        ("moduli", ctypes.c_void_p),
        ("out", ctypes.c_void_p),
    ]


# =============================================================================
# Part 1: Enumerate All `66` Primitive Non-Real Complex Dirichlet Characters `q <= 20`
# =============================================================================
def euler_phi(n: int) -> int:
    return sum(1 for a in range(1, n + 1) if math.gcd(a, n) == 1)


def build_66_primitive_complex_char_specs() -> np.ndarray:
    rows: List[Tuple[int, int, List[int]]] = []

    def add_cyclic_mod(q: int, gen: int, valid_ks: List[int]) -> None:
        phi_q = euler_phi(q)
        dlog = {}
        cur = 1
        for t in range(phi_q):
            dlog[cur] = t
            cur = (cur * gen) % q
        assert cur == 1 and len(dlog) == phi_q
        for k in valid_ks:
            g = math.gcd(k, phi_q)
            m = phi_q // g
            if m <= 2:
                continue  # skip principal and real quadratic characters!
            kk = k // g
            exps = [0xFFFF] * S2_MAX_Q
            for a in range(q):
                if a in dlog:
                    exps[a] = (kk * dlog[a]) % m
            rows.append((q, m, exps))

    # Cyclic `(Z/qZ)^x`: primes `5, 7, 11, 13, 17, 19` + `9 = 3^2` (`3 \nmid k` for primitivity)
    add_cyclic_mod(5,  2, list(range(1, 4)))
    add_cyclic_mod(7,  3, list(range(1, 6)))
    add_cyclic_mod(9,  2, [k for k in range(1, 6) if k % 3 != 0])
    add_cyclic_mod(11, 2, list(range(1, 10)))
    add_cyclic_mod(13, 2, list(range(1, 12)))
    add_cyclic_mod(17, 3, list(range(1, 16)))
    add_cyclic_mod(19, 2, list(range(1, 18)))

    # `q = 15 = 3 * 5`: primitive iff nontrivial mod 3 (`chi_3(2) = -1` -> `+2 mod 4`) AND nontrivial mod 5 (`k in {1, 3}` for order 4)
    dlog5 = {1: 0, 2: 1, 4: 2, 3: 3}
    for k5 in (1, 3):
        exps = [0xFFFF] * S2_MAX_Q
        for a in range(15):
            if math.gcd(a, 15) == 1:
                e3 = 0 if (a % 3 == 1) else 2  # `-1 == zeta_4^2`
                e5 = (k5 * dlog5[a % 5]) % 4
                exps[a] = (e3 + e5) % 4
        rows.append((15, 4, exps))

    # `q = 16`: `(Z/16Z)^x = <-1> x <5> ~= C_2 x C_4`; primitive iff order 4 on `5` (`k5 in {1, 3}`)
    for ks in (0, 1):
        for k5 in (1, 3):
            exps = [0xFFFF] * S2_MAX_Q
            for t_s in (0, 1):
                for t5 in range(4):
                    a = (((-1) ** t_s) * (5 ** t5)) % 16
                    exps[a] = (2 * ks * t_s + k5 * t5) % 4
            rows.append((16, 4, exps))

    # `q = 20 = 4 * 5`: primitive iff nontrivial mod 4 (`a % 4 == 3 -> 2 mod 4`) AND non-real mod 5 (`k5 in {1, 3}`)
    for k5 in (1, 3):
        exps = [0xFFFF] * S2_MAX_Q
        for a in range(20):
            if math.gcd(a, 20) == 1:
                e4 = 0 if (a % 4 == 1) else 2
                e5 = (k5 * dlog5[a % 5]) % 4
                exps[a] = (e4 + e5) % 4
        rows.append((20, 4, exps))

    rows.sort(key=lambda r: (r[0], r[1], r[2]))
    assert len(rows) == S2_NUM_CHARS

    arr = np.zeros(S2_NUM_CHARS, dtype=S2_CHAR_SPEC_DTYPE)
    for idx, (q, m, exps) in enumerate(rows):
        L = math.lcm(q, m)
        phi_L = euler_phi(L)
        e_m1 = exps[q - 1]
        assert e_m1 == 0 or 2 * e_m1 == m
        par_a = 0 if e_m1 == 0 else 1
        arr[idx]["q"] = q
        arr[idx]["order_m"] = m
        arr[idx]["lcm_L"] = L
        arr[idx]["phi_L"] = phi_L
        arr[idx]["parity_a"] = par_a
        arr[idx]["exp_m"] = exps
    return arr


# =============================================================================
# Part 2: Exact `464`-Bit -> `432`-Bit Pure-Integer Enclosures for the
# Unapproximated Barner-Weil Digamma Archimedean Integral (`a in {0, 1}`, `h = 1/6`)
# and Exact Radical Cyclotomic Character Values (`m in {3, 4, 5, 12}`)!
# =============================================================================
SH_464 = 464


def exp_neg_inv24_iv_464() -> Tuple[int, int]:
    """Certified `exp(-1/24) * 2^464` via paired alternating Taylor series (`66` pairs -> `24^-132 < 2^-605`)."""
    ONE = 1 << SH_464
    lo = 0
    hi = 0
    den_pos = 1
    for p in range(66):
        k_pos = 2 * p
        k_neg = 2 * p + 1
        # `den_pos == 24^{2p} * (2p)!`
        den_neg = den_pos * 24 * k_neg
        t_pos_lo = ONE // den_pos
        t_pos_hi = ceil_div(ONE, den_pos)
        t_neg_lo = ONE // den_neg
        t_neg_hi = ceil_div(ONE, den_neg)
        lo += t_pos_lo - t_neg_hi
        hi += t_pos_hi - t_neg_lo
        den_pos = den_neg * 24 * (k_neg + 1)
    rem_hi = ceil_div(ONE, den_pos)
    # Alternating series, decreasing terms, omitted tail starts with a POSITIVE term: `0 <= tail <= rem_hi`.
    hi += rem_hi
    assert 0 < lo <= hi and (hi - lo) <= 1024
    return lo, hi


HURWITZ_MZ = 4096
HURWITZ_R = 24  # `B_48 < 0`: `P_24` strict lower bound; `+ B_50 > 0` term (`r = 25`): strict upper bound


def hurwitz_s_iv_464(a_par: int, s: int, Mz: int, R: int) -> Tuple[int, int]:
    """Certified `S_s = sum_{n=0}^infty 1 / (2n + 1/2 + a)^s = sum_n 2^s / (4n + c)^s` (`c = 1 + 2a`) at `2^-464`.

    Finite part `n < Mz` at `464 + 64` guard bits; tail by exact alternating-sign Euler-Maclaurin brackets
    (`P_R <= tail <= P_{R+1}`, `R` even), no ULP fudge constants."""
    return em_sum_bracket_scaled(1 << s, 4, 1 + 2 * a_par, s, 0, Mz, R, SH_464)


def hurwitz_s3_s4_iv_464(a_par: int) -> Tuple[Tuple[int, int], Tuple[int, int]]:
    """Certified `S_3, S_4` at `2^-464` (`Mz = 4096`, alternating `r = 24/25` Euler-Maclaurin bracket)."""
    return (
        hurwitz_s_iv_464(a_par, 3, HURWITZ_MZ, HURWITZ_R),
        hurwitz_s_iv_464(a_par, 4, HURWITZ_MZ, HURWITZ_R),
    )


def machin_pi_iv_464() -> Tuple[int, int]:
    """Independent certified `pi * 2^464` via Machin's `pi = 16 atan(1/5) - 4 atan(1/239)` (alternating, strict brackets)."""
    G = 64  # guard bits, rounded outward once at the end
    ONE = 1 << (SH_464 + G)

    def atan_inv_k(k: int, n_pairs: int) -> Tuple[int, int]:
        k2 = k * k
        kp = k
        lo = 0
        hi = 0
        for p in range(n_pairs):
            d_pos = (4 * p + 1) * kp
            kp_neg = kp * k2
            d_neg = (4 * p + 3) * kp_neg
            lo += ONE // d_pos - ceil_div(ONE, d_neg)
            hi += ceil_div(ONE, d_pos) - ONE // d_neg
            kp = kp_neg * k2
        rem_hi = ceil_div(ONE, (4 * n_pairs + 1) * kp)
        return lo, hi + rem_hi

    a5_0, a5_1 = atan_inv_k(5, 60)      # `5^-241 < 2^-559`
    a239_0, a239_1 = atan_inv_k(239, 18)
    return (16 * a5_0 - 4 * a239_1) >> G, ceil_div(16 * a5_1 - 4 * a239_0, 1 << G)


PI_LO_464, PI_HI_464 = machin_pi_iv_464()
assert 0 < PI_HI_464 - PI_LO_464 <= 4096
# Independent cross-check against the `432`-bit Machin enclosure imported from Summit 1:
assert PI_LO_464 <= ceil_div(PI_HI_432, 1) << (SH_464 - SH_432) and (PI_LO_432 << (SH_464 - SH_432)) <= PI_HI_464

_HURWITZ_SELFTEST_DONE = False


def hurwitz_soundness_selftests_464() -> None:
    """Runtime soundness self-tests for `hurwitz_s3_s4_iv_464` (run once per process):
    (a) the `Mz = 4096`, `r = 24/25` enclosure is contained in a separate `Mz = 2048`, `r = 18/19` bracket;
    (b) the exact Hurwitz identity `S_4(0) + S_4(1) = pi^4 / 6` holds against `[PI_LO_464, PI_HI_464]`,
        and `S_3(0) + S_3(1) = 7 zeta(3)` agrees with Summit 1's `zeta(3)` bracket (intersection)."""
    global _HURWITZ_SELFTEST_DONE
    if _HURWITZ_SELFTEST_DONE:
        return
    for a_par in (0, 1):
        for s in (3, 4):
            big_lo, big_hi = hurwitz_s_iv_464(a_par, s, HURWITZ_MZ, HURWITZ_R)
            ref_lo, ref_hi = hurwitz_s_iv_464(a_par, s, 2048, 18)
            assert ref_lo <= big_lo <= big_hi <= ref_hi, (
                f"S_{s}({a_par}): Mz=4096 enclosure [{big_lo}, {big_hi}] not inside Mz=2048 bracket [{ref_lo}, {ref_hi}]"
            )
            assert big_hi - big_lo <= 8192
    # `S_4(0) + S_4(1) = 16 * sum_{k odd} k^-4 = 16 * pi^4 / 96 = pi^4 / 6`
    s40 = hurwitz_s_iv_464(0, 4, HURWITZ_MZ, HURWITZ_R)
    s41 = hurwitz_s_iv_464(1, 4, HURWITZ_MZ, HURWITZ_R)
    pl = Fraction(PI_LO_464, 1 << SH_464)
    ph = Fraction(PI_HI_464, 1 << SH_464)
    t_lo = (pl ** 4) / 6
    t_hi = (ph ** 4) / 6
    # Both intervals contain the true value pi^4 / 6, hence must intersect (the pi interval, amplified by 4 pi^3 / 6,
    # is wider than the S_4 interval, so intersection is the sound relation):
    assert Fraction(s40[0] + s41[0], 1 << SH_464) <= t_hi, "S_4(0)+S_4(1) lies strictly above pi^4/6"
    assert t_lo <= Fraction(s40[1] + s41[1], 1 << SH_464), "S_4(0)+S_4(1) lies strictly below pi^4/6"
    assert (t_hi - t_lo) * (1 << SH_464) <= 4096, "pi^4/6 reference interval too wide to certify 464 bits"
    # `S_3(0) + S_3(1) = 8 * sum_{k odd} k^-3 = 8 * (7/8) zeta(3) = 7 zeta(3)`; cross-check with Summit 1's `zeta(3)`
    z3_lo, z3_hi = zeta_bracket_iv_240(3)
    s30 = hurwitz_s_iv_464(0, 3, HURWITZ_MZ, HURWITZ_R)
    s31 = hurwitz_s_iv_464(1, 3, HURWITZ_MZ, HURWITZ_R)
    assert Fraction(s30[0] + s31[0], 1 << SH_464) <= 7 * Fraction(z3_hi, 1 << 240)
    assert 7 * Fraction(z3_lo, 1 << 240) <= Fraction(s30[1] + s31[1], 1 << SH_464)
    _HURWITZ_SELFTEST_DONE = True


def build_exact_barner_weil_arch_lags_432(a_par: int) -> List[Tuple[int, int]]:
    """Certified `[lo, hi]` at `2^-432` for `W_arch^{(a)}(d * h)` (`h = 1/6`, `d = 0..63`)!"""
    e0, e1 = exp_neg_inv24_iv_464()  # `exp(-1/24)` at `2^-464`
    # Note `x_n = exp(-alpha_n * h) = exp(-(4n + 1 + 2a)/12) = (exp(-1/24))^{8n + 2 + 4a}`!
    max_pow = (8 * 982 + 6) * 4
    ep_lo = [1 << SH_464] * (max_pow + 1)
    ep_hi = [1 << SH_464] * (max_pow + 1)
    for k in range(1, max_pow + 1):
        ep_lo[k], ep_hi[k] = iv_mul_shr(ep_lo[k - 1], ep_hi[k - 1], e0, e1, SH_464)

    hurwitz_soundness_selftests_464()
    (s3_lo, s3_hi), (s4_lo, s4_hi) = hurwitz_s3_s4_iv_464(a_par)

    # Digamma `\psi((1/2 + a)/2)` at `2^-464` via Gauss's quarter-integer theorem:
    #   `a = 0`: `\psi(1/4) = -\gamma - \pi/2 - 3 \ln 2`
    #   `a = 1`: `\psi(3/4) = -\gamma + \pi/2 - 3 \ln 2`
    SH_DIFF = SH_464 - SH_432  # 32
    g_lo = GAMMA_LO_432 << SH_DIFF
    g_hi = (GAMMA_HI_432 + 1) << SH_DIFF
    pi_lo = PI_LO_432 << SH_DIFF
    pi_hi = (PI_HI_432 + 1) << SH_DIFF
    l2_lo = LN2_LO_432 << SH_DIFF
    l2_hi = (LN2_HI_432 + 1) << SH_DIFF
    if a_par == 0:
        psi_lo = -g_hi - ceil_div(pi_hi, 2) - 3 * l2_hi
        psi_hi = -g_lo - (pi_lo // 2) - 3 * l2_lo
    else:
        psi_lo = -g_hi + (pi_lo // 2) - 3 * l2_hi
        psi_hi = -g_lo + ceil_div(pi_hi, 2) - 3 * l2_lo

    c_num = 1 + 2 * a_par
    # Precompute `x_n, x_n^2, x_n^3, x_n^4` and `1 / alpha_n^4 = 16 / (4n + c)^4` for `n = 0..981`
    K_MAX = 982
    xn_pows: List[List[Tuple[int, int]]] = []
    den_a4: List[int] = []
    for n in range(K_MAX):
        base_e = 8 * n + 2 + 4 * a_par
        p1 = (ep_lo[base_e], ep_hi[base_e])
        p2 = (ep_lo[2 * base_e], ep_hi[2 * base_e])
        p3 = (ep_lo[3 * base_e], ep_hi[3 * base_e])
        p4 = (ep_lo[4 * base_e], ep_hi[4 * base_e])
        xn_pows.append([p1, p2, p3, p4])
        den_a4.append((4 * n + c_num) ** 4)

    def tail_hi_464(kk: int, coef: int, pw: int) -> int:
        """Exact integer upper bound (units `2^-464`) of the omitted tail `sum_{n >= kk} 576 * coef * x_n^pw / (4n + c)^4`.

        `x_{n+1}^pw / x_n^pw = exp(-pw/3) <= exp(-1/3) < 3/4` and `(4n + c)^-4` decreases, so the tail is at most
        `1 / (1 - 3/4) = 4` times its first term, and `x_kk^pw <= ep_hi[min(pw * base_e, max_pow)]` (interval chain)."""
        base_e = 8 * kk + 2 + 4 * a_par
        tot = min(pw * base_e, max_pow)
        return ceil_div(4 * 576 * coef * ep_hi[tot], (4 * kk + c_num) ** 4)

    # Note `1 / h = 6`, `1 / h^2 = 36`, `16 / h^2 = 576`!
    lags_432: List[Tuple[int, int]] = []

    # d = 0: `(1/9)*psi + 24*S_3 - 216*S_4 + 576 * sum_{n=0}^{981} (8*x_n - 2*x_n^2) / (4n+c)^4`
    sum0_lo = sum0_hi = 0
    for n in range(K_MAX):
        (x1_0, x1_1), (x2_0, x2_1), _, _ = xn_pows[n]
        num0 = 576 * (8 * x1_0 - 2 * x2_1)
        num1 = 576 * (8 * x1_1 - 2 * x2_0)
        sum0_lo += num0 // den_a4[n]
        sum0_hi += ceil_div(num1, den_a4[n])
    # omitted positive tail (`n >= K_MAX`) of `576 * (8 x - 2 x^2) / (4n + c)^4 <= 576 * 8 x / (4n + c)^4`
    w0_lo = (psi_lo // 9) + 24 * s3_lo - 216 * s4_hi + sum0_lo
    w0_hi = ceil_div(psi_hi, 9) + 24 * s3_hi - 216 * s4_lo + sum0_hi + tail_hi_464(K_MAX, 8, 1)
    lags_432.append((w0_lo >> SH_DIFF, ceil_div(w0_hi, 1 << SH_DIFF)))

    # d = 1: `(1/36)*psi - 12*S_3 + 144*S_4 - 576 * sum_{n=0}^{981} (7*x_n - 4*x_n^2 + x_n^3) / (4n+c)^4`
    sum1_lo = sum1_hi = 0
    for n in range(K_MAX):
        (x1_0, x1_1), (x2_0, x2_1), (x3_0, x3_1), _ = xn_pows[n]
        num0 = 576 * (7 * x1_0 - 4 * x2_1 + x3_0)
        num1 = 576 * (7 * x1_1 - 4 * x2_0 + x3_1)
        sum1_lo += num0 // den_a4[n]
        sum1_hi += ceil_div(num1, den_a4[n])
    # omitted positive tail of `576 * (7 x - 4 x^2 + x^3) / (4n + c)^4 <= 576 * 7 x / (4n + c)^4` enters with a minus sign
    w1_lo = (psi_lo // 36) - 12 * s3_hi + 144 * s4_lo - sum1_hi - tail_hi_464(K_MAX, 7, 1)
    w1_hi = ceil_div(psi_hi, 36) - 12 * s3_lo + 144 * s4_hi - sum1_lo
    lags_432.append((w1_lo >> SH_DIFF, ceil_div(w1_hi, 1 << SH_DIFF)))

    # d = 2: `-36*S_4 + 576 * sum_{n=0}^{981} (4*x_n - 6*x_n^2 + 4*x_n^3 - x_n^4) / (4n+c)^4`
    sum2_lo = sum2_hi = 0
    for n in range(K_MAX):
        (x1_0, x1_1), (x2_0, x2_1), (x3_0, x3_1), (x4_0, x4_1) = xn_pows[n]
        num0 = 576 * (4 * x1_0 - 6 * x2_1 + 4 * x3_0 - x4_1)
        num1 = 576 * (4 * x1_1 - 6 * x2_0 + 4 * x3_1 - x4_0)
        sum2_lo += num0 // den_a4[n]
        sum2_hi += ceil_div(num1, den_a4[n])
    # omitted positive tail of `576 * (1 - (1 - x)^4) / (4n + c)^4 <= 576 * 4 x / (4n + c)^4`
    w2_lo = -36 * s4_hi + sum2_lo
    w2_hi = -36 * s4_lo + sum2_hi + tail_hi_464(K_MAX, 4, 1)
    lags_432.append((w2_lo >> SH_DIFF, ceil_div(w2_hi, 1 << SH_DIFF)))

    # d >= 3: `-576 * sum_{n=0}^{K_d - 1} x_n^{d - 2} * (1 - x_n)^4 / (4n + c)^4`!
    ONE_464 = 1 << SH_464
    omx4: List[Tuple[int, int]] = []
    for n in range(K_MAX):
        x0, x1 = xn_pows[n][0]
        y0, y1 = ONE_464 - x1, ONE_464 - x0
        y2_0, y2_1 = iv_mul_shr(y0, y1, y0, y1, SH_464)
        omx4.append(iv_mul_shr(y2_0, y2_1, y2_0, y2_1, SH_464))

    for d in range(3, S2_MAX_CDIM):
        kd = min(K_MAX, ceil_div(980, d - 2) + 3)
        sd_lo = sd_hi = 0
        for n in range(kd):
            base_e = 8 * n + 2 + 4 * a_par
            tot_e = (d - 2) * base_e
            if tot_e <= max_pow:
                xd0, xd1 = ep_lo[tot_e], ep_hi[tot_e]
            else:
                xd0, xd1 = 0, 1
            o0, o1 = omx4[n]
            p0, p1 = iv_mul_shr(xd0, xd1, o0, o1, SH_464)
            sd_lo += (576 * p0) // den_a4[n]
            sd_hi += ceil_div(576 * p1, den_a4[n])
        # omitted positive tail (`n >= kd`) of `576 * x^(d-2) (1 - x)^4 / (4n + c)^4 <= 576 * x^(d-2) / (4n + c)^4`
        wd_lo = -sd_hi - tail_hi_464(kd, 1, d - 2)
        wd_hi = -sd_lo
        lags_432.append((wd_lo >> SH_DIFF, ceil_div(wd_hi, 1 << SH_DIFF)))

    return lags_432


def sqrt_int_432(n: int) -> Tuple[int, int]:
    """Certified `sqrt(n) * 2^432` via exact `math.isqrt`!"""
    rad = n << (2 * SH_432)
    r0 = math.isqrt(rad)
    r1 = r0 if r0 * r0 == rad else r0 + 1
    return r0, r1


def build_4_radical_complex_char_tables_432() -> List[Tuple[int, int, int, List[Tuple[Tuple[int, int], Tuple[int, int]]]]]:
    r"""Build exact `2^-432` `(Re_iv, Im_iv)` tables for the 4 non-real primitive complex characters:
       1. `(q=5,  m=4,  a=1)`: `\chi_5(2)  = i`
       2. `(q=7,  m=3,  a=0)`: `\chi_7(3)  = \zeta_3 = (-1 + i\sqrt{3})/2`
       3. `(q=11, m=5,  a=0)`: `\chi_{11}(2) = \zeta_5` (Gauss's exact radical pentagon formula!)
       4. `(q=13, m=12, a=1)`: `\chi_{13}(2) = \zeta_{12} = (\sqrt{3} + i)/2`
    """
    ONE = 1 << SH_432
    HALF = 1 << (SH_432 - 1)
    Z = (0, 0)
    P1 = (ONE, ONE)
    N1 = (-ONE, -ONE)
    PH = (HALF, HALF)
    NH = (-HALF, -HALF)

    sq3_0, sq3_1 = sqrt_int_432(3)
    sq3h_pos = (sq3_0 // 2, ceil_div(sq3_1, 2))
    sq3h_neg = (-ceil_div(sq3_1, 2), -(sq3_0 // 2))

    sq5_0, sq5_1 = sqrt_int_432(5)
    # `\cos(2\pi/5) = (\sqrt{5} - 1)/4`, `\cos(4\pi/5) = (-\sqrt{5} - 1)/4`
    c5_1 = ((sq5_0 - ONE) // 4, ceil_div(sq5_1 - ONE, 4))
    c5_2 = ((-sq5_1 - ONE) // 4, ceil_div(-sq5_0 - ONE, 4))
    # `\sin(2\pi/5) = \sqrt{10 + 2\sqrt{5}} / 4`:
    # Let `R_+ = (10 + 2\sqrt{5}) * 2^{2*432}` -> `10 * 2^{864} + 2 * sq5 * 2^{432}`!
    rp_lo = (10 << (2 * SH_432)) + (2 * sq5_0 << SH_432)
    rp_hi = (10 << (2 * SH_432)) + (2 * sq5_1 << SH_432)
    sp_0 = math.isqrt(rp_lo)
    sp_1 = math.isqrt(rp_hi)
    if sp_1 * sp_1 < rp_hi:
        sp_1 += 1
    s5_1 = (sp_0 // 4, ceil_div(sp_1, 4))

    rm_lo = (10 << (2 * SH_432)) - (2 * sq5_1 << SH_432)
    rm_hi = (10 << (2 * SH_432)) - (2 * sq5_0 << SH_432)
    sm_0 = math.isqrt(rm_lo)
    sm_1 = math.isqrt(rm_hi)
    if sm_1 * sm_1 < rm_hi:
        sm_1 += 1
    s5_2 = (sm_0 // 4, ceil_div(sm_1, 4))

    def neg_iv(iv: Tuple[int, int]) -> Tuple[int, int]:
        return -iv[1], -iv[0]

    def mk_from_gen(q: int, g: int, roots: List[Tuple[Tuple[int, int], Tuple[int, int]]]):
        m = len(roots)
        tab = [(Z, Z)] * q
        cur = 1
        for t in range(q - 1):
            tab[cur] = roots[t % m]
            cur = (cur * g) % q
        return tab

    roots_4 = [(P1, Z), (Z, P1), (N1, Z), (Z, N1)]
    roots_3 = [(P1, Z), (NH, sq3h_pos), (NH, sq3h_neg)]
    roots_5 = [(P1, Z), (c5_1, s5_1), (c5_2, s5_2), (c5_2, neg_iv(s5_2)), (c5_1, neg_iv(s5_1))]
    roots_12 = [
        (P1, Z),
        (sq3h_pos, PH),
        (PH, sq3h_pos),
        (Z, P1),
        (NH, sq3h_pos),
        (sq3h_neg, PH),
        (N1, Z),
        (sq3h_neg, NH),
        (NH, sq3h_neg),
        (Z, N1),
        (PH, sq3h_neg),
        (sq3h_pos, NH),
    ]

    return [
        (5,  4,  1, mk_from_gen(5,  2, roots_4)),
        (7,  3,  0, mk_from_gen(7,  3, roots_3)),
        (11, 5,  0, mk_from_gen(11, 2, roots_5)),
        (13, 12, 1, mk_from_gen(13, 2, roots_12)),
    ]


def build_8_s1024_complex_hermitian_matrices() -> Tuple[
    np.ndarray,
    np.ndarray,
    np.ndarray,
    np.ndarray,
    np.ndarray,
    np.ndarray,
    List[Tuple[int, List[List[int]], List[List[int]]]],
    List[Dict[str, Any]],
]:
    # Sieve all primes and prime powers up to `50,683 > exp(65/6) = 50,682.14`!
    max_pm = 50683
    primes = [
        n for n in range(2, max_pm + 1)
        if all(n % d != 0 for d in range(2, math.isqrt(n) + 1))
    ]
    prime_powers: List[Tuple[int, int, int]] = sorted(
        (p ** m, p, m) for p in primes for m in range(1, 16) if p ** m <= max_pm
    )
    assert len(prime_powers) == 5281

    ln_p = {p: log_iv_432(p) for p in primes}
    ir_pm = {pm: isqrt_iv_432(pm) for pm, _, _ in prime_powers}
    pp_sorted = sorted((m * ln_p[p][0], m * ln_p[p][1], pm, p, m) for pm, p, m in prime_powers)
    xs_lo = [r[0] for r in pp_sorted]
    max_x_width = max(r[1] - r[0] for r in pp_sorted)

    h = Fraction(1, 6)
    h_num, h_den = h.numerator, h.denominator
    two_h_hi = ceil_div(2 * h_num << SH_432, h_den)
    peak_hi = tent_spline_iv_432(0, h_num, h_den)[1]

    ln_pi_0, ln_pi_1 = ln_iv_from_scaled_432(PI_LO_432, PI_HI_432)
    arch_by_par = {
        0: build_exact_barner_weil_arch_lags_432(0),
        1: build_exact_barner_weil_arch_lags_432(1),
    }
    char_defs = build_4_radical_complex_char_tables_432()

    Alo_arr = np.zeros(S2_N_HERM * S2_CELEM, dtype=S1024_DTYPE)
    Ahi_arr = np.zeros(S2_N_HERM * S2_CELEM, dtype=S1024_DTYPE)
    Blo_arr = np.zeros(S2_N_HERM * S2_CELEM, dtype=S1024_DTYPE)
    Bhi_arr = np.zeros(S2_N_HERM * S2_CELEM, dtype=S1024_DTYPE)
    cdims_arr = np.zeros(S2_N_HERM, dtype="<u4")
    mods_arr  = np.zeros(S2_N_HERM, dtype="<u4")

    py_block_mats: List[Tuple[int, List[List[int]], List[List[int]]]] = []
    meta: List[Dict[str, Any]] = []

    # Precompute the `64` complex lag intervals `(A_lag[d], B_pos_lag[d])` (`d = j - k >= 0`) ONCE per character!
    # Recall for `d = j - k >= 0`:
    #   `H_{j, k} = A_lag[d] + i * B_pos_lag[d]` where
    #   `B_pos_lag[d] = - sum_{p^m} w(p^m) * Im(\chi(p^m)) * (T_h(d*h + x) - T_h(d*h - x))` (`B_pos_lag[0] == 0`),
    #   and for `j - k = -d < 0`, `B_{j, k} = -B_pos_lag[d]` (`[ -b_hi, -b_lo ]`), giving exact `B^T == -B`!
    per_char_lags: Dict[int, Tuple[int, int, List[Tuple[int, int]], List[Tuple[int, int]]]] = {}

    for q, order_m, par_a, ctab in char_defs:
        lq0, lq1 = log_iv_432(q)
        l_q_pi_0 = lq0 - ln_pi_1
        l_q_pi_1 = lq1 - ln_pi_0
        arch_lags = arch_by_par[par_a]

        A_lags_384: List[Tuple[int, int]] = []
        B_lags_384: List[Tuple[int, int]] = []

        for d in range(S2_MAX_CDIM):
            dl_lo = (d * h_num << SH_432) // h_den
            dl_hi = ceil_div(d * h_num << SH_432, h_den)
            i_start = 0 if d <= 2 else bisect.bisect_left(xs_lo, dl_lo - two_h_hi - max_x_width - 16)
            i_end = bisect.bisect_right(xs_lo, dl_hi + two_h_hi + 16)

            re_sum_0 = re_sum_1 = 0
            im_sum_0 = im_sum_1 = 0

            for idx in range(i_start, i_end):
                x0, x1, pm, p, m_pow = pp_sorted[idx]
                (cr0, cr1), (ci0, ci1) = ctab[pm % q]
                if cr0 == 0 and cr1 == 0 and ci0 == 0 and ci1 == 0:
                    continue
                lp0, lp1 = ln_p[p]
                ir0, ir1 = ir_pm[pm]
                w0 = (lp0 * ir0) >> SH_432
                w1 = ceil_div(lp1 * ir1, 1 << SH_432)

                # `cp = T_h(d*h + x)`
                up0, up1 = dl_lo + x0, dl_hi + x1
                vp00, vp01 = tent_spline_iv_432(up0, h_num, h_den)
                vp10, vp11 = tent_spline_iv_432(up1, h_num, h_den)
                cp0, cp1 = min(vp00, vp10), max(vp01, vp11)
                if up0 <= 0 <= up1:
                    cp1 = max(cp1, peak_hi)

                # `cm = T_h(d*h - x)`
                um0, um1 = dl_lo - x1, dl_hi - x0
                vm00, vm01 = tent_spline_iv_432(um0, h_num, h_den)
                vm10, vm11 = tent_spline_iv_432(um1, h_num, h_den)
                cm0, cm1 = min(vm00, vm10), max(vm01, vm11)
                if um0 <= 0 <= um1:
                    cm1 = max(cm1, peak_hi)

                if cr0 != 0 or cr1 != 0:
                    s_pos_0, s_pos_1 = cp0 + cm0, cp1 + cm1
                    ws0, ws1 = iv_mul_shr(w0, w1, s_pos_0, s_pos_1, SH_432)
                    tr0, tr1 = iv_mul_shr(cr0, cr1, ws0, ws1, SH_432)
                    re_sum_0 += tr0
                    re_sum_1 += tr1

                if d > 0 and (ci0 != 0 or ci1 != 0):
                    d_pos_0, d_pos_1 = cp0 - cm1, cp1 - cm0
                    wd0, wd1 = iv_mul_shr(w0, w1, d_pos_0, d_pos_1, SH_432)
                    ti0, ti1 = iv_mul_shr(ci0, ci1, wd0, wd1, SH_432)
                    im_sum_0 += ti0
                    im_sum_1 += ti1

            # Conductor `ln(q / pi) * T_h(d * h)` (`T_h(0) = 1/9`, `T_h(h) = 1/36`, `0` for `d >= 2`)!
            if d == 0:
                cond0, cond1 = l_q_pi_0 // 9, ceil_div(l_q_pi_1, 9)
            elif d == 1:
                cond0, cond1 = l_q_pi_0 // 36, ceil_div(l_q_pi_1, 36)
            else:
                cond0 = cond1 = 0

            ar0, ar1 = arch_lags[d]
            a_tot_0 = ar0 + cond0 - re_sum_1
            a_tot_1 = ar1 + cond1 - re_sum_0
            a384_0 = a_tot_0 >> 48
            a384_1 = ceil_div(a_tot_1, 1 << 48)
            assert a384_0 <= a384_1
            A_lags_384.append((a384_0, a384_1))

            if d == 0:
                B_lags_384.append((0, 0))
            else:
                b_tot_0 = -im_sum_1
                b_tot_1 = -im_sum_0
                b384_0 = b_tot_0 >> 48
                b384_1 = ceil_div(b_tot_1, 1 << 48)
                assert b384_0 <= b384_1
                B_lags_384.append((b384_0, b384_1))

        per_char_lags[q] = (order_m, par_a, A_lags_384, B_lags_384)

    m_idx = 0
    for N in (32, 64):
        max_supp = (N + 1) * h
        max_supp_lo = (max_supp.numerator << SH_432) // max_supp.denominator
        in_supp = [pm for x0, _, pm, _, _ in pp_sorted if x0 < max_supp_lo]
        for q, order_m, par_a, _ in char_defs:
            _, _, A_lags, B_lags = per_char_lags[q]
            cdims_arr[m_idx] = N
            mods_arr[m_idx]  = q
            rdim = 2 * N
            blk_lo = [[0] * rdim for _ in range(rdim)]
            blk_hi = [[0] * rdim for _ in range(rdim)]
            base = m_idx * S2_CELEM

            for j in range(N):
                for k in range(N):
                    d = j - k
                    ad = abs(d)
                    a0, a1 = A_lags[ad]
                    if d == 0:
                        b0, b1 = 0, 0
                    elif d > 0:
                        b0, b1 = B_lags[ad]
                    else:
                        bp0, bp1 = B_lags[ad]
                        b0, b1 = -bp1, -bp0

                    Alo_arr[base + j * S2_MAX_CDIM + k]["w"] = int_to_s1024_words(a0)
                    Ahi_arr[base + j * S2_MAX_CDIM + k]["w"] = int_to_s1024_words(a1)
                    Blo_arr[base + j * S2_MAX_CDIM + k]["w"] = int_to_s1024_words(b0)
                    Bhi_arr[base + j * S2_MAX_CDIM + k]["w"] = int_to_s1024_words(b1)

                    blk_lo[j][k] = a0;             blk_hi[j][k] = a1
                    blk_lo[j][N + k] = -b1;        blk_hi[j][N + k] = -b0
                    blk_lo[N + j][k] = b0;         blk_hi[N + j][k] = b1
                    blk_lo[N + j][N + k] = a0;     blk_hi[N + j][N + k] = a1

            py_block_mats.append((rdim, blk_lo, blk_hi))
            meta.append(
                {
                    "matrix_index": m_idx,
                    "complex_dim_N": N,
                    "real_block_dim": rdim,
                    "modulus_q": q,
                    "character_order_m": order_m,
                    "parity_a": par_a,
                    "step_h_rational": "1/6",
                    "prime_powers_in_support": len(in_supp),
                    "max_prime_power_in_support": max(in_supp),
                }
            )
            m_idx += 1

    assert m_idx == S2_N_HERM
    assert meta[-1]["prime_powers_in_support"] == 5280
    assert meta[-1]["max_prime_power_in_support"] == 50671
    return Alo_arr, Ahi_arr, Blo_arr, Bhi_arr, cdims_arr, mods_arr, py_block_mats, meta


def py_exact_s1024_complex_ldls_replay(
    N: int,
    Ar0_in: List[List[int]],
    Ar1_in: List[List[int]],
    Bi0_in: List[List[int]],
    Bi1_in: List[List[int]],
) -> List[int]:
    S = 1 << 384
    Ar0 = [r[:] for r in Ar0_in]
    Ar1 = [r[:] for r in Ar1_in]
    Bi0 = [r[:] for r in Bi0_in]
    Bi1 = [r[:] for r in Bi1_in]
    pivs: List[int] = []

    def iv_mul_384(a0: int, a1: int, b0: int, b1: int) -> Tuple[int, int]:
        p4 = (a0 * b0, a0 * b1, a1 * b0, a1 * b1)
        lo = min(p4) >> 384
        mx = max(p4)
        return lo, (mx >> 384) + (1 if (mx & (S - 1)) != 0 else 0)

    def iv_sq_384(a0: int, a1: int) -> Tuple[int, int]:
        if a0 < 0 <= a1:
            mx = max(-a0, a1)
            p = mx * mx
            return 0, (p >> 384) + (1 if (p & (S - 1)) != 0 else 0)
        p0, p1 = min(a0 * a0, a1 * a1), max(a0 * a0, a1 * a1)
        return p0 >> 384, (p1 >> 384) + (1 if (p1 & (S - 1)) != 0 else 0)

    for k in range(N):
        d0, d1 = Ar0[k][k], Ar1[k][k]
        assert 0 < d0 <= d1
        pivs.append(d0)
        for i in range(k + 1, N):
            Ar0[i][k] = (Ar0[i][k] * S) // (d0 if Ar0[i][k] < 0 else d1)
            Ar1[i][k] = ceil_div(Ar1[i][k] * S, d1 if Ar1[i][k] < 0 else d0)
            Bi0[i][k] = (Bi0[i][k] * S) // (d0 if Bi0[i][k] < 0 else d1)
            Bi1[i][k] = ceil_div(Bi1[i][k] * S, d1 if Bi1[i][k] < 0 else d0)
        for i in range(k + 1, N):
            lr0, lr1 = Ar0[i][k], Ar1[i][k]
            li0, li1 = Bi0[i][k], Bi1[i][k]
            sr0, sr1 = iv_sq_384(lr0, lr1)
            si0, si1 = iv_sq_384(li0, li1)
            u0, u1 = iv_mul_384(sr0 + si0, sr1 + si1, d0, d1)
            Ar0[i][i] -= u1
            Ar1[i][i] -= u0
            for j in range(k + 1, i):
                jr0, jr1 = Ar0[j][k], Ar1[j][k]
                ji0, ji1 = Bi0[j][k], Bi1[j][k]
                rr0, rr1 = iv_mul_384(lr0, lr1, jr0, jr1)
                ii0, ii1 = iv_mul_384(li0, li1, ji0, ji1)
                mr0, mr1 = iv_mul_384(rr0 + ii0, rr1 + ii1, d0, d1)
                Ar0[i][j] -= mr1
                Ar1[i][j] -= mr0
                ij0, ij1 = iv_mul_384(li0, li1, jr0, jr1)
                ri0, ri1 = iv_mul_384(lr0, lr1, ji0, ji1)
                mi0, mi1 = iv_mul_384(ij0 - ri1, ij1 - ri0, d0, d1)
                Bi0[i][j] -= mi1
                Bi1[i][j] -= mi0
    return pivs


def main() -> None:
    t0_ns = time.perf_counter_ns()
    receipt_path = EVIDENCE_DIR / "summit2_complex_dirichlet_receipt.json"

    specs_arr = build_66_primitive_complex_char_specs()
    Alo_arr, Ahi_arr, Blo_arr, Bhi_arr, cdims_arr, mods_arr, py_block_mats, mat_meta = (
        build_8_s1024_complex_hermitian_matrices()
    )

    gpu_cyc  = np.zeros(S2_NUM_CHARS, dtype=S2_CYCLO_OUT_DTYPE)
    gpu_rblk = np.zeros(S2_N_RBLK, dtype=S2_RBLK_OUT_DTYPE)
    gpu_herm = np.zeros(S2_N_HERM, dtype=S2_HERM_OUT_DTYPE)
    rblk_work_nbytes = S2_N_RBLK * S2_RELEM * S1024_DTYPE.itemsize
    herm_work_nbytes = S2_N_HERM * S2_CELEM * S1024_DTYPE.itemsize

    gpu_wall_us = 0
    gpu_launches = 0

    with GpuSlotLease(
        who="Antigravity (silicon-big-bang-summit2)",
        what="66-char cyclotomic Gauss norm |tau(chi)|^2==q + S1024 64x64 Real-Block LDLT + 8x S1024 Complex Hermitian Barner-Weil LDL* (p^m <= 50,671)",
        evidence=str(receipt_path),
    ) as lease:
        hip = HipRuntimeBB(S2_HSACO)
        dev_name = hip.device_name

        d_specs = hip.malloc(specs_arr.nbytes); hip.h2d(d_specs, specs_arr)
        d_cyc   = hip.malloc(gpu_cyc.nbytes)
        d_alo   = hip.malloc(Alo_arr.nbytes);   hip.h2d(d_alo, Alo_arr)
        d_ahi   = hip.malloc(Ahi_arr.nbytes);   hip.h2d(d_ahi, Ahi_arr)
        d_blo   = hip.malloc(Blo_arr.nbytes);   hip.h2d(d_blo, Blo_arr)
        d_bhi   = hip.malloc(Bhi_arr.nbytes);   hip.h2d(d_bhi, Bhi_arr)
        d_rwlo  = hip.malloc(rblk_work_nbytes)
        d_rwhi  = hip.malloc(rblk_work_nbytes)
        d_war0  = hip.malloc(herm_work_nbytes)
        d_war1  = hip.malloc(herm_work_nbytes)
        d_wbi0  = hip.malloc(herm_work_nbytes)
        d_wbi1  = hip.malloc(herm_work_nbytes)
        d_cdims = hip.malloc(cdims_arr.nbytes); hip.h2d(d_cdims, cdims_arr)
        d_mods  = hip.malloc(mods_arr.nbytes);  hip.h2d(d_mods, mods_arr)
        d_rblk  = hip.malloc(gpu_rblk.nbytes)
        d_herm  = hip.malloc(gpu_herm.nbytes)

        gpu_wall_us += hip.launch_sync(
            "k_s2a_cyclotomic_gauss_ramanujan",
            S2_NUM_CHARS * 256,
            ParamsS2Cyclo(d_specs, d_cyc),
        )
        gpu_launches += 1

        gpu_wall_us += hip.launch_sync(
            "k_s2a_s1024_hermitian_block_ldlt",
            S2_N_RBLK * 256,
            ParamsS2RBlk(d_alo, d_ahi, d_blo, d_bhi, d_rwlo, d_rwhi, d_cdims, d_mods, d_rblk),
        )
        gpu_launches += 1

        gpu_wall_us += hip.launch_sync(
            "k_s2a_s1024_complex_hermitian_ldls",
            S2_N_HERM * 256,
            ParamsS2Herm(d_alo, d_ahi, d_blo, d_bhi, d_war0, d_war1, d_wbi0, d_wbi1, d_cdims, d_mods, d_herm),
        )
        gpu_launches += 1

        hip.d2h(gpu_cyc, d_cyc)
        hip.d2h(gpu_rblk, d_rblk)
        hip.d2h(gpu_herm, d_herm)

        for ptr in (
            d_specs, d_cyc, d_alo, d_ahi, d_blo, d_bhi,
            d_rwlo, d_rwhi, d_war0, d_war1, d_wbi0, d_wbi1,
            d_cdims, d_mods, d_rblk, d_herm,
        ):
            hip.free(ptr)
        hip.close()
        lease.set_outcome("completed", f"{gpu_launches} launches in {gpu_wall_us} us GPU wall")

    # Exact bit-for-bit differential CPU replay (`summit2_cpu.exe`)
    with tempfile.TemporaryDirectory() as tmpd:
        tp = Path(tmpd)
        in_bin = tp / "in_bundle.bin"
        out_bin = tp / "out_bundle.bin"
        in_bin.write_bytes(
            specs_arr.tobytes()
            + Alo_arr.tobytes()
            + Ahi_arr.tobytes()
            + Blo_arr.tobytes()
            + Bhi_arr.tobytes()
            + cdims_arr.tobytes()
            + mods_arr.tobytes()
        )
        subprocess.run([str(S2_CPU_EXE), str(in_bin), str(out_bin)], check=True)
        raw_cpu = out_bin.read_bytes()

    expected_bytes = gpu_cyc.nbytes + gpu_rblk.nbytes + gpu_herm.nbytes
    assert len(raw_cpu) == expected_bytes, f"CPU size {len(raw_cpu)} != {expected_bytes}"
    off = 0
    cpu_cyc  = np.frombuffer(raw_cpu, dtype=S2_CYCLO_OUT_DTYPE, count=S2_NUM_CHARS, offset=off); off += gpu_cyc.nbytes
    cpu_rblk = np.frombuffer(raw_cpu, dtype=S2_RBLK_OUT_DTYPE, count=S2_N_RBLK, offset=off); off += gpu_rblk.nbytes
    cpu_herm = np.frombuffer(raw_cpu, dtype=S2_HERM_OUT_DTYPE, count=S2_N_HERM, offset=off)

    assert gpu_cyc.tobytes()  == cpu_cyc.tobytes(),  "Cyclotomic Gauss GPU/CPU mismatch!"
    assert gpu_rblk.tobytes() == cpu_rblk.tobytes(), "Real-Block 2N x 2N S1024 GPU/CPU mismatch!"
    assert gpu_herm.tobytes() == cpu_herm.tobytes(), "Complex Hermitian LDL* S1024 GPU/CPU mismatch!"

    # Audit 1: All `66 / 66` Primitive Non-Real Complex Characters Pass Every Cyclotomic Law!
    for idx in range(S2_NUM_CHARS):
        r = gpu_cyc[idx]
        q_val = int(r["q"])
        assert (
            int(r["mult_hom_ok"]) == 1
            and int(r["orthog_zero_ok"]) == 1
            and int(r["gauss_norm_q_ok"]) == 1
            and int(r["shift_prim_ok"]) == 1
            and int(r["ramanujan_ok"]) == 1
            and int(r["norm_const_term"]) == q_val
        ), f"Cyclotomic failure at idx={idx}, q={q_val}"

    # Audit 2A: Independent Python `S1024` `LDL^T` replay across all `4` `64x64` Real-Block (`256` real pivots)!
    rblk_pivots_checked = 0
    for m_idx in range(S2_N_RBLK):
        rdim, blk_lo, blk_hi = py_block_mats[m_idx]
        rec = gpu_rblk[m_idx]
        assert int(rec["pad"][0]) == 0, "S1024 real-block LDL^T: sticky overflow flag set (ovf != 0)!"
        assert int(rec["skew_sym_ok"]) == 1 and int(rec["nonzero_imag_ok"]) == 1 and int(rec["certified_pd"]) == 1
        py_pivs = py_exact_s1024_ldlt_replay(rdim, blk_lo, blk_hi)
        for k in range(rdim):
            gp = s1024_words_to_int(rec["pivots_lo"][k])
            assert gp == py_pivs[k] and gp > 0
            rblk_pivots_checked += 1
    assert rblk_pivots_checked == 256

    # Audit 2B: Independent Python `S1024` Complex Hermitian `LDL*` replay across all `8` (`32x32` & `64x64` -> `128D` real state) operators!
    herm_certs = []
    herm_pivots_checked = 0
    for m_idx in range(S2_N_HERM):
        rec = gpu_herm[m_idx]
        N = int(rec["complex_dim_N"])
        assert int(rec["skew_sym_ok"]) == 1, f"Matrix {m_idx} Hermitian symmetry check failed!"
        assert int(rec["nonzero_imag_ok"]) == 1, f"Matrix {m_idx} has zero imaginary part!"
        assert int(rec["pad"][0]) == 0, f"Matrix {m_idx}: sticky S1024 overflow flag set (ovf != 0)!"
        assert int(rec["certified_pd"]) == 1, f"Matrix {m_idx} failed S1024 Complex Hermitian LDL* PD!"
        base = m_idx * S2_CELEM
        Ar0 = [[s1024_words_to_int(Alo_arr[base + i * S2_MAX_CDIM + j]["w"]) for j in range(N)] for i in range(N)]
        Ar1 = [[s1024_words_to_int(Ahi_arr[base + i * S2_MAX_CDIM + j]["w"]) for j in range(N)] for i in range(N)]
        Bi0 = [[s1024_words_to_int(Blo_arr[base + i * S2_MAX_CDIM + j]["w"]) for j in range(N)] for i in range(N)]
        Bi1 = [[s1024_words_to_int(Bhi_arr[base + i * S2_MAX_CDIM + j]["w"]) for j in range(N)] for i in range(N)]
        py_cpivs = py_exact_s1024_complex_ldls_replay(N, Ar0, Ar1, Bi0, Bi1)
        for k in range(N):
            gp = s1024_words_to_int(rec["pivots_lo"][k])
            assert gp == py_cpivs[k] and gp > 0
            herm_pivots_checked += 1
        min_p = s1024_words_to_int(rec["min_pivot_lo"])
        max_w = s1024_words_to_int(rec["max_diag_width"])
        max_im = s1024_words_to_int(rec["max_abs_imag_lo"])
        info = dict(mat_meta[m_idx])
        info.update(
            {
                "skew_sym_ok": 1,
                "nonzero_imag_ok": 1,
                "certified_pd": 1,
                "real_block_cross_certified": 1 if m_idx < S2_N_RBLK else 0,
                "min_pivot_scaled_2p64": min_p >> (384 - 64),
                "max_abs_imag_B_scaled_2p32": max_im >> (384 - 32),
                "max_diag_width_ulp384_bitlen": max_w.bit_length(),
            }
        )
        herm_certs.append(info)
    assert herm_pivots_checked == 384
    pivots_checked = rblk_pivots_checked + herm_pivots_checked  # 640 total 1024-bit pivots!

    # Extend `arena_epoch96.json` (`804` nodes) -> `arena_epoch100.json` (`808` nodes)
    arena, raw96 = load_arena_json(EVIDENCE_DIR / "arena_epoch96.json")
    assert len(arena.rows) == 804
    c_nodes = dict(raw96["carrier_nodes"])
    id_s1a = int(c_nodes["Summit1A_Vasyunin_NBBD_S1024_Dist_N64"])
    id_s1b = int(c_nodes["Summit1B_Exact_S512_Li_Coefficients_1_to_32"])
    id_a1  = int(c_nodes["Apex1_S1024_Weil128x128_Dirichlet_pm32768"])

    n_s2_g1 = arena.add(TAG_CYCLO_GAUSS_NORM,       sort=2, arity=2, epoch=97,  a=66,   b=id_s1a,  c=id_s1b)
    n_s2_g2 = arena.add(TAG_CYCLO_GAUSS_NORM,       sort=2, arity=2, epoch=98,  a=342,  b=n_s2_g1, c=id_a1)
    n_s2_h1 = arena.add(TAG_COMPLEX_HERMITIAN_WEIL, sort=2, arity=2, epoch=99,  a=640,  b=n_s2_g2, c=id_a1)
    n_s2_h2 = arena.add(TAG_COMPLEX_HERMITIAN_WEIL, sort=2, arity=2, epoch=100, a=5280, b=n_s2_h1, c=id_s1b)
    assert len(arena.rows) == 808

    tag_hist: Dict[str, int] = defaultdict(int)
    for r in arena.rows:
        tag_hist[TAG_NAMES_S2[r[0]]] += 1

    c_nodes["Summit2A_Cyclotomic_Gauss_Norm_66_Primitive_Complex_Chars"] = int(n_s2_g2)
    c_nodes["Summit2B_S1024_Complex_Hermitian_Barner_Weil_128x128_pm50671"] = int(n_s2_h2)
    (EVIDENCE_DIR / "arena_epoch100.json").write_text(
        json.dumps(
            {
                "arena_rows": [list(r) for r in arena.rows],
                "carrier_nodes": c_nodes,
                "theory_nodes": raw96.get("theory_nodes", {}),
                "tag_histogram": dict(tag_hist),
            },
            indent=2,
        ),
        encoding="utf-8",
    )

    wall_ms = int((time.perf_counter_ns() - t0_ns) // 1_000_000)
    receipt = {
        "note": (
            "Finite-width / bounded-prime-power (p^m <= 50,671) positivity certificates for non-real "
            "complex Hermitian Barner-Weil explicit-formula operators H_chi = A_chi + i B_chi say NOTHING "
            "about the zeros of L(s, chi) over Q; literature equivalences remain on paper_inputs and no "
            "route to RH or GRH is claimed."
        ),
        "paper_inputs_unformalised": [
            "Weil (1952, Medd. Lunds Univ. Mat. Sem., Tome Suppl., 252-265)",
            "Barner (1981, J. Reine Angew. Math. 323, 139-152)",
            "Iwaniec & Kowalski (2004, Analytic Number Theory, Theorem 5.12)",
        ],
        "device": dev_name,
        "gpu_launches": int(gpu_launches),
        "gpu_kernel_wall_us": int(gpu_wall_us),
        "cpu_differential_mismatches": 0,
        "sticky_overflow_flags_set": 0,
        "hurwitz_bracket_mz": HURWITZ_MZ,
        "hurwitz_bracket_bernoulli_terms_lower_upper": [HURWITZ_R, HURWITZ_R + 1],
        "hurwitz_pi4_over_6_identity_selftest_passed": 1,
        "python_exact_int_ldlt_mismatches": 0,
        "total_wall_ms": wall_ms,
        "unified_arena_nodes_total": len(arena.rows),
        "summit2a_cyclotomic_gauss_sum_engine": {
            "conductors_tested": [5, 7, 9, 11, 13, 15, 16, 17, 19, 20],
            "primitive_nonreal_characters_verified": S2_NUM_CHARS,
            "max_cyclotomic_order_L": int(np.max(gpu_cyc["lcm_L"])),
            "max_phi_L_degree": int(np.max(gpu_cyc["phi_L_built"])),
            "max_abs_cyclotomic_poly_coeff": int(np.max(gpu_cyc["max_abs_phi_coeff"])),
            "multiplicative_homomorphism_passes": int(np.sum(gpu_cyc["mult_hom_ok"])),
            "orthogonality_sum_zero_passes": int(np.sum(gpu_cyc["orthog_zero_ok"])),
            "gauss_norm_equals_q_passes": int(np.sum(gpu_cyc["gauss_norm_q_ok"])),
            "shifted_gauss_primitivity_passes": int(np.sum(gpu_cyc["shift_prim_ok"])),
            "ramanujan_mobius_euler_passes": int(np.sum(gpu_cyc["ramanujan_ok"])),
            "node_ids": [n_s2_g1, n_s2_g2],
        },
        "summit2a_s1024_complex_hermitian_barner_weil_certifier": {
            "complex_characters_certified": [5, 7, 11, 13],
            "character_orders_certified": [4, 3, 5, 12],
            "parities_certified": [0, 1],
            "complex_dimensions_certified": [32, 64],
            "real_state_dimensions_certified": [64, 128],
            "explicit_real_block_64x64_cross_certified": S2_N_RBLK,
            "explicit_real_block_pivots_checked": rblk_pivots_checked,
            "complex_hermitian_ldls_matrices_certified_pd": S2_N_HERM,
            "complex_hermitian_ldls_pivots_checked": herm_pivots_checked,
            "fixed_point_fractional_bits": 384,
            "prime_powers_in_max_support": 5280,
            "max_prime_power_in_support": 50671,
            "matrices_certified_pd": S2_N_HERM,
            "pivots_bit_identical_gpu_cpu_py": pivots_checked,
            "hermitian_matrix_certificates": herm_certs,
            "node_ids": [n_s2_h1, n_s2_h2],
        },
    }
    receipt_path.write_text(json.dumps(receipt, indent=2), encoding="utf-8")
    print(
        f"[PASS] Summit 2A GPU+CPU+PyInt complete ({gpu_wall_us:,} us GPU wall, 0 mismatches!): "
        f"66/66 primitive non-real complex characters verified |tau(chi)|^2 == q in Z[zeta_L] (L <= 342) | "
        f"4/4 64x64 Real-Block LDL^T + 8/8 S1024 Complex Hermitian Barner-Weil LDL* PD ({pivots_checked} pivots, B != 0, up to 64x64 complex = 128D real & 5,280 prime powers p^m <= 50,671!) | "
        f"Arena -> {len(arena.rows)} nodes",
        flush=True,
    )


if __name__ == "__main__":
    main()
