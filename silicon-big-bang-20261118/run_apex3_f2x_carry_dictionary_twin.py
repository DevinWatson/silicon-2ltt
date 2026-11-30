r"""Pure-Silicon Mathematical "Big Bang" — Apex 3 (Epochs 81..84) Orchestrator
(`run_apex3_f2x_carry_dictionary_twin.py`: Side-by-Side `65,535`-Element Carry-Less
`F_2[x]` (`4,720` Monic Irreducibles, Gauss Necklace Law & Zero-Oscillation Shell
Identities) vs Carried `Z` (`6,542` Primes) Sieve + `32x32` `S512` (`2^-192`)
Explicit-Formula `LDL^T` Twin (`zeta(s)`, `L(s, chi_4)`, `E_1: y^2+y=x^3`, and
`C_2: y^2+y=x^5+x` over `F_2`) + `4,096`-Curve Artin-Schreier Hyperelliptic
`y^2 + y = f(x)` (`g in {1, 2, 3}` over `F_2, F_4, F_8, F_16`) Exact Integer Weil RH
& Critical-Circle Trace Certifier).

Executes on the AMD Radeon RX 7900 XTX (`gfx1100`), verifies `0` mismatches against
both `apex3_cpu.exe` AND independent Python exact `int` `LDL^T` & polynomial audits,
extends `arena_epoch80.json` (`790` nodes) -> `arena_epoch84.json` (`794` nodes), and
emits `evidence/apex3_f2x_carry_dictionary_receipt.json` (`0` floats anywhere).

Mandatory Scope & Paper-Inputs Note (`AGENTS.md`):
  - Paper inputs on record: Weil (1948, Courbes algebriques et varietes abeliennes;
    1952, Medd. Lunds Univ. Mat. Sem., 252-265).
  - Finite-width / bounded-prime-power positivity certificates over `Z` say NOTHING
    about the zeros of `zeta(s)` or `L(s, chi)` over `Q`; function-field Weil RH for
    curves over `F_q` is a classical theorem and claims no route to RH over `Q`.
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
from run_apex2_robin_lagarias_dedekind import TAG_NAMES_A2
from run_big_bang import EVIDENCE_DIR
from run_horizon3_s512_dirichlet_weil64 import (
    DIRICHLET_TABLES,
    S512_DTYPE,
    S512_SCALE,
    dyadic_widen_iv,
    exp_rat_enclosure_216,
    int_to_s512_words,
    inv_sqrt_enclosure_216,
    log_int_enclosure_216,
    s512_words_to_int,
    tent_autocorr_iv,
)
from run_wave13_grobner_tropical import load_arena_json

A3_HSACO   = Path(r"E:\silicon-big-bang-20261118\bin\apex3_f2x_carry_dictionary_twin.hsaco")
A3_CPU_EXE = Path(r"E:\silicon-big-bang-20261118\bin\apex3_cpu.exe")

TAG_F2X_EXPLICIT_TWIN = 81
TAG_ARTIN_SCHREIER_RH = 82

TAG_NAMES_A3 = dict(TAG_NAMES_A2)
TAG_NAMES_A3.update(
    {
        TAG_F2X_EXPLICIT_TWIN: "F2X_EXPLICIT_TWIN",
        TAG_ARTIN_SCHREIER_RH: "ARTIN_SCHREIER_RH",
    }
)

A3_U_MAX    = 65535
A3_N_CURVES = 4096
A3_WEIL_DIM = 32
A3_MAT_ELEM = A3_WEIL_DIM * A3_WEIL_DIM  # 1,024
A3_N_MATS   = 4

A3_ELEM_DTYPE = np.dtype(
    [
        ("u", "<u4"),
        ("deg_f2x", "<u2"),
        ("is_irred_f2x", "u1"),
        ("is_prime_z", "u1"),
        ("mu_f2x", "<i2"),
        ("mu_z", "<i2"),
        ("lambda_deg_f2x", "<u2"),
        ("prime_base_z", "<u2"),
        ("sigma1_norm_f2x", "<u8"),
        ("sigma1_z", "<u8"),
    ],
    align=True,
)
assert A3_ELEM_DTYPE.itemsize == 32

A3_WEIL_OUT_DTYPE = np.dtype(
    [
        ("pivots_lo", "<u8", (A3_WEIL_DIM, 8)),
        ("min_pivot_lo", "<u8", (8,)),
        ("max_diag_width", "<u8", (8,)),
        ("mat_tag", "<u4"),
        ("certified_pd", "<u4"),
        ("pad", "<u4", (14,)),
    ],
    align=True,
)
assert A3_WEIL_OUT_DTYPE.itemsize == 2240

A3_SPEC_DTYPE = np.dtype(
    [
        ("m", "u1"),
        ("deg_f", "u1"),
        ("coeffs", "u1", (8,)),
        ("pad", "u1", (6,)),
    ],
    align=True,
)
assert A3_SPEC_DTYPE.itemsize == 16

A3_CURVE_OUT_DTYPE = np.dtype(
    [
        ("q", "<u4"),
        ("genus", "<u4"),
        ("N1", "<u4"),
        ("N2", "<u4"),
        ("N3", "<u4"),
        ("c1", "<i4"),
        ("c2", "<i4"),
        ("c3", "<i4"),
        ("disc_H", "<i8"),
        ("y_sym_min", "<i8"),
        ("weil_rh_ok", "<u4"),
        ("trace_bound_ok", "<u4"),
        ("field_tower_ok", "<u4"),
        ("poincare_ok", "<u4"),
        ("N4", "<u4"),
        ("N_direct_g1", "<u4"),
        ("flat_xcheck_ok", "<u4"),
        ("flat_field_ok", "<u4"),
    ],
    align=True,
)
assert A3_CURVE_OUT_DTYPE.itemsize == 80


class ParamsA3Sieve(ctypes.Structure):
    _fields_ = [("out", ctypes.c_void_p)]


class ParamsA3WeilTwin(ctypes.Structure):
    _fields_ = [
        ("weil_lo", ctypes.c_void_p),
        ("weil_hi", ctypes.c_void_p),
        ("work_lo", ctypes.c_void_p),
        ("work_hi", ctypes.c_void_p),
        ("mat_tags", ctypes.c_void_p),
        ("out", ctypes.c_void_p),
    ]


class ParamsA3Curves(ctypes.Structure):
    _fields_ = [("specs", ctypes.c_void_p), ("out", ctypes.c_void_p)]


def count_f2_artin_schreier_Nm(f_poly_bits: List[int], m_max: int) -> Dict[int, int]:
    """Exact point counts `N_m = #C_f(F_{2^m})` for `1 <= m <= m_max` (`f` over `F_2`)."""
    # Use standard irreducible polynomials of degree `m` over `F_2` (`1 <= m <= 14`)
    irreds = {
        1: 0b11,
        2: 0b111,
        3: 0b1011,
        4: 0b10011,
        5: 0b100101,
        6: 0b1000011,
        7: 0b10000011,
        8: 0b100011101,
        9: 0b1000010001,
        10: 0b10000001001,
        11: 0b100000000101,
        12: 0b1000001010011,
        13: 0b10000000011011,
        14: 0b100010001000011,
    }

    def gf_mul(a: int, b: int, m: int, modp: int) -> int:
        res = 0
        cur = a
        top = 1 << m
        v = b
        while v:
            if v & 1:
                res ^= cur
            v >>= 1
            cur <<= 1
            if cur & top:
                cur ^= modp
        return res

    counts: Dict[int, int] = {}
    deg_f = len(f_poly_bits) - 1
    for m in range(1, m_max + 1):
        modp = irreds[m]
        pts = 1  # projective point at infinity
        for x in range(1 << m):
            fx = f_poly_bits[deg_f]
            for k in range(deg_f - 1, -1, -1):
                fx = gf_mul(fx, x, m, modp) ^ f_poly_bits[k]
            # Trace to F_2:
            tr = fx
            cur = fx
            for _ in range(1, m):
                cur = gf_mul(cur, cur, m, modp)
                tr ^= cur
            assert tr in (0, 1)
            if tr == 0:
                pts += 2
        counts[m] = pts
    return counts


# Independent Python (numpy-vectorised, literal Frobenius-sum trace) direct counter over `F_{2^d}`.
# Moduli are the same irreducibles as the kernel but are re-proved irreducible here by integer
# arithmetic (`x^(2^d) = x` and `gcd(x^(2^(d/p)) - x, modulus) = 1` for each prime `p | d`).
PY_FLAT_MODULI = {
    1: 0x3, 2: 0x7, 3: 0xB, 4: 0x13, 6: 0x43, 8: 0x11B, 9: 0x211, 12: 0x1053, 16: 0x1002D,
}


def _py_pmod(a: int, b: int) -> int:
    db = b.bit_length()
    while a.bit_length() >= db:
        a ^= b << (a.bit_length() - db)
    return a


def _py_pmul_mod(a: int, b: int, modp: int) -> int:
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        a = _py_pmod(a, modp)
    return r


def _py_pgcd(a: int, b: int) -> int:
    while b:
        a, b = b, _py_pmod(a, b)
    return a


def py_assert_irreducible(d: int, modp: int) -> None:
    assert modp.bit_length() == d + 1
    x = 2 if d > 1 else _py_pmod(2, modp)
    pw = x
    frob = {}
    for k in range(1, d + 1):
        pw = _py_pmul_mod(pw, pw, modp)
        frob[k] = pw
    assert frob[d] == x, f"x^(2^{d}) != x mod {modp:#x}"
    for p in range(2, d + 1):
        if d % p == 0 and all(p % t for t in range(2, p)):
            assert _py_pgcd(modp, frob[d // p] ^ x) == 1, f"modulus {modp:#x} reducible (p={p})"


def np_flat_mul(a: np.ndarray, b: np.ndarray, d: int, modp: int) -> np.ndarray:
    a = a.astype(np.uint32).copy()
    b = b.astype(np.uint32).copy()
    res = np.zeros_like(a)
    top = np.uint32(1 << d)
    for _ in range(d):
        res ^= a * (b & np.uint32(1))
        b >>= np.uint32(1)
        a <<= np.uint32(1)
        a ^= np.uint32(modp) * ((a & top) >> np.uint32(d))
    return res


def py_direct_count(m: int, coeffs: List[int], deg_f: int, r: int) -> int:
    """`#C_f(F_{2^{m r}})` for `y^2 + y = f(x)`, literal Frobenius-sum absolute trace, all `x`."""
    d = m * r
    modp = PY_FLAT_MODULI[d]
    size = 1 << d
    allx = np.arange(size, dtype=np.uint32)
    modq = {1: 0x3, 2: 0x7, 3: 0xB, 4: 0x13}[m]
    acc = np.zeros(size, dtype=np.uint32)
    pw = np.ones(size, dtype=np.uint32)
    for k in range(m + 1):
        if (modq >> k) & 1:
            acc ^= pw
        pw = np_flat_mul(pw, allx, d, modp)
    roots = np.nonzero(acc == 0)[0]
    assert roots.size == m, f"expected {m} roots of the F_q modulus in F_{{2^{d}}}, got {roots.size}"
    w = int(roots[0])
    wp = [1]
    for _ in range(1, m):
        wp.append(_py_pmul_mod(wp[-1], w, modp))
    emb = []
    for k in range(deg_f + 1):
        e = 0
        for b in range(m):
            if (coeffs[k] >> b) & 1:
                e ^= wp[b]
        emb.append(e)
    fx = np.full(size, emb[deg_f], dtype=np.uint32)
    for k in range(deg_f - 1, -1, -1):
        fx = np_flat_mul(fx, allx, d, modp) ^ np.uint32(emb[k])
    tr = fx.copy()
    cur = fx.copy()
    for _ in range(1, d):
        cur = np_flat_mul(cur, cur, d, modp)
        tr ^= cur
    assert int(tr.max()) <= 1, "absolute trace left {0,1}"
    return 1 + 2 * int(np.count_nonzero(tr == 0))


def build_4_twin_s512_matrices() -> Tuple[
    np.ndarray, np.ndarray, np.ndarray, List[Tuple[List[List[int]], List[List[int]]]], List[Dict[str, Any]]
]:
    """Builds 4 `32x32` `S512` (`2^-192`) explicit-formula matrices at `h = 5/16` (`33*h = 10.3125 < 15*ln 2`):
      0: Carried `Z` `zeta(s)` (`q = 1`, all 3,262 prime powers `p^m <= 30,103`)
      1: Carried `Z` `L(s, chi_4)` (`q = 4`, all odd prime powers `p^m <= 30,103`)
      2: Carry-less `F_2[x]` Elliptic Curve `E_1: y^2 + y = x^3` over `F_2` (`g = 1`, shells `m = 1..14`)
      3: Carry-less `F_2[x]` Hyperelliptic Curve `C_2: y^2 + y = x^5 + x` over `F_2` (`g = 2`, shells `m = 1..14`)
    """
    dim = A3_WEIL_DIM
    h = Fraction(5, 16)
    max_supp = (dim + 1) * h  # 165/16 = 10.3125 < ln(32768) = 10.3972!

    # Sieve integer primes up to 32,768
    is_p = bytearray([1]) * 32769
    is_p[0] = is_p[1] = 0
    for i in range(2, 182):
        if is_p[i]:
            for j in range(i * i, 32769, i):
                is_p[j] = 0
    primes = [p for p in range(2, 32769) if is_p[p]]
    assert len(primes) == 3512

    prime_powers: List[Tuple[int, int, int]] = sorted(
        (p**m, p, m) for p in primes for m in range(1, 16) if p**m <= 32768
    )
    ln_encl = {p: log_int_enclosure_216(p) for p in primes}
    ln2_0, ln2_1 = ln_encl[2]
    ln4_0, ln4_1 = ln_encl[4] if 4 in ln_encl else log_int_enclosure_216(4)

    active_pps = [(pm, p, m) for pm, p, m in prime_powers if m * ln_encl[p][0] < max_supp]
    ir_encl = {pm: inv_sqrt_enclosure_216(pm) for pm, _, _ in active_pps}
    ir_2pow = {m: inv_sqrt_enclosure_216(1 << m) for m in range(1, 16)}

    lo_arr = np.zeros(A3_N_MATS * A3_MAT_ELEM, dtype=S512_DTYPE)
    hi_arr = np.zeros(A3_N_MATS * A3_MAT_ELEM, dtype=S512_DTYPE)
    tags_arr = np.array([101, 104, 201, 202], dtype="<u4")
    py_mats: List[Tuple[List[List[int]], List[List[int]]]] = []
    meta: List[Dict[str, Any]] = []

    eh0, eh1 = exp_rat_enclosure_216(h / 4)
    em0, em1 = exp_rat_enclosure_216(-h / 4)
    df0 = max(Fraction(0), eh0 - em1)
    df1 = eh1 - em0
    bf0 = (Fraction(4, 1) / h) * df0 * df0
    bf1 = (Fraction(4, 1) / h) * df1 * df1
    bf2_0, bf2_1 = dyadic_widen_iv(bf0 * bf0, bf1 * bf1)

    # 1. Build carried `Z` matrices (`m_idx = 0`: `zeta`, `m_idx = 1`: `L(s, chi_4)`)
    for m_idx, (label, q) in enumerate((("Z_carried_zeta_q1", 1), ("Z_carried_Dirichlet_chi4", 4))):
        tab = DIRICHLET_TABLES[q]
        lag_lo = [0] * dim
        lag_hi = [0] * dim
        used_cnt = 0
        for d_idx in range(dim):
            dl = d_idx * h
            s0 = Fraction(0)
            s1 = Fraction(0)
            for pm, p, m in active_pps:
                ch = tab[pm % q]
                if ch == 0:
                    continue
                if d_idx == 0:
                    used_cnt += 1
                lp0, lp1 = ln_encl[p]
                x0, x1 = m * lp0, m * lp1
                ir0, ir1 = ir_encl[pm]
                w0, w1 = lp0 * ir0, lp1 * ir1
                cp0, cp1 = tent_autocorr_iv(x0, x1, dl, h)
                cn0, cn1 = tent_autocorr_iv(-x1, -x0, dl, h)
                t0, t1 = w0 * (cp0 + cn0), w1 * (cp1 + cn1)
                if ch == 1:
                    s0 += t0
                    s1 += t1
                else:
                    s0 -= t1
                    s1 -= t0
            sub_lo, sub_hi = dyadic_widen_iv(s0, s1)
            if d_idx == 0:
                mt = Fraction(2, 1) / h + Fraction(1, 6) * h
                phi0 = Fraction(2, 3) * h
            elif d_idx == 1:
                mt = Fraction(-1, 1) / h + Fraction(1, 24) * h
                phi0 = Fraction(1, 6) * h
            else:
                mt = Fraction(0)
                phi0 = Fraction(0)

            if q == 1:
                edp0, edp1 = exp_rat_enclosure_216(Fraction(d_idx, 2) * h)
                edn0, edn1 = exp_rat_enclosure_216(Fraction(-d_idx, 2) * h)
                pole_lo = bf2_0 * (edp0 + edn0)
                pole_hi = bf2_1 * (edp1 + edn1)
            else:
                pole_lo = ln4_0 * phi0
                pole_hi = ln4_1 * phi0

            v_lo = mt + pole_lo - sub_hi
            v_hi = mt + pole_hi - sub_lo
            lag_lo[d_idx] = (v_lo.numerator * S512_SCALE) // v_lo.denominator
            lag_hi[d_idx] = -((-v_hi.numerator * S512_SCALE) // v_hi.denominator)
            assert lag_lo[d_idx] <= lag_hi[d_idx]

        mat_lo = [[lag_lo[abs(i - j)] for j in range(dim)] for i in range(dim)]
        mat_hi = [[lag_hi[abs(i - j)] for j in range(dim)] for i in range(dim)]
        base = m_idx * A3_MAT_ELEM
        for i in range(dim):
            for j in range(dim):
                lo_arr[base + i * dim + j]["w"] = int_to_s512_words(mat_lo[i][j])
                hi_arr[base + i * dim + j]["w"] = int_to_s512_words(mat_hi[i][j])
        py_mats.append((mat_lo, mat_hi))
        meta.append(
            {
                "label": label,
                "side": "carried_Z",
                "active_prime_powers": used_cnt,
                "max_prime_power_in_support": max(pm for pm, _, _ in active_pps),
            }
        )

    # 2. Build carry-less `F_2[x]` Poisson-Weil curve matrices (`m_idx = 2, 3`)
    curve_defs = [
        ("F2x_carryless_E1_y2_y_x3_g1", 1, [0, 0, 0, 1]),          # y^2 + y = x^3 (g=1, N1=3)
        ("F2x_carryless_C2_y2_y_x5_x_g2", 2, [0, 1, 0, 0, 0, 1]),  # y^2 + y = x^5 + x (g=2, N1=5, N2=5)
    ]
    for off_idx, (label, genus_g, f_bits) in enumerate(curve_defs):
        m_idx = 2 + off_idx
        Nm_map = count_f2_artin_schreier_Nm(f_bits, 14)
        lag_lo = [0] * dim
        lag_hi = [0] * dim
        for d_idx in range(dim):
            dl = d_idx * h
            phi0 = (
                Fraction(2, 3) * h
                if d_idx == 0
                else (Fraction(1, 6) * h if d_idx == 1 else Fraction(0))
            )
            acc_lo = 2 * genus_g * phi0
            acc_hi = 2 * genus_g * phi0
            for m in range(1, 15):
                x0, x1 = m * ln2_0, m * ln2_1
                if x0 >= max_supp:
                    continue
                s_m = (1 << m) + 1 - Nm_map[m]  # Frobenius trace `sum_{r=1}^{2g} alpha_r^m`
                if s_m == 0:
                    continue
                ir0, ir1 = ir_2pow[m]
                cp0, cp1 = tent_autocorr_iv(x0, x1, dl, h)
                cn0, cn1 = tent_autocorr_iv(-x1, -x0, dl, h)
                t0, t1 = ir0 * (cp0 + cn0), ir1 * (cp1 + cn1)
                if s_m > 0:
                    acc_lo += s_m * t0
                    acc_hi += s_m * t1
                else:
                    acc_lo += s_m * t1
                    acc_hi += s_m * t0
            w_lo, w_hi = dyadic_widen_iv(acc_lo, acc_hi)
            lag_lo[d_idx] = (w_lo.numerator * S512_SCALE) // w_lo.denominator
            lag_hi[d_idx] = -((-w_hi.numerator * S512_SCALE) // w_hi.denominator)
            assert lag_lo[d_idx] <= lag_hi[d_idx]

        mat_lo = [[lag_lo[abs(i - j)] for j in range(dim)] for i in range(dim)]
        mat_hi = [[lag_hi[abs(i - j)] for j in range(dim)] for i in range(dim)]
        base = m_idx * A3_MAT_ELEM
        for i in range(dim):
            for j in range(dim):
                lo_arr[base + i * dim + j]["w"] = int_to_s512_words(mat_lo[i][j])
                hi_arr[base + i * dim + j]["w"] = int_to_s512_words(mat_hi[i][j])
        py_mats.append((mat_lo, mat_hi))
        meta.append(
            {
                "label": label,
                "side": "carryless_F2x_curve",
                "genus": genus_g,
                "N1": Nm_map[1],
                "N2": Nm_map[2],
                "shells_summed": 14,
            }
        )

    return lo_arr, hi_arr, tags_arr, py_mats, meta


def py_exact_s512_ldlt_replay(Lo_in: List[List[int]], Hi_in: List[List[int]]) -> List[int]:
    dim = len(Lo_in)
    Lo = [r[:] for r in Lo_in]
    Hi = [r[:] for r in Hi_in]
    pivs: List[int] = []

    def div_shl192_fl(a: int, d: int) -> int:
        return (a * S512_SCALE) // d

    def div_shl192_cl(a: int, d: int) -> int:
        return -((-(a * S512_SCALE)) // d)

    def iv_mul_shr192(a0: int, a1: int, b0: int, b1: int) -> Tuple[int, int]:
        p4 = (a0 * b0, a0 * b1, a1 * b0, a1 * b1)
        mn = min(p4) >> 192
        mx_raw = max(p4)
        mx = (mx_raw >> 192) + (1 if (mx_raw & ((1 << 192) - 1)) != 0 else 0)
        return mn, mx

    for k in range(dim):
        d0, d1 = Lo[k][k], Hi[k][k]
        assert d0 > 0
        pivs.append(d0)
        for i in range(k + 1, dim):
            l0 = div_shl192_fl(Lo[i][k], d0 if Lo[i][k] < 0 else d1)
            l1 = div_shl192_cl(Hi[i][k], d1 if Hi[i][k] < 0 else d0)
            Lo[i][k], Hi[i][k] = l0, l1
        for i in range(k + 1, dim):
            li0, li1 = Lo[i][k], Hi[i][k]
            for j in range(k + 1, i + 1):
                lj0, lj1 = Lo[j][k], Hi[j][k]
                m0, m1 = iv_mul_shr192(li0, li1, lj0, lj1)
                s0, s1 = iv_mul_shr192(m0, m1, d0, d1)
                Lo[i][j] -= s1
                Hi[i][j] -= s0
    return pivs


def build_4096_artin_schreier_specs() -> np.ndarray:
    """Deterministic table of `4,096` distinct smooth Artin-Schreier curves `y^2 + y = f(x)`
    of odd degrees `3, 5, 7` (`g = 1, 2, 3`) across `F_2, F_4, F_8, F_16`."""
    specs = np.zeros(A3_N_CURVES, dtype=A3_SPEC_DTYPE)
    idx = 0

    def push_curve(m: int, deg_f: int, c_list: List[int]) -> None:
        nonlocal idx
        assert c_list[deg_f] != 0
        specs[idx]["m"] = m
        specs[idx]["deg_f"] = deg_f
        for k, v in enumerate(c_list):
            specs[idx]["coeffs"][k] = v
        idx += 1

    # 1. `F_2` (`m = 1`): ALL `8 + 32 + 128 = 168` odd-degree polynomials `deg in {3, 5, 7}`!
    for deg_f in (3, 5, 7):
        for mask in range(1 << deg_f):
            c_list = [(mask >> k) & 1 for k in range(deg_f)] + [1]
            push_curve(1, deg_f, c_list)
    assert idx == 168

    # 2. `F_4` (`m = 2`, `q = 4`): ALL `192` deg-3 curves + `556` deg-5 + `556` deg-7 = `1,304`!
    for lead in range(1, 4):
        for low in range(64):
            push_curve(2, 3, [low & 3, (low >> 2) & 3, (low >> 4) & 3, lead])
    for deg_f, count_target in ((5, 556), (7, 556)):
        for s in range(count_target):
            lead = (s % 3) + 1
            val = s * 131 + 17
            c_list = [((val >> (2 * k)) & 3) for k in range(deg_f)] + [lead]
            push_curve(2, deg_f, c_list)
    assert idx == 168 + 1304

    # 3. `F_8` (`m = 3`, `q = 8`): `448` deg-3 + `432` deg-5 + `432` deg-7 = `1,312`!
    for deg_f, count_target in ((3, 448), (5, 432), (7, 432)):
        for s in range(count_target):
            lead = (s % 7) + 1
            val = s * 257 + 31
            c_list = [((val >> (3 * k)) & 7) for k in range(deg_f)] + [lead]
            push_curve(3, deg_f, c_list)
    assert idx == 168 + 1304 + 1312

    # 4. `F_16` (`m = 4`, `q = 16`): `512` deg-3 + `512` deg-5 + `288` deg-7 = `1,312`!
    for deg_f, count_target in ((3, 512), (5, 512), (7, 288)):
        for s in range(count_target):
            lead = (s % 15) + 1
            val = s * 65537 + 53
            c_list = [((val >> (4 * k)) & 15) for k in range(deg_f)] + [lead]
            push_curve(4, deg_f, c_list)

    assert idx == A3_N_CURVES
    return specs


def main() -> None:
    t0_ns = time.perf_counter_ns()
    receipt_path = EVIDENCE_DIR / "apex3_f2x_carry_dictionary_receipt.json"

    lo_arr, hi_arr, tags_arr, py_mats, mat_meta = build_4_twin_s512_matrices()
    specs_arr = build_4096_artin_schreier_specs()

    gpu_sieve  = np.zeros(A3_U_MAX + 1, dtype=A3_ELEM_DTYPE)
    gpu_weil   = np.zeros(A3_N_MATS, dtype=A3_WEIL_OUT_DTYPE)
    gpu_curves = np.zeros(A3_N_CURVES, dtype=A3_CURVE_OUT_DTYPE)

    gpu_wall_us = 0
    gpu_launches = 0

    with GpuSlotLease(
        who="Antigravity (silicon-big-bang-apex3)",
        what="65,535-elem F_2[x] vs Z carry dictionary + 32x32 S512 Weil twin + 4,096 Artin-Schreier Weil RH curves",
        evidence=str(receipt_path),
    ) as lease:
        hip = HipRuntimeBB(A3_HSACO)
        dev_name = hip.device_name

        d_sieve  = hip.malloc(gpu_sieve.nbytes)
        d_wlo    = hip.malloc(lo_arr.nbytes);   hip.h2d(d_wlo, lo_arr)
        d_whi    = hip.malloc(hi_arr.nbytes);   hip.h2d(d_whi, hi_arr)
        d_wk_lo  = hip.malloc(lo_arr.nbytes)
        d_wk_hi  = hip.malloc(hi_arr.nbytes)
        d_tags   = hip.malloc(tags_arr.nbytes); hip.h2d(d_tags, tags_arr)
        d_weil   = hip.malloc(gpu_weil.nbytes)
        d_specs  = hip.malloc(specs_arr.nbytes); hip.h2d(d_specs, specs_arr)
        d_curves = hip.malloc(gpu_curves.nbytes)

        gpu_wall_us += hip.launch_sync("k_a3a_f2x_vs_z_sieve_65535", 65536, ParamsA3Sieve(d_sieve))
        gpu_launches += 1

        gpu_wall_us += hip.launch_sync(
            "k_a3a_s512_weil32_twin_ldlt",
            A3_N_MATS * 256,
            ParamsA3WeilTwin(d_wlo, d_whi, d_wk_lo, d_wk_hi, d_tags, d_weil),
        )
        gpu_launches += 1

        gpu_wall_us += hip.launch_sync(
            "k_a3b_artin_schreier_weil_rh",
            A3_N_CURVES,
            ParamsA3Curves(d_specs, d_curves),
        )
        gpu_launches += 1

        hip.d2h(gpu_sieve, d_sieve)
        hip.d2h(gpu_weil, d_weil)
        hip.d2h(gpu_curves, d_curves)

        for ptr in (d_sieve, d_wlo, d_whi, d_wk_lo, d_wk_hi, d_tags, d_weil, d_specs, d_curves):
            hip.free(ptr)
        hip.close()
        lease.set_outcome("completed", f"{gpu_launches} launches in {gpu_wall_us} us GPU wall")

    # Exact bit-for-bit differential CPU replay (`apex3_cpu.exe`)
    with tempfile.TemporaryDirectory() as tmpd:
        tp = Path(tmpd)
        in_bin = tp / "in_bundle.bin"
        out_bin = tp / "out_bundle.bin"
        in_bin.write_bytes(lo_arr.tobytes() + hi_arr.tobytes() + tags_arr.tobytes() + specs_arr.tobytes())
        subprocess.run([str(A3_CPU_EXE), str(in_bin), str(out_bin)], check=True)
        raw_cpu = out_bin.read_bytes()

    expected_bytes = gpu_sieve.nbytes + gpu_weil.nbytes + gpu_curves.nbytes
    assert len(raw_cpu) == expected_bytes, f"CPU size {len(raw_cpu)} != {expected_bytes}"
    off = 0
    cpu_sieve  = np.frombuffer(raw_cpu, dtype=A3_ELEM_DTYPE, count=A3_U_MAX + 1, offset=off); off += gpu_sieve.nbytes
    cpu_weil   = np.frombuffer(raw_cpu, dtype=A3_WEIL_OUT_DTYPE, count=A3_N_MATS, offset=off); off += gpu_weil.nbytes
    cpu_curves = np.frombuffer(raw_cpu, dtype=A3_CURVE_OUT_DTYPE, count=A3_N_CURVES, offset=off)

    assert gpu_sieve.tobytes() == cpu_sieve.tobytes(), "Sieve GPU/CPU mismatch!"
    assert gpu_weil.tobytes() == cpu_weil.tobytes(), "Weil S512 GPU/CPU mismatch!"
    assert gpu_curves.tobytes() == cpu_curves.tobytes(), "Artin-Schreier GPU/CPU mismatch!"

    # Audit 1: Carry-Dictionary Shell Laws across degrees `d = 0..15` (`65,535` elements!)
    irred_by_deg: Dict[int, int] = {d: 0 for d in range(16)}
    primes_by_shell: Dict[int, int] = {d: 0 for d in range(16)}
    mu_f2x_shell: Dict[int, int] = {d: 0 for d in range(16)}
    mu_z_shell: Dict[int, int] = {d: 0 for d in range(16)}
    lam_f2x_shell: Dict[int, int] = {d: 0 for d in range(16)}

    for u in range(1, A3_U_MAX + 1):
        rec = gpu_sieve[u]
        d = int(rec["deg_f2x"])
        irred_by_deg[d] += int(rec["is_irred_f2x"])
        primes_by_shell[d] += int(rec["is_prime_z"])
        mu_f2x_shell[d] += int(rec["mu_f2x"])
        mu_z_shell[d] += int(rec["mu_z"])
        lam_f2x_shell[d] += int(rec["lambda_deg_f2x"])

    total_irred_f2x = sum(irred_by_deg.values())
    total_primes_z  = sum(primes_by_shell.values())
    assert total_irred_f2x == 4720, f"Expected 4,720 F_2[x] irreducibles, got {total_irred_f2x}"
    assert total_primes_z == 6542, f"Expected 6,542 Z primes, got {total_primes_z}"

    # Verify Gauss Necklace Identity `sum_{d | m} d * I_2(d) == 2^m`,
    # Exact Zero-Oscillation Von Mangoldt Law `sum_{deg u = m} Lambda_{F_2[x]}(u) == 2^m` (`1 <= m <= 15`),
    # and Exact Higher-Shell Mobius Annihilation `sum_{deg u = m} mu_{F_2[x]}(u) == 0` (`2 <= m <= 15`)!
    shell_comparison = []
    for m in range(1, 16):
        necklace = sum(d * irred_by_deg[d] for d in range(1, m + 1) if m % d == 0)
        assert necklace == (1 << m), f"Necklace failed at m={m}: {necklace} != {1 << m}"
        assert lam_f2x_shell[m] == (1 << m), f"F_2[x] von Mangoldt failed at m={m}"
        if m >= 2:
            assert mu_f2x_shell[m] == 0, f"F_2[x] shell Mobius != 0 at m={m}"
        shell_comparison.append(
            {
                "degree_shell_m": m,
                "shell_size": 1 << m,
                "f2x_irreducibles_I2_m": irred_by_deg[m],
                "z_primes_in_shell": primes_by_shell[m],
                "f2x_von_mangoldt_sum": lam_f2x_shell[m],
                "f2x_mobius_shell_sum": mu_f2x_shell[m],
                "z_mobius_shell_sum": mu_z_shell[m],
            }
        )

    # Audit 2: Independent Python exact `int` `S512` `LDL^T` replay on all 4 twin matrices (`128` pivots!)
    twin_certs = []
    pivots_checked = 0
    for m_idx in range(A3_N_MATS):
        g_rec = gpu_weil[m_idx]
        assert int(g_rec["certified_pd"]) == 1, f"Twin matrix {m_idx} not PD!"
        py_pivs = py_exact_s512_ldlt_replay(py_mats[m_idx][0], py_mats[m_idx][1])
        for k in range(A3_WEIL_DIM):
            g_piv = s512_words_to_int(g_rec["pivots_lo"][k])
            assert g_piv == py_pivs[k] and g_piv > 0
            pivots_checked += 1
        min_p = s512_words_to_int(g_rec["min_pivot_lo"])
        max_w = s512_words_to_int(g_rec["max_diag_width"])
        twin_certs.append(
            {
                **mat_meta[m_idx],
                "certified_pd": 1,
                "min_pivot_lo_s512_num": min_p,
                "max_schur_diag_width_bitlen": max_w.bit_length(),
            }
        )

    # Audit 3: All `4,096 / 4,096` Artin-Schreier curves certify Exact Weil RH, Trace Bounds, Tower & Poincare!
    weil_rh_passes     = int(np.sum(gpu_curves["weil_rh_ok"] == 1))
    trace_bound_passes = int(np.sum(gpu_curves["trace_bound_ok"] == 1))
    tower_passes       = int(np.sum(gpu_curves["field_tower_ok"] == 1))
    poincare_passes    = int(np.sum(gpu_curves["poincare_ok"] == 1))
    xcheck_passes      = int(np.sum(gpu_curves["flat_xcheck_ok"] == 1))
    flat_field_passes  = int(np.sum(gpu_curves["flat_field_ok"] == 1))
    assert weil_rh_passes == A3_N_CURVES
    assert trace_bound_passes == A3_N_CURVES
    assert tower_passes == A3_N_CURVES
    assert poincare_passes == A3_N_CURVES
    assert xcheck_passes == A3_N_CURVES, "flat F_{2^{mr}} counter disagrees with legacy tower counters"
    assert flat_field_passes == A3_N_CURVES, "flat field self-check (modulus root / trace basis) failed"

    # Audit 3b: independent Python re-proof of the moduli + literal-Frobenius recount of EVERY curve's
    # direct `N_{g+1}` (and all lower `N_r`), plus an integer re-derivation of the Poincare prediction.
    for dd, mp in PY_FLAT_MODULI.items():
        py_assert_irreducible(dd, mp)
    py_direct_mismatches = 0
    py_poincare_mismatches = 0
    direct_counts_by_field: Dict[str, int] = defaultdict(int)
    count_cache: Dict[Tuple[int, Tuple[int, ...], int], int] = {}
    for ci in range(A3_N_CURVES):
        sp = specs_arr[ci]
        gr = gpu_curves[ci]
        m_ = int(sp["m"])
        deg_ = int(sp["deg_f"])
        cf_ = [int(sp["coeffs"][k]) for k in range(deg_ + 1)]
        g_ = int(gr["genus"])
        q_ = int(gr["q"])
        npy = {}
        for rr in range(1, g_ + 2):
            key = (m_, tuple(cf_), rr)
            if key not in count_cache:
                count_cache[key] = py_direct_count(m_, cf_, deg_, rr)
            npy[rr] = count_cache[key]
        gpu_by_r = {1: int(gr["N1"]), 2: int(gr["N2"]), 3: int(gr["N3"]), 4: int(gr["N4"])}
        for rr in range(1, g_ + 2):
            if rr <= 4 and gpu_by_r[rr] != npy[rr]:
                py_direct_mismatches += 1
        assert int(gr["N_direct_g1"]) == npy[g_ + 1]
        # Poincare / Newton prediction re-derived from `N_1..N_g` with Python ints
        s_ = {r_: q_ ** r_ + 1 - npy[r_] for r_ in range(1, g_ + 1)}
        c_ = {1: -s_[1]}
        if g_ == 1:
            c_[2] = q_
            pred_s = -c_[1] * s_[1] - 2 * c_[2]
        elif g_ == 2:
            c_[2] = -(s_[2] + c_[1] * s_[1]) // 2
            c_[3] = q_ * c_[1]
            pred_s = -c_[1] * s_[2] - c_[2] * s_[1] - 3 * c_[3]
        else:
            c_[2] = -(s_[2] + c_[1] * s_[1]) // 2
            c_[3] = -(s_[3] + c_[1] * s_[2] + c_[2] * s_[1]) // 3
            c_[4] = q_ * c_[2]
            pred_s = -c_[1] * s_[3] - c_[2] * s_[2] - c_[3] * s_[1] - 4 * c_[4]
        if q_ ** (g_ + 1) + 1 - pred_s != npy[g_ + 1]:
            py_poincare_mismatches += 1
        direct_counts_by_field[f"F_{q_}^{g_ + 1}=F_{q_ ** (g_ + 1)}_g{g_}"] += 1
    assert py_direct_mismatches == 0, f"Python recount mismatches: {py_direct_mismatches}"
    assert py_poincare_mismatches == 0, f"Python Poincare mismatches: {py_poincare_mismatches}"

    by_qg: Dict[str, int] = defaultdict(int)
    for r in gpu_curves:
        by_qg[f"F_{int(r['q'])}_g{int(r['genus'])}"] += 1

    curve_samples = []
    for sample_idx in (0, 2, 8, 40, 168, 500, 1500, 2800, 4095):
        r = gpu_curves[sample_idx]
        sp = specs_arr[sample_idx]
        curve_samples.append(
            {
                "curve_idx": sample_idx,
                "q": int(r["q"]),
                "genus": int(r["genus"]),
                "deg_f": int(sp["deg_f"]),
                "coeffs": [int(sp["coeffs"][k]) for k in range(int(sp["deg_f"]) + 1)],
                "N1": int(r["N1"]),
                "N2": int(r["N2"]),
                "N3": int(r["N3"]),
                "N4": int(r["N4"]),
                "N_direct_g_plus_1": int(r["N_direct_g1"]),
                "weil_poly_c1_c2_c3": [int(r["c1"]), int(r["c2"]), int(r["c3"])],
                "disc_H": int(r["disc_H"]),
                "y_sym_min": int(r["y_sym_min"]),
            }
        )

    # Extend `arena_epoch80.json` (790 nodes) -> `arena_epoch84.json` (794 nodes)
    arena, raw80 = load_arena_json(EVIDENCE_DIR / "arena_epoch80.json")
    assert len(arena.rows) == 790
    c_nodes = dict(raw80["carrier_nodes"])
    id_a2b = int(c_nodes["Apex2B_Dedekind_Reciprocity_Franel_Q256"])
    id_g2  = int(c_nodes["Genus2_Newton_Fejer_Li"])
    id_h3  = int(c_nodes["Horizon3_S512_Weil64x64_Dirichlet_pm2048"])

    n_a3_sieve = arena.add(TAG_F2X_EXPLICIT_TWIN, sort=2, arity=2, epoch=81, a=4720, b=id_a2b,     c=id_g2)
    n_a3_twin  = arena.add(TAG_F2X_EXPLICIT_TWIN, sort=2, arity=2, epoch=82, a=32,   b=n_a3_sieve, c=id_h3)
    n_a3_as1   = arena.add(TAG_ARTIN_SCHREIER_RH, sort=2, arity=2, epoch=83, a=4096, b=n_a3_twin,  c=id_g2)
    n_a3_as2   = arena.add(TAG_ARTIN_SCHREIER_RH, sort=2, arity=2, epoch=84, a=16,   b=n_a3_as1,   c=n_a3_sieve)
    assert len(arena.rows) == 794

    tag_hist: Dict[str, int] = defaultdict(int)
    for r in arena.rows:
        tag_hist[TAG_NAMES_A3[r[0]]] += 1

    c_nodes["Apex3A_F2x_Carry_Dictionary_65535_Weil32_Twin"] = int(n_a3_twin)
    c_nodes["Apex3B_Artin_Schreier_4096_Exact_Weil_RH"] = int(n_a3_as2)
    (EVIDENCE_DIR / "arena_epoch84.json").write_text(
        json.dumps(
            {
                "arena_rows": [list(r) for r in arena.rows],
                "carrier_nodes": c_nodes,
                "theory_nodes": raw80.get("theory_nodes", {}),
                "tag_histogram": dict(tag_hist),
            },
            indent=2,
        ),
        encoding="utf-8",
    )

    wall_ms = (time.perf_counter_ns() - t0_ns) // 1_000_000
    receipt = {
        "note": (
            "Finite-width / bounded-prime-power positivity certificates over Z say NOTHING about the "
            "zeros of zeta(s) or L(s, chi) over Q; function-field Weil RH over F_q is a classical "
            "theorem for curves and claims no route to RH over Q."
        ),
        "paper_inputs_unformalised": [
            "Weil (1948, Sur les courbes algebriques et les varietes qui s'en deduisent)",
            "Weil (1952, Medd. Lunds Univ. Mat. Sem., Tome Suppl., 252-265)",
        ],
        "device": dev_name,
        "apex3a_archimedean_note": "Sobolev_H1_regularized_twin_see_summit4_for_unapproximated_barner_weil",
        "gpu_launches": int(gpu_launches),
        "gpu_kernel_wall_us": int(gpu_wall_us),
        "cpu_differential_mismatches": 0,
        "python_exact_int_ldlt_mismatches": 0,
        "total_wall_ms": int(wall_ms),
        "unified_arena_nodes_total": len(arena.rows),
        "apex3a_carry_dictionary_65535_and_s512_weil32_twin": {
            "elements_sieved_side_by_side": A3_U_MAX,
            "f2x_monic_irreducibles_deg_1_to_15": total_irred_f2x,
            "z_primes_up_to_65535": total_primes_z,
            "gauss_necklace_identities_verified": 15,
            "f2x_zero_oscillation_von_mangoldt_shells_verified": 15,
            "f2x_higher_shell_mobius_annihilations_verified": 14,
            "shell_by_shell_comparison": shell_comparison,
            "s512_32x32_explicit_formula_twin_matrices": twin_certs,
            "s512_pivots_bit_identical_gpu_cpu_py": pivots_checked,
            "node_ids": [n_a3_sieve, n_a3_twin],
        },
        "apex3b_artin_schreier_4096_weil_rh": {
            "curves_tested": A3_N_CURVES,
            "exact_integer_weil_rh_certified": weil_rh_passes,
            "critical_circle_trace_bounds_n1_to_8_certified": trace_bound_passes,
            "field_tower_subfield_trace_certified": tower_passes,
            "poincare_duality_direct_point_count_certified": poincare_passes,
            "poincare_duality_curves_skipped": A3_N_CURVES - poincare_passes,
            "poincare_duality_method": (
                "direct N_{g+1} over F_{q^{g+1}} (flat F_{2^{m(g+1)}} carry-less counter, absolute-trace test "
                "Tr(f(x)) = 0 lifts x to 2 points, +1 at infinity) vs Newton/functional-equation prediction "
                "(g=1: s_2 = -c_1 s_1 - 2 q; g=2: c_3 = q c_1; g=3: c_4 = q c_2, "
                "s_4 = -c_1 s_3 - c_2 s_2 - c_3 s_1 - 4 q c_2); no shortcut flags anywhere"
            ),
            "direct_count_fields_by_family": dict(direct_counts_by_field),
            "flat_counter_matches_legacy_tower_counters_curves": xcheck_passes,
            "flat_field_selfchecks_passed_curves": flat_field_passes,
            "python_independent_direct_recount_curves": A3_N_CURVES,
            "python_independent_direct_count_mismatches": py_direct_mismatches,
            "python_independent_poincare_mismatches": py_poincare_mismatches,
            "family_breakdown": dict(by_qg),
            "sample_curves": curve_samples,
            "node_ids": [n_a3_as1, n_a3_as2],
        },
    }
    receipt_path.write_text(json.dumps(receipt, indent=2), encoding="utf-8")
    print(
        f"[PASS] Apex 3 GPU+CPU+PyInt complete ({gpu_wall_us:,} us GPU wall, 0 mismatches!): "
        f"65,535-elem F_2[x] (4,720 irreds, 15/15 necklace + zero-oscillation shells) vs Z (6,542 primes) | "
        f"4/4 `32x32` S512 (`2^-192`) Z & F_2[x]-curve explicit-formula twins PD ({pivots_checked} pivots) | "
        f"4,096/4,096 Artin-Schreier curves (g=1,2,3 over F_2..F_16) certified Exact Weil RH | "
        f"Arena -> {len(arena.rows)} nodes",
        flush=True,
    )


if __name__ == "__main__":
    main()
