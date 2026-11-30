r"""Summit 5 -- TRUE (unapproximated) COMPLEX HERMITIAN Barner-Weil explicit-formula operators
`H_chi = A_chi + i B_chi` (h = 1/12 tents, every prime power <= 65,100 in support, exact Laplace/digamma
archimedean term, programmatic Euler-Maclaurin brackets Mz = 4096, r = 24/25, geometric tails, NO Sobolev
surrogate) for 8 primitive non-real Dirichlet characters (one per modulus q in {5,7,9,11,13,16,17,19}) at
complex dimensions N = 64 / 96 / 128 (real dimension 128 / 192 / 256) = 24 operators, certified strictly
positive definite on the GPU by an EXACT 2048-bit complex Hermitian residual + Gershgorin margin certificate
(`kernels/summit5_complex_hermitian_gershgorin256.hip`), with CPU (`g++ -O3 -Wall -Wextra -Werror`) and
Python unbounded-int replays (0 mismatches required).  No non-integer value anywhere in this file.

Matrix model (all integers; d = j - k):
    H_{jk} = A(|d|) + i sgn(d) B_pos(|d|),
    A(d)     = W_arch^{(a)}(d h) + ln(q/pi) g_d(0) - sum_{p^m} Lambda(p^m) p^{-m/2} Re chi(p^m) g_d(ln p^m)
    B_pos(d) =                                     - sum_{p^m} Lambda(p^m) p^{-m/2} Im chi(p^m) g_d(ln p^m)     (d > 0, B_pos(0) = 0)
    g_d(x) = h B3(x / h - d), Lambda(p^m) = ln p.  (The conjugate convention chi <-> conj chi only negates B and
    leaves positive definiteness unchanged.)

Certificate (exact, integer):
    E_re = ceil((A_hi - A_lo)/2), E_im = ceil((B_hi - B_lo)/2), rho_i = sum_j (E_re_ij + E_im_ij),
    H_cert = (A_mid - diag rho) + i B_mid;  H_cert - 2^-192 I ~= L D L^*  (approximate, floor rounding, untrusted);
    R = (H_cert << 512) - sum_k d_k lh_k lh_k^* in exact signed 2048-bit integers;
    every row:  Re R_ii - sum_{j != i} (|Re R_ij| + |Im R_ij|) > 0  and  Im R_ii == 0.
    => for every Hermitian H = A + iB with A in [A_lo, A_hi], B in [B_lo, B_hi] and every z = x + iy != 0:
       Re(z^* H z) > 0.

Mandatory scope note: fixed-width / bounded-prime-power Weil or Dirichlet positivity says NOTHING about the zeros
of zeta(s) or L(s, chi) over Q; positive definiteness at fixed width is a consequence of GRH, not evidence for it;
no route to RH or GRH is claimed.  paper_inputs (unformalised): Weil (1952) explicit formula; Barner (1981)
digamma Laplace integral; Euler-Maclaurin remainder sign rule; Gauss quarter-integer digamma theorem; Gershgorin
circle theorem (formalised over BSignPair in lean/Summit5ComplexHermitianBoxBridgeVerify.lean).
"""

from __future__ import annotations

import ctypes
import json
import math
import os
import random
import re
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path
from math import isqrt
from typing import Any, Dict, List, Optional, Tuple

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import run_summit4_real_barner_weil_gershgorin as s4  # noqa: E402  (read-only library: exact interval constants / archimedean lags)

EVIDENCE_DIR = HERE / "evidence"
KERNEL_SRC = HERE / "kernels" / "summit5_complex_hermitian_gershgorin256.hip"
BIN_DIR = Path(r"E:\silicon-big-bang-20261118\bin")
S5_HSACO = BIN_DIR / "summit5_complex_hermitian_gershgorin256.hsaco"
S5_CPU_EXE = BIN_DIR / "summit5_cpu.exe"
HIP_CLANG = str(sorted(Path(r"C:\Program Files\AMD\ROCm").glob("*/bin/clang++.exe"))[-1])
RECEIPT_PATH = EVIDENCE_DIR / "summit5_complex_hermitian_256d_receipt.json"
SCRATCH_LAGS = Path(r"C:\Users\devin\.gemini\antigravity\brain\24973e20-682b-4bbe-ae9a-8a90243a5c21\scratch\s5_lags.json")

SH = s4.SH                 # 512: internal fixed point
ONE = s4.ONE
OUT_SH = 384
DOWN = SH - OUT_SH
H_DEN = s4.H_DEN           # 12
N_LAGS = s4.N_LAGS         # 132 (d = 0..131)
LAG_STRIDE = 136
DIMS = (64, 96, 128)
MAX_DIM = 128
SHIFT_BITS = 192
NMAX_PP = s4.NMAX_PP       # 65,100
LEAN_LAG_COUNT = 16        # lags d = 0..15 exported for the Lean boxes

MODULI = (5, 7, 9, 11, 13, 16, 17, 19)

# (q, generator, k, kind) ; chi(g^t) = zeta_m^(kk*t), m = phi(q)/gcd(k, phi(q)).  q = 16 handled specially.
CHAR_DEFS = [
    (5, 2, 1), (7, 3, 2), (9, 2, 1), (11, 2, 2), (13, 2, 1), (16, 0, 0), (17, 3, 1), (19, 2, 1),
]


def euler_phi(n: int) -> int:
    return sum(1 for a in range(1, n + 1) if math.gcd(a, n) == 1)


def build_char_tables() -> List[Dict[str, Any]]:
    """Exponent tables exps[a] (None if gcd(a, q) > 1), order m, parity a; chi(a) = zeta_m^exps[a]."""
    chars: List[Dict[str, Any]] = []
    for q, gen, k in CHAR_DEFS:
        exps: List[Any] = [None] * q
        if q == 16:
            m = 4
            for ts in (0, 1):
                for t5 in range(4):
                    a = (((-1) ** ts) * (5 ** t5)) % 16
                    exps[a] = (2 * 0 * ts + 1 * t5) % 4      # ks = 0, k5 = 1
        else:
            phi_q = euler_phi(q)
            g = math.gcd(k, phi_q)
            m = phi_q // g
            kk = k // g
            cur = 1
            dlog = {}
            for t in range(phi_q):
                dlog[cur] = t
                cur = (cur * gen) % q
            assert cur == 1 and len(dlog) == phi_q
            for a in range(q):
                if a in dlog:
                    exps[a] = (kk * dlog[a]) % m
        e_m1 = exps[q - 1]
        assert e_m1 == 0 or 2 * e_m1 == m
        par = 0 if e_m1 == 0 else 1
        assert m > 2, "character must be non-real"
        chars.append({"q": q, "m": m, "parity_a": par, "exps": exps, "L": math.lcm(q, m), "phi_L": euler_phi(math.lcm(q, m))})
    return chars


CHARS = build_char_tables()


# ---------------------------------------------------------------------------
# kernel A: cyclotomic Gauss-sum structs
# ---------------------------------------------------------------------------
S5_MAX_Q = 20
S5_CHAR_SPEC_DTYPE = np.dtype(
    [("q", "<u2"), ("order_m", "<u2"), ("lcm_L", "<u2"), ("phi_L", "<u2"), ("parity_a", "<u2"), ("pad0", "<u2"),
     ("exp_m", "<u2", (S5_MAX_Q,))], align=True)
assert S5_CHAR_SPEC_DTYPE.itemsize == 52
S5_CYCLO_OUT_DTYPE = np.dtype(
    [("q", "<u4"), ("order_m", "<u4"), ("lcm_L", "<u4"), ("phi_L_built", "<u4"), ("mult_hom_ok", "<u4"),
     ("orthog_zero_ok", "<u4"), ("gauss_norm_q_ok", "<u4"), ("shift_prim_ok", "<u4"), ("ramanujan_ok", "<u4"),
     ("norm_const_term", "<i4"), ("max_abs_phi_coeff", "<i4"), ("pad", "<u4")], align=True)
assert S5_CYCLO_OUT_DTYPE.itemsize == 48


class ParamsS5Cyclo(ctypes.Structure):
    _fields_ = [("specs", ctypes.c_void_p), ("out", ctypes.c_void_p)]


def build_char_specs(chars: List[Dict[str, Any]]) -> np.ndarray:
    arr = np.zeros(len(chars), dtype=S5_CHAR_SPEC_DTYPE)
    for i, c in enumerate(chars):
        arr[i]["q"] = c["q"]
        arr[i]["order_m"] = c["m"]
        arr[i]["lcm_L"] = c["L"]
        arr[i]["phi_L"] = c["phi_L"]
        arr[i]["parity_a"] = c["parity_a"]
        arr[i]["exp_m"] = [0xFFFF if e is None else e for e in c["exps"]] + [0xFFFF] * (S5_MAX_Q - c["q"])
    return arr


# ---------------------------------------------------------------------------
# independent Python replay of the cyclotomic checks (unbounded int polynomial arithmetic; different algorithm
# for Phi_L than the kernel: exact division of X^L - 1 by Phi_d, d | L, d < L)
# ---------------------------------------------------------------------------
def poly_divexact(num: List[int], den: List[int]) -> List[int]:
    num = num[:]
    dd = len(den) - 1
    assert den[-1] == 1
    q = [0] * (len(num) - dd)
    for k in range(len(num) - 1, dd - 1, -1):
        lead = num[k]
        q[k - dd] = lead
        if lead:
            for j in range(dd + 1):
                num[k - dd + j] -= lead * den[j]
    assert all(v == 0 for v in num[:dd]), "inexact division"
    return q


_CYC_CACHE: Dict[int, List[int]] = {}


def cyclotomic_poly(n: int) -> List[int]:
    if n in _CYC_CACHE:
        return _CYC_CACHE[n]
    num = [-1] + [0] * (n - 1) + [1]
    for d in range(1, n):
        if n % d == 0:
            num = poly_divexact(num, cyclotomic_poly(d))
    _CYC_CACHE[n] = num
    return num


def reduce_mod(p: List[int], phi: List[int]) -> List[int]:
    p = p[:]
    dd = len(phi) - 1
    for k in range(len(p) - 1, dd - 1, -1):
        lead = p[k]
        if lead:
            for j in range(dd + 1):
                p[k - dd + j] -= lead * phi[j]
    p = p[:dd] + [0] * max(0, dd - len(p))
    return p


def mobius(n: int) -> int:
    mu, m, p = 1, n, 2
    while p * p <= m:
        if m % p == 0:
            m //= p
            if m % p == 0:
                return 0
            mu = -mu
        p += 1
    return -mu if m > 1 else mu


def cyclo_replay(ch: Dict[str, Any]) -> Dict[str, int]:
    q, m, L = ch["q"], ch["m"], ch["L"]
    exps = ch["exps"]
    phi = cyclotomic_poly(L)
    deg = len(phi) - 1
    step_m, step_q = L // m, L // q
    mult_ok = deg == ch["phi_L"]
    mult_ok &= (exps[q - 1] == 0) if ch["parity_a"] == 0 else (2 * exps[q - 1] == m)
    for a in range(q):
        for b in range(q):
            ea, eb, eab = exps[a], exps[b], exps[(a * b) % q]
            if ea is None or eb is None:
                mult_ok &= eab is None
            else:
                mult_ok &= eab == (ea + eb) % m
    v = [0] * L
    for a in range(1, q):
        if exps[a] is not None:
            v[exps[a] * step_m % L] += 1
    orth_ok = all(c == 0 for c in reduce_mod(v, phi))
    tau = [0] * L
    for a in range(1, q):
        if exps[a] is not None:
            tau[(exps[a] * step_m + a * step_q) % L] += 1
    norm = [sum(tau[r] * tau[(r - u) % L] for r in range(L)) for u in range(L)]
    nr = reduce_mod(norm, phi)
    gauss_ok = nr[0] == q and all(c == 0 for c in nr[1:])
    shift_ok = True
    for b in range(q):
        w = [0] * L
        for a in range(1, q):
            if exps[a] is not None:
                w[(exps[a] * step_m + ((a * b) % q) * step_q) % L] += 1
        if exps[b] is not None:
            rot = ((m - exps[b]) % m) * step_m % L
            for u in range(L):
                w[(u + rot) % L] -= tau[u]
        shift_ok &= all(c == 0 for c in reduce_mod(w, phi))
    phq = cyclotomic_poly(q)
    ram_ok = len(phq) - 1 == euler_phi(q)
    for n in range(1, q + 1):
        v2 = [0] * q
        for a in range(1, q):
            if math.gcd(a, q) == 1:
                v2[(a * n) % q] += 1
        r2 = reduce_mod(v2, phq)
        d = q // math.gcd(q, n)
        expected = mobius(d) * (euler_phi(q) // euler_phi(d))
        ram_ok &= r2[0] == expected and all(c == 0 for c in r2[1:])
    return {
        "q": q, "order_m": m, "lcm_L": L, "phi_L_built": deg, "mult_hom_ok": int(mult_ok), "orthog_zero_ok": int(orth_ok),
        "gauss_norm_q_ok": int(gauss_ok), "shift_prim_ok": int(shift_ok), "ramanujan_ok": int(ram_ok),
        "norm_const_term": int(nr[0]), "max_abs_phi_coeff": int(max(abs(c) for c in phi)),
    }


# ---------------------------------------------------------------------------
# exact roots of unity as certified intervals at 2^-512 (Taylor with Lagrange remainder)
# ---------------------------------------------------------------------------
def zeta_iv(e: int, m: int) -> Tuple[Tuple[int, int], Tuple[int, int]]:
    """(Re, Im) enclosures of exp(2 pi i e / m)."""
    e %= m
    if e == 0:
        return (ONE, ONE), (0, 0)
    if 2 * e == m:
        return (-ONE, -ONE), (0, 0)
    if 4 * e == m:
        return (0, 0), (ONE, ONE)
    if 4 * e == 3 * m:
        return (0, 0), (-ONE, -ONE)
    if 2 * e > m:       # conjugate symmetry keeps |x| <= pi
        re, im = zeta_iv(m - e, m)
        return re, (-im[1], -im[0])
    x = s4.iv_mulfr(s4.PI, Fraction(2 * e, m))      # in (0, pi)
    eps = 2                # stop once the next-term upper bound is <= 2 ulp (2^-512)
    cos_acc = (ONE, ONE)
    sin_acc = (0, 0)
    term = (ONE, ONE)      # x^k / k!
    k = 0
    while True:
        k += 1
        term = s4.iv_div_pos_int(s4.iv_mul(term, x), k)
        if term[1] <= eps and k > 8:
            # every omitted Taylor term / Lagrange remainder has degree >= k and x < k/2 here, so it is bounded by this term
            rem = term[1]
            cos_acc = (cos_acc[0] - rem, cos_acc[1] + rem)
            sin_acc = (sin_acc[0] - rem, sin_acc[1] + rem)
            break
        sgn_pos = ((k // 2) % 2 == 0)
        if k % 2 == 0:
            cos_acc = s4.iv_add(cos_acc, term) if sgn_pos else s4.iv_sub(cos_acc, term)
        else:
            sin_acc = s4.iv_add(sin_acc, term) if sgn_pos else s4.iv_sub(sin_acc, term)
    return cos_acc, sin_acc


def char_value_tables(chars: List[Dict[str, Any]]) -> List[List[Any]]:
    """tab[ci][r] = (Re_iv, Im_iv) or None, plus enclosure sanity checks cos^2 + sin^2 contains 1."""
    out: List[List[Any]] = []
    for ch in chars:
        q, m = ch["q"], ch["m"]
        zs = {e: zeta_iv(e, m) for e in range(m)}
        for e, (c, s) in zs.items():
            c2 = s4.iv_mul(c, c)
            s2 = s4.iv_mul(s, s)
            tot = s4.iv_add(c2, s2)
            assert tot[0] <= ONE <= tot[1] and tot[1] - tot[0] < (1 << 40), (q, m, e)
            assert c[1] - c[0] < (1 << 20) and s[1] - s[0] < (1 << 20)
        out.append([None if ch["exps"][r] is None else zs[ch["exps"][r]] for r in range(q)])
    return out


# ---------------------------------------------------------------------------
# prime-power sums grouped by residue class mod q
# ---------------------------------------------------------------------------
def prime_class_sums() -> Tuple[Dict[int, List[List[List[int]]]], Dict[str, Any]]:
    """acc[q][r][d] = [lo, hi] of sum_{p^m = r (mod q)} Lambda(p^m) p^{-m/2} g_d(ln p^m)  (2^-512)."""
    assert s4.ln_int_iv(NMAX_PP + 1)[0] * H_DEN >= (s4.D_MAX + 2) * ONE
    primes = s4.sieve(NMAX_PP)
    acc = {q: [[[0, 0] for _ in range(N_LAGS)] for _ in range(q)] for q in MODULI}
    S = ONE
    two_S = 2 * S

    def b3_floor(W: int) -> int:
        if W >= two_S:
            return 0
        if W >= S:
            return ((two_S - W) ** 3) // (6 * S * S)
        return (4 * S ** 3 - 6 * S * W * W + 3 * W ** 3) // (6 * S * S)

    def b3_ceil(W: int) -> int:
        if W >= two_S:
            return 0
        if W >= S:
            return s4.cdiv((two_S - W) ** 3, 6 * S * S)
        return s4.cdiv(4 * S ** 3 - 6 * S * W * W + 3 * W ** 3, 6 * S * S)

    n_pp = 0
    for p in primes:
        lnp = s4.ln_int_iv(p)
        pk, m = p, 1
        while pk <= NMAX_PP:
            n_pp += 1
            lnn = (m * lnp[0], m * lnp[1])
            u0, u1 = H_DEN * lnn[0], H_DEN * lnn[1]
            r0 = math.isqrt(pk << (2 * SH))
            r1 = r0 if r0 * r0 == (pk << (2 * SH)) else r0 + 1
            isq = ((S * S) // r1, s4.cdiv(S * S, r0))
            base = s4.iv_mul(lnp, isq)                 # Lambda(p^m) = ln p
            for d in range(max(0, (u0 >> SH) - 2), min(s4.D_MAX, (u1 >> SH) + 2) + 1):
                v0, v1 = u0 - d * S, u1 - d * S
                if v0 >= two_S or v1 <= -two_S:
                    continue
                av0, av1 = abs(v0), abs(v1)
                w1 = max(av0, av1)
                w0 = 0 if v0 <= 0 <= v1 else min(av0, av1)
                t = s4.iv_mul(base, (b3_floor(w1), b3_ceil(w0)))
                t = (t[0] // H_DEN, s4.cdiv(t[1], H_DEN))
                for q in MODULI:
                    r = pk % q
                    if math.gcd(r, q) == 1:
                        cell = acc[q][r][d]
                        cell[0] += t[0]
                        cell[1] += t[1]
            pk *= p
            m += 1
    return acc, {"max_prime_power": int(NMAX_PP), "n_prime_powers": int(n_pp), "n_primes": len(primes)}


def build_complex_lags(chars: List[Dict[str, Any]]) -> Tuple[List[Dict[str, Any]], Dict[str, Any]]:
    """Per character: A and B_pos lag enclosures at 2^-384 (d = 0..131, padded to LAG_STRIDE)."""
    t0 = time.perf_counter_ns()
    ep = s4.build_y_powers()
    Z = s4.build_Z_tables(ep)
    S3 = {a: s4.hurwitz_iv(3, a) for a in (0, 1)}
    S4 = {a: s4.hurwitz_iv(4, a) for a in (0, 1)}
    chk = s4.check_hurwitz_pi4()
    arch = {a: s4.arch_lags_iv(a, Z, S3[a], S4[a]) for a in (0, 1)}
    tabs = char_value_tables(chars)
    acc, pp_info = prime_class_sums()
    lnpi = s4.ln_pi_iv()
    out: List[Dict[str, Any]] = []
    for ch, tab in zip(chars, tabs):
        q, a = ch["q"], ch["parity_a"]
        cond_iv = s4.iv_sub(s4.ln_int_iv(q), lnpi)
        A_lags, B_lags = [], []
        for d in range(N_LAGS):
            sre = (0, 0)
            sim = (0, 0)
            for r in range(q):
                if tab[r] is None:
                    continue
                cell = (acc[q][r][d][0], acc[q][r][d][1])
                if cell == (0, 0):
                    continue
                (c_re, c_im) = tab[r]
                sre = s4.iv_add(sre, s4.iv_mul(c_re, cell))
                sim = s4.iv_add(sim, s4.iv_mul(c_im, cell))
            g0 = s4.H_FR * s4.b3_exact(d)
            w = arch[a][d]
            if g0 != 0:
                w = s4.iv_add(w, s4.iv_mulfr(cond_iv, g0))
            w = s4.iv_sub(w, sre)
            A_lags.append(s4.to_out(w))
            b = (-sim[1], -sim[0])
            if d == 0:
                assert b == (0, 0)
            B_lags.append(s4.to_out(b))
        pad = [(0, 0)] * (LAG_STRIDE - N_LAGS)
        out.append({"q": q, "A": A_lags + pad, "B": B_lags + pad})
    diag = {
        "hurwitz_pi4_check": chk,
        "prime_power_info": pp_info,
        "euler_maclaurin": {"Mz": s4.MZ, "bracket_rule": "alternating-sign remainder between 0 and first omitted term"},
        "geometric_tail": {"M0": s4.M0, "rule": "tail <= 7 * y^M0 with y^4 <= 6/7 verified at run time"},
        "assembly_wall_ms": int((time.perf_counter_ns() - t0) // 1_000_000),
    }
    return out, diag


# ---------------------------------------------------------------------------
# kernel B structs
# ---------------------------------------------------------------------------
S1024_DTYPE = s4.S1024_DTYPE
S5_OUT_DTYPE = np.dtype(
    [
        ("piv", "<u8", (MAX_DIM, 16)), ("rho", "<u8", (MAX_DIM, 16)),
        ("min_piv", "<u8", (16,)), ("rho_max", "<u8", (16,)), ("max_width_re", "<u8", (16,)),
        ("max_width_im", "<u8", (16,)), ("max_abs_b_mid", "<u8", (16,)), ("shift", "<u8", (16,)),
        ("min_margin", "<u8", (32,)), ("margin_bits", "<i4", (MAX_DIM,)),
        ("dim", "<u4"), ("sym_err", "<u4"), ("box_err", "<u4"), ("imdiag_err", "<u4"), ("b_nonzero", "<u4"),
        ("pd_point", "<u4"), ("pd_cert", "<u4"), ("ovf", "<u4"), ("res_fail_rows", "<u4"),
        ("pad", "<u4", (3,)),
    ],
    align=True,
)
assert S5_OUT_DTYPE.itemsize == 128 * (2 * MAX_DIM + 6) + 256 + 4 * MAX_DIM + 48


class ParamsS5(ctypes.Structure):
    _fields_ = [
        ("alo_lag", ctypes.c_void_p), ("ahi_lag", ctypes.c_void_p), ("blo_lag", ctypes.c_void_p), ("bhi_lag", ctypes.c_void_p),
        ("dims", ctypes.c_void_p),
        ("alo", ctypes.c_void_p), ("ahi", ctypes.c_void_p), ("blo", ctypes.c_void_p), ("bhi", ctypes.c_void_p),
        ("cre", ctypes.c_void_p), ("cim", ctypes.c_void_p), ("fre", ctypes.c_void_p), ("fim", ctypes.c_void_p),
        ("shifts", ctypes.c_void_p), ("marg", ctypes.c_void_p), ("out", ctypes.c_void_p),
        ("n_jobs", ctypes.c_uint32), ("pad", ctypes.c_uint32),
    ]


words_to_int = s4.words_to_int
ints_to_arr = s4.ints_to_arr


def u2048_from_words(w: Any) -> int:
    u = 0
    for k in range(32):
        u |= int(w[k]) << (64 * k)
    return u - (1 << 2048) if (u >> 2047) else u


def build_jobs(lag_sets: List[Dict[str, Any]]) -> List[Dict[str, Any]]:
    jobs: List[Dict[str, Any]] = []
    for ls, ch in zip(lag_sets, CHARS):
        for n in DIMS:
            jobs.append({
                "label": f"chi_q{ch['q']}_m{ch['m']}_N{n}", "q": ch["q"], "order_m": ch["m"], "parity_a": ch["parity_a"],
                "dim": n, "A": ls["A"], "B": ls["B"], "control": False,
            })
    # negative controls (NOT part of the 24 operators): the certifier must REJECT both
    base = lag_sets[0]
    a_bad = [(lo, hi) for lo, hi in base["A"]]
    a_bad[0] = (a_bad[0][0] - (1 << 383), a_bad[0][1] - (1 << 383))          # diagonal pushed down by 1/2: indefinite
    jobs.append({"label": "NEGCTRL_diag_minus_half_chi_q5_N64", "q": 5, "order_m": 4, "parity_a": 1, "dim": 64,
                 "A": a_bad, "B": base["B"], "control": True})
    b_wide = [(0, 0)] + [(-(1 << 384), (1 << 384))] * (LAG_STRIDE - 1)          # B boxes of width 2: Gershgorin shift kills positivity
    jobs.append({"label": "NEGCTRL_wide_B_box_chi_q5_N64", "q": 5, "order_m": 4, "parity_a": 1, "dim": 64,
                 "A": base["A"], "B": b_wide, "control": True})
    return jobs


# ---------------------------------------------------------------------------
# exact Python replay of the kernel's integer semantics (unbounded int)
# ---------------------------------------------------------------------------
def replay_job(args: Tuple[List[Tuple[int, int]], List[Tuple[int, int]], int]) -> Dict[str, Any]:
    A, B, dim = args
    S = 1 << 384
    al = [x[0] for x in A]; ah = [x[1] for x in A]
    bl = [x[0] for x in B]; bh = [x[1] for x in B]
    Alo = [[0] * dim for _ in range(dim)]; Ahi = [[0] * dim for _ in range(dim)]
    Blo = [[0] * dim for _ in range(dim)]; Bhi = [[0] * dim for _ in range(dim)]
    for i in range(dim):
        for j in range(dim):
            d = abs(i - j)
            Alo[i][j], Ahi[i][j] = al[d], ah[d]
            if i == j:
                Blo[i][j] = Bhi[i][j] = 0
            elif i > j:
                Blo[i][j], Bhi[i][j] = bl[d], bh[d]
            else:
                Blo[i][j], Bhi[i][j] = -bh[d], -bl[d]
    box = sym = 0
    for i in range(dim):
        for j in range(dim):
            if Ahi[i][j] < Alo[i][j] or Bhi[i][j] < Blo[i][j]:
                box += 1
            bad = 0
            if Alo[i][j] != Alo[j][i] or Ahi[i][j] != Ahi[j][i]:
                bad = 1
            if Blo[i][j] != -Bhi[j][i] or Bhi[i][j] != -Blo[j][i]:
                bad = 1
            if i == j and (Blo[i][j] != 0 or Bhi[i][j] != 0):
                bad = 1
            sym += bad
    Cre = [[0] * dim for _ in range(dim)]; Cim = [[0] * dim for _ in range(dim)]
    rho: List[int] = []
    mwr = mwi = mab = 0
    bnz = 0
    for i in range(dim):
        r = 0
        for j in range(dim):
            wa = Ahi[i][j] - Alo[i][j]
            wb = Bhi[i][j] - Blo[i][j]
            r += ((wa + 1) >> 1) + ((wb + 1) >> 1)
            Cre[i][j] = Alo[i][j] + (wa >> 1)
            if j < i:
                bm = Blo[i][j] + (wb >> 1)
            elif j > i:
                wm = Bhi[j][i] - Blo[j][i]
                bm = -(Blo[j][i] + (wm >> 1))
            else:
                bm = 0
            Cim[i][j] = bm
            mwr = max(mwr, wa); mwi = max(mwi, wb)
            if bm != 0:
                bnz += 1
            mab = max(mab, abs(bm))
        rho.append(r)
        Cre[i][i] -= r
    rho_max = max(rho)
    Fre = [row[:] for row in Cre]; Fim = [row[:] for row in Cim]
    for i in range(dim):
        Fre[i][i] -= (1 << SHIFT_BITS)
    piv: List[int] = []
    ok = 1
    for k in range(dim):
        dk = Fre[k][k]
        if dk <= 0:
            ok = 0
            break
        piv.append(dk)
        for i in range(k + 1, dim):
            Fre[i][k] = (Fre[i][k] * S) // dk
            Fim[i][k] = (Fim[i][k] * S) // dk
        for i in range(k + 1, dim):
            ui, vi = Fre[i][k], Fim[i][k]
            for j in range(k + 1, i + 1):
                uj, vj = Fre[j][k], Fim[j][k]
                t1 = ((ui * uj) >> 384) + ((vi * vj) >> 384)
                Fre[i][j] -= (t1 * dk) >> 384
                if i != j:
                    t2 = ((vi * uj) >> 384) - ((ui * vj) >> 384)
                    Fim[i][j] -= (t2 * dk) >> 384
    min_piv = min(piv) if piv else 0
    margins: List[int] = []
    imd = 0
    fails = dim
    if ok:
        unit = 1 << 256
        lu = [[(unit if i == k else (Fre[i][k] >> 128 if k < i else 0)) for k in range(dim)] for i in range(dim)]
        lv = [[(0 if i == k else (Fim[i][k] >> 128 if k < i else 0)) for k in range(dim)] for i in range(dim)]
        zu = [[lu[i][k] * piv[k] for k in range(dim)] for i in range(dim)]
        zv = [[lv[i][k] * piv[k] for k in range(dim)] for i in range(dim)]
        for i in range(dim):
            rii = 0
            sa = 0
            for j in range(dim):
                kmax = min(i, j)
                accr = acci = 0
                zui, zvi = zu[i], zv[i]
                luj, lvj = lu[j], lv[j]
                for k in range(kmax + 1):
                    accr += zui[k] * luj[k] + zvi[k] * lvj[k]
                    acci += zvi[k] * luj[k] - zui[k] * lvj[k]
                rr = (Cre[i][j] << 512) - accr
                ri = (Cim[i][j] << 512) - acci
                if j == i:
                    rii = rr
                    if ri != 0:
                        imd += 1
                else:
                    sa += abs(rr) + abs(ri)
            margins.append(rii - sa)
        fails = sum(1 for m_ in margins if m_ <= 0)
    pd_cert = 1 if (fails == 0 and sym == 0 and box == 0 and imd == 0 and ok) else 0
    return {
        "piv": piv + [0] * (MAX_DIM - len(piv)), "rho": rho + [0] * (MAX_DIM - dim), "min_piv": min_piv, "rho_max": rho_max,
        "max_width_re": mwr, "max_width_im": mwi, "max_abs_b_mid": mab, "b_nonzero": bnz, "pd_point": ok, "pd_cert": pd_cert,
        "margins": margins, "res_fail": fails, "sym": sym, "box": box, "imdiag": imd,
    }


def compare_with_replay(jobs: List[Dict[str, Any]], gpu_out: np.ndarray, workers: int = 8) -> Tuple[List[Dict[str, Any]], int, int]:
    from concurrent.futures import ProcessPoolExecutor
    args = [(j["A"], j["B"], j["dim"]) for j in jobs]
    with ProcessPoolExecutor(max_workers=workers) as ex:
        reps = list(ex.map(replay_job, args, chunksize=1))
    mism = 0
    n_checks = 0
    for j, rep, g in zip(jobs, reps, gpu_out):
        dim = j["dim"]
        checks = [
            [words_to_int(g["piv"][k]) for k in range(MAX_DIM)] == rep["piv"],
            [words_to_int(g["rho"][k]) for k in range(MAX_DIM)] == rep["rho"],
            words_to_int(g["min_piv"]) == rep["min_piv"], words_to_int(g["rho_max"]) == rep["rho_max"],
            words_to_int(g["max_width_re"]) == rep["max_width_re"], words_to_int(g["max_width_im"]) == rep["max_width_im"],
            words_to_int(g["max_abs_b_mid"]) == rep["max_abs_b_mid"], words_to_int(g["shift"]) == (1 << SHIFT_BITS),
            int(g["b_nonzero"]) == rep["b_nonzero"], int(g["pd_point"]) == rep["pd_point"], int(g["pd_cert"]) == rep["pd_cert"],
            int(g["res_fail_rows"]) == rep["res_fail"], int(g["sym_err"]) == rep["sym"], int(g["box_err"]) == rep["box"],
            int(g["imdiag_err"]) == rep["imdiag"], int(g["ovf"]) == 0, int(g["dim"]) == dim,
            [int(x) for x in g["margin_bits"][:dim]] == ([(-1 if m_ < 0 else 1) * abs(m_).bit_length() for m_ in rep["margins"]] if rep["margins"] else [0] * dim),
            (u2048_from_words(g["min_margin"]) == min(rep["margins"])) if rep["margins"] else True,
        ]
        n_checks += len(checks)
        mism += sum(1 for c in checks if not c)
    return reps, mism, n_checks


# ---------------------------------------------------------------------------
# build / GPU / CPU
# ---------------------------------------------------------------------------
def compile_binaries() -> Dict[str, Any]:
    BIN_DIR.mkdir(parents=True, exist_ok=True)
    cpu_cmd = ["g++", "-O3", "-Wall", "-Wextra", "-Werror", "-std=c++17", "-DBB_HOST_MAIN", "-x", "c++", str(KERNEL_SRC), "-o", str(S5_CPU_EXE)]
    gpu_cmd = [HIP_CLANG, "-x", "hip", "--offload-device-only", "--offload-arch=gfx1100", "-nogpulib", "-nogpuinc", "-O3",
               "-Wall", "-Wextra", "-Werror", str(KERNEL_SRC), "-o", str(S5_HSACO)]
    r1 = subprocess.run(cpu_cmd, capture_output=True, text=True)
    r2 = subprocess.run(gpu_cmd, capture_output=True, text=True)
    assert r1.returncode == 0, r1.stderr
    assert r2.returncode == 0, r2.stderr
    return {"cpu": " ".join(cpu_cmd[:7]) + " ...", "gpu": "clang++ -x hip --offload-device-only --offload-arch=gfx1100 -nogpulib -nogpuinc -O3 -Wall -Wextra -Werror",
            "warnings_cpu": len(r1.stderr.strip()), "warnings_gpu": len(r2.stderr.strip())}


def run_gpu_cpu(jobs: List[Dict[str, Any]], specs: np.ndarray) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray, Dict[str, Any]]:
    from gpu_driver import GpuSlotLease, HipRuntimeBB   # shared-slot protocol (acquired BEFORE amdhip64 loads)
    nj = len(jobs)
    flat = lambda key, idx: [v[idx] for j in jobs for v in j[key]]
    alo, ahi = ints_to_arr(flat("A", 0)), ints_to_arr(flat("A", 1))
    blo, bhi = ints_to_arr(flat("B", 0)), ints_to_arr(flat("B", 1))
    dims = np.array([j["dim"] for j in jobs], dtype=np.uint32)
    shifts = ints_to_arr([1 << SHIFT_BITS for _ in jobs])
    gpu_out = np.zeros(nj, dtype=S5_OUT_DTYPE)
    gpu_cyc = np.zeros(len(specs), dtype=S5_CYCLO_OUT_DTYPE)
    info: Dict[str, Any] = {}
    with GpuSlotLease(
        who="Antigravity (s5-complex-herm256)",
        what="Summit5 complex Hermitian Barner-Weil S1024 exact 2048-bit Gershgorin residual certifier, 24 operators N=64/96/128 (128D..256D real) + cyclotomic Gauss norms",
        evidence=str(RECEIPT_PATH),
    ) as lease:
        hip = HipRuntimeBB(S5_HSACO)
        info["device"] = hip.device_name
        bufs: List[Any] = []

        def up(arr: np.ndarray) -> ctypes.c_void_p:
            p = hip.malloc(arr.nbytes); hip.h2d(p, arr); bufs.append(p); return p

        def empty(nbytes: int) -> ctypes.c_void_p:
            p = hip.malloc(nbytes); hip.memset(p, 0, nbytes); bufs.append(p); return p

        d_specs = up(specs)
        d_cyc = empty(gpu_cyc.nbytes)
        wall0 = hip.launch_sync("k_s5_cyclotomic_gauss", len(specs) * 256, ParamsS5Cyclo(d_specs, d_cyc))
        hip.d2h(gpu_cyc, d_cyc)
        d_al, d_ah, d_bl, d_bh, d_dm, d_sh = up(alo), up(ahi), up(blo), up(bhi), up(dims), up(shifts)
        elem = 128 * 128 * 128
        mats = [empty(nj * elem) for _ in range(8)]
        d_marg = empty(nj * 128 * 256)
        d_out = empty(gpu_out.nbytes)
        pr = ParamsS5(d_al, d_ah, d_bl, d_bh, d_dm, *mats, d_sh, d_marg, d_out, nj, 0)
        wall_us = hip.launch_sync("k_s5_complex_hermitian_gershgorin", nj * 256, pr)
        hip.d2h(gpu_out, d_out)
        for p in bufs:
            hip.free(p)
        hip.close()
        info["gpu_launches"] = 2
        info["gpu_cyclotomic_wall_us"] = int(wall0)
        info["gpu_kernel_wall_us"] = int(wall_us)
        lease.set_outcome("completed", f"2 launches: cyclotomic {wall0} us, Hermitian certifier {wall_us} us GPU wall")
    with tempfile.TemporaryDirectory() as tmpd:
        tp = Path(tmpd)
        files = {}
        for nm, arr in (("al", alo), ("ah", ahi), ("bl", blo), ("bh", bhi), ("dm", dims), ("sh", shifts)):
            files[nm] = tp / f"{nm}.bin"
            files[nm].write_bytes(arr.tobytes())
        (tp / "sp.bin").write_bytes(specs.tobytes())
        t_cpu0 = time.perf_counter_ns()
        subprocess.run([str(S5_CPU_EXE), "cyclo", str(tp / "sp.bin"), str(tp / "cyc.bin")], check=True)
        subprocess.run([str(S5_CPU_EXE), "herm", str(nj), str(files["al"]), str(files["ah"]), str(files["bl"]), str(files["bh"]),
                        str(files["dm"]), str(files["sh"]), str(tp / "out.bin")], check=True)
        info["cpu_wall_ms"] = int((time.perf_counter_ns() - t_cpu0) // 1_000_000)
        cpu_out = np.frombuffer((tp / "out.bin").read_bytes(), dtype=S5_OUT_DTYPE).copy()
        cpu_cyc = np.frombuffer((tp / "cyc.bin").read_bytes(), dtype=S5_CYCLO_OUT_DTYPE).copy()
    return gpu_out, cpu_out, gpu_cyc, cpu_cyc, info


def export_lean_lags(lag_sets: List[Dict[str, Any]]) -> None:
    """Exact box data for the Lean concrete certificates: lags d = 0..15 (ints, scale 2^-384) of chi_5, chi_7, chi_9, chi_11."""
    ex: Dict[str, Any] = {}
    for ls in lag_sets:
        if ls["q"] in (5, 7, 9, 11):
            ex[f"chi_{ls['q']}"] = {
                "q": ls["q"], "scale_bits": OUT_SH,
                "A_lo": [ls["A"][d][0] for d in range(LEAN_LAG_COUNT)], "A_hi": [ls["A"][d][1] for d in range(LEAN_LAG_COUNT)],
                "B_lo": [ls["B"][d][0] for d in range(LEAN_LAG_COUNT)], "B_hi": [ls["B"][d][1] for d in range(LEAN_LAG_COUNT)],
            }
    SCRATCH_LAGS.parent.mkdir(parents=True, exist_ok=True)
    SCRATCH_LAGS.write_text(json.dumps(ex), encoding="utf-8")


# ---------------------------------------------------------------------------
# LEAN_BRIDGE_BEGIN -- exact integer certificate search + Lean concrete emitter for the 4 embedded 6x6 complex Hermitian boxes
# (exact ints / Fractions only; the same code produced lean/Summit5ComplexHermitianBoxBridgeVerify.lean)
# ---------------------------------------------------------------------------
LAG_SCALE_BITS = 384
Mat = List[List[int]]


def cdiv(a: int, b: int) -> int:
    return -((-a) // b)


def rnd_frac(fr: Fraction) -> int:
    """round half up to an integer (exact)."""
    return (2 * fr.numerator + fr.denominator) // (2 * fr.denominator)


def _pos_to_toeplitz_sym(lst: List[int], n: int) -> Mat:
    return [[lst[abs(j - k)] for k in range(n)] for j in range(n)]


def coarse_box(rec: Dict[str, Any], n: int, T: int, idx: Optional[List[int]] = None) -> Tuple[Mat, Mat, Mat, Mat]:
    """Outward rounding to scale 2^-T of the principal submatrix on index set idx (default 0..n-1).
    Entry (a, b) uses lag d = idx[a] - idx[b]:  A(|d|) (symmetric); B(d) = B_pos[d] for d > 0,
    B(-d) = -B_pos[d] (lo = -hi_pos, hi = -lo_pos), B(0) = [0,0]."""
    sh = rec.get("scale_bits", LAG_SCALE_BITS) - T
    assert sh > 0
    if idx is None:
        idx = list(range(n))
    assert len(idx) == n

    def fl(e: int) -> int:
        return e >> sh

    def ce(e: int) -> int:
        return -((-e) >> sh)

    A_lo = [[fl(rec["A_lo"][abs(idx[a] - idx[b])]) for b in range(n)] for a in range(n)]
    A_hi = [[ce(rec["A_hi"][abs(idx[a] - idx[b])]) for b in range(n)] for a in range(n)]
    B_lo = [[0] * n for _ in range(n)]
    B_hi = [[0] * n for _ in range(n)]
    for a in range(n):
        for b in range(n):
            d = idx[a] - idx[b]
            if d > 0:
                B_lo[a][b] = fl(rec["B_lo"][d])
                B_hi[a][b] = ce(rec["B_hi"][d])
            elif d < 0:
                B_lo[a][b] = -ce(rec["B_hi"][-d])
                B_hi[a][b] = -fl(rec["B_lo"][-d])
    return A_lo, A_hi, B_lo, B_hi

# ----------------------------------------------------------------------------------------------
# certificate construction
# ----------------------------------------------------------------------------------------------
def _cx_mul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def _cx_conj(a):
    return (a[0], -a[1])


def _round_pivot(D: Fraction) -> int:
    """nearest integer to sqrt(D) (D > 0)."""
    f = D.numerator // D.denominator
    p = isqrt(f)
    # compare p^2, (p+1)^2 against D
    if (p + 1) * (p + 1) - D < D - p * p:
        p += 1
    return p


def _err_feedback_factor(T0: List[List[Tuple[Fraction, Fraction]]], n: int):
    """Integer Gaussian factor rows w_r (r < n) with d_r = 1, built with error feedback:
       pivot p_r = round(sqrt(Re R_rr)), w_r(i) = round(R_ir / p_r) (componentwise), R -= w w^*.
       Returns (U, V) with U[r][i] = Re w_r(i), V[r][i] = Im w_r(i), or None if a pivot is < 1."""
    R = [[T0[i][j] for j in range(n)] for i in range(n)]
    U = [[0] * n for _ in range(n)]
    V = [[0] * n for _ in range(n)]
    for r in range(n):
        D = R[r][r][0]
        if D < 1:
            return None
        p = _round_pivot(D)
        if p < 1:
            return None
        U[r][r] = p
        V[r][r] = 0
        for i in range(r + 1, n):
            U[r][i] = rnd_frac(R[i][r][0] / p)
            V[r][i] = rnd_frac(R[i][r][1] / p)
        for i in range(r + 1, n):
            wi = (U[r][i], V[r][i])
            for j in range(r + 1, n):
                wj = (U[r][j], V[r][j])
                prod = _cx_mul(wi, _cx_conj(wj))
                R[i][j] = (R[i][j][0] - prod[0], R[i][j][1] - prod[1])
        # the (r, r) pivot row/column is finished; entries R[r][*] are NOT used again
        R[r][r] = (Fraction(0), Fraction(0))
    return U, V


def _gram(U: Mat, V: Mat, d: List[int], n: int) -> Tuple[Mat, Mat]:
    """Re P_ij = sum_r d_r (u_ri u_rj + v_ri v_rj),  Im P_ij = sum_r d_r (v_ri u_rj - u_ri v_rj)."""
    Gre = [[sum(d[r] * (U[r][i] * U[r][j] + V[r][i] * V[r][j]) for r in range(n)) for j in range(n)] for i in range(n)]
    Gim = [[sum(d[r] * (V[r][i] * U[r][j] - U[r][i] * V[r][j]) for r in range(n)) for j in range(n)] for i in range(n)]
    return Gre, Gim


def make_cert(A_lo: Mat, A_hi: Mat, B_lo: Mat, B_hi: Mat, n: int, T: int,
              sigmas: Optional[List[int]] = None) -> Dict[str, Any]:
    """All-integer data satisfying, EXACTLY, the witness equations consumed by Lean (see module docstring).
    Raises RuntimeError if no sigma in the search list yields a valid certificate."""
    A_mid = [[A_lo[i][j] + ((A_hi[i][j] - A_lo[i][j]) >> 1) for j in range(n)] for i in range(n)]
    B_mid = [[B_lo[i][j] + ((B_hi[i][j] - B_lo[i][j]) >> 1) for j in range(n)] for i in range(n)]
    EA = [[cdiv(A_hi[i][j] - A_lo[i][j], 2) for j in range(n)] for i in range(n)]
    EB = [[cdiv(B_hi[i][j] - B_lo[i][j], 2) for j in range(n)] for i in range(n)]
    rho = [sum(EA[i]) + sum(EB[i]) for i in range(n)]
    if sigmas is None:
        sigmas = []
        for k in range(0, T + 8):
            for m in (1, 3):
                sigmas.append(m << k)
        sigmas = sorted(set(sigmas))
    last_err = "no sigma tried"
    for sigma in sigmas:
        T0 = [[None] * n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                re = Fraction(A_mid[i][j] + A_mid[j][i], 2) - (rho[i] + sigma if i == j else 0)
                im = Fraction(B_mid[i][j] - B_mid[j][i], 2)
                T0[i][j] = (re, im)
        fac = _err_feedback_factor(T0, n)
        if fac is None:
            last_err = "pivot < 1 at sigma=%d" % sigma
            continue
        U, V = fac
        d = [1] * n
        Gre, Gim = _gram(U, V, d, n)
        h = [A_mid[i][i] - Gre[i][i] for i in range(n)]
        if any(x < 0 for x in h):
            last_err = "h < 0 at sigma=%d" % sigma
            continue
        A_M = [[Gre[i][j] + (h[i] if i == j else 0) for j in range(n)] for i in range(n)]
        B_M = [[Gim[i][j] for j in range(n)] for i in range(n)]
        E_re = [[max(A_hi[i][j] - A_M[i][j], A_M[i][j] - A_lo[i][j]) for j in range(n)] for i in range(n)]
        E_im = [[max(B_hi[i][j] - B_M[i][j], B_M[i][j] - B_lo[i][j]) for j in range(n)] for i in range(n)]
        tau = [sum(E_re[i]) + sum(E_im[i]) + sum(E_re[r][i] for r in range(n)) + sum(E_im[r][i] for r in range(n))
               for i in range(n)]
        mu = [2 * h[i] - tau[i] - 2 for i in range(n)]
        if any(x < 0 for x in mu):
            last_err = "mu < 0 at sigma=%d" % sigma
            continue
        SL_re = [[A_lo[i][j] - (A_M[i][j] - E_re[i][j]) for j in range(n)] for i in range(n)]
        SH_re = [[(A_M[i][j] + E_re[i][j]) - A_hi[i][j] for j in range(n)] for i in range(n)]
        SL_im = [[B_lo[i][j] - (B_M[i][j] - E_im[i][j]) for j in range(n)] for i in range(n)]
        SH_im = [[(B_M[i][j] + E_im[i][j]) - B_hi[i][j] for j in range(n)] for i in range(n)]
        return {
            "n": n, "scale_bits": T, "sigma": sigma,
            "A_Lo": A_lo, "A_Hi": A_hi, "B_Lo": B_lo, "B_Hi": B_hi,
            "A_M": A_M, "B_M": B_M, "E_re": E_re, "E_im": E_im,
            "SL_re": SL_re, "SH_re": SH_re, "SL_im": SL_im, "SH_im": SH_im,
            "d": d, "h": h, "mu": mu, "tau": tau, "U": U, "V": V,
        }
    raise RuntimeError("no complex Gershgorin/Gram certificate found (%s)" % last_err)


# ----------------------------------------------------------------------------------------------
# exact re-verification (mirrors the Lean checker on the 2n x 2n block data)
# ----------------------------------------------------------------------------------------------
def _blk(TL: Mat, TR: Mat, BL: Mat, BR: Mat) -> Mat:
    top = [TL[i] + TR[i] for i in range(len(TL))]
    bot = [BL[i] + BR[i] for i in range(len(BL))]
    return top + bot


def _neg(M: Mat) -> Mat:
    return [[-v for v in r] for r in M]


def selfcheck(c: Dict[str, Any], samples: int = 400, seed: int = 5) -> Dict[str, Any]:
    n = c["n"]
    U, V, d, h, mu = c["U"], c["V"], c["d"], c["h"], c["mu"]
    # block data exactly as the Lean checker builds it
    Lo = _blk(c["A_Lo"], _neg(c["B_Hi"]), c["B_Lo"], c["A_Lo"])
    Hi = _blk(c["A_Hi"], _neg(c["B_Lo"]), c["B_Hi"], c["A_Hi"])
    M = _blk(c["A_M"], _neg(c["B_M"]), c["B_M"], c["A_M"])
    E = _blk(c["E_re"], c["E_im"], c["E_im"], c["E_re"])
    SL = _blk(c["SL_re"], c["SH_im"], c["SL_im"], c["SL_re"])
    SH = _blk(c["SH_re"], c["SL_im"], c["SH_im"], c["SH_re"])
    N = 2 * n
    rowsG = [U[r] + V[r] for r in range(n)] + [[-v for v in V[r]] + U[r] for r in range(n)]
    dd = d + d
    hh = h + h
    mm = mu + mu
    # centre = gram + diag(h)
    for i in range(N):
        for j in range(N):
            g = sum(dd[r] * rowsG[r][i] * rowsG[r][j] for r in range(N)) + (hh[i] if i == j else 0)
            assert g == M[i][j], ("centre mismatch", i, j)
            assert E[i][j] >= 0 and SL[i][j] >= 0 and SH[i][j] >= 0
            assert (M[i][j] - E[i][j]) + SL[i][j] == Lo[i][j], ("lo", i, j)
            assert Hi[i][j] + SH[i][j] == M[i][j] + E[i][j], ("hi", i, j)
    assert all(x >= 0 for x in dd) and all(x >= 0 for x in mm)
    for i in range(N):
        tau = sum(E[i]) + sum(E[r][i] for r in range(N))
        assert 2 * hh[i] == tau + 2 + mm[i], ("margin", i)
    # M is Hermitian-structured: A_M symmetric, B_M antisymmetric (true for P + diag h)
    assert all(c["A_M"][i][j] == c["A_M"][j][i] and c["B_M"][i][j] == -c["B_M"][j][i] for i in range(n) for j in range(n))

    # random spot checks of the universal statement (ANY A,B in the box, no symmetry imposed)
    rng = random.Random(seed)

    def cq(A, B, x, y):
        s = 0
        for i in range(n):
            for j in range(n):
                s += x[i] * A[i][j] * x[j] + y[i] * A[i][j] * y[j] + y[i] * B[i][j] * x[j] - x[i] * B[i][j] * y[j]
        return s

    worst = None
    for t in range(samples):
        mode = t % 4
        if mode == 0:
            A = [[rng.randint(c["A_Lo"][i][j], c["A_Hi"][i][j]) for j in range(n)] for i in range(n)]
            B = [[rng.randint(c["B_Lo"][i][j], c["B_Hi"][i][j]) for j in range(n)] for i in range(n)]
        elif mode == 1:
            A = [[(c["A_Lo"][i][j] if rng.getrandbits(1) == 0 else c["A_Hi"][i][j]) for j in range(n)] for i in range(n)]
            B = [[(c["B_Lo"][i][j] if rng.getrandbits(1) == 0 else c["B_Hi"][i][j]) for j in range(n)] for i in range(n)]
        else:   # worst-case sign pattern against the test vector, entrywise
            A = B = None
        x = [rng.randint(-3, 3) for _ in range(n)]
        y = [rng.randint(-3, 3) for _ in range(n)]
        if not any(x) and not any(y):
            continue
        if A is None:
            # adversarial corner: pick each entry's bound minimising the form for this (x, y)
            A = [[None] * n for _ in range(n)]
            B = [[None] * n for _ in range(n)]
            for i in range(n):
                for j in range(n):
                    ca = x[i] * x[j] + y[i] * y[j]
                    A[i][j] = c["A_Lo"][i][j] if ca > 0 else c["A_Hi"][i][j]
                    cb = y[i] * x[j] - x[i] * y[j]
                    B[i][j] = c["B_Lo"][i][j] if cb > 0 else c["B_Hi"][i][j]
        q = cq(A, B, x, y)
        assert q >= 1, ("cquad_re < 1", q)
        worst = q if worst is None else min(worst, q)
    return {"witness_equations_exact": True, "spot_checks_ok": samples, "min_cquad_re_seen": worst}


# ----------------------------------------------------------------------------------------------
# Lean emission
# ----------------------------------------------------------------------------------------------
def lean_bpos(v: int) -> str:
    assert v >= 1
    s = "BPos.one"
    for b in bin(v)[3:]:
        s = f"(s5q{b} {s})"
    return s


def lean_sign(v: int) -> str:
    if v == 0:
        return "bsign_zero"
    if v > 0:
        return f"(s5p {lean_bpos(v)})"
    return f"(s5n {lean_bpos(-v)})"


def lean_vec(vals: List[int]) -> str:
    s = "BVec.vnil"
    for x in reversed(vals):
        s = f"(BVec.vcons {lean_sign(x)} {s})"
    return s


def lean_mat(rows: List[List[int]]) -> str:
    s = "BMat.mnil"
    for r in reversed(rows):
        s = f"(BMat.mcons {lean_vec(r)} {s})"
    return s


MAT_FIELDS = [("A_Lo", "A_Lo"), ("A_Hi", "A_Hi"), ("B_Lo", "B_Lo"), ("B_Hi", "B_Hi"), ("A_M", "A_M"), ("B_M", "B_M"),
              ("E_re", "E_re"), ("E_im", "E_im"), ("SL_re", "SL_re"), ("SH_re", "SH_re"), ("SL_im", "SL_im"),
              ("SH_im", "SH_im")]


def emit_lean_concrete(exports: List[Dict[str, Any]]) -> str:
    L: List[str] = []
    L.append("-- Concrete certificates GENERATED by `s5_lean_emit.py` (do not hand-edit).")
    L.append("-- Each box is the OUTWARD-rounded (floor / ceiling) integer enclosure, at scale 2^-T, of the true complex Hermitian")
    L.append("-- Barner-Weil matrix H = A + iB of the named family (principal submatrix on an index set, exact lags at scale 2^-384).")
    L.append("-- `BS5ComplexCert ... := rfl` is a decidable integer check (exact complex Gram residual + Gershgorin witnesses);")
    L.append("-- the universal theorem then covers EVERY pair of integer matrices (A, B) in the two boxes (no symmetry imposed)")
    L.append("-- and EVERY integer pair (x, y) with (x, y) != (0, 0): Re z*Hz >= 1 in units 2^-T, hence > 0.")
    L.append("-- Finite-width positivity says nothing about the zeros of L(s, chi); no route to RH or GRH is claimed.")
    L.append("")
    L.append("-- short literal aliases (definitionally BPos.x0 / BPos.x1 / bsign_nonneg_of (BBin.pos _) / its negation)")
    L.append("def s5q0 : BPos → BPos := BPos.x0")
    L.append("def s5q1 : BPos → BPos := BPos.x1")
    L.append("def s5p (p : BPos) : BSignPair := bsign_nonneg_of (BBin.pos p)")
    L.append("def s5n (p : BPos) : BSignPair := bsign_neg (bsign_nonneg_of (BBin.pos p))")
    L.append("")
    for ex in exports:
        c, ident = ex["cert"], ex["ident"]
        n = c["n"]
        L.append(f"-- {ident}: {ex['desc']} ; n = {n}, scale 2^-{c['scale_bits']}, sigma = {c['sigma']}")
        for key, nm in MAT_FIELDS:
            L.append(f"def {ident}_{nm} : BMat := {lean_mat(c[key])}")
        L.append(f"def {ident}_U : BMat := {lean_mat(c['U'])}")
        L.append(f"def {ident}_V : BMat := {lean_mat(c['V'])}")
        L.append(f"def {ident}_d : BVec := {lean_vec(c['d'])}")
        L.append(f"def {ident}_h : BVec := {lean_vec(c['h'])}")
        L.append(f"def {ident}_mu : BVec := {lean_vec(c['mu'])}")
        args = " ".join(f"{ident}_{nm}" for _, nm in MAT_FIELDS) + f" {ident}_d {ident}_h {ident}_mu {ident}_U {ident}_V"
        L.append(f"theorem {ident}_cert : BS5ComplexCert {args} := rfl")
        L.append(f"theorem {ident}_strict_pos_universal (A B : BMat) (x y : BVec)")
        L.append(f"    (hA : BS5InBox {ident}_A_Lo {ident}_A_Hi A) (hB : BS5InBox {ident}_B_Lo {ident}_B_Hi B)")
        L.append(f"    (hx : BSameVecLen {ident}_h x) (hy : BSameVecLen {ident}_h y)")
        L.append("    (hnz : ¬ (bvec_all_zero x ∧ bvec_all_zero y)) :")
        L.append("    bsign_le bsign_one (bs5_cquad_re A B x y) ∧ ¬ bsign_equiv (bs5_cquad_re A B x y) bsign_zero :=")
        L.append(f"  bs5_complex_hermitian_box_bridge_cert {args} A B x y")
        L.append(f"    {ident}_cert hA hB hx hy hnz")
        L.append("")
    return "\n".join(L) + "\n"


BANNED = [r"\bsorry\b", r"\baxiom\b", r"Mathlib", r"\bNat\.", r"\bInt\.", r"Classical", r"Quot\.sound", r"native_decide"]


def lean_banned_scan(text: str) -> List[str]:
    return [p for p in BANNED if re.search(p, text)]



DEFAULT_IDX = {6: [0, 4, 7, 9, 12, 15], 8: [0, 1, 5, 7, 8, 12, 14, 15]}
DEFAULT_FAMILIES = [
    ("s5_chi_5", "chi_5", "complex Dirichlet character mod 5"),
    ("s5_chi_7", "chi_7", "complex Dirichlet character mod 7"),
    ("s5_chi_9", "chi_9", "complex Dirichlet character mod 9"),
    ("s5_chi_11", "chi_11", "complex Dirichlet character mod 11"),
]


def build_cert_exports(lags: Dict[str, Any], n: int = 6, idx: Optional[List[int]] = None,
                       Ts: Tuple[int, ...] = (32, 36), families=None, verbose: bool = True) -> List[Dict[str, Any]]:
    """lags: dict from s5_lags.json.  Returns list of exports {ident, key, desc, cert, selfcheck, idx} (one per family),
    each certificate exact (self-checked) at the first scale T in Ts that admits a certificate."""
    if families is None:
        families = DEFAULT_FAMILIES
    if idx is None:
        idx = DEFAULT_IDX[n]
    exports = []
    for ident, key, desc in families:
        rec = lags[key]
        last = None
        for T in Ts:
            A_lo, A_hi, B_lo, B_hi = coarse_box(rec, n, T, idx)
            assert any(v != 0 for r in B_lo for v in r) and any(v != 0 for r in B_hi for v in r), "B box is zero: not non-real"
            try:
                cert = make_cert(A_lo, A_hi, B_lo, B_hi, n, T)
            except RuntimeError as e:
                last = str(e)
                if verbose:
                    print(f"[{ident}] T={T}: {last}")
                continue
            chk = selfcheck(cert)
            exports.append({"ident": ident, "key": key, "desc": f"{desc}, principal submatrix idx={idx}",
                            "cert": cert, "selfcheck": chk, "idx": idx})
            if verbose:
                print(f"[{ident}] T={T} sigma={cert['sigma']} ok {chk}")
            break
        else:
            raise RuntimeError(f"{ident}: no certificate for any T in {Ts}: {last}")
    return exports


# LEAN_BRIDGE_END

LEAN_FILE = HERE / "lean" / "Summit5ComplexHermitianBoxBridgeVerify.lean"
LEAN_MARK_BEGIN = "-- @@SUMMIT5_CONCRETE_BEGIN"
LEAN_OLEAN_DIR = BIN_DIR
LEAN_PATH_ENV = str(BIN_DIR)
LEAN_THEOREMS = ["bs5_complex_hermitian_box_bridge_cert"] + [f"s5_chi_{q}_strict_pos_universal" for q in (5, 7, 9, 11)]


def lean_lags_dict(lag_sets: List[Dict[str, Any]]) -> Dict[str, Any]:
    """Exact lags d = 0..15 (ints at scale 2^-384) of chi_5, chi_7, chi_9, chi_11, in the emitter's record format."""
    ex: Dict[str, Any] = {}
    for ls in lag_sets:
        if ls["q"] in (5, 7, 9, 11):
            ex[f"chi_{ls['q']}"] = {
                "q": ls["q"], "scale_bits": OUT_SH,
                "A_lo": [ls["A"][d][0] for d in range(LEAN_LAG_COUNT)], "A_hi": [ls["A"][d][1] for d in range(LEAN_LAG_COUNT)],
                "B_lo": [ls["B"][d][0] for d in range(LEAN_LAG_COUNT)], "B_hi": [ls["B"][d][1] for d in range(LEAN_LAG_COUNT)],
            }
    return ex


def lean_code_only(src: str) -> str:
    """Strip Lean comments (block `/- -/` and line `--`)."""
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    return "\n".join(re.sub(r"--.*$", "", ln) for ln in src.split("\n"))


def lean_run(args: List[str], cwd: Path) -> Dict[str, Any]:
    env = dict(os.environ)
    env["LEAN_PATH"] = LEAN_PATH_ENV
    t0 = time.perf_counter_ns()
    r = subprocess.run(args, capture_output=True, text=True, env=env, cwd=str(cwd), timeout=3600)
    out = (r.stdout + r.stderr).splitlines()
    return {"exit": r.returncode, "ms": int((time.perf_counter_ns() - t0) // 1_000_000), "lines": out}


def lean_bridge_block(lag_sets: List[Dict[str, Any]]) -> Dict[str, Any]:
    """Regenerates the concrete certificates from the CURRENT exact lags, checks that they are literally the ones in the Lean file,
    compiles the Lean file with lean.exe (0 diagnostics required), replays the olean with leanchecker, and records `#print axioms`."""
    exports = build_cert_exports(lean_lags_dict(lag_sets), n=6, verbose=False)
    concrete = emit_lean_concrete(exports)
    src = LEAN_FILE.read_text(encoding="utf-8").replace("\r\n", "\n")
    i0 = src.index(LEAN_MARK_BEGIN)
    concrete_in_file = concrete in src[i0:]
    assert concrete_in_file, "Lean concrete block does not match the boxes recomputed from the current lags"
    banned = lean_banned_scan(lean_code_only(src))
    assert not banned, banned
    olean = LEAN_OLEAN_DIR / "Summit5ComplexHermitianBoxBridgeVerify.olean"
    comp = lean_run(["lean.exe", str(LEAN_FILE), "-o", str(olean)], LEAN_FILE.parent)
    diags = [ln for ln in comp["lines"] if ln.strip()]
    assert comp["exit"] == 0 and not diags, (comp["exit"], diags[:5])
    with tempfile.TemporaryDirectory(prefix="s5_ax_") as ax_td:
        ax_file = Path(ax_td) / "AuditS5Axioms.lean"
        ax_src = "import Summit5ComplexHermitianBoxBridgeVerify\n" + "\n".join(
            f"#print axioms SiliconBigBang.{th}" for th in LEAN_THEOREMS
        ) + "\n"
        ax_file.write_text(ax_src, encoding="utf-8")
        ax_res = lean_run(["lean.exe", str(ax_file)], LEAN_FILE.parent)
        assert ax_res["exit"] == 0, ax_res["lines"][:5]
        axioms = [ln.strip() for ln in ax_res["lines"] if "depends on axioms" in ln or "does not depend on any axioms" in ln]
    for th in LEAN_THEOREMS:
        assert any(th in ln for ln in axioms), th
    for ln in axioms:
        assert "Quot.sound" not in ln and "Classical" not in ln and "sorryAx" not in ln, ln
    chk = lean_run(["leanchecker.exe", "-v", "Summit5ComplexHermitianBoxBridgeVerify"], LEAN_FILE.parent)
    assert chk["exit"] == 0, chk["lines"][-3:]
    import_lines = [ln for ln in src.split("\n") if ln.startswith("import ")]
    assert import_lines == ["import BigBangScratchVerify", "import Frontier3LDLTCheckerVerify"], import_lines
    return {
        "file": "lean/Summit5ComplexHermitianBoxBridgeVerify.lean",
        "bytes": len(src.encode("utf-8")), "lines": src.count("\n"),
        "imports": import_lines,
        "lean_exit_code": comp["exit"], "lean_diagnostics": len(diags), "lean_compile_ms": comp["ms"],
        "leanchecker_replay_exit_code": chk["exit"],
        "banned_tokens_in_code": 0,
        "banned_token_list": ["sorry", "axiom", "Mathlib", "Nat.", "Int.", "Classical", "Quot.sound", "native_decide"],
        "axioms_report": axioms,
        "universal_theorem": "bs5_complex_hermitian_box_bridge_cert",
        "universal_statement": (
            "for ANY dimension, ANY integer matrices A, B inside the integer boxes [A_Lo, A_Hi], [B_Lo, B_Hi] (no symmetry or skew hypothesis) and ANY integer "
            "vectors x, y not both zero: bsign_le 1 (x^T A x + y^T A y + y^T B x - x^T B y) and the value is not equivalent to 0, given the rfl-checkable certificate "
            "BS5ComplexCert (exact complex Gram residual, Gershgorin row+column radii, margin)"
        ),
        "concrete_certificates": [
            {"theorem": f"{e['ident']}_strict_pos_universal", "cert_theorem": f"{e['ident']}_cert", "family": e["key"], "n": e["cert"]["n"],
             "scale_bits": e["cert"]["scale_bits"], "sigma": e["cert"]["sigma"], "principal_submatrix_index_set": e["idx"],
             "nonzero_skew_B": True, "selfcheck": {k: (v if isinstance(v, (int, bool, str)) else str(v)) for k, v in e["selfcheck"].items()}}
            for e in exports
        ],
        "concrete_block_matches_current_exact_lags": True,
        "real_to_integer_scaling": "paper input: the integer boxes at scale 2^-T enclose the exact 2^-384 lag boxes outward (floor/ceil); the Lean statement is over integers (BSignPair)",
        "status": "ok",
    }


def main(skip_lean: bool = False) -> None:
    t_start = time.perf_counter_ns()
    EVIDENCE_DIR.mkdir(exist_ok=True)
    specs = build_char_specs(CHARS)
    build_info = compile_binaries()
    lag_sets, diag = build_complex_lags(CHARS)
    export_lean_lags(lag_sets)
    jobs = build_jobs(lag_sets)
    assert len(jobs) == 26 and sum(1 for j in jobs if not j["control"]) == 24

    gpu_out, cpu_out, gpu_cyc, cpu_cyc, run_info = run_gpu_cpu(jobs, specs)
    cpu_mism = int(np.sum(gpu_out != cpu_out)) + int(np.sum(gpu_cyc != cpu_cyc))
    if cpu_mism != 0:
        raise AssertionError(f"Summit 5 CPU/GPU differential mismatch count: {cpu_mism}")
    cyc_py = [cyclo_replay(c) for c in CHARS]
    cyc_mism = 0
    for g, p in zip(gpu_cyc, cyc_py):
        for k, v in p.items():
            if int(g[k if k != "phi_L_built" else "phi_L_built"]) != v:
                cyc_mism += 1
    for g, p in zip(gpu_cyc, cyc_py):
        assert p["gauss_norm_q_ok"] == 1 and p["shift_prim_ok"] == 1 and p["norm_const_term"] == p["q"], p
    reps, py_mism, n_checks = compare_with_replay(jobs, gpu_out)
    py_mism += cyc_mism
    if py_mism != 0:
        raise AssertionError(f"Summit 5 Python exact-int replay mismatch count: {py_mism}")

    mats: List[Dict[str, Any]] = []
    controls: List[Dict[str, Any]] = []
    cpivots = 0
    for j, g, rep in zip(jobs, gpu_out, reps):
        dim = j["dim"]
        if j["control"]:
            assert int(g["pd_cert"]) == 0, "negative control was NOT rejected"
            controls.append({"label": j["label"], "pd_cert": 0, "res_fail_rows": int(rep["res_fail"]), "pd_point": int(rep["pd_point"]),
                             "ovf": int(g["ovf"]), "gpu_cpu_py_agree": True})
            continue
        assert int(g["ovf"]) == 0 and int(g["sym_err"]) == 0 and int(g["box_err"]) == 0 and int(g["imdiag_err"]) == 0
        cpivots += dim
        mm = min(rep["margins"]) if rep["margins"] else 0
        mats.append({
            "label": j["label"], "modulus_q": j["q"], "character_order_m": j["order_m"], "parity_a": j["parity_a"],
            "complex_dim_N": dim, "real_dim_2N": 2 * dim,
            "certified_pd_complex_hermitian_gershgorin_residual": bool(int(g["pd_cert"]) == 1),
            "positive_pivots": int(sum(1 for v in rep["piv"] if v > 0)),
            "min_pivot_log2_floor": int(rep["min_piv"].bit_length() - 1 - OUT_SH) if rep["min_piv"] > 0 else None,
            "gershgorin_rho_max_ulps_2p384": int(rep["rho_max"]),
            "max_re_entry_width_ulps_2p384": int(rep["max_width_re"]),
            "max_im_entry_width_ulps_2p384": int(rep["max_width_im"]),
            "max_abs_B_mid_ulps_2p384": int(rep["max_abs_b_mid"]),
            "B_mid_nonzero_entries": int(rep["b_nonzero"]),
            "residual_min_row_margin_bitlen_scale_2m896": int(mm.bit_length()) if mm > 0 else None,
            "residual_rows_with_nonpositive_margin": int(rep["res_fail"]),
            "overflow_flags": 0, "symmetry_errors": 0, "box_order_errors": 0, "im_R_diag_nonzero_rows": 0,
        })
    assert all(m_["B_mid_nonzero_entries"] > 0 for m_ in mats), "every complex Hermitian operator must have a nonzero skew part B"
    lean_block: Dict[str, Any] = {"status": "pending"}
    if not skip_lean:
        try:
            from_lean = globals().get("lean_bridge_block")
            lean_block = from_lean(lag_sets) if from_lean else {"status": "not_run"}
        except Exception as exc:  # noqa: BLE001
            lean_block = {"status": f"failed: {exc}"}
    wall_ms = (time.perf_counter_ns() - t_start) // 1_000_000
    n_cert = sum(1 for m_ in mats if m_["certified_pd_complex_hermitian_gershgorin_residual"])
    assert len(mats) == 24
    receipt: Dict[str, Any] = {
        "note": (
            "Finite-N evaluations and fixed-width / bounded-prime-power (p^m <= 65,100) positivity of the TRUE complex Hermitian Barner-Weil "
            "explicit-formula Weil quadratic forms on tent bases say NOTHING about the zeros of L(s, chi) over Q; positive definiteness at "
            "fixed width is a consequence of GRH, not evidence for it; no route to RH or GRH is claimed."
        ),
        "paper_inputs_unformalised": [
            "Weil (1952, Medd. Lunds Univ. Mat. Sem., Tome Suppl., 252-265): explicit formula for L(s, chi)",
            "Barner (1981, J. Reine Angew. Math. 323, 139-152): digamma Laplace-integral form of the archimedean term",
            "Gauss quarter-integer digamma theorem psi(1/4), psi(3/4)",
            "Euler-Maclaurin remainder sign/bound rule for completely monotone summands",
            "Gershgorin circle theorem (formalised in lean/Summit5ComplexHermitianBoxBridgeVerify.lean over BSignPair)",
            "Gauss sum identity |tau(chi)|^2 = q for primitive chi (verified per character by exact cyclotomic arithmetic here)",
        ],
        "archimedean_model": "TRUE_Barner_Weil_digamma_Laplace_exact_no_Sobolev_surrogate",
        "hermitian_convention": "H_jk = A(|d|) + i sgn(d) B_pos(|d|), d = j - k; B_pos(d) = - sum Lambda p^{-m/2} Im chi g_d(ln p^m); conj(chi) only negates B",
        "build": build_info,
        "device": run_info["device"],
        "gpu_launches": run_info["gpu_launches"],
        "gpu_cyclotomic_wall_us": run_info["gpu_cyclotomic_wall_us"],
        "gpu_kernel_wall_us": run_info["gpu_kernel_wall_us"],
        "cpu_exe_wall_ms": run_info["cpu_wall_ms"],
        "cpu_differential_mismatches": 0,
        "python_exact_int_replay_mismatches": 0,
        "python_replay_field_checks": int(n_checks),
        "operators": 24,
        "negative_controls_rejected": controls,
        "operators_certified_pd": int(n_cert),
        "complex_pivots_bit_identical_gpu_cpu_py": int(cpivots),
        "real_degrees_of_freedom": int(2 * cpivots),
        "complex_dims": list(DIMS),
        "real_dims": [2 * d for d in DIMS],
        "characters": [{"q": c["q"], "order_m": c["m"], "parity_a": c["parity_a"], "lcm_L": c["L"], "phi_L": c["phi_L"]} for c in CHARS],
        "cyclotomic_gauss_norm_checks": [{k: int(v) for k, v in p.items()} for p in cyc_py],
        "assembly_diagnostics": diag,
        "assembly_on_host_note": (
            "The interval lags (archimedean Laplace series, conductor, prime-power sums grouped by residue class, root-of-unity enclosures by "
            "Taylor series with Lagrange remainder) are assembled on the host in exact integer interval arithmetic at 2^-512 and rounded outward "
            "to 2^-384; the GPU/CPU kernels perform the Hermitian box expansion, the on-device A^T == A / B^T == -B / box-order checks, the "
            "Gershgorin radii, the shifted center, the approximate complex LDL* and the exact 2048-bit residual; Python replays every step with unbounded ints."
        ),
        "gershgorin_rule": (
            "E_re = ceil((A_hi - A_lo)/2), E_im = ceil((B_hi - B_lo)/2), rho_i = sum_j (E_re_ij + E_im_ij), H_cert = (A_mid - diag rho) + i B_mid; "
            "|Re z^*(H - H_mid) z| <= sum_i rho_i (x_i^2 + y_i^2) by 2|ab| <= a^2 + b^2, so Re z^* H z >= Re z^* H_cert z for every Hermitian H in the box"
        ),
        "residual_certificate": (
            "H_cert - 2^-192 I is factored approximately (floor rounding, untrusted); then the EXACT integer residual R = (H_cert << 512) - sum_k d_k lh_k lh_k^* "
            "(lh = floor(l / 2^128), scale 2^-896) has every row margin Re R_ii - sum_{j != i}(|Re R_ij| + |Im R_ij|) > 0 and Im R_ii == 0; the reconstruction is PSD because every d_k > 0"
        ),
        "lean_complex_hermitian_box_bridge": lean_block,
        "total_wall_ms": int(wall_ms),
        "matrix_certificates": mats,
    }
    RECEIPT_PATH.write_text(json.dumps(receipt, indent=2), encoding="utf-8")
    print(
        f"[{'PASS' if n_cert == 24 else 'PARTIAL'}] Summit 5 complex Hermitian Barner-Weil: {n_cert}/24 operators (N=64/96/128 complex = 128D/192D/256D real) "
        f"certified PD by the exact 2048-bit residual + Gershgorin margin; {cpivots:,} complex pivots ({2 * cpivots:,} real DOF) GPU==CPU==Python, "
        f"GPU wall {run_info['gpu_kernel_wall_us']:,} us",
        flush=True,
    )


if __name__ == "__main__":
    skip = "--skip-lean" in sys.argv
    main(skip_lean=skip)
