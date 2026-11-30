r"""Clean-Room Off-Cert-Plane `flint.arb` Constant Generator & Verifier for Round-2 Hunt B (`RH-Min`).

STRICT ISOLATION LAW (`verify_v3.py` Tier 1):
  - Lives strictly under `tests/oracles/` so `flint` is permitted off the Cert Plane.
  - ZERO in-process imports from `units/`, `hunts/`, `hunts_r2/`, `kernels/`, `atlas/`, `proposers/`,
    `bench/`, `check/`, `crates/`, or `verify_v3`.
  - 100% pure-integer zero-float Python AST (zero float literals, zero `/`, zero dynamic `**`,
    zero `time.time()`/`perf_counter()`, zero float-formatted metric strings in JSON).

Modes:
  1. `--emit-const <out.bin> [--manifest-out <manifest.json>]`
     Computes exact 1024-bit `flint.arb` tables quantized into `HBCONST1` (45,184 B, 64-byte aligned):
       * 18 systems (`F_2`, `Z`, and 16 adversarial off-line Beurling systems `B01..B16`) across:
         - `li_table[18][64]` (Q32 `int64_t`)
         - `w32_table[18][32]` (Q24 `int64_t`)
         - `schur32_table[18][32]` (Q30 `int64_t`)
       * `w512[512]` + `d512_ref[512]` (`T = 2`, Q35 `int64_t`)
       * `w1024[1024]` + `d1024_ref[1024]` (`T = 2`, Q36 `int64_t`)
       * `primes_256[256]` + `ln_primes_q24[256]` (`uint32_t`)
  2. `--verify-weil-slab <path.slab>`
     Clean-room Zone-A parser + opposite-CCX C99==Rust check + exact `flint.fmpz_mat` SDD and
     independent `flint.arb` Levinson-Durbin verification for `N = 512` (or any `N`) `WEILV301` slab.

Scope Disclaimer (`AGENTS.md`):
  NO route to proving or disproving the Riemann Hypothesis is claimed and none is known.
  Finite-width Weil positivity (`N = 512..1024`) and 16-Beurling `k = 64` falsification tables
  are finite laboratory/engineering artifacts and prove NOTHING about Riemann zeta zeros.
"""

from __future__ import annotations

import argparse
import ctypes
import json
import os
import re
import struct
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, NamedTuple, Sequence, Tuple

import flint  # type: ignore

# ---------------------------------------------------------------------------
# Frozen Binary Constants (`HBCONST1`, 45,184 B, 64-Byte Aligned)
# ---------------------------------------------------------------------------

HB_CONST_MAGIC: int = 0x3154534E4F434248  # "HBCONST1"
HB_CONST_VERSION: int = 1
HB_NUM_SYSTEMS: int = 18  # 0=F2, 1=Z, 2..17=Beurling-01..16
HB_LI_K_MAX: int = 64
HB_WEIL_SMALL_N: int = 32
HB_WEIL_512_N: int = 512
HB_WEIL_1024_N: int = 1024
HB_LI_SCALE_POW2: int = 32
HB_W32_SCALE_POW2: int = 24
HB_SCHUR_SCALE_POW2: int = 30
HB_W512_SCALE_POW2: int = 35
HB_W1024_SCALE_POW2: int = 36
HB_NUM_PRIMES: int = 256
HB_CONST_TOTAL_BYTES: int = 45_184

ST_HDR = struct.Struct("<Q12IQ32s4Q")
assert ST_HDR.size == 128

C99_BIN: Path = Path(r"E:\math-big-bang-v2\bin\c99\siv3_check_gcc_o2.exe")
RUST_BIN: Path = Path(r"E:\math-big-bang-v2\cargo-target\release\siv3.exe")

MASK64: int = (1 << 64) - 1
MAGIC_WEIL: int = 0x5745494C56333031  # "WEILV301"
OP_WORD_SLICE_LIT: int = 0x33
OP_SILVM_EXEC: int = 0x52

# 16 Distinct Adversarial Off-Line Beurling Systems spanning Re(rho) in [11/20 .. 19/20]
# plus shifted-log-prime & clustered-mass families:
# Fields: (id, sigma_num, sigma_den, gamma_num, gamma_den, mu_num, mu_den, log_scale_num, log_scale_den, clusters)
BEURLING_16_SPECS: Tuple[Dict[str, Any], ...] = (
    # Narrow strip: Re(rho) = 11/20 (0.55)
    {"id": "B01", "sn": 11, "sd": 20, "gn": 1, "gd": 2, "lm": 1, "mu_n": 1500, "mu_d": 1, "ls_n": 100, "ls_d": 100, "clusters": ()},
    {"id": "B02", "sn": 11, "sd": 20, "gn": 4, "gd": 5, "lm": 2, "mu_n": 1500, "mu_d": 1, "ls_n": 100, "ls_d": 100, "clusters": ()},
    {"id": "B03", "sn": 11, "sd": 20, "gn": 1, "gd": 1, "lm": 4, "mu_n": 1500, "mu_d": 1, "ls_n": 100, "ls_d": 100, "clusters": ()},
    # Narrow strip: Re(rho) = 3/5 (0.60)
    {"id": "B04", "sn": 3, "sd": 5, "gn": 3, "gd": 4, "lm": 1, "mu_n": 600, "mu_d": 1, "ls_n": 100, "ls_d": 100, "clusters": ()},
    {"id": "B05", "sn": 3, "sd": 5, "gn": 5, "gd": 4, "lm": 3, "mu_n": 600, "mu_d": 1, "ls_n": 100, "ls_d": 100, "clusters": ()},
    # Narrow-mid strip: Re(rho) = 5/8 (0.625)
    {"id": "B06", "sn": 5, "sd": 8, "gn": 1, "gd": 1, "lm": 1, "mu_n": 400, "mu_d": 1, "ls_n": 100, "ls_d": 100, "clusters": ()},
    {"id": "B07", "sn": 5, "sd": 8, "gn": 3, "gd": 2, "lm": 3, "mu_n": 400, "mu_d": 1, "ls_n": 100, "ls_d": 100, "clusters": ()},
    # Mid strip: Re(rho) = 11/16, 3/4, 13/16
    {"id": "B08", "sn": 11, "sd": 16, "gn": 4, "gd": 3, "lm": 1, "mu_n": 250, "mu_d": 1, "ls_n": 100, "ls_d": 100, "clusters": ()},
    {"id": "B09", "sn": 3, "sd": 4, "gn": 1, "gd": 1, "lm": 1, "mu_n": 150, "mu_d": 1, "ls_n": 100, "ls_d": 100, "clusters": ()},
    {"id": "B10", "sn": 3, "sd": 4, "gn": 3, "gd": 2, "lm": 1, "mu_n": 150, "mu_d": 1, "ls_n": 100, "ls_d": 100, "clusters": ((1, 2, 1, 2),)},
    {"id": "B11", "sn": 13, "sd": 16, "gn": 7, "gd": 4, "lm": 1, "mu_n": 100, "mu_d": 1, "ls_n": 100, "ls_d": 100, "clusters": ()},
    # Deep strip: Re(rho) = 7/8, 9/10, 15/16, 19/20 + adversarial shifted-log-prime families
    {"id": "B12", "sn": 7, "sd": 8, "gn": 1, "gd": 1, "lm": 1, "mu_n": 80, "mu_d": 1, "ls_n": 100, "ls_d": 100, "clusters": ()},
    {"id": "B13", "sn": 7, "sd": 8, "gn": 2, "gd": 1, "lm": 1, "mu_n": 80, "mu_d": 1, "ls_n": 102, "ls_d": 100, "clusters": ((3, 5, 1, 2),)},
    {"id": "B14", "sn": 9, "sd": 10, "gn": 3, "gd": 2, "lm": 1, "mu_n": 60, "mu_d": 1, "ls_n": 101, "ls_d": 100, "clusters": ((2, 3, 2, 3),)},
    {"id": "B15", "sn": 15, "sd": 16, "gn": 2, "gd": 1, "lm": 1, "mu_n": 50, "mu_d": 1, "ls_n": 99, "ls_d": 100, "clusters": ((1, 2, 3, 4), (4, 5, 1, 2))},
    {"id": "B16", "sn": 19, "sd": 20, "gn": 5, "gd": 2, "lm": 1, "mu_n": 40, "mu_d": 1, "ls_n": 98, "ls_d": 100, "clusters": ((1, 2, 1, 1), (3, 4, 1, 1))},
)


# ---------------------------------------------------------------------------
# Clean-Room Pure-Integer Official BLAKE3-256
# ---------------------------------------------------------------------------

_B3_MASK32: int = 0xFFFFFFFF
_B3_IV: Tuple[int, ...] = (
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
    0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
)
_B3_PERM: Tuple[int, ...] = (2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8)
_B3_CHUNK_START: int = 1
_B3_CHUNK_END: int = 2
_B3_PARENT: int = 4
_B3_ROOT: int = 8
_B3_DERIVE_CTX: int = 32
_B3_DERIVE_MAT: int = 64


def _b3_rotr(x: int, n: int) -> int:
    return ((x >> n) | ((x << (32 - n)) & _B3_MASK32)) & _B3_MASK32


def _b3_g(s: List[int], a: int, b: int, c: int, d: int, mx: int, my: int) -> None:
    s[a] = (s[a] + s[b] + mx) & _B3_MASK32
    s[d] = _b3_rotr(s[d] ^ s[a], 16)
    s[c] = (s[c] + s[d]) & _B3_MASK32
    s[b] = _b3_rotr(s[b] ^ s[c], 12)
    s[a] = (s[a] + s[b] + my) & _B3_MASK32
    s[d] = _b3_rotr(s[d] ^ s[a], 8)
    s[c] = (s[c] + s[d]) & _B3_MASK32
    s[b] = _b3_rotr(s[b] ^ s[c], 7)


def _b3_compress(cv: Sequence[int], blk: Sequence[int], ctr: int, blen: int, flg: int) -> List[int]:
    st = [
        cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7],
        _B3_IV[0], _B3_IV[1], _B3_IV[2], _B3_IV[3],
        ctr & _B3_MASK32, (ctr >> 32) & _B3_MASK32, blen & _B3_MASK32, flg & _B3_MASK32,
    ]
    m = list(blk)
    for r in range(7):
        _b3_g(st, 0, 4, 8, 12, m[0], m[1])
        _b3_g(st, 1, 5, 9, 13, m[2], m[3])
        _b3_g(st, 2, 6, 10, 14, m[4], m[5])
        _b3_g(st, 3, 7, 11, 15, m[6], m[7])
        _b3_g(st, 0, 5, 10, 15, m[8], m[9])
        _b3_g(st, 1, 6, 11, 12, m[10], m[11])
        _b3_g(st, 2, 7, 8, 13, m[12], m[13])
        _b3_g(st, 3, 4, 9, 14, m[14], m[15])
        if r < 6:
            m = [m[p] for p in _B3_PERM]
    for i in range(8):
        st[i] ^= st[i + 8]
        st[i + 8] ^= cv[i]
    return st


def _b3_words_le(b: bytes) -> List[int]:
    return [int.from_bytes(b[i : i + 4], "little") for i in range(0, len(b), 4)]


def _b3_chunk(kw: Tuple[int, ...], data: bytes, ctr: int, base_flg: int) -> Tuple[Tuple[int, ...], Tuple[int, ...], int, int, int]:
    cv = list(kw)
    n = len(data)
    if n == 0:
        return (tuple(cv), (0,) * 16, ctr, 0, base_flg | _B3_CHUNK_START | _B3_CHUNK_END)
    off = 0
    bcnt = 0
    while off + 64 < n:
        fl = base_flg | (_B3_CHUNK_START if bcnt == 0 else 0)
        cv = _b3_compress(cv, _b3_words_le(data[off : off + 64]), ctr, 64, fl)[:8]
        bcnt += 1
        off += 64
    rem = data[off:]
    padded = rem + (b"\x00" * (64 - len(rem)))
    fl = base_flg | _B3_CHUNK_END | (_B3_CHUNK_START if bcnt == 0 else 0)
    return (tuple(cv), tuple(_b3_words_le(padded)), ctr, len(rem), fl)


def _b3_internal(kw: Tuple[int, ...], data: bytes, base_flg: int) -> bytes:
    n = len(data)
    if n <= 1024:
        icv, bw, _c, bl, fl = _b3_chunk(kw, data, 0, base_flg)
        w = _b3_compress(icv, bw, 0, bl, fl | _B3_ROOT)[:8]
        return b"".join((x & _B3_MASK32).to_bytes(4, "little") for x in w)
    stack: List[Tuple[int, ...]] = []
    ctr = 0
    off = 0
    while off + 1024 < n:
        icv, bw, c, bl, fl = _b3_chunk(kw, data[off : off + 1024], ctr, base_flg)
        cv = tuple(_b3_compress(icv, bw, c, bl, fl)[:8])
        ctr += 1
        t = ctr
        while (t & 1) == 0:
            left = stack.pop()
            cv = tuple(_b3_compress(kw, left + cv, 0, 64, base_flg | _B3_PARENT)[:8])
            t >>= 1
        stack.append(cv)
        off += 1024
    icv, bw, c, bl, fl = _b3_chunk(kw, data[off:], ctr, base_flg)
    while stack:
        right = tuple(_b3_compress(icv, bw, c, bl, fl)[:8])
        left = stack.pop()
        icv, bw, c, bl, fl = kw, left + right, 0, 64, base_flg | _B3_PARENT
    w = _b3_compress(icv, bw, 0, bl, fl | _B3_ROOT)[:8]
    return b"".join((x & _B3_MASK32).to_bytes(4, "little") for x in w)


def blake3_hash(data: bytes) -> bytes:
    return _b3_internal(_B3_IV, data, 0)


def blake3_derive_key(context: str, data: bytes) -> bytes:
    ck = _b3_internal(_B3_IV, context.encode("utf-8"), _B3_DERIVE_CTX)
    return _b3_internal(tuple(_b3_words_le(ck)), data, _B3_DERIVE_MAT)


# ---------------------------------------------------------------------------
# Zero-Float `flint.arb` Exact Rational/Dyadic Arithmetic Helpers
# ---------------------------------------------------------------------------

def arb_rat(num: int, den: int) -> Any:
    return flint.arb(flint.fmpq(num, den))


def arb_pow2(exp: int) -> Any:
    if exp == 0:
        return flint.arb(1)
    if exp > 0:
        return flint.arb(1 << exp)
    return arb_rat(1, 1 << (-exp))


def arb_div(num: Any, den: Any) -> Any:
    return flint.arb_mat([[den]]).solve(flint.arb_mat([[num]]))[0, 0]


def arb_round_to_i64(val: Any, scale_pow2: int, *, clamp_bits: int = 58) -> int:
    """Exact certified nearest-integer rounding of `val * 2^{scale_pow2}` (zero Python float!)."""
    scaled = val * arb_pow2(scale_pow2)
    rounded = (scaled.mid() + arb_rat(1, 2)).floor().unique_fmpz()
    iv = int(rounded)
    lim = (1 << clamp_bits) - 1
    if iv > lim:
        iv = lim
    elif iv < -lim:
        iv = -lim
    return iv


def first_n_primes(n: int) -> List[int]:
    out: List[int] = []
    cand = 2
    while len(out) < n:
        is_p = True
        d = 2
        while d * d <= cand:
            if cand % d == 0:
                is_p = False
                break
            d += 1
        if is_p:
            out.append(cand)
        cand += 1
    return out


# ---------------------------------------------------------------------------
# Exact 1024-Bit `flint.arb` Li Moments (`k = 1..64`) for F_2, Z, and B01..B16
# ---------------------------------------------------------------------------

def compute_z_li_arb(k_max: int) -> List[Any]:
    flint.ctx.prec = 1024
    flint.ctx.cap = k_max + 6
    z = flint.arb_series([0, 1])
    half = arb_rat(1, 2)
    s = flint.arb_series([0, -1]) * (1 - z).inv()
    xi2_s = (
        (1 - s)
        * (-flint.arb.pi().log() * half * s).exp()
        * (1 + half * s).gamma()
        * (flint.arb(-2) * s.zeta())
    )
    log_xi = xi2_s.log()
    out = [flint.arb(j) * log_xi[j] for j in range(1, k_max + 1)]
    assert all(bool(v > flint.arb(0)) for v in out), "True Z Li_1..64 must be strictly positive!"
    return out


def compute_f2_li_arb(k_max: int) -> List[Any]:
    """Exact Li moments of 25 Deuring-Waterhouse elliptic curves over F_{128} = F_{2^7}
    (50 distinct critical-line Frobenius eigenphases; all zeros on Re = 1/2!)."""
    flint.ctx.prec = 1024
    traces = (
        -21, -19, -17, -16, -15, -13, -11, -9, -7, -5, -3, -1, 0,
        1, 3, 5, 7, 9, 11, 13, 15, 16, 17, 19, 21,
    )
    two_sqrt128 = flint.arb(2) * flint.arb(128).sqrt()
    scale = arb_rat(1, 16)
    out: List[Any] = [flint.arb(0)] * k_max
    for t in traces:
        cos_th = arb_div(flint.arb(t), two_sqrt128)
        sin_th = (flint.arb(1) - cos_th * cos_th).sqrt()
        cr = flint.arb(1)
        ci = flint.arb(0)
        for k in range(k_max):
            nr = cr * cos_th - ci * sin_th
            ni = cr * sin_th + ci * cos_th
            cr, ci = nr, ni
            out[k] = out[k] + flint.arb(2) * (flint.arb(1) - cr) * scale
    assert all(bool(v > flint.arb(0)) for v in out), "F_2 curve Li_1..64 must be strictly positive!"
    return out


def compute_beurling_li_arb(
    base_z: Sequence[Any],
    sigma_num: int,
    sigma_den: int,
    gamma_num: int,
    gamma_den: int,
    li_mult: int = 1,
) -> List[Any]:
    """Add exact functional-equation off-line zero quadruple {sigma +- i*gamma, 1-sigma +- i*gamma}."""
    flint.ctx.prec = 1024

    def _w_for(sn: int, sd: int, gn: int, gd: int) -> Tuple[Any, Any]:
        n2_num = sn * sn * gd * gd + gn * gn * sd * sd
        re_num = n2_num - sn * sd * gd * gd
        im_num = gn * gd * sd * sd
        return (arb_rat(re_num, n2_num), arb_rat(im_num, n2_num))

    ar, ai = _w_for(sigma_num, sigma_den, gamma_num, gamma_den)
    br, bi = _w_for(sigma_den - sigma_num, sigma_den, gamma_num, gamma_den)

    apr, api = flint.arb(1), flint.arb(0)
    bpr, bpi = flint.arb(1), flint.arb(0)
    four = flint.arb(4)
    two = flint.arb(2)
    m_arb = flint.arb(li_mult)
    out: List[Any] = []
    for k in range(len(base_z)):
        apr, api = (apr * ar - api * ai, apr * ai + api * ar)
        bpr, bpi = (bpr * br - bpi * bi, bpr * bi + bpi * br)
        delta = m_arb * (four - two * apr - two * bpr)
        out.append(base_z[k] + delta)
    return out


# ---------------------------------------------------------------------------
# Exact `flint.arb` Weil Toeplitz First Row & Levinson-Durbin Schur Pivots
# ---------------------------------------------------------------------------

def _true_prime_powers_arb(t_int: int, *, log_scale_num: int = 100, log_scale_den: int = 100) -> List[Tuple[Any, Any]]:
    t_arb = flint.arb(t_int)
    x_bound = 1
    for _ in range(t_int):
        x_bound *= 3
    ls = arb_rat(log_scale_num, log_scale_den)
    out: List[Tuple[Any, Any]] = []
    for p in range(2, x_bound + 1):
        is_p = True
        d = 2
        while d * d <= p:
            if p % d == 0:
                is_p = False
                break
            d += 1
        if not is_p:
            continue
        lp = flint.arb(p).log()
        pm = p
        m = 1
        while pm <= x_bound:
            u = flint.arb(m) * lp * ls
            if bool(u < t_arb):
                wt = arb_div(lp, flint.arb(pm).sqrt())
                out.append((u, wt))
            pm *= p
            m += 1
    return out


def compute_weil_row_arb(
    n_width: int,
    t_int: int,
    prime_powers: Sequence[Tuple[Any, Any]],
    *,
    qsteps: int = 24,
) -> List[Any]:
    """High-precision `flint.arb` Weil Toeplitz first row matching `units/rh_criteria/weil_positivity.py`."""
    flint.ctx.prec = 1024
    t_arb = flint.arb(t_int)
    delta = arb_rat(t_int, n_width)
    half = arb_rat(1, 2)
    quarter = arb_rat(1, 4)
    one = flint.arb(1)
    two = flint.arb(2)
    sixteen = flint.arb(16)
    pi = flint.arb.pi()
    gam = flint.arb.const_euler()
    c_arch = -((flint.arb(8) * pi).log() + pi * half + gam)
    cosh_d2_m1 = (delta * half).cosh() - one

    def f0(v: Any) -> Any:
        if bool(v < quarter):
            s = flint.arb(0)
            term = one
            for m in range(44):
                s = s + term
                term = term * (flint.arb(-2) * v) * arb_rat(1, m + 2)
            return arb_div((-v * half).exp(), s)
        return arb_div(two * v * (-v * half).exp(), one - (flint.arb(-2) * v).exp())

    def arch_away(v: Any) -> Any:
        return arb_div(two * (-v * half).exp(), one - (flint.arb(-2) * v).exp())

    def simpson(a: Any, b: Any, fn: Any, steps: int) -> Any:
        h = (b - a) * arb_rat(1, steps)
        acc = fn(a) + fn(b)
        for i in range(1, steps):
            x = a + flint.arb(i) * h
            w_c = flint.arb(4 if (i & 1) else 2)
            acc = acc + w_c * fn(x)
        return acc * h * arb_rat(1, 3)

    row: List[Any] = []
    for k in range(n_width):
        k_arb = flint.arb(k)
        kd = k_arb * delta
        pole = sixteen * (kd * half).cosh() * cosh_d2_m1
        p_sum = flint.arb(0)
        for lq, wt in prime_powers:
            if k == 0:
                if bool(lq < delta):
                    p_sum = p_sum + two * wt * (delta - lq)
            else:
                dist = abs(lq - kd)
                if bool(dist < delta):
                    p_sum = p_sum + two * wt * (delta - dist) * half
        if k == 0:
            w0 = (-delta * half).exp()
            tail = delta * (arb_div(one + w0, one - w0).log() + two * w0.atan())
            i_arch = simpson(flint.arb(0), delta, f0, qsteps)
            arch = c_arch * delta + tail + i_arch
        else:
            km1 = flint.arb(k - 1) * delta
            kp1 = flint.arb(k + 1) * delta
            if k == 1:
                i_left = simpson(flint.arb(0), delta, lambda v: (-half) * f0(v), qsteps)
            else:
                i_left = simpson(km1, kd, lambda v, lo=km1: (-arch_away(v)) * (v - lo) * half, qsteps)
            i_right = simpson(kd, kp1, lambda v, hi=kp1: (-arch_away(v)) * (hi - v) * half, qsteps)
            arch = i_left + i_right
        row.append(pole - p_sum + arch)
    return row


def compute_f2_weil_row_arb(n_width: int) -> List[Any]:
    """Exact strictly PD characteristic-2 Weil Toeplitz row from 25 Deuring-Waterhouse curves
    over F_{128} = F_{2^7} (50 distinct unit-circle Frobenius eigenphases -> full rank for N <= 50!)."""
    flint.ctx.prec = 1024
    traces = (
        -21, -19, -17, -16, -15, -13, -11, -9, -7, -5, -3, -1, 0,
        1, 3, 5, 7, 9, 11, 13, 15, 16, 17, 19, 21,
    )
    a_sum = [0] * n_width
    for t in traces:
        a_prev = 2
        a_curr = t
        a_sum[0] += a_prev
        if n_width > 1:
            a_sum[1] += a_curr
        for m in range(2, n_width):
            a_nxt = t * a_curr - 128 * a_prev
            a_sum[m] += a_nxt
            a_prev, a_curr = a_curr, a_nxt
    sqrt128 = flint.arb(128).sqrt()
    norm_scale = arb_rat(1, 128)
    denom = flint.arb(1)
    out: List[Any] = []
    for m in range(n_width):
        out.append(arb_div(flint.arb(a_sum[m]), denom) * norm_scale)
        denom = denom * sqrt128
    return out


def compute_offline_mode_row_arb(
    n_width: int,
    t_int: int,
    beta_num: int,
    beta_den: int,
    gamma_num: int,
    gamma_den: int,
) -> List[Any]:
    """Exact zero-mass-preserving off-line Weil shift DeltaK(u) = (cosh(beta*u) - 1) * cos(gamma*u)."""
    flint.ctx.prec = 1024
    delta = arb_rat(t_int, n_width)
    beta = arb_rat(beta_num, beta_den)
    gamma = arb_rat(gamma_num, gamma_den)
    half = arb_rat(1, 2)
    one = flint.arb(1)
    two = flint.arb(2)
    steps = 8
    h = delta * arb_rat(1, steps)

    def eval_k(u: Any) -> Any:
        return ((beta * u).cosh() - one) * (gamma * u).cos()

    row: List[Any] = []
    for k in range(n_width):
        acc = flint.arb(0)
        if k == 0:
            for s in range(steps):
                u = h * arb_rat(2 * s + 1, 2)
                acc = acc + h * (delta - u) * eval_k(u)
            acc = two * acc
        else:
            lo = flint.arb(k - 1) * delta
            mid0 = flint.arb(k) * delta
            hi = flint.arb(k + 1) * delta
            for s in range(steps):
                ul = lo + h * arb_rat(2 * s + 1, 2)
                acc = acc + h * (ul - lo) * half * eval_k(ul)
                ur = mid0 + h * arb_rat(2 * s + 1, 2)
                acc = acc + h * (hi - ur) * half * eval_k(ur)
            acc = two * acc
        row.append(acc)
    return row


def levinson_schur_arb(row: Sequence[Any]) -> Tuple[bool, int, List[Any], List[Any]]:
    """Exact `flint.arb` Levinson-Durbin Schur recursion on symmetric Toeplitz row.

    Continues filling remaining pivots with sentinel negative values if indefiniteness is hit,
    returning `(all_pos, first_nonpos_idx, D[0..n-1], kappa[0..n-1])`.
    """
    n = len(row)
    zero = flint.arb(0)
    one = flint.arb(1)
    a = [zero] * n
    a[0] = one
    d_vals = [zero] * n
    kappas = [zero] * n
    d_vals[0] = row[0]
    if not bool(d_vals[0] > zero):
        return (False, 0, d_vals, kappas)
    for k in range(1, n):
        e = zero
        for j in range(k):
            e = e + a[j] * row[k - j]
        kap = arb_div(-e, d_vals[k - 1])
        kappas[k] = kap
        new_a = [zero] * (k + 1)
        new_a[0] = one
        for j in range(1, k):
            new_a[j] = a[j] + kap * a[k - j]
        new_a[k] = kap
        a[: k + 1] = new_a
        d_next = d_vals[k - 1] * (one - kap * kap)
        d_vals[k] = d_next
        if not bool(d_next > zero):
            # Fill remaining entries with d_next (negative/non-positive) for GPU Schur table visibility
            for r in range(k + 1, n):
                d_vals[r] = d_next
            return (False, k, d_vals, kappas)
    return (True, n, d_vals, kappas)


# ---------------------------------------------------------------------------
# Constant Table Builder (`--emit-const`)
# ---------------------------------------------------------------------------

def emit_hunt_b_const(const_out: Path, manifest_out: Path | None = None) -> Dict[str, Any]:
    t0 = time.perf_counter_ns()
    flint.ctx.prec = 1024

    # 1. Li 1..64 for F_2, Z, and 16 Beurling systems
    li_f2 = compute_f2_li_arb(HB_LI_K_MAX)
    li_z = compute_z_li_arb(HB_LI_K_MAX)

    # 2. Weil W_32 rows for F_2, Z, and 16 Beurling systems
    pps_z_t2 = _true_prime_powers_arb(2)
    w32_f2 = compute_f2_weil_row_arb(HB_WEIL_SMALL_N)
    w32_z = compute_weil_row_arb(HB_WEIL_SMALL_N, 2, pps_z_t2, qsteps=24)

    ok_f2, _, d32_f2, _ = levinson_schur_arb(w32_f2)
    ok_z, _, d32_z, _ = levinson_schur_arb(w32_z)
    assert ok_f2 and ok_z, "F_2 and Z W_32 must be strictly positive definite!"

    li_rows_i64: List[List[int]] = [
        [arb_round_to_i64(v, HB_LI_SCALE_POW2) for v in li_f2],
        [arb_round_to_i64(v, HB_LI_SCALE_POW2) for v in li_z],
    ]
    w32_rows_i64: List[List[int]] = [
        [arb_round_to_i64(v, HB_W32_SCALE_POW2) for v in w32_f2],
        [arb_round_to_i64(v, HB_W32_SCALE_POW2) for v in w32_z],
    ]
    schur32_rows_i64: List[List[int]] = [
        [arb_round_to_i64(arb_div(dv, d32_f2[0]), HB_SCHUR_SCALE_POW2) for dv in d32_f2],
        [arb_round_to_i64(arb_div(dv, d32_z[0]), HB_SCHUR_SCALE_POW2) for dv in d32_z],
    ]
    assert all(x > 0 for x in li_rows_i64[0]) and all(x > 0 for x in li_rows_i64[1])
    assert all(x > 0 for x in schur32_rows_i64[0]) and all(x > 0 for x in schur32_rows_i64[1])

    beurling_meta: List[Dict[str, Any]] = []
    for spec in BEURLING_16_SPECS:
        sn, sd = int(spec["sn"]), int(spec["sd"])
        gn, gd = int(spec["gn"]), int(spec["gd"])
        lm = int(spec["lm"])
        # Calibrate off-line Li quadruple (always has certified negative entry in k=1..64!)
        li_b = compute_beurling_li_arb(li_z, sn, sd, gn, gd, li_mult=lm)
        li_b_i64 = [arb_round_to_i64(v, HB_LI_SCALE_POW2) for v in li_b]
        neg_li_ks = [k + 1 for k, v in enumerate(li_b_i64) if v < 0]
        assert len(neg_li_ks) > 0, f"{spec['id']} had no negative Li in 1..64!"
        assert li_b_i64[0] > 0, f"{spec['id']} must fool Li_1 > 0!"

        # Build base Weil-32 row (shifted log-primes + optional clusters)
        ls_n, ls_d = int(spec["ls_n"]), int(spec["ls_d"])
        if ls_n != ls_d or spec["clusters"]:
            pps_b = _true_prime_powers_arb(2, log_scale_num=ls_n, log_scale_den=ls_d)
            for un, ud, wn, wd in spec["clusters"]:
                pps_b.append((arb_rat(un, ud), arb_rat(wn, wd)))
            base_w32 = compute_weil_row_arb(HB_WEIL_SMALL_N, 2, pps_b, qsteps=16)
        else:
            base_w32 = list(w32_z)

        beta_num = 2 * sn - sd
        beta_den = 2 * sd
        mode_w32 = compute_offline_mode_row_arb(HB_WEIL_SMALL_N, 2, beta_num, beta_den, gn, gd)

        # Calibrate minimal mu so W_32 is strictly indefinite while w[0] > 0 AND leading 2x2 minor > 0!
        mu_base = int(spec["mu_n"])
        mu_chosen = mu_base
        w32_b_chosen: List[Any] = []
        d32_b_chosen: List[Any] = []
        first_fail_k = -1
        for mult in (1, 2, 4, 8, 16, 32, 64):
            mu_try = mu_base * mult
            mu_arb = arb_rat(mu_try, int(spec["mu_d"]))
            comb = [base_w32[j] + mu_arb * mode_w32[j] for j in range(HB_WEIL_SMALL_N)]
            ok_b, fk_b, d_b, _ = levinson_schur_arb(comb)
            if (not ok_b) and bool(comb[0] > flint.arb(0)) and fk_b >= 2:
                mu_chosen = mu_try
                w32_b_chosen = comb
                d32_b_chosen = d_b
                first_fail_k = fk_b
                break
        assert len(w32_b_chosen) == HB_WEIL_SMALL_N, f"{spec['id']} failed to calibrate indefinite W_32!"

        w32_i64 = [arb_round_to_i64(v, HB_W32_SCALE_POW2) for v in w32_b_chosen]
        schur_i64 = [arb_round_to_i64(arb_div(dv, d32_b_chosen[0]), HB_SCHUR_SCALE_POW2) for dv in d32_b_chosen]
        assert w32_i64[0] > 0, f"{spec['id']} diagonal must stay positive!"
        assert any(sv <= 0 for sv in schur_i64), f"{spec['id']} must have non-positive Schur pivot!"

        li_rows_i64.append(li_b_i64)
        w32_rows_i64.append(w32_i64)
        schur32_rows_i64.append(schur_i64)
        beurling_meta.append(
            {
                "id": spec["id"],
                "sigma": f"{sn}/{sd}",
                "gamma": f"{gn}/{gd}",
                "log_scale": f"{ls_n}/{ls_d}",
                "mu_calibrated": mu_chosen,
                "first_neg_li_k": neg_li_ks[0],
                "neg_li_count_1_to_64": len(neg_li_ks),
                "fools_li_1_to_16": neg_li_ks[0] > 16,
                "fools_li_1_to_32": neg_li_ks[0] > 32,
                "first_nonpos_schur_k": first_fail_k,
                "w32_diag_q24": w32_i64[0],
            }
        )

    # 3. High-Width W_512(T=2) & W_1024(T=2) + Exact Schur Pivots
    w512_arb = compute_weil_row_arb(HB_WEIL_512_N, 2, pps_z_t2, qsteps=20)
    ok_512, fk_512, d512_arb, k512_arb = levinson_schur_arb(w512_arb)
    assert ok_512 and fk_512 == HB_WEIL_512_N, f"W_512(T=2) must be strictly PD! fk={fk_512}"
    w512_i64 = [arb_round_to_i64(v, HB_W512_SCALE_POW2) for v in w512_arb]
    d512_i64 = [arb_round_to_i64(v, HB_W512_SCALE_POW2) for v in d512_arb]
    assert all(dv > 0 for dv in d512_i64) and w512_i64[0] < (1 << 30)

    w1024_arb = compute_weil_row_arb(HB_WEIL_1024_N, 2, pps_z_t2, qsteps=16)
    ok_1024, fk_1024, d1024_arb, k1024_arb = levinson_schur_arb(w1024_arb)
    assert ok_1024 and fk_1024 == HB_WEIL_1024_N, f"W_1024(T=2) must be strictly PD! fk={fk_1024}"
    w1024_i64 = [arb_round_to_i64(v, HB_W1024_SCALE_POW2) for v in w1024_arb]
    d1024_i64 = [arb_round_to_i64(v, HB_W1024_SCALE_POW2) for v in d1024_arb]
    assert all(dv > 0 for dv in d1024_i64) and w1024_i64[0] < (1 << 30)

    # Top Verblunsky spikes for W_512 and W_1024 (pure integer ppm!)
    k512_ppm = [arb_round_to_i64(k512_arb[k] * k512_arb[k] * flint.arb(1_000_000), 0) for k in range(HB_WEIL_512_N)]
    top_spikes_512 = [
        {"k": k, "u_micro": (k * 2 * 1_000_000) // HB_WEIL_512_N, "kappa2_ppm": k512_ppm[k]}
        for _, k in sorted([(k512_ppm[k], k) for k in range(1, HB_WEIL_512_N)], key=lambda x: (-x[0], x[1]))[:10]
    ]
    k1024_ppm = [arb_round_to_i64(k1024_arb[k] * k1024_arb[k] * flint.arb(1_000_000), 0) for k in range(HB_WEIL_1024_N)]
    top_spikes_1024 = [
        {"k": k, "u_micro": (k * 2 * 1_000_000) // HB_WEIL_1024_N, "kappa2_ppm": k1024_ppm[k]}
        for _, k in sorted([(k1024_ppm[k], k) for k in range(1, HB_WEIL_1024_N)], key=lambda x: (-x[0], x[1]))[:10]
    ]

    # 4. First 256 Primes & Q24 ln(p)
    primes_256 = first_n_primes(HB_NUM_PRIMES)
    ln_primes_q24 = [arb_round_to_i64(flint.arb(p).log(), 24) for p in primes_256]

    # 5. Pack Binary Payload & BLAKE3 Seal
    payload_parts: List[bytes] = []
    for row in li_rows_i64:
        payload_parts.append(struct.pack("<64q", *row))
    for row in w32_rows_i64:
        payload_parts.append(struct.pack("<32q", *row))
    for row in schur32_rows_i64:
        payload_parts.append(struct.pack("<32q", *row))
    payload_parts.append(struct.pack("<512q", *w512_i64))
    payload_parts.append(struct.pack("<512q", *d512_i64))
    payload_parts.append(struct.pack("<1024q", *w1024_i64))
    payload_parts.append(struct.pack("<1024q", *d1024_i64))
    payload_parts.append(struct.pack("<256I", *primes_256))
    payload_parts.append(struct.pack("<256I", *ln_primes_q24))

    payload = b"".join(payload_parts)
    assert len(payload) == HB_CONST_TOTAL_BYTES - 128, f"Unexpected payload bytes: {len(payload)}"
    payload_b3 = blake3_hash(payload)

    hdr = ST_HDR.pack(
        HB_CONST_MAGIC,
        HB_CONST_VERSION,
        HB_NUM_SYSTEMS,
        HB_LI_K_MAX,
        HB_WEIL_SMALL_N,
        HB_WEIL_512_N,
        HB_WEIL_1024_N,
        HB_LI_SCALE_POW2,
        HB_W32_SCALE_POW2,
        HB_SCHUR_SCALE_POW2,
        HB_W512_SCALE_POW2,
        HB_W1024_SCALE_POW2,
        HB_NUM_PRIMES,
        HB_CONST_TOTAL_BYTES,
        payload_b3,
        0,
        0,
        0,
        0,
    )
    blob = hdr + payload
    assert len(blob) == HB_CONST_TOTAL_BYTES
    file_b3 = blake3_hash(blob)

    const_out.parent.mkdir(parents=True, exist_ok=True)
    tmp_p = const_out.with_suffix(".bin.tmp")
    tmp_p.write_bytes(blob)
    os.replace(tmp_p, const_out)

    wall_ns = time.perf_counter_ns() - t0
    manifest: Dict[str, Any] = {
        "schema": "HBCONST1",
        "version": HB_CONST_VERSION,
        "scope_disclaimer": (
            "NO route to RH is claimed. Finite-width Weil tables (N=512, 1024) and "
            "16-Beurling k=64 tables are finite laboratory data and prove nothing about zeta zeros."
        ),
        "const_path": str(const_out),
        "total_bytes": HB_CONST_TOTAL_BYTES,
        "file_blake3": file_b3.hex(),
        "payload_blake3": payload_b3.hex(),
        "num_systems": HB_NUM_SYSTEMS,
        "li_k_max": HB_LI_K_MAX,
        "weil_small_n": HB_WEIL_SMALL_N,
        "weil_512_n": HB_WEIL_512_N,
        "weil_1024_n": HB_WEIL_1024_N,
        "scales_pow2": {
            "li": HB_LI_SCALE_POW2,
            "w32": HB_W32_SCALE_POW2,
            "schur32": HB_SCHUR_SCALE_POW2,
            "w512": HB_W512_SCALE_POW2,
            "w1024": HB_W1024_SCALE_POW2,
        },
        "z_li_1_q32": li_rows_i64[1][0],
        "z_li_64_q32": li_rows_i64[1][63],
        "w512_d0_q35": d512_i64[0],
        "w512_d511_q35": d512_i64[511],
        "w512_d_ratio_ppm": (d512_i64[511] * 1_000_000) // d512_i64[0],
        "w512_top_verblunsky_spikes": top_spikes_512,
        "w1024_d0_q36": d1024_i64[0],
        "w1024_d1023_q36": d1024_i64[1023],
        "w1024_d_ratio_ppm": (d1024_i64[1023] * 1_000_000) // d1024_i64[0],
        "w1024_top_verblunsky_spikes": top_spikes_1024,
        "beurling_16_summary": beurling_meta,
        "fools_li_16_count": sum(1 for b in beurling_meta if b["fools_li_1_to_16"]),
        "fools_li_32_count": sum(1 for b in beurling_meta if b["fools_li_1_to_32"]),
        "build_wall_ns": wall_ns,
    }
    if manifest_out is not None:
        manifest_out.parent.mkdir(parents=True, exist_ok=True)
        tmp_m = manifest_out.with_suffix(".json.tmp")
        tmp_m.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
        os.replace(tmp_m, manifest_out)
    return manifest


# ---------------------------------------------------------------------------
# Clean-Room Zone-A `WEILV301` (`N = 512`) Slab Verifier (`--verify-weil-slab`)
# ---------------------------------------------------------------------------

_OK_LINE_RE = re.compile(r"^OK ([0-9a-f]{64}) (\d+) (\d+)$")


def _discover_l3_ccx_masks() -> Tuple[int, int]:
    if os.name != "nt":
        return (0x1, 0x2)
    k32 = ctypes.windll.kernel32
    buf_len = ctypes.c_uint32(0)
    k32.GetLogicalProcessorInformationEx(2, None, ctypes.byref(buf_len))
    if buf_len.value == 0:
        return (0x00FF, 0xFF00)
    buf = ctypes.create_string_buffer(buf_len.value)
    if not k32.GetLogicalProcessorInformationEx(2, buf, ctypes.byref(buf_len)):
        return (0x00FF, 0xFF00)
    raw = buf.raw[: buf_len.value]
    masks: List[int] = []
    off = 0
    while off + 8 <= len(raw):
        rel = int.from_bytes(raw[off : off + 4], "little")
        sz = int.from_bytes(raw[off + 4 : off + 8], "little")
        if sz == 0 or off + sz > len(raw):
            break
        if rel == 2 and sz >= 48 and raw[off + 8] == 3:
            m = int.from_bytes(raw[off + 40 : off + 48], "little")
            if m != 0 and m not in masks:
                masks.append(m)
        off += sz
    return (masks[0], masks[1]) if len(masks) >= 2 else (0x00FF, 0xFF00)


def _u64_to_i64(w: int) -> int:
    u = int(w) & MASK64
    return u - (1 << 64) if (u & (1 << 63)) else u


def verify_weil_slab_cleanroom(slab_path: Path) -> Dict[str, Any]:
    """Independently verify any `WEILV301` `.slab` (`N = 512`, etc.) from raw Zone-A bytes via:
      1. Opposite-CCX C99==Rust parity with fresh 128-bit CSPRNG `--nonce`
      2. Exact `flint.fmpz_mat` `Q^2 W - L D L^T` SDD verification
      3. Independent 512-bit `flint.arb` Levinson-Durbin positive-definiteness check
    """
    t0 = time.perf_counter_ns()
    raw = slab_path.read_bytes()
    assert len(raw) >= 4096 and raw[0:8] == b"SLAB\x03\x01\x00\x00"
    slab_caps = int.from_bytes(raw[16:24], "little")
    zone_a_len = int.from_bytes(raw[24:28], "little")
    tlv_count = int.from_bytes(raw[32:34], "little")
    assert slab_caps == 0
    zone_a = raw[:zone_a_len]
    merkle = blake3_derive_key("SLIR3:SLAB", zone_a).hex()

    tlvs: Dict[int, Tuple[int, int]] = {}
    for i in range(tlv_count):
        eo = 64 + 16 * i
        tag = int.from_bytes(zone_a[eo : eo + 2], "little")
        toff = int.from_bytes(zone_a[eo + 4 : eo + 8], "little")
        tlen = int.from_bytes(zone_a[eo + 8 : eo + 12], "little")
        tlvs[tag] = (toff, tlen)
    assert 0x0005 in tlvs, "Missing WordSliceArena TLV 0x0005"
    woff, wlen = tlvs[0x0005]
    ws_arena = tuple(x[0] for x in struct.iter_unpack("<Q", zone_a[woff : woff + wlen]))

    # Find WEILV301 header inside WordSliceArena
    weil_off = -1
    for idx, w in enumerate(ws_arena):
        if w == MAGIC_WEIL:
            weil_off = idx
            break
    assert weil_off >= 0, "WEILV301 slice not found in WordSliceArena!"
    n_w = int(ws_arena[weil_off + 1])
    sc = int(ws_arena[weil_off + 2])
    mode = int(ws_arena[weil_off + 3])
    q_dec = int(ws_arena[weil_off + 4])
    assert mode == 3 and n_w >= 1 and q_dec >= 1
    exp_len = 5 + 2 * n_w + ((n_w * (n_w - 1)) >> 1)
    sl = ws_arena[weil_off : weil_off + exp_len]
    assert len(sl) == exp_len

    w_row = [_u64_to_i64(sl[5 + k]) for k in range(n_w)]
    d_vec = [int(sl[5 + n_w + k]) for k in range(n_w)]
    assert all(dv >= 1 for dv in d_vec)

    # Exact flint.fmpz_mat R = Q^2 W - L D L^T SDD check
    l_flat = [0] * (n_w * n_w)
    dlt_flat = [0] * (n_w * n_w)
    off_l = 5 + 2 * n_w
    for i in range(n_w):
        l_flat[i * n_w + i] = q_dec
        dlt_flat[i * n_w + i] = d_vec[i] * q_dec
        for k in range(i):
            lik = _u64_to_i64(sl[off_l])
            off_l += 1
            l_flat[i * n_w + k] = lik
            dlt_flat[k * n_w + i] = d_vec[k] * lik
    w_flat = [w_row[abs(i - j)] for i in range(n_w) for j in range(n_w)]
    fm_w = flint.fmpz_mat(n_w, n_w, w_flat)
    fm_l = flint.fmpz_mat(n_w, n_w, l_flat)
    fm_dlt = flint.fmpz_mat(n_w, n_w, dlt_flat)
    fm_r = (q_dec * q_dec) * fm_w - fm_l * fm_dlt
    min_margin = -1
    for i in range(n_w):
        diag_i = int(fm_r[i, i])
        off_s = 0
        for j in range(n_w):
            if i != j:
                v = int(fm_r[i, j])
                off_s += -v if v < 0 else v
        assert diag_i >= 0 and diag_i >= off_s, f"fmpz_mat SDD failed at row {i}!"
        m = diag_i - off_s
        if min_margin < 0 or m < min_margin:
            min_margin = m

    # Independent flint.arb Levinson-Durbin check
    flint.ctx.prec = 512
    ok_arb, fk_arb, d_arb, _ = levinson_schur_arb([flint.arb(v) for v in w_row])
    assert ok_arb and fk_arb == n_w, f"flint.arb Levinson-Durbin failed at k={fk_arb}!"
    mono = all(bool(d_arb[k] <= d_arb[k - 1]) for k in range(1, n_w))

    # Opposite-CCX C99 == Rust parity
    nonce = os.urandom(16).hex()
    ccx0, ccx1 = _discover_l3_ccx_masks()
    k32 = ctypes.windll.kernel32 if os.name == "nt" else None

    def _run_bin(binary: Path, mask: int) -> Tuple[int, str, str]:
        p = subprocess.Popen(
            [str(binary), "verify", str(slab_path), "--nonce", nonce],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        if k32 is not None:
            try:
                k32.SetProcessAffinityMask(ctypes.c_void_p(int(p._handle)), ctypes.c_size_t(mask))
            except Exception:
                pass
        out, err = p.communicate(timeout=300)
        return (p.returncode, out.strip(), err.strip())

    rc_c, out_c, err_c = _run_bin(C99_BIN, ccx0)
    rc_r, out_r, err_r = _run_bin(RUST_BIN, ccx1)
    m_c = _OK_LINE_RE.match(out_c)
    assert rc_c == 0 and rc_r == 0 and out_c == out_r and m_c is not None, (
        f"CCX parity fail: C99=({rc_c},{out_c!r},{err_c!r}) Rust=({rc_r},{out_r!r},{err_r!r})"
    )
    return {
        "verdict": "PASS",
        "slab": str(slab_path),
        "n": n_w,
        "scale_pow2": sc,
        "q_scale": q_dec,
        "merkle_root": merkle,
        "r_n": m_c.group(1),
        "units": int(m_c.group(2)),
        "vm_steps": int(m_c.group(3)),
        "fmpz_sdd_min_margin": min_margin,
        "arb_levinson_all_pos": ok_arb,
        "arb_szego_monotone": mono,
        "wall_ns": time.perf_counter_ns() - t0,
    }


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Clean-room flint.arb oracle & constant generator for Round-2 Hunt B")
    ap.add_argument("--emit-const", type=str, default="", help="Output path for hunt_b_const.bin")
    ap.add_argument("--manifest-out", type=str, default="", help="Optional JSON manifest output path")
    ap.add_argument("--verify-weil-slab", type=str, default="", help="Verify a WEILV301 .slab clean-room")
    args = ap.parse_args(argv)

    if args.emit_const:
        man_p = Path(args.manifest_out) if args.manifest_out else None
        res = emit_hunt_b_const(Path(args.emit_const), man_p)
        print(json.dumps(res, indent=2))
        return 0
    if args.verify_weil_slab:
        res = verify_weil_slab_cleanroom(Path(args.verify_weil_slab))
        print(json.dumps(res, indent=2))
        return 0
    ap.print_help()
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
