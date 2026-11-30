"""Pure-integer constant-buffer builder for Round-3 Slot-0 GF(2) Tensor-Rank Harvester (`hunts_r3/tensor_f2`).

Generates `E:\\math-big-bang-v2\\hunts_r3\\const\\r3_tensor_f2_const.bin` (51,776 bytes,
64-byte aligned) plus sidecar pure-integer manifest `r3_tensor_f2_const.json` containing
8 target matrix-multiplication tensors `<n, m, p>` over GF(2) (all factor dims <= 25,
fitting cleanly in 1 x uint32_t) with 4 independently verified (`0` basis-pair errors)
exact seed decompositions per shape (32 verified seeds total):
  * tidx=0: <3,3,3> (schoolbook 27, WR=23, hunt <= 22)
  * tidx=1: <3,3,4> (schoolbook 36, WR=29, hunt <= 28)
  * tidx=2: <3,4,4> (schoolbook 48, WR=38, hunt <= 37)
  * tidx=3: <4,4,4> (schoolbook 64, Strassen 49, WR=47, hunt <= 46)
  * tidx=4: <3,4,5> (schoolbook 60, WR=47, hunt <= 46)
  * tidx=5: <4,4,5> (schoolbook 80, WR=60, hunt <= 59)
  * tidx=6: <4,5,5> (schoolbook 100, WR=76, hunt <= 75)
  * tidx=7: <5,5,5> (schoolbook 125, WR=93, hunt <= 92)

Strictly pure-integer: ZERO floats, ZERO `/` float division, ZERO modifications to sealed files.
"""

from __future__ import annotations

import json
import struct
import sys
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import gpu_runtime as GR  # noqa: E402

R3_F2_CONST_MAGIC: int = 0x52334632544E5301  # "R3F2TNS\x01"
R3_F2_CONST_VERSION: int = 1
R3_F2_NUM_SHAPES: int = 8
R3_F2_SEEDS_PER_SHAPE: int = 4
R3_F2_MAX_RANK: int = 128

R3_F2_HEADER_BYTES: int = 64
R3_F2_SHAPE_META_BYTES: int = 64
R3_F2_SEED_SCHEME_BYTES: int = 1600  # 64 B header + 3 * 128 * 4 B
R3_F2_CONST_TOTAL_BYTES: int = (
    R3_F2_HEADER_BYTES
    + R3_F2_NUM_SHAPES * R3_F2_SHAPE_META_BYTES
    + R3_F2_NUM_SHAPES * R3_F2_SEEDS_PER_SHAPE * R3_F2_SEED_SCHEME_BYTES
)  # 64 + 512 + 51200 = 51,776 B

DEFAULT_CONST_BIN: Path = Path(r"E:\math-big-bang-v2\hunts_r3\const\r3_tensor_f2_const.bin")
DEFAULT_CONST_JSON: Path = Path(r"E:\math-big-bang-v2\hunts_r3\const\r3_tensor_f2_const.json")

MASK32: int = 0xFFFFFFFF
MASK64: int = 0xFFFFFFFFFFFFFFFF

# Pinned 2025/2026 GF(2) World-Record Benchmarks (tidx = 0..7)
TARGET_SHAPES: Tuple[Tuple[int, str, int, int, int, int, str], ...] = (
    (0, "MM_3x3x3_F2", 3, 3, 3, 23, "Laderman 1976 (F2 rank 23; <23 open)"),
    (1, "MM_3x3x4_F2", 3, 3, 4, 29, "Smirnov / Kauers-Moosbauer (F2 rank 29)"),
    (2, "MM_3x4x4_F2", 3, 4, 4, 38, "Kauers-Moosbauer (F2 rank 38)"),
    (3, "MM_4x4x4_F2", 4, 4, 4, 47, "AlphaTensor 2022 (F2 rank 47; Strassen 49)"),
    (4, "MM_3x4x5_F2", 3, 4, 5, 47, "Kauers-Moosbauer (F2 rank 47)"),
    (5, "MM_4x4x5_F2", 4, 4, 5, 60, "Kauers-Moosbauer (F2 rank 60)"),
    (6, "MM_4x5x5_F2", 4, 5, 5, 76, "Kauers-Moosbauer / Moosbauer-Poole (F2 rank 76)"),
    (7, "MM_5x5x5_F2", 5, 5, 5, 93, "Moosbauer-Poole 2025 (F2 rank 93)"),
)

Scheme = Tuple[List[int], List[int], List[int]]


# ---------------------------------------------------------------------------
# Pure-Integer PRNG & Scheme Hashing (Matches `r3_tensor_f2.hip` Bit-for-Bit)
# ---------------------------------------------------------------------------

def sm64_mix(z: int) -> int:
    z &= MASK64
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
    return (z ^ (z >> 31)) & MASK64


def sm64_next(st: int) -> Tuple[int, int]:
    st = (st + 0x9E3779B97F4A7C15) & MASK64
    return st, sm64_mix(st)


def hash_scheme_f2(u_list: Sequence[int], v_list: Sequence[int], w_list: Sequence[int]) -> Tuple[int, int]:
    """Order-independent canonical 128-bit digest of an F2 tensor decomposition (matches GPU!)."""
    r = len(u_list)
    h0 = (0x5233463253494730 ^ (r * 0x9E3779B97F4A7C15)) & MASK64
    h1 = (0x5233463253494731 ^ ((r << 32) | r)) & MASK64
    for i in range(r):
        ui = u_list[i] & MASK32
        vi = v_list[i] & MASK32
        wi = w_list[i] & MASK32
        a = (ui | (vi << 32)) & MASK64
        b = (wi | ((ui ^ vi) << 32)) & MASK64
        m0 = sm64_mix(a ^ sm64_mix(b ^ 0xA0761D6478BD642F))
        m1 = sm64_mix(b ^ sm64_mix(a ^ 0xE7037ED1A0B428DB))
        h0 ^= m0
        h1 = (h1 + m1) & MASK64
    return (sm64_mix(h0 ^ r), sm64_mix(h1 ^ (r << 16)))


# ---------------------------------------------------------------------------
# Exact GF(2) Tensor Verification on ALL `(n*m) * (m*p)` Basis Pairs
# ---------------------------------------------------------------------------

def verify_gf2_mm(
    n: int,
    m: int,
    p: int,
    u_list: Sequence[int],
    v_list: Sequence[int],
    w_list: Sequence[int],
) -> int:
    """Return exact count of mismatched output bits across all `(n*m)*(m*p)` basis input pairs."""
    dim_a = n * m
    dim_b = m * p
    dim_c = n * p
    mask_a = (1 << dim_a) - 1
    mask_b = (1 << dim_b) - 1
    mask_c = (1 << dim_c) - 1
    r = len(u_list)
    if r != len(v_list) or r != len(w_list):
        return 1 << 30

    # Check bounds and non-zero invariant
    for t in range(r):
        ut = u_list[t]
        vt = v_list[t]
        wt = w_list[t]
        if ut <= 0 or vt <= 0 or wt <= 0:
            return 1 << 29
        if (ut & ~mask_a) != 0 or (vt & ~mask_b) != 0 or (wt & ~mask_c) != 0:
            return 1 << 28

    # Pre-index terms by input bit a in A and b in B for fast exact verification
    by_a: List[List[int]] = [[] for _ in range(dim_a)]
    for t in range(r):
        ut = u_list[t]
        for a in range(dim_a):
            if (ut >> a) & 1:
                by_a[a].append(t)

    err_bits = 0
    for i in range(n):
        for k1 in range(m):
            a = i * m + k1
            ts_a = by_a[a]
            for k2 in range(m):
                for j in range(p):
                    b = k2 * p + j
                    acc = 0
                    for t in ts_a:
                        if (v_list[t] >> b) & 1:
                            acc ^= w_list[t]
                    expected = (1 << (i * p + j)) if (k1 == k2) else 0
                    if acc != expected:
                        err_bits += (acc ^ expected).bit_count()
    return err_bits


def simplify_scheme(u_list: List[int], v_list: List[int], w_list: List[int]) -> Scheme:
    """Remove any zero triples and greedily merge any pairs sharing 2 factors over GF(2)."""
    u = list(u_list)
    v = list(v_list)
    w = list(w_list)
    changed = True
    while changed:
        changed = False
        # Drop zeros
        nu: List[int] = []
        nv: List[int] = []
        nw: List[int] = []
        for ui, vi, wi in zip(u, v, w):
            if ui != 0 and vi != 0 and wi != 0:
                nu.append(ui)
                nv.append(vi)
                nw.append(wi)
            else:
                changed = True
        u, v, w = nu, nv, nw

        # Merge any pair sharing two factors
        r = len(u)
        merged = False
        for i in range(r):
            ui, vi, wi = u[i], v[i], w[i]
            for j in range(i + 1, r):
                if ui == u[j] and vi == v[j]:
                    w[i] ^= w[j]
                    u.pop(j)
                    v.pop(j)
                    w.pop(j)
                    merged = True
                    changed = True
                    break
                if ui == u[j] and wi == w[j]:
                    v[i] ^= v[j]
                    u.pop(j)
                    v.pop(j)
                    w.pop(j)
                    merged = True
                    changed = True
                    break
                if vi == v[j] and wi == w[j]:
                    u[i] ^= u[j]
                    u.pop(j)
                    v.pop(j)
                    w.pop(j)
                    merged = True
                    changed = True
                    break
            if merged:
                break
    return (u, v, w)


# ---------------------------------------------------------------------------
# Exact Algebraic Constructors & Tensor Operations
# ---------------------------------------------------------------------------

def schoolbook_scheme(n: int, m: int, p: int) -> Scheme:
    u: List[int] = []
    v: List[int] = []
    w: List[int] = []
    for i in range(n):
        for k in range(m):
            for j in range(p):
                u.append(1 << (i * m + k))
                v.append(1 << (k * p + j))
                w.append(1 << (i * p + j))
    return (u, v, w)


def strassen_222() -> Scheme:
    """Exact 7-multiplication Strassen decomposition of <2,2,2> over GF(2)."""
    def ma(cells: Sequence[Tuple[int, int]]) -> int:
        x = 0
        for r, c in cells:
            x |= 1 << (r * 2 + c)
        return x

    # M1 = (a00+a11)(b00+b11) -> c00, c11
    # M2 = (a10+a11)b00       -> c10, c11
    # M3 = a00(b01+b11)       -> c01, c11
    # M4 = a11(b10+b00)       -> c00, c10
    # M5 = (a00+a01)b11       -> c00, c01
    # M6 = (a10+a00)(b00+b01) -> c11
    # M7 = (a01+a11)(b10+b11) -> c00
    spec = [
        ([(0, 0), (1, 1)], [(0, 0), (1, 1)], [(0, 0), (1, 1)]),
        ([(1, 0), (1, 1)], [(0, 0)], [(1, 0), (1, 1)]),
        ([(0, 0)], [(0, 1), (1, 1)], [(0, 1), (1, 1)]),
        ([(1, 1)], [(1, 0), (0, 0)], [(0, 0), (1, 0)]),
        ([(0, 0), (0, 1)], [(1, 1)], [(0, 0), (0, 1)]),
        ([(1, 0), (0, 0)], [(0, 0), (0, 1)], [(1, 1)]),
        ([(0, 1), (1, 1)], [(1, 0), (1, 1)], [(0, 0)]),
    ]
    u = [ma(a) for a, _, _ in spec]
    v = [ma(b) for _, b, _ in spec]
    w = [ma(c) for _, _, c in spec]
    assert verify_gf2_mm(2, 2, 2, u, v, w) == 0
    return (u, v, w)


def laderman_333() -> Scheme:
    """Exact 23-multiplication Laderman (1976) decomposition of <3,3,3> reduced mod 2."""
    def m3(cells: Sequence[Tuple[int, int]]) -> int:
        x = 0
        for r, c in cells:
            x |= 1 << ((r - 1) * 3 + (c - 1))
        return x

    a_terms = [
        [(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (3, 2), (3, 3)],
        [(1, 1), (2, 1)],
        [(2, 2)],
        [(1, 1), (2, 1), (2, 2)],
        [(2, 1), (2, 2)],
        [(1, 1)],
        [(1, 1), (3, 1), (3, 2)],
        [(1, 1), (3, 1)],
        [(3, 1), (3, 2)],
        [(1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 1), (3, 2)],
        [(3, 2)],
        [(1, 3), (3, 2), (3, 3)],
        [(1, 3), (3, 3)],
        [(1, 3)],
        [(3, 2), (3, 3)],
        [(1, 3), (2, 2), (2, 3)],
        [(1, 3), (2, 3)],
        [(2, 2), (2, 3)],
        [(1, 2)],
        [(2, 3)],
        [(2, 1)],
        [(3, 1)],
        [(3, 3)],
    ]
    b_terms = [
        [(2, 2)],
        [(1, 2), (2, 2)],
        [(1, 1), (1, 2), (2, 1), (2, 2), (2, 3), (3, 1), (3, 3)],
        [(1, 1), (1, 2), (2, 2)],
        [(1, 1), (1, 2)],
        [(1, 1)],
        [(1, 1), (1, 3), (2, 3)],
        [(1, 3), (2, 3)],
        [(1, 1), (1, 3)],
        [(2, 3)],
        [(1, 1), (1, 3), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2)],
        [(2, 2), (3, 1), (3, 2)],
        [(2, 2), (3, 2)],
        [(3, 1)],
        [(3, 1), (3, 2)],
        [(2, 3), (3, 1), (3, 3)],
        [(2, 3), (3, 3)],
        [(3, 1), (3, 3)],
        [(2, 1)],
        [(3, 2)],
        [(1, 3)],
        [(1, 2)],
        [(3, 3)],
    ]
    c_uses: Dict[Tuple[int, int], List[int]] = {
        (1, 1): [6, 14, 19],
        (1, 2): [1, 4, 5, 6, 12, 14, 15],
        (1, 3): [6, 7, 9, 10, 14, 16, 18],
        (2, 1): [2, 3, 4, 6, 14, 16, 17],
        (2, 2): [2, 4, 5, 6, 20],
        (2, 3): [14, 16, 17, 18, 21],
        (3, 1): [6, 7, 8, 11, 12, 13, 14],
        (3, 2): [12, 13, 14, 15, 22],
        (3, 3): [6, 7, 8, 9, 23],
    }
    c_terms: List[List[Tuple[int, int]]] = [[] for _ in range(23)]
    for rc, mlist in c_uses.items():
        for mid in mlist:
            c_terms[mid - 1].append(rc)

    u = [m3(a_terms[i]) for i in range(23)]
    v = [m3(b_terms[i]) for i in range(23)]
    w = [m3(c_terms[i]) for i in range(23)]
    assert verify_gf2_mm(3, 3, 3, u, v, w) == 0
    return (u, v, w)


def _transpose_mask(mask: int, rows: int, cols: int) -> int:
    out = 0
    for r in range(rows):
        for c in range(cols):
            if (mask >> (r * cols + c)) & 1:
                out |= 1 << (c * rows + r)
    return out


def transpose_scheme(scheme: Scheme, n: int, m: int, p: int) -> Scheme:
    """Map <n, m, p> -> <p, m, n> via (A B)^T = B^T A^T."""
    u, v, w = scheme
    nu = [_transpose_mask(vt, m, p) for vt in v]
    nv = [_transpose_mask(ut, n, m) for ut in u]
    nw = [_transpose_mask(wt, n, p) for wt in w]
    assert verify_gf2_mm(p, m, n, nu, nv, nw) == 0
    return (nu, nv, nw)


def cycle_scheme(scheme: Scheme, n: int, m: int, p: int) -> Scheme:
    """Cyclic trace symmetry <n, m, p> -> <m, p, n>."""
    u, v, w = scheme
    nu = list(v)
    nv = [_transpose_mask(wt, n, p) for wt in w]
    nw = [_transpose_mask(ut, n, m) for ut in u]
    assert verify_gf2_mm(m, p, n, nu, nv, nw) == 0
    return (nu, nv, nw)


def _col0_mask(rows: int, cols: int) -> int:
    mask = 0
    for r in range(rows):
        mask |= 1 << (r * cols)
    return mask


def gl_shear_scheme(
    scheme: Scheme,
    n: int,
    m: int,
    p: int,
    which: int,
    a: int,
    b: int,
) -> Scheme:
    """Exact invertible GL(n)xGL(m)xGL(p) elementary shear conjugation over GF(2).

    which=0 (P-shear in GL(n)): U row b ^= row a, W row a ^= row b.
    which=1 (Q-shear in GL(m)): U col a ^= col b, V row b ^= row a.
    which=2 (R-shear in GL(p)): V col a ^= col b, W col b ^= col a.
    """
    assert a != b
    u, v, w = scheme
    nu = list(u)
    nv = list(v)
    nw = list(w)
    r = len(nu)
    if which == 0:
        assert 0 <= a < n and 0 <= b < n
        rm_a = (1 << m) - 1
        rm_c = (1 << p) - 1
        for k in range(r):
            nu[k] ^= ((nu[k] >> (a * m)) & rm_a) << (b * m)
            nw[k] ^= ((nw[k] >> (b * p)) & rm_c) << (a * p)
    elif which == 1:
        assert 0 <= a < m and 0 <= b < m
        cm_a = _col0_mask(n, m)
        rm_b = (1 << p) - 1
        for k in range(r):
            nu[k] ^= ((nu[k] >> b) & cm_a) << a
            nv[k] ^= ((nv[k] >> (a * p)) & rm_b) << (b * p)
    else:
        assert 0 <= a < p and 0 <= b < p
        cm_b = _col0_mask(m, p)
        cm_c = _col0_mask(n, p)
        for k in range(r):
            nv[k] ^= ((nv[k] >> b) & cm_b) << a
            nw[k] ^= ((nw[k] >> a) & cm_c) << b
    assert verify_gf2_mm(n, m, p, nu, nv, nw) == 0
    return (nu, nv, nw)


def permute_axes_scheme(
    scheme: Scheme,
    n: int,
    m: int,
    p: int,
    row_perm: Sequence[int],
    mid_perm: Sequence[int],
    col_perm: Sequence[int],
) -> Scheme:
    """Permute matrix row/inner/col indices (exact symmetry of <n, m, p>)."""
    u, v, w = scheme
    nu: List[int] = []
    nv: List[int] = []
    nw: List[int] = []
    for ut, vt, wt in zip(u, v, w):
        u2 = 0
        for i in range(n):
            for k in range(m):
                if (ut >> (i * m + k)) & 1:
                    u2 |= 1 << (row_perm[i] * m + mid_perm[k])
        v2 = 0
        for k in range(m):
            for j in range(p):
                if (vt >> (k * p + j)) & 1:
                    v2 |= 1 << (mid_perm[k] * p + col_perm[j])
        w2 = 0
        for i in range(n):
            for j in range(p):
                if (wt >> (i * p + j)) & 1:
                    w2 |= 1 << (row_perm[i] * p + col_perm[j])
        nu.append(u2)
        nv.append(v2)
        nw.append(w2)
    assert verify_gf2_mm(n, m, p, nu, nv, nw) == 0
    return (nu, nv, nw)


def _embed_mask(mask: int, r_small: int, c_small: int, r_off: int, c_off: int, c_big: int) -> int:
    out = 0
    for r in range(r_small):
        for c in range(c_small):
            if (mask >> (r * c_small + c)) & 1:
                out |= 1 << ((r + r_off) * c_big + (c + c_off))
    return out


def block_sum_n(s1: Scheme, n1: int, s2: Scheme, n2: int, m: int, p: int) -> Scheme:
    """Combine <n1, m, p> + <n2, m, p> -> <n1+n2, m, p>."""
    u1, v1, w1 = s1
    u2, v2, w2 = s2
    u = [_embed_mask(x, n1, m, 0, 0, m) for x in u1] + [_embed_mask(x, n2, m, n1, 0, m) for x in u2]
    v = list(v1) + list(v2)
    w = [_embed_mask(x, n1, p, 0, 0, p) for x in w1] + [_embed_mask(x, n2, p, n1, 0, p) for x in w2]
    res = simplify_scheme(u, v, w)
    assert verify_gf2_mm(n1 + n2, m, p, *res) == 0
    return res


def block_sum_m(s1: Scheme, m1: int, s2: Scheme, m2: int, n: int, p: int) -> Scheme:
    """Combine <n, m1, p> + <n, m2, p> -> <n, m1+m2, p>."""
    u1, v1, w1 = s1
    u2, v2, w2 = s2
    mb = m1 + m2
    u = [_embed_mask(x, n, m1, 0, 0, mb) for x in u1] + [_embed_mask(x, n, m2, 0, m1, mb) for x in u2]
    v = [_embed_mask(x, m1, p, 0, 0, p) for x in v1] + [_embed_mask(x, m2, p, m1, 0, p) for x in v2]
    w = list(w1) + list(w2)
    res = simplify_scheme(u, v, w)
    assert verify_gf2_mm(n, mb, p, *res) == 0
    return res


def block_sum_p(s1: Scheme, p1: int, s2: Scheme, p2: int, n: int, m: int) -> Scheme:
    """Combine <n, m, p1> + <n, m, p2> -> <n, m, p1+p2>."""
    u1, v1, w1 = s1
    u2, v2, w2 = s2
    pb = p1 + p2
    u = list(u1) + list(u2)
    v = [_embed_mask(x, m, p1, 0, 0, pb) for x in v1] + [_embed_mask(x, m, p2, 0, p1, pb) for x in v2]
    w = [_embed_mask(x, n, p1, 0, 0, pb) for x in w1] + [_embed_mask(x, n, p2, 0, p1, pb) for x in w2]
    res = simplify_scheme(u, v, w)
    assert verify_gf2_mm(n, m, pb, *res) == 0
    return res


def kronecker_scheme(
    s1: Scheme, n1: int, m1: int, p1: int,
    s2: Scheme, n2: int, m2: int, p2: int,
) -> Scheme:
    """Exact tensor Kronecker product <n1,m1,p1> (x) <n2,m2,p2> -> <n1*n2, m1*m2, p1*p2>."""
    u1, v1, w1 = s1
    u2, v2, w2 = s2
    nb, mb, pb = n1 * n2, m1 * m2, p1 * p2
    u: List[int] = []
    v: List[int] = []
    w: List[int] = []
    for a1, b1, c1 in zip(u1, v1, w1):
        for a2, b2, c2 in zip(u2, v2, w2):
            ua = 0
            for i1 in range(n1):
                for k1 in range(m1):
                    if (a1 >> (i1 * m1 + k1)) & 1:
                        for i2 in range(n2):
                            for k2 in range(m2):
                                if (a2 >> (i2 * m2 + k2)) & 1:
                                    ua |= 1 << ((i1 * n2 + i2) * mb + (k1 * m2 + k2))
            vb = 0
            for k1 in range(m1):
                for j1 in range(p1):
                    if (b1 >> (k1 * p1 + j1)) & 1:
                        for k2 in range(m2):
                            for j2 in range(p2):
                                if (b2 >> (k2 * p2 + j2)) & 1:
                                    vb |= 1 << ((k1 * m2 + k2) * pb + (j1 * p2 + j2))
            wc = 0
            for i1 in range(n1):
                for j1 in range(p1):
                    if (c1 >> (i1 * p1 + j1)) & 1:
                        for i2 in range(n2):
                            for j2 in range(p2):
                                if (c2 >> (i2 * p2 + j2)) & 1:
                                    wc |= 1 << ((i1 * n2 + i2) * pb + (j1 * p2 + j2))
            u.append(ua)
            v.append(vb)
            w.append(wc)
    res = simplify_scheme(u, v, w)
    assert verify_gf2_mm(nb, mb, pb, *res) == 0
    return res


def project_subtensor(scheme: Scheme, nb: int, mb: int, pb: int, n: int, m: int, p: int) -> Scheme:
    """Restrict a valid <nb, mb, pb> scheme to top-left <n, m, p>."""
    u, v, w = scheme
    nu: List[int] = []
    nv: List[int] = []
    nw: List[int] = []
    for ut, vt, wt in zip(u, v, w):
        u2 = 0
        for i in range(n):
            for k in range(m):
                if (ut >> (i * mb + k)) & 1:
                    u2 |= 1 << (i * m + k)
        v2 = 0
        for k in range(m):
            for j in range(p):
                if (vt >> (k * pb + j)) & 1:
                    v2 |= 1 << (k * p + j)
        w2 = 0
        for i in range(n):
            for j in range(p):
                if (wt >> (i * pb + j)) & 1:
                    w2 |= 1 << (i * p + j)
        if u2 != 0 and v2 != 0 and w2 != 0:
            nu.append(u2)
            nv.append(v2)
            nw.append(w2)
    res = simplify_scheme(nu, nv, nw)
    assert verify_gf2_mm(n, m, p, *res) == 0
    return res


# ---------------------------------------------------------------------------
# Fast Deterministic Build-Time Exact GF(2) Flip-Graph Pre-Reducer
# ---------------------------------------------------------------------------

def _fast_reduce_idx(u: List[int], v: List[int], w: List[int], p: int) -> int:
    """Exact cascading reduction after modifying index p; returns count of terms removed."""
    removed = 0
    for _ in range(4):
        r = len(u)
        if p >= r:
            break
        up, vp, wp = u[p], v[p], w[p]
        if up == 0 or vp == 0 or wp == 0:
            last = r - 1
            if p != last:
                u[p], v[p], w[p] = u[last], v[last], w[last]
            u.pop()
            v.pop()
            w.pop()
            removed += 1
            break
        hit = -1
        hit_mode = 0
        for k in range(r):
            if k == p:
                continue
            if u[k] == up and v[k] == vp:
                hit = k
                hit_mode = 1
                break
            if u[k] == up and w[k] == wp:
                hit = k
                hit_mode = 2
                break
            if v[k] == vp and w[k] == wp:
                hit = k
                hit_mode = 3
                break
        if hit < 0:
            break
        if hit_mode == 1:
            w[hit] ^= wp
        elif hit_mode == 2:
            v[hit] ^= vp
        else:
            u[hit] ^= up
        last = r - 1
        if p != last:
            u[p], v[p], w[p] = u[last], v[last], w[last]
            if hit == last:
                hit = p
        u.pop()
        v.pop()
        w.pop()
        removed += 1
        p = hit
    return removed


def deterministic_flip_prereduce(
    scheme: Scheme,
    n: int,
    m: int,
    p: int,
    seed_u64: int,
    steps: int,
    target_rank: int,
    restarts: int = 3,
) -> Scheme:
    """Deterministic pure-integer GF(2) flip-graph + 1-step-lookahead + plus pre-reducer."""
    best_u = list(scheme[0])
    best_v = list(scheme[1])
    best_w = list(scheme[2])
    rng = sm64_mix(seed_u64)

    for rst in range(restarts):
        if len(best_u) <= target_rank:
            break
        u = list(best_u)
        v = list(best_v)
        w = list(best_w)
        ep_best = len(u)
        stag = 0
        p_plus = 1500 + (rst * 500)

        for _ in range(steps):
            r = len(u)
            if r <= target_rank:
                break
            rng, d = sm64_next(rng)

            # Rare Kauers-Moosbauer plus tunneling only on deep stagnation
            if stag >= p_plus and r < min(R3_F2_MAX_RANK - 1, ep_best + 1) and r >= 2:
                i = (d & 0xFFFF) % r
                j_raw = ((d >> 16) & 0xFFFF) % (r - 1)
                j = j_raw + 1 if j_raw >= i else j_raw
                ui, vi, wi = u[i], v[i], w[i]
                uj, vj, wj = u[j], v[j], w[j]
                ptype = (d >> 32) % 3
                if ptype == 0:
                    u.append(ui)
                    v.append(vi ^ vj)
                    w.append(wj)
                    w[i] = wi ^ wj
                    u[j] = ui ^ uj
                elif ptype == 1:
                    u.append(uj)
                    v.append(vi)
                    w.append(wi ^ wj)
                    u[i] = ui ^ uj
                    v[j] = vi ^ vj
                else:
                    u.append(ui ^ uj)
                    v.append(vj)
                    w.append(wi)
                    v[i] = vi ^ vj
                    w[j] = wi ^ wj
                for idx_c in (len(u) - 1, j, i):
                    if 0 <= idx_c < len(u):
                        _fast_reduce_idx(u, v, w, idx_c)
                stag = 0
                if len(u) < ep_best:
                    ep_best = len(u)
                if len(u) < len(best_u):
                    best_u, best_v, best_w = list(u), list(v), list(w)
                continue

            i = (d & 0xFFFF) % r
            ui, vi, wi = u[i], v[i], w[i]
            cands: List[Tuple[int, int]] = []
            for j in range(r):
                if j == i:
                    continue
                if u[j] == ui:
                    cands.append((0, j))
                if v[j] == vi:
                    cands.append((1, j))
                if w[j] == wi:
                    cands.append((2, j))
            if not cands:
                stag += 1
                continue

            # 1-step reduction lookahead across partners of i
            chosen: Optional[Tuple[int, int, int]] = None
            for ax, j in cands:
                uj, vj, wj = u[j], v[j], w[j]
                if ax == 0:
                    vn = vi ^ vj
                    wn = wi ^ wj
                    if vn == 0 or wn == 0:
                        chosen = (0, j, 0)
                        break
                    for k in range(r):
                        if k == i or k == j:
                            continue
                        uk, vk, wk = u[k], v[k], w[k]
                        if (uk == ui and (vk == vn or wk == wn)) or (vk == vn and wk == wi) or (vk == vj and wk == wn):
                            chosen = (0, j, 0)
                            break
                        if (vk == vn and wk == wj) or (vk == vi and wk == wn):
                            chosen = (0, j, 1)
                            break
                elif ax == 1:
                    un = ui ^ uj
                    wn = wi ^ wj
                    if un == 0 or wn == 0:
                        chosen = (1, j, 0)
                        break
                    for k in range(r):
                        if k == i or k == j:
                            continue
                        uk, vk, wk = u[k], v[k], w[k]
                        if (vk == vi and (uk == un or wk == wn)) or (uk == un and wk == wi) or (uk == uj and wk == wn):
                            chosen = (1, j, 0)
                            break
                        if (uk == un and wk == wj) or (uk == ui and wk == wn):
                            chosen = (1, j, 1)
                            break
                else:
                    un = ui ^ uj
                    vn = vi ^ vj
                    if un == 0 or vn == 0:
                        chosen = (2, j, 0)
                        break
                    for k in range(r):
                        if k == i or k == j:
                            continue
                        uk, vk, wk = u[k], v[k], w[k]
                        if (wk == wi and (uk == un or vk == vn)) or (uk == un and vk == vi) or (uk == uj and vk == vn):
                            chosen = (2, j, 0)
                            break
                        if (uk == un and vk == vj) or (uk == ui and vk == vn):
                            chosen = (2, j, 1)
                            break
                if chosen is not None:
                    break

            if chosen is None:
                ax, j = cands[((d >> 16) & 0xFFFF) % len(cands)]
                direction = (d >> 32) & 1
            else:
                ax, j, direction = chosen

            if ax == 0:
                if direction == 0:
                    v[i] ^= v[j]
                    w[j] ^= w[i]
                else:
                    v[j] ^= v[i]
                    w[i] ^= w[j]
            elif ax == 1:
                if direction == 0:
                    u[i] ^= u[j]
                    w[j] ^= w[i]
                else:
                    u[j] ^= u[i]
                    w[i] ^= w[j]
            else:
                if direction == 0:
                    u[i] ^= u[j]
                    v[j] ^= v[i]
                else:
                    u[j] ^= u[i]
                    v[i] ^= v[j]

            old_r = len(u)
            rem_i = _fast_reduce_idx(u, v, w, i)
            if rem_i > 0 and j >= len(u):
                j = i if (j == old_r - 1 and i < len(u)) else -1
            if 0 <= j < len(u):
                _fast_reduce_idx(u, v, w, j)

            if len(u) < ep_best:
                ep_best = len(u)
                stag = 0
            else:
                stag += 1
            if len(u) < len(best_u):
                best_u = list(u)
                best_v = list(v)
                best_w = list(w)

    assert verify_gf2_mm(n, m, p, best_u, best_v, best_w) == 0
    return (best_u, best_v, best_w)


# ---------------------------------------------------------------------------
# Construct All 32 Verified Seed Schemes Across All 8 Target Shapes
# ---------------------------------------------------------------------------

def uneven_strassen(
    n0: int, n1: int, m0: int, m1: int, p0: int, p1: int,
    sub_schemes: Dict[Tuple[int, int, int], Scheme],
) -> Scheme:
    """Exact uneven-block Strassen composition for <n0+n1, m0+m1, p0+p1> with n1<=n0, m1<=m0, p1<=p0."""
    assert n1 <= n0 and m1 <= m0 and p1 <= p0
    nb, mb, pb = n0 + n1, m0 + m1, p0 + p1

    def get_sub(a: int, b: int, c: int) -> Scheme:
        if (a, b, c) in sub_schemes:
            return sub_schemes[(a, b, c)]
        return schoolbook_scheme(a, b, c)

    # Embed a block mask of shape (rs, cs) into two possible block quadrants (r_off, c_off)
    def lift_a(mask: int, rs: int, cs: int, blocks: Sequence[Tuple[int, int, int, int]]) -> int:
        # blocks: list of (r_off, c_off, r_lim, c_lim)
        out = 0
        for r in range(rs):
            for c in range(cs):
                if (mask >> (r * cs + c)) & 1:
                    for ro, co, rl, cl in blocks:
                        if r < rl and c < cl:
                            out |= 1 << ((ro + r) * mb + (co + c))
        return out

    def lift_b(mask: int, rs: int, cs: int, blocks: Sequence[Tuple[int, int, int, int]]) -> int:
        out = 0
        for r in range(rs):
            for c in range(cs):
                if (mask >> (r * cs + c)) & 1:
                    for ro, co, rl, cl in blocks:
                        if r < rl and c < cl:
                            out |= 1 << ((ro + r) * pb + (co + c))
        return out

    def lift_c(mask: int, rs: int, cs: int, blocks: Sequence[Tuple[int, int, int, int]]) -> int:
        out = 0
        for r in range(rs):
            for c in range(cs):
                if (mask >> (r * cs + c)) & 1:
                    for ro, co, rl, cl in blocks:
                        if r < rl and c < cl:
                            out |= 1 << ((ro + r) * pb + (co + c))
        return out

    # 7 Strassen products with exact tight sub-dimensions:
    # M1 = (A00 + A11)(B00 + B11) -> C00, C11  [dim: (n0, m0, p0)]
    # M2 = (A10 + A11)(B00)       -> C10, C11  [dim: (n1, m0, p0)]
    # M3 = (A00)(B01 + B11)       -> C01, C11  [dim: (n0, m0, p1)]
    # M4 = (A11)(B10 + B00)       -> C00, C10  [dim: (n1, m1, p0)]
    # M5 = (A00 + A01)(B11)       -> C00, C01  [dim: (n0, m1, p1)]
    # M6 = (A10 + A00)(B00 + B01) -> C11       [dim: (n1, m0, p1)]
    # M7 = (A01 + A11)(B10 + B11) -> C00       [dim: (n0, m1, p0)]
    A00 = (0, 0, n0, m0)
    A01 = (0, m0, n0, m1)
    A10 = (n0, 0, n1, m0)
    A11 = (n0, m0, n1, m1)
    B00 = (0, 0, m0, p0)
    B01 = (0, p0, m0, p1)
    B10 = (m0, 0, m1, p0)
    B11 = (m0, p0, m1, p1)
    C00 = (0, 0, n0, p0)
    C01 = (0, p0, n0, p1)
    C10 = (n0, 0, n1, p0)
    C11 = (n0, p0, n1, p1)

    m_specs = [
        ((n0, m0, p0), [A00, A11], [B00, B11], [C00, C11]),
        ((n1, m0, p0), [A10, A11], [B00],      [C10, C11]),
        ((n0, m0, p1), [A00],      [B01, B11], [C01, C11]),
        ((n1, m1, p0), [A11],      [B10, B00], [C00, C10]),
        ((n0, m1, p1), [A00, A01], [B11],      [C00, C01]),
        ((n1, m0, p1), [A10, A00], [B00, B01], [C11]),
        ((n0, m1, p0), [A01, A11], [B10, B11], [C00]),
    ]
    u_out: List[int] = []
    v_out: List[int] = []
    w_out: List[int] = []
    for (rn, rm, rp), ab, bb, cb in m_specs:
        su, sv, sw = get_sub(rn, rm, rp)
        for ut, vt, wt in zip(su, sv, sw):
            uu = lift_a(ut, rn, rm, ab)
            vv = lift_b(vt, rm, rp, bb)
            ww = lift_c(wt, rn, rp, cb)
            if uu != 0 and vv != 0 and ww != 0:
                u_out.append(uu)
                v_out.append(vv)
                w_out.append(ww)
    res = simplify_scheme(u_out, v_out, w_out)
    assert verify_gf2_mm(nb, mb, pb, *res) == 0
    return res


# ---------------------------------------------------------------------------
# Baked Certified Round-3.5 Champion Witnesses (0 / (nm)(mp) GF(2) Errors)
# ---------------------------------------------------------------------------

def _unpack_baked(triples: Sequence[Tuple[int, int, int]], n: int, m: int, p: int) -> Scheme:
    u = [int(t[0]) for t in triples]
    v = [int(t[1]) for t in triples]
    w = [int(t[2]) for t in triples]
    err = verify_gf2_mm(n, m, p, u, v, w)
    assert err == 0, f"Baked R3.5 champion <{n},{m},{p}> rank={len(u)} failed verify: err={err}"
    return (u, v, w)


# Verified R3.5 Camp A <3,3,3> rank=23 (sig_lo=0x354d5b8607d4984d)
_R35_CAMPA_333_R23: Tuple[Tuple[int, int, int], ...] = (
    (0xc3, 0x120, 0x120), (0x3, 0x1b0, 0x92), (0x180, 0x24, 0x180),
    (0x8, 0x125, 0xd8), (0x1c8, 0x164, 0xe8), (0x6, 0x80, 0x6),
    (0x1c1, 0x124, 0x168), (0x16e, 0x3f, 0x80), (0x13, 0x1b7, 0x91),
    (0xe8, 0xe7, 0xa0), (0xc8, 0x48, 0x49), (0x48, 0x9, 0xc0),
    (0x1f8, 0x187, 0xa9), (0x120, 0x1c7, 0xa9), (0x30, 0x1a7, 0x30),
    (0x1fe, 0x1bf, 0x81), (0x1ec, 0x1ff, 0x1), (0xd8, 0x18f, 0x89),
    (0x1, 0x124, 0x16e), (0x2b, 0x127, 0x90), (0x6, 0x180, 0x84),
    (0x3, 0x120, 0x1b6), (0x1, 0x1b6, 0x3),
)

# Verified R3.5 Camp B <3,3,3> rank=23 (sig_lo=0xa32311e0d38de284)
_R35_CAMPB_333_R23: Tuple[Tuple[int, int, int], ...] = (
    (0x91, 0x49, 0x16d), (0x16d, 0x142, 0x92), (0x96, 0x40, 0x1b),
    (0x2d, 0x2d, 0x104), (0x16d, 0x140, 0x1b6), (0xad, 0x28, 0xd8),
    (0x145, 0xc4, 0x24), (0x90, 0x9, 0x145), (0xb6, 0xba, 0x1fc),
    (0xbd, 0xd2, 0x15e), (0x145, 0xc0, 0x36), (0x104, 0x104, 0x24),
    (0x3, 0x48, 0x16d), (0x1b6, 0x82, 0x1e4), (0x2d, 0x12, 0x82),
    (0x6d, 0x145, 0x124), (0x16e, 0xc2, 0x176), (0x1b, 0x38, 0x90),
    (0x82, 0x20, 0x168), (0x99, 0xfb, 0x14c), (0x92, 0x92, 0x16e),
    (0x24, 0x1ff, 0x20), (0xd8, 0xc3, 0x164),
)

# Verified R3.5 Camp A <3,3,4> WR-tying rank=29 (sig_lo=0xf46706a9e88e67d7)
_R35_CAMPA_334_R29: Tuple[Tuple[int, int, int], ...] = (
    (0xc0, 0xd0d, 0xf0f), (0x2d, 0x54d, 0xb0b), (0x12, 0xc0, 0x80),
    (0x28, 0x11, 0xb9b), (0xfb, 0x545, 0xbc0), (0x7, 0x4d, 0xb03),
    (0xc4, 0xd4d, 0x70f), (0x4, 0x94d, 0x707), (0x2a, 0x1d, 0xb8b),
    (0x40, 0x303, 0x5a0), (0x1ff, 0x547, 0xb00), (0x145, 0x47, 0xb02),
    (0x104, 0x747, 0x700), (0x60, 0x303, 0xa0), (0x92, 0x22, 0x20),
    (0x144, 0x347, 0x702), (0xc3, 0x40, 0xbcf), (0x1c0, 0xded, 0x800),
    (0x82, 0x30, 0xa20), (0x1, 0x44, 0xbce), (0x20, 0xf0f, 0x70),
    (0xf2, 0x505, 0xc0), (0x20, 0xe0e, 0xf0), (0x140, 0x3ed, 0x202),
    (0x142, 0xed, 0xa02), (0x38, 0x10, 0xb30), (0xba, 0x12, 0xb20),
    (0x29, 0x541, 0xbcb), (0x2, 0xdd, 0xa8a),
)

# Verified R3.5 Camp B <3,3,4> distinct WR-tying rank=29 (sig_lo=0xfa081affb9cb189d)
_R35_CAMPB_334_R29: Tuple[Tuple[int, int, int], ...] = (
    (0x1b, 0x8ea, 0xc0c), (0x6, 0x2e0, 0x808), (0xc3, 0xde3, 0xc0a),
    (0x8, 0x8bb, 0xcb0), (0x49, 0x8e6, 0xc00), (0x12, 0x8aa, 0x70),
    (0x1e2, 0x400, 0x70), (0x1d, 0x8e0, 0xc4c), (0x82, 0x33, 0xda0),
    (0x1cf, 0x8ee, 0xc40), (0x186, 0xee, 0x800), (0x30, 0x800, 0x80),
    (0x1c0, 0x200, 0xf7f), (0xc6, 0xee0, 0x80a), (0x5, 0xde0, 0xc4e),
    (0xc0, 0x220, 0xa0a), (0x1e2, 0x600, 0x30), (0xc2, 0x123, 0xd0a),
    (0x20, 0x300, 0xd5f), (0x1c6, 0xcee, 0x80f), (0x18, 0x8b0, 0xc6c),
    (0x40, 0x22, 0x700), (0x2, 0x210, 0xd7d), (0x92, 0x880, 0xa0),
    (0x8a, 0x8b3, 0xca0), (0x1c7, 0xdee, 0xc4f), (0x1a, 0x8ba, 0xc7c),
    (0x1, 0xdef, 0xc0b), (0x1e2, 0x300, 0xd4f),
)

# Verified R3.5 Camp A/B <3,4,4> rank=39 (sig_lo=0xe5d300e624f2f760)
_R35_CAMPA_344_R39: Tuple[Tuple[int, int, int], ...] = (
    (0x4a1, 0x84a0, 0x421), (0xc0, 0x100, 0x30), (0x401, 0x88a2, 0x822),
    (0x101, 0x11ef, 0x11), (0xc0b, 0x80a0, 0xc03), (0x400, 0x202, 0x303),
    (0x8aa, 0xc0f0, 0x401), (0xc0, 0x400, 0xc0), (0x700, 0x2, 0xa00),
    (0x1a1, 0x54, 0x411), (0x80, 0x4440, 0x44), (0xa1, 0x8404, 0x484),
    (0xa0, 0x44, 0x55), (0x1, 0x8808, 0x888), (0x111, 0x1, 0x111),
    (0xb, 0x8000, 0xc0c), (0x800, 0x2000, 0x202), (0xaa, 0xc000, 0x404),
    (0x404, 0xaaa0, 0x22), (0x11, 0xf0f, 0x101), (0x484, 0xa5a0, 0x21),
    (0x800, 0x1000, 0x101), (0x25, 0x8480, 0xa5), (0xb0, 0x4, 0xc0),
    (0x5, 0x8880, 0xaa), (0x888, 0xf0f0, 0x1), (0x7, 0x8080, 0xf),
    (0x11, 0xc0c, 0x181), (0x22, 0xc0c0, 0x5), (0xb0b, 0x50, 0xc00),
    (0x181, 0x1110, 0x11), (0x101, 0xaa, 0x811), (0xb0b, 0xf0, 0x800),
    (0xc0c, 0xa0a0, 0x3), (0x200, 0x32, 0xa00), (0x55, 0xf00, 0x20),
    (0x200, 0x10, 0xf00), (0x55, 0xc00, 0xa0), (0x411, 0x302, 0x121),
)

# Verified R3.5 Camp A <3,4,5> rank=48 (sig_lo=0x716b288e91e808a2)
_R35_CAMPA_345_R48: Tuple[Tuple[int, int, int], ...] = (
    (0x202, 0xb5ac0, 0x1000), (0xac0, 0x54800, 0x72bc), (0x330, 0x3c0f, 0x741d),
    (0x220, 0x94a52, 0x1c0), (0x676, 0xdb416, 0x7cbc), (0x230, 0x52952, 0x72bc),
    (0x60e, 0xdbc00, 0x76f), (0x2, 0x5280, 0x6f7b), (0xa0a, 0x39c00, 0x7ff5),
    (0xa0d, 0x59c00, 0x15), (0x333, 0x6f60, 0x421), (0xaa8, 0xce6c0, 0x7f7f),
    (0x600, 0x6018, 0x4c13), (0xefe, 0xdef6f, 0x77c), (0x101, 0x8c627, 0x6800),
    (0x666, 0x5816, 0xa0), (0x303, 0x8c620, 0x420), (0x10, 0x14a, 0x260),
    (0x202, 0xd6b40, 0x6f60), (0x8, 0x7bc00, 0x7f71), (0xff0, 0x7400, 0x701c),
    (0xfff, 0x6f6f, 0x1d), (0x7, 0x5ac00, 0x7c0a), (0x70, 0x52800, 0x7edc),
    (0x777, 0x16, 0x7c1c), (0x606, 0xdec00, 0x7caf), (0xaaa, 0x5ac0, 0x7fff),
    (0x330, 0x741d, 0x701c), (0x601, 0x3018, 0x680f), (0xc0c, 0x1c00, 0x1c),
    (0xa02, 0x66300, 0x6f75), (0xf0, 0x52940, 0x77a0), (0x800, 0xc6300, 0x39c0),
    (0x10, 0x5a27, 0x340), (0xa00, 0x6300, 0x56b5), (0x1, 0x300c, 0x681a),
    (0x1, 0x5ac16, 0x7c1f), (0x220, 0x5ad7d, 0x360), (0xff0, 0x3c00, 0x741d),
    (0x101, 0x8c633, 0x681c), (0xaa6, 0x5f400, 0x7c1f), (0x3f3, 0x8a940, 0x43c),
    (0xa7a, 0x89c00, 0x7ffc), (0xa8a, 0xb5ac0, 0x80), (0x700, 0x18, 0x241c),
    (0xcce, 0x536f, 0x761), (0xc0, 0x2940, 0x739c), (0xaa0, 0x94800, 0x7ebf),
)

# Verified R3.5 Camp B <3,4,5> distinct rank=48 (sig_lo=0x3bdfe8e2ff298c1c)
_R35_CAMPB_345_R48: Tuple[Tuple[int, int, int], ...] = (
    (0x200, 0x1ce, 0x2417), (0x14, 0xc2631, 0x1ecc), (0x50, 0x4a400, 0x1c79),
    (0x700, 0xf7800, 0x1019), (0x33, 0x220, 0xb), (0x205, 0xf4dad, 0x181b),
    (0xd0, 0x2e81a, 0x360), (0x30, 0x380e, 0x339), (0x200, 0xc02d6, 0x300c),
    (0x20, 0xa0294, 0x360), (0x44, 0xc6000, 0x4ad9), (0xe0, 0x681a, 0x18c),
    (0x788, 0x32000, 0x6419), (0x777, 0x1c0, 0x19), (0x878, 0xa69ce, 0x59),
    (0xc1c, 0xc2409, 0x1eec), (0x88, 0x42000, 0x67b9), (0xdd, 0x39c, 0x1c07),
    (0xeee, 0x120, 0xc), (0x5, 0x1ad, 0x401), (0x755, 0x1ce, 0x1c19),
    (0x888, 0x70000, 0x6459), (0x444, 0x380e, 0x4800), (0xd8, 0x8839c, 0x1fa7),
    (0x300, 0xc5816, 0x2c00), (0xccc, 0xc0120, 0x2e0), (0xe00, 0x30000, 0x6c1b),
    (0xf8, 0xa239c, 0x3a0), (0x8, 0x68000, 0x1ba6), (0x200, 0xf0210, 0x6c1b),
    (0x34, 0x723c, 0x2cb), (0xc0c, 0x4c13, 0x2f7), (0x4, 0x340d, 0x2d6),
    (0x858, 0x4a5ce, 0x1c59), (0x7, 0x1a0, 0x1d), (0xd0, 0x88000, 0x1ce7),
    (0x808, 0x9cc00, 0x1859), (0xd0d, 0x13, 0x1800), (0x300, 0xf781e, 0x7400),
    (0x70, 0xa5000, 0x99), (0xd0d, 0x1c7, 0x1c00), (0xcec, 0x693a, 0x2ec),
    (0xe00, 0xc0000, 0x5c17), (0x744, 0xc580e, 0x4819), (0x30, 0x701c, 0x16b),
    (0x211, 0x238, 0x1c0c), (0x202, 0x260, 0x1b), (0xe0d, 0xf4c13, 0x181b),
)

# Verified R3.5 Camp A <4,4,5> rank=63 (sig_lo=0x34c3ce75d7119fe)
_R35_CAMPA_445_R63: Tuple[Tuple[int, int, int], ...] = (
    (0xd3d, 0x7bc0, 0x14a5), (0xa73d, 0x27b40, 0x8d294), (0xfe, 0x47408, 0xbfd1f),
    (0x1e1f, 0xd0b58, 0x47c00), (0x99, 0xf7800, 0x11), (0x220, 0x18063, 0x400),
    (0xf0ff, 0x318c0, 0x28000), (0xd0d0, 0x5c00, 0x4e73), (0xd0d, 0x7bc0, 0x294a0),
    (0xeee0, 0x42100, 0x40000), (0xf0f, 0xc0318, 0x5c00), (0xa0a1, 0xa8817, 0xffc07),
    (0xe0e, 0x741d, 0x43400), (0xd3f, 0x1f7c3, 0xb9645), (0x9900, 0x94a40, 0x88000),
    (0xa73f, 0x3ab45, 0xf3274), (0xb0b0, 0x5c17, 0xc6000), (0x990, 0x1405, 0x8c400),
    (0x2, 0xa82a0, 0x8421), (0x1, 0xef41d, 0xbdc17), (0x707, 0x31800, 0x13),
    (0xe0, 0x4400, 0x35ad), (0xb920, 0x95e45, 0xce000), (0xf0ff, 0x10840, 0xb8000),
    (0xaaa0, 0x840, 0x39ce0), (0xee, 0x40008, 0x40100), (0xa7ad, 0x21840, 0xa5293),
    (0x1011, 0x802, 0xffc00), (0x10, 0xb77d6, 0xb82e0), (0xd0df, 0x15c40, 0xce73),
    (0x7770, 0x10040, 0x9ce73), (0x7700, 0x4800, 0x6739), (0xaa00, 0x94812, 0x380e0),
    (0x90, 0xf7800, 0x8c631), (0x77e0, 0x44900, 0x8e739), (0x2020, 0xbdee0, 0x8000),
    (0x7770, 0x40100, 0xce739), (0xb0, 0x2100, 0xc6300), (0xff, 0x6b40d, 0xffc1f),
    (0x79e, 0xef400, 0x6b414), (0x79e, 0xf6c05, 0x29414), (0x99, 0xef400, 0x19),
    (0xff, 0x29405, 0x67e7f), (0xf0, 0x5400, 0x7fff), (0xa0a0, 0xb8017, 0x39c07),
    (0x1110, 0xd035a, 0x7c00), (0xd2f, 0x194c3, 0x90640), (0xe0e, 0x6c1b, 0x1400),
    (0xaa10, 0x92352, 0x3e0e0), (0xd0d, 0x6300, 0xad6a0), (0x92, 0xaf500, 0x8439),
    (0xc0cc, 0x1806, 0x28000), (0xf0f, 0x300c6, 0x1000), (0xb, 0xad400, 0x18),
    (0xe, 0x7800, 0x2108), (0xbb00, 0x90252, 0x6000), (0xa0aa, 0x21000, 0x7),
    (0x770, 0x28005, 0xa5014), (0xd0dd, 0x21886, 0x28000), (0xee, 0xc00, 0x2b50d),
    (0xd3e, 0x18c03, 0x29405), (0xa7d0, 0x2c805, 0x3d274), (0x22, 0x14a0, 0x8420),
)

# Verified R3.5 Camp B <4,4,5> distinct rank=63 (sig_lo=0xf5d060a6bfc9f7c9)
_R35_CAMPB_445_R63: Tuple[Tuple[int, int, int], ...] = (
    (0x237b, 0xfb894, 0x64c6b), (0xe000, 0xe0000, 0xe0000), (0x5b, 0x4094, 0x4df3),
    (0x78, 0x85094, 0x60198), (0x100, 0x16b, 0x2008), (0x5000, 0x84000, 0x9cc00),
    (0x2373, 0xf8f80, 0x802b), (0x7070, 0x63000, 0x39c00), (0x88, 0xa5014, 0x60180),
    (0xf, 0x1084, 0x1c), (0xbb0b, 0x8000, 0x78000), (0xee0e, 0x18000, 0x10040),
    (0xe0e, 0x18000, 0x17800), (0xbb, 0x5014, 0x1e0), (0xf00, 0x2c00, 0x6000),
    (0x2220, 0x2b5, 0x2409), (0xe, 0x84, 0x781e), (0x7777, 0x6318, 0xa),
    (0x5b0b, 0xff800, 0x7cc00), (0x3330, 0x1d816, 0x40), (0x1010, 0x300c, 0x100),
    (0xf0f0, 0x60000, 0xc0000), (0x2020, 0x3180, 0x6b5a), (0x2202, 0x421, 0x3),
    (0x3330, 0x5415, 0x20), (0x7670, 0x252, 0x280a), (0x300, 0x3de0, 0x421),
    (0x55, 0x294, 0x4c13), (0x303, 0xc60, 0x8021), (0x2275, 0x694, 0x4c0b),
    (0x2320, 0x2d6, 0x2469), (0x7676, 0x1ef18, 0xa), (0x7870, 0x65400, 0x65000),
    (0xe0, 0x4010, 0x380), (0x3303, 0x8401, 0x8020), (0x2320, 0x31e3, 0x2429),
    (0x8880, 0xc8000, 0x60000), (0x2070, 0x83380, 0x5cf18), (0x2000, 0x701c0, 0x18063),
    (0x10f0, 0xe4010, 0xa0100), (0x30b, 0xf6880, 0x63c63), (0x1000, 0x10802, 0x50140),
    (0x300, 0x5ac0, 0xc63), (0xb0b, 0xf7800, 0x7bc00), (0xcdce, 0x18000, 0x40),
    (0x8, 0x20080, 0x6018c), (0xb, 0x1080, 0x3def), (0x1000, 0xf781e, 0x40100),
    (0x338b, 0xd014, 0x60060), (0x70, 0xe0380, 0x50140), (0x800, 0xad400, 0x63000),
    (0x2000, 0x80200, 0xd837b), (0x50, 0x7380, 0x4e73), (0xf0, 0x84010, 0xa0280),
    (0x101, 0x6f7b, 0x2), (0x7770, 0x6652, 0x280a), (0x5505, 0x400, 0x4c00),
    (0x2303, 0xf07e1, 0x8023), (0x77, 0x5294, 0x18), (0x10e, 0x6884, 0x7802),
    (0x767e, 0x1e800, 0x780a), (0x7070, 0x18c00, 0x6b400), (0xf00, 0x7800, 0x1000),
)


def build_all_target_seeds() -> Tuple[List[Dict[str, Any]], List[Dict[str, Any]]]:
    """Build and 100%-verify 4 diverse GF(2) seed schemes for each of the 8 target shapes,
    directly re-seeding from certified Round-3.5 Camp A & Camp B champions."""
    s222 = strassen_222()  # rank 7
    s122 = schoolbook_scheme(1, 2, 2)  # rank 4
    s322 = block_sum_n(s222, 2, s122, 1, 2, 2)  # rank 11
    s223 = cycle_scheme(s322, 3, 2, 2)          # <2,2,3>, rank 11
    s232 = cycle_scheme(s223, 2, 2, 3)          # <2,3,2>, rank 11
    assert verify_gf2_mm(2, 2, 3, *s223) == 0 and len(s223[0]) == 11
    assert verify_gf2_mm(2, 3, 2, *s232) == 0 and len(s232[0]) == 11

    # Optimal <2,3,3> rank 15 via deterministic 1-step-lookahead flip reduction
    s233 = deterministic_flip_prereduce(schoolbook_scheme(2, 3, 3), 2, 3, 3, 500, 8000, 15, restarts=4)
    s332 = cycle_scheme(s233, 2, 3, 3)  # <3,3,2>
    s323 = cycle_scheme(s332, 3, 3, 2)  # <3,2,3>
    assert verify_gf2_mm(2, 3, 3, *s233) == 0 and len(s233[0]) <= 15
    assert verify_gf2_mm(3, 3, 2, *s332) == 0 and len(s332[0]) <= 15
    assert verify_gf2_mm(3, 2, 3, *s323) == 0 and len(s323[0]) <= 15

    # Exact Laderman-23 <3,3,3> and Exact Strassen-49 <4,4,4>
    lad23 = laderman_333()
    str49 = kronecker_scheme(s222, 2, 2, 2, s222, 2, 2, 2)
    assert len(str49[0]) == 49 and verify_gf2_mm(4, 4, 4, *str49) == 0

    sub_lib: Dict[Tuple[int, int, int], Scheme] = {
        (2, 2, 2): s222,
        (3, 2, 2): s322,
        (2, 2, 3): s223,
        (2, 3, 2): s232,
        (2, 3, 3): s233,
        (3, 3, 2): s332,
        (3, 2, 3): s323,
        (3, 3, 3): lad23,
    }

    # -----------------------------------------------------------------------
    # Shape 0: <3,3,3> (WR=23) — Laderman-23 + Camp A r23 + GL-sheared Camp B r23
    # -----------------------------------------------------------------------
    s0_0 = lad23
    s0_1 = _unpack_baked(_R35_CAMPA_333_R23, 3, 3, 3)
    s0_2 = gl_shear_scheme(
        cycle_scheme(_unpack_baked(_R35_CAMPB_333_R23, 3, 3, 3), 3, 3, 3),
        3, 3, 3, 1, 0, 2,
    )
    s0_3 = schoolbook_scheme(3, 3, 3)

    # -----------------------------------------------------------------------
    # Shape 1: <3,3,4> (WR=29) — Camp A WR-29 + Camp B WR-29 + GL-sheared WR-29
    # -----------------------------------------------------------------------
    s1_0 = _unpack_baked(_R35_CAMPA_334_R29, 3, 3, 4)
    s1_1 = _unpack_baked(_R35_CAMPB_334_R29, 3, 3, 4)
    s1_2 = gl_shear_scheme(
        gl_shear_scheme(
            permute_axes_scheme(s1_0, 3, 3, 4, [2, 0, 1], [1, 2, 0], [3, 1, 0, 2]),
            3, 3, 4, 0, 0, 2,
        ),
        3, 3, 4, 2, 1, 3,
    )
    s1_3 = schoolbook_scheme(3, 3, 4)

    # -----------------------------------------------------------------------
    # Shape 2: <3,4,4> (WR=38) — Verified R3.5 r39 + Transposed/GL-Sheared r39 Bases
    # -----------------------------------------------------------------------
    s2_0 = _unpack_baked(_R35_CAMPA_344_R39, 3, 4, 4)
    # Transposed-cycled symmetry (<3,4,4> -> <4,4,3> -> <4,3,4> -> <3,4,4>) + dual GL shear!
    s2_tc = cycle_scheme(cycle_scheme(transpose_scheme(s2_0, 3, 4, 4), 4, 4, 3), 4, 3, 4)
    s2_1 = gl_shear_scheme(gl_shear_scheme(s2_tc, 3, 4, 4, 0, 0, 2), 3, 4, 4, 2, 1, 3)
    s2_2 = gl_shear_scheme(
        gl_shear_scheme(
            permute_axes_scheme(s2_0, 3, 4, 4, [1, 2, 0], [3, 1, 0, 2], [2, 0, 3, 1]),
            3, 4, 4, 1, 0, 3,
        ),
        3, 4, 4, 2, 0, 2,
    )
    s2_3 = schoolbook_scheme(3, 4, 4)

    # -----------------------------------------------------------------------
    # Shape 3: <4,4,4> (WR=47) — Strassen-49 + Non-Strassen Cross-Block + Transposed/GL-Sheared r49
    # -----------------------------------------------------------------------
    s224 = block_sum_p(s222, 2, s222, 2, 2, 2)  # rank 14
    s244_raw = block_sum_m(s224, 2, s224, 2, 2, 4)  # rank 28
    s244 = deterministic_flip_prereduce(s244_raw, 2, 4, 4, 0x244001, 3500, 26, restarts=2)
    s3_blk = block_sum_n(s244, 2, s244, 2, 4, 4)  # <= 56 with rich cross-block V-edges!
    s3_0 = str49
    s3_1 = deterministic_flip_prereduce(s3_blk, 4, 4, 4, 0x444001, 4000, 47, restarts=3)
    s3_2 = gl_shear_scheme(
        gl_shear_scheme(
            gl_shear_scheme(
                transpose_scheme(cycle_scheme(str49, 4, 4, 4), 4, 4, 4),
                4, 4, 4, 0, 0, 3,
            ),
            4, 4, 4, 1, 1, 2,
        ),
        4, 4, 4, 2, 2, 3,
    )
    s3_3 = schoolbook_scheme(4, 4, 4)

    # -----------------------------------------------------------------------
    # Shape 4: <3,4,5> (WR=47) — Camp A r48 + Camp B distinct r48 + GL-Sheared r48
    # -----------------------------------------------------------------------
    s4_0 = _unpack_baked(_R35_CAMPA_345_R48, 3, 4, 5)
    s4_1 = _unpack_baked(_R35_CAMPB_345_R48, 3, 4, 5)
    s4_2 = gl_shear_scheme(
        gl_shear_scheme(
            permute_axes_scheme(s4_1, 3, 4, 5, [2, 0, 1], [3, 1, 0, 2], [4, 2, 0, 3, 1]),
            3, 4, 5, 0, 1, 2,
        ),
        3, 4, 5, 2, 0, 4,
    )
    s4_3 = schoolbook_scheme(3, 4, 5)

    # -----------------------------------------------------------------------
    # Shape 5: <4,4,5> (WR=60) — Camp A r63 + Camp B distinct r63 + GL-Sheared r63
    # -----------------------------------------------------------------------
    s5_0 = _unpack_baked(_R35_CAMPA_445_R63, 4, 4, 5)
    s5_1 = _unpack_baked(_R35_CAMPB_445_R63, 4, 4, 5)
    s5_2 = gl_shear_scheme(
        gl_shear_scheme(
            permute_axes_scheme(s5_0, 4, 4, 5, [3, 1, 0, 2], [2, 3, 1, 0], [4, 0, 3, 1, 2]),
            4, 4, 5, 0, 1, 3,
        ),
        4, 4, 5, 2, 1, 4,
    )
    s5_3 = schoolbook_scheme(4, 4, 5)

    # -----------------------------------------------------------------------
    # Shape 6: <4,5,5> (WR=76) — Uneven-Strassen 81 + R3.5-445-Lifted 83 (89 live edges!)
    # -----------------------------------------------------------------------
    s6_us = uneven_strassen(2, 2, 3, 2, 3, 2, sub_lib)  # Exact rank 81!
    s6_blk_a = block_sum_m(s5_0, 4, schoolbook_scheme(4, 1, 5), 1, 4, 5)  # 63 + 20 = 83!
    s6_0 = deterministic_flip_prereduce(s6_us, 4, 5, 5, 0x455001, 3000, 76, restarts=2)
    s6_1 = deterministic_flip_prereduce(s6_blk_a, 4, 5, 5, 0x455002, 3000, 76, restarts=2)
    s6_2 = gl_shear_scheme(
        permute_axes_scheme(s6_0, 4, 5, 5, [2, 3, 0, 1], [4, 1, 3, 0, 2], [3, 4, 1, 2, 0]),
        4, 5, 5, 1, 0, 4,
    )
    s6_3 = schoolbook_scheme(4, 5, 5)

    # -----------------------------------------------------------------------
    # Shape 7: <5,5,5> (WR=93) — Uneven-Strassen 101 + Block-Sum 106 + GL-Sheared Cyclic 101
    # -----------------------------------------------------------------------
    s7_us = uneven_strassen(3, 2, 3, 2, 3, 2, sub_lib)  # Exact rank 101!
    s7_blk_41 = block_sum_n(s6_0, 4, schoolbook_scheme(1, 5, 5), 1, 5, 5)  # <= 106
    s7_0 = deterministic_flip_prereduce(s7_us, 5, 5, 5, 0x555001, 3000, 93, restarts=2)
    s7_1 = deterministic_flip_prereduce(s7_blk_41, 5, 5, 5, 0x555002, 3000, 93, restarts=2)
    s7_2 = gl_shear_scheme(
        cycle_scheme(
            permute_axes_scheme(s7_0, 5, 5, 5, [3, 0, 4, 1, 2], [2, 4, 1, 3, 0], [4, 2, 0, 3, 1]),
            5, 5, 5,
        ),
        5, 5, 5, 0, 2, 4,
    )
    s7_3 = schoolbook_scheme(5, 5, 5)  # 125 <= 128!

    seed_bank: List[List[Scheme]] = [
        [s0_0, s0_1, s0_2, s0_3],
        [s1_0, s1_1, s1_2, s1_3],
        [s2_0, s2_1, s2_2, s2_3],
        [s3_0, s3_1, s3_2, s3_3],
        [s4_0, s4_1, s4_2, s4_3],
        [s5_0, s5_1, s5_2, s5_3],
        [s6_0, s6_1, s6_2, s6_3],
        [s7_0, s7_1, s7_2, s7_3],
    ]

    shapes_meta: List[Dict[str, Any]] = []
    seeds_flat: List[Dict[str, Any]] = []

    for tidx, name, n, m, p, wr, note in TARGET_SHAPES:
        dim_a = n * m
        dim_b = m * p
        dim_c = n * p
        sb_rank = n * m * p
        assert dim_a <= 25 and dim_b <= 25 and dim_c <= 25
        assert sb_rank <= R3_F2_MAX_RANK

        s_ranks: List[int] = []
        for sidx, (u_l, v_l, w_l) in enumerate(seed_bank[tidx]):
            err = verify_gf2_mm(n, m, p, u_l, v_l, w_l)
            assert err == 0, f"Seed ({name}, sidx={sidx}) failed exact GF(2) verify: err={err}"
            rk = len(u_l)
            assert 1 <= rk <= R3_F2_MAX_RANK
            sig_lo, sig_hi = hash_scheme_f2(u_l, v_l, w_l)
            s_ranks.append(rk)
            seeds_flat.append({
                "tidx": tidx,
                "sidx": sidx,
                "rank": rk,
                "sig_lo": sig_lo,
                "sig_hi": sig_hi,
                "U": list(u_l) + [0] * (R3_F2_MAX_RANK - rk),
                "V": list(v_l) + [0] * (R3_F2_MAX_RANK - rk),
                "W": list(w_l) + [0] * (R3_F2_MAX_RANK - rk),
            })

        shapes_meta.append({
            "tidx": tidx,
            "name": name,
            "n": n,
            "m": m,
            "p": p,
            "dim_a": dim_a,
            "dim_b": dim_b,
            "dim_c": dim_c,
            "schoolbook_rank": sb_rank,
            "record_rank": wr,
            "best_seed_rank": min(s_ranks),
            "seed_ranks": s_ranks,
            "benchmark_note": note,
        })

    return shapes_meta, seeds_flat


# ---------------------------------------------------------------------------
# Binary Serialization & Deserialization
# ---------------------------------------------------------------------------

def build_r3_f2_const(
    out_bin: Path = DEFAULT_CONST_BIN,
    out_json: Path = DEFAULT_CONST_JSON,
) -> Dict[str, Any]:
    shapes_meta, seeds_flat = build_all_target_seeds()
    assert len(shapes_meta) == R3_F2_NUM_SHAPES
    assert len(seeds_flat) == R3_F2_NUM_SHAPES * R3_F2_SEEDS_PER_SHAPE

    buf = bytearray()
    # 1. Header (64 B)
    buf.extend(
        struct.pack(
            "<Q4I5Q",
            R3_F2_CONST_MAGIC,
            R3_F2_CONST_VERSION,
            R3_F2_NUM_SHAPES,
            R3_F2_SEEDS_PER_SHAPE,
            R3_F2_MAX_RANK,
            R3_F2_CONST_TOTAL_BYTES,
            0, 0, 0, 0,
        )
    )
    assert len(buf) == R3_F2_HEADER_BYTES

    # 2. Shape metadata (8 * 64 = 512 B)
    for sm in shapes_meta:
        sr = sm["seed_ranks"]
        buf.extend(
            struct.pack(
                "<16I",
                sm["tidx"],
                sm["n"],
                sm["m"],
                sm["p"],
                sm["dim_a"],
                sm["dim_b"],
                sm["dim_c"],
                sm["schoolbook_rank"],
                sm["record_rank"],
                sm["best_seed_rank"],
                0,
                0,
                sr[0],
                sr[1],
                sr[2],
                sr[3],
            )
        )
    assert len(buf) == R3_F2_HEADER_BYTES + R3_F2_NUM_SHAPES * R3_F2_SHAPE_META_BYTES

    # 3. 32 Seed schemes (32 * 1600 = 51,200 B)
    for sd in seeds_flat:
        buf.extend(
            struct.pack(
                "<4I6Q",
                sd["tidx"],
                sd["sidx"],
                sd["rank"],
                0,
                sd["sig_lo"],
                sd["sig_hi"],
                0, 0, 0, 0,
            )
        )
        buf.extend(struct.pack("<128I", *sd["U"]))
        buf.extend(struct.pack("<128I", *sd["V"]))
        buf.extend(struct.pack("<128I", *sd["W"]))

    assert len(buf) == R3_F2_CONST_TOTAL_BYTES
    raw = bytes(buf)
    b3_hex = GR.blake3_hash(raw).hex()

    out_bin.parent.mkdir(parents=True, exist_ok=True)
    out_bin.write_bytes(raw)

    manifest: Dict[str, Any] = {
        "schema": "r3_tensor_f2_const_v1",
        "magic_hex": hex(R3_F2_CONST_MAGIC),
        "version": R3_F2_CONST_VERSION,
        "total_bytes": len(raw),
        "blake3": b3_hex,
        "const_bin_path": str(out_bin),
        "num_shapes": R3_F2_NUM_SHAPES,
        "seeds_per_shape": R3_F2_SEEDS_PER_SHAPE,
        "max_rank": R3_F2_MAX_RANK,
        "all_32_seeds_verified_zero_err": True,
        "shapes": shapes_meta,
    }
    out_json.parent.mkdir(parents=True, exist_ok=True)
    out_json.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    return manifest


def parse_r3_f2_const(raw: bytes) -> Dict[str, Any]:
    """Unpack `r3_tensor_f2_const.bin` into pure-integer dicts for CPU replay and certifier."""
    if len(raw) != R3_F2_CONST_TOTAL_BYTES:
        raise ValueError(f"Expected {R3_F2_CONST_TOTAL_BYTES} B, got {len(raw)} B")
    hdr = struct.unpack_from("<Q4I5Q", raw, 0)
    if (
        hdr[0] != R3_F2_CONST_MAGIC
        or hdr[1] != R3_F2_CONST_VERSION
        or hdr[2] != R3_F2_NUM_SHAPES
        or hdr[3] != R3_F2_SEEDS_PER_SHAPE
        or hdr[4] != R3_F2_MAX_RANK
        or hdr[5] != R3_F2_CONST_TOTAL_BYTES
    ):
        raise ValueError(f"Invalid r3_tensor_f2_const header: {hdr[:6]}")

    shapes: List[Dict[str, Any]] = []
    off = R3_F2_HEADER_BYTES
    for idx in range(R3_F2_NUM_SHAPES):
        vals = struct.unpack_from("<16I", raw, off)
        off += R3_F2_SHAPE_META_BYTES
        shapes.append({
            "tidx": vals[0],
            "name": TARGET_SHAPES[idx][1],
            "n": vals[1],
            "m": vals[2],
            "p": vals[3],
            "dim_a": vals[4],
            "dim_b": vals[5],
            "dim_c": vals[6],
            "schoolbook_rank": vals[7],
            "record_rank": vals[8],
            "best_seed_rank": vals[9],
            "seed_ranks": [vals[12], vals[13], vals[14], vals[15]],
        })

    seeds: List[List[Dict[str, Any]]] = [[] for _ in range(R3_F2_NUM_SHAPES)]
    for _ in range(R3_F2_NUM_SHAPES * R3_F2_SEEDS_PER_SHAPE):
        sh = struct.unpack_from("<4I6Q", raw, off)
        off += 64
        u_arr = list(struct.unpack_from("<128I", raw, off))
        off += 512
        v_arr = list(struct.unpack_from("<128I", raw, off))
        off += 512
        w_arr = list(struct.unpack_from("<128I", raw, off))
        off += 512
        tidx, sidx, rk = sh[0], sh[1], sh[2]
        seeds[tidx].append({
            "tidx": tidx,
            "sidx": sidx,
            "rank": rk,
            "sig_lo": sh[4],
            "sig_hi": sh[5],
            "U": u_arr,
            "V": v_arr,
            "W": w_arr,
        })

    assert off == R3_F2_CONST_TOTAL_BYTES
    return {
        "blake3": GR.blake3_hash(raw).hex(),
        "total_bytes": len(raw),
        "shapes": shapes,
        "seeds": seeds,
    }


def main() -> int:
    m = build_r3_f2_const()
    parsed = parse_r3_f2_const(DEFAULT_CONST_BIN.read_bytes())
    assert parsed["blake3"] == m["blake3"]
    print(f"R3_TENSOR_F2_CONST_BUILT OK bytes={m['total_bytes']} blake3={m['blake3']}")
    for s in m["shapes"]:
        print(
            f"  tidx={s['tidx']} {s['name']:12s} <{s['n']},{s['m']},{s['p']}> "
            f"schoolbook={s['schoolbook_rank']:3d} WR={s['record_rank']:2d} "
            f"seed_ranks={s['seed_ranks']}"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
