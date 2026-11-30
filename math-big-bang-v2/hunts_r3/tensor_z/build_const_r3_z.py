"""Deterministic Constant-Buffer Builder for Round-4 Slot-1 (`r3-tensor-z`).

Constructs and exhaustively verifies mode-specific exact characteristic-0 (`MODE_Z`, exact 3-bit
two's-complement `{-3, -2, -1, 0, +1, +2, +3}` packed into 60-bit words `(b0 | b1<<20 | b2<<40)`)
AND exact `F_3` (`MODE_F3`, strict `{-1, 0, +1}` with `b1 == b2 == neg, b0 == nz`) seed bilinear
decompositions for all 6 open matrix-multiplication shapes:
  tidx = 0: <3,3,3> (schoolbook 27, Z record 23, open <= 22)
  tidx = 1: <3,3,4> (schoolbook 36, Z record 29, open <= 28)
  tidx = 2: <3,4,4> (schoolbook 48, Z record 38, open <= 37; RE-SEEDED from Round-3.5 rank-39 Z & F_3!)
  tidx = 3: <4,4,4> (schoolbook 64, Z record 49, open <= 48)
  tidx = 4: <3,4,5> (schoolbook 60, Z record 47, open <= 46; upgraded seed 2 to rank 51 via r39 + col!)
  tidx = 5: <4,4,5> (schoolbook 80, Z record 60, open <= 59)

Format v3 (`magic = 0x5A335254534E4303`, `98,752 B` exact, 64-byte aligned):
  * Stores 4 mode-isolated seeds per `(tidx, mode)` (`sm = (tidx << 1) | mode`, 12 * 4 = 48 seeds).
  * Hard build-time & parse-time invariants:
      - `MODE_Z` (`mode = 0`) NEVER receives any non-Z `F_3` seed (every seed verified `exact_z_errs == 0`!).
      - `MODE_F3` (`mode = 1`) NEVER receives any `|c| >= 2` coordinate (every seed verified `exact_f3_errs == 0`
        with strict `{-1, 0, +1}` `vec3_is_unit`, including BOTH `r35z_t2_f3_r39` AND `r35z_t2_z_r39` reduced mod 3!).
      - `seed_idx = 3` is universally exact schoolbook for every `(tidx, mode)` (`aux_flags & 0x10` intact!).

Strictly ZERO floats, ZERO `/` float division, ZERO `pow` with dynamic/negative exponents.
"""

from __future__ import annotations

import argparse
import json
import re
import struct
import sys
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import verify_v3 as V3  # noqa: E402

R3Z_CONST_MAGIC_V2: int = 0x5A335254534E4302
R3Z_CONST_VERSION_V2: int = 2
R3Z_CONST_MAGIC: int = 0x5A335254534E4303
R3Z_CONST_VERSION: int = 3
R3Z_NUM_SHAPES: int = 6
R3Z_NUM_MODES: int = 2
R3Z_NUM_SM: int = R3Z_NUM_SHAPES * R3Z_NUM_MODES  # 12
R3Z_SEEDS_PER_SHAPE: int = 4
R3Z_MAX_RANK: int = 84
R3Z_HEADER_BYTES: int = 64
R3Z_SHAPE_SPEC_BYTES: int = 64
R3Z_SEED_SCHEME_BYTES: int = 2048
R3Z_CONST_TOTAL_BYTES_V2: int = (
    R3Z_HEADER_BYTES
    + (R3Z_NUM_SHAPES * R3Z_SHAPE_SPEC_BYTES)
    + (R3Z_NUM_SHAPES * R3Z_SEEDS_PER_SHAPE * R3Z_SEED_SCHEME_BYTES)
)  # 49600 B
R3Z_CONST_TOTAL_BYTES: int = (
    R3Z_HEADER_BYTES
    + (R3Z_NUM_SHAPES * R3Z_SHAPE_SPEC_BYTES)
    + (R3Z_NUM_SM * R3Z_SEEDS_PER_SHAPE * R3Z_SEED_SCHEME_BYTES)
)  # 64 + 384 + 98304 = 98752 B

DEFAULT_CONST_BIN: Path = Path(r"E:\math-big-bang-v2\hunts_r3\const\r3_tensor_z_const.bin")
DEFAULT_CONST_JSON: Path = Path(r"E:\math-big-bang-v2\hunts_r3\const\r3_tensor_z_const.json")
DEFAULT_R35_Z_R39_TXT: Path = Path(
    r"E:\math-big-bang-v2\hunts_r3\runs\r35_campB_30m_20261123\cert\tensor_z\formulas\r35z_t2_z_r39.txt"
)
DEFAULT_R35_F3_R39_TXT: Path = Path(
    r"E:\math-big-bang-v2\hunts_r3\runs\r35_campB_30m_20261123\cert\tensor_z\formulas\r35z_t2_f3_r39.txt"
)

MASK20: int = 0xFFFFF
MASK32: int = 0xFFFFFFFF
MASK64: int = 0xFFFFFFFFFFFFFFFF

# Pinned 2025/2026 characteristic-0 (Z) benchmark specs & Round-4 weighted 16-slot schedule:
# (tidx, n, m, p, schoolbook, world_record_z, best_seed_rank, plus_max_rank, weight_slots)
SHAPE_SPECS: Tuple[Tuple[int, int, int, int, int, int, int, int, int], ...] = (
    (0, 3, 3, 3, 27, 23, 23, 32, 1),
    (1, 3, 3, 4, 36, 29, 30, 42, 3),
    (2, 3, 4, 4, 48, 38, 39, 54, 4),
    (3, 4, 4, 4, 64, 49, 49, 68, 2),
    (4, 3, 4, 5, 60, 47, 51, 64, 3),
    (5, 4, 4, 5, 80, 60, 65, 84, 3),
)

# Packed 60-bit 3-bit two's-complement triple: (u60, v60, w60)
# Each 60-bit word stores (b0 & 0xFFFFF) | ((b1 & 0xFFFFF) << 20) | ((b2 & 0xFFFFF) << 40),
# where coordinate k has value ((b0>>k)&1) + 2*((b1>>k)&1) - 4*((b2>>k)&1) in {-3..+3} (-4 forbidden).
# Notice that {-1, 0, +1} satisfies b1 == b2 and (b1 & ~b0) == 0, unifying Z and F_3 bit-for-bit!
PackedTriple = Tuple[int, int, int]
B3Vec = Tuple[int, int, int]  # (b0, b1, b2)


# ---------------------------------------------------------------------------
# Pure-Integer 3-Bit Two's-Complement Bit-Sliced Helpers (Exact Z {-3..+3} & F_3)
# ---------------------------------------------------------------------------

def _sm64_mix(z: int) -> int:
    z &= MASK64
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
    return (z ^ (z >> 31)) & MASK64


def _sm64_next(st: int) -> Tuple[int, int]:
    st = (st + 0x9E3779B97F4A7C15) & MASK64
    return st, _sm64_mix(st)


def _ctz20(x: int) -> int:
    x &= MASK20
    return (x & -x).bit_length() - 1


def pack_vec60(b0: int, b1: int, b2: int) -> int:
    return ((b0 & MASK20) | ((b1 & MASK20) << 20) | ((b2 & MASK20) << 40)) & MASK64


def unpack_vec60(w: int) -> B3Vec:
    return (w & MASK20), ((w >> 20) & MASK20), ((w >> 40) & MASK20)


def vec_to_b3(vec: Sequence[int]) -> B3Vec:
    b0 = 0
    b1 = 0
    b2 = 0
    for idx, val in enumerate(vec):
        if val < -3 or val > 3:
            raise ValueError(f"Entry {val} out of exact 3-bit range {{-3..+3}} at index {idx}")
        tc = val & 7
        if tc & 1:
            b0 |= 1 << idx
        if tc & 2:
            b1 |= 1 << idx
        if tc & 4:
            b2 |= 1 << idx
    return b0, b1, b2


def vec_to_u60(vec: Sequence[int]) -> int:
    b0, b1, b2 = vec_to_b3(vec)
    return pack_vec60(b0, b1, b2)


def b3_to_vec(b0: int, b1: int, b2: int, dim: int) -> List[int]:
    mask = (1 << dim) - 1
    if ((b0 | b1 | b2) & ~mask) != 0:
        raise ValueError("Bit out of dimension bounds")
    if (b2 & (~b1) & (~b0) & MASK20) != 0:
        raise ValueError("Forbidden -4 encoding in 3-bit vector")
    out: List[int] = []
    for idx in range(dim):
        v = ((b0 >> idx) & 1) + (2 * ((b1 >> idx) & 1)) - (4 * ((b2 >> idx) & 1))
        out.append(v)
    return out


def u60_to_vec(w: int, dim: int) -> List[int]:
    if (w >> 60) != 0:
        raise ValueError("Nonzero upper 4 bits in 60-bit packed vector")
    b0, b1, b2 = unpack_vec60(w)
    return b3_to_vec(b0, b1, b2, dim)


def vec3_neg(b0: int, b1: int, b2: int) -> B3Vec:
    r0 = b0 & MASK20
    r1 = (b1 ^ b0) & MASK20
    r2 = (b2 ^ (b0 | b1)) & MASK20
    return r0, r1, r2


def vec3_is_unit(b0: int, b1: int, b2: int) -> bool:
    """True iff every coordinate is in {-1, 0, +1}."""
    return (((b1 ^ b2) | (b2 & (~b0))) & MASK20) == 0


def vec3_add_z(a0: int, a1: int, a2: int, b0: int, b1: int, b2: int) -> Tuple[bool, int, int, int]:
    """Exact 3-bit two's-complement bit-sliced addition over Z in {-3..+3}."""
    s0 = (a0 ^ b0) & MASK20
    c0 = (a0 & b0) & MASK20
    ab1 = (a1 ^ b1) & MASK20
    s1 = (ab1 ^ c0) & MASK20
    c1 = ((a1 & b1) | (c0 & ab1)) & MASK20
    ab2 = (a2 ^ b2) & MASK20
    s2 = (ab2 ^ c1) & MASK20
    c2 = ((a2 & b2) | (c1 & ab2)) & MASK20
    ovf = ((c1 ^ c2) | (s2 & (~s1) & (~s0))) & MASK20
    return (ovf == 0), s0, s1, s2


def vec3_add_f3(a0: int, a1: int, a2: int, b0: int, b1: int, b2: int) -> Tuple[bool, int, int, int]:
    """Exact bit-sliced F_3 addition in {-1, 0, +1} (where b1 == b2 == neg, b0 == nz)."""
    ab = (a0 & b0) & MASK20
    r0 = ((a0 | b0) & (~(ab & (a1 ^ b1)))) & MASK20
    r1 = (((a1 | b1) ^ ab) & r0) & MASK20
    return True, r0, r1, r1


def canonicalize_b3_triple(
    u0: int, u1: int, u2: int,
    v0: int, v1: int, v2: int,
    w0: int, w1: int, w2: int,
    mode: int = 0,
) -> Tuple[int, int, int, int, int, int, int, int, int]:
    """Canonicalize sign (and primitive GCD scale 2/3 into w for MODE_Z) of a 3-bit triple.

    Matches `canonicalize_slot_lds` in `r3_tensor_z.hip` BIT-FOR-BIT!
    """
    um = (u0 | u1 | u2) & MASK20
    vm = (v0 | v1 | v2) & MASK20
    wm = (w0 | w1 | w2) & MASK20

    if mode == 0 and um != 0 and vm != 0 and wm != 0:
        if vec3_is_unit(w0, w1, w2):
            if u0 == 0:
                u0, u1 = u1, u2
                w1, w0 = w0, 0
            elif (((u0 ^ (u1 ^ u2)) | (u1 & u2)) & MASK20) == 0:
                u1 = u2
                w1 = (w0 & (~w2)) & MASK20
        if vec3_is_unit(w0, w1, w2):
            if v0 == 0:
                v0, v1 = v1, v2
                w1, w0 = w0, 0
            elif (((v0 ^ (v1 ^ v2)) | (v1 & v2)) & MASK20) == 0:
                v1 = v2
                w1 = (w0 & (~w2)) & MASK20

    um = (u0 | u1 | u2) & MASK20
    if um != 0:
        lsb = _ctz20(um)
        if (u2 >> lsb) & 1:
            u0, u1, u2 = vec3_neg(u0, u1, u2)
            w0, w1, w2 = vec3_neg(w0, w1, w2)
    vm = (v0 | v1 | v2) & MASK20
    if vm != 0:
        lsb = _ctz20(vm)
        if (v2 >> lsb) & 1:
            v0, v1, v2 = vec3_neg(v0, v1, v2)
            w0, w1, w2 = vec3_neg(w0, w1, w2)

    return u0, u1, u2, v0, v1, v2, w0, w1, w2


def canonicalize_packed_triple(tr: PackedTriple, mode: int = 0) -> PackedTriple:
    u0, u1, u2 = unpack_vec60(tr[0])
    v0, v1, v2 = unpack_vec60(tr[1])
    w0, w1, w2 = unpack_vec60(tr[2])
    u0, u1, u2, v0, v1, v2, w0, w1, w2 = canonicalize_b3_triple(
        u0, u1, u2, v0, v1, v2, w0, w1, w2, mode=mode
    )
    return pack_vec60(u0, u1, u2), pack_vec60(v0, v1, v2), pack_vec60(w0, w1, w2)


def scheme_signature(triples: Sequence[PackedTriple], mode: int = 0) -> Tuple[int, int]:
    """Order-independent canonical 128-bit structural digest of a packed 3-bit scheme.

    Matches `compute_scheme_digest_lane0` in `r3_tensor_z.hip` BIT-FOR-BIT!
    """
    r = len(triples)
    h_lo = (0x52335A54454E5302 ^ ((r * 0x9E3779B97F4A7C15) & MASK64)) & MASK64
    h_hi = (0x9E3779B97F4A7C15 ^ (((r << 32) | r) & MASK64)) & MASK64
    for tr in triples:
        k0, k1, k2 = canonicalize_packed_triple(tr, mode=mode)
        t_lo = _sm64_mix(k0 ^ _sm64_mix(k1 ^ 0xA0761D6478BD642F) ^ _sm64_mix(k2 ^ 0xE7037ED1A0B428DB))
        t_hi = _sm64_mix(k2 ^ _sm64_mix(k0 ^ 0x8EBC6AF09C88C6E3) ^ _sm64_mix(k1 ^ 0x589965CC75374CC3))
        h_lo = (h_lo ^ t_lo) & MASK64
        h_hi = (h_hi + t_hi) & MASK64
    return _sm64_mix(h_lo ^ r), _sm64_mix(h_hi ^ (r << 16))


def verify_mm_tensor_exact(
    n: int,
    m: int,
    p: int,
    triples: Sequence[PackedTriple],
    mod_p: int = 0,
) -> int:
    """Exhaustively verify sum_l u_l (x) v_l (x) w_l == <n,m,p> over Z (mod_p=0) or F_3 (mod_p=3).

    Supports exact 3-bit signed entries {-3, -2, -1, 0, +1, +2, +3} (enforcing {-1, 0, +1} for F_3).
    Returns exact count of mismatched tensor entries out of (n*m)*(m*p)*(n*p).
    """
    dim_a = n * m
    dim_b = m * p
    dim_c = n * p
    mask_a = (1 << dim_a) - 1
    mask_b = (1 << dim_b) - 1
    mask_c = (1 << dim_c) - 1
    total_entries = dim_a * dim_b * dim_c

    decoded: List[Tuple[List[Tuple[int, int]], List[Tuple[int, int]], List[Tuple[int, int]]]] = []
    for u60, v60, w60 in triples:
        if (u60 >> 60) != 0 or (v60 >> 60) != 0 or (w60 >> 60) != 0:
            return total_entries
        u0, u1, u2 = unpack_vec60(u60)
        v0, v1, v2 = unpack_vec60(v60)
        w0, w1, w2 = unpack_vec60(w60)

        if ((u0 | u1 | u2) & ~mask_a) != 0 or ((v0 | v1 | v2) & ~mask_b) != 0 or ((w0 | w1 | w2) & ~mask_c) != 0:
            return total_entries
        if (u0 | u1 | u2) == 0 or (v0 | v1 | v2) == 0 or (w0 | w1 | w2) == 0:
            return total_entries
        # Forbid -4 encoding in all axes
        if (u2 & (~u1) & (~u0) & MASK20) != 0:
            return total_entries
        if (v2 & (~v1) & (~v0) & MASK20) != 0:
            return total_entries
        if (w2 & (~w1) & (~w0) & MASK20) != 0:
            return total_entries
        # For F_3 mode, strictly enforce {-1, 0, +1}
        if mod_p == 3:
            if not (vec3_is_unit(u0, u1, u2) and vec3_is_unit(v0, v1, v2) and vec3_is_unit(w0, w1, w2)):
                return total_entries

        u_vec = b3_to_vec(u0, u1, u2, dim_a)
        v_vec = b3_to_vec(v0, v1, v2, dim_b)
        w_vec = b3_to_vec(w0, w1, w2, dim_c)
        u_nz = [(i, val) for i, val in enumerate(u_vec) if val != 0]
        v_nz = [(j, val) for j, val in enumerate(v_vec) if val != 0]
        w_nz = [(k, val) for k, val in enumerate(w_vec) if val != 0]
        decoded.append((u_nz, v_nz, w_nz))

    acc = [0] * total_entries
    stride_a = dim_b * dim_c
    for u_nz, v_nz, w_nz in decoded:
        for ai, ua in u_nz:
            base_a = ai * stride_a
            for bj, vb in v_nz:
                uv = ua * vb
                base_ab = base_a + bj * dim_c
                for ck, wc in w_nz:
                    acc[base_ab + ck] += uv * wc

    for i in range(n):
        for j in range(m):
            a = i * m + j
            for k in range(p):
                b = j * p + k
                c = i * p + k
                acc[a * stride_a + b * dim_c + c] -= 1

    errs = 0
    if mod_p == 0:
        for val in acc:
            if val != 0:
                errs += 1
    else:
        for val in acc:
            if (val % mod_p) != 0:
                errs += 1
    return errs


# ---------------------------------------------------------------------------
# Exact Ternary {-1, 0, +1} Seed Decompositions (Packed Directly as 60-bit B3!)
# ---------------------------------------------------------------------------

def schoolbook_scheme(n: int, m: int, p: int) -> List[PackedTriple]:
    triples: List[PackedTriple] = []
    for i in range(n):
        for j in range(m):
            a = i * m + j
            for k in range(p):
                b = j * p + k
                c = i * p + k
                triples.append((pack_vec60(1 << a, 0, 0), pack_vec60(1 << b, 0, 0), pack_vec60(1 << c, 0, 0)))
    return triples


def _parse_terms_1idx(
    n: int,
    m: int,
    p: int,
    u_defs: Sequence[Sequence[Tuple[int, int, int]]],
    v_defs: Sequence[Sequence[Tuple[int, int, int]]],
    c_defs: Dict[Tuple[int, int], Sequence[Tuple[int, int]]],
) -> List[PackedTriple]:
    rank = len(u_defs)
    assert len(v_defs) == rank
    w_lists: List[List[int]] = [[0] * (n * p) for _ in range(rank)]
    for (ci, ck), terms in c_defs.items():
        c_bit = (ci - 1) * p + (ck - 1)
        for sgn, r_1idx in terms:
            w_lists[r_1idx - 1][c_bit] += sgn

    triples: List[PackedTriple] = []
    for r in range(rank):
        u_vec = [0] * (n * m)
        for sgn, ai, aj in u_defs[r]:
            u_vec[(ai - 1) * m + (aj - 1)] += sgn
        v_vec = [0] * (m * p)
        for sgn, bj, bk in v_defs[r]:
            v_vec[(bj - 1) * p + (bk - 1)] += sgn
        triples.append(
            canonicalize_packed_triple(
                (vec_to_u60(u_vec), vec_to_u60(v_vec), vec_to_u60(w_lists[r])),
                mode=0,
            )
        )
    return triples


def strassen_2x2() -> List[PackedTriple]:
    """Classic Strassen (1969) <2,2,2> rank-7 exact {-1,0,+1} decomposition."""
    u_defs = [
        [(1, 1, 1), (1, 2, 2)],
        [(1, 2, 1), (1, 2, 2)],
        [(1, 1, 1)],
        [(1, 2, 2)],
        [(1, 1, 1), (1, 1, 2)],
        [(-1, 1, 1), (1, 2, 1)],
        [(1, 1, 2), (-1, 2, 2)],
    ]
    v_defs = [
        [(1, 1, 1), (1, 2, 2)],
        [(1, 1, 1)],
        [(1, 1, 2), (-1, 2, 2)],
        [(-1, 1, 1), (1, 2, 1)],
        [(1, 2, 2)],
        [(1, 1, 1), (1, 1, 2)],
        [(1, 2, 1), (1, 2, 2)],
    ]
    c_defs = {
        (1, 1): [(1, 1), (1, 4), (-1, 5), (1, 7)],
        (1, 2): [(1, 3), (1, 5)],
        (2, 1): [(1, 2), (1, 4)],
        (2, 2): [(1, 1), (-1, 2), (1, 3), (1, 6)],
    }
    return _parse_terms_1idx(2, 2, 2, u_defs, v_defs, c_defs)


def winograd_2x2() -> List[PackedTriple]:
    """Winograd (1971) <2,2,2> rank-7 15-addition exact {-1,0,+1} decomposition."""
    u_defs = [
        [(1, 1, 1)],
        [(1, 1, 2)],
        [(1, 1, 1), (1, 1, 2), (-1, 2, 1), (-1, 2, 2)],
        [(1, 2, 2)],
        [(1, 2, 1), (1, 2, 2)],
        [(-1, 1, 1), (1, 2, 1), (1, 2, 2)],
        [(1, 1, 1), (-1, 2, 1)],
    ]
    v_defs = [
        [(1, 1, 1)],
        [(1, 2, 1)],
        [(1, 2, 2)],
        [(1, 1, 1), (-1, 1, 2), (-1, 2, 1), (1, 2, 2)],
        [(-1, 1, 1), (1, 1, 2)],
        [(1, 1, 1), (-1, 1, 2), (1, 2, 2)],
        [(-1, 1, 2), (1, 2, 2)],
    ]
    c_defs = {
        (1, 1): [(1, 1), (1, 2)],
        (1, 2): [(1, 1), (1, 3), (1, 5), (1, 6)],
        (2, 1): [(1, 1), (-1, 4), (1, 6), (1, 7)],
        (2, 2): [(1, 1), (1, 5), (1, 6), (1, 7)],
    }
    return _parse_terms_1idx(2, 2, 2, u_defs, v_defs, c_defs)


def laderman_3x3() -> List[PackedTriple]:
    """Laderman (1976) <3,3,3> rank-23 exact {-1,0,+1} decomposition."""
    u_defs = [
        [(1, 1, 1), (1, 1, 2), (1, 1, 3), (-1, 2, 1), (-1, 2, 2), (-1, 3, 2), (-1, 3, 3)],
        [(1, 1, 1), (-1, 2, 1)],
        [(1, 2, 2)],
        [(-1, 1, 1), (1, 2, 1), (1, 2, 2)],
        [(1, 2, 1), (1, 2, 2)],
        [(1, 1, 1)],
        [(-1, 1, 1), (1, 3, 1), (1, 3, 2)],
        [(-1, 1, 1), (1, 3, 1)],
        [(1, 3, 1), (1, 3, 2)],
        [(1, 1, 1), (1, 1, 2), (1, 1, 3), (-1, 2, 2), (-1, 2, 3), (-1, 3, 1), (-1, 3, 2)],
        [(1, 3, 2)],
        [(-1, 1, 3), (1, 3, 2), (1, 3, 3)],
        [(1, 1, 3), (-1, 3, 3)],
        [(1, 1, 3)],
        [(1, 3, 2), (1, 3, 3)],
        [(-1, 1, 3), (1, 2, 2), (1, 2, 3)],
        [(1, 1, 3), (-1, 2, 3)],
        [(1, 2, 2), (1, 2, 3)],
        [(1, 1, 2)],
        [(1, 2, 3)],
        [(1, 2, 1)],
        [(1, 3, 1)],
        [(1, 3, 3)],
    ]
    v_defs = [
        [(1, 2, 2)],
        [(-1, 1, 2), (1, 2, 2)],
        [(-1, 1, 1), (1, 1, 2), (1, 2, 1), (-1, 2, 2), (-1, 2, 3), (-1, 3, 1), (1, 3, 3)],
        [(1, 1, 1), (-1, 1, 2), (1, 2, 2)],
        [(-1, 1, 1), (1, 1, 2)],
        [(1, 1, 1)],
        [(1, 1, 1), (-1, 1, 3), (1, 2, 3)],
        [(1, 1, 3), (-1, 2, 3)],
        [(-1, 1, 1), (1, 1, 3)],
        [(1, 2, 3)],
        [(-1, 1, 1), (1, 1, 3), (1, 2, 1), (-1, 2, 2), (-1, 2, 3), (-1, 3, 1), (1, 3, 2)],
        [(1, 2, 2), (1, 3, 1), (-1, 3, 2)],
        [(1, 2, 2), (-1, 3, 2)],
        [(1, 3, 1)],
        [(-1, 3, 1), (1, 3, 2)],
        [(1, 2, 3), (1, 3, 1), (-1, 3, 3)],
        [(1, 2, 3), (-1, 3, 3)],
        [(-1, 3, 1), (1, 3, 3)],
        [(1, 2, 1)],
        [(1, 3, 2)],
        [(1, 1, 3)],
        [(1, 1, 2)],
        [(1, 3, 3)],
    ]
    c_defs = {
        (1, 1): [(1, 6), (1, 14), (1, 19)],
        (1, 2): [(1, 1), (1, 4), (1, 5), (1, 6), (1, 12), (1, 14), (1, 15)],
        (1, 3): [(1, 6), (1, 7), (1, 9), (1, 10), (1, 14), (1, 16), (1, 18)],
        (2, 1): [(1, 2), (1, 3), (1, 4), (1, 6), (1, 14), (1, 16), (1, 17)],
        (2, 2): [(1, 2), (1, 4), (1, 5), (1, 6), (1, 20)],
        (2, 3): [(1, 14), (1, 16), (1, 17), (1, 18), (1, 21)],
        (3, 1): [(1, 6), (1, 7), (1, 8), (1, 11), (1, 12), (1, 13), (1, 14)],
        (3, 2): [(1, 12), (1, 13), (1, 14), (1, 15), (1, 22)],
        (3, 3): [(1, 6), (1, 7), (1, 8), (1, 9), (1, 23)],
    }
    return _parse_terms_1idx(3, 3, 3, u_defs, v_defs, c_defs)


def hopcroft_kerr_2x3x3() -> List[PackedTriple]:
    """Exact Hopcroft-Kerr (1971) <2,3,3> rank-15 decomposition over {-1, 0, +1}."""
    u_defs = [
        [(1, 1, 1)],
        [(1, 1, 1), (1, 2, 1)],
        [(1, 1, 2)],
        [(1, 2, 2)],
        [(1, 1, 3), (1, 2, 3)],
        [(1, 2, 3)],
        [(1, 1, 1), (1, 2, 1), (1, 1, 2), (1, 2, 2)],
        [(1, 1, 1), (1, 2, 1), (1, 2, 2)],
        [(1, 2, 1), (1, 2, 2)],
        [(1, 1, 2), (1, 2, 2), (1, 1, 3), (1, 2, 3)],
        [(1, 1, 2), (1, 1, 3), (1, 2, 3)],
        [(1, 1, 2), (1, 1, 3)],
        [(1, 1, 1), (-1, 2, 3)],
        [(1, 2, 1), (1, 2, 3)],
        [(1, 1, 1), (1, 1, 3)],
    ]
    v_defs = [
        [(1, 1, 1), (-1, 3, 1), (-1, 1, 2)],
        [(1, 1, 1), (-1, 2, 1), (-1, 1, 3)],
        [(-1, 2, 1), (1, 2, 2), (-1, 3, 2)],
        [(-1, 1, 2), (1, 2, 2), (-1, 2, 3)],
        [(-1, 3, 1), (-1, 2, 3), (1, 3, 3)],
        [(-1, 3, 2), (-1, 1, 3), (1, 3, 3)],
        [(1, 2, 1)],
        [(-1, 2, 1), (1, 1, 2)],
        [(-1, 1, 2)],
        [(1, 2, 3)],
        [(1, 3, 2), (-1, 2, 3)],
        [(-1, 3, 2)],
        [(-1, 3, 1), (1, 1, 3)],
        [(-1, 1, 3)],
        [(1, 3, 1)],
    ]
    c_defs = {
        (1, 1): [(1, 1), (1, 7), (1, 8), (1, 9), (1, 15)],
        (1, 2): [(1, 3), (1, 7), (1, 8), (1, 9), (-1, 12)],
        (1, 3): [(1, 5), (-1, 6), (-1, 11), (-1, 12), (1, 13), (1, 15)],
        (2, 1): [(-1, 1), (1, 2), (-1, 8), (-1, 9), (1, 13), (-1, 14)],
        (2, 2): [(1, 4), (-1, 9), (1, 10), (1, 11), (1, 12)],
        (2, 3): [(1, 6), (1, 10), (1, 11), (1, 12), (-1, 14)],
    }
    trs = _parse_terms_1idx(2, 3, 3, u_defs, v_defs, c_defs)
    assert len(trs) == 15 and verify_mm_tensor_exact(2, 3, 3, trs, mod_p=0) == 0
    return trs


def tensor_product_schemes(
    s1: Sequence[PackedTriple],
    n1: int, m1: int, p1: int,
    s2: Sequence[PackedTriple],
    n2: int, m2: int, p2: int,
) -> List[PackedTriple]:
    n, m, p = n1 * n2, m1 * m2, p1 * p2
    out: List[PackedTriple] = []
    for u1_60, v1_60, w1_60 in s1:
        u1 = u60_to_vec(u1_60, n1 * m1)
        v1 = u60_to_vec(v1_60, m1 * p1)
        w1 = u60_to_vec(w1_60, n1 * p1)
        for u2_60, v2_60, w2_60 in s2:
            u2 = u60_to_vec(u2_60, n2 * m2)
            v2 = u60_to_vec(v2_60, m2 * p2)
            w2 = u60_to_vec(w2_60, n2 * p2)

            u_vec = [0] * (n * m)
            for i1 in range(n1):
                for j1 in range(m1):
                    c1 = u1[i1 * m1 + j1]
                    if c1 == 0:
                        continue
                    for i2 in range(n2):
                        for j2 in range(m2):
                            c2 = u2[i2 * m2 + j2]
                            if c2 != 0:
                                u_vec[(i1 * n2 + i2) * m + (j1 * m2 + j2)] = c1 * c2

            v_vec = [0] * (m * p)
            for j1 in range(m1):
                for k1 in range(p1):
                    c1 = v1[j1 * p1 + k1]
                    if c1 == 0:
                        continue
                    for j2 in range(m2):
                        for k2 in range(p2):
                            c2 = v2[j2 * p2 + k2]
                            if c2 != 0:
                                v_vec[(j1 * m2 + j2) * p + (k1 * p2 + k2)] = c1 * c2

            w_vec = [0] * (n * p)
            for i1 in range(n1):
                for k1 in range(p1):
                    c1 = w1[i1 * p1 + k1]
                    if c1 == 0:
                        continue
                    for i2 in range(n2):
                        for k2 in range(p2):
                            c2 = w2[i2 * p2 + k2]
                            if c2 != 0:
                                w_vec[(i1 * n2 + i2) * p + (k1 * p2 + k2)] = c1 * c2

            out.append(canonicalize_packed_triple((vec_to_u60(u_vec), vec_to_u60(v_vec), vec_to_u60(w_vec)), 0))
    return out


def _greedy_merge_ternary_z(triples: Sequence[PackedTriple]) -> List[PackedTriple]:
    arr = [canonicalize_packed_triple(t, mode=0) for t in triples]
    changed = True
    while changed:
        changed = False
        r = len(arr)
        i = 0
        while i < r:
            u_i, v_i, w_i = arr[i]
            ui0, ui1, ui2 = unpack_vec60(u_i)
            vi0, vi1, vi2 = unpack_vec60(v_i)
            wi0, wi1, wi2 = unpack_vec60(w_i)
            merged = False
            for j in range(i + 1, r):
                u_j, v_j, w_j = arr[j]
                uj0, uj1, uj2 = unpack_vec60(u_j)
                vj0, vj1, vj2 = unpack_vec60(v_j)
                wj0, wj1, wj2 = unpack_vec60(w_j)
                nwj0, nwj1, nwj2 = vec3_neg(wj0, wj1, wj2)
                u_eq = (u_i == u_j)
                v_eq = (v_i == v_j)
                w_pos = (w_i == w_j)
                w_neg = (wi0 == nwj0 and wi1 == nwj1 and wi2 == nwj2)
                if u_eq and v_eq:
                    ok, r0, r1, r2 = vec3_add_z(wi0, wi1, wi2, wj0, wj1, wj2)
                    if ok and vec3_is_unit(r0, r1, r2):
                        arr.pop(j)
                        if (r0 | r1 | r2) == 0:
                            arr.pop(i)
                        else:
                            arr[i] = canonicalize_packed_triple((u_i, v_i, pack_vec60(r0, r1, r2)), 0)
                        changed = True
                        merged = True
                        break
                elif u_eq and (w_pos or w_neg):
                    bv0, bv1, bv2 = (vj0, vj1, vj2) if w_pos else vec3_neg(vj0, vj1, vj2)
                    ok, r0, r1, r2 = vec3_add_z(vi0, vi1, vi2, bv0, bv1, bv2)
                    if ok and vec3_is_unit(r0, r1, r2):
                        arr.pop(j)
                        if (r0 | r1 | r2) == 0:
                            arr.pop(i)
                        else:
                            arr[i] = canonicalize_packed_triple((u_i, pack_vec60(r0, r1, r2), w_i), 0)
                        changed = True
                        merged = True
                        break
                elif v_eq and (w_pos or w_neg):
                    bu0, bu1, bu2 = (uj0, uj1, uj2) if w_pos else vec3_neg(uj0, uj1, uj2)
                    ok, r0, r1, r2 = vec3_add_z(ui0, ui1, ui2, bu0, bu1, bu2)
                    if ok and vec3_is_unit(r0, r1, r2):
                        arr.pop(j)
                        if (r0 | r1 | r2) == 0:
                            arr.pop(i)
                        else:
                            arr[i] = canonicalize_packed_triple((pack_vec60(r0, r1, r2), v_i, w_i), 0)
                        changed = True
                        merged = True
                        break
            if merged:
                break
            i += 1
    return arr


def restrict_tensor_product_schemes(
    s1: Sequence[PackedTriple],
    n1: int, m1: int, p1: int,
    s2: Sequence[PackedTriple],
    n2: int, m2: int, p2: int,
    keep_rows: Sequence[int],
    keep_mid: Sequence[int],
    keep_cols: Sequence[int],
) -> List[PackedTriple]:
    """Compute Kronecker product of <n1,m1,p1> x <n2,m2,p2> and immediately restrict to sub-indices."""
    n, m, p = n1 * n2, m1 * m2, p1 * p2
    out: List[PackedTriple] = []
    for u1_60, v1_60, w1_60 in s1:
        u1 = u60_to_vec(u1_60, n1 * m1)
        v1 = u60_to_vec(v1_60, m1 * p1)
        w1 = u60_to_vec(w1_60, n1 * p1)
        for u2_60, v2_60, w2_60 in s2:
            u2 = u60_to_vec(u2_60, n2 * m2)
            v2 = u60_to_vec(v2_60, m2 * p2)
            w2 = u60_to_vec(w2_60, n2 * p2)

            u_full = [0] * (n * m)
            for i1 in range(n1):
                for j1 in range(m1):
                    c1 = u1[i1 * m1 + j1]
                    if c1 == 0:
                        continue
                    for i2 in range(n2):
                        for j2 in range(m2):
                            c2 = u2[i2 * m2 + j2]
                            if c2 != 0:
                                u_full[(i1 * n2 + i2) * m + (j1 * m2 + j2)] = c1 * c2

            v_full = [0] * (m * p)
            for j1 in range(m1):
                for k1 in range(p1):
                    c1 = v1[j1 * p1 + k1]
                    if c1 == 0:
                        continue
                    for j2 in range(m2):
                        for k2 in range(p2):
                            c2 = v2[j2 * p2 + k2]
                            if c2 != 0:
                                v_full[(j1 * m2 + j2) * p + (k1 * p2 + k2)] = c1 * c2

            w_full = [0] * (n * p)
            for i1 in range(n1):
                for k1 in range(p1):
                    c1 = w1[i1 * p1 + k1]
                    if c1 == 0:
                        continue
                    for i2 in range(n2):
                        for k2 in range(p2):
                            c2 = w2[i2 * p2 + k2]
                            if c2 != 0:
                                w_full[(i1 * n2 + i2) * p + (k1 * p2 + k2)] = c1 * c2

            u_new = [u_full[ri * m + mj] for ri in keep_rows for mj in keep_mid]
            v_new = [v_full[mj * p + ck] for mj in keep_mid for ck in keep_cols]
            w_new = [w_full[ri * p + ck] for ri in keep_rows for ck in keep_cols]
            nu = vec_to_u60(u_new)
            nv = vec_to_u60(v_new)
            nw = vec_to_u60(w_new)
            if nu != 0 and nv != 0 and nw != 0:
                out.append(canonicalize_packed_triple((nu, nv, nw), 0))
    return _greedy_merge_ternary_z(out)


def cyclic_shift_scheme(triples: Sequence[PackedTriple], n: int, m: int, p: int) -> List[PackedTriple]:
    """Exact trace symmetry: <n,m,p> -> <m,p,n>."""
    out: List[PackedTriple] = []
    for u60, v60, w60 in triples:
        u = u60_to_vec(u60, n * m)
        v = u60_to_vec(v60, m * p)
        w = u60_to_vec(w60, n * p)
        u_new = list(v)
        v_new = [w[i * p + k] for k in range(p) for i in range(n)]
        w_new = [u[i * m + j] for j in range(m) for i in range(n)]
        out.append(canonicalize_packed_triple((vec_to_u60(u_new), vec_to_u60(v_new), vec_to_u60(w_new)), 0))
    return out


def direct_sum_cols(
    s1: Sequence[PackedTriple],
    n: int, m: int, p1: int,
    s2: Sequence[PackedTriple],
    p2: int,
    mode: int = 0,
) -> List[PackedTriple]:
    p = p1 + p2
    out: List[PackedTriple] = []
    for u60, v60, w60 in s1:
        v1 = u60_to_vec(v60, m * p1)
        w1 = u60_to_vec(w60, n * p1)
        v_new = [0] * (m * p)
        w_new = [0] * (n * p)
        for j in range(m):
            for k in range(p1):
                v_new[j * p + k] = v1[j * p1 + k]
        for i in range(n):
            for k in range(p1):
                w_new[i * p + k] = w1[i * p1 + k]
        out.append(canonicalize_packed_triple((u60, vec_to_u60(v_new), vec_to_u60(w_new)), mode))
    for u60, v60, w60 in s2:
        v2 = u60_to_vec(v60, m * p2)
        w2 = u60_to_vec(w60, n * p2)
        v_new = [0] * (m * p)
        w_new = [0] * (n * p)
        for j in range(m):
            for k in range(p2):
                v_new[j * p + (p1 + k)] = v2[j * p2 + k]
        for i in range(n):
            for k in range(p2):
                w_new[i * p + (p1 + k)] = w2[i * p2 + k]
        out.append(canonicalize_packed_triple((u60, vec_to_u60(v_new), vec_to_u60(w_new)), mode))
    return out


def signed_perm_conjugate(
    triples: Sequence[PackedTriple],
    n: int, m: int, p: int,
    perm_i: Sequence[int], sgn_i: Sequence[int],
    perm_j: Sequence[int], sgn_j: Sequence[int],
    perm_k: Sequence[int], sgn_k: Sequence[int],
    mode: int = 0,
) -> List[PackedTriple]:
    out: List[PackedTriple] = []
    for u60, v60, w60 in triples:
        u = u60_to_vec(u60, n * m)
        v = u60_to_vec(v60, m * p)
        w = u60_to_vec(w60, n * p)
        u_new = [0] * (n * m)
        for i in range(n):
            for j in range(m):
                val = u[i * m + j]
                if val != 0:
                    u_new[perm_i[i] * m + perm_j[j]] = val * sgn_i[i] * sgn_j[j]
        v_new = [0] * (m * p)
        for j in range(m):
            for k in range(p):
                val = v[j * p + k]
                if val != 0:
                    v_new[perm_j[j] * p + perm_k[k]] = val * sgn_j[j] * sgn_k[k]
        w_new = [0] * (n * p)
        for i in range(n):
            for k in range(p):
                val = w[i * p + k]
                if val != 0:
                    w_new[perm_i[i] * p + perm_k[k]] = val * sgn_i[i] * sgn_k[k]
        out.append(canonicalize_packed_triple((vec_to_u60(u_new), vec_to_u60(v_new), vec_to_u60(w_new)), mode))
    return out


def reduce_packed_scheme_mod3(
    triples: Sequence[PackedTriple],
    n: int,
    m: int,
    p: int,
) -> List[PackedTriple]:
    """Reduce exact-Z packed triples (`max|c|<=3`) mod 3 into strict `{-1, 0, +1}` F_3 triples."""
    dim_a, dim_b, dim_c = n * m, m * p, n * p

    def _b3(v: int) -> int:
        r = v % 3
        return -1 if r == 2 else r

    out: List[PackedTriple] = []
    for u60, v60, w60 in triples:
        u = [_b3(x) for x in u60_to_vec(u60, dim_a)]
        v = [_b3(x) for x in u60_to_vec(v60, dim_b)]
        w = [_b3(x) for x in u60_to_vec(w60, dim_c)]
        if any(u) and any(v) and any(w):
            out.append(canonicalize_packed_triple((vec_to_u60(u), vec_to_u60(v), vec_to_u60(w)), mode=1))
    return out


# ---------------------------------------------------------------------------
# Certified Round-3.5 `<3,4,4>` Rank-39 Champions Importer (Exact Z & Exact F_3)
# ---------------------------------------------------------------------------

_R35_Z_R39_EXPECTED_SIG: Tuple[int, int] = (0xAA874775B5152A8D, 0x3D65E24D980CF4CE)
_R35_F3_R39_EXPECTED_SIG: Tuple[int, int] = (0xEC198C00357D614B, 0xE06A8C39D1B72FBC)

# Exact canonical 60-bit fallback snapshots of the certified Round-3.5 Camp-B rank-39 champions,
# cross-checked bit-for-bit against the `.txt` formula files whenever present on disk.
_EMBEDDED_R35_Z_R39: Tuple[PackedTriple, ...] = (
    (0x401, 0x2A8002A8006F9, 0x477),
    (0x8020080200807, 0x20800208006090, 0x4010040100D01),
    (0x240002400C66, 0x2000020000E020, 0x906),
    (0x1200012000161, 0x100009000038, 0x9660096600966),
    (0x400004000060, 0x88, 0x6600066000FF),
    (0x200002000461, 0x2880028800E810, 0x9760097600976),
    (0x500005000055, 0x20000200002220, 0x300003000030),
    (0xA0000A0000F00, 0x80000800009, 0x300),
    (0x100001000011, 0x2200022002222, 0x646),
    (0xA0000A0000AA, 0xC0000C0000E000, 0x9000090000F),
    (0xC0, 0x2200022000330, 0x660006600066),
    (0x1, 0x2040020400606, 0x4440044400444),
    (0x20000200007, 0x20400204006060, 0x9090090900D0D),
    (0x240002400066, 0x20C0020C00E0E0, 0x9090090900909),
    (0xA00, 0x880008800099, 0x300),
    (0xC0, 0x880, 0xFF),
    (0x200002000061, 0x28C0028C00E8E8, 0x949),
    (0x5020050200707, 0xA0000A000030, 0x9000090000D00),
    (0x400, 0x81180811809999, 0x1010010100101),
    (0x80, 0x2990029980BBB0, 0x10),
    (0xC00, 0x10800108009090, 0x1010010100707),
    (0xC00, 0x3080030800B0B0, 0x6060060600606),
    (0x5, 0x4400044000660, 0x33),
    (0xA0000A0000F, 0x40000400006000, 0x9000090000C),
    (0xCC000CC000CCC, 0xC000, 0x6),
    (0x80, 0x8800088008888, 0x5000050000D0),
    (0x2140021400716, 0xCC000CC00CCCC, 0x400004000040),
    (0xA0000A0000A5, 0xC0000C0000E880, 0x36000360003F),
    (0xA00, 0xA0000A0000B0, 0x6000060000F00),
    (0x100001000411, 0x2280022802229, 0x6760067600676),
    (0x1000010000101, 0xAA000AA00033, 0x4660046600466),
    (0x1100011000111, 0xA0000A0000B, 0x666),
    (0xA0000A0000F0, 0x8, 0x4000040000D0),
    (0x4000040000404, 0xAA000AA000FF0, 0x77),
    (0x8000080000808, 0xA0000A0000F000, 0x1),
    (0x5020050200707, 0xC, 0x4400044000440),
    (0x2500025000752, 0xC0000C0000CCC0, 0x400004000040),
    (0x2040020400606, 0xCC, 0x4000040000400),
    (0x4C0004C0004C4, 0xAA000AA00C330, 0x760007600076),
)

_EMBEDDED_R35_F3_R39: Tuple[PackedTriple, ...] = (
    (0x4F2004F2006FB, 0x40A0040A004EEE, 0x410004100AFF),
    (0xAA000AA000BB0, 0x30000300003333, 0x777),
    (0x9420094200F4B, 0x2000020000A828, 0x58200582007C7),
    (0x2000020000F0, 0x30000300003330, 0x1100011000111),
    (0x1400014000BEF, 0x20000200A0A2, 0xB4C00B4C00FFC),
    (0x2020020200B0B, 0x12220122203333, 0x5550055500777),
    (0xC0, 0x8080080800F0F0, 0x1000010000110),
    (0x2020020200F0F, 0x4AA404AA40EEEE, 0x8890088900CCD),
    (0x2920029200BFB, 0x10020100201113, 0x2220022200BBA),
    (0x40400404006C6, 0xA0820A0820E0F3, 0x4100041000554),
    (0x1400014000550, 0x8220082200AAF5, 0x8000080000888),
    (0x6120061200E5F, 0xAEE00AEE00EEE4, 0x8880088800CC8),
    (0x4400044000EE0, 0xD22C0D22C0FFFD, 0xCCC00CCC00CCC),
    (0xD2000D2000FF, 0xAAA, 0x4480044800CCC),
    (0xD2000D2000FF0, 0xD0200D0200F0F0, 0x1000010000101),
    (0x140001400055, 0xA0000A0000A00A, 0xC),
    (0x2020020200B0B, 0x9444094440DDDD, 0x8880088800CCC),
    (0x8080080800E0E, 0xA0040A0040E00E, 0x40000400004),
    (0x2C2002C2003C3, 0x12220122201223, 0x1),
    (0x4440044400DDD, 0x20000200002220, 0xE1100E1100FFF),
    (0xCCC, 0x2220, 0x2000020000B),
    (0x2020020200F0F, 0x6AA406AA40EFFD, 0x1),
    (0x7820078200FAB, 0xE4C00E4C04ECE, 0xC8900C8900EFF),
    (0x1400014000550, 0x2828028280AAFF, 0xCC000CC00CCC),
    (0x9200092000BB, 0xAA0A, 0xE0100E0100F0F),
    (0x3800038000BB0, 0x2828028280AAAA, 0x8440084400CCC),
    (0xF0000F0000FF, 0xA0A0, 0x4B0004B000FF0),
    (0x2220022200777, 0x2200022002222, 0x8000080000B),
    (0x4040040400606, 0x4040040400E0E0, 0x4100041000550),
    (0x1200012000F30, 0x2202022020FF0F, 0x10000100101),
    (0xCC0, 0xEE0E, 0x4010040100505),
    (0x18000180005B0, 0xE0C20E0C20EEDF, 0x5000050000545),
    (0x1200012000B70, 0x52820528205FFF, 0x8890088900ABB),
    (0x4440044400666, 0x20000200002231, 0x1EE001EE00FFF),
    (0xFF0, 0x300C0300C0333D, 0xCCC00CCC00CCC),
    (0x9600096000FF0, 0x8808088080AA0A, 0x9020090200B0B),
    (0x8800088000EE0, 0xE0E00E0E00EEEE, 0x1040010400505),
    (0x1A0001A000BB0, 0x8080080800A0A0, 0x3800038000BB0),
    (0x4440044400666, 0x33, 0xA0000A0000AAA),
)


def _parse_lincomb_seed(expr: str, prefix: str, rows: int, cols: int) -> List[int]:
    vec = [0] * (rows * cols)
    s = expr.strip()
    if s == "0":
        return vec
    toks = re.findall(r"([+-]?)\s*(?:(\d+)\s*\*\s*)?([a-zA-Z]+)_(\d\d)", s)
    if not toks:
        raise ValueError(f"Bad lincomb expr: {expr!r}")
    for sgn_s, coeff_s, pfx, rc_s in toks:
        if pfx != prefix:
            raise ValueError(f"Bad var prefix {pfx!r} != {prefix!r}")
        sgn = -1 if sgn_s == "-" else 1
        coeff = int(coeff_s) if coeff_s else 1
        pos = int(rc_s[0]) * cols + int(rc_s[1])
        vec[pos] += sgn * coeff
    return vec


def import_bilinear_txt_as_packed(
    path: Path,
    n: int,
    m: int,
    p: int,
    mode: int,
) -> List[PackedTriple]:
    """Import a verified bilinear `.txt` formula file into canonical packed 60-bit triples."""
    text = path.read_text(encoding="utf-8")
    u_map: Dict[int, List[int]] = {}
    v_map: Dict[int, List[int]] = {}
    c_lines: List[Tuple[int, int, str]] = []
    for line in text.splitlines():
        s = line.strip()
        if not s or s.startswith("#"):
            continue
        mm = re.match(r"^M_(\d+)\s*=\s*\(([^)]+)\)\s*\*\s*\(([^)]+)\)$", s)
        if mm:
            r_idx = int(mm.group(1))
            u_map[r_idx] = _parse_lincomb_seed(mm.group(2), "a", n, m)
            v_map[r_idx] = _parse_lincomb_seed(mm.group(3), "b", m, p)
            continue
        mc = re.match(r"^c_(\d)(\d)\s*=\s*(.+)$", s)
        if mc:
            c_lines.append((int(mc.group(1)), int(mc.group(2)), mc.group(3).strip()))

    rank = len(u_map)
    if rank == 0 or set(u_map.keys()) != set(range(1, rank + 1)):
        raise ValueError(f"Invalid M_1..M_r in {path}")
    w_list = [[0] * (n * p) for _ in range(rank)]
    for ci, ck, rhs in c_lines:
        if rhs == "0":
            continue
        c_pos = ci * p + ck
        for sgn_s, coeff_s, r_s in re.findall(r"([+-]?)\s*(?:(\d+)\s*\*\s*)?M_(\d+)", rhs):
            sgn = -1 if sgn_s == "-" else 1
            coeff = int(coeff_s) if coeff_s else 1
            w_list[int(r_s) - 1][c_pos] += sgn * coeff

    trs: List[PackedTriple] = []
    for r_idx in range(1, rank + 1):
        tr = (vec_to_u60(u_map[r_idx]), vec_to_u60(v_map[r_idx]), vec_to_u60(w_list[r_idx - 1]))
        trs.append(canonicalize_packed_triple(tr, mode=mode))
    return trs


def load_r35_t2_champions(
    z_txt: Path = DEFAULT_R35_Z_R39_TXT,
    f3_txt: Path = DEFAULT_R35_F3_R39_TXT,
) -> Tuple[List[PackedTriple], List[PackedTriple], Dict[str, str]]:
    """Load & cross-verify Round-3.5 `<3,4,4>` rank-39 exact-Z (`max|c|=2`) and F_3 champions."""
    sources: Dict[str, str] = {}
    if z_txt.is_file():
        z_r39 = import_bilinear_txt_as_packed(z_txt, 3, 4, 4, mode=0)
        assert tuple(z_r39) == _EMBEDDED_R35_Z_R39, "r35z_t2_z_r39.txt mismatch vs verified canonical snapshot"
        sources["z_r39"] = str(z_txt)
    else:
        z_r39 = list(_EMBEDDED_R35_Z_R39)
        sources["z_r39"] = "embedded_verified_snapshot"

    if f3_txt.is_file():
        f3_r39 = import_bilinear_txt_as_packed(f3_txt, 3, 4, 4, mode=1)
        assert tuple(f3_r39) == _EMBEDDED_R35_F3_R39, "r35z_t2_f3_r39.txt mismatch vs verified canonical snapshot"
        sources["f3_r39"] = str(f3_txt)
    else:
        f3_r39 = list(_EMBEDDED_R35_F3_R39)
        sources["f3_r39"] = "embedded_verified_snapshot"

    assert len(z_r39) == 39 and verify_mm_tensor_exact(3, 4, 4, z_r39, mod_p=0) == 0
    assert scheme_signature(z_r39, mode=0) == _R35_Z_R39_EXPECTED_SIG
    assert len(f3_r39) == 39 and verify_mm_tensor_exact(3, 4, 4, f3_r39, mod_p=3) == 0
    assert scheme_signature(f3_r39, mode=1) == _R35_F3_R39_EXPECTED_SIG
    return z_r39, f3_r39, sources


def hopcroft_kerr_3x3x2() -> List[PackedTriple]:
    hk_233 = hopcroft_kerr_2x3x3()
    s_332 = cyclic_shift_scheme(hk_233, 2, 3, 3)
    assert len(s_332) == 15 and verify_mm_tensor_exact(3, 3, 2, s_332, mod_p=0) == 0
    return s_332


def block_strassen_3x4x4(use_winograd_inner: bool = False) -> List[PackedTriple]:
    """Exact ternary {-1, 0, +1} <3,4,4> rank-40 decomposition via outer Strassen with <1,2,2>=4."""
    inner_2x2 = winograd_2x2() if use_winograd_inner else strassen_2x2()
    inner_1x2x2 = schoolbook_scheme(1, 2, 2)
    outer_specs = [
        ([(1, 0, 0), (1, 1, 1)], [(1, 0, 0), (1, 1, 1)], [(1, 0, 0), (1, 1, 1)], 2),
        ([(1, 1, 0), (1, 1, 1)], [(1, 0, 0)], [(1, 1, 0), (-1, 1, 1)], 1),
        ([(1, 0, 0)], [(1, 0, 1), (-1, 1, 1)], [(1, 0, 1), (1, 1, 1)], 2),
        ([(1, 1, 1)], [(1, 1, 0), (-1, 0, 0)], [(1, 0, 0), (1, 1, 0)], 1),
        ([(1, 0, 0), (1, 0, 1)], [(1, 1, 1)], [(-1, 0, 0), (1, 0, 1)], 2),
        ([(1, 1, 0), (-1, 0, 0)], [(1, 0, 0), (1, 0, 1)], [(1, 1, 1)], 1),
        ([(1, 0, 1), (-1, 1, 1)], [(1, 1, 0), (1, 1, 1)], [(1, 0, 0)], 2),
    ]
    out: List[PackedTriple] = []
    for a_terms, b_terms, c_terms, nr_in in outer_specs:
        sub = inner_2x2 if nr_in == 2 else inner_1x2x2
        for u60, v60, w60 in sub:
            u_in = u60_to_vec(u60, nr_in * 2)
            v_in = u60_to_vec(v60, 4)
            w_in = u60_to_vec(w60, nr_in * 2)
            u_vec = [0] * 12
            v_vec = [0] * 16
            w_vec = [0] * 12
            for sgn, br, bc in a_terms:
                for i2 in range(nr_in):
                    gr = br * 2 + i2
                    if gr >= 3:
                        continue
                    for j2 in range(2):
                        val = u_in[i2 * 2 + j2]
                        if val != 0:
                            u_vec[gr * 4 + (bc * 2 + j2)] += sgn * val
            for sgn, br, bc in b_terms:
                for j2 in range(2):
                    for k2 in range(2):
                        val = v_in[j2 * 2 + k2]
                        if val != 0:
                            v_vec[(br * 2 + j2) * 4 + (bc * 2 + k2)] += sgn * val
            for sgn, br, bc in c_terms:
                for i2 in range(nr_in):
                    gr = br * 2 + i2
                    if gr >= 3:
                        continue
                    for k2 in range(2):
                        val = w_in[i2 * 2 + k2]
                        if val != 0:
                            w_vec[gr * 4 + (bc * 2 + k2)] += sgn * val
            out.append(canonicalize_packed_triple((vec_to_u60(u_vec), vec_to_u60(v_vec), vec_to_u60(w_vec)), 0))
    assert len(out) == 40 and verify_mm_tensor_exact(3, 4, 4, out, mod_p=0) == 0
    return out


def _max_abs_packed(triples: Sequence[PackedTriple], dim_a: int, dim_b: int, dim_c: int) -> int:
    mx = 0
    for u60, v60, w60 in triples:
        for vec in (u60_to_vec(u60, dim_a), u60_to_vec(v60, dim_b), u60_to_vec(w60, dim_c)):
            for val in vec:
                av = -val if val < 0 else val
                if av > mx:
                    mx = av
    return mx


def build_all_verified_seeds(
    z_r39_txt: Path = DEFAULT_R35_Z_R39_TXT,
    f3_r39_txt: Path = DEFAULT_R35_F3_R39_TXT,
) -> Tuple[Dict[int, List[Tuple[str, List[PackedTriple], int]]], Dict[str, str]]:
    """Construct and exhaustively verify 48 mode-isolated seeds (12 `(shape, mode)` slots x 4).

    Hard invariants enforced at build time:
      * `sm = (tidx << 1) | 0` (`MODE_Z`): EVERY seed has `exact_z_errs == 0` (exact Z in `{-3..+3}`),
        NEVER loading any non-Z `F_3` seed!
      * `sm = (tidx << 1) | 1` (`MODE_F3`): EVERY seed has `exact_f3_errs == 0` with strict `{-1,0,+1}`
        `vec3_is_unit`, NEVER loading any `|c| >= 2` coordinate!
      * `seed_idx == 3` is universally exact schoolbook for every `(tidx, mode)` (`aux_flags & 0x10`)!
    """
    s7 = strassen_2x2()
    w7 = winograd_2x2()
    assert verify_mm_tensor_exact(2, 2, 2, s7, 0) == 0
    assert verify_mm_tensor_exact(2, 2, 2, w7, 0) == 0

    lad23 = laderman_3x3()
    assert len(lad23) == 23 and verify_mm_tensor_exact(3, 3, 3, lad23, 0) == 0

    hk15_332 = hopcroft_kerr_3x3x2()
    assert len(hk15_332) == 15 and verify_mm_tensor_exact(3, 3, 2, hk15_332, 0) == 0

    strassen_49 = tensor_product_schemes(s7, 2, 2, 2, s7, 2, 2, 2)
    winograd_49 = tensor_product_schemes(w7, 2, 2, 2, w7, 2, 2, 2)
    hybrid_sw_49 = tensor_product_schemes(s7, 2, 2, 2, w7, 2, 2, 2)
    assert len(strassen_49) == 49 and verify_mm_tensor_exact(4, 4, 4, strassen_49, 0) == 0
    assert len(winograd_49) == 49 and verify_mm_tensor_exact(4, 4, 4, winograd_49, 0) == 0
    assert len(hybrid_sw_49) == 49 and verify_mm_tensor_exact(4, 4, 4, hybrid_sw_49, 0) == 0

    # Import & cross-verify Round-3.5 `<3,4,4>` rank-39 Exact-Z (`max|c|=2`) & Exact-F_3 champions!
    z39_t2, f3_39_t2, champ_sources = load_r35_t2_champions(z_r39_txt, f3_r39_txt)
    z39_t2_mod3 = reduce_packed_scheme_mod3(z39_t2, 3, 4, 4)
    assert len(z39_t2_mod3) == 39 and verify_mm_tensor_exact(3, 4, 4, z39_t2_mod3, mod_p=3) == 0

    seeds_by_sm: Dict[int, List[Tuple[str, List[PackedTriple], int]]] = {}

    def _set_both_modes(tidx: int, z_list: List[Tuple[str, List[PackedTriple], int]]) -> None:
        sm_z = (tidx << 1) | 0
        sm_f3 = (tidx << 1) | 1
        seeds_by_sm[sm_z] = [(nm, trs, fl & (~0x100)) for nm, trs, fl in z_list]
        seeds_by_sm[sm_f3] = [
            (nm, [canonicalize_packed_triple(t, mode=1) for t in trs], (fl | 0x100))
            for nm, trs, fl in z_list
        ]

    # tidx = 0: <3,3,3> (schoolbook 27, WR = 23)
    lad_cyc = cyclic_shift_scheme(lad23, 3, 3, 3)
    lad_perm = signed_perm_conjugate(
        lad23, 3, 3, 3,
        [2, 0, 1], [1, -1, 1],
        [1, 2, 0], [-1, 1, 1],
        [0, 2, 1], [1, 1, -1],
    )
    _set_both_modes(
        0,
        [
            ("laderman_23", lad23, 0x3),
            ("laderman_23_cyclic", lad_cyc, 0x3),
            ("laderman_23_signed_perm", lad_perm, 0x3),
            ("schoolbook_27", schoolbook_scheme(3, 3, 3), 0x7),
        ],
    )

    # tidx = 1: <3,3,4> (schoolbook 36, WR = 29)
    hk30_a = direct_sum_cols(hk15_332, 3, 3, 2, hk15_332, 2)
    hk30_b = signed_perm_conjugate(
        hk30_a, 3, 3, 4,
        [1, 2, 0], [1, -1, 1],
        [2, 0, 1], [1, 1, -1],
        [0, 2, 1, 3], [1, -1, 1, 1],
    )
    lad32 = direct_sum_cols(lad23, 3, 3, 3, schoolbook_scheme(3, 3, 1), 1)
    _set_both_modes(
        1,
        [
            ("hk15_block_30", hk30_a, 0x3),
            ("hk15_block_30_perm", hk30_b, 0x3),
            ("laderman23_plus_col_32", lad32, 0x3),
            ("schoolbook_36", schoolbook_scheme(3, 3, 4), 0x7),
        ],
    )

    # tidx = 2: <3,4,4> (schoolbook 48, WR = 38) — RE-SEEDED FROM ROUND-3.5 RANK-39 CHAMPIONS!
    z39_perm_a = signed_perm_conjugate(
        z39_t2, 3, 4, 4,
        [2, 0, 1], [1, -1, 1],
        [3, 1, 0, 2], [1, 1, -1, 1],
        [1, 3, 2, 0], [-1, 1, 1, 1],
        mode=0,
    )
    z39_perm_b = signed_perm_conjugate(
        z39_t2, 3, 4, 4,
        [1, 2, 0], [-1, 1, 1],
        [2, 3, 1, 0], [1, -1, 1, -1],
        [3, 0, 1, 2], [1, 1, -1, 1],
        mode=0,
    )
    f3_39_perm = signed_perm_conjugate(
        f3_39_t2, 3, 4, 4,
        [2, 0, 1], [1, -1, 1],
        [3, 1, 0, 2], [1, 1, -1, 1],
        [1, 3, 2, 0], [-1, 1, 1, 1],
        mode=1,
    )
    sb48 = schoolbook_scheme(3, 4, 4)
    # MODE_Z (sm = 4): STRICTLY exact-Z rank-39 + conjugates + schoolbook-48 (NEVER any non-Z F_3 seed!)
    seeds_by_sm[(2 << 1) | 0] = [
        ("r35z_t2_z_r39", z39_t2, 0x9),
        ("r35z_t2_z_r39_signed_perm_a", z39_perm_a, 0x9),
        ("r35z_t2_z_r39_signed_perm_b", z39_perm_b, 0x9),
        ("schoolbook_48", sb48, 0x7),
    ]
    # MODE_F3 (sm = 5): BOTH r35z_t2_f3_r39 AND r35z_t2_z_r39 reduced mod 3 + conjugate + schoolbook-48!
    seeds_by_sm[(2 << 1) | 1] = [
        ("r35z_t2_f3_r39", f3_39_t2, 0x10A),
        ("r35z_t2_z_r39_mod3", z39_t2_mod3, 0x10A),
        ("r35z_t2_f3_r39_signed_perm", f3_39_perm, 0x10A),
        ("schoolbook_48", [canonicalize_packed_triple(t, mode=1) for t in sb48], 0x107),
    ]

    # tidx = 3: <4,4,4> (schoolbook 64, WR = 49, Z <= 48 OPEN!)
    conj_hybrid_49 = signed_perm_conjugate(
        hybrid_sw_49, 4, 4, 4,
        [2, 0, 3, 1], [1, -1, 1, -1],
        [1, 3, 0, 2], [-1, 1, 1, 1],
        [3, 2, 0, 1], [1, 1, -1, 1],
    )
    _set_both_modes(
        3,
        [
            ("strassen_49", strassen_49, 0x3),
            ("winograd_49", winograd_49, 0x3),
            ("conjugated_hybrid_49", conj_hybrid_49, 0x3),
            ("schoolbook_64", schoolbook_scheme(4, 4, 4), 0x7),
        ],
    )

    # tidx = 4: <3,4,5> (schoolbook 60, WR = 47) — upgrade seed_idx=2 from r52 -> r51 using r39 + col!
    hk_233 = hopcroft_kerr_2x3x3()
    s21_234 = direct_sum_cols(hk_233, 2, 3, 3, schoolbook_scheme(2, 3, 1), 1)
    assert len(s21_234) == 21 and verify_mm_tensor_exact(2, 3, 4, s21_234, 0) == 0
    s21_342 = cyclic_shift_scheme(s21_234, 2, 3, 4)
    assert len(s21_342) == 21 and verify_mm_tensor_exact(3, 4, 2, s21_342, 0) == 0
    s30_343 = cyclic_shift_scheme(hk30_a, 3, 3, 4)
    assert len(s30_343) == 30 and verify_mm_tensor_exact(3, 4, 3, s30_343, 0) == 0
    s51_a = direct_sum_cols(s30_343, 3, 4, 3, s21_342, 2)
    s51_b = signed_perm_conjugate(
        s51_a, 3, 4, 5,
        [2, 0, 1], [1, -1, 1],
        [1, 3, 0, 2], [-1, 1, 1, 1],
        [4, 2, 0, 3, 1], [1, 1, -1, 1, -1],
    )
    sb_341 = schoolbook_scheme(3, 4, 1)
    s51_z_r39_col = direct_sum_cols(z39_t2, 3, 4, 4, sb_341, 1, mode=0)
    s51_f3_r39_col = direct_sum_cols(f3_39_t2, 3, 4, 4, sb_341, 1, mode=1)
    sb60 = schoolbook_scheme(3, 4, 5)
    seeds_by_sm[(4 << 1) | 0] = [
        ("block_hk30_plus_21_r51", s51_a, 0x3),
        ("block_hk30_plus_21_r51_perm", s51_b, 0x3),
        ("r35z_t2_z_r39_plus_col_r51", s51_z_r39_col, 0x9),
        ("schoolbook_60", sb60, 0x7),
    ]
    seeds_by_sm[(4 << 1) | 1] = [
        ("block_hk30_plus_21_r51", [canonicalize_packed_triple(t, mode=1) for t in s51_a], 0x103),
        ("block_hk30_plus_21_r51_perm", [canonicalize_packed_triple(t, mode=1) for t in s51_b], 0x103),
        ("r35z_t2_f3_r39_plus_col_r51", s51_f3_r39_col, 0x10A),
        ("schoolbook_60", [canonicalize_packed_triple(t, mode=1) for t in sb60], 0x107),
    ]

    # tidx = 5: <4,4,5> (schoolbook 80, WR = 60)
    s65_a = direct_sum_cols(strassen_49, 4, 4, 4, schoolbook_scheme(4, 4, 1), 1)
    s65_b = direct_sum_cols(winograd_49, 4, 4, 4, schoolbook_scheme(4, 4, 1), 1)
    s65_c = restrict_tensor_product_schemes(
        hk_233, 2, 3, 3, s7, 2, 2, 2,
        [0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 2, 3, 4],
    )
    _set_both_modes(
        5,
        [
            ("strassen49_plus_col_r65", s65_a, 0x3),
            ("winograd49_plus_col_r65", s65_b, 0x3),
            ("hk15_x_s7_restricted_r65", s65_c, 0x3),
            ("schoolbook_80", schoolbook_scheme(4, 4, 5), 0x7),
        ],
    )

    # Exhaustively verify ALL 48 mode-isolated seeds at build time!
    for tidx, n, m, p, sb_rk, _wr_z, bsrk, _pmax, _wt in SHAPE_SPECS:
        for mode in (0, 1):
            sm = (tidx << 1) | mode
            assert len(seeds_by_sm[sm]) == R3Z_SEEDS_PER_SHAPE
            min_rk = 999
            for sidx, (sname, trs, fl) in enumerate(seeds_by_sm[sm]):
                rk = len(trs)
                if rk < min_rk:
                    min_rk = rk
                assert 1 <= rk <= R3Z_MAX_RANK, f"sm={sm} sidx={sidx} rank {rk} > {R3Z_MAX_RANK}"
                if mode == 0:
                    # MODE_Z: MUST be 100% exact over Z (max|c| <= 3)!
                    errs_z = verify_mm_tensor_exact(n, m, p, trs, mod_p=0)
                    if errs_z != 0 or (fl & 0x1) == 0 or ((fl >> 8) & 1) != 0:
                        raise RuntimeError(f"MODE_Z SEED VERIFY FAILED tidx={tidx} ({sname}): z={errs_z} fl={hex(fl)}")
                else:
                    # MODE_F3: MUST be 100% exact over F_3 with strict {-1,0,+1} unit entries!
                    errs_f3 = verify_mm_tensor_exact(n, m, p, trs, mod_p=3)
                    if errs_f3 != 0 or (fl & 0x2) == 0 or ((fl >> 8) & 1) != 1:
                        raise RuntimeError(f"MODE_F3 SEED VERIFY FAILED tidx={tidx} ({sname}): f3={errs_f3} fl={hex(fl)}")
                    if _max_abs_packed(trs, n * m, m * p, n * p) > 1:
                        raise RuntimeError(f"MODE_F3 NON-UNIT COEFF in tidx={tidx} ({sname})")
            assert len(seeds_by_sm[sm][3][1]) == sb_rk, f"seed_idx=3 must be schoolbook for sm={sm}"
            assert min_rk == bsrk, f"best_seed_rank mismatch for sm={sm}: got {min_rk} != spec {bsrk}"

    return seeds_by_sm, champ_sources


def pack_const_bin(seeds_by_sm: Dict[int, List[Tuple[str, List[PackedTriple], int]]]) -> bytes:
    buf = bytearray()
    # 1. R3ZConstHeader (64 B): reserved[0] = R3Z_NUM_MODES (2)
    buf.extend(
        struct.pack(
            "<QIIIIQ4Q",
            R3Z_CONST_MAGIC,
            R3Z_CONST_VERSION,
            R3Z_NUM_SHAPES,
            R3Z_SEEDS_PER_SHAPE,
            R3Z_MAX_RANK,
            R3Z_CONST_TOTAL_BYTES,
            R3Z_NUM_MODES, 0, 0, 0,
        )
    )
    assert len(buf) == R3Z_HEADER_BYTES

    # 2. R3ZShapeSpec[6] (6 * 64 = 384 B)
    for tidx, n, m, p, sb_rk, wr_z, bsrk, pmax, wt in SHAPE_SPECS:
        sm_z = (tidx << 1) | 0
        srks = [len(seeds_by_sm[sm_z][s][1]) for s in range(R3Z_SEEDS_PER_SHAPE)]
        buf.extend(
            struct.pack(
                "<16I",
                tidx,
                n,
                m,
                p,
                n * m,
                m * p,
                n * p,
                sb_rk,
                wr_z,
                bsrk,
                pmax,
                wt,
                srks[0],
                srks[1],
                srks[2],
                srks[3],
            )
        )
    assert len(buf) == R3Z_HEADER_BYTES + (R3Z_NUM_SHAPES * R3Z_SHAPE_SPEC_BYTES)

    # 3. R3ZSeedScheme[48] indexed by `sm * 4 + sidx` where `sm = (tidx << 1) | mode` (48 * 2048 = 98304 B)
    for tidx, _n, _m, _p, _sb, _wr, _bsrk, _pmax, _wt in SHAPE_SPECS:
        for mode in range(R3Z_NUM_MODES):
            sm = (tidx << 1) | mode
            for sidx in range(R3Z_SEEDS_PER_SHAPE):
                _sname, trs, fl = seeds_by_sm[sm][sidx]
                rk = len(trs)
                sig_lo, sig_hi = scheme_signature(trs, mode=mode)
                buf.extend(struct.pack("<4I2Q", tidx, sidx, rk, fl, sig_lo, sig_hi))
                us = [0] * R3Z_MAX_RANK
                vs = [0] * R3Z_MAX_RANK
                ws = [0] * R3Z_MAX_RANK
                for l_idx, (u60, v60, w60) in enumerate(trs):
                    us[l_idx] = u60 & MASK64
                    vs[l_idx] = v60 & MASK64
                    ws[l_idx] = w60 & MASK64
                for arr in (us, vs, ws):
                    buf.extend(struct.pack("<84Q", *arr))

    assert len(buf) == R3Z_CONST_TOTAL_BYTES, f"Expected {R3Z_CONST_TOTAL_BYTES} B, got {len(buf)} B"
    return bytes(buf)


def parse_r3z_const(raw: bytes) -> Dict[str, Any]:
    """Parse & validate `r3_tensor_z_const.bin` (supports v3 mode-specific 48-seed AND legacy v2 24-seed)."""
    if len(raw) < R3Z_HEADER_BYTES:
        raise ValueError(f"Truncated const buffer: {len(raw)} B")
    magic, ver, n_sh, n_sd, max_rk, tot_b, r0, _r1, _r2, _r3 = struct.unpack_from("<QIIIIQ4Q", raw, 0)
    if magic == R3Z_CONST_MAGIC and ver == R3Z_CONST_VERSION:
        if len(raw) != R3Z_CONST_TOTAL_BYTES or tot_b != R3Z_CONST_TOTAL_BYTES or r0 != R3Z_NUM_MODES:
            raise ValueError(f"Bad v3 const size/modes: len={len(raw)} tot={tot_b} modes={r0}")
        is_v3 = True
    elif magic == R3Z_CONST_MAGIC_V2 and ver == R3Z_CONST_VERSION_V2:
        if len(raw) != R3Z_CONST_TOTAL_BYTES_V2 or tot_b != R3Z_CONST_TOTAL_BYTES_V2:
            raise ValueError(f"Bad v2 const size: len={len(raw)} tot={tot_b}")
        is_v3 = False
    else:
        raise ValueError(f"Bad const header magic/ver: {hex(magic)} v{ver}")

    if n_sh != R3Z_NUM_SHAPES or n_sd != R3Z_SEEDS_PER_SHAPE or max_rk != R3Z_MAX_RANK:
        raise ValueError("Const header dimensions mismatch")

    shapes: List[Dict[str, Any]] = []
    off = R3Z_HEADER_BYTES
    for _ in range(R3Z_NUM_SHAPES):
        vals = struct.unpack_from("<16I", raw, off)
        off += R3Z_SHAPE_SPEC_BYTES
        shapes.append(
            {
                "tidx": vals[0],
                "n": vals[1],
                "m": vals[2],
                "p": vals[3],
                "dim_a": vals[4],
                "dim_b": vals[5],
                "dim_c": vals[6],
                "schoolbook_rank": vals[7],
                "world_record_z": vals[8],
                "best_seed_rank": vals[9],
                "plus_max_rank": vals[10],
                "weight_slots": vals[11],
                "seed_ranks": [vals[12], vals[13], vals[14], vals[15]],
            }
        )

    seeds_by_sm: List[List[Dict[str, Any]]] = [[] for _ in range(R3Z_NUM_SM)]
    if is_v3:
        for tidx in range(R3Z_NUM_SHAPES):
            for mode in range(R3Z_NUM_MODES):
                sm = (tidx << 1) | mode
                for sidx in range(R3Z_SEEDS_PER_SHAPE):
                    st_tidx, st_sidx, rk, fl, sig_lo, sig_hi = struct.unpack_from("<4I2Q", raw, off)
                    if st_tidx != tidx or st_sidx != sidx:
                        raise ValueError(f"Seed header mismatch at (tidx={tidx},mode={mode},sidx={sidx})")
                    if mode == 0 and ((fl & 0x1) == 0 or ((fl >> 8) & 1) != 0):
                        raise ValueError(f"MODE_Z seed flag violation at ({tidx},{sidx}): fl={hex(fl)}")
                    if mode == 1 and ((fl & 0x2) == 0 or ((fl >> 8) & 1) != 1):
                        raise ValueError(f"MODE_F3 seed flag violation at ({tidx},{sidx}): fl={hex(fl)}")
                    arr_off = off + 32
                    us = struct.unpack_from("<84Q", raw, arr_off + 0 * 672)
                    vs = struct.unpack_from("<84Q", raw, arr_off + 1 * 672)
                    ws = struct.unpack_from("<84Q", raw, arr_off + 2 * 672)
                    off += R3Z_SEED_SCHEME_BYTES
                    triples = [(us[i], vs[i], ws[i]) for i in range(rk)]
                    seeds_by_sm[sm].append(
                        {
                            "tidx": tidx,
                            "mode": mode,
                            "seed_idx": sidx,
                            "seed_rank": rk,
                            "flags": fl,
                            "sig_lo": sig_lo,
                            "sig_hi": sig_hi,
                            "U": list(us),
                            "V": list(vs),
                            "W": list(ws),
                            "triples": triples,
                        }
                    )
        assert off == R3Z_CONST_TOTAL_BYTES
    else:
        for tidx in range(R3Z_NUM_SHAPES):
            for sidx in range(R3Z_SEEDS_PER_SHAPE):
                st_tidx, st_sidx, rk, fl, sig_lo, sig_hi = struct.unpack_from("<4I2Q", raw, off)
                if st_tidx != tidx or st_sidx != sidx:
                    raise ValueError(f"Legacy v2 seed header mismatch at ({tidx},{sidx})")
                arr_off = off + 32
                us = struct.unpack_from("<84Q", raw, arr_off + 0 * 672)
                vs = struct.unpack_from("<84Q", raw, arr_off + 1 * 672)
                ws = struct.unpack_from("<84Q", raw, arr_off + 2 * 672)
                off += R3Z_SEED_SCHEME_BYTES
                triples = [(us[i], vs[i], ws[i]) for i in range(rk)]
                entry = {
                    "tidx": tidx,
                    "mode": 0,
                    "seed_idx": sidx,
                    "seed_rank": rk,
                    "flags": fl,
                    "sig_lo": sig_lo,
                    "sig_hi": sig_hi,
                    "U": list(us),
                    "V": list(vs),
                    "W": list(ws),
                    "triples": triples,
                }
                seeds_by_sm[(tidx << 1) | 0].append(entry)
                seeds_by_sm[(tidx << 1) | 1].append(dict(entry, mode=1))
        assert off == R3Z_CONST_TOTAL_BYTES_V2

    # Backwards-compatible `seeds[tidx]` points to MODE_Z seeds; callers should prefer `seeds_by_sm[(tidx<<1)|mode]`
    seeds_compat = [seeds_by_sm[tidx << 1] for tidx in range(R3Z_NUM_SHAPES)]
    return {
        "version": ver,
        "num_modes": R3Z_NUM_MODES,
        "blake3": V3.blake3_hash(raw).hex(),
        "total_bytes": len(raw),
        "shapes": shapes,
        "seeds": seeds_compat,
        "seeds_by_sm": seeds_by_sm,
    }


def _self_test_b3_arithmetic() -> None:
    """Exhaustively test 3-bit two's-complement bit-sliced add/neg/scale over all 49 Z pairs & 9 F_3 pairs."""
    for a in range(-3, 4):
        a0, a1, a2 = vec_to_b3([a])
        na0, na1, na2 = vec3_neg(a0, a1, a2)
        assert b3_to_vec(na0, na1, na2, 1) == [-a], f"neg({a}) failed"
        assert vec3_is_unit(a0, a1, a2) == (-1 <= a <= 1), f"is_unit({a}) failed"
        for b in range(-3, 4):
            b0, b1, b2 = vec_to_b3([b])
            ok, r0, r1, r2 = vec3_add_z(a0, a1, a2, b0, b1, b2)
            s = a + b
            assert ok == (-3 <= s <= 3), f"add_z ok mismatch for {a}+{b}={s}"
            if ok:
                assert b3_to_vec(r0, r1, r2, 1) == [s], f"add_z val mismatch for {a}+{b}={s}"
            if -1 <= a <= 1 and -1 <= b <= 1:
                ok3, f0, f1, f2 = vec3_add_f3(a0, a1, a2, b0, b1, b2)
                assert ok3 and vec3_is_unit(f0, f1, f2)
                got3 = b3_to_vec(f0, f1, f2, 1)[0]
                assert (got3 - s) % 3 == 0, f"add_f3 mismatch for {a}+{b}: got {got3}"


def main(argv: Sequence[str]) -> int:
    ap = argparse.ArgumentParser(description="Build verified Round-4 mode-specific exact-Z/F3 const buffer for r3-tensor-z")
    ap.add_argument("--out-bin", type=str, default=str(DEFAULT_CONST_BIN))
    ap.add_argument("--out-json", type=str, default=str(DEFAULT_CONST_JSON))
    ap.add_argument("--r35-z-r39", type=str, default=str(DEFAULT_R35_Z_R39_TXT))
    ap.add_argument("--r35-f3-r39", type=str, default=str(DEFAULT_R35_F3_R39_TXT))
    args = ap.parse_args(list(argv))

    _self_test_b3_arithmetic()
    seeds_by_sm, champ_sources = build_all_verified_seeds(
        z_r39_txt=Path(args.r35_z_r39),
        f3_r39_txt=Path(args.r35_f3_r39),
    )
    raw = pack_const_bin(seeds_by_sm)
    b3_hex = V3.blake3_hash(raw).hex()

    out_bin = Path(args.out_bin)
    out_json = Path(args.out_json)
    out_bin.parent.mkdir(parents=True, exist_ok=True)
    out_json.parent.mkdir(parents=True, exist_ok=True)
    out_bin.write_bytes(raw)

    parsed = parse_r3z_const(out_bin.read_bytes())
    assert parsed["blake3"] == b3_hex

    summary_shapes: List[Dict[str, Any]] = []
    for tidx, n, m, p, sb_rk, wr_z, bsrk, pmax, wt in SHAPE_SPECS:
        mode_seeds: Dict[str, List[Dict[str, Any]]] = {}
        for mode, mname in ((0, "Z"), (1, "F3")):
            sm = (tidx << 1) | mode
            s_list: List[Dict[str, Any]] = []
            for sidx, (sname, trs, fl) in enumerate(seeds_by_sm[sm]):
                errs_z = verify_mm_tensor_exact(n, m, p, trs, mod_p=0)
                errs_f3 = verify_mm_tensor_exact(n, m, p, trs, mod_p=3)
                if mode == 0:
                    assert errs_z == 0
                else:
                    assert errs_f3 == 0
                sig_lo, sig_hi = scheme_signature(trs, mode=mode)
                s_list.append(
                    {
                        "seed_idx": sidx,
                        "name": sname,
                        "rank": len(trs),
                        "flags": fl,
                        "max_abs_coeff": _max_abs_packed(trs, n * m, m * p, n * p),
                        "exact_z_errs": errs_z,
                        "exact_f3_errs": errs_f3,
                        "sig_lo_hex": hex(sig_lo),
                        "sig_hi_hex": hex(sig_hi),
                    }
                )
            mode_seeds[mname] = s_list
        summary_shapes.append(
            {
                "tidx": tidx,
                "shape": f"<{n},{m},{p}>",
                "n": n,
                "m": m,
                "p": p,
                "dim_a": n * m,
                "dim_b": m * p,
                "dim_c": n * p,
                "schoolbook_rank": sb_rk,
                "world_record_z": wr_z,
                "best_seed_rank": bsrk,
                "plus_max_rank": pmax,
                "weight_slots": wt,
                "seeds_by_mode": mode_seeds,
            }
        )

    manifest = {
        "const_magic_hex": hex(R3Z_CONST_MAGIC),
        "version": R3Z_CONST_VERSION,
        "encoding": "b3_twos_complement_60bit_mode_isolated_z_pm3_and_f3",
        "out_bin": str(out_bin),
        "total_bytes": len(raw),
        "blake3": b3_hex,
        "num_shapes": R3Z_NUM_SHAPES,
        "num_modes": R3Z_NUM_MODES,
        "seeds_per_shape_mode": R3Z_SEEDS_PER_SHAPE,
        "total_seeds": R3Z_NUM_SM * R3Z_SEEDS_PER_SHAPE,
        "max_rank": R3Z_MAX_RANK,
        "champion_sources": champ_sources,
        "mode_z_zero_f3_leakage_verified": True,
        "mode_f3_strict_unit_verified": True,
        "all_48_seeds_verified": True,
        "shapes": summary_shapes,
    }
    out_json.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(manifest, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
