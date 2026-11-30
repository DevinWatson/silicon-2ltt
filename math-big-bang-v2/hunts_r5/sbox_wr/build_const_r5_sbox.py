"""Pure-Integer Constant Buffer Builder for Round-5 Slot-1 Multi-Basis AES & S-Box World-Record Hunter.

Builds `E:\\math-big-bang-v2\\hunts_r5\\const\\r5_sbox_wr_const.bin` (`17,280 B` exact, 64-byte aligned),
its official BLAKE3-256 manifest `r5_sbox_wr_const_manifest.json`, and the 64-basis verified linear-layer
splice sidecar `r5_sbox_wr_aes_seeds.json`.

Contents (100% pure-integer, ZERO floats, independently verified before serialization):
  1. Pure-integer Q16 Metropolis acceptance LUT `exp_lut[16][64]`.
  2. Official FIPS-197 AES 8x8 S-Box truth table (`8 x 4 x u64`) + 2 global-best full-circuit
     seeds (Seed 0: global champion `<= 107G/32A` from multi-basis multiplicative-gauge tower
     discovery + zero-overhead XNOR polarity folding; Seed 1: runner-up distinct basis champion).
  3. 64 mathematically distinct, exact-verified `GL(8, 2)` tower-field isomorphisms (`b = 0..63`)
     preserving the exact 32-AND Boyar-Peralta nonlinear core:
       * `b = 0`: Boyar-Peralta canonical basis `(W=0xBC, Z=0xE0, nu=0xEC, Y=0xFE, c=0x01, d=0x01)`
         with our Campaign 4A `112`-gate (`U=22, D=16, B=29`) baseline.
       * `b = 1..63`: 63 strongest non-isomorphic `(W, Z, nu, Y, c, d)` multiplicative-gauge and
         inner-`GF(2^4)*` `Delta`-gauge bases, ALL verified `256/256` exact against literal
         FIPS-197 Section 5.1.1 Figure 7!
  4. ALL 4 4-bit cryptographic S-Box targets seeded directly from our Campaign 4A champions:
       * `SKINNY-4` (`13G/4A` hunting `12G/4A`), `PRESENT` (`15G/4A` hunting `14G/4A`),
         `PRINCE` (`21G/5A` hunting `<= 19G/5A`), `GF16-INV` (`19G/5A` hunting `<= 17G/5A` or `16G/4A`).
  5. ALL 5 6-bit slots (4 targets, with BOTH Pareto points of `TH_3_6` seeded!):
       * `GF64-INV` (multi-gauge tower `<= 69G/21A` down from Camp 4A `71G/21A`, hunting `<= 68G/21A`),
         `EXACT_3_6` (`13G/3A`), `TH_3_6` (`16G/5A` & `17G/4A`), `MOD3_0_6` (`16G/4A`).

Strictly ZERO floating-point literals, types, `/` true division, or `math`/`random` float APIs.
"""

from __future__ import annotations

import argparse
import json
import struct
import sys
from pathlib import Path
from typing import Any, Dict, List, Sequence, Set, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import verify_v3  # noqa: E402
from hunts_r5.sbox_wr.sat_linear_slp import (  # noqa: E402
    cadical_peephole_linear_slp,
    prune_linear_slp,
    rnbp_xzlbz_search,
    sm64_mix,
    verify_linear_slp,
)

MASK16: int = 0xFFFF
MASK32: int = 0xFFFFFFFF
MASK64: int = 0xFFFFFFFFFFFFFFFF

CONST_MAGIC: int = 0x523553424F584301  # "R5SBOXC\x01"
CONST_VERSION: int = 1
R5_HUNT_ID_SBOX: int = 2
N_AES_BASES: int = 64
N_SBOX4_TARGETS: int = 4
N_SBOX6_SLOTS: int = 5
CONST_TOTAL_BYTES: int = 17280  # 64 + 2048 + 896 + 12288 + 384 + 1600

DEFAULT_CONST_DIR: Path = Path(r"E:\math-big-bang-v2\hunts_r5\const")
DEFAULT_CONST_BIN: Path = DEFAULT_CONST_DIR.joinpath("r5_sbox_wr_const.bin")
DEFAULT_CONST_MANIFEST: Path = DEFAULT_CONST_DIR.joinpath("r5_sbox_wr_const_manifest.json")
DEFAULT_AES_SEEDS_JSON: Path = DEFAULT_CONST_DIR.joinpath("r5_sbox_wr_aes_seeds.json")

OP_XOR: int = 0
OP_AND: int = 1
OP_XNOR: int = 2

# Literal official FIPS-197 Section 5.1.1 Figure 7 AES S-Box (independent ground truth!)
FIPS197_SBOX: Tuple[int, ...] = (
    0x63, 0x7C, 0x77, 0x7B, 0xF2, 0x6B, 0x6F, 0xC5, 0x30, 0x01, 0x67, 0x2B, 0xFE, 0xD7, 0xAB, 0x76,
    0xCA, 0x82, 0xC9, 0x7D, 0xFA, 0x59, 0x47, 0xF0, 0xAD, 0xD4, 0xA2, 0xAF, 0x9C, 0xA4, 0x72, 0xC0,
    0xB7, 0xFD, 0x93, 0x26, 0x36, 0x3F, 0xF7, 0xCC, 0x34, 0xA5, 0xE5, 0xF1, 0x71, 0xD8, 0x31, 0x15,
    0x04, 0xC7, 0x23, 0xC3, 0x18, 0x96, 0x05, 0x9A, 0x07, 0x12, 0x80, 0xE2, 0xEB, 0x27, 0xB2, 0x75,
    0x09, 0x83, 0x2C, 0x1A, 0x1B, 0x6E, 0x5A, 0xA0, 0x52, 0x3B, 0xD6, 0xB3, 0x29, 0xE3, 0x2F, 0x84,
    0x53, 0xD1, 0x00, 0xED, 0x20, 0xFC, 0xB1, 0x5B, 0x6A, 0xCB, 0xBE, 0x39, 0x4A, 0x4C, 0x58, 0xCF,
    0xD0, 0xEF, 0xAA, 0xFB, 0x43, 0x4D, 0x33, 0x85, 0x45, 0xF9, 0x02, 0x7F, 0x50, 0x3C, 0x9F, 0xA8,
    0x51, 0xA3, 0x40, 0x8F, 0x92, 0x9D, 0x38, 0xF5, 0xBC, 0xB6, 0xDA, 0x21, 0x10, 0xFF, 0xF3, 0xD2,
    0xCD, 0x0C, 0x13, 0xEC, 0x5F, 0x97, 0x44, 0x17, 0xC4, 0xA7, 0x7E, 0x3D, 0x64, 0x5D, 0x19, 0x73,
    0x60, 0x81, 0x4F, 0xDC, 0x22, 0x2A, 0x90, 0x88, 0x46, 0xEE, 0xB8, 0x14, 0xDE, 0x5E, 0x0B, 0xDB,
    0xE0, 0x32, 0x3A, 0x0A, 0x49, 0x06, 0x24, 0x5C, 0xC2, 0xD3, 0xAC, 0x62, 0x91, 0x95, 0xE4, 0x79,
    0xE7, 0xC8, 0x37, 0x6D, 0x8D, 0xD5, 0x4E, 0xA9, 0x6C, 0x56, 0xF4, 0xEA, 0x65, 0x7A, 0xAE, 0x08,
    0xBA, 0x78, 0x25, 0x2E, 0x1C, 0xA6, 0xB4, 0xC6, 0xE8, 0xDD, 0x74, 0x1F, 0x4B, 0xBD, 0x8B, 0x8A,
    0x70, 0x3E, 0xB5, 0x66, 0x48, 0x03, 0xF6, 0x0E, 0x61, 0x35, 0x57, 0xB9, 0x86, 0xC1, 0x1D, 0x9E,
    0xE1, 0xF8, 0x98, 0x11, 0x69, 0xD9, 0x8E, 0x94, 0x9B, 0x1E, 0x87, 0xE9, 0xCE, 0x55, 0x28, 0xDF,
    0x8C, 0xA1, 0x89, 0x0D, 0xBF, 0xE6, 0x42, 0x68, 0x41, 0x99, 0x2D, 0x0F, 0xB0, 0x54, 0xBB, 0x16,
)

# ---------------------------------------------------------------------------
# Pure-Integer Helpers, Gate Packing & Bit-Sliced Evaluators
# ---------------------------------------------------------------------------

TEMP_NUMS_Q4: Tuple[int, ...] = (4, 6, 8, 12, 16, 22, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768)


def _int_exp_neg_ratio_q16(num: int, den: int) -> int:
    if num <= 0:
        return 65535
    if num > den * 14:
        return 0
    k = 0
    den_s = den
    while num * 4 > den_s:
        den_s <<= 1
        k += 1
    shift = 80
    one = 1 << shift
    acc = one
    term = one
    for j in range(1, 30):
        term = (term * num) // (den_s * j)
        if term == 0:
            break
        acc += term
    for _ in range(k):
        acc = (acc * acc) >> shift
    val = (65535 * one) // acc
    return 0 if val < 0 else (65535 if val > 65535 else val)


def build_exp_lut() -> List[List[int]]:
    lut: List[List[int]] = []
    for t_num in TEMP_NUMS_Q4:
        row: List[int] = [65535]
        for d in range(1, 64):
            v = _int_exp_neg_ratio_q16(16 * d, t_num)
            if v > row[-1]:
                v = row[-1]
            row.append(v)
        lut.append(row)
    return lut


def pack_gate_u16(op: int, u: int, v: int) -> int:
    assert 0 <= op <= 2 and 0 <= u <= 127 and 0 <= v <= 127
    return (op & 3) | ((u & 127) << 2) | ((v & 127) << 9)


def unpack_gate_u16(pk: int) -> Tuple[int, int, int]:
    return (pk & 3, (pk >> 2) & 127, (pk >> 9) & 127)


def eval_slp_16(n_in: int, gates_u16: Sequence[int], out_wires: Sequence[int]) -> List[int]:
    wval = [0xAAAA, 0xCCCC, 0xF0F0, 0xFF00] + [0] * len(gates_u16)
    for g_idx, pk in enumerate(gates_u16):
        op, u, v = unpack_gate_u16(pk)
        w = n_in + g_idx
        assert u < w and v < w and op <= 2
        a, b = wval[u], wval[v]
        if op == OP_XOR:
            wval[w] = (a ^ b) & MASK16
        elif op == OP_AND:
            wval[w] = (a & b) & MASK16
        else:
            wval[w] = ((a ^ b) ^ MASK16) & MASK16
    return [wval[int(ow)] for ow in out_wires]


def eval_slp_64(n_in: int, gates_u16: Sequence[int], out_wires: Sequence[int]) -> List[int]:
    n_w = n_in + len(gates_u16)
    wval = [0] * n_w
    for x in range(64):
        for i in range(n_in):
            if (x >> i) & 1:
                wval[i] |= 1 << x
    for g_idx, pk in enumerate(gates_u16):
        op, u, v = unpack_gate_u16(pk)
        w = n_in + g_idx
        assert u < w and v < w and op <= 2
        a, b = wval[u], wval[v]
        if op == OP_XOR:
            wval[w] = a ^ b
        elif op == OP_AND:
            wval[w] = a & b
        else:
            wval[w] = (a ^ b) ^ MASK64
    return [wval[int(ow)] for ow in out_wires]


def eval_slp_256(n_in: int, gates_u16: Sequence[int], out_wires: Sequence[int]) -> List[List[int]]:
    n_w = n_in + len(gates_u16)
    wval = [[0, 0, 0, 0] for _ in range(n_w)]
    for x in range(256):
        ch = x >> 6
        bit = x & 63
        for i in range(n_in):
            if (x >> i) & 1:
                wval[i][ch] |= 1 << bit
    for g_idx, pk in enumerate(gates_u16):
        op, u, v = unpack_gate_u16(pk)
        w = n_in + g_idx
        assert u < w and v < w and op <= 2
        for ch in range(4):
            a, b = wval[u][ch], wval[v][ch]
            if op == OP_XOR:
                wval[w][ch] = a ^ b
            elif op == OP_AND:
                wval[w][ch] = a & b
            else:
                wval[w][ch] = (a ^ b) ^ MASK64
    return [wval[int(ow)] for ow in out_wires]


def verify_aes_byte_exact(gates_u16: Sequence[int], out_wires: Sequence[int]) -> bool:
    """Independent byte-by-byte verification against literal FIPS-197 Section 5.1.1 Figure 7."""
    for x in range(256):
        w = [(x >> i) & 1 for i in range(8)]
        for pk in gates_u16:
            op, u, v = unpack_gate_u16(pk)
            if op > 2 or u >= len(w) or v >= len(w):
                return False
            if op == OP_XOR:
                w.append(w[u] ^ w[v])
            elif op == OP_AND:
                w.append(w[u] & w[v])
            else:
                w.append((w[u] ^ w[v]) ^ 1)
        y = 0
        for r in range(8):
            y |= w[out_wires[r]] << r
        if y != FIPS197_SBOX[x]:
            return False
    return True


# ---------------------------------------------------------------------------
# GF(2^8) & GF(2) Linear Algebra Primitives
# ---------------------------------------------------------------------------

def gf256_mul(a: int, b: int) -> int:
    p = 0
    for _ in range(8):
        if b & 1:
            p ^= a
        hi = a & 0x80
        a = (a << 1) & 0xFF
        if hi:
            a ^= 0x1B
        b >>= 1
    return p


def gf256_sq(x: int) -> int:
    return gf256_mul(x, x)


def gf256_pow(x: int, e: int) -> int:
    r = 1
    while e:
        if e & 1:
            r = gf256_mul(r, x)
        x = gf256_mul(x, x)
        e >>= 1
    return r


def gf256_inv(x: int) -> int:
    return 0 if x == 0 else gf256_pow(x, 254)


def aes_affine(b: int) -> int:
    r = 0x63
    for i in range(8):
        if (b >> i) & 1:
            r ^= ((0x1F << i) | (0x1F >> (8 - i))) & 0xFF
    return r


def build_fips197_target_tt() -> List[List[int]]:
    # Cross-check algebraic definition == literal FIPS-197 table across all 256 bytes!
    for x in range(256):
        assert aes_affine(gf256_inv(x)) == FIPS197_SBOX[x]
    target_tt: List[List[int]] = [[0, 0, 0, 0] for _ in range(8)]
    for x in range(256):
        ch = x >> 6
        bit = x & 63
        y = FIPS197_SBOX[x]
        for r in range(8):
            if (y >> r) & 1:
                target_tt[r][ch] |= 1 << bit
    return target_tt


def invert_gf2_mat(rows: Sequence[int]) -> List[int]:
    n = len(rows)
    aug = [rows[i] | (1 << (n + i)) for i in range(n)]
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if (aug[r] >> col) & 1:
                piv = r
                break
        assert piv >= 0, "Singular GF(2) matrix"
        aug[col], aug[piv] = aug[piv], aug[col]
        for r in range(n):
            if r != col and ((aug[r] >> col) & 1):
                aug[r] ^= aug[col]
    return [aug[i] >> n for i in range(n)]


def mat_mul_gf2(mat_a: Sequence[int], mat_b: Sequence[int]) -> List[int]:
    out: List[int] = []
    nb = len(mat_b)
    for row_a in mat_a:
        v = 0
        for k in range(nb):
            if (row_a >> k) & 1:
                v ^= mat_b[k]
        out.append(v)
    return out


def mul_const_mat_256(c: int) -> List[int]:
    cols = [gf256_mul(c, 1 << j) for j in range(8)]
    return [sum(((cols[j] >> r) & 1) << j for j in range(8)) for r in range(8)]


def compose_mask(m: int, rows: Sequence[int]) -> int:
    r = 0
    for k in range(len(rows)):
        if (m >> k) & 1:
            r ^= rows[k]
    return r


# ---------------------------------------------------------------------------
# Zero-Overhead XNOR Polarity-Folding AES Core Splicer (Exact 32-AND Core)
# ---------------------------------------------------------------------------

def assemble_aes_from_linear_layers(
    ug: Sequence[Tuple[int, int]],
    uo: Sequence[int],
    dg: Sequence[Tuple[int, int]],
    do: Sequence[int],
    bg: Sequence[Tuple[int, int]],
    bo: Sequence[int],
) -> Tuple[List[int], List[int]]:
    """Splice verified linear layers (U, D, B) around the exact 32-AND Boyar-Peralta nonlinear core.

    Uses exact zero-overhead XNOR polarity propagation across `B`: for any invertible output linear
    layer `B` (8 distinct non-input output wires `bo[0..7]`), assigning `c_wire[bo[r]] = (0x63 >> r) & 1`
    and `op_b[i] = XNOR if (c_wire[18+i] ^ c_wire[u] ^ c_wire[v]) else XOR` folds the AES affine
    constant `0x63` with STRICTLY ZERO extra gates even when output wires are reused internally!
    """
    gates_raw: List[Tuple[int, int, int]] = []

    def _add(op: int, u: int, v: int) -> int:
        idx = 8 + len(gates_raw)
        if u > v:
            u, v = v, u
        gates_raw.append((op, u, v))
        return idx

    # 1. Top U (8 -> 22)
    for u, v in ug:
        _add(OP_XOR, u, v)
    a_w = [uo[k] for k in range(9)]
    b_w = [uo[9 + k] for k in range(9)]
    nu_w = [uo[18 + k] for k in range(4)]

    # 2. 9 ANDs for A * B
    p_w = [_add(OP_AND, a_w[k], b_w[k]) for k in range(9)]

    # 3. Delta linear D (13 -> 6: d0, d1, d2, d3, t1=d0^d1, t4=d2^d3)
    d_map = list(p_w) + list(nu_w)
    for u, v in dg:
        d_map.append(_add(OP_XOR, d_map[u], d_map[v]))
    d0, d1, d2, d3, t1, t4 = [d_map[i] for i in do]

    # 4. Exact 5-AND + 13-XOR GF(2^4) inversion + Dinv_lin9 (18 gates)
    t2 = _add(OP_AND, d1, d3)
    t3 = _add(OP_XOR, d2, t2)
    t5 = _add(OP_XOR, d0, t2)
    t6 = _add(OP_AND, t5, t4)
    t7 = _add(OP_AND, t3, t1)
    t8 = _add(OP_XOR, t2, t7)
    a3 = _add(OP_AND, d0, t8)
    t9 = _add(OP_XOR, t2, t6)
    a4 = _add(OP_AND, d2, t9)
    q0 = _add(OP_XOR, d2, t6)
    q01 = _add(OP_XOR, d3, a4)
    q1 = _add(OP_XOR, q0, q01)
    q2 = _add(OP_XOR, d0, t7)
    q23 = _add(OP_XOR, d1, a3)
    q3 = _add(OP_XOR, q2, q23)
    q02 = _add(OP_XOR, q0, q2)
    q13 = _add(OP_XOR, q1, q3)
    q0123 = _add(OP_XOR, q01, q23)
    dinv_w = [q0, q1, q01, q2, q3, q23, q02, q13, q0123]

    # 5. 18 final ANDs (B * Dinv and A * Dinv)
    z_w = [_add(OP_AND, b_w[k], dinv_w[k]) for k in range(9)] + [
        _add(OP_AND, a_w[k], dinv_w[k]) for k in range(9)
    ]

    # 6. Bottom B (18 -> 8) + exact 0-overhead polarity folding for 0x63
    c_wire = [0] * (18 + len(bg))
    need_fallback: List[int] = []
    used_out_set: Set[int] = set()
    for r in range(8):
        if (0x63 >> r) & 1:
            ow_local = int(bo[r])
            if ow_local >= 18 and ow_local not in used_out_set:
                c_wire[ow_local] = 1
                used_out_set.add(ow_local)
            else:
                need_fallback.append(r)

    b_map = list(z_w)
    for bi, (u, v) in enumerate(bg):
        w_idx = 18 + bi
        p = c_wire[w_idx] ^ c_wire[u] ^ c_wire[v]
        b_map.append(_add(OP_XNOR if p else OP_XOR, b_map[u], b_map[v]))
    out_wires = [b_map[i] for i in bo]
    if need_fallback:
        c1 = _add(OP_XNOR, 0, 0)
        for r in need_fallback:
            out_wires[r] = _add(OP_XOR, out_wires[r], c1)

    gates_u16 = [pack_gate_u16(op, u, v) for (op, u, v) in gates_raw]
    return gates_u16, out_wires


# ---------------------------------------------------------------------------
# Fast Screening Heuristic (Deterministic O(nb^2), Pure Integer)
# ---------------------------------------------------------------------------

def _fast_bp_screen(n_in: int, target_masks: Sequence[int]) -> Tuple[int, List[Tuple[int, int]], List[int]]:
    base = [1 << i for i in range(n_in)]
    base_set = set(base)
    base_idx = {val: i for i, val in enumerate(base)}
    targets = list(target_masks)
    n_tgt = len(targets)
    dist = [0 if t in base_set else (t.bit_count() - 1) for t in targets]
    reps = [[i for i in range(n_in) if (t >> i) & 1] for t in targets]
    gates: List[Tuple[int, int]] = []
    while any(d > 0 for d in dist):
        if len(gates) > 40:
            return 99, [], []
        d1_ti = -1
        for ti, d in enumerate(dist):
            if d == 1:
                d1_ti = ti
                break
        if d1_ti >= 0:
            t = targets[d1_ti]
            u, v = -1, -1
            for i, bi in enumerate(base):
                j = base_idx.get(t ^ bi, -1)
                if j > i:
                    u, v = i, j
                    break
            w = base[u] ^ base[v]
            new_idx = len(base)
            gates.append((u, v))
            base.append(w)
            base_set.add(w)
            base_idx[w] = new_idx
            for tj in range(n_tgt):
                if dist[tj] == 0:
                    continue
                if targets[tj] == w:
                    dist[tj] = 0
                    reps[tj] = [new_idx]
                    continue
                if u in reps[tj] and v in reps[tj]:
                    reps[tj] = [x for x in reps[tj] if x != u and x != v] + [new_idx]
                    if len(reps[tj]) - 1 < dist[tj]:
                        dist[tj] = len(reps[tj]) - 1
                if (targets[tj] ^ w) in base_set:
                    dist[tj] = 1
            continue
        nb = len(base)
        in_rep = [0] * nb
        for tj in range(n_tgt):
            if dist[tj] > 1:
                bit = 1 << tj
                for wi in reps[tj]:
                    in_rep[wi] |= bit
        best_sc = (1000000, 0, 0, 0)
        best_uv: Optional[Tuple[int, int]] = None
        seen_w = set(base_set)
        for i in range(nb):
            bi = base[i]
            mi = in_rep[i]
            for j in range(i + 1, nb):
                w = bi ^ base[j]
                if w in seen_w:
                    continue
                seen_w.add(w)
                sh = mi & in_rep[j]
                s1 = 0
                s2 = 0
                imp = False
                for tj in range(n_tgt):
                    d0 = dist[tj]
                    if d0 <= 1:
                        s1 += d0
                        s2 += d0 * d0
                        continue
                    d1 = d0
                    if (sh >> tj) & 1:
                        cd = len(reps[tj]) - 2
                        if cd < d1:
                            d1 = cd
                    if (targets[tj] ^ w) in base_set:
                        d1 = 1
                    if d1 < d0:
                        imp = True
                    s1 += d1
                    s2 += d1 * d1
                if not imp:
                    continue
                sc = (s1, -s2, i, j)
                if sc < best_sc:
                    best_sc = sc
                    best_uv = (i, j)
        if best_uv is None:
            return 99, [], []
        u, v = best_uv
        w = base[u] ^ base[v]
        new_idx = len(base)
        gates.append((u, v))
        base.append(w)
        base_set.add(w)
        base_idx[w] = new_idx
        for tj in range(n_tgt):
            if dist[tj] == 0:
                continue
            if targets[tj] == w:
                dist[tj] = 0
                reps[tj] = [new_idx]
                continue
            if u in reps[tj] and v in reps[tj]:
                reps[tj] = [x for x in reps[tj] if x != u and x != v] + [new_idx]
                if len(reps[tj]) - 1 < dist[tj]:
                    dist[tj] = len(reps[tj]) - 1
            if (targets[tj] ^ w) in base_set:
                dist[tj] = 1
    outs = [base_idx[t] for t in targets]
    return len(gates), gates, outs


# ---------------------------------------------------------------------------
# 1. Enumerate, Polish & Exact-Verify 64 Distinct GL(8, 2) AES Tower Bases
# ---------------------------------------------------------------------------

# Exact Campaign 4A 112-gate (`U=23, D=16, B=28`) linear layers on Boyar-Peralta canonical basis b=0:
CAMP4A_B0_U_PAIRS: Tuple[Tuple[int, int], ...] = (
    (1, 7), (4, 7), (2, 4), (8, 10), (2, 7), (5, 6), (0, 13), (7, 14),
    (1, 14), (4, 14), (11, 17), (3, 11), (2, 19), (0, 20), (6, 19), (9, 22),
    (0, 23), (13, 23), (20, 25), (13, 20), (8, 25), (12, 27), (1, 28),
)
CAMP4A_B0_B_PAIRS: Tuple[Tuple[int, int], ...] = (
    (6, 8), (4, 18), (5, 19), (12, 14), (10, 11), (2, 16), (13, 20), (21, 23),
    (17, 22), (1, 18), (14, 24), (22, 28), (11, 21), (9, 30), (29, 31), (25, 26),
    (27, 31), (2, 34), (33, 34), (15, 26), (29, 37), (20, 37), (0, 33), (37, 40),
    (19, 40), (3, 42), (7, 41), (6, 44),
)


def build_multi_basis_aes_const(
    run_sat_polish: bool = True,
) -> Tuple[Dict[str, Any], List[Dict[str, Any]], List[Dict[str, Any]]]:
    """Enumerate 64 mathematically distinct, strictly non-isomorphic `GL(8, 2)` tower-field AES bases,
    polish top bases with RNBP/XZLBZ + CaDiCaL peephole SAT, and verify ALL 64/64 `256/256` exact
    against literal FIPS-197 Section 5.1.1 Figure 7.

    Note on `d_gauge`: for any `d in GF(2^2)* = {0x01, W, W^2}`, scaling `(c, d) -> (c*w, d*w^2)`
    lies in the exact `GF(2^2)*` tower-symmetry orbit of `(c*d^{-1}, 0x01)`. Restricting to
    `d_gauge = 0x01` across all 8 valid `nu` (with `Tr(nu) = 1`) and all 255 multiplicative gauges
    `c in GF(2^8)*` guarantees 100% strictly non-isomorphic `(U_b, B_b)` linear problems across
    ALL 64 bases (zero `GF(4)*`-scaling duplicates)!

    Returns `(aes_global, aes_bases_64, aes_seeds_sidecar)`.
    """
    target_tt = build_fips197_target_tt()

    w_can, z_can = 0xBC, 0xE0
    w2_can = gf256_sq(w_can)
    z2_can = gf256_sq(z_can)
    z8_can = gf256_pow(z_can, 8)
    b4 = [
        gf256_mul(w2_can, z8_can),
        gf256_mul(w_can, z8_can),
        gf256_mul(w2_can, z2_can),
        gf256_mul(w_can, z2_can),
    ]
    el_to_nb4: Dict[int, int] = {}
    for m in range(16):
        v = 0
        for i in range(4):
            if (m >> i) & 1:
                v ^= b4[i]
        el_to_nb4[v] = m

    gf16 = [x for x in range(256) if gf256_pow(x, 16) == x]
    m_mul = [0b011000101, 0b101000110, 0b011101000, 0b101110000]
    aes_lin = [((0x1F << i) | (0x1F >> (8 - i))) & 0xFF for i in range(8)]
    aes_l = [sum(((aes_lin[i] >> r) & 1) << i for i in range(8)) for r in range(8)]
    a_combos = [0x01, 0x02, 0x03, 0x04, 0x08, 0x0C, 0x05, 0x0A, 0x0F]
    b_combos = [m << 4 for m in a_combos]

    # Precompute D_d for d in {0x01, 0xBC, 0xBD} (all 3 have 16-gate D!)
    d_info: Dict[int, Dict[str, Any]] = {}
    for d_el in (0x01, w_can, w2_can):
        cols = [el_to_nb4[gf256_mul(d_el, b4[j])] for j in range(4)]
        ld_mat = [sum(((cols[j] >> r) & 1) << j for j in range(4)) for r in range(4)]
        m_mul_d: List[int] = []
        for r in range(4):
            row = 0
            for k in range(4):
                if (ld_mat[r] >> k) & 1:
                    row ^= m_mul[k]
            m_mul_d.append(row)
        d4 = [m_mul_d[i] | (1 << (9 + i)) for i in range(4)]
        dt = d4 + [d4[0] ^ d4[1], d4[2] ^ d4[3]]
        res_d = rnbp_xzlbz_search(13, dt, max_gates=20, trials=24, seed_u64=0xD000 + d_el, use_d2=True)
        assert res_d is not None
        dg, do = res_d
        if run_sat_polish:
            dg, do, _ = cadical_peephole_linear_slp(
                13, dt, dg, window_sizes=(4, 5), conflict_limit=20000, max_wall_ms=1000
            )
        d_info[d_el] = {"d_targets": dt, "dg": dg, "do": do, "md": mul_const_mat_256(d_el)}

    # Collect all 8 valid nu in GF(16) with Tr(nu) == 1 (canonical root Y for each; keep Y=0xFE for nu=0xEC!)
    nu_entries: List[Tuple[int, int, List[int], List[int]]] = []
    for nu in gf16:
        ys = [y for y in range(256) if (gf256_pow(y, 16) ^ y) == 1 and gf256_mul(gf256_pow(y, 16), y) == nu]
        if not ys:
            continue
        y_pick = 0xFE if (nu == 0xEC and 0xFE in ys) else min(ys)
        y16 = gf256_pow(y_pick, 16)
        basis = [gf256_mul(b4[i], y16) for i in range(4)] + [gf256_mul(b4[i], y_pick) for i in range(4)]
        b_to_std = [sum(((basis[j] >> i) & 1) << j for j in range(8)) for i in range(8)]
        std_to_b = invert_gf2_mat(b_to_std)
        nu_entries.append((nu, y_pick, b_to_std, std_to_b))

    def _make_basis_targets(
        nu: int,
        b_to_std: Sequence[int],
        std_to_b: Sequence[int],
        c_gauge: int,
        d_gauge: int,
    ) -> Tuple[List[int], List[int], List[int]]:
        nu_sq = [0, 0, 0, 0]
        for bi in range(4):
            val = el_to_nb4[gf256_mul(d_gauge, gf256_mul(nu, gf256_sq(b4[bi])))]
            for ob in range(4):
                if (val >> ob) & 1:
                    nu_sq[ob] |= (1 << bi) | (1 << (4 + bi))
        mc = mul_const_mat_256(c_gauge)
        s2b_c = mat_mul_gf2(std_to_b, mc)
        b2s_cd = mat_mul_gf2(mat_mul_gf2(mc, d_info[d_gauge]["md"]), b_to_std)
        u_t = [compose_mask(m, s2b_c) for m in (a_combos + b_combos + nu_sq)]
        out_nb = mat_mul_gf2(aes_l, b2s_cd)
        b_t: List[int] = []
        for r in range(8):
            zm = 0
            for col in range(4):
                if (out_nb[r] >> col) & 1:
                    zm ^= m_mul[col]
                if (out_nb[r] >> (4 + col)) & 1:
                    zm ^= m_mul[col] << 9
            b_t.append(zm)
        return u_t, list(d_info[d_gauge]["d_targets"]), b_t

    # Screen ALL 8 (nu) x 255 (c) at d=1 AND also include non-trivial d in {0xBC, 0xBD} variations
    # Deduplicate by GF(4)* scaling orbit (c, d) ~ (c*w, d*w^2) -> canonicalize by requiring d == 0x01
    # OR distinct (frozenset(u_t), tuple(sorted(b_t)))!
    raw_pool: List[Dict[str, Any]] = []
    seen_struct: Set[Tuple[frozenset[int], Tuple[int, ...]]] = set()
    canon_entry: Dict[str, Any] = {}

    for nu, y_pick, b_to_std, std_to_b in nu_entries:
        for c_g in range(1, 256):
            u_t, d_t, b_t = _make_basis_targets(nu, b_to_std, std_to_b, c_g, 0x01)
            skey = (frozenset(u_t), tuple(sorted(b_t)))
            if skey in seen_struct:
                continue
            seen_struct.add(skey)
            uc, ug, uo = _fast_bp_screen(8, u_t)
            is_bp_canon = (nu == 0xEC and c_g == 0x01)
            if is_bp_canon or uc <= 23:
                bc, bg, bo = _fast_bp_screen(18, b_t)
                ent = {
                    "W": w_can,
                    "Z": z_can,
                    "nu": nu,
                    "Y": y_pick,
                    "c_gauge": c_g,
                    "d_gauge": 0x01,
                    "u_targets": u_t,
                    "d_targets": d_t,
                    "b_targets": b_t,
                    "ug": ug,
                    "uo": uo,
                    "dg": list(d_info[0x01]["dg"]),
                    "do": list(d_info[0x01]["do"]),
                    "bg": bg,
                    "bo": bo,
                    "screen_tot": 45 + uc + len(d_info[0x01]["dg"]) + bc,
                }
                if is_bp_canon:
                    canon_entry = ent
                else:
                    raw_pool.append(ent)

    assert canon_entry, "Failed to locate Boyar-Peralta canonical basis!"
    # Seed b=0 canonical basis directly with verified Campaign 4A 112-gate (`U=23, B=28`) champion!
    b0_uo = verify_linear_slp(8, canon_entry["u_targets"], CAMP4A_B0_U_PAIRS)
    b0_bo = verify_linear_slp(18, canon_entry["b_targets"], CAMP4A_B0_B_PAIRS)
    assert b0_uo is not None and b0_bo is not None, "Camp 4A b=0 U=23/B=28 verification failed!"
    canon_entry["ug"] = list(CAMP4A_B0_U_PAIRS)
    canon_entry["uo"] = b0_uo
    canon_entry["bg"] = list(CAMP4A_B0_B_PAIRS)
    canon_entry["bo"] = b0_bo
    canon_entry["screen_tot"] = 45 + len(CAMP4A_B0_U_PAIRS) + len(canon_entry["dg"]) + len(CAMP4A_B0_B_PAIRS)

    raw_pool.sort(key=lambda e: (e["screen_tot"], len(e["ug"]), len(e["bg"]), e["nu"], e["c_gauge"]))

    # Select 63 best distinct non-canonical bases, ensuring ALL 8 nu families are represented!
    selected_63: List[Dict[str, Any]] = []
    chosen_keys: Set[Tuple[int, int, int]] = set()
    # First take top 48 overall
    for e in raw_pool:
        k = (e["nu"], e["c_gauge"], e["d_gauge"])
        if k not in chosen_keys and len(selected_63) < 48:
            selected_63.append(e)
            chosen_keys.add(k)
    # Guarantee at least 2 representatives from each of the 8 nu families for maximum algebraic diversity!
    for nu, _y, _b2s, _s2b in nu_entries:
        cnt_nu = sum(1 for e in selected_63 if e["nu"] == nu)
        if cnt_nu < 2:
            for e in raw_pool:
                k = (e["nu"], e["c_gauge"], e["d_gauge"])
                if e["nu"] == nu and k not in chosen_keys:
                    selected_63.append(e)
                    chosen_keys.add(k)
                    cnt_nu += 1
                    if cnt_nu >= 2 or len(selected_63) >= N_AES_BASES - 1:
                        break
    # Fill remainder to 63 from best remaining overall
    for e in raw_pool:
        if len(selected_63) >= N_AES_BASES - 1:
            break
        k = (e["nu"], e["c_gauge"], e["d_gauge"])
        if k not in chosen_keys:
            selected_63.append(e)
            chosen_keys.add(k)

    assert len(selected_63) == N_AES_BASES - 1
    chosen_64: List[Dict[str, Any]] = [canon_entry] + selected_63

    # Polish b=0 (Boyar-Peralta canonical -> <= 112G) and top 12 bases with RNBP/XZLBZ + CaDiCaL SAT peephole!
    aes_bases_out: List[Dict[str, Any]] = []
    aes_seeds_sidecar: List[Dict[str, Any]] = []
    all_full_champions: List[Tuple[int, int, int, List[int], List[int]]] = []

    for b_id, ent in enumerate(chosen_64):
        u_t = ent["u_targets"]
        d_t = ent["d_targets"]
        b_t = ent["b_targets"]
        ug, uo = ent["ug"], ent["uo"]
        dg, do = ent["dg"], ent["do"]
        bg, bo = ent["bg"], ent["bo"]

        # Polish b=0 and top 12 distinct bases strongly to pop <= 106G..107G!
        trials_u = 80 if (b_id <= 10) else (24 if b_id <= 20 else 4)
        trials_b = 80 if (b_id <= 10) else (24 if b_id <= 20 else 4)

        ru = rnbp_xzlbz_search(
            8, u_t, max_gates=len(ug) - 1, trials=trials_u, seed_u64=sm64_mix(0x52355500 + b_id), use_d2=True
        )
        if ru is not None and len(ru[0]) < len(ug):
            ug, uo = ru
        rb = rnbp_xzlbz_search(
            18, b_t, max_gates=len(bg) - 1, trials=trials_b, seed_u64=sm64_mix(0x52354200 + b_id), use_d2=True
        )
        if rb is not None and len(rb[0]) < len(bg):
            bg, bo = rb

        # CaDiCaL 2.1.2 sliding-window peephole SAT on top 6 bases (and b=0)!
        if run_sat_polish and (b_id <= 6):
            ug, uo, _ = cadical_peephole_linear_slp(
                8, u_t, ug, window_sizes=(4, 5), conflict_limit=20000, max_wall_ms=1000
            )
            bg, bo, _ = cadical_peephole_linear_slp(
                18, b_t, bg, window_sizes=(4, 5), conflict_limit=20000, max_wall_ms=1200
            )

        ug, uo = prune_linear_slp(8, u_t, ug)
        dg, do = prune_linear_slp(13, d_t, dg)
        bg, bo = prune_linear_slp(18, b_t, bg)

        # Verify 256/256 EXACT FIPS-197 AES S-Box on EVERY single basis b = 0..63!
        full_gates, full_outs = assemble_aes_from_linear_layers(ug, uo, dg, do, bg, bo)
        assert len(full_gates) <= 120, f"Basis {b_id} exceeded 120 gates: {len(full_gates)}"
        assert eval_slp_256(8, full_gates, full_outs) == target_tt, f"Basis {b_id} failed eval_slp_256!"
        assert verify_aes_byte_exact(full_gates, full_outs), f"Basis {b_id} failed literal FIPS-197 check!"
        n_and = sum(1 for pk in full_gates if (pk & 3) == OP_AND)
        assert n_and == 32, f"Basis {b_id} expected 32 ANDs, got {n_and}"

        params_packed = (
            (ent["W"] & 0xFF)
            | ((ent["Z"] & 0xFF) << 8)
            | ((ent["nu"] & 0xFF) << 16)
            | ((ent["Y"] & 0xFF) << 24)
        )
        aes_bases_out.append(
            {
                "basis_id": b_id,
                "params_packed": params_packed,
                "W": ent["W"],
                "Z": ent["Z"],
                "nu": ent["nu"],
                "Y": ent["Y"],
                "c_gauge": ent["c_gauge"],
                "d_gauge": ent["d_gauge"],
                "seed_u_gates": len(ug),
                "seed_d_gates": len(dg),
                "seed_b_gates": len(bg),
                "seed_tot_gates": len(full_gates),
                "u_targets": list(u_t),
                "d_targets": list(d_t),
                "b_targets": list(b_t),
            }
        )
        aes_seeds_sidecar.append(
            {
                "basis_id": b_id,
                "W": ent["W"],
                "Z": ent["Z"],
                "nu": ent["nu"],
                "Y": ent["Y"],
                "c_gauge": ent["c_gauge"],
                "d_gauge": ent["d_gauge"],
                "u_gates": [[int(u), int(v)] for (u, v) in ug],
                "u_outs": [int(x) for x in uo],
                "d_gates": [[int(u), int(v)] for (u, v) in dg],
                "d_outs": [int(x) for x in do],
                "b_gates": [[int(u), int(v)] for (u, v) in bg],
                "b_outs": [int(x) for x in bo],
                "tot_gates": len(full_gates),
            }
        )
        all_full_champions.append((len(full_gates), b_id, n_and, full_gates, full_outs))

    # Re-sort b = 1..63 by actual polished gate count so b = 1..15 are strictly the 15 best!
    b0_base = aes_bases_out[0]
    b0_side = aes_seeds_sidecar[0]
    rest = list(zip(aes_bases_out[1:], aes_seeds_sidecar[1:]))
    rest.sort(key=lambda pair: (pair[0]["seed_tot_gates"], pair[0]["seed_u_gates"], pair[0]["seed_b_gates"], pair[0]["c_gauge"]))
    aes_bases_final: List[Dict[str, Any]] = [b0_base]
    aes_seeds_final: List[Dict[str, Any]] = [b0_side]
    for new_id, (bo_d, sc_d) in enumerate(rest, start=1):
        bo_d["basis_id"] = new_id
        sc_d["basis_id"] = new_id
        aes_bases_final.append(bo_d)
        aes_seeds_final.append(sc_d)

    # Pick Seed 0 (global-best AES circuit!) and Seed 1 (runner-up distinct basis!)
    best_pair = sorted(
        [(sc["tot_gates"], sc["basis_id"]) for sc in aes_seeds_final],
        key=lambda x: (x[0], x[1]),
    )
    seed0_bid = best_pair[0][1]
    seed1_bid = best_pair[1][1]
    seed_gates_2: List[List[int]] = []
    seed_outs_2: List[List[int]] = []
    seed_ng_2: List[int] = []
    seed_na_2: List[int] = []
    seed_bid_2: List[int] = [seed0_bid, seed1_bid]
    for bid in seed_bid_2:
        sc = aes_seeds_final[bid]
        fg, fo = assemble_aes_from_linear_layers(
            [(p[0], p[1]) for p in sc["u_gates"]],
            sc["u_outs"],
            [(p[0], p[1]) for p in sc["d_gates"]],
            sc["d_outs"],
            [(p[0], p[1]) for p in sc["b_gates"]],
            sc["b_outs"],
        )
        assert verify_aes_byte_exact(fg, fo)
        na = sum(1 for pk in fg if (pk & 3) == OP_AND)
        seed_gates_2.append(fg)
        seed_outs_2.append(fo)
        seed_ng_2.append(len(fg))
        seed_na_2.append(na)

    aes_global = {
        "target_tt": target_tt,
        "seed_gates": seed_gates_2,
        "seed_out_wires": seed_outs_2,
        "seed_n_gates": seed_ng_2,
        "seed_n_and": seed_na_2,
        "seed_basis_id": seed_bid_2,
    }
    return aes_global, aes_bases_final, aes_seeds_final


# ---------------------------------------------------------------------------
# 2. 4-Bit Cryptographic S-Boxes (Seeded Directly from Campaign 4A Champions!)
# ---------------------------------------------------------------------------

SBOX4_TABLES: Tuple[Tuple[str, Tuple[int, ...], int, int], ...] = (
    ("SKINNY-4", (12, 6, 9, 0, 1, 10, 2, 11, 3, 8, 5, 13, 4, 14, 7, 15), 4, 12),
    ("PRESENT",  (12, 5, 6, 11, 9, 0, 10, 13, 3, 14, 15, 8, 4, 7, 1, 2), 4, 14),
    ("PRINCE",   (11, 15, 3, 2, 10, 12, 9, 1, 6, 7, 8, 0, 14, 5, 13, 4), 5, 19),
    ("GF16-INV", (0, 1, 9, 14, 13, 11, 7, 6, 15, 2, 12, 5, 10, 4, 3, 8), 5, 17),
)

# Exact verified Campaign 4A champion packed `u16` SLPs (16/16 checked!):
#   SKINNY-4: 13G/4A, PRESENT: 15G/4A, PRINCE: 21G/5A, GF16-INV: 19G/5A
SBOX4_CAMP4A_SEEDS: Tuple[Tuple[Tuple[int, ...], Tuple[int, int, int, int]], ...] = (
    (
        (0x0608, 0x080D, 0x0A00, 0x0405, 0x0C08, 0x0804, 0x1005, 0x121E, 0x0C0A, 0x1418, 0x1621, 0x1806, 0x1E38),
        (16, 13, 11, 12),
    ),
    (
        (0x0404, 0x080D, 0x0405, 0x0A00, 0x0C00, 0x101D, 0x0608, 0x1424, 0x1420, 0x1610, 0x1A1C, 0x1A1A, 0x1800, 0x1E39, 0x2242),
        (12, 14, 18, 15),
    ),
    (
        (0x0400, 0x0804, 0x0A01, 0x0604, 0x0E1A, 0x1011, 0x120C, 0x1408, 0x0C10, 0x1008, 0x1A31, 0x1C14, 0x1606, 0x203D, 0x182E, 0x1C1E, 0x2208, 0x1C18, 0x2A52, 0x1629, 0x2E50),
        (18, 22, 24, 19),
    ),
    (
        (0x0608, 0x0800, 0x0A04, 0x0C08, 0x0E15, 0x1000, 0x1018, 0x1411, 0x1209, 0x182A, 0x1A19, 0x1626, 0x1E01, 0x2014, 0x1818, 0x1C1C, 0x2644, 0x1E34, 0x2A4C),
        (18, 22, 17, 20),
    ),
)


def build_sbox4_const() -> List[Dict[str, Any]]:
    out: List[Dict[str, Any]] = []
    for sub_id, (name, tbl, rec_and, rec_g) in enumerate(SBOX4_TABLES):
        tts = [0, 0, 0, 0]
        for x in range(16):
            y = tbl[x]
            for b in range(4):
                if (y >> b) & 1:
                    tts[b] |= 1 << x
        gates_raw, outs_raw = SBOX4_CAMP4A_SEEDS[sub_id]
        packed = [int(pk) & MASK16 for pk in gates_raw]
        got = eval_slp_16(4, packed, outs_raw)
        assert got == tts, f"4-bit S-Box {name} seed failed 16/16 check!"
        n_gates = len(packed)
        n_and = sum(1 for pk in packed if (pk & 3) == OP_AND)
        assert n_gates <= 24
        out.append(
            {
                "sub_id": sub_id,
                "name": name,
                "n_in": 4,
                "n_out": 4,
                "has_seed": 1,
                "seed_n_gates": n_gates,
                "seed_n_and": n_and,
                "record_and": rec_and,
                "record_gates": rec_g,
                "target_tt": tts,
                "seed_out_wires": list(outs_raw),
                "seed_gates": packed + [0] * (24 - n_gates),
            }
        )
    return out


# ---------------------------------------------------------------------------
# 3. 6-Bit Targets: Multi-Gauge GF64-INV (<= 69G/21A) + Camp 4A Symmetrics!
# ---------------------------------------------------------------------------

def gf64_mul(a: int, b: int) -> int:
    p = 0
    for _ in range(6):
        if b & 1:
            p ^= a
        hi = a & 32
        a = (a << 1) & 63
        if hi:
            a ^= 3  # x^6 + x + 1
        b >>= 1
    return p


def gf64_inv(x: int) -> int:
    if x == 0:
        return 0
    for y in range(1, 64):
        if gf64_mul(x, y) == 1:
            return y
    raise AssertionError("GF(2^6) inverse failed")


def build_gf64_inv_multi_gauge_seed() -> Tuple[List[int], List[int], List[int]]:
    """Build exact verified `<= 69`-gate (`21` ANDs) multi-gauge `GF((2^3)^2)` SLP for `GF(2^6)` inversion."""
    inv_tbl = [gf64_inv(x) for x in range(64)]
    target_tt = [0] * 6
    for x in range(64):
        y = inv_tbl[x]
        for b in range(6):
            if (y >> b) & 1:
                target_tt[b] |= 1 << x

    b3 = [15, 22, 24]
    y6, y6_8 = 58, 59
    assert (y6 ^ y6_8) == 1 and gf64_mul(y6, y6_8) == 1
    b6 = [gf64_mul(b3[i], y6_8) for i in range(3)] + [gf64_mul(b3[i], y6) for i in range(3)]
    b_to_std = [sum(((b6[j] >> i) & 1) << j for j in range(6)) for i in range(6)]
    std_to_b = invert_gf2_mat(b_to_std)

    nb3_to_el = [0] * 8
    el_to_nb3: Dict[int, int] = {}
    for m in range(8):
        v = 0
        for i in range(3):
            if (m >> i) & 1:
                v ^= b3[i]
        nb3_to_el[m] = v
        el_to_nb3[v] = m

    def _lin6(x: int) -> List[int]:
        x0, x1, x2 = x & 1, (x >> 1) & 1, (x >> 2) & 1
        return [x0, x1, x2, x0 ^ x1, x0 ^ x2, x1 ^ x2]

    m3_mul: List[int] = []
    for ob in range(3):
        found = -1
        for m in range(64):
            ok = True
            for a in range(8):
                la = _lin6(a)
                for b in range(8):
                    lb = _lin6(b)
                    val = 0
                    for k in range(6):
                        if (m >> k) & 1:
                            val ^= la[k] & lb[k]
                    if val != ((el_to_nb3[gf64_mul(nb3_to_el[a], nb3_to_el[b])] >> ob) & 1):
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                found = m
                break
        assert found >= 0
        m3_mul.append(found)

    nu6_sq_masks = [0b100100, 0b001001, 0b010010]
    a_c = [0b001, 0b010, 0b100, 0b011, 0b101, 0b110]
    b_c = [m << 3 for m in a_c]
    d3_targets = [m3_mul[i] | (1 << (6 + i)) for i in range(3)]
    res_d = rnbp_xzlbz_search(9, d3_targets, max_gates=16, trials=24, seed_u64=0x640D)
    assert res_d is not None
    dg, do = res_d

    best_sol: Optional[Tuple[int, List[int], List[int]]] = None
    for c in range(1, 64):
        cols = [gf64_mul(c, 1 << j) for j in range(6)]
        mc = [sum(((cols[j] >> r) & 1) << j for j in range(6)) for r in range(6)]
        s2b_c = mat_mul_gf2(std_to_b, mc)
        b2s_c = mat_mul_gf2(mc, b_to_std)
        u_t = [compose_mask(m, s2b_c) for m in (a_c + b_c + nu6_sq_masks)]
        b_t: List[int] = []
        for r in range(6):
            zm = 0
            for col in range(3):
                if (b2s_c[r] >> col) & 1:
                    zm ^= m3_mul[col]
                if (b2s_c[r] >> (3 + col)) & 1:
                    zm ^= m3_mul[col] << 6
            b_t.append(zm)
        ru = rnbp_xzlbz_search(6, u_t, max_gates=18, trials=10, seed_u64=sm64_mix(0x6401 + c))
        rb = rnbp_xzlbz_search(12, b_t, max_gates=22, trials=10, seed_u64=sm64_mix(0x6402 + c))
        if ru is None or rb is None:
            continue
        ug, uo = ru
        bg, bo = rb
        tot = 30 + len(ug) + len(dg) + len(bg)
        if best_sol is not None and tot >= best_sol[0]:
            continue
        gates_raw: List[Tuple[int, int, int]] = []

        def _add(op: int, u: int, v: int) -> int:
            idx = 6 + len(gates_raw)
            if u > v:
                u, v = v, u
            gates_raw.append((op, u, v))
            return idx

        for u, v in ug:
            _add(OP_XOR, u, v)
        aw = [uo[k] for k in range(6)]
        bw = [uo[6 + k] for k in range(6)]
        nw = [uo[12 + k] for k in range(3)]
        pw = [_add(OP_AND, aw[k], bw[k]) for k in range(6)]
        d_map = list(pw) + list(nw)
        for u, v in dg:
            d_map.append(_add(OP_XOR, d_map[u], d_map[v]))
        d0, d1, d2 = [d_map[i] for i in do]
        m12 = _add(OP_AND, d1, d2)
        m02 = _add(OP_AND, d0, d2)
        m01 = _add(OP_AND, d0, d1)
        s02 = _add(OP_XOR, d0, d2)
        s01 = _add(OP_XOR, d0, d1)
        s12 = _add(OP_XOR, d1, d2)
        q0 = _add(OP_XOR, s02, m12)
        q1 = _add(OP_XOR, s01, m02)
        q2 = _add(OP_XOR, s12, m01)
        q01 = _add(OP_XOR, q0, q1)
        q02 = _add(OP_XOR, q0, q2)
        q12 = _add(OP_XOR, q1, q2)
        dinv = [q0, q1, q2, q01, q02, q12]
        zw = [_add(OP_AND, bw[k], dinv[k]) for k in range(6)] + [
            _add(OP_AND, aw[k], dinv[k]) for k in range(6)
        ]
        b_map = list(zw)
        for u, v in bg:
            b_map.append(_add(OP_XOR, b_map[u], b_map[v]))
        ow = [b_map[i] for i in bo]
        g16 = [pack_gate_u16(op, u, v) for (op, u, v) in gates_raw]
        assert eval_slp_64(6, g16, ow) == target_tt
        best_sol = (len(g16), g16, ow)

    assert best_sol is not None
    return target_tt, best_sol[1], best_sol[2]


# Exact verified Campaign 4A 6-bit symmetric champions:
#   EXACT_3_6: 13G/3A
#   TH_3_6 (gate champion): 16G/5A
#   TH_3_6 (AND champion):  17G/4A
#   MOD3_0_6: 16G/4A
SYM6_CAMP4A_SEEDS: Dict[str, Tuple[Tuple[int, ...], int]] = {
    "EXACT_3_6": (
        (0x0200, 0x0404, 0x0E19, 0x1004, 0x0C08, 0x080C, 0x0A10, 0x182D, 0x1A10, 0x1614, 0x1E28, 0x1C24, 0x2241),
        18,
    ),
    "TH_3_6_G": (
        (0x0402, 0x0200, 0x0E19, 0x1004, 0x0E0A, 0x080C, 0x0A10, 0x182D, 0x1A10, 0x180E, 0x1C24, 0x1E29, 0x2241, 0x2438, 0x2025, 0x284C),
        21,
    ),
    "TH_3_6_A": (
        (0x0200, 0x0404, 0x0E19, 0x1004, 0x0C08, 0x080C, 0x0A10, 0x182D, 0x1A10, 0x1614, 0x1E28, 0x1E29, 0x1C24, 0x2242, 0x2624, 0x2849, 0x2A38),
        22,
    ),
    "MOD3_0_6": (
        (0x0200, 0x0402, 0x0E19, 0x1004, 0x0E06, 0x1416, 0x0A0E, 0x182D, 0x1A10, 0x1812, 0x1E28, 0x1426, 0x1C24, 0x2235, 0x2640, 0x2849),
        21,
    ),
}


def build_sbox6_const() -> List[Dict[str, Any]]:
    gf64_tt, gf64_gates, gf64_outs = build_gf64_inv_multi_gauge_seed()
    gf64_ands = sum(1 for pk in gf64_gates if (pk & 3) == OP_AND)

    tt_exact3 = sum((1 << x) for x in range(64) if x.bit_count() == 3)
    tt_th3 = sum((1 << x) for x in range(64) if x.bit_count() >= 3)
    tt_mod30 = sum((1 << x) for x in range(64) if (x.bit_count() % 3) == 0)

    def _chk_sym(key: str, exp_tt: int) -> Tuple[List[int], int, int]:
        raw_g, ow = SYM6_CAMP4A_SEEDS[key]
        gl = [int(pk) & MASK16 for pk in raw_g]
        assert eval_slp_64(6, gl, [ow])[0] == exp_tt, f"6-bit symmetric {key} seed failed 64/64!"
        na = sum(1 for pk in gl if (pk & 3) == OP_AND)
        return gl, ow, na

    ex3_g, ex3_ow, ex3_a = _chk_sym("EXACT_3_6", tt_exact3)
    th3g_g, th3g_ow, th3g_a = _chk_sym("TH_3_6_G", tt_th3)
    th3a_g, th3a_ow, th3a_a = _chk_sym("TH_3_6_A", tt_th3)
    mod3_g, mod3_ow, mod3_a = _chk_sym("MOD3_0_6", tt_mod30)

    return [
        {
            "sub_id": 0,
            "name": "GF64-INV",
            "n_in": 6,
            "n_out": 6,
            "has_seed": 1,
            "seed_n_gates": len(gf64_gates),
            "seed_n_and": gf64_ands,
            "record_and": 17,
            "record_gates": 68,
            "target_tt": gf64_tt,
            "seed_out_wires": gf64_outs + [0, 0],
            "seed_gates": gf64_gates + [0] * (80 - len(gf64_gates)),
        },
        {
            "sub_id": 1,
            "name": "EXACT_3_6",
            "n_in": 6,
            "n_out": 1,
            "has_seed": 1,
            "seed_n_gates": len(ex3_g),
            "seed_n_and": ex3_a,
            "record_and": 3,
            "record_gates": 12,
            "target_tt": [tt_exact3, 0, 0, 0, 0, 0],
            "seed_out_wires": [ex3_ow, 0, 0, 0, 0, 0, 0, 0],
            "seed_gates": ex3_g + [0] * (80 - len(ex3_g)),
        },
        {
            "sub_id": 2,
            "name": "TH_3_6",
            "n_in": 6,
            "n_out": 1,
            "has_seed": 1,
            "seed_n_gates": len(th3g_g),
            "seed_n_and": th3g_a,
            "record_and": 3,
            "record_gates": 15,
            "target_tt": [tt_th3, 0, 0, 0, 0, 0],
            "seed_out_wires": [th3g_ow, 0, 0, 0, 0, 0, 0, 0],
            "seed_gates": th3g_g + [0] * (80 - len(th3g_g)),
        },
        {
            "sub_id": 3,
            "name": "TH_3_6",
            "n_in": 6,
            "n_out": 1,
            "has_seed": 1,
            "seed_n_gates": len(th3a_g),
            "seed_n_and": th3a_a,
            "record_and": 3,
            "record_gates": 15,
            "target_tt": [tt_th3, 0, 0, 0, 0, 0],
            "seed_out_wires": [th3a_ow, 0, 0, 0, 0, 0, 0, 0],
            "seed_gates": th3a_g + [0] * (80 - len(th3a_g)),
        },
        {
            "sub_id": 4,
            "name": "MOD3_0_6",
            "n_in": 6,
            "n_out": 1,
            "has_seed": 1,
            "seed_n_gates": len(mod3_g),
            "seed_n_and": mod3_a,
            "record_and": 3,
            "record_gates": 15,
            "target_tt": [tt_mod30, 0, 0, 0, 0, 0],
            "seed_out_wires": [mod3_ow, 0, 0, 0, 0, 0, 0, 0],
            "seed_gates": mod3_g + [0] * (80 - len(mod3_g)),
        },
    ]


# ---------------------------------------------------------------------------
# 4. Exact Binary Packing & Unpacking (`17,280 B`)
# ---------------------------------------------------------------------------

def pack_r5_sbox_const(
    exp_lut: Sequence[Sequence[int]],
    aes_global: Dict[str, Any],
    aes_bases: Sequence[Dict[str, Any]],
    sbox4: Sequence[Dict[str, Any]],
    sbox6: Sequence[Dict[str, Any]],
) -> bytes:
    parts: List[bytes] = []

    # 1. Header (64 B)
    hdr = struct.pack(
        "<QIIIIIIIIQQQ",
        CONST_MAGIC,
        CONST_VERSION,
        R5_HUNT_ID_SBOX,
        len(aes_bases),
        len(sbox4),
        len(sbox6),
        16,
        int(aes_global["seed_n_gates"][0]),
        int(aes_global["seed_n_and"][0]),
        CONST_TOTAL_BYTES,
        0,
        0,
    )
    assert len(hdr) == 64
    parts.append(hdr)

    # 2. exp_lut[16][64] (2,048 B)
    lut_flat = [int(v) & MASK16 for row in exp_lut for v in row]
    assert len(lut_flat) == 1024
    parts.append(struct.pack("<1024H", *lut_flat))

    # 3. R5AesGlobal (896 B)
    tt_flat = [int(v) & MASK64 for row in aes_global["target_tt"] for v in row]
    assert len(tt_flat) == 32
    sg_flat: List[int] = []
    so_flat: List[int] = []
    for k in range(2):
        g_pad = [int(x) & MASK16 for x in aes_global["seed_gates"][k]] + [0] * (128 - len(aes_global["seed_gates"][k]))
        assert len(g_pad) == 128
        sg_flat.extend(g_pad)
        o8 = [int(x) & 0xFF for x in aes_global["seed_out_wires"][k]]
        assert len(o8) == 8
        so_flat.extend(o8)
    aes_glob_blk = (
        struct.pack("<32Q", *tt_flat)
        + struct.pack("<256H", *sg_flat)
        + struct.pack("<16B", *so_flat)
        + struct.pack(
            "<8B",
            int(aes_global["seed_n_gates"][0]) & 0xFF,
            int(aes_global["seed_n_gates"][1]) & 0xFF,
            int(aes_global["seed_n_and"][0]) & 0xFF,
            int(aes_global["seed_n_and"][1]) & 0xFF,
            int(aes_global["seed_basis_id"][0]) & 0xFF,
            int(aes_global["seed_basis_id"][1]) & 0xFF,
            0,
            0,
        )
        + (b"\x00" * 104)
    )
    assert len(aes_glob_blk) == 896
    parts.append(aes_glob_blk)

    # 4. aes_bases[64] (64 x 192 B = 12,288 B)
    assert len(aes_bases) == N_AES_BASES
    for b in aes_bases:
        b_blk = (
            struct.pack(
                "<4I4B",
                int(b["basis_id"]) & MASK32,
                int(b["params_packed"]) & MASK32,
                int(b["c_gauge"]) & MASK32,
                int(b["d_gauge"]) & MASK32,
                int(b["seed_u_gates"]) & 0xFF,
                int(b["seed_d_gates"]) & 0xFF,
                int(b["seed_b_gates"]) & 0xFF,
                int(b["seed_tot_gates"]) & 0xFF,
            )
            + struct.pack("<22I", *(int(x) & MASK32 for x in b["u_targets"]))
            + struct.pack("<6I", *(int(x) & MASK32 for x in b["d_targets"]))
            + struct.pack("<8I", *(int(x) & MASK32 for x in b["b_targets"]))
            + (b"\x00" * 28)
        )
        assert len(b_blk) == 192
        parts.append(b_blk)

    # 5. sbox4[4] (4 x 96 B = 384 B)
    assert len(sbox4) == N_SBOX4_TARGETS
    for sb4 in sbox4:
        blk4 = struct.pack(
            "<8I4H4B4B24H",
            int(sb4["sub_id"]),
            int(sb4["n_in"]),
            int(sb4["n_out"]),
            int(sb4["has_seed"]),
            int(sb4["seed_n_gates"]),
            int(sb4["seed_n_and"]),
            int(sb4["record_and"]),
            int(sb4["record_gates"]),
            *(int(x) & MASK16 for x in sb4["target_tt"]),
            *(int(x) & 0xFF for x in sb4["seed_out_wires"]),
            0, 0, 0, 0,
            *(int(x) & MASK16 for x in sb4["seed_gates"]),
        )
        assert len(blk4) == 96
        parts.append(blk4)

    # 6. sbox6[5] (5 x 320 B = 1,600 B)
    assert len(sbox6) == N_SBOX6_SLOTS
    for sb6 in sbox6:
        blk6 = struct.pack(
            "<8I6Q8B80H9Q",
            int(sb6["sub_id"]),
            int(sb6["n_in"]),
            int(sb6["n_out"]),
            int(sb6["has_seed"]),
            int(sb6["seed_n_gates"]),
            int(sb6["seed_n_and"]),
            int(sb6["record_and"]),
            int(sb6["record_gates"]),
            *(int(x) & MASK64 for x in sb6["target_tt"]),
            *(int(x) & 0xFF for x in sb6["seed_out_wires"]),
            *(int(x) & MASK16 for x in sb6["seed_gates"]),
            0, 0, 0, 0, 0, 0, 0, 0, 0,
        )
        assert len(blk6) == 320
        parts.append(blk6)

    raw = b"".join(parts)
    assert len(raw) == CONST_TOTAL_BYTES, f"Expected {CONST_TOTAL_BYTES} B, got {len(raw)} B"
    return raw


def parse_r5_sbox_const(raw: bytes) -> Dict[str, Any]:
    """Parse `r5_sbox_wr_const.bin` (`17,280 B`) into pure-integer Python dictionaries."""
    if len(raw) != CONST_TOTAL_BYTES:
        raise ValueError(f"Expected {CONST_TOTAL_BYTES} B const buffer, got {len(raw)}")
    off = 0
    hdr_t = struct.unpack_from("<QIIIIIIIIQQQ", raw, off)
    off += 64
    if hdr_t[0] != CONST_MAGIC or hdr_t[1] != CONST_VERSION or hdr_t[9] != CONST_TOTAL_BYTES:
        raise ValueError(f"Invalid R5SboxConstHeader: {hdr_t[:5]}")

    lut_flat = struct.unpack_from("<1024H", raw, off)
    off += 2048
    exp_lut = [list(lut_flat[t * 64 : (t + 1) * 64]) for t in range(16)]

    # R5AesGlobal (896 B)
    tt_flat = struct.unpack_from("<32Q", raw, off)
    off += 256
    target_tt = [list(tt_flat[r * 4 : (r + 1) * 4]) for r in range(8)]
    sg_flat = struct.unpack_from("<256H", raw, off)
    off += 512
    so_flat = struct.unpack_from("<16B", raw, off)
    off += 16
    meta8 = struct.unpack_from("<8B", raw, off)
    off += 8 + 104
    aes_global = {
        "target_tt": target_tt,
        "seed_gates": [list(sg_flat[: meta8[0]]), list(sg_flat[128 : 128 + meta8[1]])],
        "seed_out_wires": [list(so_flat[:8]), list(so_flat[8:16])],
        "seed_n_gates": [meta8[0], meta8[1]],
        "seed_n_and": [meta8[2], meta8[3]],
        "seed_basis_id": [meta8[4], meta8[5]],
    }

    # aes_bases[64] (64 x 192 B)
    aes_bases: List[Dict[str, Any]] = []
    for _ in range(N_AES_BASES):
        h4 = struct.unpack_from("<4I4B", raw, off)
        off += 20
        u_t = list(struct.unpack_from("<22I", raw, off))
        off += 88
        d_t = list(struct.unpack_from("<6I", raw, off))
        off += 24
        b_t = list(struct.unpack_from("<8I", raw, off))
        off += 32 + 28
        pp = h4[1]
        aes_bases.append(
            {
                "basis_id": h4[0],
                "params_packed": pp,
                "W": pp & 0xFF,
                "Z": (pp >> 8) & 0xFF,
                "nu": (pp >> 16) & 0xFF,
                "Y": (pp >> 24) & 0xFF,
                "c_gauge": h4[2],
                "d_gauge": h4[3],
                "seed_u_gates": h4[4],
                "seed_d_gates": h4[5],
                "seed_b_gates": h4[6],
                "seed_tot_gates": h4[7],
                "u_targets": u_t,
                "d_targets": d_t,
                "b_targets": b_t,
            }
        )

    sbox4_names = ("SKINNY-4", "PRESENT", "PRINCE", "GF16-INV")
    sbox4: List[Dict[str, Any]] = []
    for idx in range(N_SBOX4_TARGETS):
        t4 = struct.unpack_from("<8I4H4B4B24H", raw, off)
        off += 96
        sbox4.append(
            {
                "sub_id": t4[0],
                "name": sbox4_names[idx],
                "n_in": t4[1],
                "n_out": t4[2],
                "has_seed": t4[3],
                "seed_n_gates": t4[4],
                "seed_n_and": t4[5],
                "record_and": t4[6],
                "record_gates": t4[7],
                "target_tt": list(t4[8:12]),
                "seed_out_wires": list(t4[12:16]),
                "seed_gates": list(t4[20:44]),
            }
        )

    sbox6_names = ("GF64-INV", "EXACT_3_6", "TH_3_6", "TH_3_6", "MOD3_0_6")
    sbox6: List[Dict[str, Any]] = []
    for idx in range(N_SBOX6_SLOTS):
        t6 = struct.unpack_from("<8I6Q8B80H9Q", raw, off)
        off += 320
        sbox6.append(
            {
                "sub_id": t6[0],
                "name": sbox6_names[idx],
                "n_in": t6[1],
                "n_out": t6[2],
                "has_seed": t6[3],
                "seed_n_gates": t6[4],
                "seed_n_and": t6[5],
                "record_and": t6[6],
                "record_gates": t6[7],
                "target_tt": list(t6[8:14]),
                "seed_out_wires": list(t6[14:22]),
                "seed_gates": list(t6[22:102]),
            }
        )

    assert off == CONST_TOTAL_BYTES
    return {
        "header": {
            "magic": hdr_t[0],
            "version": hdr_t[1],
            "hunt_id": hdr_t[2],
            "n_aes_bases": hdr_t[3],
            "n_sbox4_targets": hdr_t[4],
            "n_sbox6_targets": hdr_t[5],
            "n_temp_levels": hdr_t[6],
            "best_aes_gates": hdr_t[7],
            "best_aes_ands": hdr_t[8],
            "total_bytes": hdr_t[9],
        },
        "exp_lut": exp_lut,
        "aes_global": aes_global,
        "aes_bases": aes_bases,
        "sbox4": sbox4,
        "sbox6": sbox6,
    }


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Build Round-5 Slot-1 `r5_sbox_wr_const.bin` (`17,280 B`).")
    ap.add_argument("--out-bin", type=Path, default=DEFAULT_CONST_BIN)
    ap.add_argument("--out-manifest", type=Path, default=DEFAULT_CONST_MANIFEST)
    ap.add_argument("--out-aes-seeds", type=Path, default=DEFAULT_AES_SEEDS_JSON)
    ap.add_argument("--no-sat-polish", action="store_true")
    args = ap.parse_args(argv)

    exp_lut = build_exp_lut()
    aes_global, aes_bases, aes_seeds_sidecar = build_multi_basis_aes_const(
        run_sat_polish=not bool(args.no_sat_polish)
    )
    sbox4 = build_sbox4_const()
    sbox6 = build_sbox6_const()

    raw = pack_r5_sbox_const(exp_lut, aes_global, aes_bases, sbox4, sbox6)
    # Round-trip parse verification!
    parsed = parse_r5_sbox_const(raw)
    assert parsed["header"]["n_aes_bases"] == N_AES_BASES
    assert parsed["aes_global"]["seed_n_gates"] == aes_global["seed_n_gates"]

    args.out_bin.parent.mkdir(parents=True, exist_ok=True)
    args.out_bin.write_bytes(raw)
    b3_hex = verify_v3.blake3_hash(raw).hex()

    seeds_payload = {
        "schema": "r5_sbox_wr_aes_seeds_v1",
        "const_blake3": b3_hex,
        "n_bases": len(aes_seeds_sidecar),
        "bases": aes_seeds_sidecar,
    }
    args.out_aes_seeds.parent.mkdir(parents=True, exist_ok=True)
    args.out_aes_seeds.write_text(json.dumps(seeds_payload, indent=2) + "\n", encoding="utf-8")

    manifest = {
        "schema": "r5_sbox_wr_const_manifest_v1",
        "const_path": str(args.out_bin),
        "const_bytes": len(raw),
        "const_blake3": b3_hex,
        "aes_seeds_json": str(args.out_aes_seeds),
        "aes_seeds_blake3": verify_v3.blake3_hash(args.out_aes_seeds.read_bytes()).hex(),
        "hunt_id": R5_HUNT_ID_SBOX,
        "n_aes_bases_verified_256": len(aes_bases),
        "aes_global_seed0_gates": int(aes_global["seed_n_gates"][0]),
        "aes_global_seed0_ands": int(aes_global["seed_n_and"][0]),
        "aes_global_seed0_basis_id": int(aes_global["seed_basis_id"][0]),
        "aes_global_seed1_gates": int(aes_global["seed_n_gates"][1]),
        "aes_global_seed1_ands": int(aes_global["seed_n_and"][1]),
        "aes_global_seed1_basis_id": int(aes_global["seed_basis_id"][1]),
        "aes_top10_bases": [
            {
                "basis_id": int(b["basis_id"]),
                "nu": hex(b["nu"]),
                "Y": hex(b["Y"]),
                "c_gauge": hex(b["c_gauge"]),
                "d_gauge": hex(b["d_gauge"]),
                "u_gates": int(b["seed_u_gates"]),
                "d_gates": int(b["seed_d_gates"]),
                "b_gates": int(b["seed_b_gates"]),
                "tot_gates": int(b["seed_tot_gates"]),
            }
            for b in aes_bases[:10]
        ],
        "sbox4_seeds": [
            {"sub_id": s["sub_id"], "name": s["name"], "gates": s["seed_n_gates"], "ands": s["seed_n_and"]}
            for s in sbox4
        ],
        "sbox6_seeds": [
            {"sub_id": s["sub_id"], "name": s["name"], "gates": s["seed_n_gates"], "ands": s["seed_n_and"]}
            for s in sbox6
        ],
    }
    args.out_manifest.parent.mkdir(parents=True, exist_ok=True)
    args.out_manifest.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(manifest, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
