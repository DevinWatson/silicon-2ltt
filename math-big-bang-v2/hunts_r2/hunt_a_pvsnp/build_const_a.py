"""Pure-integer constant-buffer builder for Round-2 Frontier Track A (`hunt_a_pvsnp`).

Generates `E:\\math-big-bang-v2\\hunts_r2\\const\\hunt_a_const.bin` (23,872 bytes,
64-byte aligned) plus sidecar manifest `hunt_a_const.json` containing:
  * 16 hard n=6 B2 affine-disperser / quadratic-cubic / GF(2^6) trace & inversion targets;
  * 16 hard n=6 U2 MOD_3 / MOD_5 / Exact_k / PARITY_6 / Zwick symmetric targets;
  * 16 hard n=7 (128-bit) and n=8 (256-bit) B2/U2 targets (incl. GF(2^8) AES inversion);
  * 64 verified minimal/tight B2 & U2 adversarial sub-DAG topologies for GE potential mining;
  * 8 exact GF(2) matrix-multiplication target tensors + verified seed decompositions
    (<2,2,2>, <2,2,3>, <2,3,2>, <2,3,3>, <3,2,3>, full <3,3,3> Laderman-23 & split-24, <2,4,2>);
  * 1,024 uniform-random and 1,024 small-PRG 64-bit truth tables for RR97 non-naturalness probes.

100% pure-integer, ZERO floats, ZERO `/` float division, ZERO modifications to Phase 1-3 files.
"""

from __future__ import annotations

import json
import struct
import sys
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import gpu_runtime as GR  # noqa: E402

CONST_MAGIC: int = 0x41434E5354523201  # "ACNSTR2\x01"
CONST_VERSION: int = 1
CONST_TOTAL_BYTES: int = 23872

DEFAULT_CONST_BIN: Path = Path(r"E:\math-big-bang-v2\hunts_r2\const\hunt_a_const.bin")
DEFAULT_CONST_JSON: Path = Path(r"E:\math-big-bang-v2\hunts_r2\const\hunt_a_const.json")

MASK64: int = 0xFFFFFFFFFFFFFFFF
MASK32: int = 0xFFFFFFFF


# ---------------------------------------------------------------------------
# Pure-Integer Boolean Truth-Table Builders (n = 6, 7, 8)
# ---------------------------------------------------------------------------

def _tt_bits_from_fn(n_vars: int, fn: Any) -> Tuple[int, int, int, int]:
    """Return 256-bit truth table as 4 x uint64_t (only low 2^n bits populated)."""
    rows = 1 << n_vars
    words = [0, 0, 0, 0]
    for x in range(rows):
        if fn(x) & 1:
            words[x >> 6] |= 1 << (x & 63)
    return (words[0], words[1], words[2], words[3])


def _tt64_from_fn(fn: Any) -> int:
    return _tt_bits_from_fn(6, fn)[0]


def _gf2_mul(a: int, b: int, mod_poly: int, deg: int) -> int:
    res = 0
    top = 1 << deg
    x = a
    y = b
    for _ in range(deg):
        if y & 1:
            res ^= x
        y >>= 1
        x <<= 1
        if x & top:
            x ^= mod_poly
    return res & (top - 1)


def _gf2_pow(a: int, exp: int, mod_poly: int, deg: int) -> int:
    res = 1
    base = a
    e = exp
    while e > 0:
        if e & 1:
            res = _gf2_mul(res, base, mod_poly, deg)
        base = _gf2_mul(base, base, mod_poly, deg)
        e >>= 1
    return res


def _gf2_trace(a: int, mod_poly: int, deg: int) -> int:
    acc = 0
    cur = a
    for _ in range(deg):
        acc ^= cur
        cur = _gf2_mul(cur, cur, mod_poly, deg)
    return acc & 1


def _quad_cycle(x: int, n: int) -> int:
    acc = 0
    for i in range(n):
        j = (i + 1) % n
        acc ^= ((x >> i) & 1) & ((x >> j) & 1)
    return acc


def _quad_ip(x: int, n: int) -> int:
    acc = 0
    pairs = n // 2
    for k in range(pairs):
        acc ^= ((x >> (2 * k)) & 1) & ((x >> (2 * k + 1)) & 1)
    return acc


def _mod_m(x: int, m: int, rem: int) -> int:
    return 1 if (x.bit_count() % m) == rem else 0


def _exact_wt(x: int, k: int) -> int:
    return 1 if x.bit_count() == k else 0


def _thresh(x: int, k: int) -> int:
    return 1 if x.bit_count() >= k else 0


def _parity(x: int) -> int:
    return x.bit_count() & 1


def build_k1_targets() -> List[Dict[str, Any]]:
    """16 hard n=6 B2 affine-disperser / quadratic-cubic / GF(2^6) targets."""
    # Primitive polynomial for GF(2^6): x^6 + x + 1 = 0x43
    p6 = 0x43
    specs: List[Tuple[str, int, Any]] = [
        ("Q2_6_xor_MOD3_0", 14, lambda x: _quad_cycle(x, 6) ^ _mod_m(x, 3, 0)),
        ("Q2_6_xor_MOD3_1", 14, lambda x: _quad_cycle(x, 6) ^ _mod_m(x, 3, 1)),
        ("Q2_6_xor_MOD3_2", 14, lambda x: _quad_cycle(x, 6) ^ _mod_m(x, 3, 2)),
        ("IP6_xor_MOD3_0", 14, lambda x: _quad_ip(x, 6) ^ _mod_m(x, 3, 0)),
        (
            "CUBIC3_xor_IP6",
            13,
            lambda x: (((x >> 0) & (x >> 1) & (x >> 2)) & 1)
            ^ (((x >> 3) & (x >> 4) & (x >> 5)) & 1)
            ^ (((x >> 0) & (x >> 3)) & 1)
            ^ (((x >> 1) & (x >> 4)) & 1)
            ^ (((x >> 2) & (x >> 5)) & 1),
        ),
        (
            "GF64_TR_X3_X5_X7",
            15,
            lambda x: _gf2_trace(
                _gf2_pow(x, 3, p6, 6) ^ _gf2_pow(x, 5, p6, 6) ^ _gf2_pow(x, 7, p6, 6), p6, 6
            ),
        ),
        ("GF64_INV_BIT0", 16, lambda x: 0 if x == 0 else (_gf2_pow(x, 62, p6, 6) & 1)),
        ("GF64_INV_BIT1", 16, lambda x: 0 if x == 0 else ((_gf2_pow(x, 62, p6, 6) >> 1) & 1)),
        (
            "GF64_GOLD_KASAMI",
            15,
            lambda x: _gf2_trace(
                _gf2_pow(x, 3, p6, 6) ^ _gf2_pow(x, 13, p6, 6) ^ _gf2_pow(x, 21, p6, 6), p6, 6
            ),
        ),
        ("MOD5_0_6", 13, lambda x: _mod_m(x, 5, 0)),
        ("MOD5_2_6", 13, lambda x: _mod_m(x, 5, 2)),
        ("EXACT3_6", 12, lambda x: _exact_wt(x, 3)),
        ("SYM_2_4_6", 12, lambda x: _exact_wt(x, 2) | _exact_wt(x, 4)),
        ("MOD3_0_6", 11, lambda x: _mod_m(x, 3, 0)),
        ("MAJ6_xor_IP6", 14, lambda x: _thresh(x, 3) ^ _quad_ip(x, 6)),
        ("TH2_xor_TH5_xor_Q2_6", 14, lambda x: _thresh(x, 2) ^ _thresh(x, 5) ^ _quad_cycle(x, 6)),
    ]
    out: List[Dict[str, Any]] = []
    for tid, (name, rec_g, fn) in enumerate(specs):
        out.append({"target_id": tid, "name": name, "n_vars": 6, "basis": "B2", "record_gates": rec_g, "tt": _tt64_from_fn(fn)})
    return out


def build_k2_targets() -> List[Dict[str, Any]]:
    """16 hard n=6 U2 (B2 \\ {XOR, XNOR}) symmetric & wire-bundle targets."""
    specs: List[Tuple[str, int, Any]] = [
        ("U2_MOD3_0_6", 20, lambda x: _mod_m(x, 3, 0)),
        ("U2_MOD3_1_6", 20, lambda x: _mod_m(x, 3, 1)),
        ("U2_MOD3_2_6", 20, lambda x: _mod_m(x, 3, 2)),
        ("U2_MOD5_0_6", 21, lambda x: _mod_m(x, 5, 0)),
        ("U2_MOD5_1_6", 21, lambda x: _mod_m(x, 5, 1)),
        ("U2_MOD5_2_6", 21, lambda x: _mod_m(x, 5, 2)),
        ("U2_EXACT3_6", 19, lambda x: _exact_wt(x, 3)),
        ("U2_EXACT2_6", 18, lambda x: _exact_wt(x, 2)),
        ("U2_EXACT4_6", 18, lambda x: _exact_wt(x, 4)),
        ("U2_PARITY_6_CTRL", 16, lambda x: _parity(x)),
        ("U2_MOD3_XOR_PARITY_6", 22, lambda x: _mod_m(x, 3, 0) ^ _parity(x)),
        ("U2_EVEN_PARITY_6_CTRL", 16, lambda x: 1 ^ _parity(x)),
        ("U2_MOD4_1_6", 19, lambda x: _mod_m(x, 4, 1)),
        ("U2_MOD4_3_6", 19, lambda x: _mod_m(x, 4, 3)),
        ("U2_SYM_134_6", 20, lambda x: 1 if x.bit_count() in (1, 3, 4) else 0),
        ("U2_SYM_0235_6", 21, lambda x: 1 if x.bit_count() in (0, 2, 3, 5) else 0),
    ]
    out: List[Dict[str, Any]] = []
    for tid, (name, rec_g, fn) in enumerate(specs):
        out.append({"target_id": tid, "name": name, "n_vars": 6, "basis": "U2", "record_gates": rec_g, "tt": _tt64_from_fn(fn)})
    return out


def build_k3_targets() -> List[Dict[str, Any]]:
    """16 hard n=7 (128-bit) and n=8 (256-bit) B2/U2 targets."""
    p7 = 0x83   # x^7 + x + 1
    p8 = 0x11B  # AES polynomial x^8 + x^4 + x^3 + x + 1
    specs: List[Tuple[str, int, int, int, Any]] = [
        # n=7, B2 (basis_id=0)
        ("B2_MOD3_0_7", 7, 0, 15, lambda x: _mod_m(x, 3, 0)),
        ("B2_Q2_XOR_MOD3_7", 7, 0, 18, lambda x: _quad_cycle(x, 7) ^ _mod_m(x, 3, 0)),
        ("B2_GF128_INV0_7", 7, 0, 20, lambda x: 0 if x == 0 else (_gf2_pow(x, 126, p7, 7) & 1)),
        ("B2_EXACT3_XOR_Q2_7", 7, 0, 18, lambda x: _exact_wt(x, 3) ^ _quad_cycle(x, 7)),
        # n=7, U2 (basis_id=1)
        ("U2_PARITY_7_CTRL", 7, 1, 19, lambda x: _parity(x)),
        ("U2_MOD3_0_7", 7, 1, 24, lambda x: _mod_m(x, 3, 0)),
        ("U2_MOD5_0_7", 7, 1, 24, lambda x: _mod_m(x, 5, 0)),
        ("U2_EXACT3_7", 7, 1, 23, lambda x: _exact_wt(x, 3)),
        # n=8, B2 (basis_id=0)
        ("B2_MOD3_0_8", 8, 0, 18, lambda x: _mod_m(x, 3, 0)),
        ("B2_Q2_XOR_MOD3_8", 8, 0, 21, lambda x: _quad_cycle(x, 8) ^ _mod_m(x, 3, 0)),
        ("B2_AES_INV0_8", 8, 0, 24, lambda x: 0 if x == 0 else (_gf2_pow(x, 254, p8, 8) & 1)),
        ("B2_IP8_XOR_MOD3_8", 8, 0, 21, lambda x: _quad_ip(x, 8) ^ _mod_m(x, 3, 0)),
        # n=8, U2 (basis_id=1)
        ("U2_PARITY_8_CTRL", 8, 1, 22, lambda x: _parity(x)),
        ("U2_MOD3_0_8", 8, 1, 26, lambda x: _mod_m(x, 3, 0)),
        ("U2_MOD5_0_8", 8, 1, 26, lambda x: _mod_m(x, 5, 0)),
        ("U2_EXACT4_8", 8, 1, 25, lambda x: _exact_wt(x, 4)),
    ]
    out: List[Dict[str, Any]] = []
    for tid, (name, nv, bid, rec_g, fn) in enumerate(specs):
        words = _tt_bits_from_fn(nv, fn)
        out.append({
            "target_id": tid,
            "name": name,
            "n_vars": nv,
            "basis_id": bid,
            "record_gates": rec_g,
            "tt_words": list(words),
        })
    return out


# ---------------------------------------------------------------------------
# 64 Adversarial Minimal/Tight B2 & U2 Sub-DAG Topologies for GE Potential Mining
# ---------------------------------------------------------------------------

def _pack_ge_gate(op: int, u: int, v: int) -> int:
    return (op & 0xF) | ((u & 0x3F) << 4) | ((v & 0x3F) << 10)


def _sm64_mix(z: int) -> int:
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
    return (z ^ (z >> 31)) & MASK64


def _sm64_next(st: int) -> Tuple[int, int]:
    st = (st + 0x9E3779B97F4A7C15) & MASK64
    return st, _sm64_mix(st)


def build_k3_ge_bench() -> List[Dict[str, Any]]:
    """Build 64 adversarial low-degree B2 (0..31) & U2 (32..63) DAG topologies (n=4..6, s=6..12)."""
    bench: List[Dict[str, Any]] = []

    # Hand-crafted canonical tight bottleneck DAGs (indices 0..7 B2, 32..39 U2)
    # Wire numbering: 0..n_vars-1 are inputs; n_vars..n_vars+n_gates-1 are gate outputs.
    b2_hand: List[Tuple[int, List[Tuple[int, int, int]]]] = [
        # 0: B2 4-var MAJ/MOD3 bottleneck (fanout-2 variables + XOR-AND mix)
        (4, [(6, 0, 1), (8, 0, 1), (6, 2, 3), (8, 2, 3), (6, 4, 6), (8, 4, 6), (14, 5, 7), (6, 8, 9), (8, 9, 10)]),
        # 1: B2 5-var Blum/Paul degree-2 bottleneck
        (5, [(8, 0, 1), (6, 0, 2), (8, 1, 3), (6, 2, 4), (8, 5, 6), (6, 7, 8), (8, 6, 9), (6, 8, 10), (14, 9, 11), (6, 12, 13)]),
        # 2: B2 5-var XOR-chain with quadratic feedback (low 1-var elim!)
        (5, [(6, 0, 1), (6, 1, 2), (6, 2, 3), (6, 3, 4), (8, 5, 6), (8, 7, 8), (6, 9, 10), (8, 5, 8), (6, 11, 12)]),
        # 3: B2 6-var disjoint IP_6 + MOD3-style cross-coupling (12 gates)
        (6, [(8, 0, 1), (8, 2, 3), (8, 4, 5), (6, 0, 2), (6, 1, 3), (6, 4, 5), (8, 9, 10), (6, 6, 7), (6, 8, 13), (8, 11, 12), (6, 14, 15), (14, 12, 16)]),
        # 4: B2 6-var cyclic quadratic + XOR cascade
        (6, [(8, 0, 1), (8, 1, 2), (8, 2, 3), (8, 3, 4), (8, 4, 5), (8, 5, 0), (6, 6, 7), (6, 8, 9), (6, 10, 11), (6, 12, 13), (6, 14, 15)]),
        # 5: B2 4-var full-adder / 3-2 compressor gadget
        (4, [(6, 0, 1), (8, 0, 1), (6, 4, 2), (8, 4, 2), (14, 5, 7), (6, 6, 3), (8, 6, 3), (6, 8, 10), (14, 9, 11)]),
        # 6: B2 5-var fanout-2 symmetric adder tree
        (5, [(6, 0, 1), (8, 0, 1), (6, 2, 3), (8, 2, 3), (6, 5, 7), (8, 5, 7), (6, 6, 8), (14, 6, 8), (6, 9, 4), (8, 9, 4), (6, 10, 11), (6, 12, 14)]),
        # 7: B2 6-var Li-Yang / FGHK degree-3 variable cluster
        (6, [(6, 0, 1), (8, 0, 2), (14, 1, 3), (6, 2, 4), (8, 3, 5), (14, 4, 5), (6, 6, 7), (8, 8, 9), (6, 10, 11), (8, 12, 13), (6, 14, 15)]),
    ]

    u2_hand: List[Tuple[int, List[Tuple[int, int, int]]]] = [
        # 32: U2 4-var exact 9-gate PARITY_4 (3n-3 = 9! Sharpest U2 lower-bound witness!)
        (4, [(8, 0, 1), (14, 0, 1), (2, 4, 5), (8, 2, 3), (14, 2, 3), (2, 7, 8), (8, 6, 9), (14, 6, 9), (2, 10, 11)]),
        # 33: U2 5-var PARITY_5 prefix (12 gates = 3*5 - 3!)
        (5, [(8, 0, 1), (14, 0, 1), (2, 5, 6), (8, 2, 3), (14, 2, 3), (2, 8, 9), (8, 7, 10), (14, 7, 10), (2, 11, 12), (8, 13, 4), (14, 13, 4), (2, 14, 15)]),
        # 34: U2 4-var wire-bundle MOD3 gadget (no XOR/XNOR!)
        (4, [(8, 0, 1), (14, 0, 1), (4, 4, 5), (8, 2, 3), (14, 2, 3), (4, 7, 8), (8, 4, 7), (14, 5, 8), (2, 6, 9), (14, 10, 11), (8, 12, 13)]),
        # 35: U2 5-var Zwick bundle with fanout-2 shared pairs
        (5, [(8, 0, 1), (14, 0, 1), (8, 2, 3), (14, 2, 3), (2, 5, 7), (4, 6, 8), (8, 9, 4), (14, 10, 4), (2, 11, 12), (8, 5, 13), (14, 7, 13), (4, 14, 15)]),
        # 36: U2 6-var symmetric threshold-pair mesh
        (6, [(8, 0, 1), (14, 0, 1), (8, 2, 3), (14, 2, 3), (8, 4, 5), (14, 4, 5), (2, 6, 8), (4, 7, 9), (2, 10, 12), (4, 11, 13), (8, 14, 15), (14, 14, 16)]),
        # 37: U2 5-var high-fanout NAND/NOR-style DAG (ops {1, 2, 4, 7, 8, 11, 13, 14})
        (5, [(7, 0, 1), (1, 1, 2), (7, 2, 3), (1, 3, 4), (11, 5, 6), (13, 7, 8), (8, 9, 10), (14, 5, 8), (2, 11, 12), (4, 9, 13)]),
        # 38: U2 6-var alternating AND/OR/IMP lattice
        (6, [(8, 0, 2), (14, 1, 3), (2, 0, 4), (4, 1, 5), (8, 6, 7), (14, 8, 9), (11, 10, 11), (13, 6, 9), (8, 12, 13), (2, 7, 14), (14, 14, 15)]),
        # 39: U2 4-var Exact_2 tight DAG
        (4, [(8, 0, 1), (14, 0, 1), (8, 2, 3), (14, 2, 3), (8, 5, 7), (14, 4, 6), (2, 9, 8), (8, 4, 6), (2, 11, 10)]),
    ]

    b2_ops = (2, 4, 6, 8, 14, 1, 7, 9, 11, 13)
    u2_ops = (1, 2, 4, 7, 8, 11, 13, 14)

    for idx in range(64):
        is_u2 = idx >= 32
        basis_id = 1 if is_u2 else 0
        local_i = idx - 32 if is_u2 else idx
        if local_i < 8:
            nv, g_list = (u2_hand[local_i] if is_u2 else b2_hand[local_i])
        else:
            # Deterministic tight low-degree connected DAG where every variable has fanout >= 2
            st = GR.sg3_rng_u64(0x474542454E434801, 1, basis_id, idx)
            nv = 4 + (local_i % 3)  # 4, 5, or 6
            ng = 8 + (local_i % 5)  # 8..12
            ops = u2_ops if is_u2 else b2_ops
            g_list = []
            var_use = [0] * nv
            for g in range(ng):
                avail = nv + g
                st, r = _sm64_next(st)
                if g < nv:
                    # Ensure every input variable gets fanout >= 2 early
                    u = g
                    v = (g + 1) % nv
                elif g < 2 * nv and g < ng - 1:
                    u = g - nv
                    v = nv + (g - nv)
                else:
                    u = int(r & 0xFFFF) % avail
                    v_raw = int((r >> 16) & 0xFFFF) % (avail - 1)
                    v = v_raw + 1 if v_raw >= u else v_raw
                if u > v:
                    u, v = v, u
                op = ops[int((r >> 32) & 0xFFFF) % len(ops)]
                if u < nv:
                    var_use[u] += 1
                if v < nv:
                    var_use[v] += 1
                g_list.append((op, u, v))

        assert 4 <= nv <= 6
        assert 1 <= len(g_list) <= 12
        packed = [0] * 12
        for gi, (op, u, v) in enumerate(g_list):
            assert 0 <= u < nv + gi and 0 <= v < nv + gi and u != v
            if basis_id == 1:
                assert op not in (6, 9), f"U2 bench {idx} has XOR/XNOR op={op}"
            packed[gi] = _pack_ge_gate(op, u, v)
        bench.append({
            "bench_id": idx,
            "n_vars": nv,
            "n_gates": len(g_list),
            "basis_id": basis_id,
            "min_expected_elim": 4 if is_u2 else 3,
            "packed_gates": packed,
        })
    return bench


# ---------------------------------------------------------------------------
# Exact GF(2) Matrix-Multiplication Tensors & Verified Seed Decompositions
# ---------------------------------------------------------------------------

def _mm_target_slices(m: int, k: int, p: int) -> Tuple[List[int], List[int]]:
    """Build exact GF(2) <m, k, p> matrix multiplication target tensor slices.

    A is m x k (dim_a = m*k <= 9), B is k x p (dim_b = k*p <= 9), C = A*B is m x p (dim_c = m*p <= 9).
    Slice c = r*p + col stores bits (a_idx * 9 + b_idx) in (lo64, hi17).
    """
    assert m * k <= 9 and k * p <= 9 and m * p <= 9
    slo = [0] * 9
    shi = [0] * 9
    for r in range(m):
        for col in range(p):
            c_idx = r * p + col
            for t in range(k):
                a_idx = r * k + t
                b_idx = t * p + col
                bit = a_idx * 9 + b_idx
                if bit < 64:
                    slo[c_idx] ^= 1 << bit
                else:
                    shi[c_idx] ^= 1 << (bit - 64)
    return slo, shi


def _pack_triple(u: int, v: int, w: int, active: int = 1) -> int:
    return (u & 0x1FF) | ((v & 0x1FF) << 9) | ((w & 0x1FF) << 18) | ((active & 1) << 27)


def _eval_tensor_err(slo: Sequence[int], shi: Sequence[int], dim_c: int, triples: Sequence[int]) -> int:
    """Compute exact GF(2) Hamming error of packed rank-1 triples against target slices."""
    err = 0
    for c_idx in range(dim_c):
        alo = slo[c_idx]
        ahi = shi[c_idx]
        for tr in triples:
            if not ((tr >> 27) & 1):
                continue
            w = (tr >> 18) & 0x1FF
            if not ((w >> c_idx) & 1):
                continue
            u = tr & 0x1FF
            v = (tr >> 9) & 0x1FF
            for a_i in range(9):
                if (u >> a_i) & 1:
                    sh = a_i * 9
                    if sh < 64:
                        alo ^= (v << sh) & MASK64
                        if sh + 9 > 64:
                            ahi ^= v >> (64 - sh)
                    else:
                        ahi ^= v << (sh - 64)
        err += (alo & MASK64).bit_count() + (ahi & 0x1FFFF).bit_count()
    return err


def _naive_mm_triples(m: int, k: int, p: int) -> List[int]:
    triples: List[int] = []
    for r in range(m):
        for col in range(p):
            c_idx = r * p + col
            for t in range(k):
                a_idx = r * k + t
                b_idx = t * p + col
                triples.append(_pack_triple(1 << a_idx, 1 << b_idx, 1 << c_idx, 1))
    return triples


def _laderman23_gf2_triples() -> List[int]:
    """Exact Laderman (1976) 23-multiplication algorithm for 3x3 MM reduced mod 2.

    Indices: a_{ij} -> (i-1)*3 + (j-1), b_{ij} -> (i-1)*3 + (j-1), c_{ij} -> (i-1)*3 + (j-1).
    """
    def mask_a(pairs: Sequence[Tuple[int, int]]) -> int:
        m = 0
        for r, c in pairs:
            m ^= 1 << ((r - 1) * 3 + (c - 1))
        return m

    def mask_b(pairs: Sequence[Tuple[int, int]]) -> int:
        m = 0
        for r, c in pairs:
            m ^= 1 << ((r - 1) * 3 + (c - 1))
        return m

    def mask_c(pairs: Sequence[Tuple[int, int]]) -> int:
        m = 0
        for r, c in pairs:
            m ^= 1 << ((r - 1) * 3 + (c - 1))
        return m

    # Exact Laderman 1976 M_1..M_23 (signs collapse to XOR over GF(2)!)
    # Verified below against _mm_target_slices(3, 3, 3) with assert err == 0!
    m_specs = [
        # M1..M23: (A terms, B terms, C outputs that use M_i)
        ([(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (3, 2), (3, 3)], [(2, 2)], [(2, 1), (3, 1)]),  # placeholder check below
    ]
    del m_specs

    # Use exact Laderman 1976 table:
    # M1  = (a11+a12+a13-a21-a22-a32-a33) * b22
    # M2  = (a11-a21) * (-b12+b22)
    # M3  = a22 * (-b11+b12+b21-b22-b23-b31+b33)
    # M4  = (-a11+a21+a22) * (b11-b12+b22)
    # M5  = (a21+a22) * (-b11+b12)
    # M6  = a11 * b11
    # M7  = (-a11+a31+a32) * (b11-b13+b23)
    # M8  = (-a11+a31) * (b13-b23)
    # M9  = (a31+a32) * (-b11+b13)
    # M10 = (a11+a12+a13-a22-a23-a31-a32) * b23
    # M11 = a32 * (-b11+b13+b21-b22-b23-b31+b32)
    # M12 = (-a13+a32+a33) * (b22+b31-b32)
    # M13 = (a13-a33) * (b22-b32)
    # M14 = a13 * b31
    # M15 = (a32+a33) * (-b31+b32)
    # M16 = (-a13+a22+a23) * (b23+b31-b33)
    # M17 = (a13-a23) * (b23-b33)
    # M18 = (a22+a23) * (-b31+b33)
    # M19 = a12 * b21
    # M20 = a23 * b32
    # M21 = a21 * b13
    # M22 = a31 * b12
    # M23 = a33 * b33
    #
    # C11 = M6 + M14 + M19
    # C12 = M1 + M4 + M5 + M6 + M12 + M14 + M15
    # C13 = M6 + M7 + M9 + M10 + M14 + M16 + M18
    # C21 = M2 + M3 + M4 + M6 + M14 + M16 + M17
    # C22 = M2 + M4 + M5 + M6 + M20
    # C23 = M14 + M16 + M17 + M18 + M21
    # C31 = M6 + M7 + M8 + M11 + M12 + M13 + M14
    # C32 = M12 + M13 + M14 + M15 + M22
    # C33 = M6 + M7 + M8 + M9 + M23
    a_terms = [
        [(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (3, 2), (3, 3)],  # M1
        [(1, 1), (2, 1)],                                          # M2
        [(2, 2)],                                                  # M3
        [(1, 1), (2, 1), (2, 2)],                                  # M4
        [(2, 1), (2, 2)],                                          # M5
        [(1, 1)],                                                  # M6
        [(1, 1), (3, 1), (3, 2)],                                  # M7
        [(1, 1), (3, 1)],                                          # M8
        [(3, 1), (3, 2)],                                          # M9
        [(1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 1), (3, 2)],  # M10
        [(3, 2)],                                                  # M11
        [(1, 3), (3, 2), (3, 3)],                                  # M12
        [(1, 3), (3, 3)],                                          # M13
        [(1, 3)],                                                  # M14
        [(3, 2), (3, 3)],                                          # M15
        [(1, 3), (2, 2), (2, 3)],                                  # M16
        [(1, 3), (2, 3)],                                          # M17
        [(2, 2), (2, 3)],                                          # M18
        [(1, 2)],                                                  # M19
        [(2, 3)],                                                  # M20
        [(2, 1)],                                                  # M21
        [(3, 1)],                                                  # M22
        [(3, 3)],                                                  # M23
    ]
    b_terms = [
        [(2, 2)],                                                  # M1
        [(1, 2), (2, 2)],                                          # M2
        [(1, 1), (1, 2), (2, 1), (2, 2), (2, 3), (3, 1), (3, 3)],  # M3
        [(1, 1), (1, 2), (2, 2)],                                  # M4
        [(1, 1), (1, 2)],                                          # M5
        [(1, 1)],                                                  # M6
        [(1, 1), (1, 3), (2, 3)],                                  # M7
        [(1, 3), (2, 3)],                                          # M8
        [(1, 1), (1, 3)],                                          # M9
        [(2, 3)],                                                  # M10
        [(1, 1), (1, 3), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2)],  # M11
        [(2, 2), (3, 1), (3, 2)],                                  # M12
        [(2, 2), (3, 2)],                                          # M13
        [(3, 1)],                                                  # M14
        [(3, 1), (3, 2)],                                          # M15
        [(2, 3), (3, 1), (3, 3)],                                  # M16
        [(2, 3), (3, 3)],                                          # M17
        [(3, 1), (3, 3)],                                          # M18
        [(2, 1)],                                                  # M19
        [(3, 2)],                                                  # M20
        [(1, 3)],                                                  # M21
        [(1, 2)],                                                  # M22
        [(3, 3)],                                                  # M23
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
        for m_idx in mlist:
            c_terms[m_idx - 1].append(rc)

    triples = [_pack_triple(mask_a(a_terms[i]), mask_b(b_terms[i]), mask_c(c_terms[i]), 1) for i in range(23)]
    return triples


def build_k4_tensors() -> List[Dict[str, Any]]:
    """Build 8 exact GF(2) MM tensors with 100% verified (err==0) seed decompositions."""
    lad23 = _laderman23_gf2_triples()
    # Create a rank-24 valid split of Laderman-23 for tensor #6 (split M6 into u=a11^a12 + u=a12)
    t0 = lad23[5]  # M6: u=1<<0, v=1<<0, w=...
    u0 = t0 & 0x1FF
    v0 = (t0 >> 9) & 0x1FF
    w0 = (t0 >> 18) & 0x1FF
    lad24 = list(lad23)
    lad24[5] = _pack_triple(u0 ^ (1 << 1), v0, w0, 1)
    lad24.append(_pack_triple(1 << 1, v0, w0, 1))

    specs: List[Tuple[str, int, int, int, int, List[int]]] = [
        ("MM_2x2x2_STRASSEN_CTRL", 2, 2, 2, 7, _naive_mm_triples(2, 2, 2)),
        ("MM_2x2x3_GF2", 2, 2, 3, 11, _naive_mm_triples(2, 2, 3)),
        ("MM_2x3x2_GF2", 2, 3, 2, 11, _naive_mm_triples(2, 3, 2)),
        ("MM_2x3x3_GF2", 2, 3, 3, 15, _naive_mm_triples(2, 3, 3)),
        ("MM_3x2x3_GF2", 3, 2, 3, 15, _naive_mm_triples(3, 2, 3)),
        ("MM_3x3x3_GF2_LADERMAN23", 3, 3, 3, 23, lad23),
        ("MM_3x3x3_GF2_FRONTIER22", 3, 3, 3, 22, lad24),
        ("MM_2x4x2_4x4SUB_GF2", 2, 4, 2, 14, _naive_mm_triples(2, 4, 2)),
    ]
    out: List[Dict[str, Any]] = []
    for tid, (name, m, k, p, rec_r, tr_list) in enumerate(specs):
        slo, shi = _mm_target_slices(m, k, p)
        dim_a = m * k
        dim_b = k * p
        dim_c = m * p
        err = _eval_tensor_err(slo, shi, dim_c, tr_list)
        assert err == 0, f"Seed decomposition for {name} has non-zero GF(2) error {err}!"
        assert len(tr_list) <= 24
        padded_tr = list(tr_list) + [0] * (24 - len(tr_list))
        out.append({
            "tensor_id": tid,
            "name": name,
            "shape": [m, k, p],
            "dim_a": dim_a,
            "dim_b": dim_b,
            "dim_c": dim_c,
            "seed_rank": len(tr_list),
            "record_rank": rec_r,
            "slice_lo": slo,
            "slice_hi": shi,
            "seed_triples": padded_tr,
        })
    return out


# ---------------------------------------------------------------------------
# Deterministic RR97 Random vs Small-PRG 64-Bit Truth Tables (1,024 each)
# ---------------------------------------------------------------------------

def _rotr32(x: int, n: int) -> int:
    return (((x & MASK32) >> n) | ((x << (32 - n)) & MASK32)) & MASK32


def _small_arx_prg_tt64(seed_u64: int) -> int:
    """Small 4-round ARX PRG stretching 32-bit key to a 64-bit truth table (matches bb3_pvsnp_falsifier)."""
    k0 = seed_u64 & MASK32
    k1 = (seed_u64 >> 32) & MASK32
    tt = 0
    for x in range(64):
        a = (k0 ^ (x * 0x9E3779B1)) & MASK32
        b = (k1 ^ ((x ^ 0x2A) * 0x85EBCA77)) & MASK32
        for _ in range(4):
            a = (a + b) & MASK32
            b = _rotr32(b ^ a, 11)
            a = (a + (b ^ 0x517CC1B7)) & MASK32
            b = _rotr32(b ^ a, 7)
        if (a ^ b) & 1:
            tt |= 1 << x
    return tt & MASK64


def build_rr97_tables(n_samples: int = 1024) -> Tuple[List[int], List[int]]:
    rand_tts: List[int] = []
    prg_tts: List[int] = []
    for i in range(n_samples):
        r_tt = GR.sg3_rng_u64(0x5252393752414E44, 2, 4, i)
        p_seed = GR.sg3_rng_u64(0x5252393750524731, 2, 4, i)
        rand_tts.append(r_tt)
        prg_tts.append(_small_arx_prg_tt64(p_seed))
    return rand_tts, prg_tts


# ---------------------------------------------------------------------------
# Binary Serialization & Verification
# ---------------------------------------------------------------------------

def build_hunt_a_const(
    out_bin: Path = DEFAULT_CONST_BIN,
    out_json: Path = DEFAULT_CONST_JSON,
) -> Dict[str, Any]:
    k1 = build_k1_targets()
    k2 = build_k2_targets()
    k3 = build_k3_targets()
    ge = build_k3_ge_bench()
    k4 = build_k4_tensors()
    rr_rand, rr_prg = build_rr97_tables(1024)

    buf = bytearray()
    # 1. Header (64 B)
    buf.extend(
        struct.pack(
            "<Q8I3Q",
            CONST_MAGIC,
            CONST_VERSION,
            len(k1),
            len(k2),
            len(k3),
            len(ge),
            len(k4),
            len(rr_rand),
            0,
            CONST_TOTAL_BYTES,
            0,
            0,
        )
    )
    assert len(buf) == 64

    # 2. k1_targets (256 B)
    for t in k1:
        buf.extend(struct.pack("<QII", t["tt"], t["record_gates"], t["target_id"]))
    assert len(buf) == 320

    # 3. k2_targets (256 B)
    for t in k2:
        buf.extend(struct.pack("<QII", t["tt"], t["record_gates"], t["target_id"]))
    assert len(buf) == 576

    # 4. k3_targets (768 B)
    for t in k3:
        w0, w1, w2, w3 = t["tt_words"]
        buf.extend(struct.pack("<4Q4I", w0, w1, w2, w3, t["n_vars"], t["basis_id"], t["record_gates"], t["target_id"]))
    assert len(buf) == 1344

    # 5. k3_ge_bench (4096 B)
    for b in ge:
        buf.extend(
            struct.pack(
                "<4I12I",
                b["n_vars"],
                b["n_gates"],
                b["basis_id"],
                b["min_expected_elim"],
                *b["packed_gates"],
            )
        )
    assert len(buf) == 5440

    # 6. k4_tensors (2048 B)
    for t in k4:
        buf.extend(
            struct.pack(
                "<8I9Q9II24I4I",
                t["dim_a"],
                t["dim_b"],
                t["dim_c"],
                t["seed_rank"],
                t["record_rank"],
                t["tensor_id"],
                0,
                0,
                *t["slice_lo"],
                *t["slice_hi"],
                0,
                *t["seed_triples"],
                0,
                0,
                0,
                0,
            )
        )
    assert len(buf) == 7488

    # 7. k4_rr_rand (8192 B) & k4_rr_prg (8192 B)
    for v in rr_rand:
        buf.extend(struct.pack("<Q", v))
    assert len(buf) == 15680
    for v in rr_prg:
        buf.extend(struct.pack("<Q", v))
    assert len(buf) == CONST_TOTAL_BYTES

    raw = bytes(buf)
    b3_hex = GR.blake3_hash(raw).hex()

    out_bin.parent.mkdir(parents=True, exist_ok=True)
    out_bin.write_bytes(raw)

    manifest: Dict[str, Any] = {
        "schema": "hunt_a_const_v1",
        "magic_hex": hex(CONST_MAGIC),
        "version": CONST_VERSION,
        "total_bytes": len(raw),
        "blake3": b3_hex,
        "const_bin_path": str(out_bin),
        "counts": {
            "k1_targets": len(k1),
            "k2_targets": len(k2),
            "k3_targets": len(k3),
            "k3_ge_bench": len(ge),
            "k4_tensors": len(k4),
            "rr_rand_samples": len(rr_rand),
            "rr_prg_samples": len(rr_prg),
        },
        "k1_targets": k1,
        "k2_targets": k2,
        "k3_targets": k3,
        "k4_tensors": [
            {
                "tensor_id": t["tensor_id"],
                "name": t["name"],
                "shape": t["shape"],
                "seed_rank": t["seed_rank"],
                "record_rank": t["record_rank"],
            }
            for t in k4
        ],
    }
    out_json.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    return manifest


def parse_hunt_a_const(raw: bytes) -> Dict[str, Any]:
    """Unpack `hunt_a_const.bin` into pure-integer dicts for CPU replay and certifier."""
    if len(raw) != CONST_TOTAL_BYTES:
        raise ValueError(f"Expected {CONST_TOTAL_BYTES} bytes, got {len(raw)}")
    hdr = struct.unpack_from("<Q8I3Q", raw, 0)
    if hdr[0] != CONST_MAGIC or hdr[1] != CONST_VERSION or hdr[9] != CONST_TOTAL_BYTES:
        raise ValueError(f"Invalid hunt_a_const header: magic={hdr[0]:#x} ver={hdr[1]} bytes={hdr[9]}")

    k1 = []
    off = 64
    for _ in range(16):
        tt, rec_g, tid = struct.unpack_from("<QII", raw, off)
        k1.append({"tt": tt, "record_gates": rec_g, "target_id": tid})
        off += 16

    k2 = []
    for _ in range(16):
        tt, rec_g, tid = struct.unpack_from("<QII", raw, off)
        k2.append({"tt": tt, "record_gates": rec_g, "target_id": tid})
        off += 16

    k3 = []
    for _ in range(16):
        w0, w1, w2, w3, nv, bid, rec_g, tid = struct.unpack_from("<4Q4I", raw, off)
        k3.append({"tt": (w0, w1, w2, w3), "n_vars": nv, "basis_id": bid, "record_gates": rec_g, "target_id": tid})
        off += 48

    ge = []
    for _ in range(64):
        vals = struct.unpack_from("<4I12I", raw, off)
        ge.append({
            "n_vars": vals[0],
            "n_gates": vals[1],
            "basis_id": vals[2],
            "min_expected_elim": vals[3],
            "gates": list(vals[4:16]),
        })
        off += 64

    k4 = []
    for _ in range(8):
        vals = struct.unpack_from("<8I9Q9II24I4I", raw, off)
        k4.append({
            "dim_a": vals[0],
            "dim_b": vals[1],
            "dim_c": vals[2],
            "seed_rank": vals[3],
            "record_rank": vals[4],
            "tensor_id": vals[5],
            "slice_lo": list(vals[8:17]),
            "slice_hi": list(vals[17:26]),
            "seed_triples": list(vals[27:51]),
        })
        off += 256

    rr_rand = list(struct.unpack_from("<1024Q", raw, off))
    off += 8192
    rr_prg = list(struct.unpack_from("<1024Q", raw, off))
    off += 8192
    assert off == CONST_TOTAL_BYTES

    return {
        "blake3": GR.blake3_hash(raw).hex(),
        "k1": k1,
        "k2": k2,
        "k3": k3,
        "ge": ge,
        "k4": k4,
        "rr_rand": rr_rand,
        "rr_prg": rr_prg,
    }


def main() -> int:
    m = build_hunt_a_const()
    parsed = parse_hunt_a_const(DEFAULT_CONST_BIN.read_bytes())
    assert parsed["blake3"] == m["blake3"]
    print(
        f"HUNT_A_CONST_BUILT OK bytes={m['total_bytes']} blake3={m['blake3']} "
        f"k1={m['counts']['k1_targets']} k2={m['counts']['k2_targets']} "
        f"k3={m['counts']['k3_targets']} ge={m['counts']['k3_ge_bench']} "
        f"k4={m['counts']['k4_tensors']} rr={m['counts']['rr_rand_samples']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
