"""Pure-Integer Constant Buffer Builder & Shared Codec for Round-4 Slot-2 (`hunts_r3/silicon_native`).

Builds `E:\\math-big-bang-v2\\hunts_r3\\const\\r3_silicon_native_const.bin` (`8,192 B` exact,
64-byte aligned, `CONST_VERSION = 3`) and `r3_silicon_native_const_manifest.json`.

Round-4 Upgrades:
  * Adds `order4_bank[128]` (`uint32_t[128]`, exact 32-bit packed 4x4 Cayley tables): 128
    pairwise non-isomorphic, non-degenerate order-4 magmas (groups Z_4 & Z_2^2, affine F_4
    & Z_4 medial magmas, non-group semigroups, direct products including the order-4 central
    groupoid, Latin squares / quasigroups / loops, shelves / quandles, idempotent /
    commutative / involutive magmas, and signature-diversity-maximizing ETP-hard magmas)
    right alongside `order3_bank[128]` so GPU Track 1 screens out BOTH trivial n=3 AND
    trivial n=4 countermodels on-device and actively hunts true sharp n >= 5 separations!
  * Adds curated `etp_law_pool[64]` (`uint64_t[64]`): 64 canonical, non-trivial, non-singleton
    ETP-style magma equations (2-3 variables, 2-5 ops, verified non-degenerate finite models)
    for both `eq_1a` (deep >= 6-step proofs) and `eq_1b` (sharp n >= 5..8 separations).
  * Extends Sub-Track 2 with FULL 7-variable Boolean function support (`bool7`, 128-bit truth
    tables `(tt_lo, tt_hi)`, up to `s <= 16` gates, exact 7-stage Fast Mobius ANF, exact
    128-point signed integer FWHT & Wiener-Khinchin AC) alongside `bool6` (`s <= 14`).
  * Graduates Sub-Track 3 to 6 genuinely hard cryptographic / ISA bit-slice synthesis targets
    plus 2 fast regression guards (`branchless_avg_floor_u64` + `morton_interleave_4`):
      0: aes_xtime8               (W=8,  in=8,  1-var: AES GF(2^8) mul by x mod 0x11b)
      1: popcount8                (W=32, in=8,  1-var: exact 8-bit Hamming weight 0..8)
      2: gf16_mul                 (W=8,  in=4,  2-var: GF(2^4) multiply mod x^4+x+1)
      3: sat_add_u8               (W=16, in=8,  2-var: branchless saturating min(x+y, 255))
      4: branchless_avg_floor_u64 (W=64, in=64, 2-var: regression guard floor((x+y)/2))
      5: ctz4                     (W=8,  in=4,  1-var: branchless 4-bit trailing zeros 0..4)
      6: morton_interleave_4      (W=8,  in=8,  2-var: regression guard Morton Z-order 4+4)
      7: sbox4_present_bit0       (W=8,  in=4,  1-var: PRESENT 4-bit S-box LSB bit-slice)

Strictly ZERO floating-point literals, types, `/` division, or `math`/`random` float APIs.
"""

from __future__ import annotations

import argparse
import itertools
import json
import struct
import sys
from pathlib import Path
from typing import Any, Dict, List, Sequence, Set, Tuple, Union

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import verify_v3  # noqa: E402

MASK16: int = 0xFFFF
MASK32: int = 0xFFFFFFFF
MASK64: int = 0xFFFFFFFFFFFFFFFF

CONST_MAGIC: int = 0x52334E4154495601  # "R3NATIV\x01"
CONST_VERSION: int = 3
CONST_TOTAL_BYTES: int = 8192
N_ORDER3_BANK: int = 128
N_ORDER4_BANK: int = 128
N_ETP_LAW_POOL: int = 64
N_BV_TARGETS: int = 8
MAX_BV_INSTS: int = 12
MAX_BOOL6_GATES: int = 14
MAX_BOOL7_GATES: int = 16

DEFAULT_CONST_DIR: Path = Path(r"E:\math-big-bang-v2\hunts_r3\const")
DEFAULT_CONST_BIN: Path = DEFAULT_CONST_DIR.joinpath("r3_silicon_native_const.bin")
DEFAULT_CONST_MANIFEST: Path = DEFAULT_CONST_DIR.joinpath("r3_silicon_native_const_manifest.json")

# Sub-Track 2: Boolean circuit basis (0..4) shared by bool6 & bool7
BOOL_OP_AND: int = 0
BOOL_OP_XOR: int = 1
BOOL_OP_OR: int = 2
BOOL_OP_NAND: int = 3
BOOL_OP_XNOR: int = 4
BOOL_OP_NAMES: Tuple[str, ...] = ("AND", "XOR", "OR", "NAND", "XNOR")
BOOL_OP_SYMS: Tuple[str, ...] = ("&", "^", "|", "~&", "~^")
BOOL_OP_IS_NL: Tuple[int, ...] = (1, 0, 1, 1, 0)

BOOL6_VAR_TT: Tuple[int, ...] = (
    0xAAAAAAAAAAAAAAAA,
    0xCCCCCCCCCCCCCCCC,
    0xF0F0F0F0F0F0F0F0,
    0xFF00FF00FF00FF00,
    0xFFFF0000FFFF0000,
    0xFFFFFFFF00000000,
)

BOOL7_VAR_TT: Tuple[Tuple[int, int], ...] = (
    (0xAAAAAAAAAAAAAAAA, 0xAAAAAAAAAAAAAAAA),
    (0xCCCCCCCCCCCCCCCC, 0xCCCCCCCCCCCCCCCC),
    (0xF0F0F0F0F0F0F0F0, 0xF0F0F0F0F0F0F0F0),
    (0xFF00FF00FF00FF00, 0xFF00FF00FF00FF00),
    (0xFFFF0000FFFF0000, 0xFFFF0000FFFF0000),
    (0xFFFFFFFF00000000, 0xFFFFFFFF00000000),
    (0x0000000000000000, 0xFFFFFFFFFFFFFFFF),
)

# Sub-Track 3: Fixed-Target Minimal Bit-Circuit Superoptimizer ISA (0..9)
# Wires 0..3 are inputs: 0 = x, 1 = y, 2 = 0 (const zero), 3 = 1 (const one)
# Instructions 0..11 write wires 4..15 (exact 4-bit wire index in code12!).
BV_OP_ADD: int = 0
BV_OP_SUB: int = 1
BV_OP_MUL: int = 2
BV_OP_XOR: int = 3
BV_OP_AND: int = 4
BV_OP_OR: int = 5
BV_OP_NOT: int = 6
BV_OP_SHL: int = 7
BV_OP_SHR: int = 8
BV_OP_CLMUL: int = 9
BV_OP_COUNT: int = 10

BV_OP_NAMES: Tuple[str, ...] = (
    "ADD", "SUB", "MUL", "XOR", "AND", "OR", "NOT", "SHL", "SHR", "CLMUL"
)
BV_OP_SYMS: Tuple[str, ...] = (
    "+", "-", "*", "^", "&", "|", "~", "<<", ">>", "clmul"
)
BV_OP_IS_CARRY: Tuple[int, ...] = (1, 1, 1, 0, 0, 0, 0, 0, 0, 0)
BV_OP_IS_COMM: Tuple[int, ...] = (1, 0, 1, 1, 1, 1, 0, 0, 0, 1)

PRESENT_SBOX4: Tuple[int, ...] = (
    0xC, 0x5, 0x6, 0xB, 0x9, 0x0, 0xA, 0xD,
    0x3, 0xE, 0xF, 0x8, 0x4, 0x7, 0x1, 0x2,
)

BV_TARGET_SPECS: Tuple[Dict[str, Any], ...] = (
    {
        "id": 0,
        "name": "aes_xtime8",
        "width": 8,
        "in_width": 8,
        "out_mask": 0xFF,
        "in_mask": 0xFF,
        "n_vars": 1,
        "desc": "branchless AES GF(2^8) multiply by x mod 0x11b ((x<<1) ^ (0x1b if x&0x80 else 0))",
    },
    {
        "id": 1,
        "name": "popcount8",
        "width": 32,
        "in_width": 8,
        "out_mask": MASK32,
        "in_mask": 0xFF,
        "n_vars": 1,
        "desc": "exact 8-bit Hamming weight popcount(x & 0xFF) in 0..8 at W=32 arithmetic",
    },
    {
        "id": 2,
        "name": "gf16_mul",
        "width": 8,
        "in_width": 4,
        "out_mask": 0xFF,
        "in_mask": 0x0F,
        "n_vars": 2,
        "desc": "cryptographic GF(2^4) multiplication (x * y) mod (x^4 + x + 1 = 0x13) on 4-bit inputs",
    },
    {
        "id": 3,
        "name": "sat_add_u8",
        "width": 16,
        "in_width": 8,
        "out_mask": 0xFFFF,
        "in_mask": 0xFF,
        "n_vars": 2,
        "desc": "branchless saturating unsigned 8-bit addition min(x_u8 + y_u8, 255) in W=16 arithmetic",
    },
    {
        "id": 4,
        "name": "branchless_avg_floor_u64",
        "width": 64,
        "in_width": 64,
        "out_mask": MASK64,
        "in_mask": MASK64,
        "n_vars": 2,
        "desc": "regression guard: overflow-free floor((x + y) / 2) across full W=64 unsigned ints",
    },
    {
        "id": 5,
        "name": "ctz4",
        "width": 8,
        "in_width": 4,
        "out_mask": 0xFF,
        "in_mask": 0x0F,
        "n_vars": 1,
        "desc": "branchless 4-bit count trailing zeros (4 if x==0 else ctz(x & 0xF))",
    },
    {
        "id": 6,
        "name": "morton_interleave_4",
        "width": 8,
        "in_width": 8,
        "out_mask": 0xFF,
        "in_mask": 0xFF,
        "n_vars": 2,
        "desc": "regression guard: Morton Z-order interleave of low 4 bits of x (even) and y (odd) into 8b",
    },
    {
        "id": 7,
        "name": "sbox4_present_bit0",
        "width": 8,
        "in_width": 4,
        "out_mask": 0xFF,
        "in_mask": 0x0F,
        "n_vars": 1,
        "desc": "cryptographic bit-slice: PRESENT cipher 4-bit S-box LSB (x0 ^ x2 ^ x3 ^ (x1 & x2))",
    },
)

AstNode = Union[int, Tuple[str, Any, Any]]


# ---------------------------------------------------------------------------
# Pure-Integer SplitMix64 PRNG
# ---------------------------------------------------------------------------

def sm64_mix(z: int) -> int:
    z &= MASK64
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
    return (z ^ (z >> 31)) & MASK64


def sm64_next(state: int) -> Tuple[int, int]:
    st = (state + 0x9E3779B97F4A7C15) & MASK64
    return st, sm64_mix(st)


# ---------------------------------------------------------------------------
# Sub-Track 1: Pure Combinatorial Binary Tree Skeletons & Magma Equation Codec
# ---------------------------------------------------------------------------

def _enum_shapes_exact(max_depth: int, max_ops: int) -> List[Tuple[int, int, Tuple[int, ...]]]:
    """Enumerate ALL unlabeled binary trees of depth <= max_depth and 0 <= ops <= max_ops."""
    by_depth: List[List[Tuple[int, int, Tuple[int, ...]]]] = [[] for _ in range(max_depth + 1)]
    by_depth[0].append((0, 0, (0,)))
    for d in range(1, max_depth + 1):
        seen_d: Set[Tuple[int, ...]] = set()
        prev = [t for dd in range(d) for t in by_depth[dd]]
        for lo, ld, lr in prev:
            for ro, rd, rr in prev:
                if max(ld, rd) + 1 != d:
                    continue
                tot_ops = lo + ro + 1
                if tot_ops > max_ops:
                    continue
                rpn = lr + rr + (3,)
                if rpn not in seen_d:
                    seen_d.add(rpn)
                    by_depth[d].append((tot_ops, d, rpn))
    all_shapes = [item for grp in by_depth for item in grp]
    all_shapes.sort(key=lambda x: (x[0], x[1], x[2]))
    return all_shapes


def _rpn_to_shape_u32(ops: int, depth: int, rpn: Sequence[int]) -> int:
    val = 0
    for i, tok in enumerate(rpn):
        val |= (tok & 3) << (i << 1)
    val |= (len(rpn) & 15) << 22
    val |= (ops & 7) << 26
    val |= (depth & 7) << 29
    return val & MASK32


def _mirror_rpn_skeleton(rpn: Sequence[int]) -> Tuple[int, ...]:
    stk: List[Tuple[int, ...]] = []
    for tok in rpn:
        if tok == 0:
            stk.append((0,))
        else:
            b = stk.pop()
            a = stk.pop()
            stk.append(b + a + (3,))
    assert len(stk) == 1
    return stk[0]


def build_tree_shape_tables() -> Tuple[List[int], List[int], List[int], List[int]]:
    """Build exact 21-shape table (depth <= 3, ops <= 5), mirror index map, and k-group slices."""
    shapes = _enum_shapes_exact(3, 5)
    assert len(shapes) == 21, f"Expected 21 shapes, got {len(shapes)}"
    rpn_to_idx: Dict[Tuple[int, ...], int] = {s[2]: i for i, s in enumerate(shapes)}
    shape_u32s: List[int] = [_rpn_to_shape_u32(o, d, r) for (o, d, r) in shapes]
    mirror_idx: List[int] = [rpn_to_idx[_mirror_rpn_skeleton(r)] for (_, _, r) in shapes]

    group_off = [0] * 8
    group_cnt = [0] * 8
    cur = 0
    for k in range(6):
        cnt = sum(1 for (o, _, _) in shapes if o == k)
        group_off[k] = cur
        group_cnt[k] = cnt
        cur += cnt
    assert cur == 21
    return shape_u32s, mirror_idx, group_off, group_cnt


def term_to_ast(term_u32: int) -> AstNode:
    length = (term_u32 >> 22) & 15
    stk: List[AstNode] = []
    for i in range(length):
        tok = (term_u32 >> (i << 1)) & 3
        if tok < 3:
            stk.append(tok)
        else:
            if len(stk) < 2:
                raise ValueError(f"Malformed RPN term 0x{term_u32:08x}")
            b = stk.pop()
            a = stk.pop()
            stk.append(("*", a, b))
    if len(stk) != 1:
        raise ValueError(f"Malformed RPN stack depth {len(stk)} for term 0x{term_u32:08x}")
    return stk[0]


def ast_to_term(node: AstNode) -> int:
    toks: List[int] = []
    vm = 0

    def _emit(nd: AstNode) -> int:
        nonlocal vm
        if isinstance(nd, int):
            toks.append(nd & 3)
            vm |= 1 << (nd & 3)
            return 0
        _, a, b = nd
        oa = _emit(a)
        ob = _emit(b)
        toks.append(3)
        return oa + ob + 1

    ops = _emit(node)
    length = len(toks)
    if ops > 5 or length > 11:
        raise ValueError(f"Term exceeds 5 ops: ops={ops}, len={length}")
    val = 0
    for i, t in enumerate(toks):
        val |= (t & 3) << (i << 1)
    val |= (length & 15) << 22
    val |= (ops & 7) << 26
    val |= (vm & 7) << 29
    return val & MASK32


def ast_depth(node: AstNode) -> int:
    if isinstance(node, int):
        return 0
    _, a, b = node
    da = ast_depth(a)
    db = ast_depth(b)
    return 1 + (da if da >= db else db)


def ast_ops(node: AstNode) -> int:
    if isinstance(node, int):
        return 0
    _, a, b = node
    return 1 + ast_ops(a) + ast_ops(b)


def var_norm_pair(lhs: int, rhs: int) -> Tuple[int, int]:
    """Normalize variables in (lhs, rhs) by first appearance to {0, 1, 2}."""
    vmap = [3, 3, 3]
    nxt = 0

    def _norm_one(t: int) -> int:
        nonlocal nxt
        length = (t >> 22) & 15
        out = t & 0x1FC00000
        vm = 0
        for i in range(length):
            tok = (t >> (i << 1)) & 3
            if tok < 3:
                m = vmap[tok]
                if m == 3:
                    m = nxt
                    nxt += 1
                    vmap[tok] = m
                tok = m
                vm |= 1 << tok
            out |= tok << (i << 1)
        out |= (vm & 7) << 29
        return out & MASK32

    nl = _norm_one(lhs)
    nr = _norm_one(rhs)
    return nl, nr


def canon_eq(lhs: int, rhs: int) -> int:
    """Canonical uint64_t equation: variable-normalized and lexicographically oriented."""
    l1, r1 = var_norm_pair(lhs, rhs)
    e1 = (l1 & MASK32) | ((r1 & MASK32) << 32)
    l2, r2 = var_norm_pair(rhs, lhs)
    e2 = (l2 & MASK32) | ((r2 & MASK32) << 32)
    return e1 if e1 <= e2 else e2


def mirror_term(term_u32: int, shape_u32s: Sequence[int], mirror_idx: Sequence[int]) -> int:
    length = (term_u32 >> 22) & 15
    skel = term_u32 & 0x1FC00000
    leaves: List[int] = []
    for i in range(length):
        tok = (term_u32 >> (i << 1)) & 3
        if tok == 3:
            skel |= 3 << (i << 1)
        else:
            leaves.append(tok)
    s_found = -1
    for idx in range(21):
        if (shape_u32s[idx] & 0x1FFFFFFF) == skel:
            s_found = idx
            break
    if s_found < 0:
        def _m(nd: AstNode) -> AstNode:
            if isinstance(nd, int):
                return nd
            return ("*", _m(nd[2]), _m(nd[1]))
        return ast_to_term(_m(term_to_ast(term_u32)))
    ms = shape_u32s[mirror_idx[s_found]]
    out = ms & 0x1FC00000
    vm = 0
    li = len(leaves) - 1
    for i in range(length):
        tok = (ms >> (i << 1)) & 3
        if tok == 3:
            out |= 3 << (i << 1)
        else:
            v = leaves[li]
            li -= 1
            out |= (v & 3) << (i << 1)
            vm |= 1 << v
    out |= (vm & 7) << 29
    return out & MASK32


def mirror_eq(eq_u64: int, shape_u32s: Sequence[int], mirror_idx: Sequence[int]) -> int:
    lhs = eq_u64 & MASK32
    rhs = (eq_u64 >> 32) & MASK32
    return canon_eq(
        mirror_term(lhs, shape_u32s, mirror_idx),
        mirror_term(rhs, shape_u32s, mirror_idx),
    )


def subst_term_vars(term_u32: int, s0: int, s1: int, s2: int) -> int:
    smap = (s0, s1, s2)
    length = (term_u32 >> 22) & 15
    out = term_u32 & 0x1FC00000
    vm = 0
    for i in range(length):
        tok = (term_u32 >> (i << 1)) & 3
        if tok < 3:
            tok = smap[tok]
            vm |= 1 << tok
        out |= tok << (i << 1)
    out |= (vm & 7) << 29
    return out & MASK32


def is_var_specialization(eq1_u64: int, eq2_u64: int) -> bool:
    """True iff some variable-to-variable map sigma: {x,y,z}->{x,y,z} makes canon(sigma(eq1)) == eq2."""
    l1 = eq1_u64 & MASK32
    r1 = (eq1_u64 >> 32) & MASK32
    c2 = canon_eq(eq2_u64 & MASK32, (eq2_u64 >> 32) & MASK32)
    for s0 in range(3):
        for s1 in range(3):
            for s2 in range(3):
                sl = subst_term_vars(l1, s0, s1, s2)
                sr = subst_term_vars(r1, s0, s1, s2)
                if canon_eq(sl, sr) == c2:
                    return True
    return False


def eq_num_vars(eq_u64: int) -> int:
    vm = ((eq_u64 >> 29) & 7) | ((eq_u64 >> 61) & 7)
    if vm & 4:
        return 3
    if vm & 2:
        return 2
    return 1


def eq_total_ops(eq_u64: int) -> int:
    ol = (eq_u64 >> 26) & 7
    orr = (eq_u64 >> 58) & 7
    return ol + orr


def format_ast(node: AstNode) -> str:
    names = ("x", "y", "z")
    if isinstance(node, int):
        return names[node]
    return f"({format_ast(node[1])} * {format_ast(node[2])})"


def format_eq(eq_u64: int) -> str:
    lhs = eq_u64 & MASK32
    rhs = (eq_u64 >> 32) & MASK32
    return f"{format_ast(term_to_ast(lhs))} = {format_ast(term_to_ast(rhs))}"


def eval_term_magma(term_u32: int, tbl8: Sequence[int], x: int, y: int, z: int) -> int:
    length = (term_u32 >> 22) & 15
    stk = 0
    for i in range(length):
        tok = (term_u32 >> (i << 1)) & 3
        if tok == 0:
            stk = ((stk << 3) | x) & MASK32
        elif tok == 1:
            stk = ((stk << 3) | y) & MASK32
        elif tok == 2:
            stk = ((stk << 3) | z) & MASK32
        else:
            b = stk & 7
            a = (stk >> 3) & 7
            c = (tbl8[a] >> (b << 2)) & 7
            stk = (((stk >> 3) & ~7) | c) & MASK32
    return stk & 7


def is_magma_nondegenerate(tbl8: Sequence[int], n: int) -> bool:
    """True iff Cayley table is NOT constant, NOT left-projection (a*b=a), NOT right-projection (a*b=b)."""
    c0 = tbl8[0] & 7
    all_const = True
    all_left = True
    all_right = True
    for a in range(n):
        row = tbl8[a]
        for b in range(n):
            v = (row >> (b << 2)) & 7
            if v != c0:
                all_const = False
            if v != a:
                all_left = False
            if v != b:
                all_right = False
    return (not all_const) and (not all_left) and (not all_right)


def check_magma_eq(eq_u64: int, tbl8: Sequence[int], n: int) -> Tuple[bool, Tuple[int, int, int]]:
    """Exhaustively check whether magma `tbl8` of order `n` satisfies `eq_u64`."""
    lhs = eq_u64 & MASK32
    rhs = (eq_u64 >> 32) & MASK32
    nv = eq_num_vars(eq_u64)
    ny = n if nv >= 2 else 1
    nz = n if nv >= 3 else 1
    for x in range(n):
        for y in range(ny):
            for z in range(nz):
                if eval_term_magma(lhs, tbl8, x, y, z) != eval_term_magma(rhs, tbl8, x, y, z):
                    return False, (x, y, z)
    return True, (0, 0, 0)


# ---------------------------------------------------------------------------
# Sub-Track 1B: Exact 18-Bit Order-3 Magma Bank (`order3_bank[128]`)
# ---------------------------------------------------------------------------

def pack_order3_m18(t9: Sequence[int]) -> int:
    """Pack 3x3 Cayley table `t9[a*3 + b] in {0,1,2}` into 18-bit uint32."""
    val = 0
    for i in range(9):
        val |= (int(t9[i]) & 3) << (i << 1)
    return val & MASK32


def unpack_order3_m18_to_tbl8(m18: int) -> List[int]:
    """Expand 18-bit order-3 magma to standard 8-word nibble-row `tbl8`."""
    tbl = [0] * 8
    for a in range(3):
        row = 0
        for b in range(3):
            v = (m18 >> ((a * 3 + b) << 1)) & 3
            row |= v << (b << 2)
        tbl[a] = row
    return tbl


def eval_term_m3(term_u32: int, m18: int, x: int, y: int, z: int) -> int:
    length = (term_u32 >> 22) & 15
    stk = 0
    for i in range(length):
        tok = (term_u32 >> (i << 1)) & 3
        if tok == 0:
            stk = ((stk << 2) | x) & MASK32
        elif tok == 1:
            stk = ((stk << 2) | y) & MASK32
        elif tok == 2:
            stk = ((stk << 2) | z) & MASK32
        else:
            b = stk & 3
            a = (stk >> 2) & 3
            c = (m18 >> ((a * 3 + b) << 1)) & 3
            stk = (((stk >> 2) & ~3) | c) & MASK32
    return stk & 3


def enum_order3_iso_classes() -> List[Tuple[int, ...]]:
    """Enumerate ALL 3,330 S_3-canonical isomorphism classes covering all 19,683 order-3 magmas."""
    perms = list(itertools.permutations((0, 1, 2)))
    inv_p: List[Tuple[int, int, int]] = []
    for p in perms:
        inv = [0, 0, 0]
        for i, v in enumerate(p):
            inv[v] = i
        inv_p.append((inv[0], inv[1], inv[2]))

    canon: List[Tuple[int, ...]] = []
    for code in range(19683):
        t = [0] * 9
        c = code
        for i in range(9):
            t[i] = c % 3
            c //= 3
        is_min = True
        for pi in range(1, 6):
            p = perms[pi]
            ip = inv_p[pi]
            val = 0
            mult = 1
            for a in range(3):
                pa = ip[a] * 3
                for b in range(3):
                    val += p[t[pa + ip[b]]] * mult
                    mult *= 3
            if val < code:
                is_min = False
                break
        if is_min:
            canon.append(tuple(t))
    assert len(canon) == 3330, f"Expected 3330 order-3 iso classes, got {len(canon)}"
    return canon


def _is_order3_assoc(t: Sequence[int]) -> bool:
    for a in range(3):
        for b in range(3):
            ab = t[a * 3 + b]
            for c in range(3):
                if t[ab * 3 + c] != t[a * 3 + t[b * 3 + c]]:
                    return False
    return True


def _is_order3_latin(t: Sequence[int]) -> bool:
    for a in range(3):
        rm = (1 << t[a * 3]) | (1 << t[a * 3 + 1]) | (1 << t[a * 3 + 2])
        cm = (1 << t[a]) | (1 << t[3 + a]) | (1 << t[6 + a])
        if rm != 7 or cm != 7:
            return False
    return True


def _is_order3_idemp(t: Sequence[int]) -> bool:
    return t[0] == 0 and t[4] == 1 and t[8] == 2


def _is_order3_comm(t: Sequence[int]) -> bool:
    return t[1] == t[3] and t[2] == t[6] and t[5] == t[7]


def _is_order3_medial(t: Sequence[int]) -> bool:
    for a in range(3):
        for b in range(3):
            ab = t[a * 3 + b]
            for c in range(3):
                ac = t[a * 3 + c]
                for d in range(3):
                    if t[ab * 3 + t[c * 3 + d]] != t[ac * 3 + t[b * 3 + d]]:
                        return False
    return True


def _is_order3_nondeg(t: Sequence[int]) -> bool:
    c0 = t[0]
    all_c = all(v == c0 for v in t)
    all_l = all(t[a * 3 + b] == a for a in range(3) for b in range(3))
    all_r = all(t[a * 3 + b] == b for a in range(3) for b in range(3))
    return (not all_c) and (not all_l) and (not all_r)


def build_order3_diverse_bank() -> List[int]:
    """Select 128 maximally diverse non-isomorphic order-3 magmas (pure combinatorial strata)."""
    iso = enum_order3_iso_classes()
    picked: List[Tuple[int, ...]] = []
    seen: Set[Tuple[int, ...]] = set()

    def _add(t: Tuple[int, ...]) -> None:
        if t not in seen and len(picked) < N_ORDER3_BANK:
            seen.add(t)
            picked.append(t)

    nondeg = [t for t in iso if _is_order3_nondeg(t)]

    # Stratum 1: ALL 21 non-degenerate order-3 semigroups (associative)
    for t in nondeg:
        if _is_order3_assoc(t):
            _add(t)
    # Stratum 2: ALL 5 order-3 Latin squares (quasigroups / loops / Steiner)
    for t in nondeg:
        if _is_order3_latin(t):
            _add(t)
    # Stratum 3: Diverse medial magmas (up to 18)
    meds = [t for t in nondeg if t not in seen and _is_order3_medial(t)]
    st = 0x52334F3342414E4B
    for _k in range(min(18, len(meds))):
        st, r = sm64_next(st)
        _add(meds[r % len(meds)])
    # Stratum 4: Diverse idempotent magmas (up to 24)
    idemps = [t for t in nondeg if t not in seen and _is_order3_idemp(t)]
    for k in range(min(24, len(idemps))):
        idx = (k * len(idemps)) // max(1, min(24, len(idemps)))
        _add(idemps[idx])
    # Stratum 5: Diverse commutative magmas (up to 24)
    comms = [t for t in nondeg if t not in seen and _is_order3_comm(t)]
    for k in range(min(24, len(comms))):
        idx = (k * len(comms)) // max(1, min(24, len(comms)))
        _add(comms[idx])
    # Stratum 6: Uniformly stratified sampling across remaining 3,330 iso classes
    rem = [t for t in nondeg if t not in seen]
    while len(picked) < N_ORDER3_BANK and rem:
        st, r = sm64_next(st)
        idx = r % len(rem)
        _add(rem[idx])
        rem[idx] = rem[-1]
        rem.pop()

    assert len(picked) == N_ORDER3_BANK
    return [pack_order3_m18(t) for t in picked]


# ---------------------------------------------------------------------------
# Sub-Track 1B: Exact 32-Bit Order-4 Magma Bank (`order4_bank[128]`) &
#               Curated ETP-Hard Law Pool (`etp_law_pool[64]`)
# ---------------------------------------------------------------------------

_F4_MUL: Tuple[Tuple[int, ...], ...] = (
    (0, 0, 0, 0),
    (0, 1, 2, 3),
    (0, 2, 3, 1),
    (0, 3, 1, 2),
)

_S4_PERMS: Tuple[Tuple[int, ...], ...] = tuple(itertools.permutations((0, 1, 2, 3)))
_S4_INV: Tuple[Tuple[int, ...], ...] = tuple(
    tuple(p.index(i) for i in range(4)) for p in _S4_PERMS
)


def pack_order4_m32(t16: Sequence[int]) -> int:
    """Pack 4x4 Cayley table `t16[(a<<2)|b] in {0,1,2,3}` into exact 32-bit uint32."""
    val = 0
    for i in range(16):
        val |= (int(t16[i]) & 3) << (i << 1)
    return val & MASK32


def unpack_order4_m32_to_tbl8(m32: int) -> List[int]:
    """Expand 32-bit order-4 magma to standard 8-word nibble-row `tbl8`."""
    tbl = [0] * 8
    for a in range(4):
        row = 0
        for b in range(4):
            v = (m32 >> (((a << 2) | b) << 1)) & 3
            row |= v << (b << 2)
        tbl[a] = row
    return tbl


def eval_term_m4(term_u32: int, m32: int, x: int, y: int, z: int) -> int:
    length = (term_u32 >> 22) & 15
    stk = 0
    for i in range(length):
        tok = (term_u32 >> (i << 1)) & 3
        if tok == 0:
            stk = ((stk << 2) | x) & MASK32
        elif tok == 1:
            stk = ((stk << 2) | y) & MASK32
        elif tok == 2:
            stk = ((stk << 2) | z) & MASK32
        else:
            b = stk & 3
            a = (stk >> 2) & 3
            c = (m32 >> (((a << 2) | b) << 1)) & 3
            stk = (((stk >> 2) & ~3) | c) & MASK32
    return stk & 3


def magma4_sat_eq(m32: int, eq_u64: int) -> bool:
    lhs = eq_u64 & MASK32
    rhs = (eq_u64 >> 32) & MASK32
    nv = eq_num_vars(eq_u64)
    ny = 4 if nv >= 2 else 1
    nz = 4 if nv >= 3 else 1
    for x in range(4):
        for y in range(ny):
            for z in range(nz):
                if eval_term_m4(lhs, m32, x, y, z) != eval_term_m4(rhs, m32, x, y, z):
                    return False
    return True


def _is_order4_nondeg(t16: Sequence[int]) -> bool:
    c0 = t16[0]
    all_c = True
    all_l = True
    all_r = True
    for a in range(4):
        ra = a << 2
        for b in range(4):
            v = t16[ra | b]
            if v != c0:
                all_c = False
            if v != a:
                all_l = False
            if v != b:
                all_r = False
    return (not all_c) and (not all_l) and (not all_r)


def _canon_order4_m32(t16: Sequence[int]) -> int:
    """Return canonical minimal packed 32-bit representative across all 24 S_4 isomorphisms."""
    best = MASK32
    for pi in range(24):
        p = _S4_PERMS[pi]
        ip = _S4_INV[pi]
        val = 0
        for a in range(4):
            pa = ip[a] << 2
            ra = a << 2
            for b in range(4):
                v = p[t16[pa | ip[b]]]
                val |= v << ((ra | b) << 1)
        if val < best:
            best = val
    return best & MASK32


def _enum_order4_latin_squares(limit: int = 32) -> List[Tuple[int, ...]]:
    """Backtrack-generate canonical non-isomorphic order-4 Latin squares (quasigroups)."""
    found: List[Tuple[int, ...]] = []
    seen_iso: Set[int] = set()
    grid = [0] * 16
    row_m = [0, 0, 0, 0]
    col_m = [0, 0, 0, 0]

    def _bt(pos: int) -> None:
        if len(found) >= limit:
            return
        if pos == 16:
            t = tuple(grid)
            cm = _canon_order4_m32(t)
            if cm not in seen_iso:
                seen_iso.add(cm)
                found.append(t)
            return
        a = pos >> 2
        b = pos & 3
        used = row_m[a] | col_m[b]
        for v in range(4):
            bit = 1 << v
            if used & bit:
                continue
            grid[pos] = v
            row_m[a] |= bit
            col_m[b] |= bit
            _bt(pos + 1)
            row_m[a] ^= bit
            col_m[b] ^= bit
            if len(found) >= limit:
                return

    _bt(0)
    return found


def build_etp_hard_law_pool(
    shape_u32s: Sequence[int],
    mirror_idx: Sequence[int],
    order3_bank: Sequence[int],
) -> List[int]:
    """Build 64 canonical, non-trivial, non-singleton ETP-style magma equations (2-3 vars, 2-5 ops)."""
    x: AstNode = 0
    y: AstNode = 1
    z: AstNode = 2

    def m(a: AstNode, b: AstNode) -> AstNode:
        return ("*", a, b)

    # Rich universal-algebra & ETP-style equation catalog (all depth <= 3, ops/side <= 4, 2-3 vars!)
    raw_pairs: List[Tuple[AstNode, AstNode]] = [
        # 1. Semigroup / flexibility / alternativity / Moufang / Bol / medial
        (m(m(x, y), z), m(x, m(y, z))),                     # Associativity
        (m(m(x, y), x), m(x, m(y, x))),                     # Flexibility
        (m(x, m(y, z)), m(m(x, y), m(x, z))),               # Left self-distributivity (left shelf)
        (m(m(x, y), z), m(m(x, z), m(y, z))),               # Right self-distributivity (right shelf)
        (m(m(x, x), y), m(x, m(x, y))),                     # Left alternativity
        (m(m(x, y), y), m(x, m(y, y))),                     # Right alternativity
        (m(m(x, y), m(z, x)), m(m(x, z), m(y, x))),         # 3-var medial/entropic
        (m(m(x, y), m(z, y)), m(m(x, z), m(y, y))),         # Right-square medial
        (m(m(x, y), m(y, z)), m(m(x, y), m(z, y))),         # Overlapping medial
        (m(x, m(y, m(x, z))), m(m(m(x, y), x), z)),         # Left Moufang (3-var)
        (m(m(m(x, y), z), y), m(x, m(y, m(z, y)))),         # Right Moufang (3-var)
        (m(m(x, m(y, z)), x), m(m(x, y), m(z, x))),         # Middle Moufang (3-var)
        # 2. Central groupoids, Ward quasigroups, Abel-Grassmann, permutative laws
        (m(m(x, y), m(y, z)), y),                           # Central groupoid (ETP 168! Non-trivial at n=k^2!)
        (m(m(x, y), m(z, y)), m(x, z)),                     # Right Ward quasigroup / division law
        (m(m(x, y), m(x, z)), m(y, z)),                     # Left Ward quasigroup / subtraction law
        (m(m(x, y), z), m(m(x, z), y)),                     # Right-commutative / permutative
        (m(x, m(y, z)), m(y, m(x, z))),                     # Left-commutative
        (m(m(x, y), z), m(m(z, y), x)),                     # Abel-Grassmann (AG-groupoid)
        (m(m(x, y), z), m(z, m(y, x))),                     # Anti-associative / reverse-assoc
        (m(x, m(y, z)), m(m(z, y), x)),                     # Reverse-left-assoc
        # 3. Involutive / Steiner / quasigroup / Tarski / implication laws
        (m(x, m(x, y)), y),                                 # Left involution / Steiner
        (m(m(x, y), y), x),                                 # Right involution
        (m(m(x, y), x), y),                                 # Semisymmetric quasigroup
        (m(x, m(y, x)), y),                                 # Right-semisymmetric quasigroup
        (m(m(x, y), y), m(m(y, x), x)),                     # Implication / Hilbert-Tarski algebra
        (m(x, m(y, x)), m(y, m(x, y))),                     # Commuting middle product
        (m(x, m(x, y)), m(y, m(y, x))),                     # Symmetric left involution
        (m(m(x, y), m(y, x)), x),                           # Symmetric absorption (ETP)
        (m(m(x, y), m(x, y)), m(x, y)),                     # Product-idempotence
        (m(m(x, x), m(y, y)), m(m(x, y), m(x, y))),         # Square-endomorphism
        (m(x, m(x, m(x, y))), y),                           # Order-3 left cycle
        (m(m(m(x, y), y), y), x),                           # Order-3 right cycle
        (m(m(x, m(x, y)), y), x),                           # Nested order-2-3 quasigroup
        (m(x, m(y, m(x, y))), x),                           # ETP 2-var 3-op law
        (m(m(x, y), m(x, m(y, x))), x),                     # ETP 2-var 4-op law
        (m(x, m(m(y, x), y)), x),                           # ETP absorption-like
        (m(m(m(x, y), x), y), x),                           # ETP 2-var 3-op
        (m(x, m(y, m(y, x))), x),                           # ETP symmetric cycle
        (m(m(m(x, x), y), y), x),                           # Double-square involution
        (m(x, m(y, m(y, y))), x),                           # Cube-neutral right
        (m(m(x, m(y, y)), y), x),                           # Right-cube involution
        (m(x, m(m(x, y), x)), y),                           # ETP 1485-family
        (m(m(x, m(y, x)), m(y, x)), x),                     # ETP 4-op square-return
        (m(m(m(x, y), y), x), y),                           # Right-step return
        (m(x, m(m(y, x), y)), y),                           # Left-step return
        (m(m(x, m(y, y)), x), y),                           # Square-sandwich return
        (m(m(m(x, x), y), x), y),                           # Left-square return
        (m(x, m(y, m(x, x))), y),                           # Right-square return
        # 4. Higher-order 3-variable ETP-hard structural laws (ops 3..5)
        (m(m(x, y), m(z, x)), m(m(z, y), x)),               # Cyclic-medial
        (m(x, m(y, m(y, z))), m(m(x, y), m(y, z))),         # Square-associativity
        (m(m(m(x, y), z), x), m(m(x, y), m(z, x))),         # Partial right-assoc
        (m(m(x, m(y, z)), y), m(m(m(x, y), z), y)),         # Right-factor assoc
        (m(m(m(x, x), y), z), m(x, m(x, m(y, z)))),         # Square-left-assoc
        (m(m(x, y), m(z, z)), m(x, m(y, m(z, z)))),         # Square-right-assoc
        (m(m(m(x, y), m(y, z)), z), m(x, z)),               # Transit-cancel
        (m(m(x, m(y, z)), m(x, z)), y),                     # 3-var Ward-like
        (m(m(m(x, y), z), m(y, z)), x),                     # 3-var right-Ward-like
        (m(m(x, y), m(z, m(x, y))), z),                     # Product-left-involution
        (m(x, m(y, m(z, x))), m(m(x, y), m(z, x))),         # Closed-loop assoc
        (m(m(x, m(y, z)), z), m(m(x, y), m(z, z))),         # Right-square shift
        (m(m(x, y), m(m(y, z), x)), y),                     # Cyclic central-like
        (m(m(m(x, x), m(y, y)), x), y),                     # Symmetric square-product
        (m(x, m(x, m(y, z))), m(m(x, y), m(x, z))),         # Double-left-distrib
        (m(m(x, y), m(x, m(y, z))), z),                     # 3-var left-cancel
        (m(m(m(x, y), x), m(y, z)), z),                     # 3-var flex-cancel
        (m(m(m(x, y), m(x, z)), z), y),                     # 3-var Ward-reverse
        (m(m(x, y), m(y, m(z, x))), z),                     # 3-var cyclic-return
        (m(m(x, y), z), m(m(y, z), x)),                     # Cyclic 3-assoc
        (m(x, m(y, z)), m(y, m(z, x))),                     # Right cyclic 3-assoc
        (m(m(x, y), z), m(y, m(x, z))),                     # Left-swap assoc
        (m(m(x, y), z), m(x, m(z, y))),                     # Right-swap assoc
        (m(m(x, y), m(x, z)), m(x, m(y, z))),               # Left-distrib (flipped)
        (m(m(x, y), m(z, y)), m(m(x, z), y)),               # Right-distrib (flipped)
        (m(m(m(x, y), z), y), m(x, z)),                     # Middle-cancel
        (m(x, m(m(y, z), x)), m(y, z)),                     # Outer-cancel
        (m(m(x, m(x, y)), y), m(x, y)),                     # Double-absorb
        (m(m(x, y), x), m(y, m(x, y))),                     # Flex-commute
        (m(x, m(y, z)), m(z, m(y, x))),                     # Palindrome 3-var
        (m(m(x, y), m(y, x)), m(y, m(x, y))),               # Symmetric commutator
        (m(m(x, x), m(y, z)), m(m(x, y), m(x, z))),         # Square-left-distrib
    ]

    # Small order-4 sanity models (Z4, Z2^2, central groupoid, F4 affine) to verify non-degeneracy!
    sample_m4: List[int] = [
        pack_order4_m32([(a + b) & 3 for a in range(4) for b in range(4)]),
        pack_order4_m32([a ^ b for a in range(4) for b in range(4)]),
        pack_order4_m32([((a & 1) << 1) | ((b >> 1) & 1) for a in range(4) for b in range(4)]),
        pack_order4_m32([_F4_MUL[2][a] ^ _F4_MUL[3][b] for a in range(4) for b in range(4)]),
        pack_order4_m32([(a - b) & 3 for a in range(4) for b in range(4)]),
        pack_order4_m32([(2 * b - a) & 3 for a in range(4) for b in range(4)]),
        pack_order4_m32([a & b for a in range(4) for b in range(4)]),
        pack_order4_m32([min(a, b) for a in range(4) for b in range(4)]),
    ]

    def _has_nondeg_model(eq: int) -> bool:
        # Check non-degenerate order-2 magmas (exclude 0=const0, 15=const1, 10=right-proj, 12=left-proj)
        lhs = eq & MASK32
        rhs = (eq >> 32) & MASK32
        for m4 in (1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14):
            tbl = [0] * 8
            tbl[0] = (m4 & 1) | (((m4 >> 1) & 1) << 4)
            tbl[1] = ((m4 >> 2) & 1) | (((m4 >> 3) & 1) << 4)
            ok, _ = check_magma_eq(eq, tbl, 2)
            if ok:
                return True
        for m18 in order3_bank[:48]:
            tbl = unpack_order3_m18_to_tbl8(m18)
            ok, _ = check_magma_eq(eq, tbl, 3)
            if ok:
                return True
        for m32 in sample_m4:
            if magma4_sat_eq(m32, eq):
                return True
        return False

    picked: List[int] = []
    seen: Set[int] = set()
    for al, ar in raw_pairs:
        if len(picked) >= N_ETP_LAW_POOL:
            break
        if ast_depth(al) > 3 or ast_depth(ar) > 3 or ast_ops(al) > 5 or ast_ops(ar) > 5:
            continue
        eq = canon_eq(ast_to_term(al), ast_to_term(ar))
        if eq in seen:
            continue
        if (eq & MASK32) == (eq >> 32):
            continue
        if eq_num_vars(eq) < 2 or eq_total_ops(eq) < 2:
            continue
        if not _has_nondeg_model(eq):
            continue
        seen.add(eq)
        picked.append(eq)

    assert len(picked) == N_ETP_LAW_POOL, f"Expected {N_ETP_LAW_POOL} ETP laws, got {len(picked)}"
    return picked


def build_order4_diverse_bank(etp_laws: Sequence[int]) -> List[int]:
    """Select 128 maximally diverse pairwise non-isomorphic, non-degenerate order-4 magmas."""
    picked: List[int] = []
    seen_iso: Set[int] = set()
    seen_sigs: Set[int] = set()

    def _law_sig(m32: int) -> int:
        sig = 0
        for idx, eq in enumerate(etp_laws):
            if magma4_sat_eq(m32, eq):
                sig |= 1 << idx
        return sig

    def _try_add(t16: Sequence[int], require_new_sig: bool = False) -> bool:
        if len(picked) >= N_ORDER4_BANK:
            return False
        if not _is_order4_nondeg(t16):
            return False
        cm = _canon_order4_m32(t16)
        if cm in seen_iso:
            return False
        if require_new_sig:
            sig = _law_sig(cm)
            if sig in seen_sigs:
                return False
            seen_sigs.add(sig)
        else:
            seen_sigs.add(_law_sig(cm))
        seen_iso.add(cm)
        picked.append(cm)
        return True

    # Stratum 1: Algebraic groups & affine magmas over F_4 and Z/4Z (medial, quasigroups, quandles)
    for c0 in range(4):
        for c1 in range(4):
            for c2 in range(4):
                t_f4 = [_F4_MUL[c1][a] ^ _F4_MUL[c2][b] ^ c0 for a in range(4) for b in range(4)]
                _try_add(t_f4)
                if len(picked) >= 24:
                    break
            if len(picked) >= 24:
                break
        if len(picked) >= 24:
            break

    for c0 in range(4):
        for c1 in range(4):
            for c2 in range(4):
                t_z4 = [(c0 + c1 * a + c2 * b) & 3 for a in range(4) for b in range(4)]
                _try_add(t_z4)
                if len(picked) >= 40:
                    break
            if len(picked) >= 40:
                break
        if len(picked) >= 40:
            break

    # Stratum 2: Canonical order-4 central groupoid, semigroups, bands, semilattices & direct products
    special_tables: List[List[int]] = [
        # Canonical order-4 central groupoid: (x*y)*(y*z) = y!
        [((a & 1) << 1) | ((b >> 1) & 1) for a in range(4) for b in range(4)],
        # Rectangular 2x2 band
        [(a & 2) | (b & 1) for a in range(4) for b in range(4)],
        # Semilattices & chains
        [min(a, b) for a in range(4) for b in range(4)],
        [max(a, b) for a in range(4) for b in range(4)],
        [a & b for a in range(4) for b in range(4)],
        [a | b for a in range(4) for b in range(4)],
        [(a * b) & 3 for a in range(4) for b in range(4)],
        [a + b if a + b < 4 else 3 for a in range(4) for b in range(4)],
        # Nilpotent / zero-adjoined / identity-adjoined semigroups
        [0 if (a == 0 or b == 0) else (1 if (a == 1 and b == 1) else ((a + b) & 3)) for a in range(4) for b in range(4)],
        [b if a == 0 else (a if b == 0 else (1 + ((a - 1 + b - 1) % 3))) for a in range(4) for b in range(4)],
        [0 if (a == 0 or b == 0) else (1 + ((a - 1 + b - 1) % 3)) for a in range(4) for b in range(4)],
        [0 if (a == 0 or b == 0) else (1 + ((2 * (a - 1) + 2 * (b - 1)) % 3)) for a in range(4) for b in range(4)],
        # Dihedral quandle R_4 & shelves
        [(2 * b - a) & 3 for a in range(4) for b in range(4)],
        [(2 * a - b) & 3 for a in range(4) for b in range(4)],
        [a if b < 2 else (a ^ 1) for a in range(4) for b in range(4)],
        [b if a < 2 else (b ^ 1) for a in range(4) for b in range(4)],
        # Permutation-twisted projections (4-cycle, involution, 3-cycle)
        [(a + 1) & 3 for a in range(4) for b in range(4)],
        [(b + 1) & 3 for a in range(4) for b in range(4)],
        [a ^ 1 for a in range(4) for b in range(4)],
        [b ^ 1 for a in range(4) for b in range(4)],
    ]
    for sp in special_tables:
        _try_add(sp)

    # Direct products of diverse non-trivial order-2 magmas M2 x M2'
    m2_list = (1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14)
    for m_lo in m2_list:
        for m_hi in m2_list:
            t_prod = [
                (((m_lo >> (((a & 1) << 1) | (b & 1))) & 1)
                 | (((m_hi >> (((a >> 1) << 1) | (b >> 1))) & 1) << 1))
                for a in range(4) for b in range(4)
            ]
            _try_add(t_prod, require_new_sig=True)
            if len(picked) >= 68:
                break
        if len(picked) >= 68:
            break

    # Stratum 3: Diverse non-isomorphic order-4 Latin squares (quasigroups & loops)
    latins = _enum_order4_latin_squares(limit=40)
    for lt in latins:
        _try_add(lt)
        if len(picked) >= 88:
            break

    # Stratum 4: Signature-maximizing ETP-hard order-4 magmas (idempotent, commutative, involutive, polynomial, general)
    st = 0x52344F3442414E4B
    attempts = 0
    while len(picked) < N_ORDER4_BANK and attempts < 8000:
        attempts += 1
        mode = attempts & 3
        t = [0] * 16
        if mode == 0:
            # Idempotent non-commutative
            for a in range(4):
                for b in range(4):
                    if a == b:
                        t[(a << 2) | b] = a
                    else:
                        st, r = sm64_next(st)
                        t[(a << 2) | b] = r & 3
        elif mode == 1:
            # Commutative
            for a in range(4):
                for b in range(a, 4):
                    st, r = sm64_next(st)
                    v = r & 3
                    t[(a << 2) | b] = v
                    t[(b << 2) | a] = v
        elif mode == 2:
            # Quadratic polynomial over Z/4Z or F_4
            st, r = sm64_next(st)
            c0 = r & 3
            c1 = (r >> 2) & 3
            c2 = (r >> 4) & 3
            c3 = (r >> 6) & 3
            c4 = (r >> 8) & 3
            c5 = (r >> 10) & 3
            use_f4 = (r >> 12) & 1
            for a in range(4):
                for b in range(4):
                    if use_f4:
                        v = (
                            c0
                            ^ _F4_MUL[c1][a]
                            ^ _F4_MUL[c2][b]
                            ^ _F4_MUL[c3][_F4_MUL[a][b]]
                            ^ _F4_MUL[c4][_F4_MUL[a][a]]
                            ^ _F4_MUL[c5][_F4_MUL[b][b]]
                        )
                    else:
                        v = (c0 + c1 * a + c2 * b + c3 * a * b + c4 * a * a + c5 * b * b) & 3
                    t[(a << 2) | b] = v
        else:
            # General non-degenerate
            st, r = sm64_next(st)
            for i in range(16):
                t[i] = (r >> (i << 1)) & 3
        # Require novel ETP signature for first 4000 attempts, then accept any novel iso class
        _try_add(t, require_new_sig=(attempts < 4000))

    assert len(picked) == N_ORDER4_BANK, f"Expected {N_ORDER4_BANK} order-4 magmas, got {len(picked)}"
    assert len(set(picked)) == N_ORDER4_BANK
    return picked


# ---------------------------------------------------------------------------
# Sub-Track 2: 6-Var & 7-Var Boolean Hypercube Circuits, ANF & Pure-Integer FWHT/AC
# ---------------------------------------------------------------------------

def build_anf_deg_masks() -> List[int]:
    masks = [0] * 8
    for m in range(64):
        d = m.bit_count()
        masks[d] |= 1 << m
    return masks


def pack_bool_gate(op: int, in1: int, in2: int) -> int:
    return (((op & 7) << 13) | ((in1 & 31) << 5) | (in2 & 31)) & MASK16


def unpack_bool_gate(pk: int) -> Tuple[int, int, int]:
    return (pk >> 13) & 7, (pk >> 5) & 31, pk & 31


def eval_bool6_circuit(gates: Sequence[int]) -> int:
    wires: List[int] = list(BOOL6_VAR_TT)
    for pk in gates:
        op, u, v = unpack_bool_gate(pk)
        a = wires[u]
        b = wires[v]
        if op == BOOL_OP_AND:
            res = a & b
        elif op == BOOL_OP_XOR:
            res = a ^ b
        elif op == BOOL_OP_OR:
            res = a | b
        elif op == BOOL_OP_NAND:
            res = (~(a & b)) & MASK64
        else:
            res = (~(a ^ b)) & MASK64
        wires.append(res & MASK64)
    return wires[-1]


def prune_bool6_circuit(gates: Sequence[int]) -> Tuple[List[int], int, int]:
    """Prune dead gates backwards from final wire; return `(pruned_gates, s_live, mc_live)`."""
    ng = len(gates)
    if ng == 0:
        return [], 0, 0
    live = [False] * ng
    live[ng - 1] = True
    for i in range(ng - 1, -1, -1):
        if live[i]:
            _, u, v = unpack_bool_gate(gates[i])
            if u >= 6 and (u - 6) < i:
                live[u - 6] = True
            if v >= 6 and (v - 6) < i:
                live[v - 6] = True
    remap = list(range(6)) + [0] * ng
    pruned: List[int] = []
    mc = 0
    for i in range(ng):
        if live[i]:
            op, u, v = unpack_bool_gate(gates[i])
            nu = remap[u]
            nv = remap[v]
            if nu > nv:
                nu, nv = nv, nu
            remap[6 + i] = 6 + len(pruned)
            pruned.append(pack_bool_gate(op, nu, nv))
            mc += BOOL_OP_IS_NL[op]
    return pruned, len(pruned), mc


def mobius_anf64(tt: int) -> Tuple[int, int]:
    """Exact 6-stage uint64 Fast Mobius Transform (ANF) and algebraic degree."""
    anf = tt & MASK64
    anf ^= (anf << 1) & 0xAAAAAAAAAAAAAAAA
    anf ^= (anf << 2) & 0xCCCCCCCCCCCCCCCC
    anf ^= (anf << 4) & 0xF0F0F0F0F0F0F0F0
    anf ^= (anf << 8) & 0xFF00FF00FF00FF00
    anf ^= (anf << 16) & 0xFFFF0000FFFF0000
    anf ^= (anf << 32) & 0xFFFFFFFF00000000
    anf &= MASK64
    deg = 0
    for m in range(64):
        if (anf >> m) & 1:
            bc = m.bit_count()
            if bc > deg:
                deg = bc
    return anf, deg


def fwht64_inplace(arr: List[int]) -> None:
    step = 1
    while step < 64:
        for base in range(0, 64, step << 1):
            for j in range(step):
                a = arr[base + j]
                b = arr[base + j + step]
                arr[base + j] = a + b
                arr[base + j + step] = a - b
        step <<= 1


def fwht_and_ac64(tt: int) -> Tuple[int, int, int, int, int]:
    """Return exact `(W_max, NL, AC_max, wt, balanced)` using pure integer FWHT."""
    wt = (tt & MASK64).bit_count()
    bal = 1 if wt == 32 else 0
    w = [(-1 if ((tt >> x) & 1) else 1) for x in range(64)]
    fwht64_inplace(w)
    w_max = 0
    for val in w:
        av = -val if val < 0 else val
        if av > w_max:
            w_max = av
    nl = 32 - (w_max >> 1)

    sq = [val * val for val in w]
    fwht64_inplace(sq)
    ac_max = 0
    for u in range(1, 64):
        dv = sq[u] >> 6
        av = -dv if dv < 0 else dv
        if av > ac_max:
            ac_max = av
    return w_max, nl, ac_max, wt, bal


def format_bool6_circuit(gates: Sequence[int]) -> List[str]:
    lines: List[str] = []
    for idx, pk in enumerate(gates):
        op, u, v = unpack_bool_gate(pk)
        su = f"x{u}" if u < 6 else f"t{u - 6}"
        sv = f"x{v}" if v < 6 else f"t{v - 6}"
        lines.append(f"  t{idx:<2d} = {su} {BOOL_OP_SYMS[op]} {sv}   # {BOOL_OP_NAMES[op]} (wire {6 + idx}, raw=0x{pk:04x})")
    return lines


def eval_bool7_circuit(gates: Sequence[int]) -> Tuple[int, int]:
    """Evaluate 7-variable Boolean circuit (`x0..x6` + `1..16` gates) -> exact `(tt_lo, tt_hi)`."""
    w_lo: List[int] = [p[0] for p in BOOL7_VAR_TT]
    w_hi: List[int] = [p[1] for p in BOOL7_VAR_TT]
    for pk in gates:
        op, u, v = unpack_bool_gate(pk)
        al, bl = w_lo[u], w_lo[v]
        ah, bh = w_hi[u], w_hi[v]
        if op == BOOL_OP_AND:
            rl, rh = al & bl, ah & bh
        elif op == BOOL_OP_XOR:
            rl, rh = al ^ bl, ah ^ bh
        elif op == BOOL_OP_OR:
            rl, rh = al | bl, ah | bh
        elif op == BOOL_OP_NAND:
            rl, rh = (~(al & bl)) & MASK64, (~(ah & bh)) & MASK64
        else:
            rl, rh = (~(al ^ bl)) & MASK64, (~(ah ^ bh)) & MASK64
        w_lo.append(rl & MASK64)
        w_hi.append(rh & MASK64)
    return w_lo[-1], w_hi[-1]


def prune_bool7_circuit(gates: Sequence[int]) -> Tuple[List[int], int, int]:
    """Prune dead gates backwards from final wire (7 inputs x0..x6); return `(pruned, s_live, mc_live)`."""
    ng = len(gates)
    if ng == 0:
        return [], 0, 0
    live = [False] * ng
    live[ng - 1] = True
    for i in range(ng - 1, -1, -1):
        if live[i]:
            _, u, v = unpack_bool_gate(gates[i])
            if u >= 7 and (u - 7) < i:
                live[u - 7] = True
            if v >= 7 and (v - 7) < i:
                live[v - 7] = True
    remap = list(range(7)) + [0] * ng
    pruned: List[int] = []
    mc = 0
    for i in range(ng):
        if live[i]:
            op, u, v = unpack_bool_gate(gates[i])
            nu = remap[u]
            nv = remap[v]
            if nu > nv:
                nu, nv = nv, nu
            remap[7 + i] = 7 + len(pruned)
            pruned.append(pack_bool_gate(op, nu, nv))
            mc += BOOL_OP_IS_NL[op]
    return pruned, len(pruned), mc


def mobius_anf128(tt_lo: int, tt_hi: int) -> Tuple[int, int, int]:
    """Exact 7-stage 128-bit Fast Mobius Transform `(anf_lo, anf_hi, deg)` with `deg in 0..7`."""
    al, _ = mobius_anf64(tt_lo)
    ah, _ = mobius_anf64(tt_hi)
    ah = (ah ^ al) & MASK64
    deg = 0
    for m in range(64):
        if (ah >> m) & 1:
            bc = m.bit_count() + 1
            if bc > deg:
                deg = bc
        if (al >> m) & 1:
            bc = m.bit_count()
            if bc > deg:
                deg = bc
    return al, ah, deg


def fwht128_inplace(arr: List[int]) -> None:
    step = 1
    while step < 128:
        for base in range(0, 128, step << 1):
            for j in range(step):
                a = arr[base + j]
                b = arr[base + j + step]
                arr[base + j] = a + b
                arr[base + j + step] = a - b
        step <<= 1


def fwht_and_ac128(tt_lo: int, tt_hi: int) -> Tuple[int, int, int, int, int]:
    """Return exact `(W_max, NL, AC_max, wt, balanced)` for 7-variable `(tt_lo, tt_hi)`."""
    lo = tt_lo & MASK64
    hi = tt_hi & MASK64
    wt = lo.bit_count() + hi.bit_count()
    bal = 1 if wt == 64 else 0
    w = [(-1 if ((lo >> x) & 1) else 1) for x in range(64)] + [
        (-1 if ((hi >> x) & 1) else 1) for x in range(64)
    ]
    fwht128_inplace(w)
    w_max = 0
    for val in w:
        av = -val if val < 0 else val
        if av > w_max:
            w_max = av
    nl = 64 - (w_max >> 1)

    sq = [val * val for val in w]
    fwht128_inplace(sq)
    ac_max = 0
    for u in range(1, 128):
        dv = sq[u] >> 7
        av = -dv if dv < 0 else dv
        if av > ac_max:
            ac_max = av
    return w_max, nl, ac_max, wt, bal


def format_bool7_circuit(gates: Sequence[int]) -> List[str]:
    lines: List[str] = []
    for idx, pk in enumerate(gates):
        op, u, v = unpack_bool_gate(pk)
        su = f"x{u}" if u < 7 else f"t{u - 7}"
        sv = f"x{v}" if v < 7 else f"t{v - 7}"
        lines.append(f"  t{idx:<2d} = {su} {BOOL_OP_SYMS[op]} {sv}   # {BOOL_OP_NAMES[op]} (wire {7 + idx}, raw=0x{pk:04x})")
    return lines


# ---------------------------------------------------------------------------
# Sub-Track 3: 8 Fixed Hard Target Bit-Vector Functions & 12-Op Circuit Codec
# ---------------------------------------------------------------------------

def build_bv_test_vectors() -> List[Tuple[int, int, int]]:
    """64 deterministic full-width 64-bit `(x, y, z)` test vectors covering ALL 16 low-nibble
    values (`vx & 0xF = 0..15`) inside `vecs[0..15]` plus maximally discriminating `u8` & `u64`
    corner cases."""
    vecs: List[Tuple[int, int, int]] = [
        (0x0000000000000000, 0x0000000000000000, 0x0000000000000000),  # low4 x=0
        (0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF),  # low4 x=F
        (0x0000000000000001, 0x0000000000000002, 0x0000000000000001),  # low4 x=1
        (0x8000000000000082, 0x800000000000007F, 0x8000000000000000),  # low4 x=2
        (0x5555555555555555, 0xAAAAAAAAAAAAAAAA, 0xFFFFFFFFFFFFFFFF),  # low4 x=5
        (0xAAAAAAAAAAAAAAAA, 0x5555555555555555, 0x0000000000000000),  # low4 x=A
        (0xFFFFFFFFFFFFFFFE, 0x0000000000000001, 0x8000000000000000),  # low4 x=E
        (0x7FFFFFFFFFFFFF77, 0x0000000000000088, 0xFFFFFFFFFFFFFFFF),  # low4 x=7
        (0x3333333333333333, 0x0F0F0F0F0F0F0F0F, 0x00FF00FF00FF00FF),  # low4 x=3
        (0x00FF00FF00FF0004, 0x0000FFFF0000FF03, 0x00000000FFFFFFFF),  # low4 x=4
        (0x0101010101010108, 0xFEFEFEFEFEFEFEF6, 0x8080808080808080),  # low4 x=8
        (0x0000000000000006, 0xFFFFFFFFFFFFFF09, 0x5555555555555555),  # low4 x=6
        (0xFFFFFFFFFFFFFF09, 0x0000000000000004, 0xAAAAAAAAAAAAAAAA),  # low4 x=9
        (0x000000000000001B, 0x000000000000002C, 0x0000000000000007),  # low4 x=B
        (0x800000000000004C, 0x7FFFFFFFFFFFFF4E, 0x0000000100000001),  # low4 x=C
        (0xFEDCBA987654321D, 0x0123456789ABCDC5, 0xA5A5A5A55A5A5A5A),  # low4 x=D
        # Extra high-signal u8/u64 edge pairs in vecs[16..19]
        (0x0000000000000080, 0x0000000000000080, 0x0000000000000000),
        (0x000000000000007F, 0x0000000000000080, 0x0000000000000000),
        (0x0000000000000000, 0xFFFFFFFFFFFFFFFF, 0x0000000000000000),
        (0xFFFFFFFFFFFFFFFF, 0x0000000000000000, 0x0000000000000000),
    ]
    assert len({v[0] & 0xF for v in vecs[:16]}) == 16
    st = 0x5234425656454334
    while len(vecs) < 64:
        st, vx = sm64_next(st)
        st, vy = sm64_next(st)
        st, vz = sm64_next(st)
        vecs.append((vx, vy, vz))
    assert len(vecs) == 64
    return vecs


def eval_bv_target_exact(tgt_id: int, x: int, y: int) -> int:
    """Exact pure-integer mathematical definition of fixed hard BV target `tgt_id in 0..7`."""
    if tgt_id == 0:  # aes_xtime8 (W=8, in=8)
        xa = x & 0xFF
        return (((xa << 1) & 0xFF) ^ (0x1B if (xa & 0x80) else 0)) & 0xFF
    if tgt_id == 1:  # popcount8 (W=32, in=8)
        return (x & 0xFF).bit_count()
    if tgt_id == 2:  # gf16_mul (W=8, in=4, mod x^4 + x + 1 = 0x13)
        xa = x & 0x0F
        ya = y & 0x0F
        p = clmul_lo_w(xa, ya, 8)
        for b in range(6, 3, -1):
            if (p >> b) & 1:
                p ^= 0x13 << (b - 4)
        return p & 0x0F
    if tgt_id == 3:  # sat_add_u8 (W=16, in=8)
        s = (x & 0xFF) + (y & 0xFF)
        return 0xFF if s > 0xFF else s
    if tgt_id == 4:  # branchless_avg_floor_u64 (W=64, in=64)
        return ((x & MASK64) + (y & MASK64)) >> 1
    if tgt_id == 5:  # ctz4 (W=8, in=4)
        xa = x & 0x0F
        if xa == 0:
            return 4
        return (xa & -xa).bit_length() - 1
    if tgt_id == 6:  # morton_interleave_4 (W=8, in=8)
        xa = x & 0x0F
        ya = y & 0x0F
        out = 0
        for i in range(4):
            out |= (((xa >> i) & 1) << (i << 1)) | (((ya >> i) & 1) << ((i << 1) + 1))
        return out & 0xFF
    if tgt_id == 7:  # sbox4_present_bit0 (W=8, in=4)
        return PRESENT_SBOX4[x & 0x0F] & 1
    raise ValueError(f"Unknown BV target id {tgt_id}")


def build_bv_target_tables(bv_vecs: Sequence[Tuple[int, int, int]]) -> Tuple[List[List[int]], List[Tuple[int, int, int, int]]]:
    outs: List[List[int]] = []
    meta: List[Tuple[int, int, int, int]] = []
    for sp in BV_TARGET_SPECS:
        tid = int(sp["id"])
        meta.append((int(sp["width"]), int(sp["out_mask"]), int(sp["in_mask"]), int(sp["n_vars"])))
        row = [eval_bv_target_exact(tid, vx, vy) & int(sp["out_mask"]) for (vx, vy, _vz) in bv_vecs]
        outs.append(row)
    return outs, meta


def pack_bv_inst(op: int, in1: int, in2: int) -> int:
    return (((op & 15) << 8) | ((in1 & 15) << 4) | (in2 & 15)) & 0xFFF


def unpack_bv_inst(code12: int) -> Tuple[int, int, int]:
    return (code12 >> 8) & 15, (code12 >> 4) & 15, code12 & 15


def pack_bv12_expr(insts: Sequence[int], tgt_id: int) -> Tuple[int, int, int]:
    """Pack `1..12` BV instructions + `(len, tgt_id, has_carry, var_mask)` into `(w0, w1, w2)`."""
    n = len(insts)
    if n < 1 or n > MAX_BV_INSTS:
        raise ValueError(f"BV12 expr length must be 1..{MAX_BV_INSTS}, got {n}")
    w0 = 0
    w1 = 0
    w2 = 0
    has_carry = 0
    var_mask = 0
    for i, c12 in enumerate(insts):
        op, u, v = unpack_bv_inst(c12)
        if BV_OP_IS_CARRY[op]:
            has_carry = 1
        if u < 2:
            var_mask |= 1 << u
        if op not in (BV_OP_NOT, BV_OP_SHL, BV_OP_SHR) and v < 2:
            var_mask |= 1 << v
        if i < 5:
            w0 |= (c12 & 0xFFF) << (i * 12)
        elif i < 10:
            w1 |= (c12 & 0xFFF) << ((i - 5) * 12)
        else:
            w2 |= (c12 & 0xFFF) << ((i - 10) * 12)
    w0 |= (n & 15) << 60
    w1 |= (tgt_id & 15) << 60
    w2 |= ((has_carry & 1) << 24) | ((var_mask & 3) << 25)
    return w0 & MASK64, w1 & MASK64, w2 & MASK64


def unpack_bv12_expr(w0: int, w1: int, w2: int) -> Tuple[List[int], int, int, int]:
    """Return `(insts, tgt_id, has_carry, var_mask)`."""
    n = (w0 >> 60) & 15
    tgt_id = (w1 >> 60) & 15
    has_carry = (w2 >> 24) & 1
    var_mask = (w2 >> 25) & 3
    insts: List[int] = []
    for i in range(n):
        if i < 5:
            c12 = (w0 >> (i * 12)) & 0xFFF
        elif i < 10:
            c12 = (w1 >> ((i - 5) * 12)) & 0xFFF
        else:
            c12 = (w2 >> ((i - 10) * 12)) & 0xFFF
        insts.append(c12)
    return insts, tgt_id, has_carry, var_mask


def clmul_lo_w(a: int, b: int, width: int = 64) -> int:
    mask = (1 << width) - 1
    a &= mask
    b &= mask
    res = 0
    while b != 0:
        lsb = b & -b
        tz = lsb.bit_length() - 1
        res ^= (a << tz) & mask
        b ^= lsb
    return res & mask


def eval_bv12_expr(insts: Sequence[int], x: int, y: int, width: int = 64, in_mask: int = MASK64) -> int:
    """Evaluate straight-line 4-input-wire (`x, y, 0, 1`) BV circuit at exact bit-width `width`."""
    out_mask = (1 << width) - 1
    wires: List[int] = [x & in_mask & out_mask, y & in_mask & out_mask, 0, 1 & out_mask]
    for c12 in insts:
        op, u, v = unpack_bv_inst(c12)
        a = wires[u]
        if op == BV_OP_ADD:
            res = (a + wires[v]) & out_mask
        elif op == BV_OP_SUB:
            res = (a - wires[v]) & out_mask
        elif op == BV_OP_MUL:
            res = (a * wires[v]) & out_mask
        elif op == BV_OP_XOR:
            res = (a ^ wires[v]) & out_mask
        elif op == BV_OP_AND:
            res = (a & wires[v]) & out_mask
        elif op == BV_OP_OR:
            res = (a | wires[v]) & out_mask
        elif op == BV_OP_NOT:
            res = (~a) & out_mask
        elif op == BV_OP_SHL:
            sh = (v & 15) + 1
            res = ((a << sh) & out_mask) if sh < width else 0
        elif op == BV_OP_SHR:
            sh = (v & 15) + 1
            res = (a >> sh) if sh < width else 0
        else:
            res = clmul_lo_w(a, wires[v], width)
        wires.append(res & out_mask)
    return wires[-1]


def prune_and_canon_bv12_expr(insts: Sequence[int]) -> Tuple[List[int], int, int]:
    """Prune unreachable ops backwards from final wire; canonicalize commutative operands.

    Returns `(pruned_insts, has_carry, var_mask)`.
    """
    n = len(insts)
    if n == 0:
        return [], 0, 0
    live = [False] * n
    live[n - 1] = True
    for i in range(n - 1, -1, -1):
        if live[i]:
            op, u, v = unpack_bv_inst(insts[i])
            if u >= 4 and (u - 4) < i:
                live[u - 4] = True
            if op not in (BV_OP_NOT, BV_OP_SHL, BV_OP_SHR):
                if v >= 4 and (v - 4) < i:
                    live[v - 4] = True
    remap = [0, 1, 2, 3] + [0] * n
    out: List[int] = []
    has_carry = 0
    var_mask = 0
    for i in range(n):
        if live[i]:
            op, u, v = unpack_bv_inst(insts[i])
            nu = remap[u]
            if op == BV_OP_NOT:
                nv = 0
            elif op in (BV_OP_SHL, BV_OP_SHR):
                nv = v & 15
            else:
                nv = remap[v]
                if BV_OP_IS_COMM[op] and nu > nv:
                    nu, nv = nv, nu
            if BV_OP_IS_CARRY[op]:
                has_carry = 1
            if nu < 2:
                var_mask |= 1 << nu
            if op not in (BV_OP_NOT, BV_OP_SHL, BV_OP_SHR) and nv < 2:
                var_mask |= 1 << nv
            remap[4 + i] = 4 + len(out)
            out.append(pack_bv_inst(op, nu, nv))
    return out, has_carry, var_mask


def format_bv12_expr(insts: Sequence[int]) -> str:
    w: List[str] = ["x", "y", "0", "1"]
    for c12 in insts:
        op, u, v = unpack_bv_inst(c12)
        if op == BV_OP_NOT:
            s = f"(~{w[u]})"
        elif op == BV_OP_SHL:
            s = f"({w[u]} << {(v & 15) + 1})"
        elif op == BV_OP_SHR:
            s = f"({w[u]} >> {(v & 15) + 1})"
        elif op == BV_OP_CLMUL:
            s = f"clmul({w[u]}, {w[v]})"
        else:
            s = f"({w[u]} {BV_OP_SYMS[op]} {w[v]})"
        w.append(s)
    return w[-1]


def format_bv12_lines(insts: Sequence[int]) -> List[str]:
    names = ["x", "y", "0", "1"]
    lines: List[str] = []
    for idx, c12 in enumerate(insts):
        op, u, v = unpack_bv_inst(c12)
        su = names[u] if u < 4 else f"t{u - 4}"
        if op == BV_OP_NOT:
            rhs = f"~{su}"
        elif op == BV_OP_SHL:
            rhs = f"{su} << {(v & 15) + 1}"
        elif op == BV_OP_SHR:
            rhs = f"{su} >> {(v & 15) + 1}"
        elif op == BV_OP_CLMUL:
            sv = names[v] if v < 4 else f"t{v - 4}"
            rhs = f"clmul({su}, {sv})"
        else:
            sv = names[v] if v < 4 else f"t{v - 4}"
            rhs = f"{su} {BV_OP_SYMS[op]} {sv}"
        lines.append(f"  t{idx:<2d} = {rhs}   # {BV_OP_NAMES[op]} (wire {4 + idx}, raw=0x{c12:03x})")
    return lines


# ---------------------------------------------------------------------------
# Binary Serialization & Parsing (`8,192 B` Exact, `CONST_VERSION = 3`)
# ---------------------------------------------------------------------------

def build_const_bytes() -> Tuple[bytes, Dict[str, Any]]:
    shape_u32s, mirror_idx, group_off, group_cnt = build_tree_shape_tables()
    anf_masks = build_anf_deg_masks()
    bv_vecs = build_bv_test_vectors()
    order3_bank = build_order3_diverse_bank()
    etp_law_pool = build_etp_hard_law_pool(shape_u32s, mirror_idx, order3_bank)
    order4_bank = build_order4_diverse_bank(etp_law_pool)
    bv_tgt_out, bv_tgt_meta = build_bv_target_tables(bv_vecs)

    # Exact self-verification before packing
    assert sum(m.bit_count() for m in anf_masks[:7]) == 64
    union_m = 0
    for m in anf_masks[:7]:
        assert (union_m & m) == 0
        union_m |= m
    assert union_m == MASK64
    for i in range(21):
        assert mirror_idx[mirror_idx[i]] == i
    assert len(order3_bank) == N_ORDER3_BANK and len(set(order3_bank)) == N_ORDER3_BANK
    assert len(order4_bank) == N_ORDER4_BANK and len(set(order4_bank)) == N_ORDER4_BANK
    assert len(etp_law_pool) == N_ETP_LAW_POOL and len(set(etp_law_pool)) == N_ETP_LAW_POOL
    assert len(bv_tgt_out) == N_BV_TARGETS and all(len(r) == 64 for r in bv_tgt_out)

    # Header (64 B): magic(Q), version(I), n_shapes(I), n_bv_vecs(I), n_var_subs(I), total_bytes(Q), reserved[4](4Q)
    hdr = struct.pack(
        "<QIIIIQ4Q",
        CONST_MAGIC,
        CONST_VERSION,
        21,
        64,
        27,
        CONST_TOTAL_BYTES,
        N_ORDER3_BANK,
        N_BV_TARGETS,
        N_ORDER4_BANK,
        N_ETP_LAW_POOL,
    )
    assert len(hdr) == 64

    # Layout (exact 8192 B):
    #   hdr:                   64 B  (off    0)
    #   tree_shapes[32]:      128 B  (off   64)  u32[32]
    #   mirror_idx[32]:       128 B  (off  192)  u32[32]
    #   shape_off[8]:          32 B  (off  320)  u32[8]
    #   shape_cnt[8]:          32 B  (off  352)  u32[8]
    #   anf_deg_mask[8]:       64 B  (off  384)  u64[8]
    #   bool6_var_tt[8]:       64 B  (off  448)  u64[8]
    #   bv_vecs[64][3]:      1536 B  (off  512)  u64[64][3]
    #   var_sub_27[32]:       128 B  (off 2048)  u8[32][4]
    #   order3_bank[128]:     512 B  (off 2176)  u32[128]
    #   bv_target_out[8][64]:4096 B  (off 2688)  u64[8][64]
    #   bv_target_meta[8][4]: 256 B  (off 6784)  u64[8][4]
    #   order4_bank[128]:     512 B  (off 7040)  u32[128]
    #   etp_law_pool[64]:     512 B  (off 7552)  u64[64]
    #   reserved_pad[16]:     128 B  (off 8064)  u64[16]
    #   TOTAL = 8192 B!
    shapes_pad = list(shape_u32s) + [0] * (32 - len(shape_u32s))
    mirror_pad = list(mirror_idx) + [0] * (32 - len(mirror_idx))
    b_shapes = struct.pack("<32I", *shapes_pad)
    b_mirror = struct.pack("<32I", *mirror_pad)
    b_off = struct.pack("<8I", *group_off)
    b_cnt = struct.pack("<8I", *group_cnt)
    b_anf = struct.pack("<8Q", *anf_masks)
    b_b6 = struct.pack("<8Q", *(list(BOOL6_VAR_TT) + [0, MASK64]))

    bv_flat: List[int] = []
    for vx, vy, vz in bv_vecs:
        bv_flat.extend((vx & MASK64, vy & MASK64, vz & MASK64))
    b_bv = struct.pack("<192Q", *bv_flat)

    sub_bytes = bytearray()
    for s0 in range(3):
        for s1 in range(3):
            for s2 in range(3):
                sub_bytes.extend((s0, s1, s2, 0))
    while len(sub_bytes) < 128:
        sub_bytes.append(0)
    b_sub = bytes(sub_bytes)

    b_o3 = struct.pack("<128I", *(int(x) & MASK32 for x in order3_bank))

    tgt_out_flat: List[int] = []
    for row in bv_tgt_out:
        tgt_out_flat.extend(int(v) & MASK64 for v in row)
    b_tgt_out = struct.pack("<512Q", *tgt_out_flat)

    tgt_meta_flat: List[int] = []
    for w, om, im, nv in bv_tgt_meta:
        tgt_meta_flat.extend((w & MASK64, om & MASK64, im & MASK64, nv & MASK64))
    b_tgt_meta = struct.pack("<32Q", *tgt_meta_flat)

    b_o4 = struct.pack("<128I", *(int(x) & MASK32 for x in order4_bank))
    b_etp = struct.pack("<64Q", *(int(x) & MASK64 for x in etp_law_pool))
    b_pad = b"\x00" * 128

    blob = (
        hdr + b_shapes + b_mirror + b_off + b_cnt + b_anf + b_b6 + b_bv + b_sub
        + b_o3 + b_tgt_out + b_tgt_meta + b_o4 + b_etp + b_pad
    )
    assert len(blob) == CONST_TOTAL_BYTES, f"Expected {CONST_TOTAL_BYTES}, got {len(blob)}"

    b3 = verify_v3.blake3_hash(blob).hex()
    manifest: Dict[str, Any] = {
        "schema": "r3_silicon_native_const_manifest_v3",
        "round": "r4",
        "magic_hex": f"0x{CONST_MAGIC:016x}",
        "version": CONST_VERSION,
        "total_bytes": CONST_TOTAL_BYTES,
        "blake3": b3,
        "n_tree_shapes": 21,
        "shape_group_cnt_0_to_5": group_cnt[:6],
        "n_order3_bank": N_ORDER3_BANK,
        "n_order4_bank": N_ORDER4_BANK,
        "n_etp_law_pool": N_ETP_LAW_POOL,
        "n_bv_vecs": 64,
        "n_bv_targets": N_BV_TARGETS,
        "bv_targets": [
            {"id": sp["id"], "name": sp["name"], "width": sp["width"], "in_width": sp["in_width"], "n_vars": sp["n_vars"]}
            for sp in BV_TARGET_SPECS
        ],
        "n_var_subs": 27,
        "human_blacklists": 0,
        "human_solution_seeds": 0,
    }
    return blob, manifest


def parse_r3_native_const(raw: bytes) -> Dict[str, Any]:
    if len(raw) != CONST_TOTAL_BYTES:
        raise ValueError(f"Expected {CONST_TOTAL_BYTES} B const, got {len(raw)}")
    magic, ver, n_sh, n_bv, n_sub, tot, n_o3, n_tgt, n_o4, n_etp = struct.unpack_from("<QIIIIQ4Q", raw, 0)
    if magic != CONST_MAGIC or ver != CONST_VERSION or tot != CONST_TOTAL_BYTES:
        raise ValueError(f"Bad const header: magic=0x{magic:016x}, ver={ver}, tot={tot}")
    if n_o3 != N_ORDER3_BANK or n_tgt != N_BV_TARGETS or n_o4 != N_ORDER4_BANK or n_etp != N_ETP_LAW_POOL:
        raise ValueError(f"Bad const counts: n_o3={n_o3}, n_tgt={n_tgt}, n_o4={n_o4}, n_etp={n_etp}")
    tree_shapes = list(struct.unpack_from("<32I", raw, 64))
    mirror_idx = list(struct.unpack_from("<32I", raw, 192))
    shape_off = list(struct.unpack_from("<8I", raw, 320))
    shape_cnt = list(struct.unpack_from("<8I", raw, 352))
    anf_deg_mask = list(struct.unpack_from("<8Q", raw, 384))
    bool6_var_tt = list(struct.unpack_from("<8Q", raw, 448))
    bv_raw = struct.unpack_from("<192Q", raw, 512)
    bv_vecs = [(bv_raw[i * 3], bv_raw[i * 3 + 1], bv_raw[i * 3 + 2]) for i in range(64)]
    var_subs = [(raw[2048 + i * 4], raw[2048 + i * 4 + 1], raw[2048 + i * 4 + 2]) for i in range(27)]
    order3_bank = list(struct.unpack_from("<128I", raw, 2176))
    tgt_out_raw = struct.unpack_from("<512Q", raw, 2688)
    bv_target_out = [list(tgt_out_raw[t * 64 : (t + 1) * 64]) for t in range(N_BV_TARGETS)]
    tgt_meta_raw = struct.unpack_from("<32Q", raw, 6784)
    bv_target_meta = [
        (tgt_meta_raw[t * 4], tgt_meta_raw[t * 4 + 1], tgt_meta_raw[t * 4 + 2], tgt_meta_raw[t * 4 + 3])
        for t in range(N_BV_TARGETS)
    ]
    order4_bank = list(struct.unpack_from("<128I", raw, 7040))
    etp_law_pool = list(struct.unpack_from("<64Q", raw, 7552))
    return {
        "magic": magic,
        "version": ver,
        "n_tree_shapes": n_sh,
        "n_bv_vecs": n_bv,
        "n_var_subs": n_sub,
        "n_order3_bank": n_o3,
        "n_order4_bank": n_o4,
        "n_etp_law_pool": n_etp,
        "n_bv_targets": n_tgt,
        "total_bytes": tot,
        "tree_shapes": tree_shapes,
        "mirror_idx": mirror_idx,
        "shape_off": shape_off,
        "shape_cnt": shape_cnt,
        "anf_deg_mask": anf_deg_mask,
        "bool6_var_tt": bool6_var_tt,
        "bv_vecs": bv_vecs,
        "var_subs": var_subs,
        "order3_bank": order3_bank,
        "order4_bank": order4_bank,
        "etp_law_pool": etp_law_pool,
        "bv_target_out": bv_target_out,
        "bv_target_meta": bv_target_meta,
        "blake3": verify_v3.blake3_hash(raw).hex(),
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Build r3_silicon_native_const.bin (Round-4 v3)")
    ap.add_argument("--out-bin", type=Path, default=DEFAULT_CONST_BIN)
    ap.add_argument("--out-manifest", type=Path, default=DEFAULT_CONST_MANIFEST)
    args = ap.parse_args()

    blob, manifest = build_const_bytes()
    parsed = parse_r3_native_const(blob)
    assert parsed["blake3"] == manifest["blake3"]

    args.out_bin.parent.mkdir(parents=True, exist_ok=True)
    args.out_bin.write_bytes(blob)
    args.out_manifest.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(manifest, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
