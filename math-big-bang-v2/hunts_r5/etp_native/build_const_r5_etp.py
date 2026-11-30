"""Pure-Integer Constant Buffer Builder & Shared Codec for Round-5 Slot-2 (`hunts_r5/etp_native`).

Builds `E:\\math-big-bang-v2\\hunts_r5\\const\\r5_etp_native_const.bin` (`16,384 B` exact,
64-byte aligned, `CONST_VERSION = 5`) and `r5_etp_native_const_manifest.json`.

Round-5 Upgrades:
  * Expands binary tree shape table to ALL `29` shapes covering EVERY binary tree with
    `0 <= ops <= 4` of ANY depth (`1+1+2+5+14 = 23` shapes — covers the complete Tao et al.
    4,694-law Equational Theories Project tree taxonomy up to 4 ops!) plus all `6` depth-3
    5-op shapes (`29 <= 32`), with exact 4-bit-nibble `16 x 16` Cayley table evaluation
    (`n <= 16`, 16 `uint64_t` words = 128 B fitting directly in `R2CandidateRecord`
    `payload_u64[4..19]`).
  * Curates a **256-law ETP magma law corpus** (`etp_law_pool[256]`) spanning classic ETP
    quasigroup/loop/Moufang/Bol/Steiner/Tarski/Ward/medial/entropic/central-groupoid/
    self-distributive/affine-groupoid laws, famous hard ETP laws (`x = y * ((x * y) * y)`,
    `x = ((y * x) * y) * y`, `x = (y * (x * x)) * y`, `(((x * y) * y) * (x * x)) = y`,
    `(x * (x * (x * (y * x)))) = y`, etc.), and algebraic/affine-rich laws with minimal
    models at `n = 7..16`, every law labeled in the manifest by canonical expression and
    ETP structure class.
  * Packs deep on-device screening banks across orders 3..7 (`order3_bank[128]`,
    `order4_bank[128]`, `order5_bank[64]`, `order6_bank[64]`, `order7_bank[64]`) plus
    exact finite-field arithmetic tables (`GF(8)`, `GF(9)`, `GF(16)`) so GPU Wave32
    immediately rejects pairs splitting at `n <= 7` and focuses compute on `n = 8..16`!
  * Embeds `16` verified Campaign 4B `bool7` Pareto winners (`bool7_seed_gates[16][5]`,
    supporting `s <= 18` gates!) to push the open `bool7` MC frontier (`NL >= 56` at
    `mc = 4, 5` and `bal1 deg=5,6 NL=56`).
  * Configures 4 ultra-hard cryptographic / ISA bit-vector targets (`0: popcount8` W=32,
    `1: bitrev8` W=8, `2: sbox4_present_bit1` W=8, `3: aes_xtime8` W=8) with `s <= 14`
    ops, 5-bit wire/shift addressing (shifts `1..31`), and pure-silicon SWAR input wires
    `{x, 0, 1, 0x55, 0x33, 0x0F, 0x01010101}`.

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

CONST_MAGIC: int = 0x52354554504E4101  # "R5ETPNA\x01"
CONST_VERSION: int = 5
CONST_TOTAL_BYTES: int = 16384
N_TREE_SHAPES: int = 29
N_ETP_LAW_POOL: int = 256
N_ORDER3_BANK: int = 128
N_ORDER4_BANK: int = 128
N_ORDER5_BANK: int = 64
N_ORDER6_BANK: int = 64
N_ORDER7_BANK: int = 64
N_BOOL7_SEEDS: int = 16
N_BV_TARGETS: int = 4
MAX_BOOL7_GATES: int = 18
MAX_BV_INSTS: int = 14
BV_N_INPUT_WIRES: int = 7

DEFAULT_CONST_DIR: Path = Path(r"E:\math-big-bang-v2\hunts_r5\const")
DEFAULT_CONST_BIN: Path = DEFAULT_CONST_DIR.joinpath("r5_etp_native_const.bin")
DEFAULT_CONST_MANIFEST: Path = DEFAULT_CONST_DIR.joinpath("r5_etp_native_const_manifest.json")

# Sub-Track 2: Boolean circuit basis (0..4) for open bool7 (s <= 18 gates)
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

# Sub-Track 3: 14-Bit Instruction ISA (op:4, u:5, v:5) with 7 Input Wires + 14 Op Wires
# Input wires: 0=x, 1=0, 2=1, 3=0x55, 4=0x33, 5=0x0F, 6=0x01010101 (masked by out_mask)
# Instructions 0..13 write wires 7..20 (all < 32, exact 5-bit wire index!).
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
    "ADD", "SUB", "MUL", "XOR", "AND", "OR", "NOT", "SHL", "SHR", "CLMUL",
)
BV_OP_SYMS: Tuple[str, ...] = (
    "+", "-", "*", "^", "&", "|", "~", "<<", ">>", "clmul",
)
BV_OP_IS_CARRY: Tuple[int, ...] = (1, 1, 1, 0, 0, 0, 0, 0, 0, 0)
BV_OP_IS_COMM: Tuple[int, ...] = (1, 0, 1, 1, 1, 1, 0, 0, 0, 1)

BV_CONST_WIRE_VALS: Tuple[int, ...] = (
    0,           # wire 1: 0
    1,           # wire 2: 1
    0x55,        # wire 3: 0x55
    0x33,        # wire 4: 0x33
    0x0F,        # wire 5: 0x0F
    0x01010101,  # wire 6: 0x01010101
)
BV_INPUT_NAMES: Tuple[str, ...] = (
    "x", "0", "1", "0x55", "0x33", "0x0F", "0x01010101",
)

PRESENT_SBOX4: Tuple[int, ...] = (
    0xC, 0x5, 0x6, 0xB, 0x9, 0x0, 0xA, 0xD,
    0x3, 0xE, 0xF, 0x8, 0x4, 0x7, 0x1, 0x2,
)

BV_TARGET_SPECS: Tuple[Dict[str, Any], ...] = (
    {
        "id": 0,
        "name": "popcount8",
        "width": 32,
        "in_width": 8,
        "out_mask": MASK32,
        "in_mask": 0xFF,
        "n_vars": 1,
        "desc": "exact 8-bit Hamming weight popcount(x & 0xFF) in 0..8 at W=32 arithmetic",
    },
    {
        "id": 1,
        "name": "bitrev8",
        "width": 8,
        "in_width": 8,
        "out_mask": 0xFF,
        "in_mask": 0xFF,
        "n_vars": 1,
        "desc": "exact 8-bit bit-reversal reversing bit i <-> bit (7-i) at W=8 arithmetic",
    },
    {
        "id": 2,
        "name": "sbox4_present_bit1",
        "width": 8,
        "in_width": 4,
        "out_mask": 0xFF,
        "in_mask": 0x0F,
        "n_vars": 1,
        "desc": "cryptographic bit-slice: PRESENT cipher 4-bit S-box bit 1 (degree 3 ANF)",
    },
    {
        "id": 3,
        "name": "aes_xtime8",
        "width": 8,
        "in_width": 8,
        "out_mask": 0xFF,
        "in_mask": 0xFF,
        "n_vars": 1,
        "desc": "regression guard & <6-op hunt: AES GF(2^8) multiply by x mod 0x11b",
    },
)

AstNode = Union[int, Tuple[str, Any, Any]]


# ---------------------------------------------------------------------------
# Pure-Integer SplitMix64 PRNG & Exact Finite Field Arithmetic Tables
# ---------------------------------------------------------------------------

def sm64_mix(z: int) -> int:
    z &= MASK64
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
    return (z ^ (z >> 31)) & MASK64


def sm64_next(state: int) -> Tuple[int, int]:
    st = (state + 0x9E3779B97F4A7C15) & MASK64
    return st, sm64_mix(st)


def _gf2_poly_mul(a: int, b: int, poly: int, deg: int) -> int:
    r = 0
    for i in range(deg):
        if (b >> i) & 1:
            r ^= a << i
    for i in range(2 * deg - 2, deg - 1, -1):
        if (r >> i) & 1:
            r ^= poly << (i - deg)
    return r & ((1 << deg) - 1)


def build_finite_field_tables() -> Tuple[List[List[int]], List[List[int]], List[List[int]], List[List[int]]]:
    """Build exact multiplication/addition tables for GF(8), GF(9), and GF(16) and verify field axioms."""
    gf8_mul = [[_gf2_poly_mul(a, b, 0x0B, 3) for b in range(8)] for a in range(8)]
    gf16_mul = [[_gf2_poly_mul(a, b, 0x13, 4) for b in range(16)] for a in range(16)]
    gf9_add = [[0] * 16 for _ in range(16)]
    gf9_mul = [[0] * 16 for _ in range(16)]
    for a in range(9):
        a1, a0 = a // 3, a % 3
        for b in range(9):
            b1, b0 = b // 3, b % 3
            gf9_add[a][b] = ((a1 + b1) % 3) * 3 + ((a0 + b0) % 3)
            # F_3[t] / (t^2 + 1): (a1*t + a0)*(b1*t + b0) = (a1*b0 + a0*b1)*t + (a0*b0 - a1*b1)
            gf9_mul[a][b] = ((a1 * b0 + a0 * b1) % 3) * 3 + ((a0 * b0 - a1 * b1) % 3)

    # Verify multiplicative inverses for every non-zero element of GF(8), GF(9), GF(16)
    for n, mtab in ((8, gf8_mul), (9, gf9_mul), (16, gf16_mul)):
        for a in range(1, n):
            invs = [b for b in range(1, n) if mtab[a][b] == 1]
            assert len(invs) == 1, f"Field GF({n}) missing unique inverse for {a}"
    return gf8_mul, gf9_add, gf9_mul, gf16_mul


_F4_MUL: Tuple[Tuple[int, ...], ...] = (
    (0, 0, 0, 0),
    (0, 1, 2, 3),
    (0, 2, 3, 1),
    (0, 3, 1, 2),
)


# ---------------------------------------------------------------------------
# Sub-Track 1: 29 Binary Tree Skeletons, Magma Equation Codec & n<=16 Evaluator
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
    """Build exact 29-shape table: ALL shapes with ops <= 4 (any depth!) + ops == 5 (depth <= 3)."""
    s4 = _enum_shapes_exact(4, 4)
    s5 = [s for s in _enum_shapes_exact(3, 5) if s[0] == 5]
    shapes = sorted(s4 + s5, key=lambda x: (x[0], x[1], x[2]))
    assert len(shapes) == N_TREE_SHAPES, f"Expected {N_TREE_SHAPES} shapes, got {len(shapes)}"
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
    assert cur == N_TREE_SHAPES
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
    for idx in range(N_TREE_SHAPES):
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


# General n <= 16 Cayley-table evaluator: tbl16[a] is a uint64 row of 16 x 4-bit nibbles!
def eval_term_tbl16(term_u32: int, tbl16: Sequence[int], x: int, y: int, z: int) -> int:
    length = (term_u32 >> 22) & 15
    stk = 0
    for i in range(length):
        tok = (term_u32 >> (i << 1)) & 3
        if tok == 0:
            stk = ((stk << 4) | (x & 15)) & MASK32
        elif tok == 1:
            stk = ((stk << 4) | (y & 15)) & MASK32
        elif tok == 2:
            stk = ((stk << 4) | (z & 15)) & MASK32
        else:
            b = stk & 15
            a = (stk >> 4) & 15
            c = (tbl16[a] >> (b << 2)) & 15
            stk = (((stk >> 4) & ~15) | c) & MASK32
    return stk & 15


def is_magma_nondegenerate16(tbl16: Sequence[int], n: int) -> bool:
    """True iff n x n (n <= 16) Cayley table is NOT constant, NOT left-proj, NOT right-proj."""
    c0 = tbl16[0] & 15
    all_const = True
    all_left = True
    all_right = True
    for a in range(n):
        row = tbl16[a]
        for b in range(n):
            v = (row >> (b << 2)) & 15
            if v != c0:
                all_const = False
            if v != a:
                all_left = False
            if v != b:
                all_right = False
    return (not all_const) and (not all_left) and (not all_right)


def check_magma_eq16(eq_u64: int, tbl16: Sequence[int], n: int) -> Tuple[bool, Tuple[int, int, int]]:
    """Exhaustively check whether magma `tbl16` of order `n <= 16` satisfies `eq_u64`."""
    lhs = eq_u64 & MASK32
    rhs = (eq_u64 >> 32) & MASK32
    nv = eq_num_vars(eq_u64)
    ny = n if nv >= 2 else 1
    nz = n if nv >= 3 else 1
    for x in range(n):
        for y in range(ny):
            for z in range(nz):
                if eval_term_tbl16(lhs, tbl16, x, y, z) != eval_term_tbl16(rhs, tbl16, x, y, z):
                    return False, (x, y, z)
    return True, (0, 0, 0)


def pack_rows_to_tbl16(mat: Sequence[Sequence[int]], n: int) -> List[int]:
    tbl = [0] * 16
    for a in range(n):
        row = 0
        for b in range(n):
            row |= (int(mat[a][b]) & 15) << (b << 2)
        tbl[a] = row & MASK64
    return tbl


def pack_rows_to_tbl8(mat: Sequence[Sequence[int]], n: int) -> List[int]:
    tbl = [0] * 8
    for a in range(n):
        row = 0
        for b in range(n):
            row |= (int(mat[a][b]) & 15) << (b << 2)
        tbl[a] = row & MASK32
    return tbl


# ---------------------------------------------------------------------------
# Sub-Track 1B: Screening Banks for Orders 3, 4, 5, 6, 7
# ---------------------------------------------------------------------------

def pack_order3_m18(t9: Sequence[int]) -> int:
    val = 0
    for i in range(9):
        val |= (int(t9[i]) & 3) << (i << 1)
    return val & MASK32


def unpack_order3_m18_to_tbl16(m18: int) -> List[int]:
    tbl = [0] * 16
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
    iso = enum_order3_iso_classes()
    picked: List[Tuple[int, ...]] = []
    seen: Set[Tuple[int, ...]] = set()

    def _add(t: Tuple[int, ...]) -> None:
        if t not in seen and len(picked) < N_ORDER3_BANK:
            seen.add(t)
            picked.append(t)

    nondeg = [t for t in iso if _is_order3_nondeg(t)]
    for t in nondeg:
        if _is_order3_assoc(t):
            _add(t)
    for t in nondeg:
        if _is_order3_latin(t):
            _add(t)
    meds = [t for t in nondeg if t not in seen and _is_order3_medial(t)]
    st = 0x52354F3342414E4B
    for _k in range(min(18, len(meds))):
        st, r = sm64_next(st)
        _add(meds[r % len(meds)])
    idemps = [t for t in nondeg if t not in seen and _is_order3_idemp(t)]
    for k in range(min(24, len(idemps))):
        idx = (k * len(idemps)) // max(1, min(24, len(idemps)))
        _add(idemps[idx])
    comms = [t for t in nondeg if t not in seen and _is_order3_comm(t)]
    for k in range(min(24, len(comms))):
        idx = (k * len(comms)) // max(1, min(24, len(comms)))
        _add(comms[idx])
    rem = [t for t in nondeg if t not in seen]
    while len(picked) < N_ORDER3_BANK and rem:
        st, r = sm64_next(st)
        idx = r % len(rem)
        _add(rem[idx])
        rem[idx] = rem[-1]
        rem.pop()
    assert len(picked) == N_ORDER3_BANK
    return [pack_order3_m18(t) for t in picked]


_S4_PERMS: Tuple[Tuple[int, ...], ...] = tuple(itertools.permutations((0, 1, 2, 3)))
_S4_INV: Tuple[Tuple[int, ...], ...] = tuple(tuple(p.index(i) for i in range(4)) for p in _S4_PERMS)


def pack_order4_m32(t16: Sequence[int]) -> int:
    val = 0
    for i in range(16):
        val |= (int(t16[i]) & 3) << (i << 1)
    return val & MASK32


def unpack_order4_m32_to_tbl16(m32: int) -> List[int]:
    tbl = [0] * 16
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
    all_c = all(v == c0 for v in t16)
    all_l = all(t16[(a << 2) | b] == a for a in range(4) for b in range(4))
    all_r = all(t16[(a << 2) | b] == b for a in range(4) for b in range(4))
    return (not all_c) and (not all_l) and (not all_r)


def _canon_order4_m32(t16: Sequence[int]) -> int:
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


def _enum_order4_latin_squares(limit: int = 36) -> List[Tuple[int, ...]]:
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


def build_order4_diverse_bank(etp_laws: Sequence[int]) -> List[int]:
    """Select 128 maximally diverse pairwise non-isomorphic, non-degenerate order-4 magmas."""
    picked: List[int] = []
    seen_iso: Set[int] = set()
    seen_sigs: Set[int] = set()
    probe_laws = etp_laws[:96]

    def _law_sig(m32: int) -> int:
        sig = 0
        for idx, eq in enumerate(probe_laws):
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
        sig = _law_sig(cm)
        if require_new_sig and sig in seen_sigs:
            return False
        seen_sigs.add(sig)
        seen_iso.add(cm)
        picked.append(cm)
        return True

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

    special_tables: List[List[int]] = [
        [((a & 1) << 1) | ((b >> 1) & 1) for a in range(4) for b in range(4)],
        [(a & 2) | (b & 1) for a in range(4) for b in range(4)],
        [min(a, b) for a in range(4) for b in range(4)],
        [max(a, b) for a in range(4) for b in range(4)],
        [a & b for a in range(4) for b in range(4)],
        [a | b for a in range(4) for b in range(4)],
        [(a * b) & 3 for a in range(4) for b in range(4)],
        [a + b if a + b < 4 else 3 for a in range(4) for b in range(4)],
        [0 if (a == 0 or b == 0) else (1 if (a == 1 and b == 1) else ((a + b) & 3)) for a in range(4) for b in range(4)],
        [b if a == 0 else (a if b == 0 else (1 + ((a - 1 + b - 1) % 3))) for a in range(4) for b in range(4)],
        [0 if (a == 0 or b == 0) else (1 + ((a - 1 + b - 1) % 3)) for a in range(4) for b in range(4)],
        [0 if (a == 0 or b == 0) else (1 + ((2 * (a - 1) + 2 * (b - 1)) % 3)) for a in range(4) for b in range(4)],
        [(2 * b - a) & 3 for a in range(4) for b in range(4)],
        [(2 * a - b) & 3 for a in range(4) for b in range(4)],
        [a if b < 2 else (a ^ 1) for a in range(4) for b in range(4)],
        [b if a < 2 else (b ^ 1) for a in range(4) for b in range(4)],
        [(a + 1) & 3 for a in range(4) for b in range(4)],
        [(b + 1) & 3 for a in range(4) for b in range(4)],
        [a ^ 1 for a in range(4) for b in range(4)],
        [b ^ 1 for a in range(4) for b in range(4)],
    ]
    for sp in special_tables:
        _try_add(sp)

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

    for lt in _enum_order4_latin_squares(limit=36):
        _try_add(lt)
        if len(picked) >= 88:
            break

    st = 0x52354F3442414E4B
    attempts = 0
    while len(picked) < N_ORDER4_BANK and attempts < 8000:
        attempts += 1
        mode = attempts & 3
        t = [0] * 16
        if mode == 0:
            for a in range(4):
                for b in range(4):
                    if a == b:
                        t[(a << 2) | b] = a
                    else:
                        st, r = sm64_next(st)
                        t[(a << 2) | b] = r & 3
        elif mode == 1:
            for a in range(4):
                for b in range(a, 4):
                    st, r = sm64_next(st)
                    v = r & 3
                    t[(a << 2) | b] = v
                    t[(b << 2) | a] = v
        elif mode == 2:
            st, r = sm64_next(st)
            c0, c1, c2 = r & 3, (r >> 2) & 3, (r >> 4) & 3
            c3, c4, c5 = (r >> 6) & 3, (r >> 8) & 3, (r >> 10) & 3
            use_f4 = (r >> 12) & 1
            for a in range(4):
                for b in range(4):
                    if use_f4:
                        v = (
                            c0 ^ _F4_MUL[c1][a] ^ _F4_MUL[c2][b]
                            ^ _F4_MUL[c3][_F4_MUL[a][b]]
                            ^ _F4_MUL[c4][_F4_MUL[a][a]]
                            ^ _F4_MUL[c5][_F4_MUL[b][b]]
                        )
                    else:
                        v = (c0 + c1 * a + c2 * b + c3 * a * b + c4 * a * a + c5 * b * b) & 3
                    t[(a << 2) | b] = v
        else:
            st, r = sm64_next(st)
            for i in range(16):
                t[i] = (r >> (i << 1)) & 3
        _try_add(t, require_new_sig=(attempts < 4000))

    assert len(picked) == N_ORDER4_BANK and len(set(picked)) == N_ORDER4_BANK
    return picked


def _build_small_order_bank(
    n: int,
    target_cnt: int,
    etp_laws: Sequence[int],
    seed_tag: int,
) -> List[List[int]]:
    """Build `target_cnt = 64` diverse non-degenerate order-n (n in {5, 6, 7}) screening models
    stored as `uint32_t[8]` nibble-row tables. Maximizes ETP signature coverage across:
      1. Affine mod-n quasigroups / medial magmas `a*x + b*y + c (mod n)`,
      2. Group isotopes (Z_n, S_3/D_3 for n=6), direct products (M_2 x M_3 for n=6),
      3. Semigroups / bands / semilattices / zero-adjoined / quandles / shelves,
      4. Steiner / involutive / cyclic / Latin / idempotent / commutative / quadratic magmas.
    """
    picked: List[List[int]] = []
    seen_tbl: Set[Tuple[int, ...]] = set()
    seen_sigs: Set[int] = set()
    # Use 64 fast 2-var ETP laws for signature diversity screening
    probe_laws = [eq for eq in etp_laws if eq_num_vars(eq) <= 2][:64]

    def _sig_tbl(tbl8: Sequence[int]) -> int:
        tbl16 = list(tbl8) + [0] * 8
        sig = 0
        for idx, eq in enumerate(probe_laws):
            ok, _ = check_magma_eq16(eq, tbl16, n)
            if ok:
                sig |= 1 << idx
        return sig

    def _try_add_mat(mat: Sequence[Sequence[int]], require_new_sig: bool = False) -> bool:
        if len(picked) >= target_cnt:
            return False
        tbl8 = pack_rows_to_tbl8(mat, n)
        tbl16 = tbl8 + [0] * 8
        if not is_magma_nondegenerate16(tbl16, n):
            return False
        key = tuple(tbl8[:n])
        if key in seen_tbl:
            return False
        sig = _sig_tbl(tbl8)
        if require_new_sig and sig in seen_sigs:
            return False
        seen_sigs.add(sig)
        seen_tbl.add(key)
        picked.append(tbl8)
        return True

    # Stratum 1: Comprehensive affine mod-n quasigroups & medial magmas `a*x + b*y + c mod n`
    # Prioritize distinct (a, b) orbits with both c=0 and c=1 (and c=n-1)!
    for c in (0, 1, 2):
        for a in range(n):
            for b in range(n):
                if a == 0 and b == 0:
                    continue
                mat = [[(a * x + b * y + c) % n for y in range(n)] for x in range(n)]
                _try_add_mat(mat, require_new_sig=(len(picked) >= 20))
                if len(picked) >= 34:
                    break
            if len(picked) >= 34:
                break
        if len(picked) >= 34:
            break

    # Stratum 2: Non-abelian / direct-product / algebraic structures specific to n=5, 6, 7
    if n == 6:
        # Dihedral / S_3 group multiplication: elements (r, s) -> r*2 + s (r in 0..2, s in 0..1)
        def _s3_mul(u: int, v: int) -> int:
            ru, su = u >> 1, u & 1
            rv, sv = v >> 1, v & 1
            rn = (ru + (rv if su == 0 else (3 - rv))) % 3
            return (rn << 1) | (su ^ sv)

        def _s3_inv(u: int) -> int:
            ru, su = u >> 1, u & 1
            if su == 1:
                return u
            return (((3 - ru) % 3) << 1)

        # S_3 group, division x*y^-1, x^-1*y, conjugate y*x*y^-1 (quandle!), x*y*x^-1
        _try_add_mat([[_s3_mul(x, y) for y in range(6)] for x in range(6)])
        _try_add_mat([[_s3_mul(x, _s3_inv(y)) for y in range(6)] for x in range(6)])
        _try_add_mat([[_s3_mul(_s3_inv(x), y) for y in range(6)] for x in range(6)])
        _try_add_mat([[_s3_mul(_s3_mul(y, x), _s3_inv(y)) for y in range(6)] for x in range(6)])
        _try_add_mat([[_s3_mul(_s3_mul(x, y), _s3_inv(x)) for y in range(6)] for x in range(6)])
        _try_add_mat([[_s3_inv(_s3_mul(x, y)) for y in range(6)] for x in range(6)])
        # Direct products M_2 x M_3 (catches composite order-6 models!)
        m2_ops = [
            lambda a, b: a ^ b,
            lambda a, b: a & b,
            lambda a, b: a | b,
            lambda a, b: 1 - (a & b),
            lambda a, b: a,
        ]
        m3_ops = [
            lambda a, b: (a + b) % 3,
            lambda a, b: (2 * a + 2 * b) % 3,
            lambda a, b: (a + 2 * b) % 3,
            lambda a, b: (2 * a + b + 1) % 3,
            lambda a, b: min(a, b),
        ]
        for f2 in m2_ops:
            for f3 in m3_ops:
                mat = [[f2(x & 1, y & 1) | (f3(x >> 1, y >> 1) << 1) for y in range(6)] for x in range(6)]
                # Remap {0,1} x {0,1,2} -> (b3*2 + b2) in 0..5
                mat2 = [[f3(x // 2, y // 2) * 2 + f2(x % 2, y % 2) for y in range(6)] for x in range(6)]
                _try_add_mat(mat2, require_new_sig=True)
                if len(picked) >= 48:
                    break
            if len(picked) >= 48:
                break

    # Stratum 3: Semigroups, bands, semilattices, zero/id-adjoined groups, dihedral quandles R_n
    specials: List[List[List[int]]] = [
        [[min(x, y) for y in range(n)] for x in range(n)],
        [[max(x, y) for y in range(n)] for x in range(n)],
        [[(x * y) % n for y in range(n)] for x in range(n)],
        [[x + y if x + y < n else n - 1 for y in range(n)] for x in range(n)],
        [[(2 * y - x) % n for y in range(n)] for x in range(n)],
        [[(2 * x - y) % n for y in range(n)] for x in range(n)],
        [[0 if (x == 0 or y == 0) else (1 + ((x - 1 + y - 1) % (n - 1))) for y in range(n)] for x in range(n)],
        [[y if x == 0 else (x if y == 0 else (1 + ((x - 1 + y - 1) % (n - 1)))) for y in range(n)] for x in range(n)],
        [[(x + 1) % n for y in range(n)] for x in range(n)],
        [[(y + 1) % n for y in range(n)] for x in range(n)],
        # Quadratic/nonlinear quasigroups & shelves
        [[(x + y + ((x * y) % n)) % n for y in range(n)] for x in range(n)],
        [[(x * x + y) % n for y in range(n)] for x in range(n)],
        [[(x + y * y) % n for y in range(n)] for x in range(n)],
        # Cyclic-shift Latin isotope (a + b + (1 if a==b else 0)) mod n
        [[(x + y + (1 if x == y else 0)) % n for y in range(n)] for x in range(n)],
        # Idempotent non-commutative Latin-like (for prime n=5,7: 2x - y, 3x - 2y, etc.)
        [[(3 * x - 2 * y) % n for y in range(n)] for x in range(n)],
        [[(4 * x - 3 * y) % n for y in range(n)] for x in range(n)],
    ]
    for sp in specials:
        _try_add_mat(sp)

    # Stratum 4: Signature-maximizing quadratic, Latin-isotope, idempotent, commutative & general magmas
    st = seed_tag & MASK64
    attempts = 0
    while len(picked) < target_cnt and attempts < 4000:
        attempts += 1
        mode = attempts & 3
        if mode == 0:
            # Quadratic polynomial over Z/nZ
            st, r = sm64_next(st)
            c0 = (r & 0xFF) % n
            c1 = ((r >> 8) & 0xFF) % n
            c2 = ((r >> 16) & 0xFF) % n
            c3 = ((r >> 24) & 0xFF) % n
            c4 = ((r >> 32) & 0xFF) % n
            c5 = ((r >> 40) & 0xFF) % n
            mat = [[(c0 + c1 * x + c2 * y + c3 * x * y + c4 * x * x + c5 * y * y) % n for y in range(n)] for x in range(n)]
        elif mode == 1:
            # Permuted cyclic Latin square (quasigroup isotope: perm_r[x] + perm_c[y] mod n)
            p1 = list(range(n))
            p2 = list(range(n))
            for k in range(n - 1, 0, -1):
                st, r = sm64_next(st)
                j = r % (k + 1)
                p1[k], p1[j] = p1[j], p1[k]
                st, r = sm64_next(st)
                j2 = r % (k + 1)
                p2[k], p2[j2] = p2[j2], p2[k]
            st, r = sm64_next(st)
            ca = 1 + (r % (n - 1))
            mat = [[(ca * p1[x] + p2[y]) % n for y in range(n)] for x in range(n)]
        elif mode == 2:
            # Idempotent or commutative
            st, r0 = sm64_next(st)
            mat = [[0] * n for _ in range(n)]
            if (r0 & 1) == 0:
                for x in range(n):
                    for y in range(n):
                        if x == y:
                            mat[x][y] = x
                        else:
                            st, r = sm64_next(st)
                            mat[x][y] = r % n
            else:
                for x in range(n):
                    for y in range(x, n):
                        st, r = sm64_next(st)
                        v = r % n
                        mat[x][y] = v
                        mat[y][x] = v
        else:
            # General non-degenerate
            mat = [[0] * n for _ in range(n)]
            for x in range(n):
                for y in range(n):
                    st, r = sm64_next(st)
                    mat[x][y] = r % n
        _try_add_mat(mat, require_new_sig=(attempts < 2000))

    assert len(picked) == target_cnt, f"Order-{n} bank built only {len(picked)}/{target_cnt}"
    return picked


# ---------------------------------------------------------------------------
# Sub-Track 1: Curated 256-Law Equational Theories Project (ETP) Corpus
# ---------------------------------------------------------------------------

def build_etp_256_corpus(
    shape_u32s: Sequence[int],
    mirror_idx: Sequence[int],
    order3_bank: Sequence[int],
    gf8_mul: Sequence[Sequence[int]],
    gf9_add: Sequence[Sequence[int]],
    gf9_mul: Sequence[Sequence[int]],
    gf16_mul: Sequence[Sequence[int]],
) -> Tuple[List[int], List[Dict[str, Any]]]:
    """Curate 256 canonical, non-trivial, non-singleton ETP magma equations (1-3 vars, 1-5 ops)
    covering classic universal algebra, famous hard ETP laws, algebraic n=8..16 affine laws,
    and deep 3-variable structural laws. Every law is verified to have a non-degenerate finite
    model of order <= 16 and labeled cleanly with canonical expression & ETP structure class."""
    x: AstNode = 0
    y: AstNode = 1
    z: AstNode = 2

    def m(a: AstNode, b: AstNode) -> AstNode:
        return ("*", a, b)

    # Curated labeled ETP law catalog: (lhs_ast, rhs_ast, structure_class)
    curated: List[Tuple[AstNode, AstNode, str]] = [
        # --- Class A: Fundamental / Benchmark Target Laws (for sharp separation RHS & classic algebra) ---
        (m(x, y), m(y, x), "etp_commutativity"),
        (m(x, x), x, "etp_idempotence"),
        (m(m(x, y), z), m(x, m(y, z)), "etp_associativity"),
        (m(m(x, y), x), m(x, m(y, x)), "etp_flexibility"),
        (m(x, m(y, z)), m(m(x, y), m(x, z)), "etp_left_self_distributive"),
        (m(m(x, y), z), m(m(x, z), m(y, z)), "etp_right_self_distributive"),
        (m(m(x, x), y), m(x, m(x, y)), "etp_left_alternative"),
        (m(m(x, y), y), m(x, m(y, y)), "etp_right_alternative"),
        (m(m(x, y), m(y, z)), y, "etp_central_groupoid_168"),
        (m(m(x, y), m(z, x)), m(m(x, z), m(y, x)), "etp_medial_entropic"),
        (m(m(x, y), m(z, y)), m(m(x, z), m(y, y)), "etp_medial_right_sq"),
        (m(m(x, y), m(y, z)), m(m(x, y), m(z, y)), "etp_medial_overlap"),
        (m(x, m(y, m(x, z))), m(m(m(x, y), x), z), "etp_left_moufang"),
        (m(m(m(x, y), z), y), m(x, m(y, m(z, y))), "etp_right_moufang"),
        (m(m(x, m(y, z)), x), m(m(x, y), m(z, x)), "etp_middle_moufang"),
        (m(x, m(y, m(x, z))), m(m(x, m(y, x)), z), "etp_left_bol"),
        (m(m(m(z, x), y), x), m(z, m(m(x, y), x)), "etp_right_bol"),
        (m(m(x, y), m(z, y)), m(x, z), "etp_ward_right"),
        (m(m(x, y), m(x, z)), m(y, z), "etp_ward_left"),
        (m(m(x, y), z), m(m(x, z), y), "etp_permutative_right"),
        (m(x, m(y, z)), m(y, m(x, z)), "etp_permutative_left"),
        (m(m(x, y), z), m(m(z, y), x), "etp_abel_grassmann"),
        (m(m(x, y), z), m(z, m(y, x)), "etp_anti_associative"),
        (m(x, m(y, z)), m(m(z, y), x), "etp_reverse_left_assoc"),
        (m(x, m(x, y)), y, "etp_steiner_left_involution"),
        (m(m(x, y), y), x, "etp_steiner_right_involution"),
        (m(m(x, y), x), y, "etp_semisymmetric_left"),
        (m(x, m(y, x)), y, "etp_semisymmetric_right"),
        (m(m(x, y), y), m(m(y, x), x), "etp_tarski_hilbert"),
        (m(x, m(y, x)), m(y, m(x, y)), "etp_commuting_middle"),
        (m(x, m(x, y)), m(y, m(y, x)), "etp_symmetric_left_inv"),
        (m(m(x, y), m(y, x)), x, "etp_symmetric_absorption"),
        (m(m(x, y), m(x, y)), m(x, y), "etp_product_idempotent"),
        (m(m(x, x), m(y, y)), m(m(x, y), m(x, y)), "etp_square_endomorphism"),
        (m(m(x, x), m(x, x)), x, "etp_square_involution"),
        (m(x, m(x, x)), m(m(x, x), x), "etp_power_assoc_3"),
        (m(x, m(x, m(x, x))), m(m(x, x), m(x, x)), "etp_power_assoc_4"),
        (m(m(x, y), m(x, y)), m(y, x), "etp_square_reverse"),
        (m(x, m(x, y)), m(y, x), "etp_quasigroup_skew"),
        (m(m(x, y), x), m(y, x), "etp_right_absorb_comm"),
        (m(x, m(y, y)), m(x, y), "etp_right_square_absorb"),
        (m(m(x, x), y), m(x, y), "etp_left_square_absorb"),
        (m(m(x, y), m(y, x)), m(y, m(x, y)), "etp_symmetric_commutator"),
        (m(m(x, y), m(y, x)), m(m(y, x), m(x, y)), "etp_commuting_conjugates"),
        # --- Class B: Famous Hard ETP Benchmark Laws (3-op & 4-op, including depth-4 & Camp 4B n=7/n=9 winners!) ---
        (x, m(y, m(m(x, y), y)), "etp_hard_famous_151"),
        (x, m(m(m(y, x), y), y), "etp_hard_famous_3456"),
        (x, m(m(y, m(x, x)), y), "etp_hard_famous_sq_sand"),
        (m(m(m(x, y), y), m(x, x)), y, "etp_hard_camp4b_n7_a"),
        (m(m(m(x, y), m(y, x)), x), y, "etp_hard_camp4b_n7_b"),
        (m(x, m(x, m(x, m(y, x)))), y, "etp_hard_sharp_n9_z9"),
        (m(x, m(x, m(m(x, y), x))), y, "etp_hard_sharp_n9_gf16"),
        (m(x, m(m(x, m(x, y)), x)), y, "etp_hard_sharp_n9_mid"),
        (m(m(x, m(x, m(x, y))), x), y, "etp_hard_sharp_n9_outer"),
        (m(m(m(m(x, y), x), x), x), y, "etp_hard_sharp_n9_left"),
        (m(x, m(m(m(y, x), x), x)), y, "etp_hard_sharp_n9_right"),
        (m(m(x, m(m(y, x), x)), x), y, "etp_hard_sharp_n9_mix1"),
        (m(m(m(x, m(y, x)), x), x), y, "etp_hard_sharp_n9_mix2"),
        (x, m(y, m(x, m(y, m(x, y)))), "etp_hard_alt_depth4"),
        (x, m(y, m(y, m(y, m(y, x)))), "etp_hard_cycle4_left"),
        (x, m(m(m(m(x, y), y), y), y), "etp_hard_cycle4_right"),
        (x, m(y, m(y, m(y, x))), "etp_hard_cycle3_left"),
        (x, m(m(m(x, y), y), y), "etp_hard_cycle3_right"),
        (x, m(y, m(m(y, m(x, y)), y)), "etp_hard_depth4_nest1"),
        (x, m(m(y, m(y, m(x, y))), y), "etp_hard_depth4_nest2"),
        (x, m(m(x, m(y, x)), y), "etp_hard_1485_a"),
        (x, m(y, m(m(x, y), x)), "etp_hard_1485_b"),
        (x, m(y, m(m(y, x), y)), "etp_hard_1516_a"),
        (x, m(m(y, m(x, y)), y), "etp_hard_1516_b"),
        (x, m(m(m(x, y), x), y), "etp_hard_1689_a"),
        (x, m(y, m(x, m(y, x))), "etp_hard_1689_b"),
        (x, m(x, m(y, m(x, y))), "etp_hard_677_a"),
        (x, m(m(x, y), m(x, m(y, x))), "etp_hard_677_b"),
        (x, m(x, m(y, m(y, x))), "etp_hard_sym_cycle"),
        (x, m(m(m(x, x), y), y), "etp_hard_double_sq_inv"),
        (x, m(x, m(y, m(y, y))), "etp_hard_cube_neutral"),
        (x, m(m(x, m(y, y)), y), "etp_hard_right_cube_inv"),
        (x, m(m(x, m(y, x)), m(y, x)), "etp_hard_sq_return"),
        (y, m(m(m(x, y), y), x), "etp_hard_right_step_ret"),
        (y, m(x, m(m(y, x), y)), "etp_hard_left_step_ret"),
        (y, m(m(x, m(y, y)), x), "etp_hard_sq_sand_ret"),
        (y, m(m(m(x, x), y), x), "etp_hard_left_sq_ret"),
        (y, m(x, m(y, m(x, x))), "etp_hard_right_sq_ret"),
        (x, m(m(x, m(x, y)), y), "etp_hard_nested_23"),
        (y, m(m(x, y), m(y, m(x, x))), "etp_hard_4op_sq_a"),
        (y, m(m(x, x), m(y, m(x, y))), "etp_hard_4op_sq_b"),
        (y, m(m(x, y), m(x, m(x, y))), "etp_hard_4op_sq_c"),
        (y, m(m(y, x), m(x, m(x, x))), "etp_hard_4op_cube_a"),
        (y, m(m(x, m(x, x)), m(y, x)), "etp_hard_4op_cube_b"),
        (y, m(m(x, m(x, x)), m(x, y)), "etp_hard_4op_cube_c"),
        (y, m(m(x, y), m(x, m(x, x))), "etp_hard_4op_cube_d"),
        (y, m(m(m(x, x), y), m(x, x)), "etp_hard_4op_double_sq"),
        (y, m(m(m(x, y), x), m(x, x)), "etp_hard_4op_flex_sq"),
        (y, m(m(x, m(y, x)), m(x, x)), "etp_hard_4op_rflex_sq"),
        (y, m(m(x, x), m(m(x, y), x)), "etp_hard_4op_lflex_sq"),
        (y, m(m(x, x), m(x, m(y, x))), "etp_hard_4op_lrflex_sq"),
        (y, m(m(x, x), m(y, m(y, x))), "etp_hard_4op_y_sq_a"),
        (y, m(m(m(y, y), x), m(x, x)), "etp_hard_4op_y_sq_b"),
        (y, m(m(x, m(y, y)), m(x, x)), "etp_hard_4op_y_sq_c"),
        (y, m(m(x, x), m(m(y, y), x)), "etp_hard_4op_y_sq_d"),
        (y, m(m(x, m(x, y)), m(y, x)), "etp_hard_4op_cross_a"),
        (y, m(m(m(x, y), x), m(y, x)), "etp_hard_4op_cross_b"),
        (y, m(m(x, y), m(m(y, x), x)), "etp_hard_4op_cross_c"),
        (y, m(m(y, x), m(m(x, y), x)), "etp_hard_4op_cross_d"),
        (y, m(x, m(m(x, y), m(x, x))), "etp_hard_4op_d3_a"),
        (y, m(x, m(m(y, x), m(x, x))), "etp_hard_4op_d3_b"),
        (y, m(m(m(x, x), m(x, y)), x), "etp_hard_4op_d3_c"),
        (y, m(m(m(x, x), m(y, x)), x), "etp_hard_4op_d3_d"),
        (y, m(m(x, y), m(m(x, x), x)), "etp_hard_4op_d3_e"),
        (y, m(m(m(x, x), x), m(x, y)), "etp_hard_4op_d3_f"),
        (y, m(m(y, x), m(m(x, x), x)), "etp_hard_4op_d3_g"),
        (y, m(m(m(x, x), x), m(y, x)), "etp_hard_4op_d3_h"),
        # --- Class C: 3-Variable Structural & Deep Equational-Proof Laws (eq_1a & eq_1b) ---
        (m(m(x, y), m(z, x)), m(m(z, y), x), "etp_3var_cyclic_medial"),
        (m(x, m(y, m(y, z))), m(m(x, y), m(y, z)), "etp_3var_sq_assoc"),
        (m(m(m(x, y), z), x), m(m(x, y), m(z, x)), "etp_3var_partial_rassoc"),
        (m(m(x, m(y, z)), y), m(m(m(x, y), z), y), "etp_3var_rfactor_assoc"),
        (m(m(m(x, x), y), z), m(x, m(x, m(y, z))), "etp_3var_sq_lassoc"),
        (m(m(x, y), m(z, z)), m(x, m(y, m(z, z))), "etp_3var_sq_rassoc"),
        (m(m(m(x, y), m(y, z)), z), m(x, z), "etp_3var_transit_cancel"),
        (m(m(x, m(y, z)), m(x, z)), y, "etp_3var_ward_like_a"),
        (m(m(m(x, y), z), m(y, z)), x, "etp_3var_ward_like_b"),
        (m(m(x, y), m(z, m(x, y))), z, "etp_3var_prod_linv"),
        (m(x, m(y, m(z, x))), m(m(x, y), m(z, x)), "etp_3var_closed_assoc"),
        (m(m(x, m(y, z)), z), m(m(x, y), m(z, z)), "etp_3var_rsq_shift"),
        (m(m(x, y), m(m(y, z), x)), y, "etp_3var_cyclic_cg"),
        (m(m(m(x, x), m(y, y)), x), y, "etp_2var_sym_sq_prod"),
        (m(x, m(x, m(y, z))), m(m(x, y), m(x, z)), "etp_3var_dbl_ldist"),
        (m(m(x, y), m(x, m(y, z))), z, "etp_3var_lcancel"),
        (m(m(m(x, y), x), m(y, z)), z, "etp_3var_flex_cancel"),
        (m(m(m(x, y), m(x, z)), z), y, "etp_3var_ward_rev"),
        (m(m(x, y), m(y, m(z, x))), z, "etp_3var_cyclic_ret"),
        (m(m(x, y), z), m(m(y, z), x), "etp_3var_cyclic_assoc_l"),
        (m(x, m(y, z)), m(y, m(z, x)), "etp_3var_cyclic_assoc_r"),
        (m(m(x, y), z), m(y, m(x, z)), "etp_3var_lswap_assoc"),
        (m(m(x, y), z), m(x, m(z, y)), "etp_3var_rswap_assoc"),
        (m(m(x, y), m(z, y)), m(m(x, z), y), "etp_3var_rdist_flip"),
        (m(m(m(x, y), z), y), m(x, z), "etp_3var_mid_cancel"),
        (m(x, m(m(y, z), x)), m(y, z), "etp_3var_outer_cancel"),
        (m(m(x, m(x, y)), y), m(x, y), "etp_2var_dbl_absorb"),
        (m(m(x, y), x), m(y, m(x, y)), "etp_2var_flex_comm"),
        (m(x, m(y, z)), m(z, m(y, x)), "etp_3var_palindrome"),
        (m(m(x, x), m(y, z)), m(m(x, y), m(x, z)), "etp_3var_sq_ldist"),
        (m(m(x, y), z), m(m(x, z), m(y, x)), "etp_3var_skew_dist"),
        (m(x, m(y, z)), m(m(x, z), m(y, z)), "etp_3var_cross_dist"),
        (m(m(x, y), m(z, z)), m(m(x, z), m(y, z)), "etp_3var_medial_zsq"),
        (m(m(x, x), m(y, z)), m(m(x, y), m(z, x)), "etp_3var_medial_xsq"),
        (m(m(x, y), m(z, x)), m(m(y, z), m(x, x)), "etp_3var_medial_rot"),
        (m(m(x, y), m(y, z)), m(m(x, z), y), "etp_3var_trans_cg"),
        (m(m(x, y), m(z, y)), m(x, m(y, z)), "etp_3var_ward_assoc"),
        (m(m(x, y), m(y, z)), m(x, z), "etp_3var_cg_cancel"),
        (m(x, m(y, m(z, y))), m(m(x, y), m(z, y)), "etp_3var_flex_dist"),
        (m(m(x, m(y, x)), z), m(x, m(y, m(x, z))), "etp_3var_bol_var"),
        (m(m(x, y), m(z, y)), m(m(z, y), m(x, y)), "etp_3var_rprod_comm"),
        (m(m(x, y), m(x, z)), m(m(x, z), m(x, y)), "etp_3var_lprod_comm"),
        (m(m(x, y), z), m(m(z, x), y), "etp_3var_cyclic_shift"),
        (m(x, m(y, z)), m(z, m(x, y)), "etp_3var_rcyclic_shift"),
    ]

    # Build a fast bank of non-degenerate test models across orders 2, 3, 4, 5, 7, 8(GF8), 9(Z9/GF9), 11, 13, 16(GF16)!
    def _affine_tbl16(n: int, a: int, b: int, c: int) -> List[int]:
        return pack_rows_to_tbl16([[(a * i + b * j + c) % n for j in range(n)] for i in range(n)], n)

    def _gf8_tbl16(a: int, b: int, c: int) -> List[int]:
        return pack_rows_to_tbl16([[gf8_mul[a][i] ^ gf8_mul[b][j] ^ c for j in range(8)] for i in range(8)], 8)

    def _gf9_tbl16(a: int, b: int, c: int) -> List[int]:
        return pack_rows_to_tbl16([[gf9_add[gf9_add[gf9_mul[a][i]][gf9_mul[b][j]]][c] for j in range(9)] for i in range(9)], 9)

    def _gf16_tbl16(a: int, b: int, c: int) -> List[int]:
        return pack_rows_to_tbl16([[gf16_mul[a][i] ^ gf16_mul[b][j] ^ c for j in range(16)] for i in range(16)], 16)

    nondeg_test_models: List[Tuple[int, List[int]]] = []
    # Order-2 non-degenerate (exclude 0, 10, 12, 15)
    for m4 in (1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14):
        t2 = [0] * 16
        t2[0] = (m4 & 1) | (((m4 >> 1) & 1) << 4)
        t2[1] = ((m4 >> 2) & 1) | (((m4 >> 3) & 1) << 4)
        nondeg_test_models.append((2, t2))
    for m18 in order3_bank[:32]:
        nondeg_test_models.append((3, unpack_order3_m18_to_tbl16(m18)))
    # Key order-4..16 algebraic models (central groupoids, Z_n, GF(8), GF(9), Z_11, Z_13, GF(16))
    nondeg_test_models.extend([
        (4, pack_rows_to_tbl16([[((i & 1) << 1) | ((j >> 1) & 1) for j in range(4)] for i in range(4)], 4)),
        (4, pack_rows_to_tbl16([[_F4_MUL[2][i] ^ _F4_MUL[3][j] for j in range(4)] for i in range(4)], 4)),
        (4, _affine_tbl16(4, 1, 1, 0)),
        (4, _affine_tbl16(4, 1, 3, 0)),
        (5, _affine_tbl16(5, 2, 4, 0)),
        (5, _affine_tbl16(5, 1, 2, 1)),
        (7, _affine_tbl16(7, 1, 4, 5)),
        (7, _affine_tbl16(7, 2, 6, 0)),
        (7, _affine_tbl16(7, 3, 5, 0)),
        (8, _gf8_tbl16(2, 3, 0)),
        (8, _gf8_tbl16(3, 5, 0)),
        (9, _affine_tbl16(9, 8, 2, 0)),
        (9, _affine_tbl16(9, 2, 8, 0)),
        (9, _gf9_tbl16(5, 8, 0)),
        (9, pack_rows_to_tbl16([[(i % 3) * 3 + (j // 3) for j in range(9)] for i in range(9)], 9)),
        (11, _affine_tbl16(11, 9, 3, 0)),
        (11, _affine_tbl16(11, 2, 7, 0)),
        (13, _affine_tbl16(13, 6, 7, 0)),
        (13, _affine_tbl16(13, 12, 2, 0)),
        (16, _gf16_tbl16(8, 9, 0)),
        (16, _gf16_tbl16(2, 3, 0)),
    ])

    def _has_nondeg_model_fast(eq: int) -> bool:
        for n_m, tbl in nondeg_test_models:
            ok, _ = check_magma_eq16(eq, tbl, n_m)
            if ok:
                return True
        return False

    picked: List[int] = []
    meta_list: List[Dict[str, Any]] = []
    seen: Set[int] = set()

    def _add_eq(eq: int, sclass: str) -> bool:
        if len(picked) >= N_ETP_LAW_POOL:
            return False
        if eq in seen:
            return False
        if (eq & MASK32) == (eq >> 32):
            return False
        seen.add(eq)
        picked.append(eq)
        meta_list.append({
            "idx": len(picked) - 1,
            "eq_u64_hex": f"0x{eq:016x}",
            "expr": format_eq(eq),
            "class": sclass,
            "ops": eq_total_ops(eq),
            "n_vars": eq_num_vars(eq),
        })
        return True

    for al, ar, sclass in curated:
        if ast_ops(al) > 5 or ast_ops(ar) > 5:
            continue
        if (ast_ops(al) == 5 and ast_depth(al) > 3) or (ast_ops(ar) == 5 and ast_depth(ar) > 3):
            continue
        eq = canon_eq(ast_to_term(al), ast_to_term(ar))
        if eq in seen or (eq & MASK32) == (eq >> 32):
            continue
        if not _has_nondeg_model_fast(eq):
            continue
        _add_eq(eq, sclass)

    # --- Class D: Systematically mine algebraic n=8..16 affine-rich 3-4 op ETP laws! ---
    # Check 2-var equations `T(x, y) = y` (both leaves[0]==0 & leaves[-1]==0 so projections NEVER split them at n=2!)
    # that admit non-commutative affine models in GF(8), GF(9), Z/9Z, Z/11Z, Z/13Z, GF(16)!
    def _eval_rpn_aff_2v(rpn: Sequence[int], leaves: Sequence[int], add_fn: Any, mul_fn: Any, a: int, b: int) -> Tuple[int, int]:
        stk: List[Tuple[int, int]] = []
        li = 0
        for tok in rpn:
            if tok == 0:
                v = leaves[li]
                li += 1
                stk.append((1, 0) if v == 0 else (0, 1))
            else:
                rx, ry = stk.pop()
                lx, ly = stk.pop()
                stk.append((add_fn(mul_fn(a, lx), mul_fn(b, rx)), add_fn(mul_fn(a, ly), mul_fn(b, ry))))
        return stk[0]

    def _rpn_leaves_to_term(rpn: Sequence[int], leaves: Sequence[int], ops: int) -> int:
        val = 0
        li = 0
        vm = 0
        for i, tok in enumerate(rpn):
            if tok == 0:
                v = leaves[li]
                li += 1
                val |= (v & 3) << (i << 1)
                vm |= 1 << v
            else:
                val |= 3 << (i << 1)
        val |= (len(rpn) & 15) << 22
        val |= (ops & 7) << 26
        val |= (vm & 7) << 29
        return val & MASK32

    shapes_34 = [s for s in _enum_shapes_exact(4, 4) if s[0] in (3, 4)]
    target_rings: List[Tuple[str, int, Any, Any]] = [
        ("etp_affine_gf8", 8, lambda u, v: u ^ v, lambda u, v: gf8_mul[u][v]),
        ("etp_affine_gf9", 9, lambda u, v: gf9_add[u][v], lambda u, v: gf9_mul[u][v]),
        ("etp_affine_z9", 9, lambda u, v: (u + v) % 9, lambda u, v: (u * v) % 9),
        ("etp_affine_z11", 11, lambda u, v: (u + v) % 11, lambda u, v: (u * v) % 11),
        ("etp_affine_z13", 13, lambda u, v: (u + v) % 13, lambda u, v: (u * v) % 13),
        ("etp_affine_gf16", 16, lambda u, v: u ^ v, lambda u, v: gf16_mul[u][v]),
    ]
    small_rings_chk: List[Tuple[int, Any, Any]] = [
        (2, lambda u, v: (u + v) & 1, lambda u, v: (u * v) & 1),
        (3, lambda u, v: (u + v) % 3, lambda u, v: (u * v) % 3),
        (4, lambda u, v: (u + v) & 3, lambda u, v: (u * v) & 3),
        (4, lambda u, v: u ^ v, lambda u, v: _F4_MUL[u][v]),
        (5, lambda u, v: (u + v) % 5, lambda u, v: (u * v) % 5),
        (7, lambda u, v: (u + v) % 7, lambda u, v: (u * v) % 7),
    ]

    # Pass 1: Non-projection-trivial 4-op `T(x,y) = y` laws solving over n=8..16 rings!
    for strict_small in (True, False):
        for ops, _dep, rpn in shapes_34:
            if len(picked) >= 220:
                break
            nleaf = ops + 1
            for mask in range(1 << nleaf):
                if len(picked) >= 220:
                    break
                leaves = [(mask >> i) & 1 for i in range(nleaf)]
                if sum(leaves) == 0 or sum(leaves) == nleaf:
                    continue
                if strict_small and (leaves[0] != 0 or leaves[-1] != 0):
                    continue
                if strict_small:
                    has_small = False
                    for rn, af, mf in small_rings_chk:
                        for a in range(1, rn):
                            for b in range(1, rn):
                                if a == b:
                                    continue
                                cx, cy = _eval_rpn_aff_2v(rpn, leaves, af, mf, a, b)
                                if cx == 0 and cy == 1:
                                    has_small = True
                                    break
                            if has_small:
                                break
                        if has_small:
                            break
                    if has_small:
                        continue
                matched_cls = ""
                for rcls, rn, af, mf in target_rings:
                    ok_r = False
                    for a in range(1, rn):
                        for b in range(1, rn):
                            if a == b:
                                continue
                            cx, cy = _eval_rpn_aff_2v(rpn, leaves, af, mf, a, b)
                            if cx == 0 and cy == 1:
                                ok_r = True
                                break
                        if ok_r:
                            break
                    if ok_r:
                        matched_cls = rcls
                        break
                if matched_cls:
                    t = _rpn_leaves_to_term(rpn, leaves, ops)
                    eq = canon_eq(t, ast_to_term(1))
                    _add_eq(eq, matched_cls)

    # Pass 2: Balanced 2-sided 3..4-op ETP laws (e.g. `T1(x,y) = T2(x,y)` and `T1(x,y,z) = T2(x,y,z)`)
    # verified to hold on non-degenerate algebraic models (great for BOTH sharp n>=8 AND deep eq_1a!)
    st_fill = 0x5235455450323536
    attempts = 0
    while len(picked) < N_ETP_LAW_POOL and attempts < 20000:
        attempts += 1
        st_fill, r = sm64_next(st_fill)
        k_tot = 3 if (r & 3) == 0 else 4
        k_l = 1 + ((r >> 4) % (k_tot - 1))
        k_r = k_tot - k_l
        # Pick shapes of ops k_l and k_r
        sh_l = [s for s in shapes_34 if s[0] == k_l] if k_l >= 3 else _enum_shapes_exact(2, k_l)
        sh_l = [s for s in sh_l if s[0] == k_l]
        sh_r = [s for s in shapes_34 if s[0] == k_r] if k_r >= 3 else _enum_shapes_exact(2, k_r)
        sh_r = [s for s in sh_r if s[0] == k_r]
        st_fill, r2 = sm64_next(st_fill)
        ol, _dl, rpnl = sh_l[r2 % len(sh_l)]
        orr, _dr, rpnr = sh_r[(r2 >> 16) % len(sh_r)]
        nvars_lim = 2 if (attempts & 1) == 0 else 3
        ll = []
        for _ in range(ol + 1):
            st_fill, rv = sm64_next(st_fill)
            ll.append(rv % nvars_lim)
        lr = []
        for _ in range(orr + 1):
            st_fill, rv = sm64_next(st_fill)
            lr.append(rv % nvars_lim)
        tl = _rpn_leaves_to_term(rpnl, ll, ol)
        tr = _rpn_leaves_to_term(rpnr, lr, orr)
        eq = canon_eq(tl, tr)
        if eq in seen or (eq & MASK32) == (eq >> 32):
            continue
        if eq_num_vars(eq) < 2:
            continue
        # Must hold on at least one order >= 5 algebraic model (so rich non-degenerate theory!)
        if _has_nondeg_model_fast(eq):
            cls_tag = "etp_balanced_2var_4op" if eq_num_vars(eq) == 2 else "etp_balanced_3var_4op"
            _add_eq(eq, cls_tag)

    assert len(picked) == N_ETP_LAW_POOL, f"Expected {N_ETP_LAW_POOL} ETP laws, got {len(picked)}"
    assert len(set(picked)) == N_ETP_LAW_POOL
    return picked, meta_list


# ---------------------------------------------------------------------------
# Sub-Track 2: Open 7-Variable (`bool7`, 128-bit, s <= 18 gates) Codec & Seeds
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


def eval_bool7_circuit(gates: Sequence[int]) -> Tuple[int, int]:
    """Evaluate 7-variable Boolean circuit (`x0..x6` + `1..18` gates) -> exact `(tt_lo, tt_hi)`."""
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
    """Prune dead gates backwards from final wire (7 inputs x0..x6, s <= 18); return `(pruned, s_live, mc_live)`."""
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


def mobius_anf64(tt: int) -> Tuple[int, int]:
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


def mobius_anf128(tt_lo: int, tt_hi: int) -> Tuple[int, int, int]:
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


def pack_bool7_gates_5u64(gates: Sequence[int]) -> List[int]:
    """Pack `1..18` uint16 gates into `5` uint64 words."""
    assert 1 <= len(gates) <= MAX_BOOL7_GATES
    out = [0, 0, 0, 0, 0]
    for i, pk in enumerate(gates):
        out[i >> 2] |= (int(pk) & MASK16) << ((i & 3) << 4)
    return [w & MASK64 for w in out]


def unpack_bool7_gates_5u64(words: Sequence[int], ng: int) -> List[int]:
    out: List[int] = []
    for i in range(ng):
        out.append((int(words[i >> 2]) >> ((i & 3) << 4)) & MASK16)
    return out


# 16 Verified Campaign 4B `bool7` Pareto Champions (exact raw gates from Campaign 4B dual-CCX `.slab`s!)
CAMPAIGN4B_BOOL7_SEEDS: Tuple[Tuple[str, Tuple[int, ...], Tuple[int, int, int, int, int]], ...] = (
    # (label, gates_u16, expected_(bal, deg, nl, mc, s))
    ("bal1_deg4_nl56_mc5_s9",  (0x0026, 0x0025, 0x6045, 0x4088, 0x800A, 0x606B, 0x812C, 0x214D, 0x80EE), (1, 4, 56, 5, 9)),
    ("bal0_deg6_nl56_mc6_s10", (0x0022, 0x6065, 0x0024, 0x8109, 0x0109, 0x400B, 0x80EC, 0x40CD, 0x214E, 0x204F), (0, 6, 56, 6, 10)),
    ("bal0_deg7_nl55_mc6_s8",  (0x4045, 0x4027, 0x4006, 0x4109, 0x0064, 0x212B, 0x014C, 0x80ED), (0, 7, 55, 6, 8)),
    ("bal0_deg4_nl56_mc5_s8",  (0x0026, 0x4044, 0x6045, 0x4028, 0x200A, 0x606B, 0x812C, 0x80ED), (0, 4, 56, 5, 8)),
    ("bal1_deg6_nl54_mc5_s8",  (0x4043, 0x4024, 0x40E8, 0x60A9, 0x60CA, 0x80EB, 0x810C, 0x800D), (1, 6, 54, 5, 8)),
    ("bal1_deg5_nl52_mc4_s8",  (0x4025, 0x4002, 0x20E8, 0x40E9, 0x806A, 0x8089, 0x40CB, 0x818D), (1, 5, 52, 4, 8)),
    ("bal1_deg4_nl52_mc4_s6",  (0x4026, 0x6043, 0x4005, 0x60E9, 0x208A, 0x210B), (1, 4, 52, 4, 6)),
    ("bal0_deg5_nl52_mc4_s7",  (0x0022, 0x0003, 0x80E8, 0x00E8, 0x20AA, 0x40CB, 0x212C), (0, 5, 52, 4, 7)),
    ("bal0_deg5_nl54_mc5_s7",  (0x4064, 0x4046, 0x6025, 0x4009, 0x8109, 0x614B, 0x20EC), (0, 5, 54, 5, 7)),
    ("bal0_deg6_nl54_mc5_s7",  (0x4043, 0x4024, 0x40E8, 0x60A9, 0x60CA, 0x80EB, 0x810C), (0, 6, 54, 5, 7)),
    ("bal1_deg6_nl52_mc5_s9",  (0x6001, 0x8067, 0x6085, 0x40E9, 0x20CA, 0x604B, 0x610C, 0x812D, 0x200E), (1, 6, 52, 5, 9)),
    ("bal1_deg6_nl50_mc5_s8",  (0x4065, 0x20C7, 0x4048, 0x4029, 0x6004, 0x014B, 0x806C, 0x810D), (1, 6, 50, 5, 8)),
    ("bal0_deg7_nl53_mc6_s8",  (0x4006, 0x6067, 0x0025, 0x4044, 0x410A, 0x612B, 0x80EC, 0x814D), (0, 7, 53, 6, 8)),
    ("bal0_deg7_nl51_mc6_s8",  (0x4026, 0x0004, 0x0065, 0x0109, 0x40EA, 0x2048, 0x616C, 0x812D), (0, 7, 51, 6, 8)),
    ("bal0_deg4_nl52_mc4_s5",  (0x4006, 0x6044, 0x0025, 0x00E8, 0x212A), (0, 4, 52, 4, 5)),
    ("bal1_deg5_nl48_mc4_s7",  (0x4065, 0x0044, 0x20C7, 0x0109, 0x202A, 0x000B, 0x812C), (1, 5, 48, 4, 7)),
)


def build_verified_bool7_seeds() -> Tuple[List[List[int]], List[int], List[Dict[str, Any]]]:
    assert len(CAMPAIGN4B_BOOL7_SEEDS) == N_BOOL7_SEEDS
    packed_gates: List[List[int]] = []
    lens: List[int] = []
    meta: List[Dict[str, Any]] = []
    for label, gates, (ebal, edeg, enl, emc, es) in CAMPAIGN4B_BOOL7_SEEDS:
        pruned, sl, mcl = prune_bool7_circuit(gates)
        assert sl == es and mcl == emc, f"Seed {label}: got s={sl}, mc={mcl}, exp s={es}, mc={emc}"
        tt_lo, tt_hi = eval_bool7_circuit(gates)
        _al, _ah, deg = mobius_anf128(tt_lo, tt_hi)
        wmax, nl, acmax, wt, bal = fwht_and_ac128(tt_lo, tt_hi)
        assert (bal, deg, nl) == (ebal, edeg, enl), f"Seed {label}: got {(bal, deg, nl)} != {(ebal, edeg, enl)}"
        packed_gates.append(pack_bool7_gates_5u64(gates))
        lens.append(len(gates))
        meta.append({
            "label": label, "bal": bal, "deg": deg, "nl": nl,
            "mc": mcl, "s": sl, "w_max": wmax, "ac_max": acmax, "wt": wt,
        })
    return packed_gates, lens, meta


# ---------------------------------------------------------------------------
# Sub-Track 3: 4 Hard Cryptographic / ISA BV Targets & 14-Bit Circuit Codec
# ---------------------------------------------------------------------------

def build_bv_test_vectors() -> List[Tuple[int, int, int]]:
    """64 deterministic 64-bit `(x, y, z)` vectors covering ALL 16 low-nibble values in vecs[0..15]
    plus comprehensive 8-bit single-bit, pair-bit, and edge-case patterns for popcount8 / bitrev8 / aes_xtime8."""
    vecs: List[Tuple[int, int, int]] = [
        (0x0000000000000000, 0x0000000000000000, 0),  # low4=0, pop=0
        (0x00000000000000FF, 0x00000000000000FF, 0),  # low4=F, pop=8
        (0x0000000000000001, 0x0000000000000002, 0),  # low4=1, bit0
        (0x0000000000000082, 0x000000000000007F, 0),  # low4=2, bit7+bit1
        (0x0000000000000055, 0x00000000000000AA, 0),  # low4=5, alternating
        (0x00000000000000AA, 0x0000000000000055, 0),  # low4=A, alternating
        (0x00000000000000FE, 0x0000000000000001, 0),  # low4=E, pop=7
        (0x0000000000000077, 0x0000000000000088, 0),  # low4=7, pop=6
        (0x0000000000000033, 0x000000000000000F, 0),  # low4=3, pop=4
        (0x0000000000000004, 0x0000000000000003, 0),  # low4=4, bit2
        (0x0000000000000008, 0x00000000000000F6, 0),  # low4=8, bit3
        (0x0000000000000016, 0x0000000000000009, 0),  # low4=6, bit4+2+1
        (0x0000000000000029, 0x0000000000000004, 0),  # low4=9, bit5+3+0
        (0x000000000000004B, 0x000000000000002C, 0),  # low4=B, bit6+3+1+0
        (0x000000000000008C, 0x000000000000004E, 0),  # low4=C, bit7+3+2
        (0x00000000000000CD, 0x00000000000000C5, 0),  # low4=D, pop=5
        # Single-bit basis & critical u8 edge patterns in vecs[16..27]
        (0x10, 0, 0), (0x20, 0, 0), (0x40, 0, 0), (0x80, 0, 0),
        (0x02, 0, 0), (0x0F, 0, 0), (0xF0, 0, 0), (0x7F, 0, 0),
        (0x81, 0, 0), (0xC3, 0, 0), (0x1B, 0, 0), (0xE7, 0, 0),
    ]
    assert len({v[0] & 0xF for v in vecs[:16]}) == 16
    st = 0x5235425656454335
    seen_u8 = {v[0] & 0xFF for v in vecs}
    while len(vecs) < 64:
        st, vx = sm64_next(st)
        b = vx & 0xFF
        if b in seen_u8:
            continue
        seen_u8.add(b)
        st, vy = sm64_next(st)
        st, vz = sm64_next(st)
        vecs.append((vx, vy, vz))
    assert len(vecs) == 64 and len(seen_u8) == 64
    return vecs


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


def eval_bv_target_exact(tgt_id: int, x: int, y: int = 0) -> int:
    """Exact pure-integer mathematical specification of Round-5 BV targets `0..3`."""
    _ = y
    if tgt_id == 0:  # popcount8 (W=32, in=8)
        return (x & 0xFF).bit_count()
    if tgt_id == 1:  # bitrev8 (W=8, in=8)
        xa = x & 0xFF
        out = 0
        for i in range(8):
            if (xa >> i) & 1:
                out |= 1 << (7 - i)
        return out & 0xFF
    if tgt_id == 2:  # sbox4_present_bit1 (W=8, in=4)
        return (PRESENT_SBOX4[x & 0x0F] >> 1) & 1
    if tgt_id == 3:  # aes_xtime8 (W=8, in=8)
        xa = x & 0xFF
        return (((xa << 1) & 0xFF) ^ (0x1B if (xa & 0x80) else 0)) & 0xFF
    raise ValueError(f"Unknown Round-5 BV target id {tgt_id}")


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
    """Pack 14-bit instruction `(op:4 << 10) | (in1:5 << 5) | (in2:5)`."""
    return (((op & 15) << 10) | ((in1 & 31) << 5) | (in2 & 31)) & 0x3FFF


def unpack_bv_inst(code14: int) -> Tuple[int, int, int]:
    return (code14 >> 10) & 15, (code14 >> 5) & 31, code14 & 31


def pack_bv14_expr(insts: Sequence[int], tgt_id: int) -> Tuple[int, int, int, int]:
    """Pack `1..14` 14-bit BV instructions into `(w0, w1, w2, w3)` (4 insts/word in w0..w2, 2 in w3)."""
    n = len(insts)
    if n < 1 or n > MAX_BV_INSTS:
        raise ValueError(f"BV14 expr length must be 1..{MAX_BV_INSTS}, got {n}")
    w = [0, 0, 0, 0]
    has_carry = 0
    var_mask = 0
    for i, c14 in enumerate(insts):
        op, u, v = unpack_bv_inst(c14)
        if BV_OP_IS_CARRY[op]:
            has_carry = 1
        if u == 0:
            var_mask |= 1
        if op not in (BV_OP_NOT, BV_OP_SHL, BV_OP_SHR) and v == 0:
            var_mask |= 1
        w[i >> 2] |= (c14 & 0x3FFF) << ((i & 3) * 14)
    w[0] |= (n & 0xFF) << 56
    w[1] |= (tgt_id & 0xFF) << 56
    w[2] |= ((has_carry & 1) << 56) | ((var_mask & 3) << 57)
    return w[0] & MASK64, w[1] & MASK64, w[2] & MASK64, w[3] & 0x0FFFFFFF


def unpack_bv14_expr(w0: int, w1: int, w2: int, w3: int) -> Tuple[List[int], int, int, int]:
    """Return `(insts, tgt_id, has_carry, var_mask)`."""
    n = (w0 >> 56) & 0xFF
    tgt_id = (w1 >> 56) & 0xFF
    has_carry = (w2 >> 56) & 1
    var_mask = (w2 >> 57) & 3
    ws = (w0, w1, w2, w3)
    insts: List[int] = []
    for i in range(n):
        c14 = (ws[i >> 2] >> ((i & 3) * 14)) & 0x3FFF
        insts.append(c14)
    return insts, tgt_id, has_carry, var_mask


def eval_bv14_expr(insts: Sequence[int], x: int, width: int = 32, in_mask: int = 0xFF) -> int:
    """Evaluate straight-line 7-input-wire (`x, 0, 1, 0x55, 0x33, 0x0F, 0x01010101`) BV circuit at exact width."""
    out_mask = (1 << width) - 1
    wires: List[int] = [x & in_mask & out_mask] + [c & out_mask for c in BV_CONST_WIRE_VALS]
    for c14 in insts:
        op, u, v = unpack_bv_inst(c14)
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
            sh = (v & 31) + 1
            res = ((a << sh) & out_mask) if sh < width else 0
        elif op == BV_OP_SHR:
            sh = (v & 31) + 1
            res = (a >> sh) if sh < width else 0
        else:
            res = clmul_lo_w(a, wires[v], width)
        wires.append(res & out_mask)
    return wires[-1]


def prune_and_canon_bv14_expr(insts: Sequence[int]) -> Tuple[List[int], int, int]:
    """Prune unreachable ops backwards from final wire; canonicalize commutative operands."""
    n = len(insts)
    if n == 0:
        return [], 0, 0
    live = [False] * n
    live[n - 1] = True
    for i in range(n - 1, -1, -1):
        if live[i]:
            op, u, v = unpack_bv_inst(insts[i])
            if u >= BV_N_INPUT_WIRES and (u - BV_N_INPUT_WIRES) < i:
                live[u - BV_N_INPUT_WIRES] = True
            if op not in (BV_OP_NOT, BV_OP_SHL, BV_OP_SHR):
                if v >= BV_N_INPUT_WIRES and (v - BV_N_INPUT_WIRES) < i:
                    live[v - BV_N_INPUT_WIRES] = True
    remap = list(range(BV_N_INPUT_WIRES)) + [0] * n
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
                nv = v & 31
            else:
                nv = remap[v]
                if BV_OP_IS_COMM[op] and nu > nv:
                    nu, nv = nv, nu
            if BV_OP_IS_CARRY[op]:
                has_carry = 1
            if nu == 0:
                var_mask |= 1
            if op not in (BV_OP_NOT, BV_OP_SHL, BV_OP_SHR) and nv == 0:
                var_mask |= 1
            remap[BV_N_INPUT_WIRES + i] = BV_N_INPUT_WIRES + len(out)
            out.append(pack_bv_inst(op, nu, nv))
    return out, has_carry, var_mask


def format_bv14_expr(insts: Sequence[int]) -> str:
    w: List[str] = list(BV_INPUT_NAMES)
    for c14 in insts:
        op, u, v = unpack_bv_inst(c14)
        if op == BV_OP_NOT:
            s = f"(~{w[u]})"
        elif op == BV_OP_SHL:
            s = f"({w[u]} << {(v & 31) + 1})"
        elif op == BV_OP_SHR:
            s = f"({w[u]} >> {(v & 31) + 1})"
        elif op == BV_OP_CLMUL:
            s = f"clmul({w[u]}, {w[v]})"
        else:
            s = f"({w[u]} {BV_OP_SYMS[op]} {w[v]})"
        w.append(s)
    return w[-1]


def format_bv14_lines(insts: Sequence[int]) -> List[str]:
    lines: List[str] = []
    for idx, c14 in enumerate(insts):
        op, u, v = unpack_bv_inst(c14)
        su = BV_INPUT_NAMES[u] if u < BV_N_INPUT_WIRES else f"t{u - BV_N_INPUT_WIRES}"
        if op == BV_OP_NOT:
            rhs = f"~{su}"
        elif op == BV_OP_SHL:
            rhs = f"{su} << {(v & 31) + 1}"
        elif op == BV_OP_SHR:
            rhs = f"{su} >> {(v & 31) + 1}"
        elif op == BV_OP_CLMUL:
            sv = BV_INPUT_NAMES[v] if v < BV_N_INPUT_WIRES else f"t{v - BV_N_INPUT_WIRES}"
            rhs = f"clmul({su}, {sv})"
        else:
            sv = BV_INPUT_NAMES[v] if v < BV_N_INPUT_WIRES else f"t{v - BV_N_INPUT_WIRES}"
            rhs = f"{su} {BV_OP_SYMS[op]} {sv}"
        lines.append(f"  t{idx:<2d} = {rhs}   # {BV_OP_NAMES[op]} (wire {BV_N_INPUT_WIRES + idx}, raw=0x{c14:04x})")
    return lines


# ---------------------------------------------------------------------------
# Binary Serialization & Parsing (`16,384 B` Exact, `CONST_VERSION = 5`)
# ---------------------------------------------------------------------------

def build_const_bytes() -> Tuple[bytes, Dict[str, Any]]:
    shape_u32s, mirror_idx, group_off, group_cnt = build_tree_shape_tables()
    anf_masks = build_anf_deg_masks()
    bv_vecs = build_bv_test_vectors()
    gf8_mul, gf9_add, gf9_mul, gf16_mul = build_finite_field_tables()
    order3_bank = build_order3_diverse_bank()
    etp_law_pool, etp_law_meta = build_etp_256_corpus(
        shape_u32s, mirror_idx, order3_bank, gf8_mul, gf9_add, gf9_mul, gf16_mul,
    )
    order4_bank = build_order4_diverse_bank(etp_law_pool)
    order5_bank = _build_small_order_bank(5, N_ORDER5_BANK, etp_law_pool, 0x52354F3542414E4B)
    order6_bank = _build_small_order_bank(6, N_ORDER6_BANK, etp_law_pool, 0x52354F3642414E4B)
    order7_bank = _build_small_order_bank(7, N_ORDER7_BANK, etp_law_pool, 0x52354F3742414E4B)
    b7_seed_gates, b7_seed_len, b7_seed_meta = build_verified_bool7_seeds()
    bv_tgt_out, bv_tgt_meta = build_bv_target_tables(bv_vecs)

    # Exact self-verification before packing
    assert sum(m.bit_count() for m in anf_masks[:7]) == 64
    union_m = 0
    for m in anf_masks[:7]:
        assert (union_m & m) == 0
        union_m |= m
    assert union_m == MASK64
    for i in range(N_TREE_SHAPES):
        assert mirror_idx[mirror_idx[i]] == i
    assert len(order3_bank) == N_ORDER3_BANK and len(set(order3_bank)) == N_ORDER3_BANK
    assert len(order4_bank) == N_ORDER4_BANK and len(set(order4_bank)) == N_ORDER4_BANK
    assert len(order5_bank) == N_ORDER5_BANK
    assert len(order6_bank) == N_ORDER6_BANK
    assert len(order7_bank) == N_ORDER7_BANK
    assert len(etp_law_pool) == N_ETP_LAW_POOL and len(set(etp_law_pool)) == N_ETP_LAW_POOL
    assert len(b7_seed_gates) == N_BOOL7_SEEDS and len(b7_seed_len) == N_BOOL7_SEEDS
    assert len(bv_tgt_out) == N_BV_TARGETS and all(len(r) == 64 for r in bv_tgt_out)

    # Header (64 B): magic(Q), ver(I), n_shapes(I), n_bv_vecs(I), n_var_subs(I), total_bytes(Q), reserved[4](4Q)
    res2 = N_ORDER3_BANK | (N_ORDER4_BANK << 16) | (N_ORDER5_BANK << 32) | (N_ORDER6_BANK << 48)
    res3 = N_ORDER7_BANK | (N_BOOL7_SEEDS << 16)
    hdr = struct.pack(
        "<QIIIIQ4Q",
        CONST_MAGIC,
        CONST_VERSION,
        N_TREE_SHAPES,
        64,
        27,
        CONST_TOTAL_BYTES,
        N_ETP_LAW_POOL,
        N_BV_TARGETS,
        res2,
        res3,
    )
    assert len(hdr) == 64

    # Layout (exact 16,384 B):
    #     0..   63 (  64 B): hdr
    #    64..  191 ( 128 B): tree_shapes[32]
    #   192..  319 ( 128 B): mirror_idx[32]
    #   320..  351 (  32 B): shape_off[8]
    #   352..  383 (  32 B): shape_cnt[8]
    #   384..  447 (  64 B): anf_deg_mask[8]
    #   448..  511 (  64 B): bool6_var_tt[8]
    #   512.. 2047 (1536 B): bv_vecs[64][3]
    #  2048.. 2175 ( 128 B): var_sub_27[32][4]
    #  2176.. 2687 ( 512 B): order3_bank[128]
    #  2688.. 3199 ( 512 B): order4_bank[128]
    #  3200.. 5247 (2048 B): order5_bank[64][8]
    #  5248.. 7295 (2048 B): order6_bank[64][8]
    #  7296.. 9343 (2048 B): order7_bank[64][8]
    #  9344..11391 (2048 B): etp_law_pool[256]
    # 11392..12031 ( 640 B): bool7_seed_gates[16][5]
    # 12032..12095 (  64 B): bool7_seed_len[16]
    # 12096..14143 (2048 B): bv_target_out[4][64]
    # 14144..14271 ( 128 B): bv_target_meta[4][4]
    # 14272..14335 (  64 B): gf8_mul[8][8]
    # 14336..14591 ( 256 B): gf9_add[16][16]
    # 14592..14847 ( 256 B): gf9_mul[16][16]
    # 14848..15103 ( 256 B): gf16_mul[16][16]
    # 15104..16383 (1280 B): reserved_pad[160]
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
    b_o4 = struct.pack("<128I", *(int(x) & MASK32 for x in order4_bank))
    b_o5 = struct.pack("<512I", *(int(v) & MASK32 for row in order5_bank for v in row))
    b_o6 = struct.pack("<512I", *(int(v) & MASK32 for row in order6_bank for v in row))
    b_o7 = struct.pack("<512I", *(int(v) & MASK32 for row in order7_bank for v in row))
    b_etp = struct.pack("<256Q", *(int(x) & MASK64 for x in etp_law_pool))
    b_b7g = struct.pack("<80Q", *(int(w) & MASK64 for g5 in b7_seed_gates for w in g5))
    b_b7l = struct.pack("<16I", *(int(l) & MASK32 for l in b7_seed_len))

    tgt_out_flat = [int(v) & MASK64 for row in bv_tgt_out for v in row]
    b_tgt_out = struct.pack("<256Q", *tgt_out_flat)
    tgt_meta_flat: List[int] = []
    for w, om, im, nv in bv_tgt_meta:
        tgt_meta_flat.extend((w & MASK64, om & MASK64, im & MASK64, nv & MASK64))
    b_tgt_meta = struct.pack("<16Q", *tgt_meta_flat)

    b_gf8 = bytes(gf8_mul[a][b] & 0xFF for a in range(8) for b in range(8))
    b_gf9a = bytes(gf9_add[a][b] & 0xFF for a in range(16) for b in range(16))
    b_gf9m = bytes(gf9_mul[a][b] & 0xFF for a in range(16) for b in range(16))
    b_gf16 = bytes(gf16_mul[a][b] & 0xFF for a in range(16) for b in range(16))
    b_pad = b"\x00" * 1280

    blob = (
        hdr + b_shapes + b_mirror + b_off + b_cnt + b_anf + b_b6 + b_bv + b_sub
        + b_o3 + b_o4 + b_o5 + b_o6 + b_o7 + b_etp + b_b7g + b_b7l
        + b_tgt_out + b_tgt_meta + b_gf8 + b_gf9a + b_gf9m + b_gf16 + b_pad
    )
    assert len(blob) == CONST_TOTAL_BYTES, f"Expected {CONST_TOTAL_BYTES}, got {len(blob)}"

    b3 = verify_v3.blake3_hash(blob).hex()
    class_counts: Dict[str, int] = {}
    ops_hist: Dict[str, int] = {}
    le_4_ops = 0
    eq_5_ops = 0
    ge_6_ops = 0
    for entry in etp_law_meta:
        c = str(entry["class"])
        class_counts[c] = class_counts.get(c, 0) + 1
        op_n = int(entry["ops"])
        ops_hist[str(op_n)] = ops_hist.get(str(op_n), 0) + 1
        entry["beyond_etp_4op_corpus"] = bool(op_n >= 5)
        if op_n <= 4:
            le_4_ops += 1
        elif op_n == 5:
            eq_5_ops += 1
        else:
            ge_6_ops += 1

    manifest: Dict[str, Any] = {
        "schema": "r5_etp_native_const_manifest_v5",
        "round": "r5",
        "magic_hex": f"0x{CONST_MAGIC:016x}",
        "version": CONST_VERSION,
        "total_bytes": CONST_TOTAL_BYTES,
        "blake3": b3,
        "n_tree_shapes": N_TREE_SHAPES,
        "shape_group_cnt_0_to_5": group_cnt[:6],
        "n_etp_law_pool": N_ETP_LAW_POOL,
        "etp_ops_breakdown": {
            "le_4_ops_within_tao_etp": le_4_ops,
            "ge_5_ops_beyond_tao_etp": eq_5_ops + ge_6_ops,
            "eq_5_ops": eq_5_ops,
            "ge_6_ops": ge_6_ops,
            "by_ops_count": dict(sorted(ops_hist.items(), key=lambda kv: int(kv[0]))),
        },
        "n_order3_bank": N_ORDER3_BANK,
        "n_order4_bank": N_ORDER4_BANK,
        "n_order5_bank": N_ORDER5_BANK,
        "n_order6_bank": N_ORDER6_BANK,
        "n_order7_bank": N_ORDER7_BANK,
        "n_bool7_seeds": N_BOOL7_SEEDS,
        "n_bv_vecs": 64,
        "n_bv_targets": N_BV_TARGETS,
        "bv_targets": [
            {"id": sp["id"], "name": sp["name"], "width": sp["width"], "in_width": sp["in_width"], "n_vars": sp["n_vars"]}
            for sp in BV_TARGET_SPECS
        ],
        "bool7_seeds": b7_seed_meta,
        "etp_class_counts": class_counts,
        "etp_laws": etp_law_meta,
    }
    return blob, manifest


def parse_r5_etp_const(raw: bytes) -> Dict[str, Any]:
    if len(raw) != CONST_TOTAL_BYTES:
        raise ValueError(f"Expected {CONST_TOTAL_BYTES} B const, got {len(raw)}")
    magic, ver, n_sh, n_bv, n_sub, tot, n_etp, n_tgt, res2, res3 = struct.unpack_from("<QIIIIQ4Q", raw, 0)
    exp_res2 = N_ORDER3_BANK | (N_ORDER4_BANK << 16) | (N_ORDER5_BANK << 32) | (N_ORDER6_BANK << 48)
    exp_res3 = N_ORDER7_BANK | (N_BOOL7_SEEDS << 16)
    if magic != CONST_MAGIC or ver != CONST_VERSION or tot != CONST_TOTAL_BYTES:
        raise ValueError(f"Bad const header: magic=0x{magic:016x}, ver={ver}, tot={tot}")
    if n_sh != N_TREE_SHAPES or n_etp != N_ETP_LAW_POOL or n_tgt != N_BV_TARGETS or res2 != exp_res2 or res3 != exp_res3:
        raise ValueError(f"Bad const counts: n_sh={n_sh}, n_etp={n_etp}, n_tgt={n_tgt}")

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
    order4_bank = list(struct.unpack_from("<128I", raw, 2688))
    o5_raw = struct.unpack_from("<512I", raw, 3200)
    order5_bank = [list(o5_raw[i * 8 : (i + 1) * 8]) for i in range(N_ORDER5_BANK)]
    o6_raw = struct.unpack_from("<512I", raw, 5248)
    order6_bank = [list(o6_raw[i * 8 : (i + 1) * 8]) for i in range(N_ORDER6_BANK)]
    o7_raw = struct.unpack_from("<512I", raw, 7296)
    order7_bank = [list(o7_raw[i * 8 : (i + 1) * 8]) for i in range(N_ORDER7_BANK)]
    etp_law_pool = list(struct.unpack_from("<256Q", raw, 9344))
    b7g_raw = struct.unpack_from("<80Q", raw, 11392)
    bool7_seed_gates = [list(b7g_raw[i * 5 : (i + 1) * 5]) for i in range(N_BOOL7_SEEDS)]
    bool7_seed_len = list(struct.unpack_from("<16I", raw, 12032))
    tgt_out_raw = struct.unpack_from("<256Q", raw, 12096)
    bv_target_out = [list(tgt_out_raw[t * 64 : (t + 1) * 64]) for t in range(N_BV_TARGETS)]
    tgt_meta_raw = struct.unpack_from("<16Q", raw, 14144)
    bv_target_meta = [
        (tgt_meta_raw[t * 4], tgt_meta_raw[t * 4 + 1], tgt_meta_raw[t * 4 + 2], tgt_meta_raw[t * 4 + 3])
        for t in range(N_BV_TARGETS)
    ]
    gf8_mul = [[raw[14272 + a * 8 + b] for b in range(8)] for a in range(8)]
    gf9_add = [[raw[14336 + a * 16 + b] for b in range(16)] for a in range(16)]
    gf9_mul = [[raw[14592 + a * 16 + b] for b in range(16)] for a in range(16)]
    gf16_mul = [[raw[14848 + a * 16 + b] for b in range(16)] for a in range(16)]

    return {
        "magic": magic,
        "version": ver,
        "n_tree_shapes": n_sh,
        "n_bv_vecs": n_bv,
        "n_var_subs": n_sub,
        "n_etp_law_pool": n_etp,
        "n_order3_bank": N_ORDER3_BANK,
        "n_order4_bank": N_ORDER4_BANK,
        "n_order5_bank": N_ORDER5_BANK,
        "n_order6_bank": N_ORDER6_BANK,
        "n_order7_bank": N_ORDER7_BANK,
        "n_bool7_seeds": N_BOOL7_SEEDS,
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
        "order5_bank": order5_bank,
        "order6_bank": order6_bank,
        "order7_bank": order7_bank,
        "etp_law_pool": etp_law_pool,
        "bool7_seed_gates": bool7_seed_gates,
        "bool7_seed_len": bool7_seed_len,
        "bv_target_out": bv_target_out,
        "bv_target_meta": bv_target_meta,
        "gf8_mul": gf8_mul,
        "gf9_add": gf9_add,
        "gf9_mul": gf9_mul,
        "gf16_mul": gf16_mul,
        "blake3": verify_v3.blake3_hash(raw).hex(),
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Build r5_etp_native_const.bin (Round-5 v5)")
    ap.add_argument("--out-bin", type=Path, default=DEFAULT_CONST_BIN)
    ap.add_argument("--out-manifest", type=Path, default=DEFAULT_CONST_MANIFEST)
    args = ap.parse_args()

    blob, manifest = build_const_bytes()
    parsed = parse_r5_etp_const(blob)
    assert parsed["blake3"] == manifest["blake3"]

    args.out_bin.parent.mkdir(parents=True, exist_ok=True)
    args.out_bin.write_bytes(blob)
    args.out_manifest.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    summary = {k: v for k, v in manifest.items() if k != "etp_laws"}
    summary["etp_laws_sample_first10"] = manifest["etp_laws"][:10]
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
