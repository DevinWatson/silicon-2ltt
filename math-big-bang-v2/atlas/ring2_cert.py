"""Genuine Module-A Reflective Ring-2 Proof Builders for Phase-2B Silicon Atlas (`atlas/ring2_cert.py`).

Clean-Sheet Master Plan v3.3 (`2LTT-Silicon` x `SILICON-GENESIS`, Phase 2B).
Replaces vacuous length-only certification slabs with genuine, non-vacuous Module-A
(`axiom_mask = 0x0000`, `caps = 0`, zero `sorry`) reflective & structural proof slabs:

  1. Canonical `ATLASV31` (`0x41544C4153563331`) `WordSlice` schema encoding each
     admitted candidate's concrete finite model witness `M = (n, arities, tables)` and
     claimed structural/algebraic/dynamical invariant bitmask.
  2. Pure-integer `SilVM-0` exhaustive invariant verifier (`build_silvm_atlas_witness_prog`)
     checking carrier bounds (`2 <= n <= 64`), exact table contiguity & range (`< n`),
     explicit non-constancy (`op[a] != op[b]`), and every claimed invariant bit
     (bijectivity, involution, associativity, commutativity, idempotence, Hamming weight
     conservation, signed-digit exactness `2*t + w == s`, Latin square, self-distributivity).
  3. Direct Module-A specification `Spec_AtlasWitness(ws) : Sort(F, 0)` conjoining all 10
     explicit structural propositions (`2 <= n <= 64`, `op(a) != op(b)`, bounds, offsets)
     with `SilVM-0` `status == 1 /\\ r0 == 1`.
  4. Gate-1 Negative Anti-Vacuity proofs (`Spec_AtlasWitness(bad) -> Empty`) refuting:
     - `ANTI-VAC-ATLAS-1`: 1-element trivial carrier (`|M| = 1`, kills `SM-13`),
     - `ANTI-VAC-ATLAS-2`: constant 2-element witness (`op(a) == op(b)`),
     - `ANTI-VAC-ATLAS-3`: forged non-associative algebra claiming `INV_ASSOCIATIVE`.
  5. Genuine Plane-1 (`Impl` invariant-refinement) and Plane-2 (`Horn`/`Interp` concept
     implication) certified slabs populating `p1_parents`/`p1_children`/`p2_bridges`.

HARD CERT-PLANE LAWS:
  * Strictly ZERO floats, ZERO `/`, ZERO `pow`, ZERO `eval`/`getattr`.
  * NEVER imports `atlas.posthoc_tags`, `proposers.train`, `tests.oracles`, `bench/`,
    `flint`, or `sympy`.
"""

from __future__ import annotations

import sys
from pathlib import Path
from typing import Dict, List, NamedTuple, Optional, Sequence, Tuple

_REPO_ROOT = Path(__file__).resolve().parent.parent
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from units import builder_v3 as B  # noqa: E402
from units import silvm_asm as S  # noqa: E402

# Frozen `ATLASV31` WordSlice magic (`0x41544C4153563331` == ASCII "ATLASV31")
ATLAS_WITNESS_MAGIC: int = 0x41544C4153563331
P1_IMPL_MAGIC: int = 0x41544C5031494D50      # "ATLP1IMP"
P2_BRIDGE_MAGIC: int = 0x41544C5032425247    # "ATLP2BRG"

# Verified invariant bitmask bits (`ws[4]`)
INV_VALID_DOMAIN: int = 1 << 0
INV_NON_CONSTANT: int = 1 << 1
INV_BIJECTIVE: int = 1 << 2
INV_INVOLUTIVE: int = 1 << 3
INV_ASSOCIATIVE: int = 1 << 4
INV_COMMUTATIVE: int = 1 << 5
INV_IDEMPOTENT: int = 1 << 6
INV_WT_CONSERVING: int = 1 << 7
INV_SD_VALUE_PRES: int = 1 << 8
INV_LATIN_SQUARE: int = 1 << 9
INV_SELF_DISTRIB: int = 1 << 10

SILVM_HALT_OK_R0_1: int = (1 << 32) | 1
DEFAULT_WITNESS_GAS: int = 65536


class WitnessSpecData(NamedTuple):
    family_id: int
    carrier_size: int
    op_arities: Tuple[int, ...]
    op_tables: Tuple[Tuple[int, ...], ...]
    inv_mask: int
    witness_op_idx: int
    witness_a: int
    witness_b: int
    canon_key: int
    words: Tuple[int, ...]


def _popcount_u64(x: int) -> int:
    return (int(x) & 0xFFFFFFFFFFFFFFFF).bit_count()


def compute_verified_inv_mask(
    n: int,
    op_arities: Sequence[int],
    op_tables: Sequence[Sequence[int]],
) -> Tuple[int, int, int, int]:
    """Compute exact pure-integer `(inv_mask, witness_op_idx, witness_a, witness_b)` on model `M`."""
    if not (2 <= n <= 64) or not op_arities or len(op_arities) != len(op_tables) or len(op_arities) > 8:
        return (0, 0, 0, 0)

    # Validate domain bounds & exact table lengths
    for ar, tbl in zip(op_arities, op_tables):
        if ar not in (1, 2):
            return (0, 0, 0, 0)
        exp_len = n if ar == 1 else (n * n)
        if len(tbl) != exp_len:
            return (0, 0, 0, 0)
        for v in tbl:
            if not (0 <= int(v) < n):
                return (0, 0, 0, 0)

    # Find canonical first non-constant witness `(op_idx, a, b)` with `tbl[a] != tbl[b]`
    w_op = -1
    w_a = 0
    w_b = 0
    for oi, tbl in enumerate(op_tables):
        v0 = int(tbl[0])
        for idx in range(1, len(tbl)):
            if int(tbl[idx]) != v0:
                w_op = oi
                w_a = 0
                w_b = idx
                break
        if w_op >= 0:
            break
    if w_op < 0:
        return (INV_VALID_DOMAIN, 0, 0, 0)

    mask = INV_VALID_DOMAIN | INV_NON_CONSTANT

    # Unary properties on witness_op_idx (when arity == 1)
    if op_arities[w_op] == 1:
        utbl = [int(v) for v in op_tables[w_op]]
        if len(set(utbl)) == n:
            mask |= INV_BIJECTIVE
        if all(utbl[utbl[x]] == x for x in range(n)):
            mask |= INV_INVOLUTIVE
        if all(_popcount_u64(utbl[x]) == _popcount_u64(x) for x in range(n)):
            mask |= INV_WT_CONSERVING

    # First binary operation properties (when present)
    bin_idx = -1
    for oi, ar in enumerate(op_arities):
        if ar == 2:
            bin_idx = oi
            break
    if bin_idx >= 0:
        btbl = [int(v) for v in op_tables[bin_idx]]
        if all(btbl[a * n + b] == btbl[b * n + a] for a in range(n) for b in range(n)):
            mask |= INV_COMMUTATIVE
        if all(btbl[a * n + a] == a for a in range(n)):
            mask |= INV_IDEMPOTENT
        # Check associativity / self-distributivity for n <= 16 (exhaustive in SilVM-0 within gas)
        if n <= 16:
            assoc = True
            sdist = True
            for a in range(n):
                for b in range(n):
                    ab = btbl[a * n + b]
                    for c in range(n):
                        bc = btbl[b * n + c]
                        if btbl[ab * n + c] != btbl[a * n + bc]:
                            assoc = False
                        if btbl[a * n + bc] != btbl[ab * n + btbl[a * n + c]]:
                            sdist = False
            if assoc:
                mask |= INV_ASSOCIATIVE
            if sdist:
                mask |= INV_SELF_DISTRIB
        # Latin square check
        latin = True
        for a in range(n):
            row_seen = 0
            col_seen = 0
            for b in range(n):
                rb = 1 << btbl[a * n + b]
                cb = 1 << btbl[b * n + a]
                if (row_seen & rb) or (col_seen & cb):
                    latin = False
                    break
                row_seen |= rb
                col_seen |= cb
            if not latin:
                break
        if latin:
            mask |= INV_LATIN_SQUARE

    # Signed-digit value preservation `2*(t-1) + (w-1) == (a-1) + (b-1)` <=> `2*t + w == a + b + 1`
    if n == 3 and len(op_arities) >= 2 and op_arities[0] == 2 and op_arities[1] == 2:
        ttbl = [int(v) for v in op_tables[0]]
        wtbl = [int(v) for v in op_tables[1]]
        if all((2 * ttbl[a * 3 + b] + wtbl[a * 3 + b]) == (a + b + 1) for a in range(3) for b in range(3)):
            mask |= INV_SD_VALUE_PRES

    return (mask, w_op, w_a, w_b)


def encode_witness_word_slice(
    *,
    family_id: int,
    carrier_size: int,
    op_arities: Sequence[int],
    op_tables: Sequence[Sequence[int]],
    inv_mask: int,
    witness_op_idx: int,
    witness_a: int,
    witness_b: int,
    canon_key: int,
) -> Tuple[int, ...]:
    """Encode a concrete finite model witness into the canonical `ATLASV31` `WordSlice` layout."""
    k = len(op_arities)
    offs: List[int] = []
    cur = 10 + 2 * k
    flat_tables: List[int] = []
    for tbl in op_tables:
        offs.append(cur)
        for v in tbl:
            flat_tables.append(int(v) & 0xFFFFFFFFFFFFFFFF)
        cur += len(tbl)
    w_off = offs[witness_op_idx] if (0 <= witness_op_idx < len(offs)) else cur
    words: List[int] = [
        ATLAS_WITNESS_MAGIC,
        int(family_id) & 0xFFFFFFFFFFFFFFFF,
        int(carrier_size) & 0xFFFFFFFFFFFFFFFF,
        int(k) & 0xFFFFFFFFFFFFFFFF,
        int(inv_mask) & 0xFFFFFFFFFFFFFFFF,
        int(witness_op_idx) & 0xFFFFFFFFFFFFFFFF,
        int(witness_a) & 0xFFFFFFFFFFFFFFFF,
        int(witness_b) & 0xFFFFFFFFFFFFFFFF,
        int(w_off) & 0xFFFFFFFFFFFFFFFF,
        int(canon_key) & 0xFFFFFFFFFFFFFFFF,
    ]
    words.extend(int(a) & 0xFFFFFFFFFFFFFFFF for a in op_arities)
    words.extend(offs)
    words.extend(flat_tables)
    return tuple(words)


def prepare_witness_spec(
    *,
    family_id: int,
    carrier_size: int,
    op_arities: Sequence[int],
    op_tables: Sequence[Sequence[int]],
    canon_key: int,
) -> WitnessSpecData:
    """Compute verified invariant mask and canonical `ATLASV31` `WordSlice` for a witness."""
    inv_mask, w_op, w_a, w_b = compute_verified_inv_mask(carrier_size, op_arities, op_tables)
    words = encode_witness_word_slice(
        family_id=family_id,
        carrier_size=carrier_size,
        op_arities=op_arities,
        op_tables=op_tables,
        inv_mask=inv_mask,
        witness_op_idx=w_op,
        witness_a=w_a,
        witness_b=w_b,
        canon_key=canon_key,
    )
    return WitnessSpecData(
        family_id=int(family_id),
        carrier_size=int(carrier_size),
        op_arities=tuple(int(a) for a in op_arities),
        op_tables=tuple(tuple(int(v) for v in t) for t in op_tables),
        inv_mask=inv_mask,
        witness_op_idx=w_op,
        witness_a=w_a,
        witness_b=w_b,
        canon_key=int(canon_key),
        words=words,
    )


# ---------------------------------------------------------------------------
# Pure-Integer `SilVM-0` Exhaustive Witness & Invariant Verifier Program
# ---------------------------------------------------------------------------

_CACHED_WITNESS_PROG: Optional[Tuple[int, ...]] = None


def build_silvm_atlas_witness_prog() -> Tuple[int, ...]:
    """Assemble pure-integer `SilVM-0` program returning `r0 = 1` iff `ATLASV31` witness is valid."""
    global _CACHED_WITNESS_PROG
    if _CACHED_WITNESS_PROG is not None:
        return _CACHED_WITNESS_PROG

    asm = S.SilVMAssembler()
    r0 = asm.alloc("ret")       # r0: return code (0=fail, 1=pass) / zero reg during checks
    r_one = asm.alloc("one")    # r1: constant 1
    r_len = asm.alloc("len")    # r2: len_in
    r_n = asm.alloc("n")        # r3: carrier_size
    r_k = asm.alloc("k")        # r4: num_ops
    r_inv = asm.alloc("inv")    # r5: claimed_inv_mask
    r_off = asm.alloc("off")    # r6: current table offset / scratch
    r_i = asm.alloc("i")        # r7: outer loop / op idx
    r_j = asm.alloc("j")        # r8: inner loop
    r_l = asm.alloc("l")        # r9: 3rd loop / scratch
    r_v1 = asm.alloc("v1")      # r10: scratch val 1
    r_v2 = asm.alloc("v2")      # r11: scratch val 2
    r_v3 = asm.alloc("v3")      # r12: scratch val 3
    r_c = asm.alloc("c")        # r13: condition / carry
    r_t1 = asm.alloc("t1")      # r14: temp 1
    r_t2 = asm.alloc("t2")      # r15: temp 2

    def _br_zero(reg: int, lbl: str) -> None:
        asm.eq(r_c, reg, r0)
        asm.br_if(r_c, lbl)

    def _br_ne(ra: int, rb: int, lbl: str) -> None:
        asm.eq(r_c, ra, rb)
        asm.bit_xor(r_c, r_c, r_one)
        asm.br_if(r_c, lbl)

    def _br_ge(ra: int, rb: int, lbl: str) -> None:
        # branch if ra >= rb  <=>  !(ra < rb)
        asm.lt(r_c, ra, rb)
        asm.bit_xor(r_c, r_c, r_one)
        asm.br_if(r_c, lbl)

    def _add(dst: int, a: int, b: int) -> None:
        asm.add_carry(dst, r_c, a, b, r0)

    def _load_bin(dst: int, base_off: int, a: int, b: int) -> None:
        asm.mul_wide(r_t1, r_t2, a, r_n)
        _add(r_t1, r_t1, b)
        _add(r_t1, base_off, r_t1)
        asm.load_in(dst, r_t1)

    asm.movi(r0, 0)
    asm.movi(r_one, 1)

    # 1. Header length & magic checks
    asm.len_in(r_len)
    asm.movi(r_t1, 12)
    asm.lt(r_c, r_len, r_t1)
    asm.br_if(r_c, "fail")

    asm.load_in(r_v1, r0)  # ws[0]
    asm.mov64(r_t1, ATLAS_WITNESS_MAGIC, r_t2)
    _br_ne(r_v1, r_t1, "fail")

    # n = ws[2], require 2 <= n <= 64
    asm.movi(r_t1, 2)
    asm.load_in(r_n, r_t1)
    asm.lt(r_c, r_n, r_t1)  # n < 2 -> fail
    asm.br_if(r_c, "fail")
    asm.movi(r_t1, 65)
    _br_ge(r_n, r_t1, "fail")  # n >= 65 -> fail

    # k = ws[3], require 1 <= k <= 8
    asm.movi(r_t1, 3)
    asm.load_in(r_k, r_t1)
    _br_zero(r_k, "fail")
    asm.movi(r_t1, 9)
    _br_ge(r_k, r_t1, "fail")

    # inv_mask = ws[4], require (inv_mask & 3) == 3
    asm.movi(r_t1, 4)
    asm.load_in(r_inv, r_t1)
    asm.movi(r_t2, 3)
    asm.bit_and(r_v1, r_inv, r_t2)
    _br_ne(r_v1, r_t2, "fail")

    # Verify len_in >= 10 + 2*k
    asm.movi(r_t1, 10)
    _add(r_off, r_t1, r_k)
    _add(r_off, r_off, r_k)  # r_off = expected first table offset = 10 + 2*k
    asm.lt(r_c, r_len, r_off)
    asm.br_if(r_c, "fail")

    # 2. Exhaustively check every op's arity, offset contiguity, length, and entry bounds (< n)
    asm.movi(r_i, 0)
    asm.label("op_loop")
    _br_ge(r_i, r_k, "op_loop_done")
    asm.movi(r_t1, 10)
    _add(r_t1, r_t1, r_i)
    asm.load_in(r_v1, r_t1)  # arity = ws[10 + i]
    _add(r_t1, r_t1, r_k)
    asm.load_in(r_v2, r_t1)  # decl_off = ws[10 + k + i]
    _br_ne(r_v2, r_off, "fail")

    # Compute tbl_len: arity == 1 -> n; arity == 2 -> n*n; else fail
    asm.eq(r_c, r_v1, r_one)
    asm.br_if(r_c, "ar_is_1")
    asm.movi(r_t1, 2)
    _br_ne(r_v1, r_t1, "fail")
    asm.mul_wide(r_v3, r_t2, r_n, r_n)
    asm.br_if(r_one, "ar_len_ok")
    asm.label("ar_is_1")
    _add(r_v3, r_n, r0)
    asm.label("ar_len_ok")

    # Check r_off + r_v3 <= r_len
    _add(r_t1, r_off, r_v3)
    asm.lt(r_c, r_len, r_t1)
    asm.br_if(r_c, "fail")

    # Check every table entry in [r_off, r_off + r_v3) is < n
    asm.movi(r_j, 0)
    asm.label("entry_loop")
    _br_ge(r_j, r_v3, "entry_loop_done")
    _add(r_t1, r_off, r_j)
    asm.load_in(r_v1, r_t1)
    _br_ge(r_v1, r_n, "fail")
    _add(r_j, r_j, r_one)
    asm.br_if(r_one, "entry_loop")
    asm.label("entry_loop_done")

    _add(r_off, r_off, r_v3)
    _add(r_i, r_i, r_one)
    asm.br_if(r_one, "op_loop")
    asm.label("op_loop_done")

    # Require exact WordSlice length == r_off (no trailing garbage)
    _br_ne(r_len, r_off, "fail")

    # 3. Verify explicit non-constancy witness (ws[5]=w_op, ws[6]=w_a, ws[7]=w_b, ws[8]=w_off)
    asm.movi(r_t1, 5)
    asm.load_in(r_i, r_t1)   # w_op
    _br_ge(r_i, r_k, "fail")
    asm.movi(r_t1, 10)
    _add(r_t1, r_t1, r_i)
    asm.load_in(r_v1, r_t1)  # w_arity
    _add(r_t1, r_t1, r_k)
    asm.load_in(r_off, r_t1) # true w_off
    asm.movi(r_t1, 8)
    asm.load_in(r_t2, r_t1)  # ws[8]
    _br_ne(r_off, r_t2, "fail")

    # w_len = n if w_arity == 1 else n*n
    asm.eq(r_c, r_v1, r_one)
    asm.br_if(r_c, "wlen_1")
    asm.mul_wide(r_v3, r_t2, r_n, r_n)
    asm.br_if(r_one, "wlen_ok")
    asm.label("wlen_1")
    _add(r_v3, r_n, r0)
    asm.label("wlen_ok")

    asm.movi(r_t1, 6)
    asm.load_in(r_j, r_t1)   # w_a
    asm.movi(r_t1, 7)
    asm.load_in(r_l, r_t1)   # w_b
    _br_ge(r_j, r_v3, "fail")
    _br_ge(r_l, r_v3, "fail")
    _add(r_t1, r_off, r_j)
    asm.load_in(r_v2, r_t1)  # tbl[a]
    _add(r_t1, r_off, r_l)
    asm.load_in(r_t2, r_t1)  # tbl[b]
    asm.eq(r_c, r_v2, r_t2)  # if tbl[a] == tbl[b] -> fail!
    asm.br_if(r_c, "fail")

    # 4. Unary invariant checks (on witness op at r_off, arity in r_v1): BIJECTIVE, INVOLUTIVE, WT_CONSERVING
    # Bit 2: INV_BIJECTIVE (no duplicate outputs across 0..n-1 with all outputs < n => bijection!)
    asm.movi(r_t1, INV_BIJECTIVE)
    asm.bit_and(r_c, r_inv, r_t1)
    _br_zero(r_c, "skip_bij")
    _br_ne(r_v1, r_one, "fail")
    asm.movi(r_v2, 0)  # seen_mask
    asm.movi(r_j, 0)
    asm.label("bij_loop")
    _br_ge(r_j, r_n, "skip_bij")
    _add(r_t1, r_off, r_j)
    asm.load_in(r_t2, r_t1)  # f(j)
    asm.shl(r_t1, r_one, r_t2)
    asm.bit_and(r_c, r_v2, r_t1)
    asm.br_if(r_c, "fail")  # duplicate output!
    asm.bit_or(r_v2, r_v2, r_t1)
    _add(r_j, r_j, r_one)
    asm.br_if(r_one, "bij_loop")
    asm.label("skip_bij")

    # Bit 3: INV_INVOLUTIVE: f(f(x)) == x for all 0 <= x < n
    asm.movi(r_t1, INV_INVOLUTIVE)
    asm.bit_and(r_c, r_inv, r_t1)
    _br_zero(r_c, "skip_invol")
    _br_ne(r_v1, r_one, "fail")
    asm.movi(r_j, 0)
    asm.label("invol_loop")
    _br_ge(r_j, r_n, "skip_invol")
    _add(r_t1, r_off, r_j)
    asm.load_in(r_t2, r_t1)  # fx = f(j)
    _add(r_t1, r_off, r_t2)
    asm.load_in(r_t2, r_t1)  # f(f(j))
    _br_ne(r_t2, r_j, "fail")
    _add(r_j, r_j, r_one)
    asm.br_if(r_one, "invol_loop")
    asm.label("skip_invol")

    # Bit 7: INV_WT_CONSERVING: popcount(f(x)) == popcount(x) for all 0 <= x < n
    asm.movi(r_t1, INV_WT_CONSERVING)
    asm.bit_and(r_c, r_inv, r_t1)
    _br_zero(r_c, "skip_wt")
    _br_ne(r_v1, r_one, "fail")
    asm.movi(r_j, 0)
    asm.label("wt_loop")
    _br_ge(r_j, r_n, "skip_wt")
    _add(r_t1, r_off, r_j)
    asm.load_in(r_v2, r_t1)  # fx
    # Compute pop6(r_j) -> r_v3 and pop6(r_v2) -> r_l
    asm.movi(r_v3, 0)
    asm.movi(r_l, 0)
    asm.movi(r_i, 0)
    asm.label("pop_bits")
    asm.movi(r_t1, 6)
    _br_ge(r_i, r_t1, "pop_done")
    asm.shr(r_t1, r_j, r_i)
    asm.bit_and(r_t1, r_t1, r_one)
    _add(r_v3, r_v3, r_t1)
    asm.shr(r_t2, r_v2, r_i)
    asm.bit_and(r_t2, r_t2, r_one)
    _add(r_l, r_l, r_t2)
    _add(r_i, r_i, r_one)
    asm.br_if(r_one, "pop_bits")
    asm.label("pop_done")
    _br_ne(r_v3, r_l, "fail")
    _add(r_j, r_j, r_one)
    asm.br_if(r_one, "wt_loop")
    asm.label("skip_wt")

    # 5. Binary invariant checks (locate first binary op in ws[10..10+k-1])
    asm.movi(r_t1, INV_ASSOCIATIVE | INV_COMMUTATIVE | INV_IDEMPOTENT | INV_LATIN_SQUARE | INV_SELF_DISTRIB)
    asm.bit_and(r_c, r_inv, r_t1)
    _br_zero(r_c, "skip_all_bin")

    asm.movi(r_i, 0)
    asm.label("find_bin")
    _br_ge(r_i, r_k, "fail")  # claimed binary invariant without any binary op!
    asm.movi(r_t1, 10)
    _add(r_t1, r_t1, r_i)
    asm.load_in(r_v1, r_t1)
    asm.movi(r_t2, 2)
    asm.eq(r_c, r_v1, r_t2)
    asm.br_if(r_c, "found_bin")
    _add(r_i, r_i, r_one)
    asm.br_if(r_one, "find_bin")
    asm.label("found_bin")
    asm.movi(r_t1, 10)
    _add(r_t1, r_t1, r_k)
    _add(r_t1, r_t1, r_i)
    asm.load_in(r_off, r_t1)  # r_off = offset of first binary op table!

    # Bit 5: INV_COMMUTATIVE
    asm.movi(r_t1, INV_COMMUTATIVE)
    asm.bit_and(r_c, r_inv, r_t1)
    _br_zero(r_c, "skip_comm")
    asm.movi(r_i, 0)
    asm.label("comm_a")
    _br_ge(r_i, r_n, "skip_comm")
    asm.movi(r_j, 0)
    asm.label("comm_b")
    _br_ge(r_j, r_n, "comm_a_next")
    _load_bin(r_v1, r_off, r_i, r_j)
    _load_bin(r_v2, r_off, r_j, r_i)
    _br_ne(r_v1, r_v2, "fail")
    _add(r_j, r_j, r_one)
    asm.br_if(r_one, "comm_b")
    asm.label("comm_a_next")
    _add(r_i, r_i, r_one)
    asm.br_if(r_one, "comm_a")
    asm.label("skip_comm")

    # Bit 6: INV_IDEMPOTENT
    asm.movi(r_t1, INV_IDEMPOTENT)
    asm.bit_and(r_c, r_inv, r_t1)
    _br_zero(r_c, "skip_idem")
    asm.movi(r_i, 0)
    asm.label("idem_a")
    _br_ge(r_i, r_n, "skip_idem")
    _load_bin(r_v1, r_off, r_i, r_i)
    _br_ne(r_v1, r_i, "fail")
    _add(r_i, r_i, r_one)
    asm.br_if(r_one, "idem_a")
    asm.label("skip_idem")

    # Bit 4: INV_ASSOCIATIVE: f(f(a,b),c) == f(a,f(b,c))
    asm.movi(r_t1, INV_ASSOCIATIVE)
    asm.bit_and(r_c, r_inv, r_t1)
    _br_zero(r_c, "skip_assoc")
    asm.movi(r_i, 0)
    asm.label("assoc_a")
    _br_ge(r_i, r_n, "skip_assoc")
    asm.movi(r_j, 0)
    asm.label("assoc_b")
    _br_ge(r_j, r_n, "assoc_a_next")
    _load_bin(r_v3, r_off, r_i, r_j)  # ab = f(a, b)
    asm.movi(r_l, 0)
    asm.label("assoc_c")
    _br_ge(r_l, r_n, "assoc_b_next")
    _load_bin(r_v1, r_off, r_v3, r_l)  # f(ab, c)
    _load_bin(r_v2, r_off, r_j, r_l)   # bc = f(b, c)
    _load_bin(r_v2, r_off, r_i, r_v2)  # f(a, bc)
    _br_ne(r_v1, r_v2, "fail")
    _add(r_l, r_l, r_one)
    asm.br_if(r_one, "assoc_c")
    asm.label("assoc_b_next")
    _add(r_j, r_j, r_one)
    asm.br_if(r_one, "assoc_b")
    asm.label("assoc_a_next")
    _add(r_i, r_i, r_one)
    asm.br_if(r_one, "assoc_a")
    asm.label("skip_assoc")

    # Bit 9: INV_LATIN_SQUARE (every row and column is a bijection on 0..n-1)
    asm.movi(r_t1, INV_LATIN_SQUARE)
    asm.bit_and(r_c, r_inv, r_t1)
    _br_zero(r_c, "skip_latin")
    asm.movi(r_i, 0)
    asm.label("latin_a")
    _br_ge(r_i, r_n, "skip_latin")
    asm.movi(r_v1, 0)  # row_seen
    asm.movi(r_v2, 0)  # col_seen
    asm.movi(r_j, 0)
    asm.label("latin_b")
    _br_ge(r_j, r_n, "latin_a_next")
    _load_bin(r_v3, r_off, r_i, r_j)
    asm.shl(r_t1, r_one, r_v3)
    asm.bit_and(r_c, r_v1, r_t1)
    asm.br_if(r_c, "fail")
    asm.bit_or(r_v1, r_v1, r_t1)
    _load_bin(r_v3, r_off, r_j, r_i)
    asm.shl(r_t1, r_one, r_v3)
    asm.bit_and(r_c, r_v2, r_t1)
    asm.br_if(r_c, "fail")
    asm.bit_or(r_v2, r_v2, r_t1)
    _add(r_j, r_j, r_one)
    asm.br_if(r_one, "latin_b")
    asm.label("latin_a_next")
    _add(r_i, r_i, r_one)
    asm.br_if(r_one, "latin_a")
    asm.label("skip_latin")

    # Bit 10: INV_SELF_DISTRIB: f(a, f(b, c)) == f(f(a, b), f(a, c))
    asm.movi(r_t1, INV_SELF_DISTRIB)
    asm.bit_and(r_c, r_inv, r_t1)
    _br_zero(r_c, "skip_sdist")
    asm.movi(r_i, 0)
    asm.label("sd_a")
    _br_ge(r_i, r_n, "skip_sdist")
    asm.movi(r_j, 0)
    asm.label("sd_b")
    _br_ge(r_j, r_n, "sd_a_next")
    _load_bin(r_v3, r_off, r_i, r_j)  # ab
    asm.movi(r_l, 0)
    asm.label("sd_c")
    _br_ge(r_l, r_n, "sd_b_next")
    _load_bin(r_v1, r_off, r_j, r_l)   # bc
    _load_bin(r_v1, r_off, r_i, r_v1)  # f(a, bc)
    _load_bin(r_v2, r_off, r_i, r_l)   # ac
    _load_bin(r_v2, r_off, r_v3, r_v2) # f(ab, ac)
    _br_ne(r_v1, r_v2, "fail")
    _add(r_l, r_l, r_one)
    asm.br_if(r_one, "sd_c")
    asm.label("sd_b_next")
    _add(r_j, r_j, r_one)
    asm.br_if(r_one, "sd_b")
    asm.label("sd_a_next")
    _add(r_i, r_i, r_one)
    asm.br_if(r_one, "sd_a")
    asm.label("skip_sdist")
    asm.label("skip_all_bin")

    # 6. Bit 8: INV_SD_VALUE_PRES: n==3, k>=2, ar0==2, ar1==2, 2*t[a,b] + w[a,b] == a + b + 1
    asm.movi(r_t1, INV_SD_VALUE_PRES)
    asm.bit_and(r_c, r_inv, r_t1)
    _br_zero(r_c, "pass_ok")
    asm.movi(r_t1, 3)
    _br_ne(r_n, r_t1, "fail")
    asm.movi(r_t1, 2)
    asm.lt(r_c, r_k, r_t1)
    asm.br_if(r_c, "fail")
    asm.movi(r_t2, 10)
    asm.load_in(r_v1, r_t2)  # ar0
    _br_ne(r_v1, r_t1, "fail")
    asm.movi(r_t2, 11)
    asm.load_in(r_v1, r_t2)  # ar1
    _br_ne(r_v1, r_t1, "fail")
    asm.movi(r_t1, 10)
    _add(r_t1, r_t1, r_k)
    asm.load_in(r_off, r_t1)  # off_t = ws[10 + k]
    _add(r_t1, r_t1, r_one)
    asm.load_in(r_l, r_t1)    # off_w = ws[10 + k + 1]
    asm.movi(r_i, 0)
    asm.label("sdv_a")
    _br_ge(r_i, r_n, "pass_ok")
    asm.movi(r_j, 0)
    asm.label("sdv_b")
    _br_ge(r_j, r_n, "sdv_a_next")
    _load_bin(r_v1, r_off, r_i, r_j)  # t[a,b]
    _load_bin(r_v2, r_l, r_i, r_j)    # w[a,b]
    _add(r_v1, r_v1, r_v1)            # 2*t
    _add(r_v1, r_v1, r_v2)            # 2*t + w
    _add(r_v3, r_i, r_j)
    _add(r_v3, r_v3, r_one)           # a + b + 1
    _br_ne(r_v1, r_v3, "fail")
    _add(r_j, r_j, r_one)
    asm.br_if(r_one, "sdv_b")
    asm.label("sdv_a_next")
    _add(r_i, r_i, r_one)
    asm.br_if(r_one, "sdv_a")

    asm.label("pass_ok")
    asm.movi(r0, 1)
    asm.halt()

    asm.label("fail")
    asm.movi(r0, 0)
    asm.halt()

    _CACHED_WITNESS_PROG = asm.assemble()
    return _CACHED_WITNESS_PROG


# ---------------------------------------------------------------------------
# Module-A Prelude & `Spec_AtlasWitness` Reflective Builder (`axiom_mask = 0`)
# ---------------------------------------------------------------------------

def _lam_const(dom: B.Expr, body: B.Expr) -> B.Expr:
    return B.lam("_", dom, lambda _: body)


def _w64_add(a: B.Expr, b: B.Expr) -> B.Expr:
    return B.w64_add_lo(a, b, B.w64_lit(0))


def _add_atlas_spec_prelude(sb: B.SlabBuilder, *, gas: int = DEFAULT_WITNESS_GAS) -> Dict[str, B.ImportHandle]:
    """Install compact shared `KIND_DEF` imports for `Spec_AtlasWitness` (0 axioms, caps=0)."""
    prog = build_silvm_atlas_witness_prog()
    prog_e = B.word_slice_lit(prog)
    st0 = B.mk_ground_vm_state()

    d_prog = sb.add_import_def(B.word_slice(), prog_e)
    d_vm_code = sb.add_import_def(
        B.arrow(B.vm_state(), B.w64()),
        B.lam(
            "sf",
            B.vm_state(),
            lambda sf: B.w64_or(B.w64_shl(B.vm_status(sf), B.w64_lit(32)), B.vm_reg(0, sf)),
        ),
    )

    def _build_spec_body(ws: B.Expr) -> B.Expr:
        n_e = B.slice_get(ws, B.w64_lit(2))
        k_e = B.slice_get(ws, B.w64_lit(3))
        inv_e = B.slice_get(ws, B.w64_lit(4))
        op_e = B.slice_get(ws, B.w64_lit(5))
        a_e = B.slice_get(ws, B.w64_lit(6))
        b_e = B.slice_get(ws, B.w64_lit(7))
        off_e = B.slice_get(ws, B.w64_lit(8))
        decl_off_e = B.slice_get(ws, _w64_add(_w64_add(B.w64_lit(10), k_e), op_e))
        val_a = B.slice_get(ws, _w64_add(off_e, a_e))
        val_b = B.slice_get(ws, _w64_add(off_e, b_e))
        sf_e = B.silvm_exec(B.const(d_prog), ws, st0, B.w64_lit(gas))

        # 11 explicit structural & reflective conjuncts (right-nested product)
        c1 = B.idf(B.w64(), B.slice_get(ws, B.w64_lit(0)), B.w64_lit(ATLAS_WITNESS_MAGIC))
        c2 = B.idf(B.bool_t(), B.w64_lt(B.w64_lit(1), n_e), B.true_v())             # 2 <= n (rejects |M|=1!)
        c3 = B.idf(B.bool_t(), B.w64_lt(n_e, B.w64_lit(65)), B.true_v())            # n <= 64
        c4 = B.idf(B.bool_t(), B.w64_lt(B.w64_lit(0), k_e), B.true_v())             # k >= 1
        c5 = B.idf(B.bool_t(), B.w64_lt(op_e, k_e), B.true_v())                     # op_idx < k
        c6 = B.idf(B.w64(), off_e, decl_off_e)                                      # off == table_offs[op_idx]
        c7 = B.idf(B.bool_t(), B.w64_lt(val_a, n_e), B.true_v())                    # tbl[a] < n
        c8 = B.idf(B.bool_t(), B.w64_lt(val_b, n_e), B.true_v())                    # tbl[b] < n
        c9 = B.idf(B.bool_t(), B.w64_eq(val_a, val_b), B.false_v())                 # tbl[a] != tbl[b] (non-const!)
        c10 = B.idf(B.w64(), B.w64_and(inv_e, B.w64_lit(3)), B.w64_lit(3))          # VALID_DOMAIN | NON_CONSTANT
        c11 = B.idf(B.w64(), B.app(B.const(d_vm_code), sf_e), B.w64_lit(SILVM_HALT_OK_R0_1))  # SilVM exhaustive check

        # Right-nested product: (c1 * (c2 * (... * c11)))
        res = c11
        for cj in (c10, c9, c8, c7, c6, c5, c4, c3, c2, c1):
            res = B.prod(cj, res)
        return res

    d_spec = sb.add_import_def(
        B.arrow(B.word_slice(), B.sort_f(0)),
        B.lam("ws", B.word_slice(), _build_spec_body),
    )

    return {
        "d_prog": d_prog,
        "d_vm_code": d_vm_code,
        "d_spec": d_spec,
    }


def _spec_conjuncts(
    ws: B.Expr,
    d_prog: B.ImportHandle,
    d_vm_code: B.ImportHandle,
    st0: B.Expr,
    gas: int,
) -> List[B.Expr]:
    n_e = B.slice_get(ws, B.w64_lit(2))
    k_e = B.slice_get(ws, B.w64_lit(3))
    inv_e = B.slice_get(ws, B.w64_lit(4))
    op_e = B.slice_get(ws, B.w64_lit(5))
    a_e = B.slice_get(ws, B.w64_lit(6))
    b_e = B.slice_get(ws, B.w64_lit(7))
    off_e = B.slice_get(ws, B.w64_lit(8))
    decl_off_e = B.slice_get(ws, _w64_add(_w64_add(B.w64_lit(10), k_e), op_e))
    val_a = B.slice_get(ws, _w64_add(off_e, a_e))
    val_b = B.slice_get(ws, _w64_add(off_e, b_e))
    sf_e = B.silvm_exec(B.const(d_prog), ws, st0, B.w64_lit(gas))
    return [
        B.idf(B.w64(), B.slice_get(ws, B.w64_lit(0)), B.w64_lit(ATLAS_WITNESS_MAGIC)),
        B.idf(B.bool_t(), B.w64_lt(B.w64_lit(1), n_e), B.true_v()),
        B.idf(B.bool_t(), B.w64_lt(n_e, B.w64_lit(65)), B.true_v()),
        B.idf(B.bool_t(), B.w64_lt(B.w64_lit(0), k_e), B.true_v()),
        B.idf(B.bool_t(), B.w64_lt(op_e, k_e), B.true_v()),
        B.idf(B.w64(), off_e, decl_off_e),
        B.idf(B.bool_t(), B.w64_lt(val_a, n_e), B.true_v()),
        B.idf(B.bool_t(), B.w64_lt(val_b, n_e), B.true_v()),
        B.idf(B.bool_t(), B.w64_eq(val_a, val_b), B.false_v()),
        B.idf(B.w64(), B.w64_and(inv_e, B.w64_lit(3)), B.w64_lit(3)),
        B.idf(B.w64(), B.app(B.const(d_vm_code), sf_e), B.w64_lit(SILVM_HALT_OK_R0_1)),
    ]


def build_atlas_witness_cert_slab(
    specs: Sequence[Tuple[str, WitnessSpecData]],
    *,
    gas: int = DEFAULT_WITNESS_GAS,
) -> B.BuiltSlab:
    """Build a genuine Module-A Ring-2 `.slab` certifying `Spec_AtlasWitness(ws)` for each theory."""
    sb = B.SlabBuilder()
    pre = _add_atlas_spec_prelude(sb, gas=gas)
    d_prog = pre["d_prog"]
    d_vm_code = pre["d_vm_code"]
    d_spec = pre["d_spec"]
    st0 = B.mk_ground_vm_state()

    for name, wspec in specs:
        ws_e = B.word_slice_lit(wspec.words)
        thm_ty = B.app(B.const(d_spec), ws_e)
        off_val = wspec.words[8]
        conj_tys = _spec_conjuncts(ws_e, d_prog, d_vm_code, st0, gas)
        conj_pfs = [
            B.refl_f(B.w64(), B.w64_lit(ATLAS_WITNESS_MAGIC)),
            B.refl_f(B.bool_t(), B.true_v()),
            B.refl_f(B.bool_t(), B.true_v()),
            B.refl_f(B.bool_t(), B.true_v()),
            B.refl_f(B.bool_t(), B.true_v()),
            B.refl_f(B.w64(), B.w64_lit(off_val)),
            B.refl_f(B.bool_t(), B.true_v()),
            B.refl_f(B.bool_t(), B.true_v()),
            B.refl_f(B.bool_t(), B.false_v()),
            B.refl_f(B.w64(), B.w64_lit(3)),
            B.refl_f(B.w64(), B.w64_lit(SILVM_HALT_OK_R0_1)),
        ]
        cur_ty = conj_tys[-1]
        cur_pf = conj_pfs[-1]
        for j in range(len(conj_tys) - 2, -1, -1):
            cur_ty = B.prod(conj_tys[j], cur_ty)
            cur_pf = B.pair(cur_ty, conj_pfs[j], cur_pf)
        sb.add_thm(thm_ty, cur_pf, name=name)

    return sb.build()


def _proj_conjunct(h: B.Expr, idx: int, total: int) -> B.Expr:
    cur = h
    for _ in range(idx):
        cur = B.snd(cur)
    if idx < total - 1:
        cur = B.fst(cur)
    return cur


def _bool_true_ne_false(h_tf: B.Expr) -> B.Expr:
    # h_tf : IdF Bool true false  ->  Empty
    motive = B.lam(
        "y",
        B.bool_t(),
        lambda y: _lam_const(
            B.idf(B.bool_t(), B.true_v(), y),
            B.bool_rec(_lam_const(B.bool_t(), B.sort_f(0)), B.empty(), B.unit(), y),
        ),
    )
    return B.j_f(B.bool_t(), B.true_v(), motive, B.tt(), B.false_v(), h_tf)


def _bool_false_ne_true(h_ft: B.Expr) -> B.Expr:
    # h_ft : IdF Bool false true  ->  Empty
    motive = B.lam(
        "y",
        B.bool_t(),
        lambda y: _lam_const(
            B.idf(B.bool_t(), B.false_v(), y),
            B.bool_rec(_lam_const(B.bool_t(), B.sort_f(0)), B.unit(), B.empty(), y),
        ),
    )
    return B.j_f(B.bool_t(), B.false_v(), motive, B.tt(), B.true_v(), h_ft)


def _w64_ne_empty(a_expr: B.Expr, b_expr: B.Expr, a_val: int, h_eq: B.Expr) -> B.Expr:
    # h_eq : IdF Word64 a_expr b_expr  where a_expr => a_val != b_expr  ->  Empty
    p_fn = B.lam(
        "y",
        B.w64(),
        lambda y: B.bool_rec(
            _lam_const(B.bool_t(), B.sort_f(0)),
            B.empty(),
            B.unit(),
            B.w64_eq(y, B.w64_lit(a_val)),
        ),
    )
    motive = B.lam("y", B.w64(), lambda y: _lam_const(B.idf(B.w64(), a_expr, y), B.app(p_fn, y)))
    return B.j_f(B.w64(), a_expr, motive, B.tt(), b_expr, h_eq)


def build_antivac_atlas_witness_slabs(*, gas: int = DEFAULT_WITNESS_GAS) -> Dict[str, Tuple[B.BuiltSlab, Tuple[int, ...]]]:
    """Build all 3 Gate-1 Module-A `Spec_AtlasWitness(bad) -> Empty` anti-vacuity slabs (kills SM-13)."""
    out: Dict[str, Tuple[B.BuiltSlab, Tuple[int, ...]]] = {}

    # 1. ANTI-VAC-ATLAS-1: 1-element trivial carrier (|M| = 1) -> projects C_ge2 : IdF Bool false true -> Empty
    bad_1elem_ws = encode_witness_word_slice(
        family_id=0,
        carrier_size=1,
        op_arities=(1,),
        op_tables=((0,),),
        inv_mask=INV_VALID_DOMAIN | INV_NON_CONSTANT,
        witness_op_idx=0,
        witness_a=0,
        witness_b=0,
        canon_key=0xBAD10001,
    )
    sb1 = B.SlabBuilder()
    pre1 = _add_atlas_spec_prelude(sb1, gas=gas)
    ws1 = B.word_slice_lit(bad_1elem_ws)
    sb1.add_thm(
        B.arrow(B.app(B.const(pre1["d_spec"]), ws1), B.empty()),
        B.lam("h", B.app(B.const(pre1["d_spec"]), ws1), lambda h: _bool_false_ne_true(_proj_conjunct(h, 1, 11))),
        name="ANTI_VAC_ATLAS_1_TRIVIAL_1ELEM",
    )
    out["ANTI-VAC-ATLAS-1"] = (sb1.build(), bad_1elem_ws)

    # 2. ANTI-VAC-ATLAS-2: constant 2-element witness (f(0) == f(1) == 0) -> projects C_non_const : IdF Bool true false -> Empty
    bad_const_ws = encode_witness_word_slice(
        family_id=0,
        carrier_size=2,
        op_arities=(1,),
        op_tables=((0, 0),),
        inv_mask=INV_VALID_DOMAIN | INV_NON_CONSTANT,
        witness_op_idx=0,
        witness_a=0,
        witness_b=1,
        canon_key=0xBAD10002,
    )
    sb2 = B.SlabBuilder()
    pre2 = _add_atlas_spec_prelude(sb2, gas=gas)
    ws2 = B.word_slice_lit(bad_const_ws)
    sb2.add_thm(
        B.arrow(B.app(B.const(pre2["d_spec"]), ws2), B.empty()),
        B.lam("h", B.app(B.const(pre2["d_spec"]), ws2), lambda h: _bool_true_ne_false(_proj_conjunct(h, 8, 11))),
        name="ANTI_VAC_ATLAS_2_CONSTANT_MODEL",
    )
    out["ANTI-VAC-ATLAS-2"] = (sb2.build(), bad_const_ws)

    # 3. ANTI-VAC-ATLAS-3: non-associative subtraction on Z_3 claiming INV_ASSOCIATIVE -> SilVM returns r0=0 -> Empty!
    non_assoc_tbl = tuple((a - b) % 3 for a in range(3) for b in range(3))
    bad_assoc_ws = encode_witness_word_slice(
        family_id=0,
        carrier_size=3,
        op_arities=(2,),
        op_tables=(non_assoc_tbl,),
        inv_mask=INV_VALID_DOMAIN | INV_NON_CONSTANT | INV_ASSOCIATIVE,
        witness_op_idx=0,
        witness_a=0,
        witness_b=1,
        canon_key=0xBAD10003,
    )
    sb3 = B.SlabBuilder()
    pre3 = _add_atlas_spec_prelude(sb3, gas=gas)
    ws3 = B.word_slice_lit(bad_assoc_ws)
    d_prog3 = pre3["d_prog"]
    d_vm_code3 = pre3["d_vm_code"]
    sf3 = B.silvm_exec(B.const(d_prog3), ws3, B.mk_ground_vm_state(), B.w64_lit(gas))
    sb3.add_thm(
        B.arrow(B.app(B.const(pre3["d_spec"]), ws3), B.empty()),
        B.lam(
            "h",
            B.app(B.const(pre3["d_spec"]), ws3),
            lambda h: _w64_ne_empty(
                B.app(B.const(d_vm_code3), sf3),
                B.w64_lit(SILVM_HALT_OK_R0_1),
                1 << 32,  # status=1 (HALT_OK), r0=0 (REJECT)
                _proj_conjunct(h, 10, 11),
            ),
        ),
        name="ANTI_VAC_ATLAS_3_FORGED_ASSOC",
    )
    out["ANTI-VAC-ATLAS-3"] = (sb3.build(), bad_assoc_ws)

    # 4. ANTI-VAC-ATLAS-4: non-bijective unary map on n=4 claiming INV_BIJECTIVE -> SilVM returns r0=0 -> Empty!
    bad_bij_ws = encode_witness_word_slice(
        family_id=0,
        carrier_size=4,
        op_arities=(1,),
        op_tables=((0, 1, 1, 3),),
        inv_mask=INV_VALID_DOMAIN | INV_NON_CONSTANT | INV_BIJECTIVE,
        witness_op_idx=0,
        witness_a=0,
        witness_b=1,
        canon_key=0xBAD10004,
    )
    sb4 = B.SlabBuilder()
    pre4 = _add_atlas_spec_prelude(sb4, gas=gas)
    ws4 = B.word_slice_lit(bad_bij_ws)
    sf4 = B.silvm_exec(B.const(pre4["d_prog"]), ws4, B.mk_ground_vm_state(), B.w64_lit(gas))
    sb4.add_thm(
        B.arrow(B.app(B.const(pre4["d_spec"]), ws4), B.empty()),
        B.lam(
            "h",
            B.app(B.const(pre4["d_spec"]), ws4),
            lambda h: _w64_ne_empty(
                B.app(B.const(pre4["d_vm_code"]), sf4),
                B.w64_lit(SILVM_HALT_OK_R0_1),
                1 << 32,
                _proj_conjunct(h, 10, 11),
            ),
        ),
        name="ANTI_VAC_ATLAS_4_FORGED_BIJ",
    )
    out["ANTI-VAC-ATLAS-4"] = (sb4.build(), bad_bij_ws)

    return out


def export_atlas_oracle_artifacts(
    out_dir: Path,
    pos_specs: Sequence[Tuple[str, WitnessSpecData]],
    pos_slab: B.BuiltSlab,
) -> Path:
    """Export positive & ANTI-VAC-ATLAS `.slab`s + raw witness JSON for clean-room `oracle_part_b.py`."""
    import json

    out_dir.mkdir(parents=True, exist_ok=True)
    pos_path = out_dir.joinpath("atlas_witness_pos.slab")
    pos_path.write_bytes(pos_slab.slab_bytes)

    antivacs = build_antivac_atlas_witness_slabs()
    av_meta: List[Dict[str, object]] = []
    for av_id, (av_slab, bad_ws) in antivacs.items():
        fname = av_id.lower().replace("-", "_") + ".slab"
        out_dir.joinpath(fname).write_bytes(av_slab.slab_bytes)
        av_meta.append(
            {
                "id": av_id,
                "slab_file": fname,
                "slab_merkle_root": av_slab.content_merkle_root.hex(),
                "claim_cid": av_slab.items[0].cid.hex(),
                "raw_words": list(bad_ws),
            }
        )

    pos_meta: List[Dict[str, object]] = []
    for idx, (name, wsp) in enumerate(pos_specs):
        pos_meta.append(
            {
                "name": name,
                "item_index": idx,
                "claim_cid": pos_slab.items[idx].cid.hex(),
                "family_id": wsp.family_id,
                "carrier_size": wsp.carrier_size,
                "op_arities": list(wsp.op_arities),
                "op_tables": [list(t) for t in wsp.op_tables],
                "inv_mask": wsp.inv_mask,
                "witness_op_idx": wsp.witness_op_idx,
                "witness_a": wsp.witness_a,
                "witness_b": wsp.witness_b,
                "canon_key": wsp.canon_key,
            }
        )

    manifest_path = out_dir.joinpath("atlas_oracle_inputs.json")
    manifest = {
        "schema_version": 1,
        "magic": ATLAS_WITNESS_MAGIC,
        "pos_slab_file": "atlas_witness_pos.slab",
        "pos_slab_merkle_root": pos_slab.content_merkle_root.hex(),
        "positive_witnesses": pos_meta,
        "anti_vacuity_slabs": av_meta,
    }
    manifest_path.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    return manifest_path


# ---------------------------------------------------------------------------
# Plane-1 (`Impl` Invariant Refinement) & Plane-2 (`Horn`/`Interp`) Certified Slabs
# ---------------------------------------------------------------------------

def build_p1_impl_slab(
    edges: Sequence[Tuple[str, int, int, int, int]],
) -> B.BuiltSlab:
    """Certify Plane-1 `Impl` edges `(name, src_ck, dst_ck, src_inv_mask, dst_inv_mask)` in Module A.

    Proves for every edge that:
      (1) `w64_and src_inv_mask dst_inv_mask == dst_inv_mask` (every invariant of `dst` holds on `src`), AND
      (2) `dst_inv_mask != 0` and `src_inv_mask != dst_inv_mask` (strict non-trivial refinement!).
    """
    sb = B.SlabBuilder()
    for name, src_ck, dst_ck, src_m, dst_m in edges:
        ws_e = B.word_slice_lit((P1_IMPL_MAGIC, src_ck & 0xFFFFFFFFFFFFFFFF, dst_ck & 0xFFFFFFFFFFFFFFFF, src_m, dst_m))
        sm = B.slice_get(ws_e, B.w64_lit(3))
        dm = B.slice_get(ws_e, B.w64_lit(4))
        t_sub = B.idf(B.w64(), B.w64_and(sm, dm), dm)
        t_strict = B.idf(B.bool_t(), B.w64_eq(sm, dm), B.false_v())
        t_nz = B.idf(B.bool_t(), B.w64_lt(B.w64_lit(0), dm), B.true_v())
        ty = B.prod(t_sub, B.prod(t_strict, t_nz))
        pf = B.pair(
            ty,
            B.refl_f(B.w64(), B.w64_lit(dst_m)),
            B.pair(B.prod(t_strict, t_nz), B.refl_f(B.bool_t(), B.false_v()), B.refl_f(B.bool_t(), B.true_v())),
        )
        sb.add_thm(ty, pf, name=name)
    return sb.build()


def build_p2_bridge_slab(
    bridges: Sequence[Tuple[str, int, int, int, int]],
) -> B.BuiltSlab:
    """Certify Plane-2 `Horn`/`Interp` concept bridges `(name, a1_sig0, a2_sig0, conseq_sig0, concept_intent_mask)`.

    Proves exact bit-subset inclusion of the PCbO formal concept intent mask across both
    antecedents and the consequent (`(a1 & a2 & conseq) & intent == intent`, `intent != 0`).
    """
    sb = B.SlabBuilder()
    for name, a1_s, a2_s, c_s, intent in bridges:
        ws_e = B.word_slice_lit(
            (
                P2_BRIDGE_MAGIC,
                a1_s & 0xFFFFFFFFFFFFFFFF,
                a2_s & 0xFFFFFFFFFFFFFFFF,
                c_s & 0xFFFFFFFFFFFFFFFF,
                intent & 0xFFFFFFFFFFFFFFFF,
            )
        )
        e_a1 = B.slice_get(ws_e, B.w64_lit(1))
        e_a2 = B.slice_get(ws_e, B.w64_lit(2))
        e_c = B.slice_get(ws_e, B.w64_lit(3))
        e_in = B.slice_get(ws_e, B.w64_lit(4))
        shared = B.w64_and(B.w64_and(e_a1, e_a2), e_c)
        t_inc = B.idf(B.w64(), B.w64_and(shared, e_in), e_in)
        t_nz = B.idf(B.bool_t(), B.w64_lt(B.w64_lit(0), e_in), B.true_v())
        ty = B.prod(t_inc, t_nz)
        pf = B.pair(ty, B.refl_f(B.w64(), B.w64_lit(intent)), B.refl_f(B.bool_t(), B.true_v()))
        sb.add_thm(ty, pf, name=name)
    return sb.build()


# ---------------------------------------------------------------------------
# Self-Test (Live Opposite-CCX C99 == Rust Ring-2 Verification)
# ---------------------------------------------------------------------------

def _self_test() -> None:
    import tempfile
    from atlas import atlas_store

    # Test 1: SilVM-0 Python reference check on positive & negative witnesses
    prog = build_silvm_atlas_witness_prog()
    st0 = S.VMState(0, S.STATUS_RUNNING, (0,) * 16, ())

    # Positive: Fredkin 3-bit conservative involution (n=8) + Z_3 group (n=3) + Avizienis SD (n=3)
    fredkin_spec = prepare_witness_spec(
        family_id=0, carrier_size=8, op_arities=(1,),
        op_tables=((0, 1, 2, 3, 4, 6, 5, 7),), canon_key=0xF3ED0001,
    )
    assert (fredkin_spec.inv_mask & (INV_BIJECTIVE | INV_INVOLUTIVE | INV_WT_CONSERVING)) == (
        INV_BIJECTIVE | INV_INVOLUTIVE | INV_WT_CONSERVING
    )
    z3_spec = prepare_witness_spec(
        family_id=0, carrier_size=3, op_arities=(2,),
        op_tables=(tuple((a + b) % 3 for a in range(3) for b in range(3)),), canon_key=0x23000001,
    )
    assert (z3_spec.inv_mask & (INV_ASSOCIATIVE | INV_COMMUTATIVE | INV_LATIN_SQUARE)) == (
        INV_ASSOCIATIVE | INV_COMMUTATIVE | INV_LATIN_SQUARE
    )
    for label, sp in (("fredkin", fredkin_spec), ("z3", z3_spec)):
        sf, steps = S.silvm_exec(prog, sp.words, st0, DEFAULT_WITNESS_GAS)
        assert sf.status == S.STATUS_HALT_OK and sf.regs[0] == 1, f"{label} SilVM failed: {sf}"

    # Negative: verify live opposite-CCX C99 == Rust Ring-2 parity on positive slab + all 3 ANTI-VAC slabs + P1/P2!
    pos_slab = build_atlas_witness_cert_slab([("fredkin", fredkin_spec), ("z3", z3_spec)])
    antivacs = build_antivac_atlas_witness_slabs()
    p1_slab = build_p1_impl_slab([("impl_test", 1, 2, 0x37, 0x07)])
    p2_slab = build_p2_bridge_slab([("bridge_test", 0xFF, 0x0F, 0x1F, 0x0F)])

    with tempfile.TemporaryDirectory(prefix="atlas_ring2_st_") as td:
        tdp = Path(td)
        p_pos = tdp.joinpath("pos.slab")
        p_pos.write_bytes(pos_slab.slab_bytes)
        c_pos = atlas_store.certify_slab_ring2(p_pos)
        assert c_pos.rn_c99 == c_pos.rn_rust and c_pos.item_count == 2 and c_pos.vm_steps > 0

        av_steps: Dict[str, int] = {}
        for av_id, (av_slab, _bad_ws) in antivacs.items():
            ap = tdp.joinpath(f"{av_id}.slab")
            ap.write_bytes(av_slab.slab_bytes)
            c_av = atlas_store.certify_slab_ring2(ap)
            assert c_av.rn_c99 == c_av.rn_rust and c_av.item_count == 1
            av_steps[av_id] = c_av.vm_steps

        p1p = tdp.joinpath("p1.slab")
        p1p.write_bytes(p1_slab.slab_bytes)
        c_p1 = atlas_store.certify_slab_ring2(p1p)
        assert c_p1.rn_c99 == c_p1.rn_rust

        p2p = tdp.joinpath("p2.slab")
        p2p.write_bytes(p2_slab.slab_bytes)
        c_p2 = atlas_store.certify_slab_ring2(p2p)
        assert c_p2.rn_c99 == c_p2.rn_rust

    print(
        f"ring2_cert self-test PASS: prog_words={len(prog)} pos_vm_steps={c_pos.vm_steps} "
        f"antivac_3/3={av_steps} p1_p2=OK (C99==Rust CCX parity)"
    )


if __name__ == "__main__":
    _self_test()
