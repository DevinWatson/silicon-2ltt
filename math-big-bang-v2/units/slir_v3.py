"""Exact SLIR v3.3 binary wire serializer/decoder & official pure-integer BLAKE3-256.

Clean-Sheet Master Plan v3.3 (2LTT-Silicon x SILICON-GENESIS).
Implements `spec/SLIR-v3.md` and `spec/2LTT-SILICON-A.md` bit-for-bit.
100% pure-integer, zero floats, zero `Path /`, zero `struct` float formats.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Any, Dict, Iterable, List, NamedTuple, Optional, Sequence, Set, Tuple, Union

# ---------------------------------------------------------------------------
# Pure-Integer Official BLAKE3-256 (hash, keyed_hash, derive_key)
# ---------------------------------------------------------------------------

_B3_MASK32: int = 0xFFFFFFFF
_B3_IV: Tuple[int, ...] = (
    0x6A09E667,
    0xBB67AE85,
    0x3C6EF372,
    0xA54FF53A,
    0x510E527F,
    0x9B05688C,
    0x1F83D9AB,
    0x5BE0CD19,
)
_B3_MSG_PERM: Tuple[int, ...] = (2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8)
_B3_CHUNK_START: int = 1 << 0
_B3_CHUNK_END: int = 1 << 1
_B3_PARENT: int = 1 << 2
_B3_ROOT: int = 1 << 3
_B3_KEYED_HASH: int = 1 << 4
_B3_DERIVE_KEY_CONTEXT: int = 1 << 5
_B3_DERIVE_KEY_MATERIAL: int = 1 << 6
_B3_BLOCK_LEN: int = 64
_B3_CHUNK_LEN: int = 1024


def _b3_rotr32(x: int, n: int) -> int:
    return ((x >> n) | ((x << (32 - n)) & _B3_MASK32)) & _B3_MASK32


def _b3_words_from_le(data: bytes) -> List[int]:
    return [int.from_bytes(data[i : i + 4], "little") for i in range(0, len(data), 4)]


def _b3_words_to_le(words: Sequence[int]) -> bytes:
    return b"".join((w & _B3_MASK32).to_bytes(4, "little") for w in words)


def _b3_g(state: List[int], a: int, b: int, c: int, d: int, mx: int, my: int) -> None:
    state[a] = (state[a] + state[b] + mx) & _B3_MASK32
    state[d] = _b3_rotr32(state[d] ^ state[a], 16)
    state[c] = (state[c] + state[d]) & _B3_MASK32
    state[b] = _b3_rotr32(state[b] ^ state[c], 12)
    state[a] = (state[a] + state[b] + my) & _B3_MASK32
    state[d] = _b3_rotr32(state[d] ^ state[a], 8)
    state[c] = (state[c] + state[d]) & _B3_MASK32
    state[b] = _b3_rotr32(state[b] ^ state[c], 7)


def _b3_round(state: List[int], m: Sequence[int]) -> None:
    _b3_g(state, 0, 4, 8, 12, m[0], m[1])
    _b3_g(state, 1, 5, 9, 13, m[2], m[3])
    _b3_g(state, 2, 6, 10, 14, m[4], m[5])
    _b3_g(state, 3, 7, 11, 15, m[6], m[7])
    _b3_g(state, 0, 5, 10, 15, m[8], m[9])
    _b3_g(state, 1, 6, 11, 12, m[10], m[11])
    _b3_g(state, 2, 7, 8, 13, m[12], m[13])
    _b3_g(state, 3, 4, 9, 14, m[14], m[15])


def _b3_compress(
    cv: Sequence[int],
    block_words: Sequence[int],
    counter: int,
    block_len: int,
    flags: int,
) -> List[int]:
    state = [
        cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7],
        _B3_IV[0], _B3_IV[1], _B3_IV[2], _B3_IV[3],
        counter & _B3_MASK32,
        (counter >> 32) & _B3_MASK32,
        block_len & _B3_MASK32,
        flags & _B3_MASK32,
    ]
    m = list(block_words)
    for r in range(7):
        _b3_round(state, m)
        if r < 6:
            m = [m[p] for p in _B3_MSG_PERM]
    for i in range(8):
        state[i] ^= state[i + 8]
        state[i + 8] ^= cv[i]
    return state


class _B3Output(NamedTuple):
    input_cv: Tuple[int, ...]
    block_words: Tuple[int, ...]
    counter: int
    block_len: int
    flags: int

    def chaining_value(self) -> Tuple[int, ...]:
        return tuple(_b3_compress(self.input_cv, self.block_words, self.counter, self.block_len, self.flags)[:8])

    def root_bytes_32(self) -> bytes:
        words = _b3_compress(
            self.input_cv, self.block_words, 0, self.block_len, self.flags | _B3_ROOT
        )[:8]
        return _b3_words_to_le(words)


def _b3_chunk_output(
    key_words: Tuple[int, ...],
    chunk_bytes: bytes,
    chunk_counter: int,
    base_flags: int,
) -> _B3Output:
    cv = list(key_words)
    n = len(chunk_bytes)
    if n == 0:
        return _B3Output(
            input_cv=tuple(cv),
            block_words=(0,) * 16,
            counter=chunk_counter,
            block_len=0,
            flags=base_flags | _B3_CHUNK_START | _B3_CHUNK_END,
        )
    off = 0
    blocks_compressed = 0
    while off + _B3_BLOCK_LEN < n:
        blk = chunk_bytes[off : off + _B3_BLOCK_LEN]
        bwords = _b3_words_from_le(blk)
        fl = base_flags | (_B3_CHUNK_START if blocks_compressed == 0 else 0)
        cv = _b3_compress(cv, bwords, chunk_counter, _B3_BLOCK_LEN, fl)[:8]
        blocks_compressed += 1
        off += _B3_BLOCK_LEN
    rem = chunk_bytes[off:]
    padded = rem + (b"\x00" * (_B3_BLOCK_LEN - len(rem)))
    bwords = tuple(_b3_words_from_le(padded))
    fl = base_flags | _B3_CHUNK_END | (_B3_CHUNK_START if blocks_compressed == 0 else 0)
    return _B3Output(
        input_cv=tuple(cv),
        block_words=bwords,
        counter=chunk_counter,
        block_len=len(rem),
        flags=fl,
    )


def _b3_parent_output(
    left_cv: Tuple[int, ...],
    right_cv: Tuple[int, ...],
    key_words: Tuple[int, ...],
    base_flags: int,
) -> _B3Output:
    return _B3Output(
        input_cv=key_words,
        block_words=left_cv + right_cv,
        counter=0,
        block_len=_B3_BLOCK_LEN,
        flags=base_flags | _B3_PARENT,
    )


def _b3_hash_internal(key_words: Tuple[int, ...], data: bytes, base_flags: int) -> bytes:
    n = len(data)
    if n <= _B3_CHUNK_LEN:
        return _b3_chunk_output(key_words, data, 0, base_flags).root_bytes_32()
    cv_stack: List[Tuple[int, ...]] = []
    chunk_counter = 0
    off = 0
    while off + _B3_CHUNK_LEN < n:
        chunk = data[off : off + _B3_CHUNK_LEN]
        new_cv = _b3_chunk_output(key_words, chunk, chunk_counter, base_flags).chaining_value()
        chunk_counter += 1
        total_chunks = chunk_counter
        while (total_chunks & 1) == 0:
            left_cv = cv_stack.pop()
            new_cv = _b3_parent_output(left_cv, new_cv, key_words, base_flags).chaining_value()
            total_chunks >>= 1
        cv_stack.append(new_cv)
        off += _B3_CHUNK_LEN
    output = _b3_chunk_output(key_words, data[off:], chunk_counter, base_flags)
    while cv_stack:
        left_cv = cv_stack.pop()
        output = _b3_parent_output(left_cv, output.chaining_value(), key_words, base_flags)
    return output.root_bytes_32()


def blake3_hash(data: bytes) -> bytes:
    return _b3_hash_internal(_B3_IV, data, 0)


def blake3_keyed_hash(key: bytes, data: bytes) -> bytes:
    if len(key) != 32:
        raise ValueError(f"BLAKE3 key must be 32 bytes, got {len(key)}")
    kw = tuple(_b3_words_from_le(key))
    return _b3_hash_internal(kw, data, _B3_KEYED_HASH)


def blake3_derive_key(context: str, data: bytes) -> bytes:
    ctx_key = _b3_hash_internal(_B3_IV, context.encode("utf-8"), _B3_DERIVE_KEY_CONTEXT)
    kw = tuple(_b3_words_from_le(ctx_key))
    return _b3_hash_internal(kw, data, _B3_DERIVE_KEY_MATERIAL)


# ---------------------------------------------------------------------------
# Frozen SLIR v3.3 Wire Constants (`spec/SLIR-v3.md`)
# ---------------------------------------------------------------------------

MAGIC_ZONE_A: bytes = b"SLAB\x03\x01\x00\x00"
PROTO_V3_1: int = 0x00000301
MAGIC_ZONE_B: bytes = b"SZB3"

MAX_ZONE_A_LEN: int = 33_554_432
MIN_ZONE_A_LEN: int = 4096
MAX_SLAB_NODES: int = 16_777_216
MAX_ITEM_COUNT: int = 1_048_576
MAX_TLV_COUNT: int = 64
MAX_IMPORT_SIGS: int = 65_536
MAX_UNIV_ARITY: int = 64
MAX_SLICE_WORDS: int = 2_097_152
MAX_LEVEL: int = 65534  # strict < 65535

TLV_FLAG_CRITICAL: int = 0x0001
TLV_CRIT_IMPORT_SIGS: int = 0x0001
TLV_CRIT_IMPORT_CUTS: int = 0x0002
TLV_CRIT_EXPORT_CUTS: int = 0x0003
TLV_CRIT_IMPORT_AST_ARENA: int = 0x0004
TLV_CRIT_WORD_SLICES: int = 0x0005
TLV_CRIT_ITEM_TABLE: int = 0x0006
TLV_CRIT_ITEM_DAG_ARENA: int = 0x0007
VALID_ZONE_A_TAGS: Set[int] = {1, 2, 3, 4, 5, 6, 7}

TLV_ADV_SEMSIG_V1: int = 0xB001
TLV_ADV_STRUCT_SKETCH_V1: int = 0xB002
TLV_ADV_LATENT_V1: int = 0xB003
TLV_ADV_NAMES_V1: int = 0xB004
TLV_ADV_ATLAS_EDGES_V1: int = 0xB005

KIND_THM: int = 0
KIND_DEF: int = 1
KIND_FLAG_PRELUDE_TIER0: int = 0x0004

STAGE_F: int = 0
STAGE_S: int = 1

REF_LOCAL: int = 0
REF_IMPORT: int = 1
REF_CUT: int = 2
REF_INLINE: int = 3

CTX_SLAB: str = "SLIR3:SLAB"
CTX_NODE: str = "SLIR3:NODE"
CTX_THM: str = "SLIR3:THM"
CTX_DEF: str = "SLIR3:DEF"
CTX_PROOF: str = "SLIR3:PROOF"
CTX_MAC: str = "SLIR3:MAC"
CTX_STEP: str = "SLIR3:STEP"

K_NODE: bytes = blake3_derive_key(CTX_NODE, b"")

# Inline 11-tag primitive enum (`spec/SLIR-v3.md` §5.3)
INLINE_PRIM_TO_OPCODE: Dict[int, int] = {
    1: 0x11,   # Empty
    2: 0x13,   # Unit
    3: 0x14,   # tt
    4: 0x15,   # Bool
    5: 0x16,   # false
    6: 0x17,   # true
    7: 0x19,   # Nat
    8: 0x1A,   # zero
    9: 0x30,   # Word64
    10: 0x32,  # WordSlice
    11: 0x34,  # VMState
}
OPCODE_TO_INLINE_PRIM: Dict[int, int] = {op: val for val, op in INLINE_PRIM_TO_OPCODE.items()}
INLINE_VAR_BASE: int = 256
INLINE_VAR_MAX: int = 65536


class WireError(Exception):
    """Typed SLIR v3.3 validation error carrying exact canonical ERR tuple."""

    def __init__(self, phase: str, code_id: int, item_idx: int, node_idx: int, detail: str = "") -> None:
        super().__init__(f"ERR {phase} {code_id} {item_idx} {node_idx}: {detail}")
        self.phase = phase
        self.code_id = code_id
        self.item_idx = item_idx
        self.node_idx = node_idx
        self.detail = detail


# ---------------------------------------------------------------------------
# Alignment & Minimal ULEB128 (`spec/SLIR-v3.md` §5.1)
# ---------------------------------------------------------------------------

def align_up(n: int, align: int) -> int:
    rem = n % align
    return n if rem == 0 else n + (align - rem)


def encode_uleb32(v: int) -> bytes:
    if not (0 <= v <= 0xFFFFFFFF):
        raise ValueError(f"uleb32 value out of u32 range: {v}")
    out = bytearray()
    while True:
        byte = v & 0x7F
        v >>= 7
        if v != 0:
            out.append(byte | 0x80)
        else:
            out.append(byte)
            break
    return bytes(out)


def decode_uleb32(buf: bytes, off: int, item_idx: int = 0, node_idx: int = 0) -> Tuple[int, int]:
    val = 0
    shift = 0
    n = len(buf)
    count = 0
    while True:
        if off >= n:
            raise WireError("DAG", 501, item_idx, node_idx, "truncated uleb32")
        b = buf[off]
        off += 1
        count += 1
        if count > 5:
            raise WireError("DAG", 504, item_idx, node_idx, "uleb32 > 5 bytes")
        if count == 5 and (b & 0xF0) != 0:
            raise WireError("DAG", 504, item_idx, node_idx, "uleb32 5th byte overflow")
        val |= (b & 0x7F) << shift
        if (b & 0x80) == 0:
            if count > 1 and b == 0:
                raise WireError("DAG", 503, item_idx, node_idx, "non-minimal uleb32")
            return (val, off)
        shift += 7


# ---------------------------------------------------------------------------
# Canonical Universe Level NF (`spec/SLIR-v3.md` §5.4, §6.2)
# ---------------------------------------------------------------------------

class Level(NamedTuple):
    c_eff: int
    params: Tuple[Tuple[int, int], ...]  # strictly ascending (param_idx, offset)

    @staticmethod
    def normalize(c_eff: int, params: Iterable[Tuple[int, int]] = ()) -> "Level":
        if not (0 <= c_eff <= MAX_LEVEL):
            raise ValueError(f"Level c_eff out of range [0..{MAX_LEVEL}]: {c_eff}")
        merged: Dict[int, int] = {}
        for p, o in params:
            if p < 0 or p >= MAX_UNIV_ARITY:
                raise ValueError(f"Level param out of range: {p}")
            if not (0 <= o <= MAX_LEVEL):
                raise ValueError(f"Level param offset out of range [0..{MAX_LEVEL}]: {o}")
            if p not in merged or o > merged[p]:
                merged[p] = o
        sorted_params = tuple(sorted(merged.items()))
        if sorted_params:
            max_off = max(o for _, o in sorted_params)
            if c_eff <= max_off:
                c_eff = 0
        return Level(c_eff, sorted_params)

    @staticmethod
    def const(c: int) -> "Level":
        return Level.normalize(c, ())

    @staticmethod
    def param(idx: int, off: int = 0) -> "Level":
        return Level.normalize(0, ((idx, off),))

    def succ(self) -> "Level":
        if not self.params:
            if self.c_eff >= MAX_LEVEL:
                raise ValueError("Level succ overflow (>= 65535)")
            return Level(self.c_eff + 1, ())
        new_c = 0 if self.c_eff == 0 else self.c_eff + 1
        if new_c > MAX_LEVEL:
            raise ValueError("Level succ c_eff overflow (>= 65535)")
        new_p: List[Tuple[int, int]] = []
        for p, o in self.params:
            if o >= MAX_LEVEL:
                raise ValueError("Level succ param offset overflow (>= 65535)")
            new_p.append((p, o + 1))
        return Level.normalize(new_c, new_p)

    def max_with(self, other: "Level") -> "Level":
        c = self.c_eff if self.c_eff >= other.c_eff else other.c_eff
        return Level.normalize(c, self.params + other.params)

    def subst(self, args: Sequence["Level"]) -> "Level":
        c = self.c_eff
        acc_params: List[Tuple[int, int]] = []
        for p, off in self.params:
            if p >= len(args):
                raise ValueError(f"Level param {p} out of bounds for args len {len(args)}")
            sub = args[p]
            if not sub.params:
                shifted_c = sub.c_eff + off
                if shifted_c > MAX_LEVEL:
                    raise ValueError("Level subst overflow (>= 65535)")
                if shifted_c > c:
                    c = shifted_c
            else:
                if sub.c_eff > 0:
                    shifted_c = sub.c_eff + off
                    if shifted_c > MAX_LEVEL:
                        raise ValueError("Level subst c_eff overflow (>= 65535)")
                    if shifted_c > c:
                        c = shifted_c
                for sp, so in sub.params:
                    shifted_o = so + off
                    if shifted_o > MAX_LEVEL:
                        raise ValueError("Level subst param offset overflow (>= 65535)")
                    acc_params.append((sp, shifted_o))
        return Level.normalize(c, acc_params)

    def encode_wire(self, univ_arity: int) -> bytes:
        if self.c_eff > MAX_LEVEL:
            raise ValueError(f"c_eff {self.c_eff} > {MAX_LEVEL}")
        if len(self.params) > univ_arity or len(self.params) > MAX_UNIV_ARITY:
            raise ValueError("Level params exceed univ_arity")
        out = bytearray()
        out.extend(encode_uleb32(self.c_eff))
        out.extend(encode_uleb32(len(self.params)))
        prev = -1
        max_off = 0
        for p, o in self.params:
            if p >= univ_arity or p <= prev or o > MAX_LEVEL:
                raise ValueError(f"Invalid canonical level param ({p}, {o}) for univ_arity={univ_arity}")
            prev = p
            if o > max_off:
                max_off = o
            out.extend(encode_uleb32(p))
            out.extend(encode_uleb32(o))
        if self.params and self.c_eff != 0 and self.c_eff <= max_off:
            raise ValueError(f"Unabsorbed c_eff={self.c_eff} <= max_off={max_off}")
        return bytes(out)

    @staticmethod
    def decode_wire(buf: bytes, off: int, univ_arity: int, item_idx: int = 0, node_idx: int = 0) -> Tuple["Level", int]:
        c_eff, off = decode_uleb32(buf, off, item_idx, node_idx)
        k, off = decode_uleb32(buf, off, item_idx, node_idx)
        if c_eff >= 65535 or k > univ_arity or k > MAX_UNIV_ARITY:
            raise WireError("DAG", 510, item_idx, node_idx, f"level overflow c_eff={c_eff} k={k}")
        params: List[Tuple[int, int]] = []
        prev = -1
        max_off = 0
        for _ in range(k):
            p, off = decode_uleb32(buf, off, item_idx, node_idx)
            po, off = decode_uleb32(buf, off, item_idx, node_idx)
            if p >= univ_arity or po >= 65535:
                raise WireError("DAG", 510, item_idx, node_idx, f"level param/off overflow p={p} po={po}")
            if p <= prev:
                raise WireError("DAG", 511, item_idx, node_idx, f"non-ascending level param {p} <= {prev}")
            prev = p
            if po > max_off:
                max_off = po
            params.append((p, po))
        if k > 0 and c_eff != 0 and c_eff <= max_off:
            raise WireError("DAG", 511, item_idx, node_idx, f"unabsorbed c_eff={c_eff} <= max_off={max_off}")
        return (Level(c_eff, tuple(params)), off)

    def encode_hash(self) -> bytes:
        """Canonical level hash encoding: c_eff:u32 || k:u16 || (param:u16 || off:u32)^k."""
        parts = [self.c_eff.to_bytes(4, "little"), len(self.params).to_bytes(2, "little")]
        for p, o in self.params:
            parts.append(p.to_bytes(2, "little"))
            parts.append(o.to_bytes(4, "little"))
        return b"".join(parts)


# ---------------------------------------------------------------------------
# TermRef (2-bit LSB Tagged Operands, `spec/SLIR-v3.md` §5.2)
# ---------------------------------------------------------------------------

class TermRef(NamedTuple):
    tag: int  # 0=local, 1=import_sig, 2=import_cut, 3=inline
    val: int

    def encode_wire(self) -> bytes:
        if not (0 <= self.tag <= 3) or not (0 <= self.val < (1 << 30)):
            raise ValueError(f"Invalid TermRef: {self}")
        return encode_uleb32((self.val << 2) | self.tag)

    @staticmethod
    def decode_wire(buf: bytes, off: int, item_idx: int = 0, node_idx: int = 0) -> Tuple["TermRef", int]:
        raw, off = decode_uleb32(buf, off, item_idx, node_idx)
        return (TermRef(raw & 0x3, raw >> 2), off)

    @staticmethod
    def local(idx: int) -> "TermRef":
        return TermRef(REF_LOCAL, idx)

    @staticmethod
    def imp(idx: int) -> "TermRef":
        return TermRef(REF_IMPORT, idx)

    @staticmethod
    def inline_prim(prim_enum: int) -> "TermRef":
        if prim_enum not in INLINE_PRIM_TO_OPCODE:
            raise ValueError(f"Unknown inline primitive enum: {prim_enum}")
        return TermRef(REF_INLINE, prim_enum)

    @staticmethod
    def inline_var(db_idx: int) -> "TermRef":
        if not (0 <= db_idx < INLINE_VAR_MAX):
            raise ValueError(f"Inline var db_idx out of range: {db_idx}")
        return TermRef(REF_INLINE, INLINE_VAR_BASE + db_idx)


# ---------------------------------------------------------------------------
# DAG Opcode Registry (Synced verbatim to `spec/2LTT-SILICON-A.md` §3)
# ---------------------------------------------------------------------------

class OpSpec(NamedTuple):
    opcode: int
    name: str
    payload_kind: str   # "none", "var", "const", "sort", "lift", "iw", "w64", "slice", "vm_reg"
    arity: int          # number of TermRef child operands
    bind_slots: Tuple[int, ...] = ()  # child operand indices that bind 1 De Bruijn variable


# Populated & locked verbatim from `spec/2LTT-SILICON-A.md` §3 (`0x01`–`0x70`).
OP_VAR: int = 0x01
OP_CONST: int = 0x02
OP_SORT: int = 0x03
OP_PI: int = 0x04
OP_LAM: int = 0x05
OP_APP: int = 0x06
OP_SIGMA: int = 0x07
OP_PAIR: int = 0x08
OP_FST: int = 0x09
OP_SND: int = 0x0A
OP_LIFT: int = 0x0B
OP_LIFT_INTRO: int = 0x0C
OP_LIFT_LOWER: int = 0x0D
OP_EMPTY: int = 0x11
OP_EMPTY_REC: int = 0x12
OP_UNIT: int = 0x13
OP_TT: int = 0x14
OP_BOOL: int = 0x15
OP_FALSE: int = 0x16
OP_TRUE: int = 0x17
OP_BOOL_REC: int = 0x18
OP_NAT: int = 0x19
OP_ZERO: int = 0x1A
OP_SUCC: int = 0x1B
OP_NAT_REC: int = 0x1C
OP_IW: int = 0x20
OP_SUP: int = 0x21
OP_IW_REC: int = 0x22
OP_IDF: int = 0x28
OP_REFL_F: int = 0x29
OP_J_F: int = 0x2A
OP_EQS: int = 0x2B
OP_REFL_S: int = 0x2C
OP_J_S: int = 0x2D
OP_K_S: int = 0x2E
OP_WORD64: int = 0x30
OP_W64_LIT: int = 0x31
OP_WORD_SLICE: int = 0x32
OP_WORD_SLICE_LIT: int = 0x33
OP_VM_STATE: int = 0x34
OP_MK_VM_STATE: int = 0x35
OP_VM_PC: int = 0x36
OP_VM_STATUS: int = 0x37
OP_VM_REG: int = 0x38
OP_VM_MEM: int = 0x39
OP_W64_ADD_LO: int = 0x3A
OP_W64_ADD_COUT: int = 0x3B
OP_W64_SUB_LO: int = 0x3C
OP_W64_SUB_BOUT: int = 0x3D
OP_W64_MUL_LO: int = 0x3E
OP_W64_MUL_HI: int = 0x3F
OP_W64_CLMUL_LO: int = 0x40
OP_W64_CLMUL_HI: int = 0x41
OP_W64_CLZ: int = 0x42
OP_W64_SHL: int = 0x43
OP_W64_SHR: int = 0x44
OP_W64_AND: int = 0x45
OP_W64_OR: int = 0x46
OP_W64_XOR: int = 0x47
OP_W64_CMOV: int = 0x48
OP_W64_EQ: int = 0x49
OP_W64_LT: int = 0x4A
OP_W64_BIT: int = 0x4B
OP_W64_BIN_REC: int = 0x4C
OP_SLICE_LEN: int = 0x4D
OP_SLICE_GET: int = 0x4E
OP_SLICE_SET: int = 0x4F
OP_SLICE_ZERO: int = 0x50
OP_SILVM_STEP: int = 0x51
OP_SILVM_EXEC: int = 0x52
OP_AX_W64_BIN_REC_STEP_F: int = 0x53
OP_AX_W64_BIN_REC_STEP_S: int = 0x54
OP_AX_SILVM_EXEC_STEP: int = 0x55
OP_AX_VM_STATE_ETA: int = 0x56
OP_AX_W64_EXT: int = 0x57
OP_AX_SLICE_LEN_SET: int = 0x58
OP_AX_SLICE_GET_SET_EQ: int = 0x59
OP_AX_SLICE_GET_SET_NE: int = 0x5A
OP_AX_SLICE_GET_OOB: int = 0x5B
OP_AX_SLICE_SET_OOB: int = 0x5C
OP_AX_SLICE_LEN_ZERO: int = 0x5D
OP_AX_SLICE_GET_ZERO: int = 0x5E
OP_AX_W64_AND_BIT: int = 0x5F
OP_AX_W64_OR_BIT: int = 0x60
OP_AX_W64_XOR_BIT: int = 0x61
OP_AX_W64_SHL_BIT: int = 0x62
OP_AX_W64_SHR_BIT: int = 0x63
OP_AX_W64_CMOV_SPEC: int = 0x64
OP_AX_W64_EQ_REFL: int = 0x65
OP_AX_W64_EQ_SOUND: int = 0x66
OP_AX_W64_LT_SPEC: int = 0x67
OP_AX_W64_CLZ_SPEC: int = 0x68
OP_AX_W64_ADD_LO_SPEC: int = 0x69
OP_AX_W64_ADD_COUT_SPEC: int = 0x6A
OP_AX_W64_SUB_LO_SPEC: int = 0x6B
OP_AX_W64_SUB_BOUT_SPEC: int = 0x6C
OP_AX_W64_MUL_LO_SPEC: int = 0x6D
OP_AX_W64_MUL_HI_SPEC: int = 0x6E
OP_AX_W64_CLMUL_LO_SPEC: int = 0x6F
OP_AX_W64_CLMUL_HI_SPEC: int = 0x70

OP_SPECS: Dict[int, OpSpec] = {}
OP_BY_NAME: Dict[str, int] = {}


def _register_ops(specs: Sequence[OpSpec]) -> None:
    OP_SPECS.clear()
    OP_BY_NAME.clear()
    for sp in specs:
        OP_SPECS[sp.opcode] = sp
        OP_BY_NAME[sp.name] = sp.opcode


_register_ops((
    OpSpec(OP_VAR, "OP_VAR", "var", 0),
    OpSpec(OP_CONST, "OP_CONST", "const", 0),
    OpSpec(OP_SORT, "OP_SORT", "sort", 0),
    OpSpec(OP_PI, "OP_PI", "none", 2, (1,)),
    OpSpec(OP_LAM, "OP_LAM", "none", 2, (1,)),
    OpSpec(OP_APP, "OP_APP", "none", 2),
    OpSpec(OP_SIGMA, "OP_SIGMA", "none", 2, (1,)),
    OpSpec(OP_PAIR, "OP_PAIR", "none", 3),
    OpSpec(OP_FST, "OP_FST", "none", 1),
    OpSpec(OP_SND, "OP_SND", "none", 1),
    OpSpec(OP_LIFT, "OP_LIFT", "lift", 1),
    OpSpec(OP_LIFT_INTRO, "OP_LIFT_INTRO", "lift", 2),
    OpSpec(OP_LIFT_LOWER, "OP_LIFT_LOWER", "none", 1),
    OpSpec(OP_EMPTY, "OP_EMPTY", "none", 0),
    OpSpec(OP_EMPTY_REC, "OP_EMPTY_REC", "none", 2),
    OpSpec(OP_UNIT, "OP_UNIT", "none", 0),
    OpSpec(OP_TT, "OP_TT", "none", 0),
    OpSpec(OP_BOOL, "OP_BOOL", "none", 0),
    OpSpec(OP_FALSE, "OP_FALSE", "none", 0),
    OpSpec(OP_TRUE, "OP_TRUE", "none", 0),
    OpSpec(OP_BOOL_REC, "OP_BOOL_REC", "none", 4),
    OpSpec(OP_NAT, "OP_NAT", "none", 0),
    OpSpec(OP_ZERO, "OP_ZERO", "none", 0),
    OpSpec(OP_SUCC, "OP_SUCC", "none", 1),
    OpSpec(OP_NAT_REC, "OP_NAT_REC", "none", 4),
    OpSpec(OP_IW, "OP_IW", "iw", 8),
    OpSpec(OP_SUP, "OP_SUP", "none", 4),
    OpSpec(OP_IW_REC, "OP_IW_REC", "none", 3),
    OpSpec(OP_IDF, "OP_IDF", "none", 3),
    OpSpec(OP_REFL_F, "OP_REFL_F", "none", 2),
    OpSpec(OP_J_F, "OP_J_F", "none", 6),
    OpSpec(OP_EQS, "OP_EQS", "none", 3),
    OpSpec(OP_REFL_S, "OP_REFL_S", "none", 2),
    OpSpec(OP_J_S, "OP_J_S", "none", 6),
    OpSpec(OP_K_S, "OP_K_S", "none", 5),
    OpSpec(OP_WORD64, "OP_WORD64", "none", 0),
    OpSpec(OP_W64_LIT, "OP_W64_LIT", "w64", 0),
    OpSpec(OP_WORD_SLICE, "OP_WORD_SLICE", "none", 0),
    OpSpec(OP_WORD_SLICE_LIT, "OP_WORD_SLICE_LIT", "slice", 0),
    OpSpec(OP_VM_STATE, "OP_VM_STATE", "none", 0),
    OpSpec(OP_MK_VM_STATE, "OP_MK_VM_STATE", "none", 19),
    OpSpec(OP_VM_PC, "OP_VM_PC", "none", 1),
    OpSpec(OP_VM_STATUS, "OP_VM_STATUS", "none", 1),
    OpSpec(OP_VM_REG, "OP_VM_REG", "vm_reg", 1),
    OpSpec(OP_VM_MEM, "OP_VM_MEM", "none", 1),
    OpSpec(OP_W64_ADD_LO, "OP_W64_ADD_LO", "none", 3),
    OpSpec(OP_W64_ADD_COUT, "OP_W64_ADD_COUT", "none", 3),
    OpSpec(OP_W64_SUB_LO, "OP_W64_SUB_LO", "none", 3),
    OpSpec(OP_W64_SUB_BOUT, "OP_W64_SUB_BOUT", "none", 3),
    OpSpec(OP_W64_MUL_LO, "OP_W64_MUL_LO", "none", 2),
    OpSpec(OP_W64_MUL_HI, "OP_W64_MUL_HI", "none", 2),
    OpSpec(OP_W64_CLMUL_LO, "OP_W64_CLMUL_LO", "none", 2),
    OpSpec(OP_W64_CLMUL_HI, "OP_W64_CLMUL_HI", "none", 2),
    OpSpec(OP_W64_CLZ, "OP_W64_CLZ", "none", 1),
    OpSpec(OP_W64_SHL, "OP_W64_SHL", "none", 2),
    OpSpec(OP_W64_SHR, "OP_W64_SHR", "none", 2),
    OpSpec(OP_W64_AND, "OP_W64_AND", "none", 2),
    OpSpec(OP_W64_OR, "OP_W64_OR", "none", 2),
    OpSpec(OP_W64_XOR, "OP_W64_XOR", "none", 2),
    OpSpec(OP_W64_CMOV, "OP_W64_CMOV", "none", 3),
    OpSpec(OP_W64_EQ, "OP_W64_EQ", "none", 2),
    OpSpec(OP_W64_LT, "OP_W64_LT", "none", 2),
    OpSpec(OP_W64_BIT, "OP_W64_BIT", "none", 2),
    OpSpec(OP_W64_BIN_REC, "OP_W64_BIN_REC", "none", 4),
    OpSpec(OP_SLICE_LEN, "OP_SLICE_LEN", "none", 1),
    OpSpec(OP_SLICE_GET, "OP_SLICE_GET", "none", 2),
    OpSpec(OP_SLICE_SET, "OP_SLICE_SET", "none", 3),
    OpSpec(OP_SLICE_ZERO, "OP_SLICE_ZERO", "none", 1),
    OpSpec(OP_SILVM_STEP, "OP_SILVM_STEP", "none", 3),
    OpSpec(OP_SILVM_EXEC, "OP_SILVM_EXEC", "none", 4),
    OpSpec(OP_AX_W64_BIN_REC_STEP_F, "OP_AX_W64_BIN_REC_STEP_F", "none", 5),
    OpSpec(OP_AX_W64_BIN_REC_STEP_S, "OP_AX_W64_BIN_REC_STEP_S", "none", 5),
    OpSpec(OP_AX_SILVM_EXEC_STEP, "OP_AX_SILVM_EXEC_STEP", "none", 5),
    OpSpec(OP_AX_VM_STATE_ETA, "OP_AX_VM_STATE_ETA", "none", 1),
    OpSpec(OP_AX_W64_EXT, "OP_AX_W64_EXT", "none", 3),
    OpSpec(OP_AX_SLICE_LEN_SET, "OP_AX_SLICE_LEN_SET", "none", 3),
    OpSpec(OP_AX_SLICE_GET_SET_EQ, "OP_AX_SLICE_GET_SET_EQ", "none", 4),
    OpSpec(OP_AX_SLICE_GET_SET_NE, "OP_AX_SLICE_GET_SET_NE", "none", 5),
    OpSpec(OP_AX_SLICE_GET_OOB, "OP_AX_SLICE_GET_OOB", "none", 3),
    OpSpec(OP_AX_SLICE_SET_OOB, "OP_AX_SLICE_SET_OOB", "none", 4),
    OpSpec(OP_AX_SLICE_LEN_ZERO, "OP_AX_SLICE_LEN_ZERO", "none", 1),
    OpSpec(OP_AX_SLICE_GET_ZERO, "OP_AX_SLICE_GET_ZERO", "none", 2),
    OpSpec(OP_AX_W64_AND_BIT, "OP_AX_W64_AND_BIT", "none", 3),
    OpSpec(OP_AX_W64_OR_BIT, "OP_AX_W64_OR_BIT", "none", 3),
    OpSpec(OP_AX_W64_XOR_BIT, "OP_AX_W64_XOR_BIT", "none", 3),
    OpSpec(OP_AX_W64_SHL_BIT, "OP_AX_W64_SHL_BIT", "none", 3),
    OpSpec(OP_AX_W64_SHR_BIT, "OP_AX_W64_SHR_BIT", "none", 3),
    OpSpec(OP_AX_W64_CMOV_SPEC, "OP_AX_W64_CMOV_SPEC", "none", 3),
    OpSpec(OP_AX_W64_EQ_REFL, "OP_AX_W64_EQ_REFL", "none", 1),
    OpSpec(OP_AX_W64_EQ_SOUND, "OP_AX_W64_EQ_SOUND", "none", 3),
    OpSpec(OP_AX_W64_LT_SPEC, "OP_AX_W64_LT_SPEC", "none", 2),
    OpSpec(OP_AX_W64_CLZ_SPEC, "OP_AX_W64_CLZ_SPEC", "none", 1),
    OpSpec(OP_AX_W64_ADD_LO_SPEC, "OP_AX_W64_ADD_LO_SPEC", "none", 3),
    OpSpec(OP_AX_W64_ADD_COUT_SPEC, "OP_AX_W64_ADD_COUT_SPEC", "none", 3),
    OpSpec(OP_AX_W64_SUB_LO_SPEC, "OP_AX_W64_SUB_LO_SPEC", "none", 3),
    OpSpec(OP_AX_W64_SUB_BOUT_SPEC, "OP_AX_W64_SUB_BOUT_SPEC", "none", 3),
    OpSpec(OP_AX_W64_MUL_LO_SPEC, "OP_AX_W64_MUL_LO_SPEC", "none", 2),
    OpSpec(OP_AX_W64_MUL_HI_SPEC, "OP_AX_W64_MUL_HI_SPEC", "none", 2),
    OpSpec(OP_AX_W64_CLMUL_LO_SPEC, "OP_AX_W64_CLMUL_LO_SPEC", "none", 2),
    OpSpec(OP_AX_W64_CLMUL_HI_SPEC, "OP_AX_W64_CLMUL_HI_SPEC", "none", 2),
))


class DagNode(NamedTuple):
    op: int
    children: Tuple[TermRef, ...] = ()
    payload: Any = None  # payload depends on OpSpec.payload_kind


def encode_dag_node(node: DagNode, univ_arity: int) -> bytes:
    sp = OP_SPECS.get(node.op)
    if sp is None:
        raise ValueError(f"Unknown DAG opcode 0x{node.op:02x}")
    if len(node.children) != sp.arity:
        raise ValueError(f"Opcode {sp.name} expects {sp.arity} children, got {len(node.children)}")
    out = bytearray([node.op])
    pk = sp.payload_kind
    if pk == "none":
        pass
    elif pk == "var":
        out.extend(encode_uleb32(int(node.payload)))
    elif pk == "const":
        imp_idx, levels = node.payload
        out.extend(encode_uleb32(int(imp_idx)))
        out.extend(encode_uleb32(len(levels)))
        for lv in levels:
            out.extend(lv.encode_wire(univ_arity))
    elif pk == "sort":
        stage, lv = node.payload
        if stage not in (0, 1):
            raise ValueError(f"Invalid sort stage: {stage}")
        out.append(stage)
        out.extend(lv.encode_wire(univ_arity))
    elif pk == "lift":
        u, v = node.payload
        out.extend(u.encode_wire(univ_arity))
        out.extend(v.encode_wire(univ_arity))
    elif pk == "iw":
        stage = int(node.payload)
        if stage not in (0, 1):
            raise ValueError(f"Invalid IW stage: {stage}")
        out.append(stage)
    elif pk == "w64":
        out.extend((int(node.payload) & ((1 << 64) - 1)).to_bytes(8, "little"))
    elif pk == "slice":
        word_off, word_len = node.payload
        out.extend(encode_uleb32(int(word_off)))
        out.extend(encode_uleb32(int(word_len)))
    elif pk == "vm_reg":
        reg_idx = int(node.payload)
        if not (0 <= reg_idx <= 15):
            raise ValueError(f"Invalid vm_reg index: {reg_idx}")
        out.append(reg_idx)
    else:
        raise ValueError(f"Unknown payload_kind {pk!r}")

    for child in node.children:
        out.extend(child.encode_wire())
    return bytes(out)


def decode_dag_node(
    buf: bytes,
    off: int,
    univ_arity: int,
    item_idx: int,
    node_idx: int,
    import_sig_count: int,
    import_arities: Sequence[int],
    max_imp_allowed: int,
    slice_arena_words: int,
) -> Tuple[DagNode, int]:
    if off >= len(buf):
        raise WireError("DAG", 501, item_idx, node_idx, "truncated node opcode")
    op = buf[off]
    off += 1
    sp = OP_SPECS.get(op)
    if sp is None:
        raise WireError("DAG", 505, item_idx, node_idx, f"unknown opcode 0x{op:02x}")

    pk = sp.payload_kind
    payload: Any = None
    if pk == "none":
        pass
    elif pk == "var":
        db_idx, off = decode_uleb32(buf, off, item_idx, node_idx)
        if db_idx >= INLINE_VAR_MAX:
            raise WireError("DAG", 509, item_idx, node_idx, f"OP_VAR db_idx {db_idx} >= 65536")
        payload = db_idx
    elif pk == "const":
        imp_idx, off = decode_uleb32(buf, off, item_idx, node_idx)
        lvl_cnt, off = decode_uleb32(buf, off, item_idx, node_idx)
        if imp_idx >= max_imp_allowed or imp_idx >= import_sig_count:
            raise WireError("DAG", 507, item_idx, node_idx, f"OP_CONST imp_idx {imp_idx} OOB")
        if lvl_cnt != import_arities[imp_idx]:
            raise WireError("DAG", 507, item_idx, node_idx, f"OP_CONST univ_arity mismatch {lvl_cnt} != {import_arities[imp_idx]}")
        levels: List[Level] = []
        for _ in range(lvl_cnt):
            lv, off = Level.decode_wire(buf, off, univ_arity, item_idx, node_idx)
            levels.append(lv)
        payload = (imp_idx, tuple(levels))
    elif pk == "sort":
        if off >= len(buf):
            raise WireError("DAG", 501, item_idx, node_idx, "truncated OP_SORT stage")
        stage = buf[off]
        off += 1
        if stage not in (0, 1):
            raise WireError("DAG", 505, item_idx, node_idx, f"invalid OP_SORT stage {stage}")
        lv, off = Level.decode_wire(buf, off, univ_arity, item_idx, node_idx)
        payload = (stage, lv)
    elif pk == "lift":
        u, off = Level.decode_wire(buf, off, univ_arity, item_idx, node_idx)
        v, off = Level.decode_wire(buf, off, univ_arity, item_idx, node_idx)
        payload = (u, v)
    elif pk == "iw":
        if off >= len(buf):
            raise WireError("DAG", 501, item_idx, node_idx, "truncated OP_IW stage")
        stage = buf[off]
        off += 1
        if stage not in (0, 1):
            raise WireError("DAG", 505, item_idx, node_idx, f"invalid OP_IW stage {stage}")
        payload = stage
    elif pk == "w64":
        if off + 8 > len(buf):
            raise WireError("DAG", 501, item_idx, node_idx, "truncated OP_W64_LIT")
        payload = int.from_bytes(buf[off : off + 8], "little")
        off += 8
    elif pk == "slice":
        w_off, off = decode_uleb32(buf, off, item_idx, node_idx)
        w_len, off = decode_uleb32(buf, off, item_idx, node_idx)
        if w_len > MAX_SLICE_WORDS or w_off + w_len > slice_arena_words:
            raise WireError("DAG", 512, item_idx, node_idx, f"slice OOB off={w_off} len={w_len} arena={slice_arena_words}")
        payload = (w_off, w_len)
    elif pk == "vm_reg":
        if off >= len(buf):
            raise WireError("DAG", 501, item_idx, node_idx, "truncated OP_VM_REG")
        reg_idx = buf[off]
        off += 1
        if reg_idx >= 16:
            raise WireError("DAG", 505, item_idx, node_idx, f"OP_VM_REG idx {reg_idx} >= 16")
        payload = reg_idx

    children: List[TermRef] = []
    for _ in range(sp.arity):
        ref, off = TermRef.decode_wire(buf, off, item_idx, node_idx)
        if ref.tag == REF_LOCAL:
            if ref.val >= node_idx:
                raise WireError("DAG", 506, item_idx, node_idx, f"local ref {ref.val} >= cur_node_idx {node_idx}")
        elif ref.tag == REF_IMPORT:
            if ref.val >= max_imp_allowed or ref.val >= import_sig_count:
                raise WireError("DAG", 507, item_idx, node_idx, f"import ref {ref.val} OOB")
            if import_arities[ref.val] != 0:
                raise WireError("DAG", 507, item_idx, node_idx, f"01-ref to polymorphic import {ref.val}")
        elif ref.tag == REF_CUT:
            raise WireError("DAG", 508, item_idx, node_idx, "10-cut ref rejected in Phases 1-3")
        elif ref.tag == REF_INLINE:
            is_prim = ref.val in INLINE_PRIM_TO_OPCODE
            is_var = INLINE_VAR_BASE <= ref.val < INLINE_VAR_BASE + INLINE_VAR_MAX
            if not (is_prim or is_var):
                raise WireError("DAG", 509, item_idx, node_idx, f"invalid 11-inline val {ref.val}")
        children.append(ref)

    return (DagNode(op=op, children=tuple(children), payload=payload), off)


# ---------------------------------------------------------------------------
# Syntactic Bottom-Up canon_hash, ClaimCID, DefCID, proof_cid, R_0, R_{k+1}
# ---------------------------------------------------------------------------

def _hash_inline_ref(ref: TermRef) -> bytes:
    if ref.val in INLINE_PRIM_TO_OPCODE:
        op = INLINE_PRIM_TO_OPCODE[ref.val]
        return blake3_keyed_hash(K_NODE, bytes([op]))
    db_idx = ref.val - INLINE_VAR_BASE
    return blake3_keyed_hash(K_NODE, bytes([0x01]) + db_idx.to_bytes(4, "little"))


def compute_dag_canon_hashes(
    nodes: Sequence[DagNode],
    import_cids: Sequence[bytes],
    word_slice_arena: Sequence[int],
) -> List[bytes]:
    """Compute bottom-up sharing-invariant canon_hash[0..len(nodes)-1] in O(|V|)."""
    hashes: List[bytes] = []

    def _ref_hash(ref: TermRef) -> bytes:
        if ref.tag == REF_LOCAL:
            return hashes[ref.val]
        if ref.tag == REF_IMPORT:
            # Identical to OP_CONST(imp_idx, [])
            return blake3_keyed_hash(K_NODE, bytes([0x02]) + import_cids[ref.val] + (0).to_bytes(2, "little"))
        if ref.tag == REF_INLINE:
            return _hash_inline_ref(ref)
        raise ValueError(f"Unsupported TermRef tag in canon_hash: {ref.tag}")

    for nd in nodes:
        sp = OP_SPECS[nd.op]
        parts = [bytes([nd.op])]
        pk = sp.payload_kind
        if pk == "none":
            pass
        elif pk == "var":
            parts.append(int(nd.payload).to_bytes(4, "little"))
        elif pk == "const":
            imp_idx, levels = nd.payload
            parts.append(import_cids[imp_idx])
            parts.append(len(levels).to_bytes(2, "little"))
            for lv in levels:
                parts.append(lv.encode_hash())
        elif pk == "sort":
            stage, lv = nd.payload
            parts.append(bytes([stage]))
            parts.append(lv.encode_hash())
        elif pk == "lift":
            u, v = nd.payload
            parts.append(u.encode_hash())
            parts.append(v.encode_hash())
        elif pk == "iw":
            parts.append(bytes([int(nd.payload)]))
        elif pk == "w64":
            parts.append((int(nd.payload) & ((1 << 64) - 1)).to_bytes(8, "little"))
        elif pk == "slice":
            w_off, w_len = nd.payload
            parts.append(int(w_len).to_bytes(4, "little"))
            for w in word_slice_arena[w_off : w_off + w_len]:
                parts.append((w & ((1 << 64) - 1)).to_bytes(8, "little"))
        elif pk == "vm_reg":
            parts.append(bytes([int(nd.payload)]))

        for ch in nd.children:
            parts.append(_ref_hash(ch))
        hashes.append(blake3_keyed_hash(K_NODE, b"".join(parts)))
    return hashes


def compute_claim_cid(caps: int, axiom_mask: int, univ_arity: int, type_hash: bytes) -> bytes:
    """50-byte preimage -> 32-byte ClaimCID."""
    if len(type_hash) != 32:
        raise ValueError("type_hash must be 32 bytes")
    pre = (
        caps.to_bytes(8, "little")
        + axiom_mask.to_bytes(8, "little")
        + univ_arity.to_bytes(2, "little")
        + type_hash
    )
    return blake3_derive_key(CTX_THM, pre)


def compute_def_cid(caps: int, axiom_mask: int, univ_arity: int, type_hash: bytes, body_hash: bytes) -> bytes:
    """82-byte preimage -> 32-byte DefCID."""
    if len(type_hash) != 32 or len(body_hash) != 32:
        raise ValueError("type_hash and body_hash must be 32 bytes")
    pre = (
        caps.to_bytes(8, "little")
        + axiom_mask.to_bytes(8, "little")
        + univ_arity.to_bytes(2, "little")
        + type_hash
        + body_hash
    )
    return blake3_derive_key(CTX_DEF, pre)


def compute_proof_cid(claim_cid: bytes, rank: int, body_hash: bytes) -> bytes:
    """68-byte preimage -> 32-byte CRDT proof_cid."""
    if len(claim_cid) != 32 or len(body_hash) != 32:
        raise ValueError("claim_cid and body_hash must be 32 bytes")
    pre = claim_cid + rank.to_bytes(4, "little") + body_hash
    return blake3_derive_key(CTX_PROOF, pre)


def compute_content_merkle_root(zone_a: bytes) -> bytes:
    return blake3_derive_key(CTX_SLAB, zone_a)


def compute_r0(nonce: bytes, proto: int, slab_caps: int, merkle_root: bytes) -> bytes:
    """60-byte preimage -> 32-byte R_0."""
    if len(nonce) != 16 or len(merkle_root) != 32:
        raise ValueError("nonce must be 16 B and merkle_root must be 32 B")
    pre = nonce + proto.to_bytes(4, "little") + slab_caps.to_bytes(8, "little") + merkle_root
    return blake3_derive_key(CTX_MAC, pre)


def compute_r_next(
    r_prev: bytes,
    item_idx: int,
    kind: int,
    cid: bytes,
    rank: int,
    caps: int,
    axiom_mask: int,
    node_count: int,
    vm_summary: int,
) -> bytes:
    """104-byte preimage -> 32-byte R_{k+1}."""
    if len(r_prev) != 32 or len(cid) != 32:
        raise ValueError("r_prev and cid must be 32 bytes")
    pre = (
        r_prev
        + item_idx.to_bytes(4, "little")
        + bytes([kind & 0xFF, 0, 0, 0])
        + cid
        + rank.to_bytes(4, "little")
        + caps.to_bytes(8, "little")
        + axiom_mask.to_bytes(8, "little")
        + node_count.to_bytes(4, "little")
        + (vm_summary & ((1 << 64) - 1)).to_bytes(8, "little")
    )
    return blake3_derive_key(CTX_MAC, pre)


# ---------------------------------------------------------------------------
# Entry Structures, DAG Reachability/Free-Var Validation & Slab Encoding
# ---------------------------------------------------------------------------

class ImportSigSpec(NamedTuple):
    cid: bytes                # 32 B
    caps: int                 # u64
    axiom_mask: int           # u64
    max_rank: int             # u32
    univ_arity: int           # u16
    kind_flags: int           # u16 (bits[1:0] in {0,1}, bit2 optional)
    nodes: Tuple[DagNode, ...]
    type_root: int
    body_root: Optional[int]  # None for THM, int for DEF


class ItemSpec(NamedTuple):
    kind_flags: int           # u32 (0=THM, 1=DEF)
    univ_arity: int           # u16
    caps: int                 # u64
    axiom_mask: int           # u64
    nodes: Tuple[DagNode, ...]
    type_root: int
    body_root: int


class DecodedSlab(NamedTuple):
    proto: int
    flags: int
    slab_caps: int
    zone_a_len: int
    content_merkle_root: bytes
    word_slices: Tuple[int, ...]
    imports: Tuple[ImportSigSpec, ...]
    items: Tuple[ItemSpec, ...]
    zone_b_raw: bytes


def validate_dag_reachability_and_closed(
    nodes: Sequence[DagNode],
    roots: Sequence[int],
    item_idx: int,
) -> Tuple[int, Set[int]]:
    """Verify closedness (max_free_var == 0 on roots) and 0 dead nodes. Returns (max_free_var, imp_refs)."""
    n = len(nodes)
    max_fv = [0] * n
    imp_refs: Set[int] = set()

    for i, nd in enumerate(nodes):
        sp = OP_SPECS[nd.op]
        fv = 0
        if sp.payload_kind == "var":
            fv = int(nd.payload) + 1
        elif sp.payload_kind == "const":
            imp_refs.add(int(nd.payload[0]))
        for c_idx, ref in enumerate(nd.children):
            c_fv = 0
            if ref.tag == REF_LOCAL:
                c_fv = max_fv[ref.val]
            elif ref.tag == REF_IMPORT:
                imp_refs.add(ref.val)
            elif ref.tag == REF_INLINE and ref.val >= INLINE_VAR_BASE:
                c_fv = (ref.val - INLINE_VAR_BASE) + 1
            if c_idx in sp.bind_slots and c_fv > 0:
                c_fv -= 1
            if c_fv > fv:
                fv = c_fv
        max_fv[i] = fv

    for r in roots:
        if r >= n:
            raise WireError("DAG", 506, item_idx, r, "root out of range")
        if max_fv[r] != 0:
            raise WireError("DAG", 513, item_idx, r, f"free De Bruijn variable escapes root (max_fv={max_fv[r]})")

    reachable = [False] * n
    for r in roots:
        reachable[r] = True
    for i in range(n - 1, -1, -1):
        if not reachable[i]:
            continue
        for ref in nodes[i].children:
            if ref.tag == REF_LOCAL:
                reachable[ref.val] = True

    for i in range(n):
        if not reachable[i]:
            raise WireError("DAG", 514, item_idx, i, f"dead unreachable node {i}")

    return (0, imp_refs)


def compute_item_rank(
    imp_refs: Iterable[int],
    imports: Sequence[ImportSigSpec],
    *,
    phase: str = "DAG",
    err_code: int = 515,
    owner_idx: int = 0,
) -> int:
    """Unified acyclic rank propagation across BOTH DEF and THM (`spec/SLIR-v3.md` §8.1)."""
    rank = 0
    for idx in imp_refs:
        imp = imports[idx]
        kind = imp.kind_flags & 0x3
        if kind == KIND_THM:
            if imp.max_rank == 0xFFFFFFFF:
                node_idx = 0 if phase == "IMPORT" else idx
                raise WireError(phase, err_code, owner_idx, node_idx, "rank u32 overflow")
            cand = imp.max_rank + 1
        else:
            cand = imp.max_rank
        if cand > rank:
            rank = cand
    return rank


def encode_zone_a(
    items: Sequence[ItemSpec],
    imports: Sequence[ImportSigSpec] = (),
    word_slices: Sequence[int] = (),
    *,
    slab_caps: int = 0,
    include_empty_cut_tlvs: bool = False,
) -> Tuple[bytes, bytes]:
    """Encode a complete 4 KB-aligned, 64 B-aligned, zero-gap Zone A.

    Returns (zone_a_bytes, content_merkle_root).
    """
    if not (1 <= len(items) <= MAX_ITEM_COUNT):
        raise ValueError(f"item_count out of range: {len(items)}")
    if len(imports) > MAX_IMPORT_SIGS:
        raise ValueError(f"import_sig_count out of range: {len(imports)}")

    tlvs: List[Tuple[int, bytes]] = []

    # 0x0001 IMPORT_SIGS & 0x0004 IMPORT_AST_ARENA
    imp_ast_buf = bytearray()
    if imports:
        imp_tbl = bytearray()
        imp_tbl.extend(len(imports).to_bytes(4, "little"))
        imp_tbl.extend((0).to_bytes(4, "little"))
        for imp in imports:
            ast_off = len(imp_ast_buf)
            kind = imp.kind_flags & 0x3
            imp_ast_buf.extend(len(imp.nodes).to_bytes(4, "little"))
            imp_ast_buf.extend(imp.type_root.to_bytes(4, "little"))
            if kind == KIND_DEF:
                if imp.body_root is None:
                    raise ValueError("DEF ImportSig requires body_root")
                imp_ast_buf.extend(imp.body_root.to_bytes(4, "little"))
            for nd in imp.nodes:
                imp_ast_buf.extend(encode_dag_node(nd, imp.univ_arity))
            ast_len = len(imp_ast_buf) - ast_off

            if len(imp.cid) != 32:
                raise ValueError("ImportSig cid must be 32 B")
            imp_tbl.extend(imp.cid)
            imp_tbl.extend(imp.caps.to_bytes(8, "little"))
            imp_tbl.extend(imp.axiom_mask.to_bytes(8, "little"))
            imp_tbl.extend(imp.max_rank.to_bytes(4, "little"))
            imp_tbl.extend(imp.univ_arity.to_bytes(2, "little"))
            imp_tbl.extend(imp.kind_flags.to_bytes(2, "little"))
            imp_tbl.extend(ast_off.to_bytes(4, "little"))
            imp_tbl.extend(ast_len.to_bytes(4, "little"))
        tlvs.append((TLV_CRIT_IMPORT_SIGS, bytes(imp_tbl)))

    if include_empty_cut_tlvs:
        tlvs.append((TLV_CRIT_IMPORT_CUTS, (0).to_bytes(8, "little")))
        tlvs.append((TLV_CRIT_EXPORT_CUTS, (0).to_bytes(8, "little")))

    if imports:
        tlvs.append((TLV_CRIT_IMPORT_AST_ARENA, bytes(imp_ast_buf)))

    # 0x0005 WORD_SLICES
    if word_slices:
        ws_bytes = b"".join((w & ((1 << 64) - 1)).to_bytes(8, "little") for w in word_slices)
        tlvs.append((TLV_CRIT_WORD_SLICES, ws_bytes))

    # 0x0006 ITEM_TABLE & 0x0007 ITEM_DAG_ARENA
    item_tbl = bytearray()
    item_dag_buf = bytearray()
    total_nodes = sum(len(imp.nodes) for imp in imports)
    for m in items:
        total_nodes += len(m.nodes)
        dag_off = len(item_dag_buf)
        for nd in m.nodes:
            item_dag_buf.extend(encode_dag_node(nd, m.univ_arity))
        dag_len = len(item_dag_buf) - dag_off

        item_tbl.extend(m.kind_flags.to_bytes(4, "little"))
        item_tbl.extend(m.univ_arity.to_bytes(2, "little"))
        item_tbl.extend((0).to_bytes(2, "little"))  # pad0
        item_tbl.extend(m.caps.to_bytes(8, "little"))
        item_tbl.extend(m.axiom_mask.to_bytes(8, "little"))
        item_tbl.extend(dag_off.to_bytes(4, "little"))
        item_tbl.extend(dag_len.to_bytes(4, "little"))
        item_tbl.extend(len(m.nodes).to_bytes(4, "little"))
        item_tbl.extend(m.type_root.to_bytes(4, "little"))
        item_tbl.extend(m.body_root.to_bytes(4, "little"))
        item_tbl.extend(b"\x00" * 20)

    if total_nodes > MAX_SLAB_NODES:
        raise ValueError(f"total slab nodes {total_nodes} > {MAX_SLAB_NODES}")

    tlvs.append((TLV_CRIT_ITEM_TABLE, bytes(item_tbl)))
    tlvs.append((TLV_CRIT_ITEM_DAG_ARENA, bytes(item_dag_buf)))

    # Layout directory + 64 B aligned payloads + 4 KB aligned zone_a_len
    dir_end = 64 + 16 * len(tlvs)
    cursor = align_up(dir_end, 64)
    placed: List[Tuple[int, int, bytes]] = []
    for tag, payload in tlvs:
        off = cursor
        placed.append((tag, off, payload))
        cursor = align_up(off + len(payload), 64)

    zone_a_len = align_up(max(cursor, MIN_ZONE_A_LEN), 4096)
    if zone_a_len > MAX_ZONE_A_LEN:
        raise ValueError(f"zone_a_len {zone_a_len} exceeds MAX_ZONE_A_LEN ({MAX_ZONE_A_LEN})")

    buf = bytearray(zone_a_len)
    # 64 B Header
    buf[0:8] = MAGIC_ZONE_A
    buf[8:12] = PROTO_V3_1.to_bytes(4, "little")
    buf[12:16] = (0).to_bytes(4, "little")  # flags
    buf[16:24] = slab_caps.to_bytes(8, "little")
    buf[24:28] = zone_a_len.to_bytes(4, "little")
    buf[28:32] = len(items).to_bytes(4, "little")
    buf[32:34] = len(tlvs).to_bytes(2, "little")
    # buf[34:64] already zeroed

    # 16 B TLV directory entries
    for idx, (tag, off, payload) in enumerate(placed):
        d_off = 64 + 16 * idx
        buf[d_off : d_off + 2] = tag.to_bytes(2, "little")
        buf[d_off + 2 : d_off + 4] = TLV_FLAG_CRITICAL.to_bytes(2, "little")
        buf[d_off + 4 : d_off + 8] = off.to_bytes(4, "little")
        buf[d_off + 8 : d_off + 12] = len(payload).to_bytes(4, "little")
        # pad[4] already zeroed
        buf[off : off + len(payload)] = payload

    zone_a = bytes(buf)
    merkle = compute_content_merkle_root(zone_a)
    return (zone_a, merkle)


def encode_zone_b(zone_a_merkle: bytes, adv_tlvs: Sequence[Tuple[int, bytes]] = ()) -> bytes:
    """Encode self-framed Zone B (`"SZB3"`, 64 B header + 16 B TLV dir + 64 B-aligned payloads)."""
    if len(zone_a_merkle) != 32:
        raise ValueError("zone_a_merkle must be 32 B")
    sorted_tlvs = sorted(adv_tlvs, key=lambda kv: kv[0])
    dir_end = 64 + 16 * len(sorted_tlvs)
    cursor = align_up(dir_end, 64)
    placed: List[Tuple[int, int, bytes]] = []
    for tag, payload in sorted_tlvs:
        placed.append((tag, cursor, payload))
        cursor = align_up(cursor + len(payload), 64)
    zone_b_len = max(cursor, 64)
    buf = bytearray(zone_b_len)
    buf[0:4] = MAGIC_ZONE_B
    buf[4:8] = zone_b_len.to_bytes(4, "little")
    buf[8:12] = len(sorted_tlvs).to_bytes(4, "little")
    buf[12:16] = (0).to_bytes(4, "little")
    buf[16:48] = zone_a_merkle
    for idx, (tag, off, payload) in enumerate(placed):
        d_off = 64 + 16 * idx
        buf[d_off : d_off + 2] = tag.to_bytes(2, "little")
        buf[d_off + 2 : d_off + 4] = (0).to_bytes(2, "little")
        buf[d_off + 4 : d_off + 8] = off.to_bytes(4, "little")
        buf[d_off + 8 : d_off + 12] = len(payload).to_bytes(4, "little")
        buf[off : off + len(payload)] = payload
    return bytes(buf)


def decode_slab(raw: bytes) -> DecodedSlab:
    """Strictly validate and decode an `.slab` byte buffer following `spec/SLIR-v3.md` precedence."""
    if len(raw) < 64:
        raise WireError("IO", 103, 0, 0, "file_len < 64")

    # Stage 2: HDR (2xx)
    if raw[0:8] != MAGIC_ZONE_A:
        raise WireError("HDR", 201, 0, 0, "bad magic")
    proto = int.from_bytes(raw[8:12], "little")
    if proto != PROTO_V3_1:
        raise WireError("HDR", 202, 0, 0, f"bad proto 0x{proto:08x}")
    flags = int.from_bytes(raw[12:16], "little")
    if flags != 0:
        raise WireError("HDR", 203, 0, 0, "nonzero flags")
    slab_caps = int.from_bytes(raw[16:24], "little")
    if slab_caps != 0:
        raise WireError("HDR", 204, 0, 0, f"unsupported slab_caps 0x{slab_caps:x}")
    zone_a_len = int.from_bytes(raw[24:28], "little")
    if zone_a_len < MIN_ZONE_A_LEN or zone_a_len > MAX_ZONE_A_LEN or (zone_a_len & 4095) != 0 or len(raw) < zone_a_len:
        raise WireError("HDR", 205, 0, 0, f"bad zone_a_len={zone_a_len} file_len={len(raw)}")
    item_count = int.from_bytes(raw[28:32], "little")
    if item_count == 0 or item_count > MAX_ITEM_COUNT:
        raise WireError("HDR", 206, 0, 0, f"bad item_count={item_count}")
    tlv_count = int.from_bytes(raw[32:34], "little")
    if tlv_count == 0 or tlv_count > MAX_TLV_COUNT:
        raise WireError("HDR", 207, 0, 0, f"bad tlv_count={tlv_count}")
    if any(b != 0 for b in raw[34:64]):
        raise WireError("HDR", 208, 0, 0, "nonzero header pad")

    zone_a = raw[:zone_a_len]
    zone_b_raw = raw[zone_a_len:]
    merkle = compute_content_merkle_root(zone_a)

    # Stage 3: TLV (3xx)
    dir_end = 64 + 16 * tlv_count
    if dir_end > zone_a_len:
        raise WireError("TLV", 301, 0, 0, "tlv directory OOB")

    tlv_map: Dict[int, bytes] = {}
    gap_spans: List[Tuple[int, int]] = []
    prev_tag = 0
    prev_end = dir_end
    min_off = align_up(dir_end, 64)

    # Strict Stage-3 precedence: validate ALL TLV dir entries (302->303->304->305) BEFORE gaps (306)
    for idx in range(tlv_count):
        d = 64 + 16 * idx
        tag = int.from_bytes(zone_a[d : d + 2], "little")
        tflags = int.from_bytes(zone_a[d + 2 : d + 4], "little")
        off = int.from_bytes(zone_a[d + 4 : d + 8], "little")
        tlen = int.from_bytes(zone_a[d + 8 : d + 12], "little")
        tpad = int.from_bytes(zone_a[d + 12 : d + 16], "little")
        if tflags != TLV_FLAG_CRITICAL or tpad != 0:
            raise WireError("TLV", 302, idx, 0, "bad TLV flags or pad")
        if tag not in VALID_ZONE_A_TAGS:
            raise WireError("TLV", 303, idx, tag, f"unknown critical tag 0x{tag:04x}")
        if tag <= prev_tag:
            raise WireError("TLV", 304, idx, tag, "duplicate or non-ascending TLV tag")
        if (off & 63) != 0 or off < min_off or off + tlen > zone_a_len:
            raise WireError("TLV", 305, idx, 0, f"bad TLV align/bounds off={off} len={tlen}")
        gap_spans.append((prev_end, off))
        tlv_map[tag] = zone_a[off : off + tlen]
        prev_tag = tag
        prev_end = off + tlen
        min_off = align_up(prev_end, 64)

    gap_spans.append((prev_end, zone_a_len))
    for g_start, g_end in gap_spans:
        if any(b != 0 for b in zone_a[g_start:g_end]):
            raise WireError("TLV", 306, 0, 0, f"nonzero gap bytes [{g_start}..{g_end})")

    if TLV_CRIT_ITEM_TABLE not in tlv_map or TLV_CRIT_ITEM_DAG_ARENA not in tlv_map:
        raise WireError("TLV", 307, 0, 0, "missing required 0x0006 or 0x0007")

    # Cuts rejected if non-empty in Phases 1-3
    for cut_tag, stride in ((TLV_CRIT_IMPORT_CUTS, 128), (TLV_CRIT_EXPORT_CUTS, 64)):
        if cut_tag in tlv_map:
            cb = tlv_map[cut_tag]
            if len(cb) < 8 or int.from_bytes(cb[4:8], "little") != 0:
                raise WireError("TLV", 308, 0, 0, "bad cut table header")
            cnt = int.from_bytes(cb[0:4], "little")
            if len(cb) != 8 + cnt * stride:
                raise WireError("TLV", 308, 0, 0, "cut table length mismatch")
            if cnt != 0:
                raise WireError("TLV", 309, 0, 0, "non-empty cut table in Phases 1-3")

    # WordSliceArena (0x0005)
    word_slices: Tuple[int, ...] = ()
    if TLV_CRIT_WORD_SLICES in tlv_map:
        wsb = tlv_map[TLV_CRIT_WORD_SLICES]
        if len(wsb) % 8 != 0:
            raise WireError("TLV", 308, 0, 0, "WORD_SLICES len % 8 != 0")
        word_slices = tuple(int.from_bytes(wsb[i : i + 8], "little") for i in range(0, len(wsb), 8))

    # ImportSigTable (0x0001) + ImportAstArena (0x0004)
    import_sig_count = 0
    raw_imp_entries: List[Tuple[bytes, int, int, int, int, int, int, int]] = []
    if TLV_CRIT_IMPORT_SIGS in tlv_map:
        ib = tlv_map[TLV_CRIT_IMPORT_SIGS]
        if len(ib) < 8 or int.from_bytes(ib[4:8], "little") != 0:
            raise WireError("TLV", 308, 0, 0, "bad IMPORT_SIGS header")
        import_sig_count = int.from_bytes(ib[0:4], "little")
        if len(ib) != 8 + 64 * import_sig_count:
            raise WireError("TLV", 308, 0, 0, "IMPORT_SIGS length mismatch")
        if import_sig_count > MAX_IMPORT_SIGS:
            raise WireError("TLV", 311, 0, 0, "import_sig_count > 65536")
        for i in range(import_sig_count):
            e = ib[8 + 64 * i : 8 + 64 * (i + 1)]
            raw_imp_entries.append((
                e[0:32],
                int.from_bytes(e[32:40], "little"),
                int.from_bytes(e[40:48], "little"),
                int.from_bytes(e[48:52], "little"),
                int.from_bytes(e[52:54], "little"),
                int.from_bytes(e[54:56], "little"),
                int.from_bytes(e[56:60], "little"),
                int.from_bytes(e[60:64], "little"),
            ))

    if import_sig_count > 0 and TLV_CRIT_IMPORT_AST_ARENA not in tlv_map:
        raise WireError("TLV", 307, 0, 0, "missing 0x0004 IMPORT_AST_ARENA")
    imp_ast_arena = tlv_map.get(TLV_CRIT_IMPORT_AST_ARENA, b"")
    if import_sig_count == 0 and len(imp_ast_arena) != 0:
        raise WireError("TLV", 308, 0, 0, "non-empty IMPORT_AST_ARENA with 0 imports")

    # ItemTable (0x0006)
    mtb = tlv_map[TLV_CRIT_ITEM_TABLE]
    if len(mtb) != 64 * item_count:
        raise WireError("TLV", 308, 0, 0, "ITEM_TABLE length mismatch")
    dag_arena = tlv_map[TLV_CRIT_ITEM_DAG_ARENA]

    raw_items: List[Tuple[int, int, int, int, int, int, int, int, int]] = []
    exp_dag_off = 0
    total_item_nodes = 0
    for k in range(item_count):
        e = mtb[64 * k : 64 * (k + 1)]
        kf = int.from_bytes(e[0:4], "little")
        ua = int.from_bytes(e[4:6], "little")
        pad0 = int.from_bytes(e[6:8], "little")
        mcaps = int.from_bytes(e[8:16], "little")
        maxiom = int.from_bytes(e[16:24], "little")
        doff = int.from_bytes(e[24:28], "little")
        dlen = int.from_bytes(e[28:32], "little")
        ncnt = int.from_bytes(e[32:36], "little")
        troot = int.from_bytes(e[36:40], "little")
        broot = int.from_bytes(e[40:44], "little")
        if (
            kf not in (0, 1)
            or ua > MAX_UNIV_ARITY
            or pad0 != 0
            or mcaps != 0
            or maxiom != 0
            or doff != exp_dag_off
            or dlen == 0
            or doff + dlen > len(dag_arena)
            or ncnt == 0
            or troot >= ncnt
            or broot >= ncnt
            or any(b != 0 for b in e[44:64])
        ):
            raise WireError("TLV", 310, k, 0, "invalid ItemEntry")
        exp_dag_off += dlen
        total_item_nodes += ncnt
        raw_items.append((kf, ua, mcaps, maxiom, doff, dlen, ncnt, troot, broot))
    if exp_dag_off != len(dag_arena):
        raise WireError("TLV", 310, item_count - 1, 0, "ITEM_DAG_ARENA trailing bytes")
    if total_item_nodes > MAX_SLAB_NODES:
        raise WireError("TLV", 311, 0, 0, f"Stage-3 sum(item.node_count) {total_item_nodes} > 2^24")

    # Stage 4: IMPORT (4xx)
    imports_out: List[ImportSigSpec] = []
    import_cids: List[bytes] = []
    import_arities: List[int] = []
    exp_ast_off = 0
    total_imp_nodes = 0
    for i, (cid, icaps, iax, max_rank, ua, kf, aoff, alen) in enumerate(raw_imp_entries):
        kind = kf & 0x3
        if kind not in (0, 1) or (kf & ~0x7) != 0 or ua > MAX_UNIV_ARITY:
            raise WireError("IMPORT", 401, i, 0, "bad ImportSig flags/arity")
        if icaps != 0 or iax != 0:
            raise WireError("IMPORT", 402, i, 0, "unsupported ImportSig caps/axiom_mask")
        if aoff != exp_ast_off or alen < 8 or aoff + alen > len(imp_ast_arena):
            raise WireError("IMPORT", 403, i, 0, "bad ImportAstArena slice bounds")
        exp_ast_off += alen

        sl = imp_ast_arena[aoff : aoff + alen]
        ncnt = int.from_bytes(sl[0:4], "little")
        troot = int.from_bytes(sl[4:8], "little")
        if kind == KIND_DEF:
            if len(sl) < 12:
                raise WireError("IMPORT", 404, i, 0, "truncated DEF import header")
            broot: Optional[int] = int.from_bytes(sl[8:12], "little")
            cur = 12
        else:
            broot = None
            cur = 8
        if ncnt == 0 or troot >= ncnt or (broot is not None and broot >= ncnt):
            raise WireError("IMPORT", 404, i, 0, "invalid import node_count/root")
        total_imp_nodes += ncnt
        if total_imp_nodes + total_item_nodes > MAX_SLAB_NODES:
            raise WireError("IMPORT", 404, i, 0, "combined slab node count > 2^24")

        nodes: List[DagNode] = []
        for ni in range(ncnt):
            try:
                nd, cur = decode_dag_node(
                    sl, cur, ua, i, ni, i, import_arities, i, len(word_slices)
                )
            except WireError as we:
                raise WireError("IMPORT", 404, i, we.node_idx, we.detail) from we
            nodes.append(nd)
        if cur != len(sl):
            raise WireError("IMPORT", 404, i, ncnt - 1, "trailing bytes in import slice")

        roots = [troot] if broot is None else [troot, broot]
        try:
            _, imp_refs = validate_dag_reachability_and_closed(nodes, roots, i)
        except WireError as we:
            raise WireError("IMPORT", 404, i, we.node_idx, we.detail) from we

        for j in imp_refs:
            if (imports_out[j].caps & ~icaps) != 0 or (imports_out[j].axiom_mask & ~iax) != 0:
                raise WireError("IMPORT", 405, i, j, "import monotonicity violated")
        min_rank = compute_item_rank(imp_refs, imports_out, phase="IMPORT", err_code=406, owner_idx=i)
        if max_rank < min_rank:
            raise WireError("IMPORT", 406, i, 0, f"max_rank {max_rank} < min_rank {min_rank}")

        chashes = compute_dag_canon_hashes(nodes, import_cids, word_slices)
        if kind == KIND_THM:
            recomp = compute_claim_cid(icaps, iax, ua, chashes[troot])
        else:
            assert broot is not None
            recomp = compute_def_cid(icaps, iax, ua, chashes[troot], chashes[broot])
        if recomp != cid:
            raise WireError("IMPORT", 407, i, 0, "ImportSig CID mismatch")

        imports_out.append(
            ImportSigSpec(cid, icaps, iax, max_rank, ua, kf, tuple(nodes), troot, broot)
        )
        import_cids.append(cid)
        import_arities.append(ua)

    if exp_ast_off != len(imp_ast_arena):
        raise WireError("IMPORT", 403, import_sig_count, 0, "ImportAstArena trailing bytes")

    # Stage 5: DAG (5xx) across ALL items
    items_out: List[ItemSpec] = []
    for k, (kf, ua, mcaps, maxiom, doff, dlen, ncnt, troot, broot) in enumerate(raw_items):
        sl = dag_arena[doff : doff + dlen]
        cur = 0
        nodes = []
        for ni in range(ncnt):
            nd, cur = decode_dag_node(
                sl, cur, ua, k, ni, import_sig_count, import_arities, import_sig_count, len(word_slices)
            )
            nodes.append(nd)
        if cur != len(sl):
            raise WireError("DAG", 502, k, ncnt - 1, "trailing bytes in item DAG frame")
        _, imp_refs = validate_dag_reachability_and_closed(nodes, (troot, broot), k)
        for j in imp_refs:
            if (imports_out[j].caps & ~mcaps) != 0 or (imports_out[j].axiom_mask & ~maxiom) != 0:
                raise WireError("DAG", 515, k, j, "item import monotonicity violated")
        _ = compute_item_rank(imp_refs, imports_out, phase="DAG", err_code=515, owner_idx=k)
        items_out.append(ItemSpec(kf, ua, mcaps, maxiom, tuple(nodes), troot, broot))

    return DecodedSlab(
        proto=proto,
        flags=flags,
        slab_caps=slab_caps,
        zone_a_len=zone_a_len,
        content_merkle_root=merkle,
        word_slices=word_slices,
        imports=tuple(imports_out),
        items=tuple(items_out),
        zone_b_raw=zone_b_raw,
    )


def verify_blake3_vectors_file(vec_path: Path) -> int:
    """Verify all official BLAKE3-256 vectors + SLIR3 domain vectors from units/blake3_vectors.json."""
    data = json.loads(vec_path.read_text(encoding="utf-8"))
    key_b = str(data["key"]).encode("utf-8")
    ctx_s = str(data["context_string"])
    checked = 0
    for c in data["cases"]:
        ilen = int(c["input_len"])
        inp = bytes(i % 251 for i in range(ilen))
        assert blake3_hash(inp).hex() == c["hash"], f"hash mismatch at len={ilen}"
        assert blake3_keyed_hash(key_b, inp).hex() == c["keyed_hash"], f"keyed mismatch at len={ilen}"
        assert blake3_derive_key(ctx_s, inp).hex() == c["derive_key"], f"derive mismatch at len={ilen}"
        checked += 3
    for m in data["slir3_domain_vectors"]:
        ctx = m["context"]
        assert blake3_derive_key(ctx, b"").hex() == m["empty"], f"{ctx} empty mismatch"
        assert blake3_derive_key(ctx, bytes(i % 251 for i in range(65))).hex() == m["len_65"]
        assert blake3_derive_key(ctx, bytes(i % 251 for i in range(2049))).hex() == m["len_2049"]
        checked += 3
    return checked


def compute_vm_summary(records: Sequence[Tuple[int, int, int, int, Sequence[int], Sequence[int]]]) -> int:
    """Compute `R-VM-SUMMARY` u64 digest over ascending (node_idx, op, pc, status, regs[16], mem).

    Returns 0 when records is empty.
    """
    if not records:
        return 0
    buf = bytearray()
    for node_idx, op, pc, status, regs, mem in records:
        if len(regs) != 16:
            raise ValueError("regs must have length 16")
        buf.extend(node_idx.to_bytes(4, "little"))
        buf.append(op & 0xFF)
        buf.extend((pc & ((1 << 64) - 1)).to_bytes(8, "little"))
        buf.extend((status & ((1 << 64) - 1)).to_bytes(8, "little"))
        for r in regs:
            buf.extend((r & ((1 << 64) - 1)).to_bytes(8, "little"))
        buf.extend(len(mem).to_bytes(8, "little"))
        mem_bytes = b"".join((w & ((1 << 64) - 1)).to_bytes(8, "little") for w in mem)
        buf.extend(blake3_derive_key(CTX_NODE, mem_bytes))
    digest = blake3_derive_key(CTX_STEP, bytes(buf))
    return int.from_bytes(digest[:8], "little")


def _run_self_test() -> None:
    vec_file = Path(__file__).resolve().parent.joinpath("blake3_vectors.json")
    n_vec = verify_blake3_vectors_file(vec_file)

    # ULEB128 minimal / overlong / overflow checks
    for v in (0, 1, 127, 128, 16383, 16384, 0xFFFFFFFF):
        enc = encode_uleb32(v)
        dec, nxt = decode_uleb32(enc, 0)
        assert dec == v and nxt == len(enc)
    for bad_bytes, exp_code in ((b"\x80\x00", 503), (b"\x80\x80\x80\x80\x10", 504), (b"\x80", 501)):
        try:
            decode_uleb32(bad_bytes, 0)
            raise AssertionError(f"Expected WireError {exp_code}")
        except WireError as we:
            assert we.code_id == exp_code

    # Canonical Level NF + absorption + subst + pre-op < 65535
    l1 = Level.normalize(2, ((0, 1), (0, 3)))
    assert l1 == Level(0, ((0, 3),))  # c_eff=2 absorbed by max_off=3
    l2 = Level.normalize(4, ((0, 1),))
    assert l2 == Level(4, ((0, 1),))  # c_eff=4 > max_off=1 kept
    assert l2.succ() == Level(5, ((0, 2),))
    assert l1.subst((Level.const(10),)) == Level(13, ())
    ew = l2.encode_wire(1)
    dl2, _ = Level.decode_wire(ew, 0, 1)
    assert dl2 == l2

    # Roundtrip Zone A + Zone B + ImportSig + WordSliceArena + inline-vs-DAG canon_hash parity
    # Import 0: DEF id_bool : Bool -> Bool := lam b. b
    imp_nodes = (
        DagNode(OP_PI, (TermRef.inline_prim(4), TermRef.inline_prim(4))),
        DagNode(OP_LAM, (TermRef.inline_prim(4), TermRef.inline_var(0))),
    )
    imp_hashes = compute_dag_canon_hashes(imp_nodes, (), ())
    # Verify inline Bool & inline Var(0) match explicit DAG OP_BOOL & OP_VAR(0)
    explicit_nodes = (
        DagNode(OP_BOOL),
        DagNode(OP_VAR, payload=0),
        DagNode(OP_PI, (TermRef.local(0), TermRef.local(0))),
        DagNode(OP_LAM, (TermRef.local(0), TermRef.local(1))),
    )
    exp_hashes = compute_dag_canon_hashes(explicit_nodes, (), ())
    assert imp_hashes[0] == exp_hashes[2]
    assert imp_hashes[1] == exp_hashes[3]

    imp_cid = compute_def_cid(0, 0, 0, imp_hashes[0], imp_hashes[1])
    imp0 = ImportSigSpec(
        cid=imp_cid,
        caps=0,
        axiom_mask=0,
        max_rank=0,
        univ_arity=0,
        kind_flags=KIND_DEF | KIND_FLAG_PRELUDE_TIER0,
        nodes=imp_nodes,
        type_root=0,
        body_root=1,
    )

    # Item 0: THM : Bool := id_bool true
    m0_nodes = (
        DagNode(OP_BOOL),
        DagNode(OP_APP, (TermRef.imp(0), TermRef.inline_prim(6))),
    )
    m0 = ItemSpec(KIND_THM, 0, 0, 0, m0_nodes, 0, 1)
    ws = (0x1122334455667788, 0xCAFEBABE00000001)

    zone_a, merkle = encode_zone_a((m0,), (imp0,), ws, include_empty_cut_tlvs=True)
    assert len(zone_a) == 4096
    zone_b = encode_zone_b(merkle, ((TLV_ADV_NAMES_V1, b"item0\x00"),))
    slab_bytes = zone_a + zone_b

    dec = decode_slab(slab_bytes)
    assert dec.content_merkle_root == merkle
    assert dec.zone_a_len == 4096
    assert dec.word_slices == ws
    assert len(dec.imports) == 1 and dec.imports[0].cid == imp_cid
    assert len(dec.items) == 1 and dec.items[0].nodes == m0_nodes
    assert dec.zone_b_raw == zone_b

    # Verify R_0 & R_1 transcript chaining
    nonce = bytes.fromhex("00112233445566778899aabbccddeeff")
    r0 = compute_r0(nonce, PROTO_V3_1, 0, merkle)
    m0_hashes = compute_dag_canon_hashes(m0_nodes, (imp_cid,), ws)
    claim_cid = compute_claim_cid(0, 0, 0, m0_hashes[0])
    r1 = compute_r_next(r0, 0, KIND_THM, claim_cid, 0, 0, 0, len(m0_nodes), 0)
    assert len(r0) == 32 and len(r1) == 32 and r0 != r1

    # Negative check 1: corrupt a Zone-A tail padding byte -> ERR TLV 306
    bad_pad = bytearray(zone_a)
    bad_pad[-1] = 0x01
    try:
        decode_slab(bytes(bad_pad))
        raise AssertionError("Expected ERR TLV 306")
    except WireError as we:
        assert we.phase == "TLV" and we.code_id == 306

    # Negative check 2: Stage-3 302..305 precedence BEFORE 306 (gap + TLV[1] bad flags -> TLV 302!)
    bad_prec = bytearray(zone_a)
    dir_end_check = 64 + 16 * int.from_bytes(zone_a[32:34], "little")
    bad_prec[dir_end_check] = 0xFF  # nonzero gap byte right after TLV directory
    bad_prec[64 + 16 + 2 : 64 + 16 + 4] = (0x0002).to_bytes(2, "little")  # TLV[1] bad flags
    try:
        decode_slab(bytes(bad_prec))
        raise AssertionError("Expected ERR TLV 302 before 306")
    except WireError as we:
        assert we.phase == "TLV" and we.code_id == 302 and we.item_idx == 1

    # Negative check 3: Stage-4 ImportSig u32 rank overflow -> ERR IMPORT 406 (NOT DAG 515!)
    thm_max_nodes = (DagNode(OP_BOOL),)
    thm_max_h = compute_dag_canon_hashes(thm_max_nodes, (), ())
    thm_max_cid = compute_claim_cid(0, 0, 0, thm_max_h[0])
    imp_max = ImportSigSpec(thm_max_cid, 0, 0, 0xFFFFFFFF, 0, KIND_THM, thm_max_nodes, 0, None)
    imp_ref_nodes = (DagNode(OP_IDF, (TermRef.inline_prim(4), TermRef.imp(0), TermRef.imp(0))),)
    imp_ref_h = compute_dag_canon_hashes(imp_ref_nodes, (thm_max_cid,), ())
    imp_ref_cid = compute_claim_cid(0, 0, 0, imp_ref_h[0])
    imp_ref = ImportSigSpec(imp_ref_cid, 0, 0, 0xFFFFFFFF, 0, KIND_THM, imp_ref_nodes, 0, None)
    dummy_item = ItemSpec(KIND_THM, 0, 0, 0, (DagNode(OP_BOOL), DagNode(OP_TRUE)), 0, 1)
    za_imp_ovf, _ = encode_zone_a((dummy_item,), (imp_max, imp_ref))
    try:
        decode_slab(za_imp_ovf)
        raise AssertionError("Expected ERR IMPORT 406 on ImportSig u32 rank overflow")
    except WireError as we:
        assert we.phase == "IMPORT" and we.code_id == 406 and we.item_idx == 1 and we.node_idx == 0

    # Negative check 4: Stage-5 Item u32 rank overflow -> ERR DAG 515
    item_ovf = ItemSpec(
        KIND_THM, 0, 0, 0,
        (
            DagNode(OP_IDF, (TermRef.inline_prim(4), TermRef.imp(0), TermRef.imp(0))),
            DagNode(OP_REFL_F, (TermRef.inline_prim(4), TermRef.imp(0))),
        ),
        0, 1,
    )
    za_item_ovf, _ = encode_zone_a((item_ovf,), (imp_max,))
    try:
        decode_slab(za_item_ovf)
        raise AssertionError("Expected ERR DAG 515 on Item u32 rank overflow")
    except WireError as we:
        assert we.phase == "DAG" and we.code_id == 515 and we.item_idx == 0

    # Negative check 5: Stage-3 sum(item.node_count) > 2^24 -> ERR TLV 311 (0, 0)
    # Construct a valid 1-item slab then patch ItemEntry[0].node_count = MAX_SLAB_NODES + 1
    za_311 = bytearray(zone_a)
    tlv_cnt_z = int.from_bytes(za_311[32:34], "little")
    item_tbl_off = 0
    imp_ast_off = 0
    for ti in range(tlv_cnt_z):
        d = 64 + 16 * ti
        tg = int.from_bytes(za_311[d : d + 2], "little")
        of = int.from_bytes(za_311[d + 4 : d + 8], "little")
        if tg == TLV_CRIT_ITEM_TABLE:
            item_tbl_off = of
        elif tg == TLV_CRIT_IMPORT_AST_ARENA:
            imp_ast_off = of
    za_311[item_tbl_off + 32 : item_tbl_off + 36] = (MAX_SLAB_NODES + 1).to_bytes(4, "little")
    try:
        decode_slab(bytes(za_311))
        raise AssertionError("Expected ERR TLV 311 on sum(item.node_count) > 2^24")
    except WireError as we:
        assert we.phase == "TLV" and we.code_id == 311 and we.item_idx == 0 and we.node_idx == 0

    # Negative check 6: Stage-4 combined sum(item) + sum(imp) > 2^24 -> ERR IMPORT 404 (0, 0)
    za_404 = bytearray(zone_a)
    za_404[item_tbl_off + 32 : item_tbl_off + 36] = (MAX_SLAB_NODES - 1).to_bytes(4, "little")
    za_404[imp_ast_off : imp_ast_off + 4] = (2).to_bytes(4, "little")
    try:
        decode_slab(bytes(za_404))
        raise AssertionError("Expected ERR IMPORT 404 on combined node limit > 2^24")
    except WireError as we:
        assert we.phase == "IMPORT" and we.code_id == 404 and we.item_idx == 0 and we.node_idx == 0

    print(
        f"slir_v3 self-test PASS: {n_vec} BLAKE3 assertions, {len(OP_SPECS)} locked opcodes, "
        f"ULEB128/LevelNF/ZoneA+B/ImportSig/canon_hash/R_N/error-precedence roundtrip PASS."
    )


if __name__ == "__main__":
    if "--self-test" in sys.argv:
        _run_self_test()
    else:
        print("Usage: python units/slir_v3.py --self-test")
