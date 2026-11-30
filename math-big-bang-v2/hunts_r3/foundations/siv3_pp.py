"""Standalone Binary `.slab` Statement Pretty-Printer & Two-Bucket Axiom Auditor (`siv3_pp.py`).

Clean-sheet Round-3 Track 1 Foundational Audit Tool (100% independent of `units/` generators).
Produces byte-exact text and strict zero-float JSON output identical to `siv3_pp.c` (`siv3_pp.exe`).
Supports both Module A (`caps=0`) and Module B Cubical (`caps=1`), Zone-A and optional Zone-B.
"""

from __future__ import annotations

import json
import struct
import sys
from pathlib import Path
from typing import Dict, List, Optional, Tuple

MAX_ZONE_A_LEN = 33554432
MIN_ZONE_A_LEN = 4096
MAX_ITEM_COUNT = 1048576
MAX_TLV_COUNT = 64
MAX_IMPORT_SIGS = 65536
MAX_UNIV_ARITY = 64
MAX_SLICE_WORDS = 2097152
MAX_DB_IDX = 65536
MAX_ICTX_LEN = 32
MAX_SYS_BRANCHES = 16
DEFAULT_MAX_EXPR_CHARS = 4096

# Module A opcodes (0x01..0x70)
OP_VAR = 0x01
OP_CONST = 0x02
OP_SORT = 0x03
OP_PI = 0x04
OP_LAM = 0x05
OP_APP = 0x06
OP_SIGMA = 0x07
OP_PAIR = 0x08
OP_FST = 0x09
OP_SND = 0x0A
OP_LIFT = 0x0B
OP_LIFT_INTRO = 0x0C
OP_LIFT_LOWER = 0x0D
OP_EMPTY = 0x11
OP_EMPTY_REC = 0x12
OP_UNIT = 0x13
OP_TT = 0x14
OP_BOOL = 0x15
OP_FALSE = 0x16
OP_TRUE = 0x17
OP_BOOL_REC = 0x18
OP_NAT = 0x19
OP_ZERO = 0x1A
OP_SUCC = 0x1B
OP_NAT_REC = 0x1C
OP_IW = 0x20
OP_SUP = 0x21
OP_IW_REC = 0x22
OP_IDF = 0x28
OP_REFL_F = 0x29
OP_J_F = 0x2A
OP_EQS = 0x2B
OP_REFL_S = 0x2C
OP_J_S = 0x2D
OP_K_S = 0x2E
OP_WORD64 = 0x30
OP_W64_LIT = 0x31
OP_WORD_SLICE = 0x32
OP_WORD_SLICE_LIT = 0x33
OP_VM_STATE = 0x34
OP_MK_VM_STATE = 0x35
OP_VM_PC = 0x36
OP_VM_STATUS = 0x37
OP_VM_REG = 0x38
OP_VM_MEM = 0x39
OP_W64_ADD_LO = 0x3A
OP_W64_ADD_COUT = 0x3B
OP_W64_SUB_LO = 0x3C
OP_W64_SUB_BOUT = 0x3D
OP_W64_MUL_LO = 0x3E
OP_W64_MUL_HI = 0x3F
OP_W64_CLMUL_LO = 0x40
OP_W64_CLMUL_HI = 0x41
OP_W64_CLZ = 0x42
OP_W64_SHL = 0x43
OP_W64_SHR = 0x44
OP_W64_AND = 0x45
OP_W64_OR = 0x46
OP_W64_XOR = 0x47
OP_W64_CMOV = 0x48
OP_W64_EQ = 0x49
OP_W64_LT = 0x4A
OP_W64_BIT = 0x4B
OP_W64_BIN_REC = 0x4C
OP_SLICE_LEN = 0x4D
OP_SLICE_GET = 0x4E
OP_SLICE_SET = 0x4F
OP_SLICE_ZERO = 0x50
OP_SILVM_STEP = 0x51
OP_SILVM_EXEC = 0x52
OP_AX_FIRST = 0x53
OP_AX_LAST = 0x70

# Module B opcodes (0x80..0xAD)
OP_I0 = 0x80
OP_I1 = 0x81
OP_IVAR = 0x82
OP_IMIN = 0x83
OP_IMAX = 0x84
OP_IREV = 0x85
OP_F0 = 0x86
OP_F1 = 0x87
OP_FEQ0 = 0x88
OP_FEQ1 = 0x89
OP_FAND = 0x8A
OP_FOR = 0x8B
OP_SYS = 0x8C
OP_PATH = 0x8D
OP_PLAM = 0x8E
OP_PAPP = 0x8F
OP_TRANSP = 0x90
OP_HCOMP = 0x91
OP_GLUE = 0x92
OP_GLUE_INTRO = 0x93
OP_UNGLUE = 0x94
OP_IDF_BOX = 0x95
OP_IDF_UNBOX = 0x96
OP_PUSHOUT = 0x98
OP_PO_INL = 0x99
OP_PO_INR = 0x9A
OP_PO_PUSH = 0x9B
OP_PO_REC = 0x9C
OP_SETQUOT = 0xA0
OP_QMK = 0xA1
OP_QEQ = 0xA2
OP_QTRUNC = 0xA3
OP_SETQUOT_REC = 0xA4
OP_PROPTRUNC = 0xA5
OP_TMK = 0xA6
OP_TSQUASH = 0xA7
OP_PROPTRUNC_REC = 0xA8
OP_IM = 0xA9
OP_IM_HEAD = 0xAA
OP_IM_TAIL = 0xAB
OP_IM_COREC = 0xAC
OP_IM_BISIM = 0xAD

OP_ARITY_A = (
    255, 0, 0, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 1, 255, 255, 255, 0, 2, 0, 0, 0, 0,
    0, 4, 0, 0, 1, 4, 255, 255, 255, 8, 4, 3, 255, 255, 255, 255, 255, 3, 2, 6, 3, 2, 6,
    5, 255, 0, 0, 0, 0, 0, 19, 1, 1, 1, 1, 3, 3, 3, 3, 2, 2, 2, 2, 1, 2, 2,
    2, 2, 2, 3, 2, 2, 2, 4, 1, 2, 3, 1, 3, 4, 5, 5, 5, 1, 3, 3, 4, 5, 3,
    4, 1, 2, 3, 3, 3, 3, 3, 3, 1, 3, 2, 1, 3, 3, 3, 3, 2, 2, 2, 2,
)

OP_ARITY_B = (
    0, 0, 0, 2, 2, 1, 0, 0, 1, 1, 2, 2, 254,
    3, 2, 2, 3, 4, 4, 6, 1, 5, 1,
    255, 5, 2, 2, 3, 5,
    255, 255, 255,
    2, 2, 5, 7, 5,
    1, 2, 4, 4,
    5, 1, 1, 5, 7,
)

PRIM_OP = (
    0, OP_EMPTY, OP_UNIT, OP_TT, OP_BOOL, OP_FALSE, OP_TRUE,
    OP_NAT, OP_ZERO, OP_WORD64, OP_WORD_SLICE, OP_VM_STATE,
)

PRIM_NAMES = {
    OP_EMPTY: "Empty",
    OP_UNIT: "Unit",
    OP_TT: "tt",
    OP_BOOL: "Bool",
    OP_FALSE: "false",
    OP_TRUE: "true",
    OP_NAT: "Nat",
    OP_ZERO: "0",
    OP_WORD64: "Word64",
    OP_WORD_SLICE: "WordSlice",
    OP_VM_STATE: "VMState",
}

SILICON_AXIOM_NAMES = (
    "OP_SILVM_EXEC",
    "OP_AX_W64_BIN_REC_STEP_F",
    "OP_AX_W64_BIN_REC_STEP_S",
    "OP_AX_SILVM_EXEC_STEP",
    "OP_AX_VM_STATE_ETA",
    "OP_AX_W64_EXT",
    "OP_AX_SLICE_LEN_SET",
    "OP_AX_SLICE_GET_SET_EQ",
    "OP_AX_SLICE_GET_SET_NE",
    "OP_AX_SLICE_GET_OOB",
    "OP_AX_SLICE_SET_OOB",
    "OP_AX_SLICE_LEN_ZERO",
    "OP_AX_SLICE_GET_ZERO",
    "OP_AX_W64_AND_BIT",
    "OP_AX_W64_OR_BIT",
    "OP_AX_W64_XOR_BIT",
    "OP_AX_W64_SHL_BIT",
    "OP_AX_W64_SHR_BIT",
    "OP_AX_W64_CMOV_SPEC",
    "OP_AX_W64_EQ_REFL",
    "OP_AX_W64_EQ_SOUND",
    "OP_AX_W64_LT_SPEC",
    "OP_AX_W64_CLZ_SPEC",
    "OP_AX_W64_ADD_LO_SPEC",
    "OP_AX_W64_ADD_COUT_SPEC",
    "OP_AX_W64_SUB_LO_SPEC",
    "OP_AX_W64_SUB_BOUT_SPEC",
    "OP_AX_W64_MUL_LO_SPEC",
    "OP_AX_W64_MUL_HI_SPEC",
    "OP_AX_W64_CLMUL_LO_SPEC",
    "OP_AX_W64_CLMUL_HI_SPEC",
)

NAMED_OPS = {
    OP_FST: "fst",
    OP_SND: "snd",
    OP_LIFT_LOWER: "lower",
    OP_EMPTY_REC: "Empty.rec",
    OP_BOOL_REC: "Bool.rec",
    OP_SUCC: "succ",
    OP_NAT_REC: "Nat.rec",
    OP_SUP: "sup",
    OP_IW_REC: "IW.rec",
    OP_IDF: "IdF",
    OP_REFL_F: "reflF",
    OP_J_F: "J_f",
    OP_EQS: "EqS",
    OP_REFL_S: "reflS",
    OP_J_S: "J_s",
    OP_K_S: "K_s",
    OP_MK_VM_STATE: "mk_vm_state",
    OP_VM_PC: "vm_pc",
    OP_VM_STATUS: "vm_status",
    OP_VM_MEM: "vm_mem",
    OP_W64_ADD_LO: "w64_add_lo",
    OP_W64_ADD_COUT: "w64_add_cout",
    OP_W64_SUB_LO: "w64_sub_lo",
    OP_W64_SUB_BOUT: "w64_sub_bout",
    OP_W64_MUL_LO: "w64_mul_lo",
    OP_W64_MUL_HI: "w64_mul_hi",
    OP_W64_CLMUL_LO: "w64_clmul_lo",
    OP_W64_CLMUL_HI: "w64_clmul_hi",
    OP_W64_CLZ: "w64_clz",
    OP_W64_SHL: "w64_shl",
    OP_W64_SHR: "w64_shr",
    OP_W64_AND: "w64_and",
    OP_W64_OR: "w64_or",
    OP_W64_XOR: "w64_xor",
    OP_W64_CMOV: "w64_cmov",
    OP_W64_EQ: "w64_eq",
    OP_W64_LT: "w64_lt",
    OP_W64_BIT: "w64_bit",
    OP_W64_BIN_REC: "w64_bin_rec",
    OP_SLICE_LEN: "slice_len",
    OP_SLICE_GET: "slice_get",
    OP_SLICE_SET: "slice_set",
    OP_SLICE_ZERO: "slice_zero",
    OP_SILVM_STEP: "SilVM.step",
    OP_SILVM_EXEC: "SilVM.exec",
    OP_GLUE: "Glue",
    OP_GLUE_INTRO: "glue",
    OP_UNGLUE: "unglue",
    OP_IDF_BOX: "IdF.box",
    OP_IDF_UNBOX: "IdF.unbox",
    OP_PUSHOUT: "Pushout",
    OP_PO_INL: "po.inl",
    OP_PO_INR: "po.inr",
    OP_PO_PUSH: "po.push",
    OP_PO_REC: "po.rec",
    OP_SETQUOT: "SetQuot",
    OP_QMK: "qmk",
    OP_QEQ: "qeq",
    OP_QTRUNC: "qtrunc",
    OP_SETQUOT_REC: "SetQuot.rec",
    OP_PROPTRUNC: "PropTrunc",
    OP_TMK: "tmk",
    OP_TSQUASH: "tsquash",
    OP_PROPTRUNC_REC: "PropTrunc.rec",
    OP_IM: "IM",
    OP_IM_HEAD: "IM.head",
    OP_IM_TAIL: "IM.tail",
    OP_IM_COREC: "IM.corec",
    OP_IM_BISIM: "IM.bisim",
}


# ---------------------------------------------------------------------------
# Pure-Integer BLAKE3-256 (standalone, zero external dependencies)
# ---------------------------------------------------------------------------

_B3_IV = (
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
    0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
)
_B3_PERM = (2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8)
_B3_G = (
    (0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15),
    (0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14),
)
_M32 = 0xFFFFFFFF


def _rotr32(x: int, n: int) -> int:
    return ((x >> n) | ((x << (32 - n)) & _M32)) & _M32


def _b3_compress(cv: List[int], blk: bytes, blen: int, ctr: int, flags: int) -> List[int]:
    m = list(struct.unpack("<16I", blk))
    s = [
        cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7],
        _B3_IV[0], _B3_IV[1], _B3_IV[2], _B3_IV[3],
        ctr & _M32, (ctr >> 32) & _M32, blen & _M32, flags & _M32,
    ]
    for r in range(7):
        for i in range(8):
            a, b, c, d = _B3_G[i]
            s[a] = (s[a] + s[b] + m[i * 2]) & _M32
            s[d] = _rotr32(s[d] ^ s[a], 16)
            s[c] = (s[c] + s[d]) & _M32
            s[b] = _rotr32(s[b] ^ s[c], 12)
            s[a] = (s[a] + s[b] + m[i * 2 + 1]) & _M32
            s[d] = _rotr32(s[d] ^ s[a], 8)
            s[c] = (s[c] + s[d]) & _M32
            s[b] = _rotr32(s[b] ^ s[c], 7)
        if r < 6:
            m = [m[_B3_PERM[j]] for j in range(16)]
    for i in range(8):
        s[i] ^= s[i + 8]
        s[i + 8] ^= cv[i]
    return s


def _b3_run(kw: List[int], flags: int, data: bytes) -> bytes:
    cv = list(kw)
    stack: List[List[int]] = []
    ctr = 0
    buf = bytearray()
    nblk = 0
    mv = memoryview(data)
    pos = 0
    n = len(data)
    while pos < n:
        if nblk * 64 + len(buf) == 1024:
            fl = flags | 2 | (1 if nblk == 0 else 0)
            out = _b3_compress(cv, bytes(buf), 64, ctr, fl)
            c = out[:8]
            t = ctr + 1
            while (t & 1) == 0 and stack:
                left = stack.pop()
                pb = struct.pack("<16I", *(left + c))
                c = _b3_compress(kw, pb, 64, 0, flags | 4)[:8]
                t >>= 1
            stack.append(c)
            cv = list(kw)
            ctr += 1
            buf.clear()
            nblk = 0
        if len(buf) == 64:
            fl = flags | (1 if nblk == 0 else 0)
            cv = _b3_compress(cv, bytes(buf), 64, ctr, fl)[:8]
            buf.clear()
            nblk += 1
        take = min(n - pos, 64 - len(buf))
        buf.extend(mv[pos : pos + take])
        pos += take

    icv = list(cv)
    bl = len(buf)
    blk = bytes(buf) + bytes(64 - bl)
    fl = flags | 2 | (1 if nblk == 0 else 0)
    c_ctr = ctr
    while stack:
        o = _b3_compress(icv, blk, bl, c_ctr, fl)[:8]
        left = stack.pop()
        blk = struct.pack("<16I", *(left + o))
        icv = list(kw)
        bl = 64
        c_ctr = 0
        fl = flags | 4
    out = _b3_compress(icv, blk, bl, c_ctr, fl | 8)[:8]
    return struct.pack("<8I", *out)


def b3_hash(data: bytes) -> bytes:
    return _b3_run(list(_B3_IV), 0, data)


def b3_derive(ctx: bytes, data: bytes) -> bytes:
    ck = _b3_run(list(_B3_IV), 32, ctx)
    kw = list(struct.unpack("<8I", ck))
    return _b3_run(kw, 64, data)


def b3_keyed(key: bytes, data: bytes) -> bytes:
    kw = list(struct.unpack("<8I", key))
    return _b3_run(kw, 16, data)


# ---------------------------------------------------------------------------
# Binary `.slab` Parser
# ---------------------------------------------------------------------------


def _op_arity(op: int) -> int:
    if op <= 0x70:
        return OP_ARITY_A[op]
    if 0x80 <= op <= 0xAD:
        return OP_ARITY_B[op - 0x80]
    return 255


def _dec_uleb(buf: bytes, pos: int, end: int) -> Tuple[int, int]:
    v = 0
    for i in range(5):
        if pos >= end:
            raise ValueError("truncated uleb128")
        c = buf[pos]
        pos += 1
        if i == 4 and (c & 0xF0):
            raise ValueError("uleb128 overflow")
        v |= (c & 0x7F) << (i * 7)
        if not (c & 0x80):
            if i > 0 and c == 0:
                raise ValueError("non-canonical uleb128")
            return v, pos
    raise ValueError("uleb128 too long")


class Level:
    __slots__ = ("c_eff", "terms")

    def __init__(self, c_eff: int, terms: List[Tuple[int, int]]) -> None:
        self.c_eff = c_eff
        self.terms = terms


class DagNode:
    __slots__ = ("op", "aux", "aux_a", "aux_b", "lit_u64", "children")

    def __init__(
        self,
        op: int,
        aux: int = 0,
        aux_a: int = 0,
        aux_b: int = 0,
        lit_u64: int = 0,
        children: Optional[List[int]] = None,
    ) -> None:
        self.op = op
        self.aux = aux
        self.aux_a = aux_a
        self.aux_b = aux_b
        self.lit_u64 = lit_u64
        self.children = children if children is not None else []


class DagFrame:
    __slots__ = (
        "kind", "has_body", "univ_arity", "kind_flags", "rank",
        "caps", "axiom_mask", "cid", "node_count", "type_root", "body_root",
        "nodes",
    )

    def __init__(self) -> None:
        self.kind = 0
        self.has_body = False
        self.univ_arity = 0
        self.kind_flags = 0
        self.rank = 0
        self.caps = 0
        self.axiom_mask = 0
        self.cid = b""
        self.node_count = 0
        self.type_root = 0
        self.body_root = 0
        self.nodes: List[DagNode] = []


class Slab:
    def __init__(self) -> None:
        self.raw = b""
        self.file_len = 0
        self.zone_a_len = 0
        self.proto = 0
        self.flags = 0
        self.slab_caps = 0
        self.item_count = 0
        self.import_count = 0
        self.tlv_count = 0
        self.arena_word_count = 0
        self.merkle_root = b""
        self.k_node = b""
        self.word_slice_bytes = b""
        self.levels: List[Level] = []
        self.imports: List[DagFrame] = []
        self.items: List[DagFrame] = []
        self.has_zone_b = False
        self.zone_b_len = 0
        self.zone_b_merkle_ok = False
        self.zone_b_tlvs: List[Tuple[int, int, int]] = []


def _dec_level(slab: Slab, buf: bytes, pos: int, end: int, ua: int) -> Tuple[int, int]:
    ce, pos = _dec_uleb(buf, pos, end)
    k, pos = _dec_uleb(buf, pos, end)
    if ce >= 65535 or k > ua or k > MAX_UNIV_ARITY:
        raise ValueError("invalid level")
    terms: List[Tuple[int, int]] = []
    prev_p = 0
    max_o = 0
    for j in range(k):
        p, pos = _dec_uleb(buf, pos, end)
        o, pos = _dec_uleb(buf, pos, end)
        if p >= ua or o >= 65535 or (j > 0 and p <= prev_p):
            raise ValueError("invalid level term")
        prev_p = p
        if o > max_o:
            max_o = o
        terms.append((p, o))
    if k > 0 and ce != 0 and ce <= max_o:
        raise ValueError("non-canonical level c_eff")
    idx = len(slab.levels)
    slab.levels.append(Level(ce, terms))
    return idx, pos


def _dec_frame_nodes(
    slab: Slab,
    buf: bytes,
    pos: int,
    end: int,
    ncnt: int,
    ua: int,
    max_imp: int,
) -> List[DagNode]:
    nodes: List[DagNode] = []
    for i in range(ncnt):
        if pos >= end:
            raise ValueError("truncated DAG node")
        op = buf[pos]
        pos += 1
        ar = _op_arity(op)
        if ar == 255:
            raise ValueError(f"unknown opcode 0x{op:02x}")
        nd = DagNode(op)
        child_cnt = ar

        if op == OP_VAR:
            nd.aux_a, pos = _dec_uleb(buf, pos, end)
            if nd.aux_a >= MAX_DB_IDX:
                raise ValueError("bad db idx")
        elif op == OP_CONST:
            imp_idx, pos = _dec_uleb(buf, pos, end)
            lc, pos = _dec_uleb(buf, pos, end)
            if imp_idx >= max_imp or lc > MAX_UNIV_ARITY:
                raise ValueError("bad OP_CONST")
            lstart = len(slab.levels)
            for _ in range(lc):
                _, pos = _dec_level(slab, buf, pos, end, ua)
            nd.aux_a = imp_idx
            nd.aux_b = lstart
            nd.aux = lc
        elif op == OP_SORT:
            if pos >= end:
                raise ValueError("truncated OP_SORT")
            nd.aux = buf[pos]
            pos += 1
            if nd.aux > 1:
                raise ValueError("bad sort stage")
            nd.aux_a, pos = _dec_level(slab, buf, pos, end, ua)
        elif op in (OP_LIFT, OP_LIFT_INTRO):
            nd.aux_a, pos = _dec_level(slab, buf, pos, end, ua)
            nd.aux_b, pos = _dec_level(slab, buf, pos, end, ua)
        elif op == OP_IW:
            if pos >= end:
                raise ValueError("truncated OP_IW")
            nd.aux = buf[pos]
            pos += 1
            if nd.aux > 1:
                raise ValueError("bad OP_IW stage")
        elif op == OP_W64_LIT:
            if pos + 8 > end:
                raise ValueError("truncated OP_W64_LIT")
            nd.lit_u64 = struct.unpack_from("<Q", buf, pos)[0]
            pos += 8
        elif op == OP_WORD_SLICE_LIT:
            nd.aux_a, pos = _dec_uleb(buf, pos, end)
            nd.aux_b, pos = _dec_uleb(buf, pos, end)
            if nd.aux_b > MAX_SLICE_WORDS or nd.aux_a + nd.aux_b > slab.arena_word_count:
                raise ValueError("OOB OP_WORD_SLICE_LIT")
        elif op == OP_VM_REG:
            if pos >= end:
                raise ValueError("truncated OP_VM_REG")
            nd.aux = buf[pos]
            pos += 1
            if nd.aux >= 16:
                raise ValueError("bad OP_VM_REG idx")
        elif op == OP_IVAR:
            nd.aux_a, pos = _dec_uleb(buf, pos, end)
            if nd.aux_a >= MAX_ICTX_LEN:
                raise ValueError("bad OP_IVAR idx")
        elif op == OP_SYS:
            if pos >= end:
                raise ValueError("truncated OP_SYS")
            bc = buf[pos]
            pos += 1
            if bc > MAX_SYS_BRANCHES:
                raise ValueError("bad OP_SYS branch count")
            nd.aux = bc
            child_cnt = 1 + 2 * bc

        ch: List[int] = []
        for _ in range(child_cnt):
            ref, pos = _dec_uleb(buf, pos, end)
            tag = ref & 3
            val = ref >> 2
            if tag == 0 and val >= i:
                raise ValueError("forward local ref")
            if tag == 1 and val >= max_imp:
                raise ValueError("OOB import ref")
            if tag == 2:
                raise ValueError("invalid tag 2")
            if tag == 3:
                is_prim = 1 <= val <= 11
                is_var = 256 <= val < 256 + MAX_DB_IDX
                if not is_prim and not is_var:
                    raise ValueError("invalid inline ref")
            ch.append(ref)
        nd.children = ch
        nodes.append(nd)
    if pos != end:
        raise ValueError("trailing bytes in DAG slice")
    return nodes


def _enc_level_bytes(slab: Slab, lidx: int) -> bytes:
    lv = slab.levels[lidx]
    out = bytearray(struct.pack("<IH", lv.c_eff, len(lv.terms)))
    for param, off in lv.terms:
        out.extend(struct.pack("<HI", param, off))
    return bytes(out)


def _hash_term_ref(slab: Slab, ref: int, local_hashes: List[bytes]) -> bytes:
    tag = ref & 3
    val = ref >> 2
    if tag == 0:
        return local_hashes[val]
    if tag == 1:
        payload = bytes([OP_CONST]) + slab.imports[val].cid + b"\x00\x00"
        return b3_keyed(slab.k_node, payload)
    if 1 <= val <= 11:
        return b3_keyed(slab.k_node, bytes([PRIM_OP[val]]))
    return b3_keyed(slab.k_node, bytes([OP_VAR]) + struct.pack("<I", val - 256))


def _compute_frame_cid(slab: Slab, fr: DagFrame) -> bytes:
    hs: List[bytes] = []
    for nd in fr.nodes:
        buf = bytearray([nd.op])
        if nd.op in (OP_VAR, OP_IVAR):
            buf.extend(struct.pack("<I", nd.aux_a))
        elif nd.op == OP_CONST:
            buf.extend(slab.imports[nd.aux_a].cid)
            buf.extend(struct.pack("<H", nd.aux))
            for j in range(nd.aux):
                buf.extend(_enc_level_bytes(slab, nd.aux_b + j))
        elif nd.op == OP_SORT:
            buf.append(nd.aux)
            buf.extend(_enc_level_bytes(slab, nd.aux_a))
        elif nd.op in (OP_LIFT, OP_LIFT_INTRO):
            buf.extend(_enc_level_bytes(slab, nd.aux_a))
            buf.extend(_enc_level_bytes(slab, nd.aux_b))
        elif nd.op in (OP_IW, OP_VM_REG, OP_SYS):
            buf.append(nd.aux)
        elif nd.op == OP_W64_LIT:
            buf.extend(struct.pack("<Q", nd.lit_u64))
        elif nd.op == OP_WORD_SLICE_LIT:
            buf.extend(struct.pack("<I", nd.aux_b))
            if nd.aux_b > 0:
                s0 = nd.aux_a * 8
                buf.extend(slab.word_slice_bytes[s0 : s0 + nd.aux_b * 8])
        for c_ref in nd.children:
            buf.extend(_hash_term_ref(slab, c_ref, hs))
        hs.append(b3_keyed(slab.k_node, bytes(buf)))

    if fr.kind == 0:
        pre = struct.pack("<QQH", fr.caps, fr.axiom_mask, fr.univ_arity) + hs[fr.type_root]
        return b3_derive(b"SLIR3:THM", pre)
    pre = (
        struct.pack("<QQH", fr.caps, fr.axiom_mask, fr.univ_arity)
        + hs[fr.type_root]
        + hs[fr.body_root]
    )
    return b3_derive(b"SLIR3:DEF", pre)


def load_slab_bytes(raw: bytes) -> Slab:
    if len(raw) < 64:
        raise ValueError("file too small (< 64 bytes)")
    if raw[:8] != b"SLAB\x03\x01\x00\x00":
        raise ValueError("bad Zone-A magic")
    s = Slab()
    s.raw = raw
    s.file_len = len(raw)
    s.proto, s.flags, s.slab_caps, s.zone_a_len, s.item_count, s.tlv_count = struct.unpack_from(
        "<IIQIIH", raw, 8
    )
    if (
        s.proto != 0x00000301
        or s.zone_a_len < MIN_ZONE_A_LEN
        or s.zone_a_len > MAX_ZONE_A_LEN
        or s.zone_a_len > s.file_len
        or s.item_count == 0
        or s.item_count > MAX_ITEM_COUNT
        or s.tlv_count == 0
        or s.tlv_count > MAX_TLV_COUNT
    ):
        raise ValueError("invalid Zone-A header fields")

    s.merkle_root = b3_derive(b"SLIR3:SLAB", raw[: s.zone_a_len])
    s.k_node = b3_derive(b"SLIR3:NODE", b"")

    tlvs: Dict[int, Tuple[int, int]] = {}
    if 64 + 16 * s.tlv_count > s.zone_a_len:
        raise ValueError("TLV directory OOB")
    for i in range(s.tlv_count):
        tag, _, off, length, _ = struct.unpack_from("<HHIII", raw, 64 + 16 * i)
        if tag < 1 or tag > 7 or off + length > s.zone_a_len:
            raise ValueError("invalid Zone-A TLV tag/bounds")
        tlvs[tag] = (off, length)
    if 6 not in tlvs or 7 not in tlvs:
        raise ValueError("missing ITEM_TABLE or ITEM_DAG_ARENA")

    if 5 in tlvs:
        off5, len5 = tlvs[5]
        if (len5 & 7) != 0:
            raise ValueError("WORD_SLICES not 8-byte aligned")
        s.word_slice_bytes = raw[off5 : off5 + len5]
        s.arena_word_count = len5 // 8

    if 1 in tlvs:
        off1, len1 = tlvs[1]
        if len1 < 8:
            raise ValueError("IMPORT_SIGS too short")
        s.import_count = struct.unpack_from("<I", raw, off1)[0]
        if s.import_count > MAX_IMPORT_SIGS or len1 != 8 + 64 * s.import_count:
            raise ValueError("IMPORT_SIGS length mismatch")
        if s.import_count > 0:
            if 4 not in tlvs:
                raise ValueError("missing IMPORT_AST_ARENA")
            off4, len4 = tlvs[4]
            for i in range(s.import_count):
                eo = off1 + 8 + 64 * i
                im = DagFrame()
                im.cid = raw[eo : eo + 32]
                im.caps, im.axiom_mask, im.rank, im.univ_arity, im.kind_flags, aoff, alen = (
                    struct.unpack_from("<QQIHHII", raw, eo + 32)
                )
                im.kind = im.kind_flags & 3
                im.has_body = im.kind == 1
                if aoff + alen > len4 or alen < 8:
                    raise ValueError(f"import {i} slice OOB")
                sl = raw[off4 + aoff : off4 + aoff + alen]
                im.node_count, im.type_root = struct.unpack_from("<II", sl, 0)
                hdr_sz = 8
                if im.has_body:
                    if alen < 12:
                        raise ValueError(f"import {i} DEF slice truncated")
                    im.body_root = struct.unpack_from("<I", sl, 8)[0]
                    hdr_sz = 12
                im.nodes = _dec_frame_nodes(s, sl, hdr_sz, alen, im.node_count, im.univ_arity, i)
                s.imports.append(im)

    off6, len6 = tlvs[6]
    off7, len7 = tlvs[7]
    if len6 != 64 * s.item_count:
        raise ValueError("ITEM_TABLE length mismatch")
    for k in range(s.item_count):
        eo = off6 + 64 * k
        m = DagFrame()
        kf32, ua, _, caps, axm, doff, dlen, ncnt, tr, br = struct.unpack_from("<IHHQQIIIII", raw, eo)
        m.kind_flags = kf32 & 0xFFFF
        m.kind = m.kind_flags & 3
        m.has_body = True
        m.univ_arity = ua
        m.caps = caps
        m.axiom_mask = axm
        m.node_count = ncnt
        m.type_root = tr
        m.body_root = br
        if doff + dlen > len7:
            raise ValueError(f"item {k} DAG slice OOB")
        sl = raw[off7 + doff : off7 + doff + dlen]
        m.nodes = _dec_frame_nodes(s, sl, 0, dlen, m.node_count, m.univ_arity, s.import_count)
        m.cid = _compute_frame_cid(s, m)
        s.items.append(m)

    if s.file_len >= s.zone_a_len + 64 and raw[s.zone_a_len : s.zone_a_len + 4] == b"SZB3":
        zb = raw[s.zone_a_len :]
        zbl, ztc = struct.unpack_from("<II", zb, 4)
        if zbl >= 64 and zbl <= len(zb) and ztc <= 64 and 64 + 16 * ztc <= zbl:
            s.has_zone_b = True
            s.zone_b_len = zbl
            s.zone_b_merkle_ok = zb[16:48] == s.merkle_root
            for i in range(ztc):
                tag, _, toff, tlen, _ = struct.unpack_from("<HHIII", zb, 64 + 16 * i)
                s.zone_b_tlvs.append((tag, toff, tlen))
    return s


# ---------------------------------------------------------------------------
# Two-Bucket Audit & LEM Parameter Detector (1-to-1 with `siv3_pp.c`)
# ---------------------------------------------------------------------------


LEM_NONE = 0
LEM_HPROP = 1
LEM_TYPE_LEVEL = 2


def _lem_strength_str(strength: int) -> str:
    if strength == LEM_HPROP:
        return "hprop"
    if strength == LEM_TYPE_LEVEL:
        return "type_level"
    return "none"


class AuditStats:
    __slots__ = (
        "op_counts", "effective_axiom_mask", "effective_caps",
        "reachable_imports", "silvm_step_uses", "cubical_op_uses",
        "has_wordslice", "has_w64", "has_silvm", "has_cubical",
        "has_explicit_lem_param", "lem_strength",
    )

    def __init__(self) -> None:
        self.op_counts = [0] * 256
        self.effective_axiom_mask = 0
        self.effective_caps = 0
        self.reachable_imports = 0
        self.silvm_step_uses = 0
        self.cubical_op_uses = 0
        self.has_wordslice = False
        self.has_w64 = False
        self.has_silvm = False
        self.has_cubical = False
        self.has_explicit_lem_param = False
        self.lem_strength = LEM_NONE


def _record_opcode(st: AuditStats, op: int) -> None:
    st.op_counts[op] += 1
    if op in (OP_WORD_SLICE, OP_WORD_SLICE_LIT, OP_SLICE_LEN, OP_SLICE_GET, OP_SLICE_SET, OP_SLICE_ZERO):
        st.has_wordslice = True
    if op in (OP_WORD64, OP_W64_LIT) or (OP_W64_ADD_LO <= op <= OP_W64_BIN_REC):
        st.has_w64 = True
    if (OP_VM_STATE <= op <= OP_VM_MEM) or op in (OP_SILVM_STEP, OP_SILVM_EXEC):
        st.has_silvm = True
    if op == OP_SILVM_STEP:
        st.silvm_step_uses += 1
    if 0x80 <= op <= 0xAD:
        st.has_cubical = True
        st.cubical_op_uses += 1


def _visit_import_audit(slab: Slab, imp_idx: int, vis_imp: List[bool], st: AuditStats) -> None:
    if imp_idx >= slab.import_count or vis_imp[imp_idx]:
        return
    vis_imp[imp_idx] = True
    im = slab.imports[imp_idx]
    st.reachable_imports += 1
    st.effective_axiom_mask |= im.axiom_mask
    st.effective_caps |= im.caps
    _walk_frame_audit(slab, im, im.type_root, im.has_body, im.body_root, vis_imp, st)


def _walk_frame_audit(
    slab: Slab,
    fr: DagFrame,
    r0: int,
    has_r1: bool,
    r1: int,
    vis_imp: List[bool],
    st: AuditStats,
) -> None:
    vis = [False] * fr.node_count
    stk: List[int] = []
    if r0 < fr.node_count:
        vis[r0] = True
        stk.append(r0)
    if has_r1 and r1 < fr.node_count and not vis[r1]:
        vis[r1] = True
        stk.append(r1)
    while stk:
        ni = stk.pop()
        nd = fr.nodes[ni]
        _record_opcode(st, nd.op)
        if nd.op == OP_CONST:
            _visit_import_audit(slab, nd.aux_a, vis_imp, st)
        for ref in nd.children:
            tag = ref & 3
            val = ref >> 2
            if tag == 0:
                if val < fr.node_count and not vis[val]:
                    vis[val] = True
                    stk.append(val)
            elif tag == 1:
                _visit_import_audit(slab, val, vis_imp, st)
            elif tag == 3:
                if 1 <= val <= 11:
                    _record_opcode(st, PRIM_OP[val])


def _resolve_ref_node(
    slab: Slab, fr: DagFrame, ref: int, depth: int = 0
) -> Optional[Tuple[DagFrame, DagNode]]:
    if depth > 16:
        return None
    tag = ref & 3
    val = ref >> 2
    if tag == 0 and val < fr.node_count:
        nd = fr.nodes[val]
        if nd.op == OP_CONST and nd.aux == 0 and nd.aux_a < slab.import_count and slab.imports[nd.aux_a].has_body:
            im = slab.imports[nd.aux_a]
            return _resolve_ref_node(slab, im, (im.body_root << 2) | 0, depth + 1)
        return fr, nd
    if tag == 1 and val < slab.import_count and slab.imports[val].has_body:
        im = slab.imports[val]
        return _resolve_ref_node(slab, im, (im.body_root << 2) | 0, depth + 1)
    return None


def _ref_is_var(fr: DagFrame, ref: int, db: int) -> bool:
    tag = ref & 3
    val = ref >> 2
    if tag == 3 and val == 256 + db:
        return True
    if tag == 0 and val < fr.node_count:
        nd = fr.nodes[val]
        return nd.op == OP_VAR and nd.aux_a == db
    return False


def _ref_is_prim(fr: DagFrame, ref: int, op: int) -> bool:
    tag = ref & 3
    val = ref >> 2
    if tag == 3 and 1 <= val <= 11:
        return PRIM_OP[val] == op
    if tag == 0 and val < fr.node_count:
        return fr.nodes[val].op == op
    return False


def _is_not_of_var(slab: Slab, fr: DagFrame, ref: int, db: int) -> bool:
    res = _resolve_ref_node(slab, fr, ref, 0)
    if res is None:
        return False
    f2, n2 = res
    if n2.op == OP_PI and len(n2.children) == 2:
        return _ref_is_var(f2, n2.children[0], db) and _ref_is_prim(f2, n2.children[1], OP_EMPTY)
    if n2.op == OP_APP and len(n2.children) == 2:
        if not _ref_is_var(f2, n2.children[1], db):
            return False
        res_f = _resolve_ref_node(slab, f2, n2.children[0], 0)
        if res_f is None:
            return False
        ff, nf = res_f
        if nf.op != OP_LAM or len(nf.children) != 2:
            return False
        return _is_not_of_var(slab, ff, nf.children[1], 0)
    return False


def _is_or_sig_body(slab: Slab, fc: DagFrame, nc: DagNode, db_a: int, db_b: int) -> bool:
    if nc.op != OP_SIGMA or len(nc.children) != 2:
        return False
    if not _ref_is_prim(fc, nc.children[0], OP_BOOL):
        return False
    res_b = _resolve_ref_node(slab, fc, nc.children[1], 0)
    if res_b is None:
        return False
    fb, nb = res_b
    if nb.op != OP_BOOL_REC or len(nb.children) != 4:
        return False
    bf, bt, sc = nb.children[1], nb.children[2], nb.children[3]
    if not _ref_is_var(fb, sc, 0):
        return False
    return (_ref_is_var(fb, bf, db_a) and _ref_is_var(fb, bt, db_b)) or (
        _ref_is_var(fb, bf, db_b) and _ref_is_var(fb, bt, db_a)
    )


def _is_isprop_of_var(slab: Slab, fr: DagFrame, ref: int, p_db: int, depth: int = 0) -> bool:
    if depth > 8:
        return False
    res_ip = _resolve_ref_node(slab, fr, ref, 0)
    if res_ip is None:
        return False
    f_ip, n_ip = res_ip
    if n_ip.op == OP_PI and len(n_ip.children) == 2:
        if not _ref_is_var(f_ip, n_ip.children[0], p_db):
            return False
        res_ip2 = _resolve_ref_node(slab, f_ip, n_ip.children[1], 0)
        if res_ip2 is None:
            return False
        f_ip2, n_ip2 = res_ip2
        if n_ip2.op != OP_PI or len(n_ip2.children) != 2:
            return False
        if not _ref_is_var(f_ip2, n_ip2.children[0], p_db + 1):
            return False
        res_eq = _resolve_ref_node(slab, f_ip2, n_ip2.children[1], 0)
        if res_eq is None:
            return False
        f_eq, n_eq = res_eq
        if n_eq.op in (OP_IDF, OP_EQS, OP_PATH) and len(n_eq.children) == 3:
            ty_ref, lhs_ref, rhs_ref = n_eq.children[0], n_eq.children[1], n_eq.children[2]
            if not _ref_is_var(f_eq, ty_ref, p_db + 2):
                return False
            xy = _ref_is_var(f_eq, lhs_ref, 1) and _ref_is_var(f_eq, rhs_ref, 0)
            yx = _ref_is_var(f_eq, lhs_ref, 0) and _ref_is_var(f_eq, rhs_ref, 1)
            return xy or yx
        return False
    if n_ip.op == OP_APP and len(n_ip.children) == 2:
        if not _ref_is_var(f_ip, n_ip.children[1], p_db):
            return False
        res_f = _resolve_ref_node(slab, f_ip, n_ip.children[0], 0)
        if res_f is None:
            return False
        ff, nf = res_f
        if nf.op != OP_LAM or len(nf.children) != 2:
            return False
        return _is_isprop_of_var(slab, ff, nf.children[1], 0, depth + 1)
    return False


def _is_lem_concl_for_var(slab: Slab, fc: DagFrame, nc: DagNode, p_db: int) -> bool:
    if nc.op == OP_SIGMA and len(nc.children) == 2:
        if not _ref_is_prim(fc, nc.children[0], OP_BOOL):
            return False
        res_b = _resolve_ref_node(slab, fc, nc.children[1], 0)
        if res_b is None:
            return False
        fb, nb = res_b
        if nb.op != OP_BOOL_REC or len(nb.children) != 4:
            return False
        bf, bt, sc = nb.children[1], nb.children[2], nb.children[3]
        if not _ref_is_var(fb, sc, 0):
            return False
        return (_ref_is_var(fb, bf, p_db + 1) and _is_not_of_var(slab, fb, bt, p_db + 1)) or (
            _is_not_of_var(slab, fb, bf, p_db + 1) and _ref_is_var(fb, bt, p_db + 1)
        )
    if nc.op == OP_APP and len(nc.children) == 2:
        arg2 = nc.children[1]
        res_ap1 = _resolve_ref_node(slab, fc, nc.children[0], 0)
        if res_ap1 is None:
            return False
        f_ap1, n_ap1 = res_ap1
        if n_ap1.op != OP_APP or len(n_ap1.children) != 2:
            return False
        arg1 = n_ap1.children[1]
        ok_args = (_ref_is_var(f_ap1, arg1, p_db) and _is_not_of_var(slab, fc, arg2, p_db)) or (
            _is_not_of_var(slab, f_ap1, arg1, p_db) and _ref_is_var(fc, arg2, p_db)
        )
        if not ok_args:
            return False
        res_o1 = _resolve_ref_node(slab, f_ap1, n_ap1.children[0], 0)
        if res_o1 is None:
            return False
        fo1, no1 = res_o1
        if no1.op != OP_LAM or len(no1.children) != 2:
            return False
        res_o2 = _resolve_ref_node(slab, fo1, no1.children[1], 0)
        if res_o2 is None:
            return False
        fo2, no2 = res_o2
        if no2.op != OP_LAM or len(no2.children) != 2:
            return False
        res_sig = _resolve_ref_node(slab, fo2, no2.children[1], 0)
        if res_sig is None:
            return False
        fsig, nsig = res_sig
        return _is_or_sig_body(slab, fsig, nsig, 2, 1)
    if nc.op == OP_PI and len(nc.children) == 2:
        if not _ref_is_var(fc, nc.children[1], p_db + 1):
            return False
        res_nn = _resolve_ref_node(slab, fc, nc.children[0], 0)
        if res_nn is None:
            return False
        fnn, nnn = res_nn
        if nnn.op == OP_PI and len(nnn.children) == 2:
            return _is_not_of_var(slab, fnn, nnn.children[0], p_db) and _ref_is_prim(
                fnn, nnn.children[1], OP_EMPTY
            )
    return False


def _classify_lem_param_type(slab: Slab, fr: DagFrame, ref: int) -> int:
    res1 = _resolve_ref_node(slab, fr, ref, 0)
    if res1 is None:
        return LEM_NONE
    f1, n1 = res1
    if n1.op != OP_PI or len(n1.children) != 2:
        return LEM_NONE
    res_d = _resolve_ref_node(slab, f1, n1.children[0], 0)
    if res_d is None:
        return LEM_NONE
    _, nd = res_d
    if nd.op != OP_SORT or nd.aux != 0:
        return LEM_NONE
    res_c = _resolve_ref_node(slab, f1, n1.children[1], 0)
    if res_c is None:
        return LEM_NONE
    fc, nc = res_c
    if _is_lem_concl_for_var(slab, fc, nc, 0):
        return LEM_TYPE_LEVEL
    if nc.op == OP_PI and len(nc.children) == 2:
        if _is_isprop_of_var(slab, fc, nc.children[0], 0, 0):
            res_c2 = _resolve_ref_node(slab, fc, nc.children[1], 0)
            if res_c2 is not None and _is_lem_concl_for_var(slab, res_c2[0], res_c2[1], 1):
                return LEM_HPROP
    if nc.op == OP_PROPTRUNC and len(nc.children) == 1:
        res_pt = _resolve_ref_node(slab, fc, nc.children[0], 0)
        if res_pt is not None and _is_lem_concl_for_var(slab, res_pt[0], res_pt[1], 0):
            return LEM_HPROP
    return LEM_NONE


def _detect_lem_strength(slab: Slab, fr: DagFrame, root_ref: int, depth: int = 0) -> int:
    if depth > 16:
        return LEM_NONE
    res1 = _resolve_ref_node(slab, fr, root_ref, 0)
    if res1 is None:
        return LEM_NONE
    f1, n1 = res1
    if n1.op != OP_PI or len(n1.children) != 2:
        return LEM_NONE
    cur = _classify_lem_param_type(slab, f1, n1.children[0])
    rest = _detect_lem_strength(slab, f1, n1.children[1], depth + 1)
    return cur if cur > rest else rest


def audit_item(slab: Slab, item_idx: int) -> Tuple[AuditStats, AuditStats]:
    m = slab.items[item_idx]
    ts = AuditStats()
    fs = AuditStats()
    ts.effective_axiom_mask = m.axiom_mask
    ts.effective_caps = m.caps
    fs.effective_axiom_mask = m.axiom_mask
    fs.effective_caps = m.caps
    vis_t = [False] * slab.import_count
    vis_f = [False] * slab.import_count
    _walk_frame_audit(slab, m, m.type_root, False, 0, vis_t, ts)
    _walk_frame_audit(slab, m, m.type_root, True, m.body_root, vis_f, fs)
    ts.lem_strength = _detect_lem_strength(slab, m, (m.type_root << 2) | 0, 0)
    ts.has_explicit_lem_param = ts.lem_strength != LEM_NONE
    fs.lem_strength = ts.lem_strength
    fs.has_explicit_lem_param = ts.has_explicit_lem_param
    return ts, fs


# ---------------------------------------------------------------------------
# Deterministic Pretty-Printer (byte-exact with `siv3_pp.c`)
# ---------------------------------------------------------------------------


class _StrBuf:
    __slots__ = ("parts", "length", "limit", "truncated")

    def __init__(self, limit: int) -> None:
        self.parts: List[str] = []
        self.length = 0
        self.limit = limit
        self.truncated = False

    def puts(self, s: str) -> None:
        if self.truncated or not s:
            return
        n = len(s)
        if self.limit > 0 and self.length + n > self.limit:
            take = self.limit - self.length if self.limit > self.length else 0
            if take > 0:
                self.parts.append(s[:take])
                self.length += take
            self.parts.append("...<truncated>")
            self.length += 14
            self.truncated = True
            return
        self.parts.append(s)
        self.length += n

    def get(self) -> str:
        return "".join(self.parts)


def _is_term_bind_slot(op: int, c: int) -> bool:
    return op in (OP_PI, OP_LAM, OP_SIGMA) and c == 1


def _ref_uses_var(fr: DagFrame, ref: int, target_db: int, seen_mask: List[int]) -> bool:
    tag = ref & 3
    val = ref >> 2
    if tag == 3:
        return val >= 256 and (val - 256) == target_db
    if tag != 0 or val >= fr.node_count:
        return False
    if target_db >= 64:
        return True
    bit = 1 << target_db
    if seen_mask[val] & bit:
        return False
    seen_mask[val] |= bit
    nd = fr.nodes[val]
    if nd.op == OP_VAR:
        return nd.aux_a == target_db
    for c, cref in enumerate(nd.children):
        nt = target_db + (1 if _is_term_bind_slot(nd.op, c) else 0)
        if _ref_uses_var(fr, cref, nt, seen_mask):
            return True
    return False


def _frame_uses_var0(fr: DagFrame, ref: int) -> bool:
    seen = [0] * fr.node_count
    return _ref_uses_var(fr, ref, 0, seen)


def _try_nat_numeral(fr: DagFrame, ref: int) -> Optional[int]:
    n = 0
    cur = ref
    while n < 100000:
        tag = cur & 3
        val = cur >> 2
        if tag == 3 and val == 8:
            return n
        if tag != 0 or val >= fr.node_count:
            return None
        nd = fr.nodes[val]
        if nd.op == OP_ZERO:
            return n
        if nd.op == OP_SUCC and len(nd.children) == 1:
            n += 1
            cur = nd.children[0]
            continue
        return None
    return None


def _pp_level(slab: Slab, lidx: int, sb: _StrBuf) -> None:
    lv = slab.levels[lidx]
    k = len(lv.terms)
    if k == 0:
        sb.puts(str(lv.c_eff))
        return
    parts = (1 if lv.c_eff > 0 else 0) + k
    if parts > 1:
        sb.puts("max(")
    emitted = 0
    if lv.c_eff > 0:
        sb.puts(str(lv.c_eff))
        emitted += 1
    for param, off in lv.terms:
        if emitted > 0:
            sb.puts(", ")
        if off == 0:
            sb.puts(f"u{param}")
        else:
            sb.puts(f"(u{param} + {off})")
        emitted += 1
    if parts > 1:
        sb.puts(")")


def _pp_var(db: int, tdepth: int, sb: _StrBuf) -> None:
    if db < tdepth:
        sb.puts(f"x{tdepth - 1 - db}")
    else:
        sb.puts(f"#db{db}")


def _pp_ivar(dim: int, idepth: int, sb: _StrBuf) -> None:
    if dim < idepth:
        sb.puts(f"i{idepth - 1 - dim}")
    else:
        sb.puts(f"#idb{dim}")


def _pp_import_ref(slab: Slab, imp_idx: int, sb: _StrBuf) -> None:
    if imp_idx < slab.import_count:
        prefix = "def#" if slab.imports[imp_idx].kind == 1 else "thm#"
        sb.puts(f"{prefix}{imp_idx}")
    else:
        sb.puts(f"imp#{imp_idx}")


def _pp_call(slab: Slab, fr: DagFrame, name: str, nd: DagNode, tdepth: int, idepth: int, sb: _StrBuf) -> None:
    sb.puts("(")
    sb.puts(name)
    for cref in nd.children:
        if sb.truncated:
            break
        sb.puts(" ")
        _pp_ref(slab, fr, cref, tdepth, idepth, sb)
    sb.puts(")")


def _pp_ref(slab: Slab, fr: DagFrame, ref: int, tdepth: int, idepth: int, sb: _StrBuf) -> None:
    if sb.truncated:
        return
    tag = ref & 3
    val = ref >> 2
    if tag == 1:
        _pp_import_ref(slab, val, sb)
        return
    if tag == 3:
        if 1 <= val <= 11:
            sb.puts(PRIM_NAMES[PRIM_OP[val]])
        else:
            _pp_var(val - 256, tdepth, sb)
        return
    if tag != 0 or val >= fr.node_count:
        sb.puts("<badref>")
        return

    nd = fr.nodes[val]
    op = nd.op
    if op in (OP_SUCC, OP_ZERO):
        nv = _try_nat_numeral(fr, ref)
        if nv is not None:
            sb.puts(str(nv))
            return

    if op == OP_VAR:
        _pp_var(nd.aux_a, tdepth, sb)
        return
    if op == OP_CONST:
        _pp_import_ref(slab, nd.aux_a, sb)
        if nd.aux > 0:
            sb.puts(".{")
            for j in range(nd.aux):
                if j > 0:
                    sb.puts(", ")
                _pp_level(slab, nd.aux_b + j, sb)
            sb.puts("}")
        return
    if op == OP_SORT:
        sb.puts("Sort(F, " if nd.aux == 0 else "Sort(S, ")
        _pp_level(slab, nd.aux_a, sb)
        sb.puts(")")
        return
    if op == OP_PI:
        dom, cod = nd.children[0], nd.children[1]
        if _frame_uses_var0(fr, cod):
            sb.puts(f"(forall (x{tdepth} : ")
            _pp_ref(slab, fr, dom, tdepth, idepth, sb)
            sb.puts("), ")
            _pp_ref(slab, fr, cod, tdepth + 1, idepth, sb)
            sb.puts(")")
        else:
            sb.puts("(")
            _pp_ref(slab, fr, dom, tdepth, idepth, sb)
            sb.puts(" -> ")
            _pp_ref(slab, fr, cod, tdepth + 1, idepth, sb)
            sb.puts(")")
        return
    if op == OP_LAM:
        dom, body = nd.children[0], nd.children[1]
        sb.puts(f"(fun (x{tdepth} : ")
        _pp_ref(slab, fr, dom, tdepth, idepth, sb)
        sb.puts(") => ")
        _pp_ref(slab, fr, body, tdepth + 1, idepth, sb)
        sb.puts(")")
        return
    if op == OP_APP:
        args: List[int] = []
        cur = ref
        while True:
            ct = cur & 3
            cv = cur >> 2
            if ct != 0 or cv >= fr.node_count:
                break
            cn = fr.nodes[cv]
            if cn.op != OP_APP:
                break
            args.append(cn.children[1])
            cur = cn.children[0]
        sb.puts("(")
        _pp_ref(slab, fr, cur, tdepth, idepth, sb)
        for a in reversed(args):
            if sb.truncated:
                break
            sb.puts(" ")
            _pp_ref(slab, fr, a, tdepth, idepth, sb)
        sb.puts(")")
        return
    if op == OP_SIGMA:
        a, b = nd.children[0], nd.children[1]
        if _frame_uses_var0(fr, b):
            sb.puts(f"(Sigma (x{tdepth} : ")
            _pp_ref(slab, fr, a, tdepth, idepth, sb)
            sb.puts("), ")
            _pp_ref(slab, fr, b, tdepth + 1, idepth, sb)
            sb.puts(")")
        else:
            sb.puts("(")
            _pp_ref(slab, fr, a, tdepth, idepth, sb)
            sb.puts(" * ")
            _pp_ref(slab, fr, b, tdepth + 1, idepth, sb)
            sb.puts(")")
        return
    if op == OP_PAIR:
        sb.puts("Pair(")
        _pp_ref(slab, fr, nd.children[1], tdepth, idepth, sb)
        sb.puts(", ")
        _pp_ref(slab, fr, nd.children[2], tdepth, idepth, sb)
        sb.puts(")")
        return
    if op == OP_LIFT:
        sb.puts("(Lift.{")
        _pp_level(slab, nd.aux_a, sb)
        sb.puts(", ")
        _pp_level(slab, nd.aux_b, sb)
        sb.puts("} ")
        _pp_ref(slab, fr, nd.children[0], tdepth, idepth, sb)
        sb.puts(")")
        return
    if op == OP_LIFT_INTRO:
        sb.puts("(lift.{")
        _pp_level(slab, nd.aux_a, sb)
        sb.puts(", ")
        _pp_level(slab, nd.aux_b, sb)
        sb.puts("} ")
        _pp_ref(slab, fr, nd.children[0], tdepth, idepth, sb)
        sb.puts(" ")
        _pp_ref(slab, fr, nd.children[1], tdepth, idepth, sb)
        sb.puts(")")
        return
    if op == OP_IW:
        sb.puts("(IW^F" if nd.aux == 0 else "(IW^S")
        for cref in nd.children:
            if sb.truncated:
                break
            sb.puts(" ")
            _pp_ref(slab, fr, cref, tdepth, idepth, sb)
        sb.puts(")")
        return
    if op == OP_W64_LIT:
        if nd.lit_u64 < 65536:
            sb.puts(f"{nd.lit_u64}u64")
        else:
            sb.puts(f"0x{nd.lit_u64:x}u64")
        return
    if op == OP_WORD_SLICE_LIT:
        s0 = nd.aux_a * 8
        digest = b3_hash(slab.word_slice_bytes[s0 : s0 + nd.aux_b * 8])
        sb.puts(f"WordSliceLit[len={nd.aux_b}, b3={digest[:8].hex()}]")
        return
    if op == OP_VM_REG:
        sb.puts(f"(vm_reg[{nd.aux}] ")
        _pp_ref(slab, fr, nd.children[0], tdepth, idepth, sb)
        sb.puts(")")
        return
    if op in PRIM_NAMES:
        sb.puts(PRIM_NAMES[op])
        return
    if op == OP_I0:
        sb.puts("I0")
        return
    if op == OP_I1:
        sb.puts("I1")
        return
    if op == OP_IVAR:
        _pp_ivar(nd.aux_a, idepth, sb)
        return
    if op == OP_IMIN:
        sb.puts("(")
        _pp_ref(slab, fr, nd.children[0], tdepth, idepth, sb)
        sb.puts(" /\\ ")
        _pp_ref(slab, fr, nd.children[1], tdepth, idepth, sb)
        sb.puts(")")
        return
    if op == OP_IMAX:
        sb.puts("(")
        _pp_ref(slab, fr, nd.children[0], tdepth, idepth, sb)
        sb.puts(" \\/ ")
        _pp_ref(slab, fr, nd.children[1], tdepth, idepth, sb)
        sb.puts(")")
        return
    if op == OP_IREV:
        sb.puts("(~")
        _pp_ref(slab, fr, nd.children[0], tdepth, idepth, sb)
        sb.puts(")")
        return
    if op == OP_F0:
        sb.puts("F0")
        return
    if op == OP_F1:
        sb.puts("F1")
        return
    if op == OP_FEQ0:
        sb.puts("(")
        _pp_ref(slab, fr, nd.children[0], tdepth, idepth, sb)
        sb.puts(" = 0)")
        return
    if op == OP_FEQ1:
        sb.puts("(")
        _pp_ref(slab, fr, nd.children[0], tdepth, idepth, sb)
        sb.puts(" = 1)")
        return
    if op == OP_FAND:
        sb.puts("(")
        _pp_ref(slab, fr, nd.children[0], tdepth, idepth, sb)
        sb.puts(" /\\ ")
        _pp_ref(slab, fr, nd.children[1], tdepth, idepth, sb)
        sb.puts(")")
        return
    if op == OP_FOR:
        sb.puts("(")
        _pp_ref(slab, fr, nd.children[0], tdepth, idepth, sb)
        sb.puts(" \\/ ")
        _pp_ref(slab, fr, nd.children[1], tdepth, idepth, sb)
        sb.puts(")")
        return
    if op == OP_SYS:
        sb.puts("Sys[")
        _pp_ref(slab, fr, nd.children[0], tdepth, idepth, sb)
        for b in range(nd.aux):
            if sb.truncated:
                break
            sb.puts("; ")
            _pp_ref(slab, fr, nd.children[1 + 2 * b], tdepth, idepth, sb)
            sb.puts(" |-> ")
            _pp_ref(slab, fr, nd.children[2 + 2 * b], tdepth, idepth, sb)
        sb.puts("]")
        return
    if op == OP_PATH:
        sb.puts(f"(Path (i{idepth}. ")
        _pp_ref(slab, fr, nd.children[0], tdepth, idepth + 1, sb)
        sb.puts(") ")
        _pp_ref(slab, fr, nd.children[1], tdepth, idepth, sb)
        sb.puts(" ")
        _pp_ref(slab, fr, nd.children[2], tdepth, idepth, sb)
        sb.puts(")")
        return
    if op == OP_PLAM:
        sb.puts(f"(plam (i{idepth}. ")
        _pp_ref(slab, fr, nd.children[0], tdepth, idepth + 1, sb)
        sb.puts(f") (i{idepth}. ")
        _pp_ref(slab, fr, nd.children[1], tdepth, idepth + 1, sb)
        sb.puts("))")
        return
    if op == OP_PAPP:
        sb.puts("(")
        _pp_ref(slab, fr, nd.children[0], tdepth, idepth, sb)
        sb.puts(" @ ")
        _pp_ref(slab, fr, nd.children[1], tdepth, idepth, sb)
        sb.puts(")")
        return
    if op == OP_TRANSP:
        sb.puts(f"(transp (i{idepth}. ")
        _pp_ref(slab, fr, nd.children[0], tdepth, idepth + 1, sb)
        sb.puts(") ")
        _pp_ref(slab, fr, nd.children[1], tdepth, idepth, sb)
        sb.puts(" ")
        _pp_ref(slab, fr, nd.children[2], tdepth, idepth, sb)
        sb.puts(")")
        return
    if op == OP_HCOMP:
        sb.puts("(hcomp ")
        _pp_ref(slab, fr, nd.children[0], tdepth, idepth, sb)
        sb.puts(" ")
        _pp_ref(slab, fr, nd.children[1], tdepth, idepth, sb)
        sb.puts(f" (i{idepth}. ")
        _pp_ref(slab, fr, nd.children[2], tdepth, idepth + 1, sb)
        sb.puts(") ")
        _pp_ref(slab, fr, nd.children[3], tdepth, idepth, sb)
        sb.puts(")")
        return
    if OP_AX_FIRST <= op <= OP_AX_LAST:
        _pp_call(slab, fr, SILICON_AXIOM_NAMES[op - 0x52], nd, tdepth, idepth, sb)
        return
    nm = NAMED_OPS.get(op)
    if nm is not None:
        _pp_call(slab, fr, nm, nd, tdepth, idepth, sb)
        return
    _pp_call(slab, fr, f"OP_0x{op:02x}", nd, tdepth, idepth, sb)


def pp_root(slab: Slab, fr: DagFrame, root: int, max_chars: int) -> str:
    sb = _StrBuf(max_chars)
    _pp_ref(slab, fr, (root << 2) | 0, 0, 0, sb)
    return sb.get()


# ---------------------------------------------------------------------------
# Report Formatters (byte-exact with `siv3_pp.c`)
# ---------------------------------------------------------------------------


def _json_str(s: str) -> str:
    out = ['"']
    for ch in s:
        o = ord(ch)
        if ch == '"':
            out.append('\\"')
        elif ch == "\\":
            out.append("\\\\")
        elif ch == "\n":
            out.append("\\n")
        elif ch == "\r":
            out.append("\\r")
        elif ch == "\t":
            out.append("\\t")
        elif o < 0x20:
            out.append(f"\\u{o:04x}")
        else:
            out.append(ch)
    out.append('"')
    return "".join(out)


def _decode_caps(caps: int) -> List[str]:
    out: List[str] = []
    for b in range(64):
        if (caps >> b) & 1:
            out.append("CAP_CUBICAL_I" if b == 0 else f"CAP_BIT_{b}")
    return out


def _decode_classical(mask: int) -> List[str]:
    out: List[str] = []
    for b in range(64):
        if (mask >> b) & 1:
            if b == 0:
                out.append("AX_LEM")
            elif b == 1:
                out.append("AX_CHOICE")
            else:
                out.append(f"AX_BIT_{b}")
    return out


def _format_audit_json(type_st: AuditStats, full_st: AuditStats, ind: str) -> str:
    entries: List[Tuple[int, str, int]] = []
    total_ax = 0
    for op in range(0x52, 0x71):
        cnt = full_st.op_counts[op]
        if cnt > 0:
            entries.append((op, SILICON_AXIOM_NAMES[op - 0x52], cnt))
            total_ax += cnt
    distinct_ax = len(entries)
    lines: List[str] = []
    if distinct_ax == 0:
        lines.append(f'{ind}"primitive_silicon_axioms_used": [],')
    else:
        lines.append(f'{ind}"primitive_silicon_axioms_used": [')
        for idx, (op, nm, cnt) in enumerate(entries):
            comma = "," if idx + 1 < distinct_ax else ""
            lines.append(f'{ind}  {{"opcode": "0x{op:02x}", "name": "{nm}", "count": {cnt}}}{comma}')
        lines.append(f"{ind}],")
    lines.append(f'{ind}"primitive_silicon_axiom_distinct_count": {distinct_ax},')
    lines.append(f'{ind}"primitive_silicon_axiom_total_uses": {total_ax},')
    lines.append(f'{ind}"silvm_step_uses": {full_st.silvm_step_uses},')
    lines.append(f'{ind}"cubical_op_uses": {full_st.cubical_op_uses},')
    lines.append(f'{ind}"effective_axiom_mask": "0x{full_st.effective_axiom_mask:016x}",')
    cls_str = ", ".join(_json_str(x) for x in _decode_classical(full_st.effective_axiom_mask))
    lines.append(f'{ind}"classical_axioms_used": [{cls_str}],')
    lines.append(f'{ind}"has_wordslice_in_claim_type": {"true" if type_st.has_wordslice else "false"},')
    lines.append(f'{ind}"has_w64_in_claim_type": {"true" if type_st.has_w64 else "false"},')
    lines.append(f'{ind}"has_silvm_in_claim_type": {"true" if type_st.has_silvm else "false"},')
    lines.append(f'{ind}"has_cubical_in_claim_type": {"true" if type_st.has_cubical else "false"},')
    lines.append(
        f'{ind}"has_explicit_lem_param_in_claim_type": '
        f'{"true" if type_st.has_explicit_lem_param else "false"},'
    )
    lines.append(f'{ind}"lem_strength": "{_lem_strength_str(type_st.lem_strength)}",')
    warns: List[str] = []
    if type_st.has_w64:
        warns.append("WORD64_IN_CLAIM_TYPE")
    if type_st.has_wordslice:
        warns.append("WORDSLICE_IN_CLAIM_TYPE")
    if type_st.has_silvm:
        warns.append("SILVM_IN_CLAIM_TYPE")
    if full_st.effective_axiom_mask != 0:
        warns.append("NONZERO_CLASSICAL_AXIOM_MASK")
    if type_st.lem_strength == LEM_TYPE_LEVEL and type_st.has_cubical:
        warns.append("STRONG_LEM_WITH_CUBICAL")
    w_str = ", ".join(_json_str(w) for w in warns)
    lines.append(f'{ind}"claim_type_warnings": [{w_str}]')
    return "\n".join(lines) + "\n"


def format_json_report(
    slab: Slab, show_bodies: bool = False, max_chars: int = DEFAULT_MAX_EXPR_CHARS
) -> str:
    t_stats: List[AuditStats] = []
    f_stats: List[AuditStats] = []
    slab_t = AuditStats()
    slab_f = AuditStats()
    for k in range(slab.item_count):
        ts, fs = audit_item(slab, k)
        t_stats.append(ts)
        f_stats.append(fs)
        for op in range(256):
            slab_t.op_counts[op] += ts.op_counts[op]
            slab_f.op_counts[op] += fs.op_counts[op]
        slab_f.effective_axiom_mask |= fs.effective_axiom_mask
        slab_f.effective_caps |= fs.effective_caps
        slab_f.silvm_step_uses += fs.silvm_step_uses
        slab_f.cubical_op_uses += fs.cubical_op_uses
        slab_t.has_wordslice = slab_t.has_wordslice or ts.has_wordslice
        slab_t.has_w64 = slab_t.has_w64 or ts.has_w64
        slab_t.has_silvm = slab_t.has_silvm or ts.has_silvm
        slab_t.has_cubical = slab_t.has_cubical or ts.has_cubical
        if ts.lem_strength > slab_t.lem_strength:
            slab_t.lem_strength = ts.lem_strength
        slab_t.has_explicit_lem_param = slab_t.lem_strength != LEM_NONE

    caps_str = ", ".join(_json_str(x) for x in _decode_caps(slab.slab_caps))
    zb_tlvs = ", ".join(
        f'{{"tag": "0x{tag:04x}", "len": {tlen}}}' for tag, _, tlen in slab.zone_b_tlvs
    )
    out: List[str] = [
        "{\n",
        '  "schema": "siv3_pp_audit_v1",\n',
        f'  "proto": "0x{slab.proto:08x}",\n',
        f'  "slab_caps": "0x{slab.slab_caps:016x}",\n',
        f'  "slab_caps_decoded": [{caps_str}],\n',
        f'  "zone_a_len": {slab.zone_a_len},\n',
        f'  "file_len": {slab.file_len},\n',
        f'  "content_merkle_root": "{slab.merkle_root.hex()}",\n',
        f'  "word_slice_arena_words": {slab.arena_word_count},\n',
        f'  "import_count": {slab.import_count},\n',
        f'  "item_count": {slab.item_count},\n',
        f'  "has_zone_b": {"true" if slab.has_zone_b else "false"},\n',
        f'  "zone_b_merkle_ok": {"true" if (slab.has_zone_b and slab.zone_b_merkle_ok) else "false"},\n',
        f'  "zone_b_tlvs": [{zb_tlvs}],\n',
        '  "slab_two_bucket_audit": {\n',
        _format_audit_json(slab_t, slab_f, "    "),
        "  },\n",
        '  "imports": [\n',
    ]

    for i, im in enumerate(slab.imports):
        tpp = pp_root(slab, im, im.type_root, max_chars)
        kind_s = "KIND_DEF" if im.kind == 1 else "KIND_CLAIM"
        out.append("    {\n")
        out.append(f'      "imp_idx": {i},\n')
        out.append(f'      "kind": "{kind_s}",\n')
        out.append(f'      "cid": "{im.cid.hex()}",\n')
        out.append(f'      "caps": "0x{im.caps:016x}",\n')
        out.append(f'      "axiom_mask": "0x{im.axiom_mask:016x}",\n')
        out.append(f'      "univ_arity": {im.univ_arity},\n')
        out.append(f'      "max_rank": {im.rank},\n')
        out.append(f'      "node_count": {im.node_count},\n')
        out.append(f'      "type_pp": {_json_str(tpp)}')
        if im.has_body:
            bpp = pp_root(slab, im, im.body_root, max_chars)
            out.append(f',\n      "body_pp": {_json_str(bpp)}')
        comma = "," if i + 1 < slab.import_count else ""
        out.append(f"\n    }}{comma}\n")
    out.append("  ],\n")
    out.append('  "units": [\n')
    for k, m in enumerate(slab.items):
        tpp = pp_root(slab, m, m.type_root, max_chars)
        kind_s = "KIND_DEF" if m.kind == 1 else "KIND_CLAIM"
        out.append("    {\n")
        out.append(f'      "item_idx": {k},\n')
        out.append(f'      "kind": "{kind_s}",\n')
        out.append(f'      "cid": "{m.cid.hex()}",\n')
        out.append(f'      "caps": "0x{m.caps:016x}",\n')
        out.append(f'      "axiom_mask": "0x{m.axiom_mask:016x}",\n')
        out.append(f'      "univ_arity": {m.univ_arity},\n')
        out.append(f'      "node_count": {m.node_count},\n')
        out.append(f'      "type_pp": {_json_str(tpp)},\n')
        if m.kind == 1 or show_bodies:
            bpp = pp_root(slab, m, m.body_root, max_chars)
            out.append(f'      "body_pp": {_json_str(bpp)},\n')
        out.append('      "two_bucket_audit": {\n')
        out.append(_format_audit_json(t_stats[k], f_stats[k], "        "))
        out.append("      }\n")
        comma = "," if k + 1 < slab.item_count else ""
        out.append(f"    }}{comma}\n")
    out.append("  ]\n}\n")
    return "".join(out)


def _format_audit_text(type_st: AuditStats, full_st: AuditStats) -> str:
    entries: List[Tuple[int, str, int]] = []
    total_ax = 0
    for op in range(0x52, 0x71):
        cnt = full_st.op_counts[op]
        if cnt > 0:
            entries.append((op, SILICON_AXIOM_NAMES[op - 0x52], cnt))
            total_ax += cnt
    distinct_ax = len(entries)
    out: List[str] = []
    if distinct_ax == 0:
        out.append("  [Bucket 1] primitive_silicon_axioms_used (0 distinct, 0 total uses): NONE\n")
    else:
        out.append(
            f"  [Bucket 1] primitive_silicon_axioms_used ({distinct_ax} distinct, {total_ax} total uses):\n"
        )
        for op, nm, cnt in entries:
            out.append(f"    - 0x{op:02x} {nm} (x{cnt})\n")
    cls_list = _decode_classical(full_st.effective_axiom_mask)
    cls_s = "NONE" if not cls_list else ",".join(cls_list)
    out.append(
        f"  [Bucket 2] effective_axiom_mask=0x{full_st.effective_axiom_mask:016x} "
        f"classical_axioms_used={cls_s}\n"
    )
    out.append(
        f"  [Statement Flags] has_wordslice_in_claim_type={'true' if type_st.has_wordslice else 'false'} "
        f"has_w64_in_claim_type={'true' if type_st.has_w64 else 'false'} "
        f"has_silvm_in_claim_type={'true' if type_st.has_silvm else 'false'} "
        f"has_cubical_in_claim_type={'true' if type_st.has_cubical else 'false'} "
        f"has_explicit_lem_param_in_claim_type={'true' if type_st.has_explicit_lem_param else 'false'} "
        f"lem_strength={_lem_strength_str(type_st.lem_strength)}\n"
    )
    if type_st.has_w64:
        out.append("  [WARNING] WORD64_IN_CLAIM_TYPE: potential mod-2^64 wraparound\n")
    if type_st.has_wordslice:
        out.append("  [WARNING] WORDSLICE_IN_CLAIM_TYPE: finite WordSlice in claim statement\n")
    if type_st.has_silvm:
        out.append("  [WARNING] SILVM_IN_CLAIM_TYPE: SilVM-0 semantics inside claim statement\n")
    if type_st.lem_strength == LEM_TYPE_LEVEL and type_st.has_cubical:
        out.append(
            "  [WARNING] STRONG_LEM_WITH_CUBICAL: type-level LEM_Prop co-occurs with Cubical "
            "ops (inconsistent with Univalence; use LEM_hProp)\n"
        )
    return "".join(out)


def format_text_report(
    slab: Slab, show_bodies: bool = False, max_chars: int = DEFAULT_MAX_EXPR_CHARS
) -> str:
    mod_label = "Module-B Cubical" if (slab.slab_caps & 1) else "Module-A"
    out: List[str] = [
        "=== SIV3_PP BINARY .SLAB AUDIT ===\n",
        f"proto=0x{slab.proto:08x} slab_caps=0x{slab.slab_caps:016x} ({mod_label}) "
        f"zone_a_len={slab.zone_a_len} file_len={slab.file_len}\n",
        f"content_merkle_root={slab.merkle_root.hex()}\n",
        f"imports={slab.import_count} items={slab.item_count} "
        f"word_slice_arena_words={slab.arena_word_count} "
        f"has_zone_b={'true' if slab.has_zone_b else 'false'}\n",
    ]
    if slab.has_zone_b:
        out.append(
            f"zone_b_len={slab.zone_b_len} "
            f"zone_b_merkle_ok={'true' if slab.zone_b_merkle_ok else 'false'} "
            f"zone_b_tlv_count={len(slab.zone_b_tlvs)}\n"
        )
    if slab.import_count > 0:
        out.append(f"\n--- IMPORT SIGNATURES ({slab.import_count}) ---\n")
        for i, im in enumerate(slab.imports):
            tpp = pp_root(slab, im, im.type_root, max_chars)
            pf = "def" if im.kind == 1 else "thm"
            ks = "KIND_DEF" if im.kind == 1 else "KIND_CLAIM"
            out.append(
                f"{pf}#{i} [{ks}, u={im.univ_arity}, rank={im.rank}, "
                f"nodes={im.node_count}, cid={im.cid.hex()[:16]}]\n"
            )
            out.append(f"  : {tpp}\n")
            if im.has_body:
                bpp = pp_root(slab, im, im.body_root, max_chars)
                out.append(f"  := {bpp}\n")

    out.append(f"\n--- ITEMS ({slab.item_count}) ---\n")
    for k, m in enumerate(slab.items):
        ts, fs = audit_item(slab, k)
        tpp = pp_root(slab, m, m.type_root, max_chars)
        ks = "KIND_DEF" if m.kind == 1 else "KIND_CLAIM"
        out.append(
            f"item#{k} [{ks}, caps=0x{m.caps:016x}, ax=0x{m.axiom_mask:016x}, "
            f"u={m.univ_arity}, nodes={m.node_count}, cid={m.cid.hex()[:16]}]\n"
        )
        out.append(f"  type : {tpp}\n")
        if m.kind == 1 or show_bodies:
            bpp = pp_root(slab, m, m.body_root, max_chars)
            out.append(f"  body := {bpp}\n")
        out.append(_format_audit_text(ts, fs))
    return "".join(out)


def audit_slab_file(
    path: Path, show_bodies: bool = False, max_chars: int = DEFAULT_MAX_EXPR_CHARS
) -> Dict[str, object]:
    slab = load_slab_bytes(path.read_bytes())
    return json.loads(format_json_report(slab, show_bodies=show_bodies, max_chars=max_chars))


def main(argv: List[str]) -> int:
    slab_path: Optional[str] = None
    json_mode = False
    show_bodies = False
    max_chars = DEFAULT_MAX_EXPR_CHARS
    i = 1
    while i < len(argv):
        a = argv[i]
        if a == "--json":
            json_mode = True
        elif a == "--show-bodies":
            show_bodies = True
        elif a == "--max-expr-chars" and i + 1 < len(argv):
            i += 1
            max_chars = int(argv[i], 10)
        elif not a.startswith("-"):
            slab_path = a
        else:
            sys.stderr.write(
                "Usage: siv3_pp.py <slab_path> [--json] [--show-bodies] [--max-expr-chars N]\n"
            )
            return 2
        i += 1
    if slab_path is None:
        sys.stderr.write(
            "Usage: siv3_pp.py <slab_path> [--json] [--show-bodies] [--max-expr-chars N]\n"
        )
        return 2
    try:
        slab = load_slab_bytes(Path(slab_path).read_bytes())
    except Exception as exc:
        sys.stderr.write(f"siv3_pp.py error: {exc}\n")
        return 1
    if json_mode:
        sys.stdout.write(format_json_report(slab, show_bodies=show_bodies, max_chars=max_chars))
    else:
        sys.stdout.write(format_text_report(slab, show_bodies=show_bodies, max_chars=max_chars))
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
