"""Module B (`CAP_CUBICAL_I`) SLIR v3.4 wire serializer, canon_hash & DAG validator.

Extends immutable `units/slir_v3.py` with all 42 Module-B opcodes (`0x80..0xAD`),
`CAP_CUBICAL_I = 0x0001`, `AX_LEM = 0x0001`, `OP_IVAR`, `OP_SYS`, `max_free_ivar`,
and `reach_ictx0` strictly per `spec/2LTT-SILICON-B.md`.
100% pure-integer, zero floats.
"""

from __future__ import annotations

import sys
from pathlib import Path
from typing import Any, Dict, Iterable, List, NamedTuple, Optional, Sequence, Set, Tuple

_PARENT = str(Path(__file__).resolve().parent.parent)
if _PARENT not in sys.path:
    sys.path.insert(0, _PARENT)

import slir_v3 as M  # noqa: E402

CAP_CUBICAL_I: int = 0x0001
AX_LEM: int = 0x0001
MAX_ICTX_LEN: int = 32
MAX_SYS_BRANCHES: int = 16

# 42 Module-B Opcodes (`0x80..0xAD`, synced verbatim with `spec/2LTT-SILICON-B.md` §2)
OP_I0: int = 0x80
OP_I1: int = 0x81
OP_IVAR: int = 0x82
OP_IMIN: int = 0x83
OP_IMAX: int = 0x84
OP_IREV: int = 0x85
OP_F0: int = 0x86
OP_F1: int = 0x87
OP_FEQ0: int = 0x88
OP_FEQ1: int = 0x89
OP_FAND: int = 0x8A
OP_FOR: int = 0x8B
OP_SYS: int = 0x8C
OP_PATH: int = 0x8D
OP_PLAM: int = 0x8E
OP_PAPP: int = 0x8F
OP_TRANSP: int = 0x90
OP_HCOMP: int = 0x91
OP_GLUE: int = 0x92
OP_GLUE_INTRO: int = 0x93
OP_UNGLUE: int = 0x94
OP_IDF_BOX: int = 0x95
OP_IDF_UNBOX: int = 0x96
OP_PUSHOUT: int = 0x98
OP_PO_INL: int = 0x99
OP_PO_INR: int = 0x9A
OP_PO_PUSH: int = 0x9B
OP_PO_REC: int = 0x9C
OP_SETQUOT: int = 0xA0
OP_QMK: int = 0xA1
OP_QEQ: int = 0xA2
OP_QTRUNC: int = 0xA3
OP_SETQUOT_REC: int = 0xA4
OP_PROPTRUNC: int = 0xA5
OP_TMK: int = 0xA6
OP_TSQUASH: int = 0xA7
OP_PROPTRUNC_REC: int = 0xA8
OP_IM: int = 0xA9
OP_IM_HEAD: int = 0xAA
OP_IM_TAIL: int = 0xAB
OP_IM_COREC: int = 0xAC
OP_IM_BISIM: int = 0xAD


class CubicalOpSpec(NamedTuple):
    opcode: int
    name: str
    payload_kind: str  # Module-A kinds plus "ivar", "sys"
    arity: int         # -1 for variable-arity OP_SYS (1 + 2 * branch_cnt)
    bind_slots: Tuple[int, ...] = ()
    ivar_bind_slots: Tuple[int, ...] = ()


_MOD_B_LIST: Tuple[CubicalOpSpec, ...] = (
    CubicalOpSpec(OP_I0, "OP_I0", "none", 0),
    CubicalOpSpec(OP_I1, "OP_I1", "none", 0),
    CubicalOpSpec(OP_IVAR, "OP_IVAR", "ivar", 0),
    CubicalOpSpec(OP_IMIN, "OP_IMIN", "none", 2),
    CubicalOpSpec(OP_IMAX, "OP_IMAX", "none", 2),
    CubicalOpSpec(OP_IREV, "OP_IREV", "none", 1),
    CubicalOpSpec(OP_F0, "OP_F0", "none", 0),
    CubicalOpSpec(OP_F1, "OP_F1", "none", 0),
    CubicalOpSpec(OP_FEQ0, "OP_FEQ0", "none", 1),
    CubicalOpSpec(OP_FEQ1, "OP_FEQ1", "none", 1),
    CubicalOpSpec(OP_FAND, "OP_FAND", "none", 2),
    CubicalOpSpec(OP_FOR, "OP_FOR", "none", 2),
    CubicalOpSpec(OP_SYS, "OP_SYS", "sys", -1),
    CubicalOpSpec(OP_PATH, "OP_PATH", "none", 3, (), (0,)),
    CubicalOpSpec(OP_PLAM, "OP_PLAM", "none", 2, (), (0, 1)),
    CubicalOpSpec(OP_PAPP, "OP_PAPP", "none", 2),
    CubicalOpSpec(OP_TRANSP, "OP_TRANSP", "none", 3, (), (0,)),
    CubicalOpSpec(OP_HCOMP, "OP_HCOMP", "none", 4, (), (2,)),
    CubicalOpSpec(OP_GLUE, "OP_GLUE", "none", 4),
    CubicalOpSpec(OP_GLUE_INTRO, "OP_GLUE_INTRO", "none", 6),
    CubicalOpSpec(OP_UNGLUE, "OP_UNGLUE", "none", 1),
    CubicalOpSpec(OP_IDF_BOX, "OP_IDF_BOX", "none", 5),
    CubicalOpSpec(OP_IDF_UNBOX, "OP_IDF_UNBOX", "none", 1),
    CubicalOpSpec(OP_PUSHOUT, "OP_PUSHOUT", "none", 5),
    CubicalOpSpec(OP_PO_INL, "OP_PO_INL", "none", 2),
    CubicalOpSpec(OP_PO_INR, "OP_PO_INR", "none", 2),
    CubicalOpSpec(OP_PO_PUSH, "OP_PO_PUSH", "none", 3),
    CubicalOpSpec(OP_PO_REC, "OP_PO_REC", "none", 5),
    CubicalOpSpec(OP_SETQUOT, "OP_SETQUOT", "none", 2),
    CubicalOpSpec(OP_QMK, "OP_QMK", "none", 2),
    CubicalOpSpec(OP_QEQ, "OP_QEQ", "none", 5),
    CubicalOpSpec(OP_QTRUNC, "OP_QTRUNC", "none", 7),
    CubicalOpSpec(OP_SETQUOT_REC, "OP_SETQUOT_REC", "none", 5),
    CubicalOpSpec(OP_PROPTRUNC, "OP_PROPTRUNC", "none", 1),
    CubicalOpSpec(OP_TMK, "OP_TMK", "none", 2),
    CubicalOpSpec(OP_TSQUASH, "OP_TSQUASH", "none", 4),
    CubicalOpSpec(OP_PROPTRUNC_REC, "OP_PROPTRUNC_REC", "none", 4),
    CubicalOpSpec(OP_IM, "OP_IM", "none", 5),
    CubicalOpSpec(OP_IM_HEAD, "OP_IM_HEAD", "none", 1),
    CubicalOpSpec(OP_IM_TAIL, "OP_IM_TAIL", "none", 1),
    CubicalOpSpec(OP_IM_COREC, "OP_IM_COREC", "none", 5),
    CubicalOpSpec(OP_IM_BISIM, "OP_IM_BISIM", "none", 7),
)

CUBICAL_OP_SPECS: Dict[int, CubicalOpSpec] = {}
for _op, _sp in M.OP_SPECS.items():
    CUBICAL_OP_SPECS[_op] = CubicalOpSpec(
        _sp.opcode, _sp.name, _sp.payload_kind, _sp.arity, _sp.bind_slots, ()
    )
for _bsp in _MOD_B_LIST:
    CUBICAL_OP_SPECS[_bsp.opcode] = _bsp


def encode_cubical_dag_node(node: M.DagNode, univ_arity: int) -> bytes:
    """Encode a Module-A or Module-B DagNode into exact SLIR v3.4 wire bytes."""
    if node.op in M.OP_SPECS:
        return M.encode_dag_node(node, univ_arity)
    sp = CUBICAL_OP_SPECS.get(node.op)
    if sp is None:
        raise ValueError(f"Unknown cubical DAG opcode 0x{node.op:02x}")
    out = bytearray([node.op])
    if sp.payload_kind == "ivar":
        if len(node.children) != 0:
            raise ValueError("OP_IVAR takes 0 children")
        out.extend(M.encode_uleb32(int(node.payload)))
    elif sp.payload_kind == "sys":
        branch_cnt = int(node.payload)
        if not (0 <= branch_cnt <= 255):
            raise ValueError(f"OP_SYS branch_cnt out of u8 range: {branch_cnt}")
        expected_children = 1 + 2 * branch_cnt
        if len(node.children) != expected_children:
            raise ValueError(
                f"OP_SYS(m={branch_cnt}) expects {expected_children} children, got {len(node.children)}"
            )
        out.append(branch_cnt)
    else:
        if len(node.children) != sp.arity:
            raise ValueError(f"{sp.name} expects {sp.arity} children, got {len(node.children)}")
    for ch in node.children:
        out.extend(ch.encode_wire())
    return bytes(out)


def compute_cubical_canon_hashes(
    nodes: Sequence[M.DagNode],
    import_cids: Sequence[bytes],
    word_slice_arena: Sequence[int],
) -> List[bytes]:
    """Compute bottom-up sharing-invariant canon_hash[0..len(nodes)-1] for Module A + B."""
    hashes: List[bytes] = []

    def _ref_hash(ref: M.TermRef) -> bytes:
        if ref.tag == M.REF_LOCAL:
            return hashes[ref.val]
        if ref.tag == M.REF_IMPORT:
            return M.blake3_keyed_hash(
                M.K_NODE, bytes([M.OP_CONST]) + import_cids[ref.val] + (0).to_bytes(2, "little")
            )
        if ref.tag == M.REF_INLINE:
            if ref.val in M.INLINE_PRIM_TO_OPCODE:
                return M.blake3_keyed_hash(M.K_NODE, bytes([M.INLINE_PRIM_TO_OPCODE[ref.val]]))
            db = ref.val - M.INLINE_VAR_BASE
            return M.blake3_keyed_hash(M.K_NODE, bytes([M.OP_VAR]) + db.to_bytes(4, "little"))
        raise ValueError(f"Unsupported TermRef tag in canon_hash: {ref.tag}")

    for nd in nodes:
        sp = CUBICAL_OP_SPECS[nd.op]
        parts = [bytes([nd.op])]
        pk = sp.payload_kind
        if pk == "none":
            pass
        elif pk == "var" or pk == "ivar":
            parts.append(int(nd.payload).to_bytes(4, "little"))
        elif pk == "sys":
            parts.append(bytes([int(nd.payload) & 0xFF]))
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
        elif pk == "iw" or pk == "vm_reg":
            parts.append(bytes([int(nd.payload)]))
        elif pk == "w64":
            parts.append((int(nd.payload) & ((1 << 64) - 1)).to_bytes(8, "little"))
        elif pk == "slice":
            w_off, w_len = nd.payload
            parts.append(int(w_len).to_bytes(4, "little"))
            for w in word_slice_arena[w_off : w_off + w_len]:
                parts.append((w & ((1 << 64) - 1)).to_bytes(8, "little"))
        for ch in nd.children:
            parts.append(_ref_hash(ch))
        hashes.append(M.blake3_keyed_hash(M.K_NODE, b"".join(parts)))
    return hashes


def validate_cubical_dag(
    nodes: Sequence[M.DagNode],
    roots: Sequence[int],
    item_idx: int = 0,
    *,
    allow_open_ivar: bool = False,
) -> Set[int]:
    """Verify closedness (max_free_var == 0, max_free_ivar == 0) & 0 dead nodes. Returns imp_refs."""
    n = len(nodes)
    max_fv = [0] * n
    max_fiv = [0] * n
    imp_refs: Set[int] = set()

    for i, nd in enumerate(nodes):
        sp = CUBICAL_OP_SPECS[nd.op]
        fv = int(nd.payload) + 1 if sp.payload_kind == "var" else 0
        fiv = int(nd.payload) + 1 if sp.payload_kind == "ivar" else 0
        if sp.payload_kind == "const":
            imp_refs.add(int(nd.payload[0]))
        for c_idx, ref in enumerate(nd.children):
            cfv = 0
            cfiv = 0
            if ref.tag == M.REF_LOCAL:
                cfv = max_fv[ref.val]
                cfiv = max_fiv[ref.val]
            elif ref.tag == M.REF_IMPORT:
                imp_refs.add(ref.val)
            elif ref.tag == M.REF_INLINE and ref.val >= M.INLINE_VAR_BASE:
                cfv = (ref.val - M.INLINE_VAR_BASE) + 1
            if c_idx in sp.bind_slots and cfv > 0:
                cfv -= 1
            if c_idx in sp.ivar_bind_slots and cfiv > 0:
                cfiv -= 1
            if cfv > fv:
                fv = cfv
            if cfiv > fiv:
                fiv = cfiv
        max_fv[i] = fv
        max_fiv[i] = fiv

    for r in roots:
        if r >= n:
            raise M.WireError("DAG", 506, item_idx, r, "root out of range")
        if max_fv[r] != 0:
            raise M.WireError("DAG", 513, item_idx, r, f"free var escapes root ({max_fv[r]})")
        if not allow_open_ivar and max_fiv[r] != 0:
            raise M.WireError("DAG", 517, item_idx, r, f"free ivar escapes root ({max_fiv[r]})")

    reachable = [False] * n
    for r in roots:
        reachable[r] = True
    for i in range(n - 1, -1, -1):
        if not reachable[i]:
            continue
        for ref in nodes[i].children:
            if ref.tag == M.REF_LOCAL:
                reachable[ref.val] = True
    for i in range(n):
        if not reachable[i]:
            raise M.WireError("DAG", 514, item_idx, i, f"dead unreachable node {i}")
    return imp_refs


def encode_cubical_zone_a(
    items: Sequence[M.ItemSpec],
    imports: Sequence[M.ImportSigSpec] = (),
    word_slices: Sequence[int] = (),
    *,
    slab_caps: int = CAP_CUBICAL_I,
    raw_item_dags: Optional[Sequence[Optional[bytes]]] = None,
) -> Tuple[bytes, bytes]:
    """Encode a complete 4 KB-aligned Zone A supporting Module A + B opcodes & caps."""
    if not (1 <= len(items) <= M.MAX_ITEM_COUNT):
        raise ValueError(f"item_count out of range: {len(items)}")
    if len(imports) > M.MAX_IMPORT_SIGS:
        raise ValueError(f"import_sig_count out of range: {len(imports)}")

    tlvs: List[Tuple[int, bytes]] = []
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
            if kind == M.KIND_DEF:
                if imp.body_root is None:
                    raise ValueError("DEF ImportSig requires body_root")
                imp_ast_buf.extend(imp.body_root.to_bytes(4, "little"))
            for nd in imp.nodes:
                imp_ast_buf.extend(encode_cubical_dag_node(nd, imp.univ_arity))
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
        tlvs.append((M.TLV_CRIT_IMPORT_SIGS, bytes(imp_tbl)))
        tlvs.append((M.TLV_CRIT_IMPORT_AST_ARENA, bytes(imp_ast_buf)))

    if word_slices:
        ws_bytes = b"".join((w & ((1 << 64) - 1)).to_bytes(8, "little") for w in word_slices)
        tlvs.append((M.TLV_CRIT_WORD_SLICES, ws_bytes))

    item_tbl = bytearray()
    item_dag_buf = bytearray()
    for idx, m in enumerate(items):
        dag_off = len(item_dag_buf)
        if raw_item_dags is not None and raw_item_dags[idx] is not None:
            item_dag_buf.extend(raw_item_dags[idx])  # type: ignore[arg-type]
        else:
            for nd in m.nodes:
                item_dag_buf.extend(encode_cubical_dag_node(nd, m.univ_arity))
        dag_len = len(item_dag_buf) - dag_off

        item_tbl.extend(m.kind_flags.to_bytes(4, "little"))
        item_tbl.extend(m.univ_arity.to_bytes(2, "little"))
        item_tbl.extend((0).to_bytes(2, "little"))
        item_tbl.extend(m.caps.to_bytes(8, "little"))
        item_tbl.extend(m.axiom_mask.to_bytes(8, "little"))
        item_tbl.extend(dag_off.to_bytes(4, "little"))
        item_tbl.extend(dag_len.to_bytes(4, "little"))
        item_tbl.extend(len(m.nodes).to_bytes(4, "little"))
        item_tbl.extend(m.type_root.to_bytes(4, "little"))
        item_tbl.extend(m.body_root.to_bytes(4, "little"))
        item_tbl.extend(b"\x00" * 20)

    tlvs.append((M.TLV_CRIT_ITEM_TABLE, bytes(item_tbl)))
    tlvs.append((M.TLV_CRIT_ITEM_DAG_ARENA, bytes(item_dag_buf)))

    dir_end = 64 + 16 * len(tlvs)
    cursor = M.align_up(dir_end, 64)
    placed: List[Tuple[int, int, bytes]] = []
    for tag, payload in tlvs:
        placed.append((tag, cursor, payload))
        cursor = M.align_up(cursor + len(payload), 64)

    zone_a_len = M.align_up(max(cursor, M.MIN_ZONE_A_LEN), 4096)
    if zone_a_len > M.MAX_ZONE_A_LEN:
        raise ValueError(f"zone_a_len {zone_a_len} exceeds MAX_ZONE_A_LEN")

    buf = bytearray(zone_a_len)
    buf[0:8] = M.MAGIC_ZONE_A
    buf[8:12] = M.PROTO_V3_1.to_bytes(4, "little")
    buf[12:16] = (0).to_bytes(4, "little")
    buf[16:24] = slab_caps.to_bytes(8, "little")
    buf[24:28] = zone_a_len.to_bytes(4, "little")
    buf[28:32] = len(items).to_bytes(4, "little")
    buf[32:34] = len(tlvs).to_bytes(2, "little")

    for idx, (tag, off, payload) in enumerate(placed):
        d_off = 64 + 16 * idx
        buf[d_off : d_off + 2] = tag.to_bytes(2, "little")
        buf[d_off + 2 : d_off + 4] = M.TLV_FLAG_CRITICAL.to_bytes(2, "little")
        buf[d_off + 4 : d_off + 8] = off.to_bytes(4, "little")
        buf[d_off + 8 : d_off + 12] = len(payload).to_bytes(4, "little")
        buf[off : off + len(payload)] = payload

    zone_a = bytes(buf)
    return (zone_a, M.compute_content_merkle_root(zone_a))
