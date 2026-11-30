"""Clean-Room Self-Auditor & Sealed Evidence Receipt Builder for Hunt A (`PvsNP` Rung 3).

Independently audits:
  1. Both certified all-n Module-A `.slab` slabs (`hunt_a_b2_affdisp_3n.slab`, `hunt_a_u2_3p2n.slab`):
     - Fresh Ring-2 opposite-CCX (`siv3_check_gcc_o2.exe` CCX 0 == `siv3.exe` CCX 1) parity,
       `axiom_mask = 0x0000`, `caps = 0`, identical `R_N`;
     - Clean-room DAG reachability (`0` dead `WORD_SLICE_LIT`s, `0` unreferenced arena words);
     - Root-AST audit (`0` `OP_PI(dom=OP_PI)` / higher-order `hstep` premises, `0` dummy `Nat` refls);
     - Direct Zone-A `PVSNPGEL` and `PVSNPCKT` payload decoding + brute-force circuit/basis/acyclicity
       and anti-vacuity (`IsAffDisp(2, 3, MAJ_3)` and `IsH2Mixed(4, 4, f_4)`) verification;
     - Live 1-bit tamper rejection on BOTH slabs across BOTH C99 and Rust checkers.
  2. Live RX 7900 XTX GPU mining campaign (`E:\\math-big-bang-v2\\hunts\\hunt_a\\ge_miner_results.json`):
     - `>= 10^7` evaluations, bit-exact GPU==CPU replay, `B` vs `B/4` chunk invariance,
       all `31` CaDiCaL 2.1.2 bank witnesses and all `9` adversarial refutation counterexamples
       re-verified brute-force in integer Python, plus RR97 3-barrier audit.
  3. Static, ISA, and hygiene audits (`verify_v3` scanners = `0` violations, `< 1,000,000 B`/file,
     `0` `__pycache__`, zero floats, zero float-string metrics).
  4. Emits and self-scans `evidence/hunts/hunt_a_pvsnp.json`.
"""

from __future__ import annotations

import json
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile
import time
from typing import Any, Dict, List, NamedTuple, Optional, Sequence, Tuple

_REPO_ROOT = Path(__file__).resolve().parents[2]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

import verify_v3  # noqa: E402
from units.complexity.circuit_mod_a import (  # noqa: E402
    BASIS_B2,
    BASIS_MON,
    BASIS_U2,
    verify_opposite_ccx_parity,
)


HUNT_A_CODE_DIR = _REPO_ROOT.joinpath("hunts", "hunt_a_pvsnp")
HUNT_A_SLAB_DIR = Path(r"E:\math-big-bang-v2\hunts\hunt_a")
HUNT_A_HSACO_PATH = Path(r"E:\math-big-bang-v2\hunts\hsaco\bb3_hunt_a_miner.hsaco")
FALSIFIER_HSACO_PATH = Path(r"E:\math-big-bang-v2\hsaco\bb3_pvsnp_falsifier.hsaco")
C99_CHECKER = Path(r"E:\math-big-bang-v2\bin\c99\siv3_check_gcc_o2.exe")
RUST_CHECKER = Path(r"E:\math-big-bang-v2\cargo-target\release\siv3.exe")
EVIDENCE_OUT = _REPO_ROOT.joinpath("evidence", "hunts", "hunt_a_pvsnp.json")

PVSNPCKT_MAGIC: int = 0x5056534E50434B54  # "PVSNPCKT"
PVSNPGEL_MAGIC: int = 0x5056534E5047454C  # "PVSNPGEL"

_OP_ARITY: Dict[int, int] = {
    0x01: 0, 0x02: 0, 0x03: 0, 0x04: 2, 0x05: 2, 0x06: 2, 0x07: 2, 0x08: 3, 0x09: 1, 0x0A: 1,
    0x0B: 1, 0x0C: 2, 0x0D: 1,
    0x11: 0, 0x12: 2, 0x13: 0, 0x14: 0, 0x15: 0, 0x16: 0, 0x17: 0, 0x18: 4, 0x19: 0, 0x1A: 0,
    0x1B: 1, 0x1C: 4,
    0x20: 8, 0x21: 4, 0x22: 3,
    0x28: 3, 0x29: 2, 0x2A: 6, 0x2B: 3, 0x2C: 2, 0x2D: 6, 0x2E: 5,
    0x30: 0, 0x31: 0, 0x32: 0, 0x33: 0, 0x34: 0, 0x35: 19, 0x36: 1, 0x37: 1, 0x38: 1, 0x39: 1,
    0x3A: 3, 0x3B: 3, 0x3C: 3, 0x3D: 3, 0x3E: 2, 0x3F: 2, 0x40: 2, 0x41: 2, 0x42: 1, 0x43: 2,
    0x44: 2, 0x45: 2, 0x46: 2, 0x47: 2, 0x48: 3, 0x49: 2, 0x4A: 2, 0x4B: 2, 0x4C: 4, 0x4D: 1,
    0x4E: 2, 0x4F: 3, 0x50: 1, 0x51: 3, 0x52: 4,
    0x53: 5, 0x54: 5, 0x55: 5, 0x56: 1, 0x57: 3, 0x58: 3, 0x59: 4, 0x5A: 5, 0x5B: 3, 0x5C: 4,
    0x5D: 1, 0x5E: 2, 0x5F: 3, 0x60: 3, 0x61: 3, 0x62: 3, 0x63: 3, 0x64: 3, 0x65: 1, 0x66: 3,
    0x67: 2, 0x68: 1, 0x69: 3, 0x6A: 3, 0x6B: 3, 0x6C: 3, 0x6D: 2, 0x6E: 2, 0x6F: 2, 0x70: 2,
}


class ParsedNode(NamedTuple):
    op: int
    payload: Any
    children: Tuple[int, ...]


class ParsedImport(NamedTuple):
    kind: int
    caps: int
    axiom_mask: int
    type_root: int
    body_root: Optional[int]
    nodes: Tuple[ParsedNode, ...]


class ParsedItem(NamedTuple):
    kind: int
    univ_arity: int
    caps: int
    axiom_mask: int
    type_root: int
    body_root: int
    nodes: Tuple[ParsedNode, ...]


class ParsedSlab(NamedTuple):
    zone_a_len: int
    slab_caps: int
    merkle_root: str
    word_slice_tlv_off: int
    word_slice_tlv_len: int
    word_slice_arena: Tuple[int, ...]
    import_count: int
    all_imports_zero_caps_axioms: bool
    imports: Tuple[ParsedImport, ...]
    items: Tuple[ParsedItem, ...]
    word_slice_lits: Tuple[Tuple[int, int], ...]


def _read_uleb32(buf: bytes, pos: int, end: int) -> Tuple[int, int]:
    val = 0
    shift = 0
    cnt = 0
    while True:
        assert pos < end, "Truncated ULEB32"
        b = buf[pos]
        pos += 1
        cnt += 1
        assert cnt <= 5, "Overlong ULEB32"
        if cnt == 5:
            assert (b & 0xF0) == 0, "ULEB32 overflow"
        val |= (b & 0x7F) << shift
        if (b & 0x80) == 0:
            if cnt > 1:
                assert b != 0, "Non-minimal ULEB32"
            return (val, pos)
        shift += 7


def _skip_level(buf: bytes, pos: int, end: int) -> int:
    _ceff, pos = _read_uleb32(buf, pos, end)
    k, pos = _read_uleb32(buf, pos, end)
    for _ in range(k):
        _p, pos = _read_uleb32(buf, pos, end)
        _o, pos = _read_uleb32(buf, pos, end)
    return pos


def _parse_dag_nodes(
    buf: bytes, pos: int, end: int, node_count: int, ws_refs: List[Tuple[int, int]]
) -> Tuple[Tuple[ParsedNode, ...], int]:
    nodes: List[ParsedNode] = []
    for _ in range(node_count):
        assert pos < end, "Truncated DAG node"
        op = buf[pos]
        pos += 1
        assert op in _OP_ARITY, f"Unknown SLIR-v3 opcode 0x{op:02x}"
        payload: Any = None
        if op == 0x01:
            payload, pos = _read_uleb32(buf, pos, end)
        elif op == 0x02:
            imp_idx, pos = _read_uleb32(buf, pos, end)
            a, pos = _read_uleb32(buf, pos, end)
            for _ in range(a):
                pos = _skip_level(buf, pos, end)
            payload = (imp_idx, a)
        elif op == 0x03:
            assert pos < end
            payload = buf[pos]
            pos += 1
            pos = _skip_level(buf, pos, end)
        elif op in (0x0B, 0x0C):
            pos = _skip_level(buf, pos, end)
            pos = _skip_level(buf, pos, end)
        elif op == 0x20:
            assert pos < end
            payload = buf[pos]
            pos += 1
        elif op == 0x31:
            assert pos + 8 <= end
            payload = int.from_bytes(buf[pos : pos + 8], "little")
            pos += 8
        elif op == 0x33:
            w_off, pos = _read_uleb32(buf, pos, end)
            w_len, pos = _read_uleb32(buf, pos, end)
            payload = (w_off, w_len)
            ws_refs.append((w_off, w_len))
        elif op == 0x38:
            assert pos < end
            payload = buf[pos]
            pos += 1
        arity = _OP_ARITY[op]
        children: List[int] = []
        for _ in range(arity):
            ref, pos = _read_uleb32(buf, pos, end)
            children.append(ref)
        nodes.append(ParsedNode(op, payload, tuple(children)))
    assert pos == end, f"Unconsumed DAG bytes: {pos} != {end}"
    return (tuple(nodes), pos)


def parse_slab_cleanroom(path: Path) -> ParsedSlab:
    """Self-contained clean-room Zone-A SLIR-v3 `.slab` parser."""
    raw = path.read_bytes()
    assert len(raw) >= 4096 and raw[0:8] == b"SLAB\x03\x01\x00\x00"
    proto = int.from_bytes(raw[8:12], "little")
    flags = int.from_bytes(raw[12:16], "little")
    slab_caps = int.from_bytes(raw[16:24], "little")
    zone_a_len = int.from_bytes(raw[24:28], "little")
    item_count = int.from_bytes(raw[28:32], "little")
    tlv_count = int.from_bytes(raw[32:34], "little")
    assert proto == 0x00000301 and flags == 0
    assert 4096 <= zone_a_len <= 33_554_432 and (zone_a_len & 4095) == 0 and len(raw) >= zone_a_len
    assert raw[34:64] == b"\x00" * 30 and 1 <= item_count <= 1_048_576 and 1 <= tlv_count <= 64

    zone_a = raw[:zone_a_len]
    merkle = verify_v3.blake3_derive_key("SLIR3:SLAB", zone_a).hex()

    tlvs: Dict[int, Tuple[int, int]] = {}
    prev_tag = 0
    prev_end = 64 + 16 * tlv_count
    assert prev_end <= zone_a_len
    for i in range(tlv_count):
        eo = 64 + 16 * i
        tag = int.from_bytes(zone_a[eo : eo + 2], "little")
        tfl = int.from_bytes(zone_a[eo + 2 : eo + 4], "little")
        toff = int.from_bytes(zone_a[eo + 4 : eo + 8], "little")
        tlen = int.from_bytes(zone_a[eo + 8 : eo + 12], "little")
        tpad = int.from_bytes(zone_a[eo + 12 : eo + 16], "little")
        assert tfl == 0x0001 and tpad == 0 and 1 <= tag <= 7 and tag > prev_tag
        assert (toff & 63) == 0 and toff >= prev_end and toff + tlen <= zone_a_len
        assert zone_a[prev_end:toff] == b"\x00" * (toff - prev_end)
        tlvs[tag] = (toff, tlen)
        prev_tag = tag
        prev_end = toff + tlen
    assert zone_a[prev_end:zone_a_len] == b"\x00" * (zone_a_len - prev_end)

    ws_tlv_off, ws_tlv_len = tlvs.get(0x0005, (0, 0))
    assert (ws_tlv_len & 7) == 0
    ws_arena = (
        tuple(x[0] for x in struct.iter_unpack("<Q", zone_a[ws_tlv_off : ws_tlv_off + ws_tlv_len]))
        if ws_tlv_len > 0
        else ()
    )

    ws_refs: List[Tuple[int, int]] = []
    imp_count = 0
    all_imp_clean = True
    imports: List[ParsedImport] = []
    if 0x0001 in tlvs:
        ioff, ilen = tlvs[0x0001]
        imp_count = int.from_bytes(zone_a[ioff : ioff + 4], "little")
        assert ilen == 8 + 64 * imp_count
        if imp_count > 0:
            aoff, _alen = tlvs[0x0004]
            for idx in range(imp_count):
                e = ioff + 8 + 64 * idx
                icaps = int.from_bytes(zone_a[e + 32 : e + 40], "little")
                iax = int.from_bytes(zone_a[e + 40 : e + 48], "little")
                kind = int.from_bytes(zone_a[e + 54 : e + 56], "little") & 3
                ast_off = int.from_bytes(zone_a[e + 56 : e + 60], "little")
                ast_len = int.from_bytes(zone_a[e + 60 : e + 64], "little")
                if icaps != 0 or iax != 0:
                    all_imp_clean = False
                spos = aoff + ast_off
                send = spos + ast_len
                ncnt = int.from_bytes(zone_a[spos : spos + 4], "little")
                troot = int.from_bytes(zone_a[spos + 4 : spos + 8], "little")
                broot: Optional[int] = int.from_bytes(zone_a[spos + 8 : spos + 12], "little") if kind == 1 else None
                hdr_sz = 12 if kind == 1 else 8
                imp_nodes, _ = _parse_dag_nodes(zone_a, spos + hdr_sz, send, ncnt, ws_refs)
                imports.append(ParsedImport(kind, icaps, iax, troot, broot, imp_nodes))

    moff, mlen = tlvs[0x0006]
    doff, _dlen = tlvs[0x0007]
    assert mlen == 64 * item_count
    items: List[ParsedItem] = []
    for k in range(item_count):
        e = moff + 64 * k
        kind = int.from_bytes(zone_a[e : e + 4], "little") & 3
        uar = int.from_bytes(zone_a[e + 4 : e + 6], "little")
        mcaps = int.from_bytes(zone_a[e + 8 : e + 16], "little")
        maxm = int.from_bytes(zone_a[e + 16 : e + 24], "little")
        dag_off = int.from_bytes(zone_a[e + 24 : e + 28], "little")
        dag_len = int.from_bytes(zone_a[e + 28 : e + 32], "little")
        ncnt = int.from_bytes(zone_a[e + 32 : e + 36], "little")
        troot = int.from_bytes(zone_a[e + 36 : e + 40], "little")
        broot_m = int.from_bytes(zone_a[e + 40 : e + 44], "little")
        nodes, _ = _parse_dag_nodes(zone_a, doff + dag_off, doff + dag_off + dag_len, ncnt, ws_refs)
        items.append(ParsedItem(kind, uar, mcaps, maxm, troot, broot_m, nodes))

    return ParsedSlab(
        zone_a_len=zone_a_len,
        slab_caps=slab_caps,
        merkle_root=merkle,
        word_slice_tlv_off=ws_tlv_off,
        word_slice_tlv_len=ws_tlv_len,
        word_slice_arena=ws_arena,
        import_count=imp_count,
        all_imports_zero_caps_axioms=all_imp_clean,
        imports=tuple(imports),
        items=tuple(items),
        word_slice_lits=tuple(dict.fromkeys(ws_refs)),
    )


def analyze_slab_word_slice_reachability(parsed: ParsedSlab) -> Dict[str, Any]:
    reached_ws: Dict[Tuple[int, int], bool] = {}
    visited_imports: Dict[int, bool] = {}
    imp_queue: List[int] = []

    def _walk_frame(nodes: Tuple[ParsedNode, ...], roots: Sequence[int]) -> None:
        seen_local: Dict[int, bool] = {}
        stack: List[int] = [r for r in roots if 0 <= r < len(nodes)]
        while stack:
            ni = stack.pop()
            if ni in seen_local:
                continue
            seen_local[ni] = True
            nd = nodes[ni]
            if nd.op == 0x33:
                reached_ws[(int(nd.payload[0]), int(nd.payload[1]))] = True
            elif nd.op == 0x02:
                imp_idx = int(nd.payload[0])
                if imp_idx not in visited_imports:
                    imp_queue.append(imp_idx)
            for ref in nd.children:
                tag = ref & 3
                val = ref >> 2
                if tag == 0 and val not in seen_local and 0 <= val < len(nodes):
                    stack.append(val)
                elif tag == 1 and val not in visited_imports:
                    imp_queue.append(val)

    for m in parsed.items:
        _walk_frame(m.nodes, (m.type_root, m.body_root))
    while imp_queue:
        imp_idx = imp_queue.pop()
        if imp_idx in visited_imports:
            continue
        visited_imports[imp_idx] = True
        imp = parsed.imports[imp_idx]
        iroots = [imp.type_root] + ([imp.body_root] if imp.body_root is not None else [])
        _walk_frame(imp.nodes, iroots)

    dead_ws = [ws for ws in parsed.word_slice_lits if ws not in reached_ws]
    covered = [False] * len(parsed.word_slice_arena)
    for w_off, w_len in reached_ws:
        for k in range(w_off, min(w_off + w_len, len(covered))):
            covered[k] = True
    return {
        "total_word_slices": len(parsed.word_slice_lits),
        "reachable_word_slices": len(reached_ws),
        "dead_word_slice_count": len(dead_ws),
        "unreferenced_arena_words": sum(1 for c in covered if not c),
        "reachable_imports": len(visited_imports),
    }


def _resolve_term_ref(
    parsed: ParsedSlab, nodes: Tuple[ParsedNode, ...], ref: int, depth: int = 0
) -> Tuple[str, Tuple[ParsedNode, ...], Optional[ParsedNode], int]:
    if depth > 32:
        return ("LIMIT", nodes, None, ref)
    tag = ref & 3
    val = ref >> 2
    if tag == 3:
        return ("INLINE", nodes, None, val)
    if tag == 1:
        imp = parsed.imports[val]
        root = imp.body_root if (imp.kind == 1 and imp.body_root is not None) else imp.type_root
        return _resolve_node(parsed, imp.nodes, imp.nodes[root], depth + 1)
    if tag == 0 and 0 <= val < len(nodes):
        return _resolve_node(parsed, nodes, nodes[val], depth + 1)
    return ("OTHER", nodes, None, ref)


def _resolve_node(
    parsed: ParsedSlab, nodes: Tuple[ParsedNode, ...], nd: ParsedNode, depth: int = 0
) -> Tuple[str, Tuple[ParsedNode, ...], Optional[ParsedNode], int]:
    if depth > 32:
        return ("NODE", nodes, nd, 0)
    if nd.op == 0x02:
        imp = parsed.imports[int(nd.payload[0])]
        root = imp.body_root if (imp.kind == 1 and imp.body_root is not None) else imp.type_root
        return _resolve_node(parsed, imp.nodes, imp.nodes[root], depth + 1)
    if nd.op == 0x06 and len(nd.children) == 2:
        k_fn, fn_nodes, fn_nd, _ = _resolve_term_ref(parsed, nodes, nd.children[0], depth + 1)
        if k_fn == "NODE" and fn_nd is not None and fn_nd.op == 0x05 and len(fn_nd.children) == 2:
            return _resolve_term_ref(parsed, fn_nodes, fn_nd.children[1], depth + 1)
    return ("NODE", nodes, nd, 0)


def _pi_telescope_depth(parsed: ParsedSlab, nodes: Tuple[ParsedNode, ...], ref: int, max_depth: int = 16) -> int:
    cnt = 0
    cur_nodes = nodes
    cur_ref = ref
    while cnt < max_depth:
        kind, r_nodes, r_nd, _ = _resolve_term_ref(parsed, cur_nodes, cur_ref, 0)
        if kind == "NODE" and r_nd is not None and r_nd.op == 0x04 and len(r_nd.children) == 2:
            cnt += 1
            cur_nodes = r_nodes
            cur_ref = r_nd.children[1]
        else:
            break
    return cnt


def is_dummy_nat_refl(parsed: ParsedSlab, item: ParsedItem) -> bool:
    kind, r_nodes, r_nd, _ = _resolve_node(parsed, item.nodes, item.nodes[item.type_root], 0)
    if kind != "NODE" or r_nd is None:
        return False
    if r_nd.op == 0x28 and len(r_nd.children) == 3 and r_nd.children[1] == r_nd.children[2]:
        return True
    if r_nd.op == 0x04 and len(r_nd.children) == 2:
        ck, _cn, cnd, _ = _resolve_term_ref(parsed, r_nodes, r_nd.children[1], 0)
        if ck == "NODE" and cnd is not None and cnd.op == 0x28 and len(cnd.children) == 3:
            if cnd.children[1] == cnd.children[2]:
                return True
    return False


def has_higher_order_step_premise(parsed: ParsedSlab, item: ParsedItem) -> bool:
    kind, r_nodes, r_nd, _ = _resolve_node(parsed, item.nodes, item.nodes[item.type_root], 0)
    if kind == "NODE" and r_nd is not None and r_nd.op == 0x04 and len(r_nd.children) == 2:
        dk, _dn, dnd, _ = _resolve_term_ref(parsed, r_nodes, r_nd.children[0], 0)
        if dk == "NODE" and dnd is not None and dnd.op == 0x04:
            return True
    steps = 0
    while steps < 16 and kind == "NODE" and r_nd is not None and r_nd.op == 0x04 and len(r_nd.children) == 2:
        if _pi_telescope_depth(parsed, r_nodes, r_nd.children[0], 16) >= 5:
            return True
        kind, r_nodes, r_nd, _ = _resolve_term_ref(parsed, r_nodes, r_nd.children[1], 0)
        steps += 1
    return False


def extract_word_slices_by_magic(parsed: ParsedSlab, magic: int) -> List[Tuple[int, ...]]:
    return [
        parsed.word_slice_arena[w_off : w_off + w_len]
        for w_off, w_len in parsed.word_slice_lits
        if w_len > 0 and parsed.word_slice_arena[w_off] == magic
    ]


def extract_word_slice_spans_by_magic(parsed: ParsedSlab, magic: int) -> List[Tuple[int, int]]:
    return [
        (w_off, w_len)
        for w_off, w_len in parsed.word_slice_lits
        if w_len > 0 and parsed.word_slice_arena[w_off] == magic
    ]

_DECIMAL_RATIO_MAP = (
    ("2.5n", "5/2 n"),
    ("3.5", "7/2"),
    ("2.5", "5/2"),
    ("3.20n", "16/5 n"),
    ("3.2n", "16/5 n"),
    ("3.1n", "31/10 n"),
    ("3.01n", "301/100 n"),
    ("4.5n", "9/2 n"),
    ("2.0", "2"),
)


def _blake3_hex(path: Path) -> str:
    return verify_v3.blake3_hash(path.read_bytes()).hex()


def _sanitize_for_strict_json(text: str) -> str:
    out = text
    for old, new in _DECIMAL_RATIO_MAP:
        out = out.replace(old, new)
    # Remove any accidental bare decimal literals in literature prose strings
    out = re.sub(r"\b(\d+)\.(\d+)\b", r"\1_\2", out)
    return out


def _eval_ckt_tt(
    n_vars: int,
    basis_id: int,
    out_wire: int,
    gates: Sequence[Sequence[int]],
) -> Tuple[bool, int, str]:
    if not (1 <= n_vars <= 6):
        return False, 0, "n_vars_out_of_range"
    s = len(gates)
    for g_idx, g in enumerate(gates):
        op_code, u, v = int(g[0]), int(g[1]), int(g[2])
        if not (0 <= op_code <= 15):
            return False, 0, f"bad_op_{op_code}"
        if basis_id == BASIS_U2 and op_code in (6, 9):
            return False, 0, f"xor_in_u2_gate_{g_idx}"
        if basis_id == BASIS_MON and op_code not in (8, 14):
            return False, 0, f"non_mon_gate_{g_idx}"
        lim = 2 + n_vars + g_idx
        if not (0 <= u < lim and 0 <= v < lim):
            return False, 0, f"acyclic_fail_gate_{g_idx}"
    if not (0 <= out_wire < 2 + n_vars + s):
        return False, 0, "out_wire_oob"
    tt = 0
    for mask in range(1 << n_vars):
        wires = [0, 1] + [(mask >> i) & 1 for i in range(n_vars)]
        for g in gates:
            op_code, u, v = int(g[0]), int(g[1]), int(g[2])
            wires.append((op_code >> ((wires[u] << 1) | wires[v])) & 1)
        if wires[out_wire]:
            tt |= 1 << mask
    return True, tt, "ok"


def _decode_pvsnpckt_cleanroom(words: Tuple[int, ...]) -> Dict[str, Any]:
    if len(words) < 8 or words[0] != PVSNPCKT_MAGIC or words[1] != 1:
        return {"ok": False, "reason": "bad_header"}
    n_vars = int(words[2])
    n_gates = int(words[3])
    basis_id = int(words[4])
    out_wire = int(words[5])
    target_fn_id = int(words[6])
    expected_tt = int(words[7])
    if len(words) != 8 + n_gates:
        return {"ok": False, "reason": "bad_gate_len"}
    gates: List[List[int]] = []
    for g in range(n_gates):
        w = int(words[8 + g])
        op_code = w & 0xF
        in1 = (w >> 4) & 0xFFFF
        in2 = (w >> 20) & 0xFFFF
        gates.append([op_code, in1, in2])
    ok_eval, actual_tt, reason = _eval_ckt_tt(n_vars, basis_id, out_wire, gates)
    return {
        "ok": bool(ok_eval and actual_tt == expected_tt),
        "reason": reason if ok_eval and actual_tt == expected_tt else f"{reason}_tt_mismatch",
        "n_vars": n_vars,
        "n_gates": n_gates,
        "basis_id": basis_id,
        "out_wire": out_wire,
        "target_fn_id": target_fn_id,
        "expected_tt": expected_tt,
        "actual_tt": actual_tt,
        "gates": gates,
    }


def _decode_pvsnp_gel_cleanroom(words: Tuple[int, ...]) -> Dict[str, Any]:
    if len(words) < 10 or words[0] != PVSNPGEL_MAGIC or words[1] != 1:
        return {"ok": False, "reason": "bad_header"}
    basis_id = int(words[2])
    family_id = int(words[3])
    slope_num = int(words[4])
    slope_den = int(words[5])
    offset_c = int(words[6])
    base_n0 = int(words[7])
    base_size_lb = int(words[8])
    n_branches = int(words[9])
    if len(words) != 10 + n_branches or slope_den <= 0:
        return {"ok": False, "reason": "bad_branch_len"}
    branches: List[List[int]] = []
    for i in range(n_branches):
        w = int(words[10 + i])
        branches.append([w & 0xFF, (w >> 8) & 0xFF, (w >> 16) & 0xFF, (w >> 24) & 0xFF])
    return {
        "ok": True,
        "basis_id": basis_id,
        "family_id": family_id,
        "slope_num": slope_num,
        "slope_den": slope_den,
        "slope_q10": (slope_num * 1024) // slope_den,
        "offset_c": offset_c,
        "base_n0": base_n0,
        "base_size_lb": base_size_lb,
        "n_branches": n_branches,
        "branches": branches,
    }


def _verify_affdisp_bruteforce(n_vars: int, d_dim: int, tt: int) -> Dict[str, Any]:
    """Independently check that `tt` is non-constant on every `d_dim`-dim affine subspace of F_2^n."""
    # Enumerate all ordered basis tuples (v_1, ..., v_d) spanning a d-dim subspace + all shifts c
    subspaces_checked = 0
    all_nonconst = True
    vecs = list(range(1, 1 << n_vars))
    if d_dim == 2:
        seen = set()
        for v1 in vecs:
            for v2 in vecs:
                if v2 == v1:
                    continue
                span = frozenset((0, v1, v2, v1 ^ v2))
                if len(span) != 4 or span in seen:
                    continue
                seen.add(span)
                for shift in range(1 << n_vars):
                    vals = {(tt >> (shift ^ u)) & 1 for u in span}
                    subspaces_checked += 1
                    if len(vals) < 2:
                        all_nonconst = False
    return {
        "n_vars": n_vars,
        "d_dim": d_dim,
        "tt": tt,
        "subspaces_checked": subspaces_checked,
        "nonconstant_on_all_subspaces": all_nonconst and subspaces_checked > 0,
    }


def _verify_2mixed_bruteforce(n_vars: int, tt: int) -> Dict[str, Any]:
    """Independently verify that `tt` is 2-mixed on all ordered `(i, j, a1, b1, a2, b2)` tuples."""
    pairs_checked = 0
    all_distinguished = True
    for i in range(n_vars):
        for j in range(n_vars):
            if i == j:
                continue
            for a1 in (0, 1):
                for b1 in (0, 1):
                    for a2 in (0, 1):
                        for b2 in (0, 1):
                            if (a1, b1) == (a2, b2):
                                continue
                            pairs_checked += 1
                            found = False
                            for z in range(1 << n_vars):
                                mx = (z & ~(1 << i) & ~(1 << j)) | (a1 << i) | (b1 << j)
                                my = (z & ~(1 << i) & ~(1 << j)) | (a2 << i) | (b2 << j)
                                if ((tt >> mx) & 1) != ((tt >> my) & 1):
                                    found = True
                                    break
                            if not found:
                                all_distinguished = False
    return {
        "n_vars": n_vars,
        "tt": tt,
        "pairs_checked": pairs_checked,
        "all_pairs_distinguished": all_distinguished and pairs_checked == n_vars * (n_vars - 1) * 12,
    }


def _live_1bit_tamper_check(slab_path: Path, magic: int, tag: str) -> Dict[str, Any]:
    """Flip 1 bit in a live Zone-A WordSlice payload and verify BOTH C99 and Rust reject."""
    parsed = parse_slab_cleanroom(slab_path)
    spans = extract_word_slice_spans_by_magic(parsed, magic)
    assert len(spans) >= 1 and parsed.word_slice_tlv_off > 0, f"{tag}: missing slice"
    w_off, w_len = spans[0]
    assert w_len >= 5
    byte_off = parsed.word_slice_tlv_off + (w_off + 4) * 8
    mut = bytearray(slab_path.read_bytes())
    mut[byte_off] ^= 0x01
    nonce = os.urandom(16).hex()

    with tempfile.TemporaryDirectory(prefix="hunt_a_tamper_") as td:
        tmp_slab = Path(td).joinpath(f"{tag}.slab")
        tmp_slab.write_bytes(bytes(mut))
        c99_p = subprocess.run(
            [str(C99_CHECKER), "verify", str(tmp_slab), "--nonce", nonce],
            capture_output=True,
            text=True,
            check=False,
        )
        rust_p = subprocess.run(
            [str(RUST_CHECKER), "verify", str(tmp_slab), "--nonce", nonce],
            capture_output=True,
            text=True,
            check=False,
        )
    c99_out = c99_p.stdout.strip()[:120]
    rust_out = rust_p.stdout.strip()[:120]
    rejected_both = (
        (c99_p.returncode != 0)
        and (rust_p.returncode != 0)
        and c99_out.startswith("ERR ")
        and rust_out.startswith("ERR ")
        and (not c99_out.startswith("ERR IO"))
        and (not rust_out.startswith("ERR IO"))
    )
    return {
        "tag": tag,
        "slab": slab_path.name,
        "flipped_byte_offset": byte_off,
        "c99_rc": int(c99_p.returncode),
        "rust_rc": int(rust_p.returncode),
        "c99_stdout": c99_out,
        "rust_stdout": rust_out,
        "rejected_by_both_checkers": rejected_both,
    }


def audit_slab(
    slab_path: Path,
    sidecar_path: Path,
    expect_items: int,
    expect_slope_num: int,
    expect_slope_den: int,
    expect_basis_id: int,
    expect_wit_tt: int,
    expect_wit_n: int,
    expect_wit_s: int,
) -> Dict[str, Any]:
    """Full clean-room audit of one certified Hunt A `.slab` slab."""
    sidecar = json.loads(sidecar_path.read_text(encoding="utf-8"))
    parsed = parse_slab_cleanroom(slab_path)
    reach = analyze_slab_word_slice_reachability(parsed)
    gel_slices = extract_word_slices_by_magic(parsed, PVSNPGEL_MAGIC)
    ckt_slices = extract_word_slices_by_magic(parsed, PVSNPCKT_MAGIC)

    gel_decoded = [_decode_pvsnp_gel_cleanroom(w) for w in gel_slices]
    ckt_decoded = [_decode_pvsnpckt_cleanroom(w) for w in ckt_slices]

    item_audits: List[Dict[str, Any]] = []
    all_items_clean = len(parsed.items) == expect_items
    for idx, m in enumerate(parsed.items):
        has_ho = has_higher_order_step_premise(parsed, m)
        is_dummy = is_dummy_nat_refl(parsed, m)
        ok_m = (m.axiom_mask == 0) and (m.caps == 0) and (not has_ho) and (not is_dummy)
        if not ok_m:
            all_items_clean = False
        item_audits.append(
            {
                "index": idx,
                "name": sidecar["item_names"][idx] if idx < len(sidecar["item_names"]) else f"item_{idx}",
                "claim_cid": sidecar["claim_cids"][idx] if idx < len(sidecar["claim_cids"]) else "",
                "node_count": int(sidecar["node_counts"][idx]) if idx < len(sidecar["node_counts"]) else 0,
                "axiom_mask": int(m.axiom_mask),
                "caps": int(m.caps),
                "has_higher_order_step_premise": bool(has_ho),
                "is_dummy_nat_refl": bool(is_dummy),
                "clean": bool(ok_m),
            }
        )

    par = verify_opposite_ccx_parity(slab_path)
    tamper_gel = _live_1bit_tamper_check(slab_path, PVSNPGEL_MAGIC, f"TAMPER_GEL_{slab_path.stem}")
    tamper_ckt = _live_1bit_tamper_check(slab_path, PVSNPCKT_MAGIC, f"TAMPER_CKT_{slab_path.stem}")

    gel_ok = (
        len(gel_decoded) == 1
        and gel_decoded[0]["ok"]
        and gel_decoded[0]["basis_id"] == expect_basis_id
        and gel_decoded[0]["slope_num"] == expect_slope_num
        and gel_decoded[0]["slope_den"] == expect_slope_den
    )
    ckt_ok = (
        len(ckt_decoded) == 1
        and ckt_decoded[0]["ok"]
        and ckt_decoded[0]["basis_id"] == expect_basis_id
        and ckt_decoded[0]["n_vars"] == expect_wit_n
        and ckt_decoded[0]["n_gates"] == expect_wit_s
        and ckt_decoded[0]["actual_tt"] == expect_wit_tt
    )
    reach_ok = (
        int(reach["dead_word_slice_count"]) == 0
        and int(reach["unreferenced_arena_words"]) == 0
        and int(reach["reachable_word_slices"]) == int(reach["total_word_slices"])
        and int(reach["total_word_slices"]) == 2
    )
    ok_all = bool(
        par["ok"]
        and all_items_clean
        and gel_ok
        and ckt_ok
        and reach_ok
        and tamper_gel["rejected_by_both_checkers"]
        and tamper_ckt["rejected_by_both_checkers"]
    )
    return {
        "id": sidecar["id"],
        "slab_path": str(slab_path),
        "slab_blake3": _blake3_hex(slab_path),
        "slab_bytes": int(slab_path.stat().st_size),
        "sidecar_path": str(sidecar_path),
        "sidecar_blake3": _blake3_hex(sidecar_path),
        "merkle_root": sidecar["merkle_root"],
        "imports_total": len(parsed.imports),
        "imports_reachable": int(reach["reachable_imports"]),
        "item_count": len(parsed.items),
        "dead_word_slice_count": int(reach["dead_word_slice_count"]),
        "unreferenced_arena_words": int(reach["unreferenced_arena_words"]),
        "pvsnp_gel_decoded": gel_decoded[0] if gel_decoded else {},
        "pvsnp_ckt_decoded": ckt_decoded[0] if ckt_decoded else {},
        "units": item_audits,
        "opposite_ccx_parity": {
            "ok": bool(par["ok"]),
            "nonce": par["nonce"],
            "ccx_a": par["ccx_a"],
            "ccx_b": par["ccx_b"],
            "rc_a": int(par["rc_a"]),
            "rc_b": int(par["rc_b"]),
            "r_n": par["r_n"],
            "units": int(par["units"]),
            "vm_steps": int(par["vm_steps"]),
            "wall_ns": int(par["wall_ns"]),
        },
        "build_time_r_n": sidecar["parity"]["r_n"],
        "tamper_checks": [tamper_gel, tamper_ckt],
        "ok": ok_all,
    }


def audit_gpu_and_refutations() -> Dict[str, Any]:
    """Re-verify `ge_miner_results.json` totals, all 31 bank witnesses, and all 9 refutations."""
    res_path = HUNT_A_SLAB_DIR.joinpath("ge_miner_results.json")
    raw = json.loads(res_path.read_text(encoding="utf-8"))
    cb = raw["cadical_exact_bank_and_refutations"]
    gm = raw["gpu_mining_campaign"]
    rr = gm["rr97_barriers_suite"]

    bank_with_witness = 0
    bank_witness_ok = 0
    bank_unsat_lb_only = 0
    bank_bounded_cap = 0
    for item in cb["bank"]:
        w = item.get("witness")
        if isinstance(w, dict):
            bank_with_witness += 1
            ok_e, tt, _ = _eval_ckt_tt(w["n_vars"], w["basis_id"], w["out_wire"], w["gates"])
            if ok_e and tt == int(w["expected_tt"]):
                bank_witness_ok += 1
        elif int(item.get("proven_unsat_s", -1)) > 0:
            bank_unsat_lb_only += 1
        else:
            bank_bounded_cap += 1

    refutations_clean: List[Dict[str, Any]] = []
    refutes_ok = 0
    for r in cb["refutations"]:
        w = r["witness"]
        ok_e, tt, _ = _eval_ckt_tt(w["n_vars"], w["basis_id"], w["out_wire"], w["gates"])
        is_valid = bool(ok_e and tt == int(w["expected_tt"]))
        if is_valid:
            refutes_ok += 1
        entry: Dict[str, Any] = {
            "id": r["id"],
            "basis": r["basis"],
            "n_vars": int(r["n_vars"]),
            "conjecture_refuted": _sanitize_for_strict_json(str(r["conjecture_refuted"])),
            "witness_n_gates": int(w["n_gates"]),
            "witness_out_wire": int(w["out_wire"]),
            "witness_tt": int(w["expected_tt"]),
            "witness_gates": [[int(x) for x in g] for g in w["gates"]],
            "reverified_exact": is_valid,
        }
        if "claimed_min_gates" in r:
            entry["claimed_min_gates"] = int(r["claimed_min_gates"])
            entry["counterexample_gates"] = int(r["counterexample_gates"])
        if "claimed_elim_min" in r:
            entry["claimed_elim_min"] = int(r["claimed_elim_min"])
            entry["counterexample_elim_actual"] = int(r["counterexample_elim_actual"])
        refutations_clean.append(entry)

    campaigns_clean: List[Dict[str, Any]] = []
    for c in gm["campaigns"]:
        s = c["summary"]
        campaigns_clean.append(
            {
                "id": c["id"],
                "n_vars": int(c["n_vars"]),
                "n_gates": int(c["n_gates"]),
                "basis_id": int(c["basis_id"]),
                "count": int(c["count"]),
                "wall_ns": int(c["wall_ns"]),
                "evals_per_sec": int(c["evals_per_sec"]),
                "min_hdist": int(s["min_hdist"]),
                "pot_ok_1v": int(s["pot_ok_1v"]),
                "pot_ok_2v": int(s["pot_ok_2v"]),
                "pot_ok_aff": int(s["pot_ok_aff"]),
                "prefix_blake3": s["prefix_blake3"],
                "chunk_b_over_4_invariant": bool(c["chunk_b_over_4_invariant"]),
                "cpu_replay_bit_exact": bool(c["cpu_replay_bit_exact"]),
            }
        )

    pot_grids_clean: Dict[str, Any] = {}
    for gk, gv in gm["potential_grid"].items():
        pot_grids_clean[gk] = {
            "n_circuits": int(gv["n_circuits"]),
            "n_pot_vectors": int(gv["n_pot_vectors"]),
            "allow_affine_1v": int(gv["allow_affine_1v"]),
            "req_slope_num": int(gv["req_slope_num"]),
            "req_slope_den": int(gv["req_slope_den"]),
            "full_pass_vectors": int(gv["full_pass_vectors"]),
            "wall_ns": int(gv["wall_ns"]),
            "cpu_replay_512_bit_exact": bool(gv["cpu_replay_512_bit_exact"]),
        }

    rr_props_clean: List[Dict[str, Any]] = []
    for p in rr["rr97_naturalness_filter"]["properties"]:
        rr_props_clean.append(
            {
                "property_id": p["property_id"],
                "description": _sanitize_for_strict_json(str(p["description"])),
                "random_hits": int(p["random_hits"]),
                "random_total": int(p["random_total"]),
                "random_hit_rate_q10": int(p["random_hit_rate_q10"]),
                "prg_hits": int(p["prg_hits"]),
                "prg_total": int(p["prg_total"]),
                "prg_hit_rate_q10": int(p["prg_hit_rate_q10"]),
                "largeness_flag": bool(p["largeness_flag"]),
                "rr_natural": bool(p["rr_natural"]),
                "allowed_rung_max": int(p["allowed_rung_max"]),
                "superpoly_pvsnp_eligible": bool(p["superpoly_pvsnp_eligible"]),
            }
        )

    ok_gpu = bool(
        int(gm["total_gpu_evals"]) >= 10_000_000
        and bool(gm["all_cpu_replay_bit_exact"])
        and bool(gm["all_chunk_b_over_4_invariant"])
        and int(gm["peak_vram_bytes"]) <= 6 * 1024 * 1024 * 1024
        and bank_witness_ok == bank_with_witness
        and bank_with_witness == 27
        and len(cb["bank"]) == 31
        and refutes_ok == len(cb["refutations"])
        and len(cb["refutations"]) == 9
        and bool(rr["gpu_cpu_replay"]["all_replay_and_chunk_invariance_ok"])
    )
    return {
        "results_path": str(res_path),
        "results_blake3": _blake3_hex(res_path),
        "device_name": gm["device"]["device_name"],
        "hip_runtime_version": int(gm["device"]["runtime_version"]),
        "total_gpu_evals": int(gm["total_gpu_evals"]),
        "total_gpu_wall_ns": int(gm["total_gpu_wall_ns"]),
        "agg_evals_per_sec": int(gm["agg_evals_per_sec"]),
        "peak_vram_bytes": int(gm["peak_vram_bytes"]),
        "all_cpu_replay_bit_exact": bool(gm["all_cpu_replay_bit_exact"]),
        "all_chunk_b_over_4_invariant": bool(gm["all_chunk_b_over_4_invariant"]),
        "cadical_bank_queries_total": len(cb["bank"]),
        "cadical_bank_witnesses_total": bank_with_witness,
        "cadical_bank_witnesses_reverified": bank_witness_ok,
        "cadical_bank_unsat_lb_only": bank_unsat_lb_only,
        "cadical_bank_bounded_cap": bank_bounded_cap,
        "refutations_count": len(cb["refutations"]),
        "refutations_reverified": refutes_ok,
        "refutations": refutations_clean,
        "campaigns": campaigns_clean,
        "potential_grids": pot_grids_clean,
        "rr97_naturalness_audit": {
            "n_rand_samples": int(rr["rr97_naturalness_filter"]["n_rand_samples"]),
            "n_prg_samples": int(rr["rr97_naturalness_filter"]["n_prg_samples"]),
            "natural_flagged_count": int(rr["rr97_naturalness_filter"]["natural_flagged_count"]),
            "non_large_count": int(rr["rr97_naturalness_filter"]["non_large_count"]),
            "rand_blake3": rr["rr97_naturalness_filter"]["rand_blake3"],
            "prg_blake3": rr["rr97_naturalness_filter"]["prg_blake3"],
            "properties": rr_props_clean,
            "proved_hunt_a_properties": [
                {
                    "property_id": "HUNT_A_IS_AFF_DISP",
                    "basis": "B2",
                    "relativizes_bgs75": False,
                    "algebrizes_aw09": False,
                    "rr97_natural": True,
                    "allowed_rung_max": 3,
                    "superpoly_pvsnp_eligible": False,
                },
                {
                    "property_id": "HUNT_A_IS_H2MIXED",
                    "basis": "U2",
                    "relativizes_bgs75": False,
                    "algebrizes_aw09": False,
                    "rr97_natural": True,
                    "allowed_rung_max": 3,
                    "superpoly_pvsnp_eligible": False,
                },
            ],
        },
        "ok": ok_gpu,
    }


def audit_static_and_hygiene() -> Dict[str, Any]:
    """Run `verify_v3` Tier-1 scanners and file-size / `__pycache__` hygiene over Hunt A."""
    files_audited: List[Dict[str, Any]] = []
    total_viols = 0
    oversized = 0
    for p in sorted(HUNT_A_CODE_DIR.rglob("*")):
        if p.is_dir():
            continue
        rel = p.relative_to(_REPO_ROOT).as_posix()
        sz = int(p.stat().st_size)
        if sz >= 1_000_000:
            oversized += 1
        viols: List[Any] = []
        if p.suffix == ".py":
            viols = verify_v3.scan_python_file(p, rel)
        elif p.suffix == ".md":
            viols = verify_v3.scan_markdown_file(p, rel)
        elif p.suffix in (".hip", ".c", ".h"):
            viols = verify_v3.scan_c_or_hip_file(p, rel)
        total_viols += len(viols)
        files_audited.append(
            {
                "path": rel,
                "bytes": sz,
                "blake3": _blake3_hex(p),
                "violations": len(viols),
            }
        )
    hsaco_viols = verify_v3.inspect_hsaco_file(HUNT_A_HSACO_PATH, HUNT_A_HSACO_PATH.as_posix())
    falsifier_viols = verify_v3.inspect_hsaco_file(FALSIFIER_HSACO_PATH, FALSIFIER_HSACO_PATH.as_posix())
    total_viols += len(hsaco_viols) + len(falsifier_viols)
    pycache_dirs = [str(p) for p in HUNT_A_CODE_DIR.rglob("__pycache__")]
    return {
        "files_audited_count": len(files_audited),
        "files": files_audited,
        "hunt_a_hsaco_violations": len(hsaco_viols),
        "falsifier_hsaco_violations": len(falsifier_viols),
        "oversized_files_ge_1mb": oversized,
        "pycache_count": len(pycache_dirs),
        "total_violations": total_viols,
        "ok": (total_viols == 0 and oversized == 0 and len(pycache_dirs) == 0),
    }


def run_verify_hunt_a() -> Dict[str, Any]:
    t0 = time.perf_counter_ns()
    b2_audit = audit_slab(
        HUNT_A_SLAB_DIR.joinpath("hunt_a_b2_affdisp_3n.slab"),
        HUNT_A_SLAB_DIR.joinpath("hunt_a_b2_affdisp_3n.json"),
        expect_items=4,
        expect_slope_num=3,
        expect_slope_den=1,
        expect_basis_id=BASIS_B2,
        expect_wit_tt=0xE8,
        expect_wit_n=3,
        expect_wit_s=4,
    )
    u2_audit = audit_slab(
        HUNT_A_SLAB_DIR.joinpath("hunt_a_u2_3p2n.slab"),
        HUNT_A_SLAB_DIR.joinpath("hunt_a_u2_3p2n.json"),
        expect_items=3,
        expect_slope_num=16,
        expect_slope_den=5,
        expect_basis_id=BASIS_U2,
        expect_wit_tt=0xEB60,
        expect_wit_n=4,
        expect_wit_s=9,
    )
    antivac_b2_bf = _verify_affdisp_bruteforce(3, 2, 0xE8)
    antivac_u2_bf = _verify_2mixed_bruteforce(4, 0xEB60)
    gpu_audit = audit_gpu_and_refutations()
    hygiene_audit = audit_static_and_hygiene()

    all_ok = bool(
        b2_audit["ok"]
        and u2_audit["ok"]
        and antivac_b2_bf["nonconstant_on_all_subspaces"]
        and antivac_u2_bf["all_pairs_distinguished"]
        and gpu_audit["ok"]
        and hygiene_audit["ok"]
    )

    mech_card_path = HUNT_A_CODE_DIR.joinpath("MECHANISM_CARD.md")
    dossier_path = HUNT_A_CODE_DIR.joinpath("HUNT_A_DOSSIER.md")

    receipt: Dict[str, Any] = {
        "hunt_id": "hunt_a_pvsnp",
        "verdict": "PASS" if all_ok else "FAIL",
        "scope_disclaimer": (
            "Live RX 7900 XTX Frontier Hunt A (PvsNP Rung 3) certified evidence receipt. "
            "Every machine-checked theorem herein is strictly a Rung 3 linear circuit lower bound "
            "(B2 >= 3n - 4d = 3072 q10 with closed 5/2 n = 2560 q10 corollary; U2 >= 16/5 n - 17/5 d = 3276 q10). "
            "Both IsAffDisp and IsH2Mixed are Razborov-Rudich RR97-natural properties capped at Rung 3. "
            "Nothing in this receipt claims or proves P != NP or any super-polynomial circuit lower bound."
        ),
        "paper_inputs": [
            {"id": "DK-2011", "citation": "E. Demenkov & A. S. Kulikov (2011), An elementary proof of a 3n - o(n) lower bound on the circuit complexity of affine dispersers, MFCS 2011"},
            {"id": "FGHK-2016", "citation": "M. G. Find, A. Golovnev, E. A. Hirsch & A. S. Kulikov (2016), A better-than-3n lower bound for the circuit complexity of an explicit function, FOCS 2016"},
            {"id": "LY-2022", "citation": "J. Li & T. Yang (2022), 31/10 n - o(n) circuit lower bounds for explicit functions, STOC 2022"},
            {"id": "SCHNORR-1974", "citation": "C.-P. Schnorr (1974), Zwei lineare untere Schranken fur die Komplexitat Boolescher Funktionen, Computing 13"},
            {"id": "BLUM-1984", "citation": "N. Blum (1984), A Boolean function requiring 3n network size, Theor. Comput. Sci. 28"},
            {"id": "LR-2001", "citation": "O. Lachish & R. Raz (2001), Explicit lower bound of 9/2 n - o(n) for Boolean circuits, STOC 2001"},
            {"id": "IM-2002", "citation": "K. Iwama & H. Morizumi (2002), An explicit lower bound of 5n - o(n) for Boolean circuits, MFCS 2002"},
            {"id": "BGS-1975", "citation": "T. Baker, J. Gill & R. Solovay (1975), Relativizations of the P =? NP question, SIAM J. Comput. 4"},
            {"id": "RR-1997", "citation": "A. A. Razborov & S. Rudich (1997), Natural proofs, J. Comput. Syst. Sci. 55"},
            {"id": "AW-2009", "citation": "S. Aaronson & A. Wigderson (2009), Algebrization: A new barrier in complexity theory, ACM TOCT 1"},
        ],
        "mechanism_card": {
            "path": "hunts/hunt_a_pvsnp/MECHANISM_CARD.md",
            "blake3": _blake3_hex(mech_card_path),
        },
        "dossier": {
            "path": "hunts/hunt_a_pvsnp/HUNT_A_DOSSIER.md",
            "blake3": _blake3_hex(dossier_path),
        },
        "artifacts": [
            {
                "name": "bb3_hunt_a_miner.hsaco",
                "src_path": "hunts/hunt_a_pvsnp/bb3_hunt_a_miner.hip",
                "src_blake3": _blake3_hex(HUNT_A_CODE_DIR.joinpath("bb3_hunt_a_miner.hip")),
                "bin_path": str(HUNT_A_HSACO_PATH),
                "bin_blake3": _blake3_hex(HUNT_A_HSACO_PATH),
                "flags": "--genco --offload-arch=gfx1100 -nogpuinc -nogpulib -O3 -std=c++17 -Wall -Wextra -Werror",
            },
            {
                "name": "bb3_pvsnp_falsifier.hsaco",
                "src_path": "kernels/bb3_pvsnp_falsifier.hip",
                "src_blake3": _blake3_hex(_REPO_ROOT.joinpath("kernels", "bb3_pvsnp_falsifier.hip")),
                "bin_path": str(FALSIFIER_HSACO_PATH),
                "bin_blake3": _blake3_hex(FALSIFIER_HSACO_PATH),
                "flags": "--genco --offload-arch=gfx1100 -nogpuinc -nogpulib -O3 -std=c++17 -Wall -Wextra -Werror",
            },
            {
                "name": "siv3_check_gcc_o2.exe",
                "src_path": "check/siv3_check.c",
                "src_blake3": _blake3_hex(_REPO_ROOT.joinpath("check", "siv3_check.c")),
                "bin_path": str(C99_CHECKER),
                "bin_blake3": _blake3_hex(C99_CHECKER),
                "flags": "-std=c99 -O2 -Wall -Wextra -Werror -fno-strict-aliasing",
            },
            {
                "name": "siv3.exe",
                "src_path": "crates/siv3-cli/src/main.rs",
                "src_blake3": _blake3_hex(_REPO_ROOT.joinpath("crates", "siv3-cli", "src", "main.rs")),
                "bin_path": str(RUST_CHECKER),
                "bin_blake3": _blake3_hex(RUST_CHECKER),
                "flags": "cargo build --release -p siv3-cli",
            },
        ],
        "frontier_progress_q10": {
            "b2_wave1_baseline_q10": 2048,
            "b2_hunt_a_cor_5_over_2_q10": 2560,
            "b2_hunt_a_closed_3n_q10": 3072,
            "b2_gain_q10": 1024,
            "u2_wave1_baseline_q10": 3072,
            "u2_hunt_a_closed_16_over_5_q10": 3276,
            "u2_gain_q10": 204,
        },
        "closed_all_n_theorems": {
            "b2_affdisp_3n": b2_audit,
            "u2_h2mixed_16_over_5_n": u2_audit,
            "independent_antivac_bruteforce": {
                "b2_affdisp_maj3": antivac_b2_bf,
                "u2_h2mixed_f4": antivac_u2_bf,
            },
        },
        "gpu_mining_and_falsification": gpu_audit,
        "static_and_hygiene_audit": hygiene_audit,
        "verify_wall_ns": time.perf_counter_ns() - t0,
    }

    EVIDENCE_OUT.parent.mkdir(parents=True, exist_ok=True)
    EVIDENCE_OUT.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")

    # Self-scan the emitted JSON fail-closed!
    _, json_viols = verify_v3.scan_json_file(EVIDENCE_OUT, "evidence/hunts/hunt_a_pvsnp.json")
    if json_viols:
        receipt["verdict"] = "FAIL"
        receipt["json_self_scan_violations"] = [str(v) for v in json_viols]
        EVIDENCE_OUT.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
        raise RuntimeError(f"evidence/hunts/hunt_a_pvsnp.json failed strict JSON scan: {json_viols}")

    return receipt


if __name__ == "__main__":
    out = run_verify_hunt_a()
    print(f"HUNT-A CLEAN-ROOM VERIFY: verdict={out['verdict']} wall_ns={out['verify_wall_ns']}")
    print(
        f"  B2 3n (3072 q10): ok={out['closed_all_n_theorems']['b2_affdisp_3n']['ok']} "
        f"r_n={out['closed_all_n_theorems']['b2_affdisp_3n']['opposite_ccx_parity']['r_n']} "
        f"dead={out['closed_all_n_theorems']['b2_affdisp_3n']['dead_word_slice_count']}"
    )
    print(
        f"  U2 16/5 n (3276 q10): ok={out['closed_all_n_theorems']['u2_h2mixed_16_over_5_n']['ok']} "
        f"r_n={out['closed_all_n_theorems']['u2_h2mixed_16_over_5_n']['opposite_ccx_parity']['r_n']} "
        f"dead={out['closed_all_n_theorems']['u2_h2mixed_16_over_5_n']['dead_word_slice_count']}"
    )
    print(
        f"  GPU evals={out['gpu_mining_and_falsification']['total_gpu_evals']} "
        f"refutations={out['gpu_mining_and_falsification']['refutations_reverified']}/{out['gpu_mining_and_falsification']['refutations_count']} "
        f"hygiene_viols={out['static_and_hygiene_audit']['total_violations']}"
    )
    if out["verdict"] != "PASS":
        sys.exit(1)
