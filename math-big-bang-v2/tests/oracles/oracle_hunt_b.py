r"""Clean-Room Off-Cert-Plane Semantic Oracle (`python-flint 0.9.0` + `sympy 1.14.0`) for Frontier Hunt B (`RH-Min`).

STRICT ISOLATION LAW (`verify_v3.py` Tier 1):
  - Lives strictly under `tests/oracles/` so `flint` and `sympy` are permitted off the Cert Plane.
  - ZERO in-process imports from `units/`, `hunts/`, `kernels/`, `atlas/`, `proposers/`, `bench/`,
    `check/`, `crates/`, or `verify_v3`.
  - 100% pure-integer zero-float Python AST (zero float literals, zero `/`, zero dynamic `**`,
    zero `time.time()`/`perf_counter()`, zero float-formatted metric strings).

Scope Disclaimer:
  NO route to proving or disproving the Riemann Hypothesis is claimed by anyone and none is known.
  Finite-width Weil positivity (`N = 32..256`), finite Li positivity (`k = 1..32`), finite-n
  Lagarias/Robin checks on colossally abundant integers, and carry-dictionary / Beurling scans
  prove NOTHING about the location of Riemann zeta zeros.
"""

from __future__ import annotations

import argparse
import ctypes
import json
import os
import re
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, NamedTuple, Sequence, Tuple

import flint  # type: ignore
import sympy  # type: ignore

# ---------------------------------------------------------------------------
# Frozen Paths & Wire Constants (Zero Cert-Plane Imports)
# ---------------------------------------------------------------------------

DEFAULT_SLAB_DIR: Path = Path(r"E:\math-big-bang-v2\hunts\hunt_b")
C99_BIN: Path = Path(r"E:\math-big-bang-v2\bin\c99\siv3_check_gcc_o2.exe")
RUST_BIN: Path = Path(r"E:\math-big-bang-v2\cargo-target\release\siv3.exe")

MASK30: int = (1 << 30) - 1
SIGN30: int = 1 << 29
E_MAX: int = 1 << 28
MASK64: int = (1 << 64) - 1

MAGIC_WEIL: int = 0x5745494C56333031       # "WEILV301"
MAGIC_LI: int = 0x4C49435256333031         # "LICRV301"
MAGIC_LAGF: int = 0x4C41474633303100       # "LAGF301\0"
MAGIC_IMBISIM1: int = 0x494D424953494D31   # "IMBISIM1"

OP_PI: int = 0x04
OP_IDF: int = 0x28
OP_EMPTY: int = 0x11
OP_NAT: int = 0x19
OP_W64: int = 0x30
OP_WORD_SLICE_LIT: int = 0x33
OP_SILVM_EXEC: int = 0x52

INLINE_PRIM_TO_OP: Dict[int, int] = {
    1: 0x11,
    2: 0x13,
    3: 0x14,
    4: 0x15,
    5: 0x16,
    6: 0x17,
    7: 0x19,
    8: 0x1A,
    9: 0x30,
    10: 0x32,
    11: 0x34,
}

# ---------------------------------------------------------------------------
# Clean-Room Pure-Integer BLAKE3-256
# ---------------------------------------------------------------------------

_B3_MASK32: int = 0xFFFFFFFF
_B3_IV: Tuple[int, ...] = (
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
    0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
)
_B3_PERM: Tuple[int, ...] = (2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8)
_B3_CHUNK_START: int = 1
_B3_CHUNK_END: int = 2
_B3_PARENT: int = 4
_B3_ROOT: int = 8
_B3_DERIVE_CTX: int = 32
_B3_DERIVE_MAT: int = 64


def _b3_rotr(x: int, n: int) -> int:
    return ((x >> n) | ((x << (32 - n)) & _B3_MASK32)) & _B3_MASK32


def _b3_g(s: List[int], a: int, b: int, c: int, d: int, mx: int, my: int) -> None:
    s[a] = (s[a] + s[b] + mx) & _B3_MASK32
    s[d] = _b3_rotr(s[d] ^ s[a], 16)
    s[c] = (s[c] + s[d]) & _B3_MASK32
    s[b] = _b3_rotr(s[b] ^ s[c], 12)
    s[a] = (s[a] + s[b] + my) & _B3_MASK32
    s[d] = _b3_rotr(s[d] ^ s[a], 8)
    s[c] = (s[c] + s[d]) & _B3_MASK32
    s[b] = _b3_rotr(s[b] ^ s[c], 7)


def _b3_compress(cv: Sequence[int], blk: Sequence[int], ctr: int, blen: int, flg: int) -> List[int]:
    st = [
        cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7],
        _B3_IV[0], _B3_IV[1], _B3_IV[2], _B3_IV[3],
        ctr & _B3_MASK32, (ctr >> 32) & _B3_MASK32, blen & _B3_MASK32, flg & _B3_MASK32,
    ]
    m = list(blk)
    for r in range(7):
        _b3_g(st, 0, 4, 8, 12, m[0], m[1])
        _b3_g(st, 1, 5, 9, 13, m[2], m[3])
        _b3_g(st, 2, 6, 10, 14, m[4], m[5])
        _b3_g(st, 3, 7, 11, 15, m[6], m[7])
        _b3_g(st, 0, 5, 10, 15, m[8], m[9])
        _b3_g(st, 1, 6, 11, 12, m[10], m[11])
        _b3_g(st, 2, 7, 8, 13, m[12], m[13])
        _b3_g(st, 3, 4, 9, 14, m[14], m[15])
        if r < 6:
            m = [m[p] for p in _B3_PERM]
    for i in range(8):
        st[i] ^= st[i + 8]
        st[i + 8] ^= cv[i]
    return st


def _b3_words_le(b: bytes) -> List[int]:
    return [int.from_bytes(b[i : i + 4], "little") for i in range(0, len(b), 4)]


def _b3_chunk(kw: Tuple[int, ...], data: bytes, ctr: int, base_flg: int) -> Tuple[Tuple[int, ...], Tuple[int, ...], int, int, int]:
    cv = list(kw)
    n = len(data)
    if n == 0:
        return (tuple(cv), (0,) * 16, ctr, 0, base_flg | _B3_CHUNK_START | _B3_CHUNK_END)
    off = 0
    bcnt = 0
    while off + 64 < n:
        fl = base_flg | (_B3_CHUNK_START if bcnt == 0 else 0)
        cv = _b3_compress(cv, _b3_words_le(data[off : off + 64]), ctr, 64, fl)[:8]
        bcnt += 1
        off += 64
    rem = data[off:]
    padded = rem + b"\x00" * (64 - len(rem))
    fl = base_flg | _B3_CHUNK_END | (_B3_CHUNK_START if bcnt == 0 else 0)
    return (tuple(cv), tuple(_b3_words_le(padded)), ctr, len(rem), fl)


def _b3_internal(kw: Tuple[int, ...], data: bytes, base_flg: int) -> bytes:
    n = len(data)
    if n <= 1024:
        icv, bw, _c, bl, fl = _b3_chunk(kw, data, 0, base_flg)
        w = _b3_compress(icv, bw, 0, bl, fl | _B3_ROOT)[:8]
        return b"".join((x & _B3_MASK32).to_bytes(4, "little") for x in w)
    stack: List[Tuple[int, ...]] = []
    ctr = 0
    off = 0
    while off + 1024 < n:
        icv, bw, c, bl, fl = _b3_chunk(kw, data[off : off + 1024], ctr, base_flg)
        cv = tuple(_b3_compress(icv, bw, c, bl, fl)[:8])
        ctr += 1
        t = ctr
        while (t & 1) == 0:
            left = stack.pop()
            cv = tuple(_b3_compress(kw, left + cv, 0, 64, base_flg | _B3_PARENT)[:8])
            t >>= 1
        stack.append(cv)
        off += 1024
    icv, bw, c, bl, fl = _b3_chunk(kw, data[off:], ctr, base_flg)
    while stack:
        right = tuple(_b3_compress(icv, bw, c, bl, fl)[:8])
        left = stack.pop()
        icv, bw, c, bl, fl = kw, left + right, 0, 64, base_flg | _B3_PARENT
    w = _b3_compress(icv, bw, 0, bl, fl | _B3_ROOT)[:8]
    return b"".join((x & _B3_MASK32).to_bytes(4, "little") for x in w)


def blake3_derive_key(context: str, data: bytes) -> bytes:
    ck = _b3_internal(_B3_IV, context.encode("utf-8"), _B3_DERIVE_CTX)
    return _b3_internal(tuple(_b3_words_le(ck)), data, _B3_DERIVE_MAT)


# ---------------------------------------------------------------------------
# Opposite-CCX Parity + Clean-Room SLIR-v3 Parser + Dead-Slice Audit
# ---------------------------------------------------------------------------

_OK_LINE_RE = re.compile(r"^OK ([0-9a-f]{64}) (\d+) (\d+)$")


def discover_l3_ccx_masks() -> Tuple[int, int]:
    if os.name != "nt":
        return (0x1, 0x2)
    k32 = ctypes.windll.kernel32
    buf_len = ctypes.c_uint32(0)
    k32.GetLogicalProcessorInformationEx(2, None, ctypes.byref(buf_len))
    if buf_len.value == 0:
        return (0x00FF, 0xFF00)
    buf = ctypes.create_string_buffer(buf_len.value)
    if not k32.GetLogicalProcessorInformationEx(2, buf, ctypes.byref(buf_len)):
        return (0x00FF, 0xFF00)
    raw = buf.raw[: buf_len.value]
    masks: List[int] = []
    off = 0
    while off + 8 <= len(raw):
        rel = int.from_bytes(raw[off : off + 4], "little")
        sz = int.from_bytes(raw[off + 4 : off + 8], "little")
        if sz == 0 or off + sz > len(raw):
            break
        if rel == 2 and sz >= 48 and raw[off + 8] == 3:
            m = int.from_bytes(raw[off + 40 : off + 48], "little")
            if m != 0 and m not in masks:
                masks.append(m)
        off += sz
    return (masks[0], masks[1]) if len(masks) >= 2 else (0x00FF, 0xFF00)


def verify_opposite_ccx_parity(slab_path: Path, timeout_s: int = 300) -> Dict[str, Any]:
    nonce = os.urandom(16).hex()
    ccx0, ccx1 = discover_l3_ccx_masks()
    k32 = ctypes.windll.kernel32 if os.name == "nt" else None

    def _launch(binary: Path, mask: int) -> subprocess.Popen[str]:
        p = subprocess.Popen(
            [str(binary), "verify", str(slab_path), "--nonce", nonce],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        if k32 is not None:
            try:
                k32.SetProcessAffinityMask(ctypes.c_void_p(int(p._handle)), ctypes.c_size_t(mask))
            except Exception:
                pass
        return p

    t0 = time.perf_counter_ns()
    pa = _launch(C99_BIN, ccx0)
    pb = _launch(RUST_BIN, ccx1)
    out_a, err_a = pa.communicate(timeout=timeout_s)
    out_b, err_b = pb.communicate(timeout=timeout_s)
    wall_ns = time.perf_counter_ns() - t0
    sa = out_a.strip()
    sb = out_b.strip()
    ma = _OK_LINE_RE.match(sa)
    mb = _OK_LINE_RE.match(sb)
    ok = pa.returncode == 0 and pb.returncode == 0 and ma is not None and mb is not None and sa == sb
    return {
        "ok": ok,
        "nonce": nonce,
        "ccx_a": hex(ccx0),
        "ccx_b": hex(ccx1),
        "rc_a": pa.returncode,
        "rc_b": pb.returncode,
        "r_n": ma.group(1) if ok and ma else "",
        "units": int(ma.group(2)) if ok and ma else 0,
        "vm_steps": int(ma.group(3)) if ok and ma else 0,
        "wall_ns": wall_ns,
        "err_a": err_a.strip(),
        "err_b": err_b.strip(),
    }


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


class ParsedItem(NamedTuple):
    kind: int
    univ_arity: int
    caps: int
    axiom_mask: int
    type_root: int
    body_root: int
    nodes: Tuple[ParsedNode, ...]


class ParsedImport(NamedTuple):
    kind: int
    type_root: int
    body_root: int
    nodes: Tuple[ParsedNode, ...]


class ParsedSlab(NamedTuple):
    zone_a_len: int
    slab_caps: int
    merkle_root: str
    word_slice_arena: Tuple[int, ...]
    import_count: int
    all_imports_zero_caps_axioms: bool
    import_dags: Tuple[ParsedImport, ...]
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
            stage = buf[pos]
            pos += 1
            pos = _skip_level(buf, pos, end)
            payload = stage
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
    assert raw[34:64] == b"\x00" * 30
    assert 1 <= item_count <= 1_048_576 and 1 <= tlv_count <= 64

    zone_a = raw[:zone_a_len]
    merkle = blake3_derive_key("SLIR3:SLAB", zone_a).hex()

    tlvs: Dict[int, Tuple[int, int]] = {}
    prev_tag = 0
    prev_end = 64 + 16 * tlv_count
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

    ws_arena: Tuple[int, ...] = ()
    if 0x0005 in tlvs:
        woff, wlen = tlvs[0x0005]
        assert (wlen & 7) == 0
        ws_arena = tuple(x[0] for x in struct.iter_unpack("<Q", zone_a[woff : woff + wlen])) if wlen > 0 else ()

    ws_refs: List[Tuple[int, int]] = []
    imp_count = 0
    all_imp_clean = True
    imp_dags: List[ParsedImport] = []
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
                kfl = int.from_bytes(zone_a[e + 54 : e + 56], "little")
                kind = kfl & 3
                ast_off = int.from_bytes(zone_a[e + 56 : e + 60], "little")
                ast_len = int.from_bytes(zone_a[e + 60 : e + 64], "little")
                if icaps != 0 or iax != 0:
                    all_imp_clean = False
                spos = aoff + ast_off
                send = spos + ast_len
                ncnt = int.from_bytes(zone_a[spos : spos + 4], "little")
                itroot = int.from_bytes(zone_a[spos + 4 : spos + 8], "little")
                ibroot = int.from_bytes(zone_a[spos + 8 : spos + 12], "little") if kind == 1 else -1
                hdr_sz = 12 if kind == 1 else 8
                inodes, _ = _parse_dag_nodes(zone_a, spos + hdr_sz, send, ncnt, ws_refs)
                imp_dags.append(ParsedImport(kind, itroot, ibroot, inodes))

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
        broot = int.from_bytes(zone_a[e + 40 : e + 44], "little")
        nodes, _ = _parse_dag_nodes(zone_a, doff + dag_off, doff + dag_off + dag_len, ncnt, ws_refs)
        items.append(ParsedItem(kind, uar, mcaps, maxm, troot, broot, nodes))

    return ParsedSlab(
        zone_a_len=zone_a_len,
        slab_caps=slab_caps,
        merkle_root=merkle,
        word_slice_arena=ws_arena,
        import_count=imp_count,
        all_imports_zero_caps_axioms=all_imp_clean,
        import_dags=tuple(imp_dags),
        items=tuple(items),
        word_slice_lits=tuple(dict.fromkeys(ws_refs)),
    )


def walk_dag_reachable(
    parsed: ParsedSlab,
) -> Tuple[List[Tuple[int, int]], List[Tuple[int, ...]], List[Tuple[int, ...]], int, int]:
    """Transitively walk DAGs from all verified units.

    Returns `(reach_refs, reach_slices, silvm_progs, dead_slices, uncovered_arena_words)`.
    """
    visited_imports: set[int] = set()
    ws_ref_list: List[Tuple[int, int]] = []
    prog_ref_list: List[Tuple[int, int]] = []

    def _visit_import(imp_idx: int) -> None:
        if imp_idx in visited_imports or imp_idx < 0 or imp_idx >= len(parsed.import_dags):
            return
        visited_imports.add(imp_idx)
        imp = parsed.import_dags[imp_idx]
        roots = (imp.type_root, imp.body_root) if imp.kind == 1 else (imp.type_root,)
        _walk_nodes(imp.nodes, roots)

    def _resolve_prog_ref(nodes: Tuple[ParsedNode, ...], pref: int) -> None:
        ptag = pref & 3
        pval = pref >> 2
        if ptag == 0 and 0 <= pval < len(nodes):
            pnd = nodes[pval]
            if pnd.op == OP_WORD_SLICE_LIT:
                prog_ref_list.append(pnd.payload)
            elif pnd.op == 0x02:
                imp_idx = int(pnd.payload[0])
                if 0 <= imp_idx < len(parsed.import_dags):
                    imp = parsed.import_dags[imp_idx]
                    if imp.kind == 1 and 0 <= imp.body_root < len(imp.nodes) and imp.nodes[imp.body_root].op == OP_WORD_SLICE_LIT:
                        prog_ref_list.append(imp.nodes[imp.body_root].payload)
        elif ptag == 1 and 0 <= pval < len(parsed.import_dags):
            imp = parsed.import_dags[pval]
            if imp.kind == 1 and 0 <= imp.body_root < len(imp.nodes) and imp.nodes[imp.body_root].op == OP_WORD_SLICE_LIT:
                prog_ref_list.append(imp.nodes[imp.body_root].payload)

    def _walk_nodes(nodes: Tuple[ParsedNode, ...], roots: Sequence[int]) -> None:
        seen: set[int] = set()
        stack: List[int] = list(roots)
        while stack:
            ni = stack.pop()
            if ni in seen or ni < 0 or ni >= len(nodes):
                continue
            seen.add(ni)
            nd = nodes[ni]
            if nd.op == OP_WORD_SLICE_LIT:
                ws_ref_list.append(nd.payload)
            elif nd.op == 0x02:
                _visit_import(int(nd.payload[0]))
            elif nd.op == OP_SILVM_EXEC and len(nd.children) == 4:
                _resolve_prog_ref(nodes, nd.children[0])
            for cref in nd.children:
                ctag = cref & 3
                cval = cref >> 2
                if ctag == 0:
                    stack.append(cval)
                elif ctag == 1:
                    _visit_import(cval)

    for m in parsed.items:
        _walk_nodes(m.nodes, (m.type_root, m.body_root))

    reach_refs = list(dict.fromkeys(ws_ref_list))
    reach_set = set(reach_refs)
    dead_slices = len(set(parsed.word_slice_lits) - reach_set)

    covered = [False] * len(parsed.word_slice_arena)
    for off, ln in reach_set:
        for idx in range(off, min(off + ln, len(covered))):
            covered[idx] = True
    uncovered = covered.count(False)

    reach_slices = [parsed.word_slice_arena[o : o + ln] for o, ln in reach_refs]
    prog_slices = [parsed.word_slice_arena[o : o + ln] for o, ln in dict.fromkeys(prog_ref_list)]
    return (reach_refs, reach_slices, prog_slices, dead_slices, uncovered)


def is_syntactic_pi_to_empty(item: ParsedItem) -> bool:
    root = item.nodes[item.type_root]
    if root.op != OP_PI or len(root.children) != 2:
        return False
    cod_ref = root.children[1]
    tag = cod_ref & 3
    val = cod_ref >> 2
    if tag == 3 and val == 1:
        return True
    if tag == 0 and val < len(item.nodes) and item.nodes[val].op == OP_EMPTY:
        return True
    return False


def check_closed_universal_eq_item(item: ParsedItem, allowed_dom_ops: Tuple[int, ...]) -> Tuple[bool, int]:
    """Verify syntactically from Zone-A DAG that `item.type_root` is `forall (x_1..x_k : D), IdF _ _ _`
    with `k >= 1`, EVERY domain in `allowed_dom_ops`, and ZERO undischarged `OP_PI`/`OP_IDF` premises!
    """
    cur = item.type_root
    binders = 0
    while 0 <= cur < len(item.nodes) and item.nodes[cur].op == OP_PI:
        dom_ref, cod_ref = item.nodes[cur].children
        dtag, dval = dom_ref & 3, dom_ref >> 2
        if dtag == 3:
            dom_op = INLINE_PRIM_TO_OP.get(dval, -1)
        elif dtag == 0 and 0 <= dval < len(item.nodes):
            dom_op = item.nodes[dval].op
        else:
            return (False, binders)
        if dom_op not in allowed_dom_ops:
            return (False, binders)
        binders += 1
        if (cod_ref & 3) != 0:
            return (False, binders)
        cur = cod_ref >> 2
    ok = binders >= 1 and 0 <= cur < len(item.nodes) and item.nodes[cur].op == OP_IDF
    return (ok, binders)


# ---------------------------------------------------------------------------
# Clean-Room Spec-Only `SilVM-0` Interpreter (Executes Extracted Zone-A Bytecode!)
# ---------------------------------------------------------------------------

def _u64_to_i64(w: int) -> int:
    u = int(w) & MASK64
    return u - (1 << 64) if (u & (1 << 63)) else u


def _i64_to_u64(v: int) -> int:
    return int(v) & MASK64


def run_cleanroom_silvm(prog: Sequence[int], inp: Sequence[int], mem_size: int, gas: int) -> Tuple[int, int, int]:
    regs: List[int] = [0] * 16
    mem: List[int] = [0] * mem_size
    pc = 0
    status = 0
    plen = len(prog)
    ilen = len(inp)
    mlen = len(mem)
    steps = 0
    while steps < gas and status == 0:
        if pc >= plen:
            status = 2
            break
        ins = int(prog[pc]) & MASK64
        op = (ins >> 58) & 0x3F
        rd1 = (ins >> 54) & 0xF
        rd2 = (ins >> 50) & 0xF
        rs1 = (ins >> 46) & 0xF
        rs2 = (ins >> 42) & 0xF
        rs3 = (ins >> 38) & 0xF
        imm = ins & ((1 << 38) - 1)
        steps += 1
        if op == 0:
            s = regs[rs1] + regs[rs2] + (regs[rs3] & 1)
            regs[rd1] = s & MASK64
            regs[rd2] = 1 if s > MASK64 else 0
            pc += 1
        elif op == 1:
            d = regs[rs1] - regs[rs2] - (regs[rs3] & 1)
            regs[rd1] = d & MASK64
            regs[rd2] = 1 if d < 0 else 0
            pc += 1
        elif op == 2:
            p = regs[rs1] * regs[rs2]
            regs[rd1] = p & MASK64
            regs[rd2] = (p >> 64) & MASK64
            pc += 1
        elif op == 3:
            va, vb = regs[rs1], regs[rs2]
            acc = 0
            for bit in range(64):
                if (vb >> bit) & 1:
                    acc ^= va << bit
            regs[rd1] = acc & MASK64
            regs[rd2] = (acc >> 64) & MASK64
            pc += 1
        elif op == 4:
            v = regs[rs1]
            regs[rd1] = 64 if v == 0 else (64 - v.bit_length())
            pc += 1
        elif op == 5:
            sh = regs[rs2]
            regs[rd1] = 0 if sh >= 64 else ((regs[rs1] << sh) & MASK64)
            pc += 1
        elif op == 6:
            sh = regs[rs2]
            regs[rd1] = 0 if sh >= 64 else (regs[rs1] >> sh)
            pc += 1
        elif op == 7:
            regs[rd1] = regs[rs1] & regs[rs2]
            pc += 1
        elif op == 8:
            regs[rd1] = regs[rs1] | regs[rs2]
            pc += 1
        elif op == 9:
            regs[rd1] = regs[rs1] ^ regs[rs2]
            pc += 1
        elif op == 10:
            regs[rd1] = regs[rs2] if regs[rs1] != 0 else regs[rs3]
            pc += 1
        elif op == 11:
            regs[rd1] = 1 if regs[rs1] == regs[rs2] else 0
            pc += 1
        elif op == 12:
            regs[rd1] = 1 if regs[rs1] < regs[rs2] else 0
            pc += 1
        elif op == 13:
            idx = regs[rs1]
            regs[rd1] = int(inp[idx]) & MASK64 if idx < ilen else 0
            pc += 1
        elif op == 14:
            idx = regs[rs1]
            regs[rd1] = mem[idx] if idx < mlen else 0
            pc += 1
        elif op == 15:
            idx = regs[rs1]
            if idx < mlen:
                mem[idx] = regs[rs2]
            pc += 1
        elif op == 16:
            regs[rd1] = ilen
            pc += 1
        elif op == 17:
            regs[rd1] = mlen
            pc += 1
        elif op == 18:
            regs[rd1] = imm
            pc += 1
        elif op == 19:
            pc = imm if regs[rs1] != 0 else (pc + 1)
        elif op == 20:
            status = 1
        else:
            status = 2
    return (status, regs[0], steps)


# ---------------------------------------------------------------------------
# Clean-Room Zero-Slash `flint.arb` + `DBall<L>` Helpers
# ---------------------------------------------------------------------------

def arb_pow2(exp: int) -> Any:
    if exp == 0:
        return flint.arb(1)
    neg = exp < 0
    k = -exp if neg else exp
    base = flint.arb(flint.fmpq(1, 2)) if neg else flint.arb(2)
    acc = flint.arb(1)
    while k > 0:
        if k & 1:
            acc = acc * base
        k >>= 1
        if k > 0:
            base = base * base
    return acc


def arb_div(num: Any, den: Any) -> Any:
    return flint.arb_mat([[den]]).solve(flint.arb_mat([[num]]))[0, 0]


def decode_i30_clean(bits: int) -> int:
    x = bits & MASK30
    if x & SIGN30:
        x -= 1 << 30
    return x


class DecodedDBall(NamedTuple):
    L: int
    sign: int
    trap: int
    e_m: int
    m: int
    e_r: int
    r_m: int
    bounds_invalid: bool


def decode_dball_clean(words: Sequence[int]) -> DecodedDBall:
    assert len(words) >= 3
    w0 = int(words[0])
    r_m = int(words[1])
    L = 1 << ((w0 >> 62) & 3)
    assert len(words) == L + 2
    e_m = decode_i30_clean(w0 & MASK30)
    sign = (w0 >> 30) & 1
    trap = (w0 >> 31) & 1
    e_r = decode_i30_clean((w0 >> 32) & MASK30)
    m = 0
    for i in range(L):
        m |= (int(words[2 + i]) & MASK64) << (64 * i)
    bounds_invalid = (abs(e_m) > E_MAX) or (abs(e_r) > E_MAX)
    return DecodedDBall(L=L, sign=sign, trap=trap, e_m=e_m, m=m, e_r=e_r, r_m=r_m, bounds_invalid=bounds_invalid)


def dball_to_arb_mid_rad(d: DecodedDBall) -> Tuple[Any, Any]:
    assert d.trap == 0 and not d.bounds_invalid
    c_mag = flint.arb(d.m) * arb_pow2(d.e_m) if d.m != 0 else flint.arb(0)
    c_arb = -c_mag if (d.sign == 1 and d.m != 0) else c_mag
    r_arb = flint.arb(d.r_m) * arb_pow2(d.e_r) if d.r_m != 0 else flint.arb(0)
    return (c_arb, r_arb)


def arb_contains_point(c_out: Any, r_out: Any, exact_val: Any) -> bool:
    return bool(abs(exact_val - c_out) <= r_out)


def _check_fmpz_mat_exact_rational_ldlt(mat_int: Sequence[Sequence[int]]) -> Tuple[bool, int]:
    """Exact rational `flint.fmpz_mat` + `flint.fmpq` LDLT (for small `N <= 16` matrices)."""
    n = len(mat_int)
    fm = flint.fmpz_mat(n, n, [mat_int[i][j] for i in range(n) for j in range(n)])
    assert fm == fm.transpose(), "Matrix not symmetric!"
    d_vals: List[Any] = [flint.fmpq(0)] * n
    l_mat: List[List[Any]] = [[flint.fmpq(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for j in range(n):
        s = flint.fmpq(int(fm[j, j]), 1)
        for k in range(j):
            s = s - l_mat[j][k] * l_mat[j][k] * d_vals[k]
        d_vals[j] = s
        if not (s > flint.fmpq(0)):
            return (False, j)
        for i in range(j + 1, n):
            t = flint.fmpq(int(fm[i, j]), 1)
            for k in range(j):
                t = t - l_mat[i][k] * l_mat[j][k] * d_vals[k]
            l_mat[i][j] = t * flint.fmpq(d_vals[j].q, d_vals[j].p)
    return (True, n)


def _check_flint_arb_ldlt_pivots(w_first_row: Sequence[int]) -> Tuple[bool, List[Any]]:
    """Independent `flint.arb` ball-arithmetic LDLT directly on Toeplitz matrix `W_N` (`N <= 256`)."""
    flint.ctx.prec = 512
    n = len(w_first_row)
    w_arb = [flint.arb(v) for v in w_first_row]
    d_vals: List[Any] = [flint.arb(0)] * n
    l_mat: List[List[Any]] = [[flint.arb(0)] * n for _ in range(n)]
    zero = flint.arb(0)
    one = flint.arb(1)
    for j in range(n):
        l_mat[j][j] = one
        s = w_arb[0]
        lj = l_mat[j]
        for k in range(j):
            ljk = lj[k]
            s = s - ljk * ljk * d_vals[k]
        d_vals[j] = s
        if not bool(s > zero):
            return (False, d_vals)
        inv_s = arb_div(one, s)
        for i in range(j + 1, n):
            t = w_arb[i - j]
            li = l_mat[i]
            for k in range(j):
                t = t - li[k] * lj[k] * d_vals[k]
            li[j] = t * inv_s
    return (True, d_vals)


def _compute_li_flint_arb_series(k_max: int) -> List[Any]:
    """Independent `flint.arb_series` computation of Li coefficients `lambda_1 .. lambda_{k_max}`."""
    flint.ctx.prec = 1024
    flint.ctx.cap = k_max + 4
    z = flint.arb_series([0, 1])
    half = flint.arb(flint.fmpq(1, 2))
    s = flint.arb_series([0, -1]) * (1 - z).inv()
    xi2_s = (1 - s) * (-flint.arb.pi().log() * half * s).exp() * (1 + half * s).gamma() * (flint.arb(-2) * s.zeta())
    log_xi = xi2_s.log()
    return [flint.arb(j) * log_xi[j] for j in range(1, k_max + 1)]


# ---------------------------------------------------------------------------
# Master Clean-Room Verification of ALL Frontier Hunt B Slabs & Sidecars
# ---------------------------------------------------------------------------

def run_oracle_hunt_b(slab_dir: Path = DEFAULT_SLAB_DIR) -> Dict[str, Any]:
    t0 = time.perf_counter_ns()
    flint.ctx.prec = 1024

    total_dead_slices = 0
    total_uncovered_words = 0
    slab_audit: List[Dict[str, Any]] = []

    def _audit_slab(slab_name: str, *, expect_pi_empty: bool = False) -> Tuple[ParsedSlab, Dict[str, Any], List[Tuple[int, ...]], List[Tuple[int, ...]]]:
        nonlocal total_dead_slices, total_uncovered_words
        sp = slab_dir.joinpath(slab_name)
        assert sp.is_file(), f"Missing Hunt B slab: {sp}"
        parsed = parse_slab_cleanroom(sp)
        assert parsed.slab_caps == 0, f"{slab_name}: slab_caps={parsed.slab_caps} != 0"
        assert parsed.all_imports_zero_caps_axioms, f"{slab_name}: nonzero import caps/axioms"
        for m in parsed.items:
            assert m.caps == 0 and m.axiom_mask == 0, f"{slab_name}: nonzero item caps/axiom_mask"
        if expect_pi_empty:
            assert any(is_syntactic_pi_to_empty(m) for m in parsed.items), (
                f"{slab_name}: missing syntactic Pi (_ : A), Empty!"
            )
        _, reach_slices, prog_slices, dead_sl, uncov = walk_dag_reachable(parsed)
        assert dead_sl == 0, f"{slab_name}: found {dead_sl} dead WORD_SLICE_LITs!"
        assert uncov == 0, f"{slab_name}: found {uncov} uncovered WordSliceArena words!"
        total_dead_slices += dead_sl
        total_uncovered_words += uncov
        par = verify_opposite_ccx_parity(sp)
        assert par["ok"], f"{slab_name}: opposite-CCX C99==Rust parity FAILED: {par}"
        slab_audit.append(
            {
                "slab": slab_name,
                "zone_a_len": parsed.zone_a_len,
                "units": par["units"],
                "vm_steps": par["vm_steps"],
                "merkle_root": parsed.merkle_root,
                "r_n": par["r_n"],
                "dead_slices": dead_sl,
                "uncovered_arena_words": uncov,
                "axiom_mask": 0,
                "slab_caps": 0,
                "parity_ok": True,
            }
        )
        return (parsed, par, reach_slices, prog_slices)

    # =========================================================================
    # 1. Objective B1: `pos_weil_psd_z{32,64,128,256}.slab` via `flint.fmpz_mat` + `flint.arb`!
    # =========================================================================
    b1_prog_lens: List[int] = []
    b1_checked: List[Dict[str, Any]] = []
    weil_prog_extracted: Tuple[int, ...] = ()

    for n_w in (32, 64, 128, 256):
        sname = f"pos_weil_psd_z{n_w}.slab"
        p_w, par_w, r_sl, progs_w = _audit_slab(sname, expect_pi_empty=False)
        assert len(progs_w) == 1, f"{sname}: expected 1 SilVM-0 program, got {len(progs_w)}"
        b1_prog_lens.append(len(progs_w[0]))
        if n_w == 32:
            weil_prog_extracted = progs_w[0]

        weil_hits = [s for s in r_sl if len(s) > 0 and s[0] == MAGIC_WEIL]
        assert len(weil_hits) == 1, f"{sname}: expected 1 WEILV301 slice, got {len(weil_hits)}"
        sl = weil_hits[0]
        n_dec = int(sl[1])
        sc_dec = int(sl[2])
        mode_dec = int(sl[3])
        q_dec = int(sl[4])
        assert n_dec == n_w and mode_dec == 3 and q_dec >= 1
        exp_len = 5 + 2 * n_w + ((n_w * (n_w - 1)) >> 1)
        assert len(sl) == exp_len, f"{sname}: slice len {len(sl)} != {exp_len}"

        w_row = [_u64_to_i64(sl[5 + k]) for k in range(n_w)]
        d_vec = [int(sl[5 + n_w + k]) for k in range(n_w)]
        assert all(dv >= 1 for dv in d_vec), f"{sname}: non-positive D[k]"

        # Unpack lower-triangular L and build exact flint.fmpz_mat matrices W, L, D*L^T
        l_flat = [0] * (n_w * n_w)
        dlt_flat = [0] * (n_w * n_w)
        off_l = 5 + 2 * n_w
        for i in range(n_w):
            l_flat[i * n_w + i] = q_dec
            dlt_flat[i * n_w + i] = d_vec[i] * q_dec
            for k in range(i):
                lik = _u64_to_i64(sl[off_l])
                off_l += 1
                l_flat[i * n_w + k] = lik
                dlt_flat[k * n_w + i] = d_vec[k] * lik
        assert off_l == len(sl)

        w_flat = [w_row[abs(i - j)] for i in range(n_w) for j in range(n_w)]
        fm_w = flint.fmpz_mat(n_w, n_w, w_flat)
        assert fm_w == fm_w.transpose(), f"{sname}: W not symmetric"
        fm_l = flint.fmpz_mat(n_w, n_w, l_flat)
        fm_dlt = flint.fmpz_mat(n_w, n_w, dlt_flat)
        fm_r = (q_dec * q_dec) * fm_w - fm_l * fm_dlt
        assert fm_r == fm_r.transpose(), f"{sname}: R_sdd not symmetric"

        min_margin = -1
        for i in range(n_w):
            diag_i = int(fm_r[i, i])
            off_sum = 0
            for j in range(n_w):
                if i != j:
                    v = int(fm_r[i, j])
                    off_sum += (-v if v < 0 else v)
            assert diag_i >= 0 and diag_i >= off_sum, f"{sname}: flint.fmpz_mat SDD failed at row {i}"
            m_i = diag_i - off_sum
            if min_margin < 0 or m_i < min_margin:
                min_margin = m_i

        # Independent flint.arb ball-arithmetic LDLT on W_N + cross-check mined Schur pivots!
        arb_ok, arb_d = _check_flint_arb_ldlt_pivots(w_row)
        assert arb_ok and len(arb_d) == n_w, f"{sname}: independent flint.arb LDLT failed!"
        arb_monotone = all(bool(arb_d[k] <= arb_d[k - 1]) for k in range(1, n_w))
        assert arb_monotone, f"{sname}: flint.arb Schur pivots not monotone non-increasing!"

        raw_p = slab_dir.joinpath(f"pos_weil_psd_z{n_w}_raw.json")
        assert raw_p.is_file()
        raw_j = json.loads(raw_p.read_text(encoding="utf-8"))
        assert raw_j["w_first_row"] == w_row, f"{sname}: raw sidecar w_first_row mismatch with Zone A!"
        scale_div = arb_pow2(-sc_dec) * flint.arb(1_000_000)
        d0_arb_micro = arb_d[0] * scale_div
        dmid_arb_micro = arb_d[n_w // 2] * scale_div
        dlast_arb_micro = arb_d[-1] * scale_div
        sm = raw_j["schur_mining"]
        assert bool(abs(d0_arb_micro - flint.arb(sm["d0_micro"])) <= flint.arb(2))
        assert bool(abs(dmid_arb_micro - flint.arb(sm["d_mid_micro"])) <= flint.arb(2))
        assert bool(abs(dlast_arb_micro - flint.arb(sm["d_last_micro"])) <= flint.arb(2))

        b1_checked.append(
            {
                "n": n_w,
                "scale_pow2": sc_dec,
                "q_scale": q_dec,
                "prog_words": len(progs_w[0]),
                "zone_a_len": p_w.zone_a_len,
                "fmpz_mat_sdd_ok": True,
                "fmpz_mat_min_margin": min_margin,
                "flint_arb_ldlt_spd_ok": True,
                "flint_arb_szego_monotone": arb_monotone,
                "schur_pivots_match_flint": True,
                "merkle_root": p_w.merkle_root,
                "r_n": par_w["r_n"],
            }
        )
    assert len(set(b1_prog_lens)) == 1, f"B1 looped program size NOT O(1): {b1_prog_lens}"

    # =========================================================================
    # 2. Objective B2: 12 Universal / Coinductive Ring-2 Theorems + 6-Beurling `flint` Oracle!
    # =========================================================================
    p_w64, par_w64, _, _ = _audit_slab("univ_w64_f2_carry_free.slab", expect_pi_empty=False)
    assert len(p_w64.items) == 7
    w64_binders: List[int] = []
    for idx, m in enumerate(p_w64.items):
        ok_u, bc = check_closed_universal_eq_item(m, (OP_W64,))
        assert ok_u, f"univ_w64_f2_carry_free item {idx} is NOT a closed universal Word64 equality!"
        w64_binders.append(bc)

    p_nat, par_nat, _, _ = _audit_slab("univ_nat_z_quadric_frob.slab", expect_pi_empty=False)
    assert len(p_nat.items) == 4
    nat_binders: List[int] = []
    for idx, m in enumerate(p_nat.items):
        ok_u, bc = check_closed_universal_eq_item(m, (OP_NAT,))
        assert ok_u, f"univ_nat_z_quadric_frob item {idx} is NOT a closed universal Nat equality!"
        nat_binders.append(bc)

    p_im, par_im, im_sl, im_progs = _audit_slab("im_cocegis_2adic_carry_save.slab", expect_pi_empty=False)
    assert len(im_progs) == 1
    im_hits = [s for s in im_sl if len(s) > 0 and s[0] == MAGIC_IMBISIM1]
    assert len(im_hits) == 1
    ims = im_hits[0]
    im_mode, im_r, im_b, im_s, im_t = int(ims[2]), int(ims[3]), int(ims[4]), int(ims[5]), int(ims[6])
    assert im_mode == 1 and im_r == 2 and im_b == 1 and im_s >= 2 and im_t >= 6
    carries = [_u64_to_i64(ims[7 + k]) for k in range(im_s)]
    assert carries[0] == 0 and all(abs(c) <= im_b for c in carries)
    seen_q = set()
    for ti in range(im_t):
        base = 7 + im_s + 4 * ti
        q, d1, d2, qn = int(ims[base]), _u64_to_i64(ims[base + 1]), _u64_to_i64(ims[base + 2]), int(ims[base + 3])
        assert 0 <= q < im_s and 0 <= qn < im_s
        assert d1 + carries[q] == d2 + im_r * carries[qn], f"IMBISIM1 transition {ti} violated LSB 2-adic law!"
        seen_q.add(q)
    assert len(seen_q) == im_s

    # Cross-check Beurling-6 matrices & Li sequences in `beurling6_matrices_and_li_raw.json` via FLINT!
    b6_raw_path = slab_dir.joinpath("beurling6_matrices_and_li_raw.json")
    assert b6_raw_path.is_file(), f"Missing {b6_raw_path}"
    b6_raw = json.loads(b6_raw_path.read_text(encoding="utf-8"))
    ok_f2_flint, piv_f2 = _check_fmpz_mat_exact_rational_ldlt(b6_raw["mat_f2"])
    ok_z_flint, piv_z = _check_fmpz_mat_exact_rational_ldlt(b6_raw["mat_z"])
    assert ok_f2_flint and piv_f2 == 16, "flint.fmpz_mat: mat_f2 must be 16x16 SPD!"
    assert ok_z_flint and piv_z == 16, "flint.fmpz_mat: mat_z must be 16x16 SPD!"
    flint.ctx.prec = 1024
    b6_oracle_rows: List[Dict[str, Any]] = []
    for bs in b6_raw["beurling_systems"]:
        ok_b, fail_piv = _check_fmpz_mat_exact_rational_ldlt(bs["mat16"])
        assert not ok_b, f"flint.fmpz_mat: {bs['id']} MUST be strictly indefinite!"
        neg_ks: List[int] = []
        for idx, bw in enumerate(bs["li_32_words"]):
            dl = decode_dball_clean(bw)
            cl, rl = dball_to_arb_mid_rad(dl)
            if bool((cl + rl) < flint.arb(0)):
                neg_ks.append(idx + 1)
        assert len(neg_ks) > 0 and neg_ks[0] == bs["first_neg_li_k"], f"{bs['id']} Li mismatch!"
        b6_oracle_rows.append(
            {
                "id": bs["id"],
                "sigma_str": bs["sigma_str"],
                "fmpz_mat_indefinite": True,
                "first_nonpos_ldlt_pivot": fail_piv,
                "flint_arb_first_neg_li_k": neg_ks[0],
                "flint_arb_neg_li_count": len(neg_ks),
            }
        )

    # =========================================================================
    # 3. Objective B3: Li `1..32` (`flint.arb_series`) & High-CA Factored Robin/Lagarias (`sympy`+`flint`)!
    # =========================================================================
    p_li32, par_li32, r_li32, _ = _audit_slab("pos_li_nonneg_1_to_32.slab", expect_pi_empty=False)
    li_sl = [s for s in r_li32 if len(s) > 0 and s[0] == MAGIC_LI][0]
    L_li, cnt_li = int(li_sl[1]), int(li_sl[2])
    st_li = L_li + 2
    assert L_li == 4 and cnt_li == 32 and len(li_sl) == 3 + cnt_li * st_li
    exact_li32 = _compute_li_flint_arb_series(32)
    flint.ctx.prec = 1024
    for idx in range(32):
        dl = decode_dball_clean(li_sl[3 + idx * st_li : 3 + (idx + 1) * st_li])
        cl, rl = dball_to_arb_mid_rad(dl)
        assert arb_contains_point(cl, rl, exact_li32[idx]), f"Li DBall escaped flint.arb_series at k={idx + 1}!"
        assert bool((cl - rl) > flint.arb(0)), f"Li lower bound not > 0 at k={idx + 1}!"

    p_lib5, par_lib5, r_lib5, _ = _audit_slab("anti_vac_huntb_li_beurling5.slab", expect_pi_empty=True)
    lib5_sl = [s for s in r_lib5 if len(s) > 0 and s[0] == MAGIC_LI][0]
    L_b5, cnt_b5 = int(lib5_sl[1]), int(lib5_sl[2])
    st_b5 = L_b5 + 2
    b5_neg = []
    for idx in range(cnt_b5):
        dl = decode_dball_clean(lib5_sl[3 + idx * st_b5 : 3 + (idx + 1) * st_b5])
        cl, rl = dball_to_arb_mid_rad(dl)
        if bool((cl + rl) < flint.arb(0)):
            b5_neg.append(idx + 1)
    assert len(b5_neg) > 0, "anti_vac_huntb_li_beurling5 has no strictly negative lambda_k!"

    p_ca, par_ca, r_ca, progs_ca = _audit_slab("pos_high_ca_lagarias_robin.slab", expect_pi_empty=False)
    assert len(progs_ca) == 1
    lagf_prog_extracted = progs_ca[0]
    ca_sl = [s for s in r_ca if len(s) > 0 and s[0] == MAGIC_LAGF][0]
    L_ca, cnt_ca = int(ca_sl[1]), int(ca_sl[2])
    st_ca = L_ca + 2
    assert L_ca == 4 and cnt_ca == 14
    pos = 3
    ca_checked: List[Dict[str, Any]] = []
    euler_g = flint.arb.const_euler()
    exp_g = euler_g.exp()
    for _ in range(cnt_ca):
        n_v = int(ca_sl[pos])
        sig_v = int(ca_sl[pos + 1])
        kind_v = int(ca_sl[pos + 2])
        m_v = int(ca_sl[pos + 3])
        pos += 4
        prev_p = 0
        prod_n = 1
        prod_s = 1
        for _fi in range(m_v):
            p_j = int(ca_sl[pos])
            e_j = int(ca_sl[pos + 1])
            pos += 2
            assert p_j > prev_p and sympy.isprime(p_j) and e_j >= 1
            prev_p = p_j
            pe = 1
            ps = 1
            for _ei in range(e_j):
                pe *= p_j
                ps += pe
            prod_n *= pe
            prod_s *= ps
        assert prod_n == n_v and prod_s == sig_v and int(sympy.divisor_sigma(n_v, 1)) == sig_v
        drhs = decode_dball_clean(ca_sl[pos : pos + st_ca])
        dmar = decode_dball_clean(ca_sl[pos + st_ca : pos + 2 * st_ca])
        pos += 2 * st_ca
        cr, rr = dball_to_arb_mid_rad(drhs)
        cm, rm = dball_to_arb_mid_rad(dmar)
        if kind_v == 0:
            # Lagarias: H_n = digamma(n+1) + gamma (exact in O(1) via flint.arb!)
            hn = flint.arb(n_v + 1).digamma() + euler_g
            rhs_exact = hn + hn.exp() * hn.log()
        else:
            rhs_exact = exp_g * flint.arb(n_v) * flint.arb(n_v).log().log()
        assert arb_contains_point(cr, rr, rhs_exact), f"LAGF301 rhs escaped flint.arb at n={n_v} kind={kind_v}!"
        assert arb_contains_point(cm, rm, rhs_exact - flint.arb(sig_v)), f"LAGF301 margin escaped at n={n_v}!"
        assert bool((cm - rm) > flint.arb(0)) and bool(flint.arb(sig_v) < rhs_exact)
        ca_checked.append({"n": n_v, "sigma_n": sig_v, "kind": "lagarias" if kind_v == 0 else "robin", "factors": m_v})
    assert pos == len(ca_sl)

    p_5040, par_5040, r_5040, _ = _audit_slab("anti_vac_huntb_robin_5040_factored.slab", expect_pi_empty=True)
    sl_5040 = [s for s in r_5040 if len(s) > 0 and s[0] == MAGIC_LAGF][0]
    assert int(sl_5040[3]) == 5040 and int(sl_5040[4]) == 19344 == int(sympy.divisor_sigma(5040, 1))
    m_5040 = int(sl_5040[6])
    off_b5040 = 7 + 2 * m_5040
    cr5, rr5 = dball_to_arb_mid_rad(decode_dball_clean(sl_5040[off_b5040 : off_b5040 + 6]))
    cm5, rm5 = dball_to_arb_mid_rad(decode_dball_clean(sl_5040[off_b5040 + 6 : off_b5040 + 12]))
    rob_5040 = exp_g * flint.arb(5040) * flint.arb(5040).log().log()
    assert arb_contains_point(cr5, rr5, rob_5040)
    assert bool((cm5 + rm5) < flint.arb(0)) and bool(flint.arb(19344) > rob_5040)

    # =========================================================================
    # 4. Live Zone-A Extracted Bytecode Exploit Probes (6/6) + 1-Bit Tamper Probes (2/2)!
    # =========================================================================
    exploits_blocked: List[Dict[str, Any]] = []

    # EX-1: WEILV301 2^32 wraparound on extracted Zone-A bytecode
    bad_w_wrap = [MAGIC_WEIL, 2, 0, 3, 1, 1, _i64_to_u64(1 << 32), 1, 1, _i64_to_u64(1 << 32)]
    st, r0, _ = run_cleanroom_silvm(weil_prog_extracted, bad_w_wrap, 1040, 65536)
    assert st == 1 and r0 == 0
    exploits_blocked.append({"id": "EX-WEIL-2P32-WRAP", "blocked": True})

    # EX-2: WEILV301 D[k] = 0 zero pivot on extracted Zone-A bytecode
    bad_w_d0 = [MAGIC_WEIL, 2, 0, 3, 1, 10, 0, 10, 0, 0]
    st, r0, _ = run_cleanroom_silvm(weil_prog_extracted, bad_w_d0, 1040, 65536)
    assert st == 1 and r0 == 0
    exploits_blocked.append({"id": "EX-WEIL-ZERO-PIVOT", "blocked": True})

    # Extract 55440 Robin RHS/margin words directly from Zone A for clean LAGF301 exploit mutation
    base_55440_rhs = list(ca_sl[7 + 10 : 7 + 16])
    base_55440_mar = list(ca_sl[7 + 16 : 7 + 22])

    # EX-3: Composite prime factor p = 4 in LAGF301
    ex_comp = [MAGIC_LAGF, 4, 1, 55440, 193440, 1, 4, 4, 2, 3, 2, 5, 1, 7, 1] + base_55440_rhs + base_55440_mar
    st, r0, _ = run_cleanroom_silvm(lagf_prog_extracted, ex_comp, 320, 500_000)
    assert st == 1 and r0 == 0
    exploits_blocked.append({"id": "EX-LAGF-COMPOSITE-FACTOR", "blocked": True})

    # EX-4: Duplicate prime factor (2,2),(2,2) in LAGF301
    ex_dup = [MAGIC_LAGF, 4, 1, 55440, 193440, 1, 6, 2, 2, 2, 2, 3, 2, 5, 1, 7, 1, 11, 1] + base_55440_rhs + base_55440_mar
    st, r0, _ = run_cleanroom_silvm(lagf_prog_extracted, ex_dup, 320, 500_000)
    assert st == 1 and r0 == 0
    exploits_blocked.append({"id": "EX-LAGF-DUPLICATE-PRIME", "blocked": True})

    # EX-5: Forged lower sigma(55440) = 100000
    ex_sig = [MAGIC_LAGF, 4, 1, 55440, 100000, 1, 5, 2, 4, 3, 2, 5, 1, 7, 1, 11, 1] + base_55440_rhs + base_55440_mar
    st, r0, _ = run_cleanroom_silvm(lagf_prog_extracted, ex_sig, 320, 500_000)
    assert st == 1 and r0 == 0
    exploits_blocked.append({"id": "EX-LAGF-FORGED-SIGMA", "blocked": True})

    # EX-6: Forged positive margin on n = 5040 (actual Robin violation)
    ex_5040 = list(sl_5040[: off_b5040 + 6]) + base_55440_mar
    st, r0, _ = run_cleanroom_silvm(lagf_prog_extracted, ex_5040, 320, 500_000)
    assert st == 1 and r0 == 0
    exploits_blocked.append({"id": "EX-LAGF-FORGED-MARGIN-5040", "blocked": True})

    # Live 1-bit tamper probes on temporary copies of two flagship Hunt B slabs
    tamper_results: List[Dict[str, Any]] = []
    for tname in ("pos_weil_psd_z256.slab", "pos_high_ca_lagarias_robin.slab"):
        orig_bytes = bytearray(slab_dir.joinpath(tname).read_bytes())
        flip_off = min(len(orig_bytes) - 64, 512)
        orig_bytes[flip_off] ^= 0x01
        with tempfile.TemporaryDirectory(prefix="huntb_tamper_") as td:
            tp = Path(td).joinpath(f"tampered_{tname}")
            tp.write_bytes(bytes(orig_bytes))
            par_t = verify_opposite_ccx_parity(tp)
            assert (not par_t["ok"]) and par_t["rc_a"] != 0 and par_t["rc_b"] != 0, (
                f"1-bit tamper NOT rejected on {tname}: {par_t}"
            )
            tamper_results.append(
                {
                    "slab": tname,
                    "flip_byte_offset": flip_off,
                    "c99_rc": par_t["rc_a"],
                    "rust_rc": par_t["rc_b"],
                    "both_rejected": True,
                }
            )

    wall_ns = time.perf_counter_ns() - t0
    return {
        "verdict": "PASS",
        "flint_version": flint.__version__,
        "sympy_version": sympy.__version__,
        "slabs_verified_count": len(slab_audit),
        "total_dead_slices": total_dead_slices,
        "total_uncovered_arena_words": total_uncovered_words,
        "b1_weil_prog_words_constant": b1_prog_lens[0],
        "b1_weil_widths_checked": b1_checked,
        "b2_universal_theorems_closed": {
            "w64_items": len(w64_binders),
            "w64_binders_per_item": w64_binders,
            "nat_items": len(nat_binders),
            "nat_binders_per_item": nat_binders,
            "im_bisim_states": im_s,
            "im_bisim_transitions": im_t,
            "zero_undischarged_premises": True,
        },
        "b2_beurling6_flint_oracle": {
            "f2_spd_16x16": True,
            "z_spd_16x16": True,
            "beurling_systems": b6_oracle_rows,
        },
        "b3_li_1_to_32_flint_arb_series_ok": True,
        "b3_li_beurling5_neg_indices_count": len(b5_neg),
        "b3_high_ca_factored_entries_checked": len(ca_checked),
        "b3_high_ca_entries": ca_checked,
        "b3_robin_5040_anti_vac_ok": True,
        "exploits_blocked_count": len(exploits_blocked),
        "exploits_blocked": exploits_blocked,
        "tamper_probes_rejected_count": len(tamper_results),
        "tamper_probes": tamper_results,
        "slab_audit": slab_audit,
        "wall_ns": wall_ns,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Clean-Room Flint/SymPy Oracle for Frontier Hunt B (RH-Min)")
    ap.add_argument("--slab-dir", default=str(DEFAULT_SLAB_DIR))
    ap.add_argument("--out-json", default="")
    args = ap.parse_args()
    res = run_oracle_hunt_b(Path(args.slab_dir))
    txt = json.dumps(res, indent=2) + "\n"
    if args.out_json:
        Path(args.out_json).write_text(txt, encoding="utf-8")
    else:
        sys.stdout.write(txt)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
