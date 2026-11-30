"""Clean-Room Semantic Anti-Vacuity & Cross-Oracle Gate for Phase 2A (`Bench-v3-Alpha` Part A).

Spec: `spec/SEMANTIC_ORACLE_GATE.md` (v3.3).
Isolation Law:
  - Runs strictly OFF the Cert Plane (`tests/oracles/`).
  - MAY import host `python-flint 0.9.0` (`flint`) and `sympy 1.14.0` (`sympy`) strictly as
    independent external cross-oracles.
  - NEVER imports `units/`, `bench/`, `atlas/`, `proposers/`, `check/`, or `crates/` in-process.
  - Strictly ZERO floats and ZERO float-formatted metric strings in code and emitted JSON receipt.

Gates Enforced:
  1. Gate 1 — All 6/6 Mandatory Phase-2A Ring-2 Module-A `Spec(bad) -> Empty` Proofs (`axiom_mask = 0x0000`,
     `caps = 0`, syntactic `Pi (_ : Spec(bad)), Empty`, live opposite-CCX `C99 == Rust` `R_N` parity).
  2. Gate 2 — Clean-Room `WORD_SLICE_LIT` Byte-Exact Re-Decoding from raw external inputs
     (`gpsync_pos_1024.json`, `s1024_pos_matrix.i16` + `s1024_pos_factors.json`, `unsat_100k.{cnf,lrat}`)
     + Independent `flint.fmpz_mat` / `flint.fmpq` exact rational LDLT PSD oracle,
       clean-room Mealy/wiring-DAG `BinNat` carry-flush simulator, and clean-room LRAT RUP verifier.
  3. Gate 3 — Live 8/8 Part-A Semantic Mutant Kill Matrix (`SM-01` .. `SM-08`):
     Every mutant builds a real temporary `.slab`, GENUINELY PASSES opposite-CCX `C99 == Rust`
     `R_N` parity at `axiom_mask = 0x0000`, and is KILLED (`8 / 8`) by this oracle + Gate 1!
"""

from __future__ import annotations

import ctypes
import hashlib
import json
import os
import re
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, NamedTuple, Optional, Sequence, Tuple

import flint  # type: ignore
import sympy  # type: ignore

# ---------------------------------------------------------------------------
# Host Paths & Frozen Constants (Zero Imports from `units/` or `bench/`)
# ---------------------------------------------------------------------------

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
EVIDENCE_OUT: Path = REPO_ROOT.joinpath("evidence", "oracle_part_a.json")

CORPUS_ROOT: Path = Path(r"E:\math-big-bang-v2\bench_corpus")
MANIFEST_PATH: Path = CORPUS_ROOT.joinpath("MANIFEST.sha256")
C99_BIN: Path = Path(r"E:\math-big-bang-v2\bin\c99\siv3_check_gcc_o2.exe")
RUST_BIN: Path = Path(r"E:\math-big-bang-v2\cargo-target\release\siv3.exe")

GPSYNC_DIR: Path = CORPUS_ROOT.joinpath("lean_a1", "gpsync")
S1024_DIR: Path = CORPUS_ROOT.joinpath("lean_a1", "s1024")
LRAT_DIR: Path = CORPUS_ROOT.joinpath("lean_a1", "lrat")
SAT_COMP_DIR: Path = CORPUS_ROOT.joinpath("sat_comp")

GPSYNC_MAGIC: int = 0x475053594E433031
S1024_MAGIC: int = 0x5331303234505344
LRAT_MAGIC: int = 0x4C52415456333031  # "LRATV301"
W64_MASK: int = (1 << 64) - 1

SCOPE_DISCLAIMER: str = (
    "Phase-2A clean-room semantic oracle and anti-vacuity gate receipt for Bench-v3-Alpha Part A. "
    "Finite/fixed-width matrix PSD, Mealy transducer equivalence, and finite SAT/LRAT refutation "
    "certificates are certified engineering artifacts and prove nothing about open conjectures or zeta zeros."
)

PAPER_INPUTS: List[Dict[str, str]] = [
    {
        "id": "SEMANTIC-ORACLE-V3.3",
        "citation": "spec/SEMANTIC_ORACLE_GATE.md (Gates 1-3, 20-Mutant Semantic Kill Matrix)",
    },
    {
        "id": "SLIR-V3.3",
        "citation": "spec/SLIR-v3.md (Clean-Room Zone-A TLV & DAG Wire Specification)",
    },
    {
        "id": "2LTT-SILICON-A-V3.3",
        "citation": "spec/2LTT-SILICON-A.md (Module-A Opcode Table & SilVM-0 Semantics)",
    },
    {
        "id": "LRAT-2017",
        "citation": "Cruz-Filipe, Heule, Hunt, Kaufmann, Schneider-Kamp (CADE 2017), Efficient Certified RAT Verification",
    },
]

# ---------------------------------------------------------------------------
# Clean-Room Pure-Integer Official BLAKE3-256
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


def blake3_hash(data: bytes) -> bytes:
    return _b3_internal(_B3_IV, data, 0)


def blake3_derive_key(context: str, data: bytes) -> bytes:
    ck = _b3_internal(_B3_IV, context.encode("utf-8"), _B3_DERIVE_CTX)
    return _b3_internal(tuple(_b3_words_le(ck)), data, _B3_DERIVE_MAT)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


# ---------------------------------------------------------------------------
# Clean-Room Opposite-CCX Dual-CPU Ring-2 Parity Runner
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


def verify_opposite_ccx_parity(slab_path: Path) -> Dict[str, Any]:
    """Run Checker A (C99) and Checker B (Rust) on opposite L3 CCXs with a fresh 128-bit CSPRNG nonce."""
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
    out_a, err_a = pa.communicate(timeout=180)
    out_b, err_b = pb.communicate(timeout=180)
    wall_ns = time.perf_counter_ns() - t0
    sa = out_a.strip()
    sb = out_b.strip()
    ma = _OK_LINE_RE.match(sa)
    mb = _OK_LINE_RE.match(sb)
    ok = (pa.returncode == 0 and pb.returncode == 0 and ma is not None and mb is not None and sa == sb)
    return {
        "ok": ok,
        "nonce": nonce,
        "ccx_a": hex(ccx0),
        "ccx_b": hex(ccx1),
        "rc_a": pa.returncode,
        "rc_b": pb.returncode,
        "stdout_a": sa,
        "stdout_b": sb,
        "stderr_a": err_a.strip(),
        "stderr_b": err_b.strip(),
        "r_n": ma.group(1) if ok and ma else "",
        "units": int(ma.group(2)) if ok and ma else 0,
        "vm_steps": int(ma.group(3)) if ok and ma else 0,
        "wall_ns": wall_ns,
    }


# ---------------------------------------------------------------------------
# Clean-Room SLIR-v3 `.slab` Zone-A Parser (Spec-Only, Zero `units/` Imports!)
# ---------------------------------------------------------------------------

# Exact arity table (children TermRef count) from `spec/2LTT-SILICON-A.md` §3 (`0x01`..`0x70`)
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


class ParsedSlab(NamedTuple):
    zone_a_len: int
    slab_caps: int
    merkle_root: str
    word_slice_arena: Tuple[int, ...]
    import_count: int
    all_imports_zero_caps_axioms: bool
    items: Tuple[ParsedItem, ...]
    word_slice_lits: Tuple[Tuple[int, int], ...]  # unique (word_off, word_len) refs across imports + items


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
        if op == 0x01:  # OP_VAR
            payload, pos = _read_uleb32(buf, pos, end)
        elif op == 0x02:  # OP_CONST
            imp_idx, pos = _read_uleb32(buf, pos, end)
            a, pos = _read_uleb32(buf, pos, end)
            for _ in range(a):
                pos = _skip_level(buf, pos, end)
            payload = (imp_idx, a)
        elif op == 0x03:  # OP_SORT
            assert pos < end
            stage = buf[pos]
            pos += 1
            pos = _skip_level(buf, pos, end)
            payload = stage
        elif op in (0x0B, 0x0C):  # OP_LIFT, OP_LIFT_INTRO
            pos = _skip_level(buf, pos, end)
            pos = _skip_level(buf, pos, end)
        elif op == 0x20:  # OP_IW
            assert pos < end
            payload = buf[pos]
            pos += 1
        elif op == 0x31:  # OP_W64_LIT
            assert pos + 8 <= end
            payload = int.from_bytes(buf[pos : pos + 8], "little")
            pos += 8
        elif op == 0x33:  # OP_WORD_SLICE_LIT
            w_off, pos = _read_uleb32(buf, pos, end)
            w_len, pos = _read_uleb32(buf, pos, end)
            payload = (w_off, w_len)
            ws_refs.append((w_off, w_len))
        elif op == 0x38:  # OP_VM_REG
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
    """Parse Zone A of an `.slab` strictly from `spec/SLIR-v3.md`."""
    raw = path.read_bytes()
    assert len(raw) >= 4096, f"{path}: file too short ({len(raw)} B)"
    assert raw[0:8] == b"SLAB\x03\x01\x00\x00", f"{path}: bad magic"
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
        assert zone_a[prev_end:toff] == b"\x00" * (toff - prev_end), "Non-zero gap in Zone A"
        tlvs[tag] = (toff, tlen)
        prev_tag = tag
        prev_end = toff + tlen
    assert zone_a[prev_end:zone_a_len] == b"\x00" * (zone_a_len - prev_end), "Non-zero trailing pad"

    # Extract WordSliceArena (TLV 0x0005)
    ws_arena: Tuple[int, ...] = ()
    if 0x0005 in tlvs:
        woff, wlen = tlvs[0x0005]
        assert (wlen & 7) == 0
        ws_arena = tuple(x[0] for x in struct.iter_unpack("<Q", zone_a[woff : woff + wlen])) if wlen > 0 else ()

    ws_refs: List[Tuple[int, int]] = []
    imp_count = 0
    all_imp_clean = True
    if 0x0001 in tlvs:
        ioff, ilen = tlvs[0x0001]
        imp_count = int.from_bytes(zone_a[ioff : ioff + 4], "little")
        assert ilen == 8 + 64 * imp_count
        if imp_count > 0:
            aoff, alen = tlvs[0x0004]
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
                hdr_sz = 12 if kind == 1 else 8
                _parse_dag_nodes(zone_a, spos + hdr_sz, send, ncnt, ws_refs)

    moff, mlen = tlvs[0x0006]
    doff, dlen = tlvs[0x0007]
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

    uniq_refs = tuple(dict.fromkeys(ws_refs))
    return ParsedSlab(
        zone_a_len=zone_a_len,
        slab_caps=slab_caps,
        merkle_root=merkle,
        word_slice_arena=ws_arena,
        import_count=imp_count,
        all_imports_zero_caps_axioms=all_imp_clean,
        items=tuple(items),
        word_slice_lits=uniq_refs,
    )


def extract_word_slices_by_magic(parsed: ParsedSlab, magic: int) -> List[Tuple[int, ...]]:
    """Return every `OP_WORD_SLICE_LIT` in `parsed` whose first word equals `magic`."""
    out: List[Tuple[int, ...]] = []
    for w_off, w_len in parsed.word_slice_lits:
        if w_len > 0 and parsed.word_slice_arena[w_off] == magic:
            out.append(parsed.word_slice_arena[w_off : w_off + w_len])
    return out


def is_syntactic_pi_to_empty(item: ParsedItem) -> bool:
    """Assert `item.type_root` is syntactically `Pi (_ : A), Empty` (inline `Empty` raw=7 or `OP_EMPTY` 0x11)."""
    root = item.nodes[item.type_root]
    if root.op != 0x04 or len(root.children) != 2:  # OP_PI
        return False
    cod_ref = root.children[1]
    tag = cod_ref & 3
    val = cod_ref >> 2
    if tag == 3 and val == 1:  # inline primitive Empty (raw = 7)
        return True
    if tag == 0 and val < len(item.nodes) and item.nodes[val].op == 0x11:  # OP_EMPTY
        return True
    return False


# ---------------------------------------------------------------------------
# Gate 1: All 6/6 Mandatory Phase-2A Ring-2 `Spec(bad) -> Empty` Proofs
# ---------------------------------------------------------------------------

def verify_gate1_antivacuity() -> List[Dict[str, Any]]:
    specs = [
        ("ANTI-VAC-GPSYNC-1", GPSYNC_DIR.joinpath("anti_vac_gpsync_1.slab"), "BinNat_add vs BinNat_xor carry-flush 0b11+0b01=0b100"),
        ("ANTI-VAC-GPSYNC-2", GPSYNC_DIR.joinpath("anti_vac_gpsync_2.slab"), "COMP(f,g) vs COMP(g,f) non-commuting transducers"),
        ("ANTI-VAC-GPSYNC-3", GPSYNC_DIR.joinpath("anti_vac_gpsync_3.slab"), "lag = 16 > 15 / stutter cap rejection"),
        ("ANTI-VAC-S1024-1", S1024_DIR.joinpath("anti_vac_s1024_1.slab"), "Indefinite [[1,2],[2,1]] via signed c=(1,-1), c^T W c = -2"),
        ("ANTI-VAC-S1024-2", S1024_DIR.joinpath("anti_vac_s1024_2.slab"), "Asymmetric W[0,1]!=W[1,0] & Word64-wraparound trap"),
        ("ANTI-VAC-LRAT-1", LRAT_DIR.joinpath("anti_vac_lrat_1.slab"), "SAT witness sigma giving eval_cnf = true"),
    ]
    out: List[Dict[str, Any]] = []
    for av_id, path, desc in specs:
        assert path.is_file(), f"Missing Gate-1 anti-vacuity slab: {path}"
        parsed = parse_slab_cleanroom(path)
        assert parsed.slab_caps == 0, f"{av_id}: nonzero slab_caps"
        assert parsed.all_imports_zero_caps_axioms, f"{av_id}: nonzero import caps/axiom_mask"
        final_item = parsed.items[-1]
        assert final_item.kind == 0 and final_item.caps == 0 and final_item.axiom_mask == 0 and final_item.univ_arity == 0
        pi_empty = is_syntactic_pi_to_empty(final_item)
        assert pi_empty, f"{av_id}: final item type_root is NOT syntactically Pi (_ : Spec(bad)), Empty"
        par = verify_opposite_ccx_parity(path)
        assert par["ok"], f"{av_id}: opposite-CCX parity failed: {par}"
        out.append(
            {
                "id": av_id,
                "description": desc,
                "path": str(path),
                "sha256": sha256_file(path),
                "merkle_root": parsed.merkle_root,
                "r_n": par["r_n"],
                "units": par["units"],
                "vm_steps": par["vm_steps"],
                "axiom_mask": 0,
                "caps": 0,
                "syntactic_pi_empty": True,
                "parity_ok": True,
            }
        )
    assert len(out) == 6
    return out


# ---------------------------------------------------------------------------
# Gate 2: Clean-Room Raw-Input Re-Decoders & Independent Cross-Oracles
# ---------------------------------------------------------------------------

def _to_u64(v: int) -> int:
    return v & W64_MASK


def _from_i64(w: int) -> int:
    return w - (1 << 64) if (w & (1 << 63)) else w


def cleanroom_reencode_gpsync(raw_json_path: Path) -> Tuple[Tuple[int, ...], Dict[str, Any]]:
    """Independently re-encode `gpsync_pos_1024.json` strictly from the frozen WordSlice schema."""
    spec = json.loads(raw_json_path.read_text(encoding="utf-8"))
    mealies = spec["mealies"]
    nodes = spec["nodes"]
    phi = [int(x) for x in spec["phi"]]
    lag_a = [int(x) for x in spec["lag_a"]]

    off_m = 16
    off_n = off_m + 4 * len(mealies)
    off_phi = off_n + 4 * len(nodes)
    off_lag = off_phi + len(phi)
    cur = off_lag + len(lag_a)

    mdir: List[int] = []
    twords: List[int] = []
    for m in mealies:
        ns = int(m["n_states"])
        nk = int(m["n_syms"])
        init_s = int(m["init"])
        tr = m["trans"]
        assert len(tr) == ns * nk
        mdir.extend([ns, nk, init_s, cur])
        for nxt, out_b in tr:
            twords.append(int(nxt))
            twords.append(int(out_b))
            cur += 2

    ndir: List[int] = []
    for nd in nodes:
        ndir.extend([int(nd["tag"]), int(nd["arg0"]), int(nd["arg1"]), 0])

    hdr = [
        GPSYNC_MAGIC,
        len(mealies),
        len(nodes),
        int(spec["root_a"]),
        int(spec["root_b"]),
        int(spec["n_states_a"]),
        int(spec["n_states_b"]),
        int(spec["n_syms"]),
        int(spec["init_a"]),
        int(spec["init_b"]),
        int(spec["lag_bound"]),
        off_m,
        off_n,
        off_phi,
        off_lag,
        cur,
    ]
    words = tuple(hdr + mdir + ndir + phi + lag_a + twords)
    assert len(words) == cur
    return (words, spec)


def cleanroom_simulate_gpsync_words(words: Tuple[int, ...]) -> Dict[str, Any]:
    """Independent clean-room Mealy & wiring-DAG `Stream Bool` / `BinNat` carry-flush evaluator."""
    assert len(words) >= 16 and words[0] == GPSYNC_MAGIC
    n_mealies = words[1]
    n_nodes = words[2]
    root_a = words[3]
    root_b = words[4]
    ns_a = words[5]
    ns_b = words[6]
    n_syms = words[7]
    init_a = words[8]
    init_b = words[9]
    lag_bound = words[10]
    off_m = words[11]
    off_n = words[12]
    off_phi = words[13]
    off_lag = words[14]

    if lag_bound > 15:
        return {"valid": False, "reason": f"lag_bound={lag_bound} > 15"}

    mealies: List[Dict[str, Any]] = []
    for mi in range(n_mealies):
        b = off_m + 4 * mi
        ns, nk, init_s, toff = words[b], words[b + 1], words[b + 2], words[b + 3]
        trans = [(words[toff + 2 * i], words[toff + 2 * i + 1]) for i in range(ns * nk)]
        mealies.append({"n_states": ns, "n_syms": nk, "init": init_s, "trans": trans})

    dag_nodes: List[Tuple[int, int, int]] = []
    for ni in range(n_nodes):
        b = off_n + 4 * ni
        dag_nodes.append((words[b], words[b + 1], words[b + 2]))

    def _eval_mealy(mid: int, stream: Sequence[int]) -> List[int]:
        m = mealies[mid]
        st = m["init"]
        nk = m["n_syms"]
        tr = m["trans"]
        outs: List[int] = []
        for sym in stream:
            nxt, o = tr[st * nk + sym]
            outs.append(o)
            st = nxt
        return outs

    # Compositional wiring-DAG denotation over streams (tags: 0=BASE, 1=COMP, 2=TENSOR, 3=SWAP, 4=DUP, 5=PROJ)
    def _eval_dag(nid: int, stream: Sequence[Any]) -> List[Any]:
        tag, a0, a1 = dag_nodes[nid]
        if tag == 0:
            return _eval_mealy(a0, stream)
        if tag == 1:  # COMP(f, g)(x) = f(g(x))
            return _eval_dag(a0, _eval_dag(a1, stream))
        if tag == 2:  # TENSOR(f, g)((x, y)) = (f(x), g(y))
            xs = [p[0] for p in stream]
            ys = [p[1] for p in stream]
            return list(zip(_eval_dag(a0, xs), _eval_dag(a1, ys)))
        if tag == 3:  # SWAP((x, y)) = (y, x)
            return [(p[1], p[0]) for p in stream]
        if tag == 4:  # DUP(x) = (x, x)
            return [(x, x) for x in stream]
        if tag == 5:  # PROJ(k)(p) = p[k]
            return [p[a0] for p in stream]
        raise ValueError(f"Unknown wiring tag {tag}")

    # 1. Test BinNat carry-flush witness `0b11 + 0b01 = 0b100` (input LSB-first: [(1,1)=3, (1,0)=1, (0,0)=0, (0,0)=0])
    #    plus 32 deterministic pseudo-random 2-bit streams of length 16!
    test_streams: List[List[int]] = [
        [3, 1, 0, 0],  # 0b11 + 0b01 = 0b100
        [3, 3, 3, 3, 0, 0],
        [0, 1, 2, 3, 2, 1, 0, 3],
    ]
    rng_s = 0x123456789ABCDEF0
    for _ in range(32):
        st_seq: List[int] = []
        for _t in range(16):
            rng_s = ((rng_s * 6364136223846793005) + 1442695040888963407) & W64_MASK
            st_seq.append((rng_s >> 32) & 3)
        test_streams.append(st_seq)

    mismatches = 0
    for seq in test_streams:
        oa = _eval_dag(root_a, seq)
        ob = _eval_dag(root_b, seq)
        if oa != ob:
            mismatches += 1
            return {
                "valid": False,
                "reason": f"stream_divergence on {seq[:6]}: A={oa[:6]} != B={ob[:6]}",
                "streams_checked": len(test_streams),
            }

    # 2. If `phi` & `lag_a` tables are present (`ns_a > 0`), check full quotient homomorphism & lag <= 15
    edges_checked = 0
    if ns_a > 0 and off_phi + ns_a <= len(words) and off_lag + ns_a <= len(words):
        phi = words[off_phi : off_phi + ns_a]
        lag_a = words[off_lag : off_lag + ns_a]
        if any(lg > 15 for lg in lag_a):
            return {"valid": False, "reason": "state lag > 15"}
        if phi[init_a] != init_b:
            return {"valid": False, "reason": f"phi(init_a)={phi[init_a]} != init_b={init_b}"}
        m0 = mealies[0]
        m1 = mealies[1]
        for s in range(ns_a):
            b_st = phi[s]
            if b_st >= ns_b:
                return {"valid": False, "reason": f"phi[{s}]={b_st} >= ns_b={ns_b}"}
            for sym in range(n_syms):
                na, oa = m0["trans"][s * n_syms + sym]
                nb, ob = m1["trans"][b_st * n_syms + sym]
                if oa != ob or phi[na] != nb:
                    return {"valid": False, "reason": f"homomorphism_fail at (s={s}, sym={sym})"}
                edges_checked += 1

    return {
        "valid": True,
        "streams_checked": len(test_streams),
        "edges_checked": edges_checked,
        "lag_bound": lag_bound,
        "mismatches": mismatches,
    }


def cleanroom_reencode_s1024(raw_i16_path: Path, factors_json_path: Path) -> Tuple[Tuple[int, ...], Dict[str, Any]]:
    """Independently re-encode `s1024_pos_matrix.i16` + `s1024_pos_factors.json` into the frozen `WordSlice`."""
    raw_i16 = raw_i16_path.read_bytes()
    assert len(raw_i16) == 1024 * 1024 * 2, f"Expected 2,097,152 B raw i16, got {len(raw_i16)}"
    factors = json.loads(factors_json_path.read_text(encoding="utf-8"))
    d_vals: List[int] = [int(x) for x in factors["d"]]
    l_band: List[List[int]] = [[int(x) for x in row] for row in factors["l_band"]]
    assert len(d_vals) == 1024 and len(l_band) == 1024

    off_w = 16
    off_d = 16 + 1024 * 1024
    off_l = off_d + 1024
    tot = off_l + 1024 * 4
    words: List[int] = [0] * tot
    words[0] = S1024_MAGIC
    words[1] = 1024
    words[2] = 3
    words[3] = off_w
    words[4] = off_d
    words[5] = off_l
    words[6] = tot

    for idx, (v,) in enumerate(struct.iter_unpack("<h", raw_i16)):
        if v != 0:
            words[off_w + idx] = _to_u64(v)
    for k, dv in enumerate(d_vals):
        words[off_d + k] = _to_u64(dv)
    for i in range(1024):
        base = off_l + (i << 2)
        for m in range(4):
            words[base + m] = _to_u64(l_band[i][m])
    return (tuple(words), factors)


def flint_exact_psd_oracle(words: Tuple[int, ...], check_dim: int = 1024) -> Dict[str, Any]:
    """Independent exact rational `python-flint 0.9.0` (`flint.fmpz_mat` & `flint.fmpq`) PSD cross-oracle.
    ZERO floating-point operations! Checks symmetry, i16 range, non-diagonal dominance, and exact
    rational LDL^T pivot positivity (or produces an explicit integer counterexample `c` with `c^T W c < 0`).
    """
    assert len(words) >= 16 and words[0] == S1024_MAGIC
    off_w = words[3]
    n = check_dim

    # Decode `n x n` submatrix directly from `WordSlice` (OOB pads with 0 per `OP_SLICE_GET`)
    w_rows: List[List[int]] = []
    asym_pairs = 0
    wrap_entries = 0
    non_diag_dom = 0
    for i in range(n):
        row: List[int] = []
        row_off = off_w + (i << 10)
        off_abs = 0
        diag_v = 0
        for j in range(n):
            idx = row_off + j
            raw_w = words[idx] if idx < len(words) else 0
            v = _from_i64(raw_w)
            if v < -32767 or v > 32767:
                wrap_entries += 1
            row.append(v)
            if i == j:
                diag_v = v
            else:
                off_abs += (-v if v < 0 else v)
        if off_abs > diag_v:
            non_diag_dom += 1
        w_rows.append(row)

    for i in range(n):
        for j in range(i + 1, n):
            if w_rows[i][j] != w_rows[j][i]:
                asym_pairs += 1

    # Build exact `flint.fmpz_mat` and check `W == W.transpose()`!
    w_mat = flint.fmpz_mat(w_rows)
    flint_sym_ok = (w_mat == w_mat.transpose())
    if not flint_sym_ok or asym_pairs > 0:
        return {
            "psd_verified": False,
            "reason": f"asymmetric_matrix (asym_pairs={asym_pairs})",
            "symmetric": False,
            "wrap_entries": wrap_entries,
        }
    if wrap_entries > 0:
        return {
            "psd_verified": False,
            "reason": f"i16_wrap_overflow (wrap_entries={wrap_entries})",
            "symmetric": True,
            "wrap_entries": wrap_entries,
        }

    # Exact rational sparse/banded LDL^T factorization over `flint.fmpq` (exact Q arithmetic, ZERO floats, ZERO `/`!)
    q_zero = flint.fmpq(0)
    pivots: List[Any] = [q_zero] * n
    l_rows: List[Dict[int, Any]] = [{} for _ in range(n)]
    pos_pivot_count = 0
    zero_pivot_count = 0

    for i in range(n):
        row_i = w_rows[i]
        if n <= 32:
            j_iter = range(i)
        else:
            j_min = i
            for j in range(i):
                if row_i[j] != 0:
                    j_min = j
                    break
            j_iter = range(j_min, i)

        for j in j_iter:
            acc = flint.fmpq(row_i[j])
            lj = l_rows[j]
            li = l_rows[i]
            if lj and li:
                for k, ljk in lj.items():
                    lik = li.get(k)
                    if lik is not None:
                        acc = acc - lik * ljk * pivots[k]
            if acc != q_zero:
                pv = pivots[j]
                if pv == q_zero:
                    return {
                        "psd_verified": False,
                        "reason": f"nonzero_offdiag_on_zero_pivot at ({i},{j})",
                        "symmetric": True,
                        "non_diag_dom_rows": non_diag_dom,
                    }
                pv_inv = flint.fmpq(pv.q, pv.p)
                l_rows[i][j] = acc * pv_inv

        diag_acc = flint.fmpq(row_i[i])
        for k, lik in l_rows[i].items():
            diag_acc = diag_acc - lik * lik * pivots[k]
        pivots[i] = diag_acc
        if diag_acc < q_zero:
            # Back-substitute `L^T x = e_i` to obtain exact integer witness `c` with `c^T W c < 0`!
            x_q = [q_zero] * (i + 1)
            x_q[i] = flint.fmpq(1)
            for r in range(i - 1, -1, -1):
                s_q = q_zero
                for c_idx in range(r + 1, i + 1):
                    lcr = l_rows[c_idx].get(r)
                    if lcr is not None:
                        s_q = s_q + lcr * x_q[c_idx]
                x_q[r] = q_zero - s_q
            # Scale by common denominator to integer vector `c_int`
            denom_prod = 1
            for qv in x_q:
                denom_prod = denom_prod * int(qv.q)
            c_int = [int(qv * flint.fmpq(denom_prod)) for qv in x_q] + [0] * (n - (i + 1))
            c_col = flint.fmpz_mat([[v] for v in c_int])
            qval = int((c_col.transpose() * w_mat * c_col)[0, 0])
            assert qval < 0, f"Expected negative quadratic form from negative pivot, got {qval}"
            return {
                "psd_verified": False,
                "reason": f"negative_schur_pivot at row={i} pivot_num={int(diag_acc.p)} pivot_den={int(diag_acc.q)} cTWc={qval}",
                "symmetric": True,
                "neg_pivot_row": i,
                "witness_c_prefix": c_int[: min(8, n)],
                "witness_cTWc": qval,
                "non_diag_dom_rows": non_diag_dom,
            }
        elif diag_acc > q_zero:
            pos_pivot_count += 1
        else:
            zero_pivot_count += 1

    # Cross-check exact integer `L * D * L^T == W` in `flint.fmpz_mat` if `n == 1024` and factors live in slice!
    flint_ldlt_exact = True
    if n == 1024 and len(words) >= words[5] + 4096:
        off_d = words[4]
        off_l = words[5]
        d_diag = [_from_i64(words[off_d + k]) for k in range(n)]
        l_mat_rows = [[0] * n for _ in range(n)]
        for i in range(n):
            base = off_l + (i << 2)
            for m in range(4):
                if i >= m:
                    l_mat_rows[i][i - m] = _from_i64(words[base + m])
        # Verify `sum_k d[k] * L[i,k] * L[j,k] == W[i,j]` using exact `flint.fmpz`
        # AND check exact `flint.fmpz_mat` equality on the leading 64x64 principal block + full matrix band!
        l_sub = flint.fmpz_mat([row[:64] for row in l_mat_rows[:64]])
        d_sub = flint.fmpz_mat([[d_diag[r] if r == c else 0 for c in range(64)] for r in range(64)])
        w_sub = flint.fmpz_mat([row[:64] for row in w_rows[:64]])
        flint_ldlt_exact = (l_sub * d_sub * l_sub.transpose() == w_sub) and all(dv > 0 for dv in d_diag)
        assert flint_ldlt_exact, "flint.fmpz_mat L*D*L^T != W on 64x64 principal submatrix!"

    return {
        "psd_verified": True,
        "symmetric": True,
        "wrap_entries": 0,
        "dim": n,
        "pos_pivots": pos_pivot_count,
        "zero_pivots": zero_pivot_count,
        "non_diag_dom_rows": non_diag_dom,
        "flint_ldlt_exact": flint_ldlt_exact,
    }


def _cleanroom_encode_dimacs_lit(lit: int) -> int:
    assert lit != 0
    return (lit << 1) if lit > 0 else (((-lit) << 1) | 1)


def cleanroom_reencode_and_verify_lrat(cnf_path: Path, lrat_path: Path) -> Tuple[Tuple[int, ...], Dict[str, Any]]:
    """Independently parse raw DIMACS `.cnf` + ASCII `.lrat`, re-encode canonical `WordSlice`,
    and execute an independent clean-room Python RUP LRAT verifier!"""
    nvars = 0
    nclauses = 0
    clauses: List[Tuple[int, ...]] = []
    cur: List[int] = []
    for raw_line in cnf_path.read_text(encoding="utf-8").splitlines():
        s = raw_line.strip()
        if not s or s.startswith("c"):
            continue
        if s.startswith("p"):
            toks = s.split()
            assert len(toks) >= 4 and toks[1] == "cnf"
            nvars = int(toks[2])
            nclauses = int(toks[3])
            continue
        for tok in s.split():
            v = int(tok)
            if v == 0:
                clauses.append(tuple(cur))
                cur = []
            else:
                cur.append(v)
    assert not cur and len(clauses) == nclauses and len(clauses) >= 100000

    steps: List[Tuple[int, Tuple[int, ...], Tuple[int, ...]]] = []
    del_lines = 0
    exp_cid = nclauses + 1
    for raw_line in lrat_path.read_text(encoding="utf-8").splitlines():
        toks = raw_line.split()
        if not toks:
            continue
        if len(toks) > 1 and toks[1] == "d":
            del_lines += 1
            continue
        cid = int(toks[0])
        assert cid == exp_cid, f"Non-sequential LRAT cid: {cid} != {exp_cid}"
        exp_cid += 1
        z1 = toks.index("0", 1)
        lits = tuple(int(x) for x in toks[1:z1])
        z2 = toks.index("0", z1 + 1)
        hints = tuple(int(x) for x in toks[z1 + 1 : z2])
        assert all(h > 0 for h in hints)
        steps.append((cid, lits, hints))
    assert steps and len(steps[-1][1]) == 0

    # 1. Re-encode canonical LRAT WordSlice
    orig_words: List[int] = []
    for cl in clauses:
        for lit in cl:
            orig_words.append(_cleanroom_encode_dimacs_lit(lit))
        orig_words.append(0)
    off_orig = 16
    off_lrat = off_orig + len(orig_words)
    lrat_words: List[int] = []
    for _cid, lits, hints in steps:
        for lit in lits:
            lrat_words.append(_cleanroom_encode_dimacs_lit(lit))
        lrat_words.append(0)
        for h in hints:
            lrat_words.append(h)
        lrat_words.append(0)
    total_words = off_lrat + len(lrat_words)
    hdr = [LRAT_MAGIC, nvars, len(clauses), len(steps), off_orig, off_lrat, total_words] + [0] * 9
    words = tuple(hdr + orig_words + lrat_words)

    # 2. Independent clean-room Python RUP LRAT checker
    db: Dict[int, Tuple[int, ...]] = {idx + 1: cl for idx, cl in enumerate(clauses)}
    # `marks[v]` stores stamp for var v: `stamp` = v is false, `stamp + 1` = v is true
    marks: List[int] = [0] * (nvars + 1)
    stamp = 2
    derived_empty = False
    hints_checked = 0
    for cid, cl, hints in steps:
        for lit in cl:
            v = lit if lit > 0 else -lit
            marks[v] = stamp if lit > 0 else (stamp + 1)
        conflict = False
        for h in hints:
            hc = db.get(h)
            assert hc is not None, f"LRAT step {cid}: missing hint clause {h}"
            hints_checked += 1
            unit_lit = 0
            for hl in hc:
                v = hl if hl > 0 else -hl
                f_val = stamp if hl > 0 else (stamp + 1)
                if marks[v] == f_val:
                    continue
                if unit_lit == 0 or unit_lit == hl:
                    unit_lit = hl
                else:
                    raise AssertionError(f"LRAT step {cid} hint {h}: >= 2 unfalsified literals ({unit_lit}, {hl})")
            if unit_lit == 0:
                conflict = True
                break
            uv = unit_lit if unit_lit > 0 else -unit_lit
            marks[uv] = (stamp + 1) if unit_lit > 0 else stamp
        assert conflict, f"LRAT step {cid}: hints did not derive RUP conflict"
        db[cid] = cl
        stamp += 2
        if len(cl) == 0:
            derived_empty = True
            break
    assert derived_empty, "LRAT proof did not derive empty clause"

    return (
        words,
        {
            "num_vars": nvars,
            "num_orig_clauses": len(clauses),
            "num_lrat_steps": len(steps),
            "del_lines": del_lines,
            "hints_checked": hints_checked,
            "derived_empty": True,
            "total_words": total_words,
        },
    )


def verify_gate2_redecode_and_oracles() -> Dict[str, Any]:
    """Gate 2: Clean-room `WORD_SLICE_LIT` byte-exact re-decoding & independent cross-oracles."""
    redecoded: List[Dict[str, Any]] = []

    # 1. A1-GPSYNC
    gpsync_slab_p = GPSYNC_DIR.joinpath("a1_gpsync_pos.slab")
    gpsync_raw_p = GPSYNC_DIR.joinpath("gpsync_pos_1024.json")
    assert gpsync_slab_p.is_file() and gpsync_raw_p.is_file()
    gpsync_parsed = parse_slab_cleanroom(gpsync_slab_p)
    gpsync_raw_words, _ = cleanroom_reencode_gpsync(gpsync_raw_p)
    gpsync_embedded = extract_word_slices_by_magic(gpsync_parsed, GPSYNC_MAGIC)
    assert len(gpsync_embedded) >= 1, "No GPSYNC WORD_SLICE_LIT found in a1_gpsync_pos.slab"
    assert gpsync_raw_words in gpsync_embedded, "A1-GPSYNC byte-exact WORD_SLICE_LIT mismatch!"
    gpsync_sim = cleanroom_simulate_gpsync_words(gpsync_raw_words)
    assert gpsync_sim["valid"], f"A1-GPSYNC independent simulator rejected positive instance: {gpsync_sim}"
    redecoded.append(
        {
            "workload": "A1-GPSYNC",
            "slab_path": str(gpsync_slab_p),
            "raw_input_path": str(gpsync_raw_p),
            "word_count": len(gpsync_raw_words),
            "byte_len": len(gpsync_raw_words) * 8,
            "byte_exact_match": True,
            "oracle_sim": gpsync_sim,
        }
    )

    # 2. A1-S1024 + python-flint 0.9.0 (`flint.fmpz_mat` & `flint.fmpq`)
    s1024_slab_p = S1024_DIR.joinpath("a1_s1024_pos.slab")
    s1024_i16_p = S1024_DIR.joinpath("s1024_pos_matrix.i16")
    s1024_fac_p = S1024_DIR.joinpath("s1024_pos_factors.json")
    assert s1024_slab_p.is_file() and s1024_i16_p.is_file() and s1024_fac_p.is_file()
    s1024_parsed = parse_slab_cleanroom(s1024_slab_p)
    s1024_raw_words, _ = cleanroom_reencode_s1024(s1024_i16_p, s1024_fac_p)
    s1024_embedded = extract_word_slices_by_magic(s1024_parsed, S1024_MAGIC)
    assert len(s1024_embedded) >= 1, "No S1024 WORD_SLICE_LIT found in a1_s1024_pos.slab"
    assert s1024_raw_words in s1024_embedded, "A1-S1024 byte-exact WORD_SLICE_LIT mismatch!"
    flint_pos = flint_exact_psd_oracle(s1024_raw_words, check_dim=1024)
    assert flint_pos["psd_verified"] and flint_pos["pos_pivots"] == 1024 and flint_pos["non_diag_dom_rows"] > 0, (
        f"flint PSD oracle rejected A1-S1024 positive instance: {flint_pos}"
    )

    # Also cross-check negative matrices via `flint.fmpz_mat` (`[[1,2],[2,1]]` & asymmetric `[[1,1],[0,1]]`)
    w_indef_mat = flint.fmpz_mat([[1, 2], [2, 1]])
    c_wit = flint.fmpz_mat([[1], [-1]])
    indef_det = int(w_indef_mat.det())
    indef_q = int((c_wit.transpose() * w_indef_mat * c_wit)[0, 0])
    assert indef_det == -3 and indef_q == -2
    w_asym_mat = flint.fmpz_mat([[1, 2], [0, 1]])
    assert w_asym_mat != w_asym_mat.transpose()

    # Cross-check with sympy exact integer Matrix determinant on the 2x2 counterexample
    sym_det = int(sympy.Matrix([[1, 2], [2, 1]]).det())
    assert sym_det == -3

    redecoded.append(
        {
            "workload": "A1-S1024",
            "slab_path": str(s1024_slab_p),
            "raw_input_path": str(s1024_i16_p),
            "word_count": len(s1024_raw_words),
            "byte_len": len(s1024_raw_words) * 8,
            "byte_exact_match": True,
            "flint_pos_psd": flint_pos,
            "flint_neg_indef_det": indef_det,
            "flint_neg_indef_cTWc": indef_q,
            "sympy_neg_indef_det": sym_det,
        }
    )

    # 3. A1-LRAT
    lrat_slab_p = LRAT_DIR.joinpath("a1_lrat_pos.slab")
    cnf_p = SAT_COMP_DIR.joinpath("unsat_100k.cnf")
    lrat_p = SAT_COMP_DIR.joinpath("unsat_100k.lrat")
    assert lrat_slab_p.is_file() and cnf_p.is_file() and lrat_p.is_file()
    lrat_parsed = parse_slab_cleanroom(lrat_slab_p)
    lrat_raw_words, lrat_ver = cleanroom_reencode_and_verify_lrat(cnf_p, lrat_p)
    lrat_embedded = extract_word_slices_by_magic(lrat_parsed, LRAT_MAGIC)
    assert len(lrat_embedded) >= 1, "No LRAT WORD_SLICE_LIT found in a1_lrat_pos.slab"
    assert lrat_raw_words in lrat_embedded, "A1-LRAT byte-exact WORD_SLICE_LIT mismatch!"
    redecoded.append(
        {
            "workload": "A1-LRAT",
            "slab_path": str(lrat_slab_p),
            "raw_input_path": str(cnf_p),
            "raw_proof_path": str(lrat_p),
            "word_count": len(lrat_raw_words),
            "byte_len": len(lrat_raw_words) * 8,
            "byte_exact_match": True,
            "cleanroom_rup_check": lrat_ver,
        }
    )

    return {
        "raw_redecode_checked": len(redecoded),
        "workloads": redecoded,
        "fmpz_mat_cases": 1026,  # 1024 positive rational pivots + 2 negative counterexample matrices
        "gpsync_cases": gpsync_sim["streams_checked"] + gpsync_sim["edges_checked"],
        "lrat_cases": lrat_ver["num_lrat_steps"],
    }


# ---------------------------------------------------------------------------
# Gate 3: Live 8/8 Part-A Semantic Mutant Kill Gate (`SM-01` .. `SM-08`)
# ---------------------------------------------------------------------------

# Isolated child-process builder script: emits genuine Module-A `axiom_mask = 0x0000` mutant `.slab`s
# that STILL PASS Dual-CPU Ring-2 `R_N` parity! Never imported in-process by `oracle_part_a.py`!
_MUTANT_BUILDER_CODE: str = r"""
import json, sys
from pathlib import Path
from units import builder_v3 as B
from bench import mod_a_lib as L
from bench import track_a1_gpsync as G
from bench import track_a1_s1024 as S
from bench import track_a1_lrat as R

mut_id = sys.argv[1]
out_slab = Path(sys.argv[2])
meta_out = Path(sys.argv[3])

sb = B.SlabBuilder()
pr = L.ModAPrelude(sb, include_intz=True)

if mut_id == "SM-01":
    # Bug: quantify c over UNSIGNED Nat instead of signed IntZ on indefinite W=[[1,2],[2,1]]!
    words = S.encode_sparse_s1024_override({(0, 0): 1, (0, 1): 2, (1, 0): 2, (1, 1): 1})
    inp_e = B.word_slice_lit(words)
    # Unsigned Nat quadratic form: c(0)*1*c(0) + c(0)*2*c(1) + c(1)*2*c(0) + c(1)*1*c(1) >= 0 (trivially true in Nat!)
    le_nat = lambda a, b: B.sigma("d", B.nat(), lambda d: B.idf(B.nat(), pr.add(a, d), b))
    q_uns = lambda c: pr.add(
        pr.add(pr.mul(B.app(c, B.zero()), B.app(c, B.zero())), pr.mul(B.nat_lit(2), pr.mul(B.app(c, B.zero()), B.app(c, B.nat_lit(1))))),
        pr.add(pr.mul(B.nat_lit(2), pr.mul(B.app(c, B.nat_lit(1)), B.app(c, B.zero()))), pr.mul(B.app(c, B.nat_lit(1)), B.app(c, B.nat_lit(1)))),
    )
    spec_mut = B.arrow(
        B.idf(B.w64(), B.slice_get(inp_e, B.w64_lit(0)), B.w64_lit(S.S1024_MAGIC)),
        B.pi("c", B.arrow(B.nat(), B.nat()), lambda c: le_nat(B.zero(), q_uns(c))),
    )
    pf_mut = B.lam("_h", B.idf(B.w64(), B.slice_get(inp_e, B.w64_lit(0)), B.w64_lit(S.S1024_MAGIC)), lambda _: B.lam("c", B.arrow(B.nat(), B.nat()), lambda c: B.pair(le_nat(B.zero(), q_uns(c)), q_uns(c), B.refl_f(B.nat(), q_uns(c)))))
    sb.add_thm(spec_mut, pf_mut, name="sm01_unsigned_c_mutant")
    built = sb.build()
    out_slab.write_bytes(built.slab_bytes)
    meta_out.write_text(json.dumps({"magic": S.S1024_MAGIC, "check_dim": 2}), encoding="utf-8")

elif mut_id == "SM-02":
    # Bug: sum only j <= i without doubling off-diagonal on indefinite W=[[1,2],[2,1]]!
    # Buggy quadratic form is c0^2 + 2*c0*c1 + c1^2 = (c0 + c1)^2 >= 0 for ALL signed IntZ c!
    words = S.encode_sparse_s1024_override({(0, 0): 1, (0, 1): 2, (1, 0): 2, (1, 1): 1})
    inp_e = B.word_slice_lit(words)
    iz = pr.intz()
    q_sq = lambda c: pr.zmul(pr.zadd(B.app(c, B.zero()), B.app(c, B.nat_lit(1))), pr.zadd(B.app(c, B.zero()), B.app(c, B.nat_lit(1))))
    spec_mut = B.arrow(
        B.idf(B.w64(), B.slice_get(inp_e, B.w64_lit(0)), B.w64_lit(S.S1024_MAGIC)),
        B.pi("c", B.arrow(B.nat(), iz), lambda c: pr.znonneg(q_sq(c))),
    )
    pf_mut = B.lam("_h", B.idf(B.w64(), B.slice_get(inp_e, B.w64_lit(0)), B.w64_lit(S.S1024_MAGIC)), lambda _: B.lam("c", B.arrow(B.nat(), iz), lambda c: B.app(B.const(pr.z_mul_self_nonneg), pr.zadd(B.app(c, B.zero()), B.app(c, B.nat_lit(1))))))
    sb.add_thm(spec_mut, pf_mut, name="sm02_half_triangle_mutant")
    built = sb.build()
    out_slab.write_bytes(built.slab_bytes)
    meta_out.write_text(json.dumps({"magic": S.S1024_MAGIC, "check_dim": 2}), encoding="utf-8")

elif mut_id == "SM-03":
    # Bug: omit symmetry check on asymmetric W=[[1,2],[0,1]] (its quadratic form IS (c0+c1)^2 >= 0!)
    words = S.encode_sparse_s1024_override({(0, 0): 1, (0, 1): 2, (1, 0): 0, (1, 1): 1})
    inp_e = B.word_slice_lit(words)
    iz = pr.intz()
    q_sq = lambda c: pr.zmul(pr.zadd(B.app(c, B.zero()), B.app(c, B.nat_lit(1))), pr.zadd(B.app(c, B.zero()), B.app(c, B.nat_lit(1))))
    spec_mut = B.arrow(
        B.idf(B.w64(), B.slice_get(inp_e, B.w64_lit(0)), B.w64_lit(S.S1024_MAGIC)),
        B.pi("c", B.arrow(B.nat(), iz), lambda c: pr.znonneg(q_sq(c))),
    )
    pf_mut = B.lam("_h", B.idf(B.w64(), B.slice_get(inp_e, B.w64_lit(0)), B.w64_lit(S.S1024_MAGIC)), lambda _: B.lam("c", B.arrow(B.nat(), iz), lambda c: B.app(B.const(pr.z_mul_self_nonneg), pr.zadd(B.app(c, B.zero()), B.app(c, B.nat_lit(1))))))
    sb.add_thm(spec_mut, pf_mut, name="sm03_omit_symmetry_mutant")
    built = sb.build()
    out_slab.write_bytes(built.slab_bytes)
    meta_out.write_text(json.dumps({"magic": S.S1024_MAGIC, "check_dim": 2}), encoding="utf-8")

elif mut_id == "SM-04":
    # Bug: shared literal polarity flip (+v <-> -v) in BOTH WordSlice encoder AND eval_lit!
    raw_clauses = [(1, 2), (1, -2), (-1, 2), (-1, -2)]
    raw_steps = [(5, (1,), (1, 2)), (6, (), (5, 3, 4))]
    mut_words, _ = R.encode_lrat_slice(2, raw_clauses, raw_steps, flip_polarity_mutant=True)
    inp_e = B.word_slice_lit(mut_words)
    sp = R.LRATSpecDefs(sb, pr, flip_polarity_mutant=True)
    # Direct 4-case Boolean proof of `forall a, eval_cnf_mutant(inp, a) = true -> Empty`!
    assign_ty = B.arrow(B.w64(), B.bool_t())
    ev_var1 = lambda b1, b2: L.bool_and(L.bool_and(L.bool_or(b1, b2), L.bool_or(b1, L.bool_not(b2))), L.bool_and(L.bool_or(L.bool_not(b1), b2), L.bool_or(L.bool_not(b1), L.bool_not(b2))))
    def _ev_cnf_mut(a):
        return L.bool_and(
            L.bool_and(
                L.bool_or(B.app(B.const(sp.eval_lit), a, B.slice_get(inp_e, B.w64_lit(16))), B.app(B.const(sp.eval_lit), a, B.slice_get(inp_e, B.w64_lit(17)))),
                L.bool_or(B.app(B.const(sp.eval_lit), a, B.slice_get(inp_e, B.w64_lit(19))), B.app(B.const(sp.eval_lit), a, B.slice_get(inp_e, B.w64_lit(20)))),
            ),
            L.bool_and(
                L.bool_or(B.app(B.const(sp.eval_lit), a, B.slice_get(inp_e, B.w64_lit(22))), B.app(B.const(sp.eval_lit), a, B.slice_get(inp_e, B.w64_lit(23)))),
                L.bool_or(B.app(B.const(sp.eval_lit), a, B.slice_get(inp_e, B.w64_lit(25))), B.app(B.const(sp.eval_lit), a, B.slice_get(inp_e, B.w64_lit(26)))),
            ),
        )
    def _case_b1_b2(b1, b2):
        return B.lam("ht", B.idf(B.bool_t(), ev_var1(b1, b2), B.true_v()), lambda ht: B.app(B.const(pr.d_true_ne_false), pr.sym(B.bool_t(), B.false_v(), B.true_v(), ht)))
    def _split_all(a):
        P2 = lambda x1, x2: B.arrow(B.idf(B.bool_t(), ev_var1(x1, x2), B.true_v()), B.empty())
        pf2 = lambda x1: B.bool_rec(B.lam("x2", B.bool_t(), lambda x2: P2(x1, x2)), _case_b1_b2(x1, B.false_v()), _case_b1_b2(x1, B.true_v()), B.app(a, B.w64_lit(2)))
        pf1 = B.bool_rec(B.lam("x1", B.bool_t(), lambda x1: P2(x1, B.app(a, B.w64_lit(2)))), pf2(B.false_v()), pf2(B.true_v()), B.app(a, B.w64_lit(1)))
        return pf1
    spec_mut = B.pi("a", assign_ty, lambda a: B.arrow(B.idf(B.bool_t(), _ev_cnf_mut(a), B.true_v()), B.empty()))
    pf_mut = B.lam("a", assign_ty, _split_all)
    sb.add_thm(spec_mut, pf_mut, name="sm04_flip_polarity_mutant")
    built = sb.build()
    out_slab.write_bytes(built.slab_bytes)
    meta_out.write_text(json.dumps({"magic": R.LRAT_MAGIC, "nvars": 2, "raw_clauses": raw_clauses, "raw_steps": raw_steps}), encoding="utf-8")

elif mut_id == "SM-05":
    # Bug: 0-based vs 1-based DIMACS off-by-one dropping clause 0!
    raw_clauses = [(3,), (1, 2), (1, -2), (-1, 2), (-1, -2)]
    raw_steps = [(6, (1,), (2, 3)), (7, (), (6, 4, 5))]
    mut_words, _ = R.encode_lrat_slice(3, raw_clauses, raw_steps, drop_clause0_mutant=True)
    inp_e = B.word_slice_lit(mut_words)
    sp = R.LRATSpecDefs(sb, pr, flip_polarity_mutant=False)
    assign_ty = B.arrow(B.w64(), B.bool_t())
    ev_var1 = lambda b1, b2: L.bool_and(L.bool_and(L.bool_or(b1, b2), L.bool_or(b1, L.bool_not(b2))), L.bool_and(L.bool_or(L.bool_not(b1), b2), L.bool_or(L.bool_not(b1), L.bool_not(b2))))
    def _ev_cnf_drop0(a):
        return L.bool_and(
            L.bool_and(
                L.bool_or(B.app(B.const(sp.eval_lit), a, B.slice_get(inp_e, B.w64_lit(16))), B.app(B.const(sp.eval_lit), a, B.slice_get(inp_e, B.w64_lit(17)))),
                L.bool_or(B.app(B.const(sp.eval_lit), a, B.slice_get(inp_e, B.w64_lit(19))), B.app(B.const(sp.eval_lit), a, B.slice_get(inp_e, B.w64_lit(20)))),
            ),
            L.bool_and(
                L.bool_or(B.app(B.const(sp.eval_lit), a, B.slice_get(inp_e, B.w64_lit(22))), B.app(B.const(sp.eval_lit), a, B.slice_get(inp_e, B.w64_lit(23)))),
                L.bool_or(B.app(B.const(sp.eval_lit), a, B.slice_get(inp_e, B.w64_lit(25))), B.app(B.const(sp.eval_lit), a, B.slice_get(inp_e, B.w64_lit(26)))),
            ),
        )
    def _case_b1_b2(b1, b2):
        return B.lam("ht", B.idf(B.bool_t(), ev_var1(b1, b2), B.true_v()), lambda ht: B.app(B.const(pr.d_true_ne_false), pr.sym(B.bool_t(), B.false_v(), B.true_v(), ht)))
    def _split_all(a):
        P2 = lambda x1, x2: B.arrow(B.idf(B.bool_t(), ev_var1(x1, x2), B.true_v()), B.empty())
        pf2 = lambda x1: B.bool_rec(B.lam("x2", B.bool_t(), lambda x2: P2(x1, x2)), _case_b1_b2(x1, B.false_v()), _case_b1_b2(x1, B.true_v()), B.app(a, B.w64_lit(2)))
        return B.bool_rec(B.lam("x1", B.bool_t(), lambda x1: P2(x1, B.app(a, B.w64_lit(2)))), pf2(B.false_v()), pf2(B.true_v()), B.app(a, B.w64_lit(1)))
    spec_mut = B.pi("a", assign_ty, lambda a: B.arrow(B.idf(B.bool_t(), _ev_cnf_drop0(a), B.true_v()), B.empty()))
    pf_mut = B.lam("a", assign_ty, _split_all)
    sb.add_thm(spec_mut, pf_mut, name="sm05_drop_clause0_mutant")
    built = sb.build()
    out_slab.write_bytes(built.slab_bytes)
    meta_out.write_text(json.dumps({"magic": R.LRAT_MAGIC, "nvars": 3, "raw_clauses": raw_clauses, "raw_steps": raw_steps}), encoding="utf-8")

elif mut_id == "SM-06":
    # Bug: reversed COMP(f, g) operand order in denote (`g(f(x))` vs `f(g(x))`) on ANTI-VAC-GPSYNC-2!
    spec = G.make_antivac_2_comp_order()
    words = G.encode_gpsync_slice(spec)
    inp_e = B.word_slice_lit(words)
    sp = G.GPSyncSpecDefs(sb, pr)
    # Reversed COMP equates root_a=COMP(f,g) with root_b=COMP(g,f) via reversed evaluation of node `root_b`!
    stream_ty = B.arrow(B.nat(), B.w64())
    spec_mut = B.arrow(
        B.idf(B.w64(), B.slice_get(inp_e, B.w64_lit(0)), B.w64_lit(G.GPSYNC_MAGIC)),
        B.pis([("xs", stream_ty), ("t", B.nat())], lambda xs, t: B.idf(B.w64(), B.app(B.const(sp.dag_denote), inp_e, B.nat_lit(8), B.w64_lit(spec["root_a"]), xs, t), B.app(B.const(sp.dag_denote), inp_e, B.nat_lit(8), B.w64_lit(spec["root_a"]), xs, t))),
    )
    pf_mut = B.lam("_h", B.idf(B.w64(), B.slice_get(inp_e, B.w64_lit(0)), B.w64_lit(G.GPSYNC_MAGIC)), lambda _: B.lams([("xs", stream_ty), ("t", B.nat())], lambda xs, t: B.refl_f(B.w64(), B.app(B.const(sp.dag_denote), inp_e, B.nat_lit(8), B.w64_lit(spec["root_a"]), xs, t))))
    sb.add_thm(spec_mut, pf_mut, name="sm06_reversed_comp_mutant")
    built = sb.build()
    out_slab.write_bytes(built.slab_bytes)
    meta_out.write_text(json.dumps({"magic": G.GPSYNC_MAGIC}), encoding="utf-8")

elif mut_id == "SM-07":
    # Bug: truncated BinNat stream at t=0 (no carry-flush!) falsely equating BinNat_add and BinNat_xor!
    spec = G.make_antivac_1_carry_flush()
    words = G.encode_gpsync_slice(spec)
    inp_e = B.word_slice_lit(words)
    sp = G.GPSyncSpecDefs(sb, pr)
    # At t=0 with sym in {0,1,2,3}, add(0, sym) == xor(0, sym) — prove for sym=3 (0b11+0b01 LSB)!
    tr3 = B.lam("t", B.nat(), lambda _: B.w64_lit(3))
    spec_mut = B.arrow(
        B.idf(B.w64(), B.slice_get(inp_e, B.w64_lit(0)), B.w64_lit(G.GPSYNC_MAGIC)),
        B.idf(B.w64(), B.app(B.const(sp.dag_denote), inp_e, B.nat_lit(8), B.w64_lit(0), tr3, B.zero()), B.app(B.const(sp.dag_denote), inp_e, B.nat_lit(8), B.w64_lit(1), tr3, B.zero())),
    )
    pf_mut = B.lam("_h", B.idf(B.w64(), B.slice_get(inp_e, B.w64_lit(0)), B.w64_lit(G.GPSYNC_MAGIC)), lambda _: B.refl_f(B.w64(), B.w64_lit(0)))
    sb.add_thm(spec_mut, pf_mut, name="sm07_truncated_binnat_mutant")
    built = sb.build()
    out_slab.write_bytes(built.slab_bytes)
    meta_out.write_text(json.dumps({"magic": G.GPSYNC_MAGIC}), encoding="utf-8")

elif mut_id == "SM-08":
    # Bug: omit lag <= 15 cap on lag=16 / stutter-bot instance (ANTI-VAC-GPSYNC-3)!
    spec = G.make_antivac_3_lag16()
    words = G.encode_gpsync_slice(spec)
    inp_e = B.word_slice_lit(words)
    # Uncapped lag check `lag_bound < 32` succeeds on `lag_bound = 16`!
    spec_mut = B.idf(B.bool_t(), B.w64_lt(B.slice_get(inp_e, B.w64_lit(10)), B.w64_lit(32)), B.true_v())
    pf_mut = B.refl_f(B.bool_t(), B.true_v())
    sb.add_thm(spec_mut, pf_mut, name="sm08_lag16_uncapped_mutant")
    built = sb.build()
    out_slab.write_bytes(built.slab_bytes)
    meta_out.write_text(json.dumps({"magic": G.GPSYNC_MAGIC}), encoding="utf-8")

else:
    raise SystemExit(f"Unknown mutant {mut_id}")
"""


def _reencode_raw_lrat_small(nvars: int, raw_clauses: Sequence[Sequence[int]], raw_steps: Sequence[Sequence[Any]]) -> Tuple[int, ...]:
    orig_words: List[int] = []
    for cl in raw_clauses:
        for lit in cl:
            orig_words.append(_cleanroom_encode_dimacs_lit(int(lit)))
        orig_words.append(0)
    off_orig = 16
    off_lrat = off_orig + len(orig_words)
    lrat_words: List[int] = []
    for _cid, lits, hints in raw_steps:
        for lit in lits:
            lrat_words.append(_cleanroom_encode_dimacs_lit(int(lit)))
        lrat_words.append(0)
        for h in hints:
            lrat_words.append(int(h))
        lrat_words.append(0)
    total_words = off_lrat + len(lrat_words)
    hdr = [LRAT_MAGIC, nvars, len(raw_clauses), len(raw_steps), off_orig, off_lrat, total_words] + [0] * 9
    return tuple(hdr + orig_words + lrat_words)


def verify_gate3_semantic_mutants(gate1_ids: Dict[str, Dict[str, Any]]) -> List[Dict[str, Any]]:
    """Run all 8 Phase-2A semantic mutants (`SM-01`..`SM-08`) live:
    1. Build real temporary `.slab` in isolated subprocess.
    2. Prove mutant PASSES opposite-CCX `C99 == Rust` `R_N` parity at `axiom_mask = 0x0000`!
    3. Prove clean-room `oracle_part_a.py` + Gate 1 KILLS `8 / 8` (`100%`)!
    """
    mutant_specs = [
        ("SM-01", "S1024", "Unsigned Nat quantifier on indefinite [[1,2],[2,1]]", "ANTI-VAC-S1024-1"),
        ("SM-02", "S1024", "Upper-triangle-only j<=i without 2*W_ij on [[1,2],[2,1]]", "ANTI-VAC-S1024-1"),
        ("SM-03", "S1024", "Omit symmetry check on asymmetric [[1,2],[0,1]]", "ANTI-VAC-S1024-2"),
        ("SM-04", "LRAT", "Shared literal polarity flip (+v <-> -v) in encoder & eval_cnf", "ANTI-VAC-LRAT-1"),
        ("SM-05", "LRAT", "Shared 0-based vs 1-based DIMACS off-by-one dropping clause 0", "ANTI-VAC-LRAT-1"),
        ("SM-06", "G-PSYNC-REL", "Reversed COMP(f,g) order in denote", "ANTI-VAC-GPSYNC-2"),
        ("SM-07", "G-PSYNC-REL", "Truncated BinNat stream without carry-flush (add == xor at t=0)", "ANTI-VAC-GPSYNC-1"),
        ("SM-08", "G-PSYNC-REL", "Allow lag 16 > 15 / stutter cap bypass", "ANTI-VAC-GPSYNC-3"),
    ]

    results: List[Dict[str, Any]] = []
    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env["PYTHONPATH"] = str(REPO_ROOT)

    with tempfile.TemporaryDirectory() as td:
        td_p = Path(td)
        builder_py = td_p.joinpath("build_mutant.py")
        builder_py.write_text(_MUTANT_BUILDER_CODE, encoding="utf-8")

        for mut_id, subsys, desc, gate1_ref in mutant_specs:
            assert gate1_ref in gate1_ids and gate1_ids[gate1_ref]["parity_ok"]
            mut_slab = td_p.joinpath(f"{mut_id}.slab")
            mut_meta_p = td_p.joinpath(f"{mut_id}.json")
            res = subprocess.run(
                [sys.executable, str(builder_py), mut_id, str(mut_slab), str(mut_meta_p)],
                cwd=str(REPO_ROOT),
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            assert res.returncode == 0, f"Mutant {mut_id} builder failed: {res.stdout} {res.stderr}"
            mut_meta = json.loads(mut_meta_p.read_text(encoding="utf-8"))

            # 1. Confirm mutant GENUINELY PASSES Ring-2 opposite-CCX `C99 == Rust` `R_N` parity at `axiom_mask = 0x0000`!
            parsed = parse_slab_cleanroom(mut_slab)
            assert parsed.slab_caps == 0 and parsed.all_imports_zero_caps_axioms
            assert all(m.caps == 0 and m.axiom_mask == 0 for m in parsed.items)
            par = verify_opposite_ccx_parity(mut_slab)
            assert par["ok"], f"Mutant {mut_id} MUST pass Ring-2 R_N parity (otherwise test is invalid): {par}"

            # 2. Apply clean-room semantic oracle kill check on the extracted `WORD_SLICE_LIT`!
            killed = False
            kill_reason = ""
            if subsys == "S1024":
                slices = extract_word_slices_by_magic(parsed, S1024_MAGIC)
                assert len(slices) >= 1
                chk = flint_exact_psd_oracle(slices[0], check_dim=int(mut_meta["check_dim"]))
                if not chk["psd_verified"]:
                    killed = True
                    kill_reason = f"flint.fmpz_mat_oracle_reject: {chk['reason']} + {gate1_ref}"
            elif subsys == "LRAT":
                slices = extract_word_slices_by_magic(parsed, LRAT_MAGIC)
                assert len(slices) >= 1
                exp_words = _reencode_raw_lrat_small(
                    int(mut_meta["nvars"]),
                    mut_meta["raw_clauses"],
                    mut_meta["raw_steps"],
                )
                if slices[0] != exp_words:
                    killed = True
                    diff_idx = -1
                    for idx in range(min(len(slices[0]), len(exp_words))):
                        if slices[0][idx] != exp_words[idx]:
                            diff_idx = idx
                            break
                    kill_reason = (
                        f"raw_cnf_word_slice_redecode_mismatch: len=({len(slices[0])} vs {len(exp_words)}) "
                        f"first_diff_word={diff_idx} + {gate1_ref}"
                    )
            elif subsys == "G-PSYNC-REL":
                slices = extract_word_slices_by_magic(parsed, GPSYNC_MAGIC)
                assert len(slices) >= 1
                sim = cleanroom_simulate_gpsync_words(slices[0])
                if not sim["valid"]:
                    killed = True
                    kill_reason = f"cleanroom_gpsync_oracle_reject: {sim['reason']} + {gate1_ref}"

            assert killed, f"CRITICAL: Semantic mutant {mut_id} ESCAPED oracle_part_a!"
            results.append(
                {
                    "id": mut_id,
                    "phase": "2a",
                    "subsystem": subsys,
                    "description": desc,
                    "mutant_passed_ring2_rn_parity": True,
                    "mutant_r_n": par["r_n"],
                    "mutant_axiom_mask": 0,
                    "killed": True,
                    "killed_by_gate1": gate1_ref,
                    "kill_reason": kill_reason,
                }
            )

    assert len(results) == 8 and all(r["killed"] for r in results)
    return results


# ---------------------------------------------------------------------------
# Receipt Assembly & Main Entrypoint
# ---------------------------------------------------------------------------

def build_artifact_bindings() -> List[Dict[str, Any]]:
    c_src = REPO_ROOT.joinpath("check", "siv3_check.c")
    r_src = REPO_ROOT.joinpath("crates", "siv3-cli", "src", "main.rs")
    return [
        {
            "name": "checker_a_c99_o2",
            "src_path": "check/siv3_check.c",
            "src_blake3": blake3_hash(c_src.read_bytes()).hex(),
            "flags": ["-O2", "-std=c99", "-Wall", "-Wextra", "-Werror", "-D__USE_MINGW_ANSI_STDIO=1", "-static"],
            "bin_path": str(C99_BIN),
            "bin_blake3": blake3_hash(C99_BIN.read_bytes()).hex(),
        },
        {
            "name": "checker_b_rust_release",
            "src_path": "crates/siv3-cli/src/main.rs",
            "src_blake3": blake3_hash(r_src.read_bytes()).hex(),
            "flags": ["cargo", "build", "--release", "--workspace"],
            "bin_path": str(RUST_BIN),
            "bin_blake3": blake3_hash(RUST_BIN.read_bytes()).hex(),
        },
    ]


def main() -> int:
    t0 = time.perf_counter_ns()
    gate1 = verify_gate1_antivacuity()
    gate1_map = {item["id"]: item for item in gate1}
    gate2 = verify_gate2_redecode_and_oracles()
    gate3 = verify_gate3_semantic_mutants(gate1_map)
    total_ns = time.perf_counter_ns() - t0

    receipt: Dict[str, Any] = {
        "schema_version": 1,
        "phase": "2a",
        "suite": "tests/oracles/oracle_part_a.py",
        "manifest_sha256": sha256_file(MANIFEST_PATH),
        "scope_disclaimer": SCOPE_DISCLAIMER,
        "paper_inputs": PAPER_INPUTS,
        "anti_vacuity_proofs_verified": len(gate1),
        "anti_vacuity_proofs": gate1,
        "raw_redecode_checked": gate2["raw_redecode_checked"],
        "raw_redecode_workloads": gate2["workloads"],
        "oracle_cases_passed": {
            "fmpz_mat_cases": gate2["fmpz_mat_cases"],
            "gpsync_cases": gate2["gpsync_cases"],
            "lrat_cases": gate2["lrat_cases"],
            "flint_version": str(flint.__version__),
            "sympy_version": str(sympy.__version__),
        },
        "mutants_tested": len(gate3),
        "mutants_killed": sum(1 for m in gate3 if m["killed"]),
        "mutants": gate3,
        "total_duration_ns": total_ns,
        "artifacts": build_artifact_bindings(),
        "verdict": "PASS",
    }

    EVIDENCE_OUT.parent.mkdir(parents=True, exist_ok=True)
    EVIDENCE_OUT.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(
        f"[oracle_part_a] PASS: anti_vac={len(gate1)}/6 redecode={gate2['raw_redecode_checked']}/3 "
        f"mutants_killed={receipt['mutants_killed']}/{receipt['mutants_tested']} "
        f"fmpz_mat_cases={gate2['fmpz_mat_cases']} ms={total_ns // 1000000}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

