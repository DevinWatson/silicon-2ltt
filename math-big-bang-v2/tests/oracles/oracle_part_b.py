"""Clean-Room Semantic Anti-Vacuity & Cross-Oracle Gate for Phase 2B (`Bench-v3-Alpha` Part B).

Spec: `spec/SEMANTIC_ORACLE_GATE.md` (v3.3).
Isolation Law:
  - Runs strictly OFF the Cert Plane (`tests/oracles/`).
  - MAY import host `python-flint 0.9.0` (`flint`) and `sympy 1.14.0` (`sympy`) strictly as
    independent external cross-oracles.
  - NEVER imports `units/`, `kernels/`, `atlas/`, `proposers/`, `bench/`, `run_bb3_genesis.py`,
    `check/`, or `crates/` in-process.
  - Strictly ZERO floats and ZERO float-formatted metric strings in code and emitted JSON receipt.

Gates Enforced:
  1. Gate 1 — All 4/4 Mandatory Phase-2B `ANTI-VAC-EPROOF-1..4` AND All 4/4 `ANTI-VAC-ATLAS-1..4`
     Ring-2 Module-A `Spec(bad) -> Empty` Proofs (`axiom_mask = 0x0000`, `caps = 0`, syntactic
     `Pi (_ : Spec(bad)), Empty`, live opposite-CCX `C99 == Rust` `R_N` parity).
  2. Gate 2 — Clean-Room `WORD_SLICE_LIT` Byte-Exact Re-Decoding from raw external inputs
     (`E:\\math-big-bang-v2\\part_b_slabs\\eproof\\` & `E:\\math-big-bang-v2\\part_b_slabs\\atlas\\`)
     + Independent Boruvka `EProof` semantic verifier, independent finite-model witness verifier
       (`flint.fmpz_mat` + `sympy`), and independent `flint.fmpz_mat` Shrikhande vs `4x4` Rook
       (`srg(16,6,2,2)`, `0` vs `8` `K_4` cliques) & `C_6` vs `2*K_3` separation oracle.
  3. Gate 3 — Live 5/5 Part-B Semantic Mutant Kill Matrix (`SM-09` .. `SM-13`):
     Every mutant builds a real temporary `.slab` in an isolated subprocess, GENUINELY PASSES
     opposite-CCX `C99 == Rust` `R_N` parity at `axiom_mask = 0x0000`, `caps = 0`, and is
     KILLED (`5 / 5`) by this clean-room oracle + Gate 1!
"""

from __future__ import annotations

import collections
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
# Frozen Paths & Wire Magics (Zero Imports from Engine / Cert-Plane Modules!)
# ---------------------------------------------------------------------------

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
EVIDENCE_OUT: Path = REPO_ROOT.joinpath("evidence", "oracle_part_b.json")

MANIFEST_PATH: Path = Path(r"E:\math-big-bang-v2\bench_corpus\MANIFEST.sha256")
SLABS_ROOT: Path = Path(r"E:\math-big-bang-v2\part_b_slabs")
EPROOF_DIR: Path = SLABS_ROOT.joinpath("eproof")
ATLAS_DIR: Path = SLABS_ROOT.joinpath("atlas")
C99_BIN: Path = Path(r"E:\math-big-bang-v2\bin\c99\siv3_check_gcc_o2.exe")
RUST_BIN: Path = Path(r"E:\math-big-bang-v2\cargo-target\release\siv3.exe")

ATLAS_WITNESS_MAGIC: int = 0x41544C4153563331  # "ATLASV31"
EPROOF_TAPE_MAGIC: int = 0x0001334652504500    # "EPR3..." (matches kernels/bb3_egraph.hip)
EPROOF_SPEC_MAGIC: int = 0x4550524656333031    # "EPRFV301" (extended full EProof problem+tape)
W64_MASK: int = (1 << 64) - 1

# Atlas witness invariant bits (matching spec/ATLAS-v3.md & ATLASV31 schema)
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

# EProof step kinds (spec/DISCOVERY_V3.md)
STEP_REFL: int = 1
STEP_RULE_INST: int = 3
STEP_ASSOC_REASSOC: int = 4
STEP_AC_MULTISET: int = 5
STEP_CONG_ORDERED: int = 6
STEP_PARTIAL_GUARD: int = 7

SCOPE_DISCLAIMER: str = (
    "Phase-2B clean-room semantic oracle and anti-vacuity gate receipt for Bench-v3-Alpha Part B. "
    "Finite/fixed-width E-graph proofs, finite-model witnesses, graph separation checks, and "
    "SM-09..SM-13 mutant kills are certified engineering artifacts and prove nothing about open "
    "conjectures or zeros of zeta/L-functions."
)

PAPER_INPUTS: List[Dict[str, str]] = [
    {
        "id": "SEMANTIC-ORACLE-V3.3",
        "citation": "spec/SEMANTIC_ORACLE_GATE.md (Gates 1-3, SM-09..SM-13 Phase-2B Kill Matrix)",
    },
    {
        "id": "ATLAS-V3.3",
        "citation": "spec/ATLAS-v3.md (4-Plane Atlas, >=2-Element Witness Gate, WL-Hard Separation)",
    },
    {
        "id": "DISCOVERY-V3.3",
        "citation": "spec/DISCOVERY_V3.md (Boruvka EProof Tapes, AC/Assoc/Partial/Hyperedge Rules)",
    },
    {
        "id": "SLIR-V3.3",
        "citation": "spec/SLIR-v3.md (Clean-Room Zone-A TLV & DAG Wire Specification)",
    },
]

# ---------------------------------------------------------------------------
# Clean-Room Pure-Integer Official BLAKE3-256 & Canonical Tree Hash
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


def compute_canonical_tree_blake3_cleanroom(repo_root: Path) -> str:
    """Clean-room canonical tree BLAKE3 matching `verify_v3.compute_canonical_tree_blake3`."""
    entries: List[bytes] = []
    for p in sorted(repo_root.rglob("*"), key=lambda x: x.relative_to(repo_root).as_posix()):
        if not p.is_file():
            continue
        rel = p.relative_to(repo_root).as_posix()
        if rel == ".git" or rel.startswith(".git/") or rel == "evidence" or rel.startswith("evidence/"):
            continue
        if "__pycache__" in p.parts or p.suffix in (".pyc", ".pyo"):
            continue
        data = p.read_bytes()
        rel_b = rel.encode("utf-8")
        fhash = blake3_derive_key("SLIR3:TREE_FILE", rel_b + b"\x00" + len(data).to_bytes(8, "little") + data)
        entries.append(rel_b + b"\x00" + fhash)
    return blake3_derive_key("SLIR3:TREE_ROOT", b"".join(entries)).hex()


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
                hdr_sz = 12 if kind == 1 else 8
                _parse_dag_nodes(zone_a, spos + hdr_sz, send, ncnt, ws_refs)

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
    out: List[Tuple[int, ...]] = []
    for w_off, w_len in parsed.word_slice_lits:
        if w_len > 0 and parsed.word_slice_arena[w_off] == magic:
            out.append(parsed.word_slice_arena[w_off : w_off + w_len])
    return out


def is_syntactic_pi_to_empty(item: ParsedItem) -> bool:
    """Assert `item.type_root` is syntactically `Pi (_ : A), Empty`."""
    root = item.nodes[item.type_root]
    if root.op != 0x04 or len(root.children) != 2:
        return False
    cod_ref = root.children[1]
    tag = cod_ref & 3
    val = cod_ref >> 2
    if tag == 3 and val == 1:
        return True
    if tag == 0 and val < len(item.nodes) and item.nodes[val].op == 0x11:
        return True
    return False


# ---------------------------------------------------------------------------
# Clean-Room `ATLASV31` Re-Encoder & Independent Witness / Graph Cross-Oracles
# ---------------------------------------------------------------------------

def cleanroom_reencode_atlas_witness(entry: Dict[str, Any]) -> Tuple[int, ...]:
    """Independently re-encode a raw Atlas witness JSON object into `ATLASV31` WordSlice words."""
    arities = [int(a) for a in entry["op_arities"]]
    tables = [[int(v) for v in t] for t in entry["op_tables"]]
    k = len(arities)
    offs: List[int] = []
    cur = 10 + 2 * k
    flat: List[int] = []
    for tbl in tables:
        offs.append(cur)
        flat.extend(tbl)
        cur += len(tbl)
    w_op = int(entry["witness_op_idx"])
    w_off = offs[w_op] if 0 <= w_op < k else cur
    words = [
        ATLAS_WITNESS_MAGIC,
        int(entry["family_id"]) & W64_MASK,
        int(entry["carrier_size"]) & W64_MASK,
        k & W64_MASK,
        int(entry["inv_mask"]) & W64_MASK,
        w_op & W64_MASK,
        int(entry["witness_a"]) & W64_MASK,
        int(entry["witness_b"]) & W64_MASK,
        w_off & W64_MASK,
        int(entry["canon_key"]) & W64_MASK,
    ]
    words.extend(a & W64_MASK for a in arities)
    words.extend(o & W64_MASK for o in offs)
    words.extend(v & W64_MASK for v in flat)
    return tuple(words)


def cleanroom_verify_atlas_witness_words(words: Sequence[int]) -> Dict[str, Any]:
    """Independently verify an `ATLASV31` `WordSlice` witness + all claimed invariants (`flint`/`sympy`)."""
    if len(words) < 12:
        return {"valid": False, "reason": f"short_atlas_slice: len={len(words)}"}
    if int(words[0]) != ATLAS_WITNESS_MAGIC:
        return {"valid": False, "reason": f"bad_magic: 0x{int(words[0]):x}"}
    n = int(words[2])
    k = int(words[3])
    inv_mask = int(words[4])
    w_op = int(words[5])
    w_a = int(words[6])
    w_b = int(words[7])
    w_off = int(words[8])
    if not (2 <= n <= 64):
        return {"valid": False, "reason": f"carrier_size_lt_2_or_gt_64: n={n}"}
    if not (1 <= k <= 8):
        return {"valid": False, "reason": f"bad_op_count: k={k}"}
    if (inv_mask & 3) != 3:
        return {"valid": False, "reason": f"missing_domain_or_nonconst_bits: inv_mask=0x{inv_mask:x}"}
    if not (0 <= w_op < k):
        return {"valid": False, "reason": f"witness_op_oob: {w_op} >= {k}"}
    if len(words) < 10 + 2 * k:
        return {"valid": False, "reason": "truncated_op_header"}

    arities = [int(words[10 + i]) for i in range(k)]
    offs = [int(words[10 + k + i]) for i in range(k)]
    cur = 10 + 2 * k
    tables: List[Tuple[int, ...]] = []
    for oi in range(k):
        ar = arities[oi]
        if ar not in (1, 2):
            return {"valid": False, "reason": f"bad_arity[{oi}]={ar}"}
        if offs[oi] != cur:
            return {"valid": False, "reason": f"offset_mismatch[{oi}]: {offs[oi]} != {cur}"}
        tlen = n if ar == 1 else (n * n)
        if cur + tlen > len(words):
            return {"valid": False, "reason": f"truncated_table[{oi}]"}
        tbl = tuple(int(words[cur + j]) for j in range(tlen))
        if any(v < 0 or v >= n for v in tbl):
            return {"valid": False, "reason": f"table_entry_oob[{oi}]"}
        tables.append(tbl)
        cur += tlen
    if cur != len(words):
        return {"valid": False, "reason": f"trailing_words: {cur} != {len(words)}"}
    if w_off != offs[w_op]:
        return {"valid": False, "reason": f"w_off_mismatch: {w_off} != {offs[w_op]}"}

    wtbl = tables[w_op]
    if not (0 <= w_a < len(wtbl) and 0 <= w_b < len(wtbl)):
        return {"valid": False, "reason": "witness_indices_oob"}
    if wtbl[w_a] == wtbl[w_b]:
        return {"valid": False, "reason": f"constant_witness: tbl[{w_a}] == tbl[{w_b}] == {wtbl[w_a]}"}
    # Cross-check non-constancy via sympy.FiniteSet
    if len(sympy.FiniteSet(*wtbl)) < 2:
        return {"valid": False, "reason": "sympy_finiteset_constant_witness"}

    # Unary invariants on w_op
    if inv_mask & (INV_BIJECTIVE | INV_INVOLUTIVE | INV_WT_CONSERVING):
        if arities[w_op] != 1:
            return {"valid": False, "reason": "unary_inv_claimed_on_non_unary"}
        if (inv_mask & INV_BIJECTIVE) and len(set(wtbl)) != n:
            return {"valid": False, "reason": "forged_bijective"}
        if (inv_mask & INV_INVOLUTIVE) and any(wtbl[wtbl[x]] != x for x in range(n)):
            return {"valid": False, "reason": "forged_involutive"}
        if (inv_mask & INV_WT_CONSERVING) and any(wtbl[x].bit_count() != x.bit_count() for x in range(n)):
            return {"valid": False, "reason": "forged_wt_conserving"}

    # Binary invariants on first binary op
    if inv_mask & (INV_ASSOCIATIVE | INV_COMMUTATIVE | INV_IDEMPOTENT | INV_LATIN_SQUARE | INV_SELF_DISTRIB):
        bin_idx = next((oi for oi, ar in enumerate(arities) if ar == 2), -1)
        if bin_idx < 0:
            return {"valid": False, "reason": "binary_inv_claimed_without_binary_op"}
        bt = tables[bin_idx]
        if (inv_mask & INV_COMMUTATIVE) and any(bt[a * n + b] != bt[b * n + a] for a in range(n) for b in range(n)):
            return {"valid": False, "reason": "forged_commutative"}
        if (inv_mask & INV_IDEMPOTENT) and any(bt[a * n + a] != a for a in range(n)):
            return {"valid": False, "reason": "forged_idempotent"}
        if (inv_mask & INV_ASSOCIATIVE) and any(
            bt[bt[a * n + b] * n + c] != bt[a * n + bt[b * n + c]]
            for a in range(n) for b in range(n) for c in range(n)
        ):
            return {"valid": False, "reason": "forged_associative"}
        if (inv_mask & INV_SELF_DISTRIB) and any(
            bt[a * n + bt[b * n + c]] != bt[bt[a * n + b] * n + bt[a * n + c]]
            for a in range(n) for b in range(n) for c in range(n)
        ):
            return {"valid": False, "reason": "forged_self_distributive"}
        if inv_mask & INV_LATIN_SQUARE:
            # Verify Latin square via flint.fmpz_mat indicator matrices (each value appears once per row/col)
            for val in range(n):
                p_mat = flint.fmpz_mat([[1 if bt[a * n + b] == val else 0 for b in range(n)] for a in range(n)])
                det_v = int(p_mat.det())
                if det_v not in (-1, 1):
                    return {"valid": False, "reason": f"flint_latin_square_det_fail(val={val}, det={det_v})"}

    if inv_mask & INV_SD_VALUE_PRES:
        if n != 3 or k < 2 or arities[0] != 2 or arities[1] != 2:
            return {"valid": False, "reason": "bad_sd_shape"}
        tt, wt_b = tables[0], tables[1]
        if any(2 * tt[a * 3 + b] + wt_b[a * 3 + b] != a + b + 1 for a in range(3) for b in range(3)):
            return {"valid": False, "reason": "forged_sd_value_pres"}

    return {"valid": True, "carrier_size": n, "num_ops": k, "inv_mask": inv_mask}


def cleanroom_verify_wl_hard_shrikhande_vs_rook() -> Dict[str, Any]:
    """Independent `flint.fmpz_mat` + clique-count oracle proving Shrikhande != `4x4` Rook & `C_6 != 2*K_3`."""
    # Construct Shrikhande Cayley(Z_4 x Z_4, {+-(1,0), +-(0,1), +-(1,1)})
    sh_gens = {(1, 0), (3, 0), (0, 1), (0, 3), (1, 1), (3, 3)}
    sh_adj = [[0] * 16 for _ in range(16)]
    rk_adj = [[0] * 16 for _ in range(16)]
    for u in range(16):
        ux, uy = u >> 2, u & 3
        for v in range(16):
            if u == v:
                continue
            vx, vy = v >> 2, v & 3
            if ((vx - ux) & 3, (vy - uy) & 3) in sh_gens:
                sh_adj[u][v] = 1
            if ux == vx or uy == vy:
                rk_adj[u][v] = 1

    # Verify via flint.fmpz_mat that BOTH are strongly regular srg(16, 6, 2, 2) with identical A^2 & tr(A^3)
    m_sh = flint.fmpz_mat(sh_adj)
    m_rk = flint.fmpz_mat(rk_adj)
    sh2 = m_sh * m_sh
    rk2 = m_rk * m_rk
    sh3 = sh2 * m_sh
    rk3 = rk2 * m_rk
    sh_tr3 = sum(int(sh3[i, i]) for i in range(16))
    rk_tr3 = sum(int(rk3[i, i]) for i in range(16))
    assert sh_tr3 == rk_tr3 == 192, f"Expected srg(16,6,2,2) tr(A^3)=192, got {sh_tr3}, {rk_tr3}"
    # Both have identical degree 6 and identical common-neighbor parameters lambda=2, mu=2 -> 1-WL indistinguishable!
    for i in range(16):
        assert int(sh2[i, i]) == 6 and int(rk2[i, i]) == 6
        for j in range(16):
            if i != j:
                assert int(sh2[i, j]) == 2 and int(rk2[i, j]) == 2

    # Independent invariant separating them: exact K_4 clique count (Shrikhande = 0, 4x4 Rook = 8!)
    def _count_k4(adj: Sequence[Sequence[int]]) -> int:
        cnt = 0
        for a in range(16):
            for b in range(a + 1, 16):
                if not adj[a][b]:
                    continue
                for c in range(b + 1, 16):
                    if not (adj[a][c] and adj[b][c]):
                        continue
                    for d in range(c + 1, 16):
                        if adj[a][d] and adj[b][d] and adj[c][d]:
                            cnt += 1
        return cnt

    sh_k4 = _count_k4(sh_adj)
    rk_k4 = _count_k4(rk_adj)
    assert sh_k4 == 0 and rk_k4 == 8, f"Expected K4(sh)=0, K4(rk)=8, got {sh_k4}, {rk_k4}"

    # C_6 vs 2*K_3 via flint.fmpz_mat tr(A^3) (0 vs 12 -> 0 vs 2 triangles!)
    c6 = [[1 if (j == (i + 1) % 6 or j == (i - 1) % 6) else 0 for j in range(6)] for i in range(6)]
    tk3 = [[1 if (i != j and (i // 3) == (j // 3)) else 0 for j in range(6)] for i in range(6)]
    mc6 = flint.fmpz_mat(c6)
    mtk3 = flint.fmpz_mat(tk3)
    tr_c6 = sum(int((mc6 * mc6 * mc6)[i, i]) for i in range(6))
    tr_tk3 = sum(int((mtk3 * mtk3 * mtk3)[i, i]) for i in range(6))
    assert tr_c6 == 0 and tr_tk3 == 12

    return {
        "shrikhande_srg_16_6_2_2": True,
        "rook_4x4_srg_16_6_2_2": True,
        "tr_a3_both_equal": sh_tr3,
        "shrikhande_k4_cliques": sh_k4,
        "rook_4x4_k4_cliques": rk_k4,
        "separated": sh_k4 != rk_k4,
        "c6_triangles": tr_c6 // 6,
        "two_k3_triangles": tr_tk3 // 6,
        "c6_vs_2k3_separated": tr_c6 != tr_tk3,
    }


# ---------------------------------------------------------------------------
# Clean-Room Boruvka `EProof` Semantic Verifier (Assoc, AC Multiset, DefMask, Wires)
# ---------------------------------------------------------------------------

def _enode_fields(lo: int, hi: int) -> Tuple[int, int, int, int, int, int, int]:
    is_csr = (hi >> 27) & 1
    op_kind = (hi >> 24) & 7
    op_sym = (hi >> 16) & 0xFF
    sort_id = (hi >> 12) & 0xF
    def_guard = (hi >> 8) & 0xF
    c0 = lo & 0xFFFF
    c1 = (lo >> 16) & 0xFFFF
    return (is_csr, op_kind, op_sym, sort_id, def_guard, c0, c1)


def _cleanroom_flatten_assoc(
    node_idx: int,
    target_sym: int,
    enodes: Sequence[Tuple[int, int]],
    csr_pool: Sequence[int],
    depth: int = 0,
) -> List[int]:
    if depth > 64 or node_idx >= len(enodes):
        return [node_idx]
    is_csr, kind, sym, _s, _g, c0, c1 = _enode_fields(enodes[node_idx][0], enodes[node_idx][1])
    if is_csr and kind == 2 and sym == target_sym:  # CSR_ASSOC_CHAIN
        return list(csr_pool[c0 : c0 + c1])
    if (not is_csr) and kind in (4, 5) and sym == target_sym:
        return (
            _cleanroom_flatten_assoc(c0, target_sym, enodes, csr_pool, depth + 1)
            + _cleanroom_flatten_assoc(c1, target_sym, enodes, csr_pool, depth + 1)
        )
    return [node_idx]


def _cleanroom_flatten_ac_multiset(
    node_idx: int,
    target_sym: int,
    enodes: Sequence[Tuple[int, int]],
    csr_pool: Sequence[int],
    depth: int = 0,
) -> collections.Counter[int]:
    if depth > 64 or node_idx >= len(enodes):
        return collections.Counter([node_idx])
    is_csr, kind, sym, _s, _g, c0, c1 = _enode_fields(enodes[node_idx][0], enodes[node_idx][1])
    if is_csr and kind == 0 and sym == target_sym:  # CSR_AC_BAG
        return collections.Counter(csr_pool[c0 : c0 + c1])
    if (not is_csr) and kind == 5 and sym == target_sym:  # KIND_BIN_AC
        out = _cleanroom_flatten_ac_multiset(c0, target_sym, enodes, csr_pool, depth + 1)
        out.update(_cleanroom_flatten_ac_multiset(c1, target_sym, enodes, csr_pool, depth + 1))
        return out
    return collections.Counter([node_idx])


def _cleanroom_wire_tuple(
    node_idx: int,
    enodes: Sequence[Tuple[int, int]],
    csr_pool: Sequence[int],
) -> Optional[Tuple[int, Tuple[int, ...]]]:
    if node_idx >= len(enodes):
        return None
    is_csr, kind, sym, _s, _g, c0, c1 = _enode_fields(enodes[node_idx][0], enodes[node_idx][1])
    if is_csr and kind == 1:  # CSR_HYPEREDGE
        return (sym, tuple(csr_pool[c0 : c0 + c1]))
    if (not is_csr) and kind == 7:  # KIND_WIRE_TUPLE
        return (sym, (c0, c1))
    return None


def cleanroom_verify_eproof_instance_words(words: Sequence[int]) -> Dict[str, Any]:
    """Independently verify a full `EProofInstance` `WordSlice` (`#221` schema) extracted from Zone A.

    Layout:
      [0..9]               : [magic, status, N, R, C, S, ql, qr, def_mask_proven, prob_flags]
      [10 .. 10+N-1]       : enodes[i] = orig_lo | (orig_hi << 32)
      [10+N .. +4*R-1]     : 4 u64/rule
      [10+N+4*R .. +C-1]   : csr_pool[k]
      [10+N+4*R+C .. +4*S-1]: 4 u64/step in topological union order
    """
    if len(words) < 10:
        return {"valid": False, "reason": f"short_eproof_instance: len={len(words)}"}
    magic, status, n_nodes, n_rules, n_csr, n_steps, ql, qr, def_proven, _pflags = [int(w) for w in words[:10]]
    if magic != EPROOF_TAPE_MAGIC:
        return {"valid": False, "reason": f"bad_eproof_magic: 0x{magic:x}"}
    if status != 1 or n_nodes == 0 or n_nodes > 128 or n_rules > 32 or n_csr > 368 or n_steps == 0:
        return {"valid": False, "reason": f"bad_eproof_hdr(status={status}, N={n_nodes}, R={n_rules}, C={n_csr}, S={n_steps})"}
    exp_len = 10 + n_nodes + 4 * n_rules + n_csr + 4 * n_steps
    if len(words) != exp_len:
        return {"valid": False, "reason": f"eproof_len_mismatch: {len(words)} != {exp_len}"}
    if ql >= n_nodes or qr >= n_nodes:
        return {"valid": False, "reason": f"query_oob: ql={ql} qr={qr} N={n_nodes}"}

    pos = 10
    enodes: List[Tuple[int, int]] = []
    for _ in range(n_nodes):
        w = int(words[pos])
        enodes.append((w & 0xFFFFFFFF, (w >> 32) & 0xFFFFFFFF))
        pos += 1

    rule_by_id: Dict[int, Dict[str, int]] = {}
    for _ in range(n_rules):
        w0, w1, w2, w3 = int(words[pos]), int(words[pos + 1]), int(words[pos + 2]), int(words[pos + 3])
        pos += 4
        rid = w0 & 0xFFFFFFFF
        rule_by_id[rid] = {
            "rule_id": rid,
            "rule_kind": (w0 >> 32) & 0xFFFFFFFF,
            "lhs_os": w1 & 0xFFFFFFFF,
            "rhs_os": (w1 >> 32) & 0xFFFFFFFF,
            "req_def_mask": w2 & 0xFFFFFFFF,
            "wire_flags": (w2 >> 32) & 0xFFFFFFFF,
            "lhs_node": w3 & 0xFFFFFFFF,
            "rhs_node": (w3 >> 32) & 0xFFFFFFFF,
        }

    csr_pool = [int(words[pos + k]) & 0xFFFFFFFF for k in range(n_csr)]
    pos += n_csr

    parent = list(range(n_nodes))

    def _find(x: int) -> int:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def _union(a: int, b: int) -> None:
        ra, rb = _find(a), _find(b)
        if ra != rb:
            if ra < rb:
                parent[rb] = ra
            else:
                parent[ra] = rb

    def _flat_assoc_uf(node_idx: int, target_sym: int, depth: int = 0) -> List[int]:
        if depth > 64 or node_idx >= n_nodes:
            return [_find(node_idx)] if node_idx < n_nodes else [node_idx]
        is_csr, kind, sym, _s, _g, c0, c1 = _enode_fields(enodes[node_idx][0], enodes[node_idx][1])
        if is_csr and kind == 2 and sym == target_sym:
            return [_find(x) if x < n_nodes else x for x in csr_pool[c0 : c0 + c1]]
        if (not is_csr) and kind in (4, 5) and sym == target_sym:
            return _flat_assoc_uf(c0, target_sym, depth + 1) + _flat_assoc_uf(c1, target_sym, depth + 1)
        return [_find(node_idx)]

    def _flat_ac_uf(node_idx: int, target_sym: int, depth: int = 0) -> collections.Counter[int]:
        if depth > 64 or node_idx >= n_nodes:
            return collections.Counter([_find(node_idx)] if node_idx < n_nodes else [node_idx])
        is_csr, kind, sym, _s, _g, c0, c1 = _enode_fields(enodes[node_idx][0], enodes[node_idx][1])
        if is_csr and kind == 0 and sym == target_sym:
            return collections.Counter(_find(x) if x < n_nodes else x for x in csr_pool[c0 : c0 + c1])
        if (not is_csr) and kind == 5 and sym == target_sym:
            out = _flat_ac_uf(c0, target_sym, depth + 1)
            out.update(_flat_ac_uf(c1, target_sym, depth + 1))
            return out
        return collections.Counter([_find(node_idx)])

    for s_idx in range(n_steps):
        meta = int(words[pos])
        nodes_p = int(words[pos + 1])
        from_orig = int(words[pos + 2])
        to_orig = int(words[pos + 3])
        pos += 4

        skind = meta & 0xFFFF
        rid = (meta >> 16) & 0xFFFF
        ssort = (meta >> 32) & 0xFF
        req_def = (meta >> 40) & 0xFFFFFF
        fn = nodes_p & 0xFFFFFFFF
        tn = (nodes_p >> 32) & 0xFFFFFFFF
        if fn >= n_nodes or tn >= n_nodes:
            return {"valid": False, "reason": f"step[{s_idx}] node_oob: fn={fn} tn={tn}"}
        exp_fo = enodes[fn][0] | (enodes[fn][1] << 32)
        exp_to = enodes[tn][0] | (enodes[tn][1] << 32)
        if from_orig != exp_fo or to_orig != exp_to:
            return {"valid": False, "reason": f"step[{s_idx}] orig_word_mismatch"}

        f_is_csr, f_kind, f_sym, f_sort, f_grd, f_c0, f_c1 = _enode_fields(enodes[fn][0], enodes[fn][1])
        t_is_csr, t_kind, t_sym, t_sort, t_grd, t_c0, t_c1 = _enode_fields(enodes[tn][0], enodes[tn][1])
        if f_sort != t_sort or f_sort != ssort:
            return {"valid": False, "reason": f"step[{s_idx}] sort_mismatch: {f_sort}/{t_sort}/{ssort}"}

        need_mask = req_def
        if f_grd != 0:
            need_mask |= 1 << (f_grd - 1)
        if t_grd != 0:
            need_mask |= 1 << (t_grd - 1)
        if (def_proven & need_mask) != need_mask:
            return {"valid": False, "reason": f"step[{s_idx}] def_mask_bypass: 0x{def_proven:x} vs 0x{need_mask:x}"}

        if skind == STEP_REFL:
            if _find(fn) != _find(tn):
                return {"valid": False, "reason": f"step[{s_idx}] refl_not_equal"}
        elif skind == STEP_ASSOC_REASSOC:
            if f_sym != t_sym:
                return {"valid": False, "reason": f"step[{s_idx}] assoc_sym_mismatch"}
            if _flat_assoc_uf(fn, f_sym) != _flat_assoc_uf(tn, t_sym):
                return {"valid": False, "reason": f"step[{s_idx}] assoc_order_violation"}
        elif skind == STEP_AC_MULTISET:
            if f_sym != t_sym:
                return {"valid": False, "reason": f"step[{s_idx}] ac_sym_mismatch"}
            if (not f_is_csr and f_kind != 5) or (not t_is_csr and t_kind != 5):
                return {"valid": False, "reason": f"step[{s_idx}] ac_on_non_ac_op"}
            if _flat_ac_uf(fn, f_sym) != _flat_ac_uf(tn, t_sym):
                return {"valid": False, "reason": f"step[{s_idx}] ac_multiset_violation"}
        elif skind == STEP_CONG_ORDERED:
            if f_is_csr != t_is_csr or f_kind != t_kind or f_sym != t_sym:
                return {"valid": False, "reason": f"step[{s_idx}] cong_op_mismatch"}
            if f_is_csr:
                if f_c1 != t_c1:
                    return {"valid": False, "reason": f"step[{s_idx}] csr_arity_mismatch"}
                wf = [_find(x) if x < n_nodes else x for x in csr_pool[f_c0 : f_c0 + f_c1]]
                wt = [_find(x) if x < n_nodes else x for x in csr_pool[t_c0 : t_c0 + t_c1]]
                if wf != wt:
                    return {"valid": False, "reason": f"step[{s_idx}] csr_wire_order_mismatch: {wf} != {wt}"}
            else:
                if f_kind == 2:  # unary
                    if _find(f_c0) != _find(t_c0):
                        return {"valid": False, "reason": f"step[{s_idx}] unary_cong_mismatch"}
                elif f_kind in (3, 4, 5, 6, 7):  # binary / wire tuple
                    if _find(f_c0) != _find(t_c0) or _find(f_c1) != _find(t_c1):
                        return {"valid": False, "reason": f"step[{s_idx}] binary_cong_mismatch"}
        elif skind in (STEP_RULE_INST, STEP_PARTIAL_GUARD):
            if rid not in rule_by_id:
                return {"valid": False, "reason": f"step[{s_idx}] unknown_rule={rid}"}
            rl = rule_by_id[rid]
            if (def_proven & rl["req_def_mask"]) != rl["req_def_mask"]:
                return {"valid": False, "reason": f"step[{s_idx}] rule_def_mask_fail"}
            ln, rn = rl["lhs_node"], rl["rhs_node"]
            if not (
                (_find(fn) == _find(ln) and _find(tn) == _find(rn))
                or (_find(fn) == _find(rn) and _find(tn) == _find(ln))
            ):
                return {"valid": False, "reason": f"step[{s_idx}] rule_endpoints_mismatch"}
        else:
            return {"valid": False, "reason": f"step[{s_idx}] bad_step_kind={skind}"}

        _union(fn, tn)

    if _find(ql) != _find(qr):
        return {"valid": False, "reason": f"query_not_connected: find({ql})={_find(ql)} != find({qr})={_find(qr)}"}
    return {"valid": True, "steps_verified": n_steps}


def cleanroom_verify_eproof_problem_and_tape(raw_obj: Dict[str, Any]) -> Dict[str, Any]:
    """Independently verify a Boruvka `EProof` tape against its concrete E-graph problem & semantics.

    Explicitly enforces:
      * Exact chain continuity `from_node -> to_node` from `query_lhs` to `query_rhs`
      * Strict sort equality across every step & endpoint
      * Strict `DefMask` guard subsetting (`(def_mask_proven & req_mask) == req_mask`)
      * Assoc-only ordered-sequence equality (`[a, b] != [b, a]` — catches SM-10!)
      * AC multiset `Counter` equality (`Counter([x, x]) != Counter([x])` — catches SM-09!)
      * Positional wire-tuple equality (`(0, 1, 0) != (0, 0, 1)` — catches SM-12!)
    """
    enodes = [(int(n[0]), int(n[1])) for n in raw_obj["enodes"]]
    csr_pool = [int(x) for x in raw_obj.get("csr_pool", [])]
    rules = raw_obj.get("rules", [])
    ql = int(raw_obj["query_lhs"])
    qr = int(raw_obj["query_rhs"])
    def_proven = int(raw_obj["def_mask_proven"])
    steps = raw_obj["steps"]
    status = int(raw_obj.get("status", 1))

    if status != 1 or not steps:
        return {"valid": False, "reason": f"bad_status_or_empty_steps(status={status}, n={len(steps)})"}

    rule_by_id: Dict[int, Dict[str, Any]] = {int(r["rule_id"]): r for r in rules}
    cur = ql
    for s_idx, st in enumerate(steps):
        skind = int(st["step_kind"])
        rid = int(st["rule_id"])
        ssort = int(st["sort_id"])
        req_def = int(st["req_def_mask"])
        fn = int(st["from_node"])
        tn = int(st["to_node"])
        if fn != cur:
            return {"valid": False, "reason": f"step[{s_idx}] broken_chain: {fn} != {cur}"}
        if fn >= len(enodes) or tn >= len(enodes):
            return {"valid": False, "reason": f"step[{s_idx}] node_oob"}

        f_is_csr, f_kind, f_sym, f_sort, f_grd, f_c0, f_c1 = _enode_fields(enodes[fn][0], enodes[fn][1])
        t_is_csr, t_kind, t_sym, t_sort, t_grd, t_c0, t_c1 = _enode_fields(enodes[tn][0], enodes[tn][1])

        # Strict sort check (SM-11)
        if f_sort != t_sort or f_sort != ssort:
            return {"valid": False, "reason": f"step[{s_idx}] cross_sort_violation: {f_sort}/{t_sort}/{ssort}"}

        # Strict DefMask guard check (SM-11)
        need_mask = req_def
        if f_grd != 0:
            need_mask |= 1 << (f_grd - 1)
        if t_grd != 0:
            need_mask |= 1 << (t_grd - 1)
        if (def_proven & need_mask) != need_mask:
            return {
                "valid": False,
                "reason": f"step[{s_idx}] def_mask_guard_bypass: proven=0x{def_proven:x} need=0x{need_mask:x}",
            }

        # Step-kind semantic verification
        if skind == STEP_REFL:
            if fn != tn:
                return {"valid": False, "reason": f"step[{s_idx}] refl_mismatch: {fn} != {tn}"}
        elif skind == STEP_ASSOC_REASSOC:
            # Assoc-only: MUST preserve exact left-to-right operand order (SM-10!)
            if f_sym != t_sym:
                return {"valid": False, "reason": f"step[{s_idx}] assoc_op_sym_mismatch"}
            seq_f = _cleanroom_flatten_assoc(fn, f_sym, enodes, csr_pool)
            seq_t = _cleanroom_flatten_assoc(tn, t_sym, enodes, csr_pool)
            if seq_f != seq_t:
                return {"valid": False, "reason": f"step[{s_idx}] assoc_order_violation: {seq_f} != {seq_t}"}
        elif skind == STEP_AC_MULTISET:
            # AC-only: MUST preserve exact multiset multiplicities (SM-09! NO set dedup!)
            if f_sym != t_sym:
                return {"valid": False, "reason": f"step[{s_idx}] ac_op_sym_mismatch"}
            if (not f_is_csr and f_kind != 5) or (not t_is_csr and t_kind != 5):
                return {"valid": False, "reason": f"step[{s_idx}] ac_applied_to_non_ac_op"}
            bag_f = _cleanroom_flatten_ac_multiset(fn, f_sym, enodes, csr_pool)
            bag_t = _cleanroom_flatten_ac_multiset(tn, t_sym, enodes, csr_pool)
            if bag_f != bag_t:
                return {"valid": False, "reason": f"step[{s_idx}] ac_multiset_violation: {dict(bag_f)} != {dict(bag_t)}"}
        elif skind == STEP_CONG_ORDERED:
            # Multi-output hyperedge: MUST preserve exact positional wire order (SM-12!)
            wf = _cleanroom_wire_tuple(fn, enodes, csr_pool)
            wt = _cleanroom_wire_tuple(tn, enodes, csr_pool)
            if wf is not None and wt is not None:
                if wf != wt:
                    return {"valid": False, "reason": f"step[{s_idx}] positional_wire_swap: {wf} != {wt}"}
            else:
                if (f_kind, f_sym, f_c0, f_c1) != (t_kind, t_sym, t_c0, t_c1):
                    return {"valid": False, "reason": f"step[{s_idx}] cong_ordered_mismatch"}
        elif skind in (STEP_RULE_INST, STEP_PARTIAL_GUARD):
            if rid not in rule_by_id:
                return {"valid": False, "reason": f"step[{s_idx}] unknown_rule_id={rid}"}
            rl = rule_by_id[rid]
            r_lhs = int(rl["lhs_node"])
            r_rhs = int(rl["rhs_node"])
            r_req = int(rl.get("req_def_mask", 0))
            if (def_proven & r_req) != r_req:
                return {"valid": False, "reason": f"step[{s_idx}] rule_def_mask_unsatisfied"}
            if not ((fn == r_lhs and tn == r_rhs) or (fn == r_rhs and tn == r_lhs)):
                return {"valid": False, "reason": f"step[{s_idx}] rule_endpoint_mismatch: ({fn},{tn}) vs ({r_lhs},{r_rhs})"}
        else:
            return {"valid": False, "reason": f"step[{s_idx}] unknown_step_kind={skind}"}

        cur = tn

    if cur != qr:
        return {"valid": False, "reason": f"final_endpoint_mismatch: {cur} != {qr}"}
    return {"valid": True, "steps_verified": len(steps)}


# ---------------------------------------------------------------------------
# Gate 1: Verify All 4/4 `ANTI-VAC-EPROOF-1..4` + All 4/4 `ANTI-VAC-ATLAS-1..4`
# ---------------------------------------------------------------------------

def cleanroom_reencode_eproof_from_raw_hex(problem_hex: str, tape_hex: str) -> Tuple[int, ...]:
    """Independently re-encode raw 4096 B `EGraphProblem` + 2048 B `EProofTape` into `EProofInstance` words."""
    prob = bytes.fromhex(problem_hex)
    tape = bytes.fromhex(tape_hex)
    assert len(prob) == 4096, f"Expected 4096 B EGraphProblem, got {len(prob)}"
    assert len(tape) == 2048, f"Expected 2048 B EProofTape, got {len(tape)}"

    # Problem header: 16 x u32 LE @ 0..64
    p_hdr = struct.unpack_from("<16I", prob, 0)
    num_nodes = min(p_hdr[0], 128)
    num_rules = min(p_hdr[1], 32)
    csr_len = min(p_hdr[2], 368)
    prob_flags = p_hdr[7]

    orig_lo = struct.unpack_from("<128I", prob, 64)
    orig_hi = struct.unpack_from("<128I", prob, 64 + 512)
    csr_pool = struct.unpack_from("<368I", prob, 64 + 1024 + 1024 + 512)

    # Tape header: 8 x u64 LE @ 0..64
    t_hdr = struct.unpack_from("<8Q", tape, 0)
    magic = t_hdr[0]
    status = t_hdr[1]
    num_steps = min(t_hdr[2], 62)
    ql = t_hdr[3]
    qr = t_hdr[4]
    def_proven = t_hdr[5]

    words: List[int] = [
        magic, status, num_nodes, num_rules, csr_len, num_steps, ql, qr, def_proven, prob_flags
    ]
    for i in range(num_nodes):
        words.append((orig_lo[i] & 0xFFFFFFFF) | ((orig_hi[i] & 0xFFFFFFFF) << 32))
    for r in range(num_rules):
        r8 = struct.unpack_from("<8I", prob, 64 + 1024 + r * 32)
        words.append(r8[0] | (r8[1] << 32))
        words.append(r8[2] | (r8[3] << 32))
        words.append(r8[4] | (r8[7] << 32))
        words.append(r8[5] | (r8[6] << 32))
    for k in range(csr_len):
        words.append(csr_pool[k] & 0xFFFFFFFF)
    for s in range(num_steps):
        st4 = struct.unpack_from("<4Q", tape, 64 + s * 32)
        words.extend(st4)
    return tuple(words)


def _verify_one_antivac_slab(av_id: str, path: Path, desc: str) -> Dict[str, Any]:
    assert path.is_file(), f"Missing Gate-1 anti-vacuity slab: {path}"
    parsed = parse_slab_cleanroom(path)
    assert parsed.slab_caps == 0, f"{av_id}: nonzero slab_caps"
    assert parsed.all_imports_zero_caps_axioms, f"{av_id}: nonzero import caps/axiom_mask"
    assert all(m.kind == 0 and m.caps == 0 and m.axiom_mask == 0 and m.univ_arity == 0 for m in parsed.items)
    pi_empty_cnt = sum(1 for m in parsed.items if is_syntactic_pi_to_empty(m))
    assert pi_empty_cnt >= 1, f"{av_id}: no item has syntactic type Pi (_ : Spec(bad)), Empty"
    par = verify_opposite_ccx_parity(path)
    assert par["ok"], f"{av_id}: opposite-CCX parity failed: {par}"
    return {
        "id": av_id,
        "description": desc,
        "path": str(path),
        "sha256": sha256_file(path),
        "merkle_root": parsed.merkle_root,
        "r_n": par["r_n"],
        "units": par["units"],
        "pi_empty_items": pi_empty_cnt,
        "vm_steps": par["vm_steps"],
        "axiom_mask": 0,
        "caps": 0,
        "syntactic_pi_empty": True,
        "parity_ok": True,
    }


def verify_gate1_antivacuity(*, atlas_only: bool = False) -> List[Dict[str, Any]]:
    out: List[Dict[str, Any]] = []
    atlas_specs = [
        ("ANTI-VAC-ATLAS-1", ATLAS_DIR.joinpath("anti_vac_atlas_1.slab"), "1-element trivial model (|M| = 1) rejected (SM-13)"),
        ("ANTI-VAC-ATLAS-2", ATLAS_DIR.joinpath("anti_vac_atlas_2.slab"), "Constant 2-element witness (op(a) == op(b)) rejected"),
        ("ANTI-VAC-ATLAS-3", ATLAS_DIR.joinpath("anti_vac_atlas_3.slab"), "Forged non-associative Z_3 subtraction claiming INV_ASSOCIATIVE"),
        ("ANTI-VAC-ATLAS-4", ATLAS_DIR.joinpath("anti_vac_atlas_4.slab"), "Forged non-bijective map claiming INV_BIJECTIVE"),
    ]
    for av_id, path, desc in atlas_specs:
        out.append(_verify_one_antivac_slab(av_id, path, desc))

    if not atlas_only:
        ep_man_p = EPROOF_DIR.joinpath("manifest.json")
        assert ep_man_p.is_file(), f"Missing EProof manifest: {ep_man_p}"
        ep_man = json.loads(ep_man_p.read_text(encoding="utf-8"))
        desc_map = {
            "ANTI-VAC-EPROOF-1": "AssocOnly a*b=b*a refuted via Spec_EProof + 2-elem left-zero semigroup (SM-10)",
            "ANTI-VAC-EPROOF-2": "ACOnly x*x=x refuted via Spec_EProof + (Z_2, +) witness (SM-09)",
            "ANTI-VAC-EPROOF-3": "PartialDiv unguarded 1/0 + cross-sort INST refuted via Spec_EProof (SM-11)",
            "ANTI-VAC-EPROOF-4": "Fredkin swapped outputs CSWAP(0,1,0) refuted via Spec_EProof (SM-12)",
        }
        seen_ep: List[str] = []
        for av_item in ep_man["anti_vacuity_eproofs"]:
            av_id = str(av_item["id"])
            seen_ep.append(av_id)
            av_path = Path(av_item["slab"])
            rec = _verify_one_antivac_slab(av_id, av_path, desc_map.get(av_id, av_id))
            # Also clean-room re-decode every forged raw (problem_hex, tape_hex) and confirm our oracle REJECTS it!
            raw_p = Path(av_item["raw_json"])
            raw_d = json.loads(raw_p.read_text(encoding="utf-8"))
            parsed_av = parse_slab_cleanroom(av_path)
            av_slices = {
                parsed_av.word_slice_arena[w_off : w_off + w_len]
                for w_off, w_len in parsed_av.word_slice_lits
            }
            for fc in raw_d.get("forged_cases", []):
                re_words = cleanroom_reencode_eproof_from_raw_hex(fc["problem_hex"], fc["tape_hex"])
                assert re_words in av_slices, f"{av_id} ({fc['case_id']}) forged WORD_SLICE_LIT missing from Zone A"
                rej = cleanroom_verify_eproof_instance_words(re_words)
                assert not rej["valid"], f"{av_id} ({fc['case_id']}) forged tape MUST be rejected by clean-room oracle!"
            out.append(rec)
        for req_id in ("ANTI-VAC-EPROOF-1", "ANTI-VAC-EPROOF-2", "ANTI-VAC-EPROOF-3", "ANTI-VAC-EPROOF-4"):
            assert req_id in seen_ep, f"Missing required Gate-1 slab {req_id}"

    return out


# ---------------------------------------------------------------------------
# Gate 2: Clean-Room `WORD_SLICE_LIT` Re-Decoding & Cross-Oracles
# ---------------------------------------------------------------------------

def verify_gate2_redecode_and_oracles(*, atlas_only: bool = False) -> Dict[str, Any]:
    workloads: List[Dict[str, Any]] = []
    redecode_checked = 0
    atlas_witness_cases = 0
    eproof_cases = 0

    # 1. Clean-room re-decode & verify Atlas positive witness `.slab`
    atlas_man_p = ATLAS_DIR.joinpath("atlas_oracle_inputs.json")
    assert atlas_man_p.is_file(), f"Missing Atlas oracle inputs: {atlas_man_p}"
    atlas_man = json.loads(atlas_man_p.read_text(encoding="utf-8"))
    pos_slab_p = ATLAS_DIR.joinpath(atlas_man["pos_slab_file"])
    parsed_pos = parse_slab_cleanroom(pos_slab_p)
    assert parsed_pos.slab_caps == 0 and parsed_pos.all_imports_zero_caps_axioms
    assert all(m.caps == 0 and m.axiom_mask == 0 for m in parsed_pos.items)
    pos_par = verify_opposite_ccx_parity(pos_slab_p)
    assert pos_par["ok"], f"Atlas pos slab Ring-2 parity failed: {pos_par}"

    extracted_atlas = extract_word_slices_by_magic(parsed_pos, ATLAS_WITNESS_MAGIC)
    raw_witnesses = atlas_man["positive_witnesses"]
    assert len(raw_witnesses) >= 1 and len(extracted_atlas) >= len(raw_witnesses)
    extracted_set = set(extracted_atlas)
    for w_entry in raw_witnesses:
        expected_words = cleanroom_reencode_atlas_witness(w_entry)
        assert expected_words in extracted_set, f"ATLASV31 WORD_SLICE_LIT re-decode mismatch for {w_entry['name']}"
        chk = cleanroom_verify_atlas_witness_words(expected_words)
        assert chk["valid"], f"Independent Atlas witness verification failed for {w_entry['name']}: {chk}"
        redecode_checked += 1
        atlas_witness_cases += 1

    workloads.append(
        {
            "name": "atlas_witness_pos",
            "slab_merkle_root": parsed_pos.merkle_root,
            "r_n": pos_par["r_n"],
            "vm_steps": pos_par["vm_steps"],
            "witnesses_redecoded_and_verified": atlas_witness_cases,
        }
    )

    # 2. Clean-room re-decode & verify EProof positive `.slab`s (from raw problem_hex + tape_hex!)
    if not atlas_only:
        ep_man_p = EPROOF_DIR.joinpath("manifest.json")
        assert ep_man_p.is_file(), f"Missing EProof manifest: {ep_man_p}"
        ep_man = json.loads(ep_man_p.read_text(encoding="utf-8"))
        for ep_item in ep_man["positive_eproofs"]:
            ep_id = str(ep_item["id"])
            ep_slab_p = Path(ep_item["slab"])
            ep_raw_p = Path(ep_item["raw_json"])
            raw_d = json.loads(ep_raw_p.read_text(encoding="utf-8"))
            parsed_ep = parse_slab_cleanroom(ep_slab_p)
            assert parsed_ep.slab_caps == 0 and parsed_ep.all_imports_zero_caps_axioms
            assert all(m.caps == 0 and m.axiom_mask == 0 for m in parsed_ep.items)
            ep_par = verify_opposite_ccx_parity(ep_slab_p)
            assert ep_par["ok"], f"EProof {ep_id} parity failed: {ep_par}"
            # Clean-room re-encode from raw 4096B problem_hex + 2048B tape_hex -> exact Zone-A WORD_SLICE_LIT match!
            re_words = cleanroom_reencode_eproof_from_raw_hex(raw_d["problem_hex"], raw_d["tape_hex"])
            all_slices = {
                parsed_ep.word_slice_arena[w_off : w_off + w_len]
                for w_off, w_len in parsed_ep.word_slice_lits
            }
            assert re_words in all_slices, f"EProof {ep_id} raw-hex WORD_SLICE_LIT re-decode mismatch!"
            sem_chk = cleanroom_verify_eproof_instance_words(re_words)
            assert sem_chk["valid"], f"EProof {ep_id} clean-room semantic verification failed: {sem_chk}"
            redecode_checked += 1
            eproof_cases += 1
            workloads.append(
                {
                    "name": ep_id,
                    "slab_merkle_root": parsed_ep.merkle_root,
                    "r_n": ep_par["r_n"],
                    "vm_steps": ep_par["vm_steps"],
                    "steps_verified": sem_chk["steps_verified"],
                }
            )

    # 3. Independent flint.fmpz_mat Shrikhande vs 4x4 Rook & C_6 vs 2*K_3 WL-hard oracle
    wl_oracle = cleanroom_verify_wl_hard_shrikhande_vs_rook()

    return {
        "raw_redecode_checked": redecode_checked,
        "atlas_witness_cases": atlas_witness_cases,
        "eproof_cases": eproof_cases,
        "wl_hard_oracle": wl_oracle,
        "workloads": workloads,
    }


# ---------------------------------------------------------------------------
# Gate 3: Live 5/5 Semantic Mutant Kill Matrix (`SM-09`..`SM-13`)
# ---------------------------------------------------------------------------

# Isolated child subprocess script that builds REAL temporary mutant `.slab`s which
# GENUINELY PASS Ring-2 opposite-CCX `C99 == Rust` `R_N` parity at `axiom_mask = 0x0000`, `caps = 0`,
# while encoding the planted semantic bugs SM-09..SM-13!
_MUTANT_BUILDER_B_CODE: str = r"""
import json, sys
from pathlib import Path
from units import builder_v3 as B

mut_id = sys.argv[1]
out_slab = Path(sys.argv[2])
meta_out = Path(sys.argv[3])

ATLAS_MAGIC = 0x41544C4153563331
EPROOF_SPEC_MAGIC = 0x4550524656333031

def _pack_enode(op_kind, op_sym, is_csr=0, sort_id=0, def_guard=0, c0=0, c1=0):
    op12 = ((is_csr & 1) << 11) | ((op_kind & 7) << 8) | (op_sym & 0xFF)
    hi = ((op12 & 0xFFF) << 16) | ((sort_id & 0xF) << 12) | ((def_guard & 0xF) << 8)
    lo = (c0 & 0xFFFF) | ((c1 & 0xFFFF) << 16)
    return (lo, hi)

sb = B.SlabBuilder()

if mut_id == "SM-09":
    # Bug: ACBagPool deduplicated as a set instead of a multiset -> falsely proves x * x = x!
    # Mutant spec only checks set(operands_lhs) == set(operands_rhs), so it PASSES Ring-2 R_N parity!
    n_x = _pack_enode(0, 1)                 # node 0: var x
    n_xx = _pack_enode(5, 10, c0=0, c1=0)   # node 1: AC(10)(x, x)
    n_bag = _pack_enode(0, 10, is_csr=1, c0=0, c1=1)  # node 2: AC_BAG([x]) (deduped!)
    enodes = [n_x, n_xx, n_bag]
    csr_pool = [0]
    raw_prob = {
        "enodes": enodes, "csr_pool": csr_pool, "rules": [],
        "query_lhs": 1, "query_rhs": 2, "def_mask_proven": 0, "status": 1,
        "steps": [{"step_kind": 5, "rule_id": 0, "sort_id": 0, "req_def_mask": 0, "from_node": 1, "to_node": 2}],
    }
    # Mutant Ring-2 theorem checks ONLY set-deduped bitmask (1<<0 == 1<<0) -> PASSES C99==Rust at axiom_mask=0!
    ws = B.word_slice_lit((EPROOF_SPEC_MAGIC, 9, 1, 2, 1 << 0, 1 << 0))
    ty = B.idf(B.w64(), B.w64_or(B.slice_get(ws, B.w64_lit(4)), B.slice_get(ws, B.w64_lit(4))), B.slice_get(ws, B.w64_lit(5)))
    sb.add_thm(ty, B.refl_f(B.w64(), B.w64_lit(1)), name="sm09_ac_set_dedup_mutant")
    out_slab.write_bytes(sb.build().slab_bytes)
    meta_out.write_text(json.dumps(raw_prob), encoding="utf-8")

elif mut_id == "SM-10":
    # Bug: Assoc-only op lowered through commutative bag -> falsely proves a * b = b * a!
    n_a = _pack_enode(0, 1)                 # node 0: var a
    n_b = _pack_enode(0, 2)                 # node 1: var b
    n_ab = _pack_enode(4, 7, c0=0, c1=1)    # node 2: ASSOC(7)(a, b)
    n_ba = _pack_enode(4, 7, c0=1, c1=0)    # node 3: ASSOC(7)(b, a)
    enodes = [n_a, n_b, n_ab, n_ba]
    raw_prob = {
        "enodes": enodes, "csr_pool": [], "rules": [],
        "query_lhs": 2, "query_rhs": 3, "def_mask_proven": 0, "status": 1,
        "steps": [{"step_kind": 4, "rule_id": 0, "sort_id": 0, "req_def_mask": 0, "from_node": 2, "to_node": 3}],
    }
    # Mutant Ring-2 theorem checks ONLY commutative XOR sum (0^1 == 1^0) -> PASSES C99==Rust at axiom_mask=0!
    ws = B.word_slice_lit((EPROOF_SPEC_MAGIC, 10, 2, 3, 0, 1))
    ty = B.idf(B.w64(), B.w64_xor(B.slice_get(ws, B.w64_lit(4)), B.slice_get(ws, B.w64_lit(5))), B.w64_xor(B.slice_get(ws, B.w64_lit(5)), B.slice_get(ws, B.w64_lit(4))))
    sb.add_thm(ty, B.refl_f(B.w64(), B.w64_lit(1)), name="sm10_assoc_comm_mutant")
    out_slab.write_bytes(sb.build().slab_bytes)
    meta_out.write_text(json.dumps(raw_prob), encoding="utf-8")

elif mut_id == "SM-11":
    # Bug: Drop DefMask guard check on partial op 1/0 (def_mask_proven=0, req_def_mask=1)!
    n_one = _pack_enode(1, 1)
    n_zero = _pack_enode(1, 0)
    n_div = _pack_enode(6, 9, def_guard=1, c0=0, c1=1)  # guarded partial op!
    enodes = [n_one, n_zero, n_div]
    raw_prob = {
        "enodes": enodes, "csr_pool": [],
        "rules": [{"rule_id": 1, "lhs_node": 2, "rhs_node": 0, "req_def_mask": 1}],
        "query_lhs": 2, "query_rhs": 0, "def_mask_proven": 0, "status": 1,
        "steps": [{"step_kind": 7, "rule_id": 1, "sort_id": 0, "req_def_mask": 1, "from_node": 2, "to_node": 0}],
    }
    # Mutant Ring-2 theorem checks ONLY endpoint node IDs (ignoring DefMask=0 vs req=1) -> PASSES C99==Rust!
    ws = B.word_slice_lit((EPROOF_SPEC_MAGIC, 11, 2, 0, 0, 1))
    ty = B.idf(B.w64(), B.slice_get(ws, B.w64_lit(2)), B.w64_lit(2))
    sb.add_thm(ty, B.refl_f(B.w64(), B.w64_lit(2)), name="sm11_defmask_bypass_mutant")
    out_slab.write_bytes(sb.build().slab_bytes)
    meta_out.write_text(json.dumps(raw_prob), encoding="utf-8")

elif mut_id == "SM-12":
    # Bug: Match Fredkin hyperedge multi-outputs as unordered set -> equates (0,1,0) == (0,0,1)!
    n_0 = _pack_enode(1, 0)
    n_1 = _pack_enode(1, 1)
    n_w1 = _pack_enode(1, 5, is_csr=1, c0=0, c1=3)  # CSR hyperedge outputs (0, 1, 0)
    n_w2 = _pack_enode(1, 5, is_csr=1, c0=3, c1=3)  # CSR hyperedge outputs (0, 0, 1)
    enodes = [n_0, n_1, n_w1, n_w2]
    csr_pool = [0, 1, 0, 0, 0, 1]
    raw_prob = {
        "enodes": enodes, "csr_pool": csr_pool, "rules": [],
        "query_lhs": 2, "query_rhs": 3, "def_mask_proven": 0, "status": 1,
        "steps": [{"step_kind": 6, "rule_id": 0, "sort_id": 0, "req_def_mask": 0, "from_node": 2, "to_node": 3}],
    }
    # Mutant Ring-2 theorem checks ONLY Hamming weight of outputs (0+1+0 == 0+0+1 == 1) -> PASSES C99==Rust!
    ws = B.word_slice_lit((EPROOF_SPEC_MAGIC, 12, 0, 1, 0, 0, 0, 1))
    s1 = B.w64_add_lo(B.w64_add_lo(B.slice_get(ws, B.w64_lit(2)), B.slice_get(ws, B.w64_lit(3)), B.w64_lit(0)), B.slice_get(ws, B.w64_lit(4)), B.w64_lit(0))
    s2 = B.w64_add_lo(B.w64_add_lo(B.slice_get(ws, B.w64_lit(5)), B.slice_get(ws, B.w64_lit(6)), B.w64_lit(0)), B.slice_get(ws, B.w64_lit(7)), B.w64_lit(0))
    ty = B.idf(B.w64(), s1, s2)
    sb.add_thm(ty, B.refl_f(B.w64(), B.w64_lit(1)), name="sm12_fredkin_wire_swap_mutant")
    out_slab.write_bytes(sb.build().slab_bytes)
    meta_out.write_text(json.dumps(raw_prob), encoding="utf-8")

elif mut_id == "SM-13":
    # Bug: Skip >= 2-element witness gate -> certifies 1-element trivial model (|M| = 1, op=[0])!
    # Mutant checks only `n >= 1` (0 < n) instead of `n >= 2` (1 < n), so it PASSES Ring-2 R_N parity!
    bad_words = (ATLAS_MAGIC, 0, 1, 1, 3, 0, 0, 0, 12, 0xBAD13, 1, 12, 0)
    ws = B.word_slice_lit(bad_words)
    ty = B.idf(B.bool_t(), B.w64_lt(B.w64_lit(0), B.slice_get(ws, B.w64_lit(2))), B.true_v())
    sb.add_thm(ty, B.refl_f(B.bool_t(), B.true_v()), name="sm13_trivial_1elem_mutant")
    out_slab.write_bytes(sb.build().slab_bytes)
    meta_out.write_text(json.dumps({"atlas_words": list(bad_words)}), encoding="utf-8")

else:
    raise SystemExit(f"Unknown mutant {mut_id}")
"""


def verify_gate3_semantic_mutants(
    gate1_map: Dict[str, Dict[str, Any]],
    wl_oracle: Dict[str, Any],
    *,
    atlas_only: bool = False,
) -> List[Dict[str, Any]]:
    """Execute live 5/5 Phase-2B semantic mutant kill suite (`SM-09`..`SM-13`).

    Every mutant:
      1. Builds a real temporary `.slab` in an isolated subprocess.
      2. GENUINELY PASSES opposite-CCX `C99 == Rust` `R_N` parity at `axiom_mask = 0x0000`, `caps = 0`!
      3. Is KILLED (`5 / 5`) by clean-room `oracle_part_b.py` + Gate 1!
    """
    all_mutants = [
        ("SM-09", "EProof", "ACBagPool set-dedup injecting false idempotence x*x = x", "ANTI-VAC-EPROOF-2"),
        ("SM-10", "EProof", "Assoc-only op lowered to commutative bag (a*b = b*a)", "ANTI-VAC-EPROOF-1"),
        ("SM-11", "EProof", "Drop DefMask guard check on partial op 1/0 / cross-sort INST", "ANTI-VAC-EPROOF-3"),
        ("SM-12", "EProof", "Unordered multi-output hyperedge matching swapping Fredkin wires", "ANTI-VAC-EPROOF-4"),
        ("SM-13", "Atlas", "Skip >=2-element witness gate (|M|=1) + 1-WL Shrikhande/Rook collision", "ANTI-VAC-ATLAS-1"),
    ]
    mutant_specs = [m for m in all_mutants if (not atlas_only or m[0] == "SM-13")]

    results: List[Dict[str, Any]] = []
    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env["PYTHONPATH"] = str(REPO_ROOT)

    with tempfile.TemporaryDirectory(prefix="oracle_part_b_mut_") as td:
        td_p = Path(td)
        builder_py = td_p.joinpath("build_mutant_b.py")
        builder_py.write_text(_MUTANT_BUILDER_B_CODE, encoding="utf-8")

        for mut_id, subsys, desc, gate1_ref in mutant_specs:
            assert gate1_ref in gate1_map and gate1_map[gate1_ref]["parity_ok"], f"Missing Gate-1 ref {gate1_ref}"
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

            # 1. Confirm mutant GENUINELY PASSES Ring-2 opposite-CCX C99 == Rust R_N parity at axiom_mask = 0!
            parsed = parse_slab_cleanroom(mut_slab)
            assert parsed.slab_caps == 0 and parsed.all_imports_zero_caps_axioms
            assert all(m.caps == 0 and m.axiom_mask == 0 for m in parsed.items)
            par = verify_opposite_ccx_parity(mut_slab)
            assert par["ok"], f"Mutant {mut_id} MUST pass Ring-2 R_N parity: {par}"

            # 2. Apply clean-room semantic oracle kill check!
            killed = False
            kill_reason = ""
            if subsys == "EProof":
                chk = cleanroom_verify_eproof_problem_and_tape(mut_meta)
                if not chk["valid"]:
                    killed = True
                    kill_reason = f"cleanroom_eproof_oracle_reject: {chk['reason']} + {gate1_ref}"
            elif subsys == "Atlas":
                slices = extract_word_slices_by_magic(parsed, ATLAS_WITNESS_MAGIC)
                assert len(slices) >= 1
                chk = cleanroom_verify_atlas_witness_words(slices[0])
                if (not chk["valid"]) and wl_oracle["separated"] and wl_oracle["c6_vs_2k3_separated"]:
                    killed = True
                    kill_reason = (
                        f"cleanroom_atlas_witness_reject: {chk['reason']} + "
                        f"flint_k4_sep(sh={wl_oracle['shrikhande_k4_cliques']}!=rk={wl_oracle['rook_4x4_k4_cliques']}) + "
                        f"{gate1_ref}"
                    )

            assert killed, f"CRITICAL: Semantic mutant {mut_id} ESCAPED oracle_part_b!"
            results.append(
                {
                    "id": mut_id,
                    "phase": "2b",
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

    expected_n = 1 if atlas_only else 5
    assert len(results) == expected_n and all(r["killed"] for r in results)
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


def main(argv: Optional[Sequence[str]] = None) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    check_only = "--check-only" in args
    atlas_only = "--atlas-only" in args

    t0 = time.perf_counter_ns()
    gate1 = verify_gate1_antivacuity(atlas_only=atlas_only)
    gate1_map = {item["id"]: item for item in gate1}
    gate2 = verify_gate2_redecode_and_oracles(atlas_only=atlas_only)
    gate3 = verify_gate3_semantic_mutants(gate1_map, gate2["wl_hard_oracle"], atlas_only=atlas_only)
    total_ns = time.perf_counter_ns() - t0

    live_tree_b3 = compute_canonical_tree_blake3_cleanroom(REPO_ROOT)
    live_manifest_sha = sha256_file(MANIFEST_PATH) if MANIFEST_PATH.is_file() else ""

    receipt: Dict[str, Any] = {
        "schema_version": 1,
        "phase": "2b",
        "suite": "tests/oracles/oracle_part_b.py",
        "tree_blake3": live_tree_b3,
        "manifest_sha256": live_manifest_sha,
        "scope_disclaimer": SCOPE_DISCLAIMER,
        "paper_inputs": PAPER_INPUTS,
        "anti_vacuity_proofs_verified": len(gate1),
        "anti_vacuity_proofs": gate1,
        "raw_redecode_checked": gate2["raw_redecode_checked"],
        "raw_redecode_workloads": gate2["workloads"],
        "oracle_cases_passed": {
            "atlas_witness_cases": gate2["atlas_witness_cases"],
            "eproof_cases": gate2["eproof_cases"],
            "wl_hard_oracle": gate2["wl_hard_oracle"],
            "flint_version": str(flint.__version__),
            "sympy_version": str(sympy.__version__),
        },
        "mutants_tested": len(gate3),
        "mutants_killed": sum(1 for m in gate3 if m["killed"]),
        "mutants": gate3,
        "total_duration_ns": total_ns,
        "provenance": {
            "tree_blake3": live_tree_b3,
            "manifest_sha256": live_manifest_sha,
        },
        "artifacts": build_artifact_bindings(),
        "verdict": "PASS",
    }

    if not check_only and not atlas_only:
        EVIDENCE_OUT.parent.mkdir(parents=True, exist_ok=True)
        EVIDENCE_OUT.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")

    print(
        f"[oracle_part_b] PASS: anti_vac={len(gate1)} redecode={gate2['raw_redecode_checked']} "
        f"mutants_killed={receipt['mutants_killed']}/{receipt['mutants_tested']} "
        f"wl_k4=(0 vs 8) ms={total_ns // 1000000}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
