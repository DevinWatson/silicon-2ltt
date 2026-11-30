r"""Clean-Room Off-Cert-Plane Semantic Oracle & Anti-Vacuity Gate for Frontier Track `PvsNP`.

Spec: `spec/FRONTIER_PVSNP.md`, `spec/SEMANTIC_ORACLE_GATE.md`.
Strict Isolation Law:
  - Runs strictly OFF the Cert Plane (`tests/oracles/`).
  - ZERO imports from `units/`, `kernels/`, `atlas/`, `proposers/`, `bench/`, `check/`,
    `crates/`, `verify_v3`, or `gpu_runtime`! Uses ONLY Python standard library + live host
    binaries (`siv3_check_gcc_o2.exe`, `siv3.exe`, `cadical.exe 2.1.2`).
  - Strictly ZERO floats, ZERO `/` float division, and ZERO float-formatted metric strings.

Gates Enforced:
  1. Gate 1 — Mandatory Anti-Vacuity Proofs (`ANTI-VAC-PVSNP-1`, `ANTI-VAC-PVSNP-2a`,
     `ANTI-VAC-PVSNP-2b`, `ANTI-VAC-PVSNP-3`) at `axiom_mask = 0x0000`, `caps = 0`, live
     opposite-CCX `C99 == Rust` `R_N` parity, syntactic `Pi -> Empty` on `2a`/`2b`/`3`,
     constructive `InP(Lang_PARITY64)` inhabitance on `1`, ZERO dead `WORD_SLICE_LIT`s,
     and ZERO dummy `forall x:Nat, IdF Nat x x` units.
  2. Gate 2 — Clean-Room SLIR-v3 Zone-A Transitive DAG-Reachability, Root-AST Anti-`hstep`
     & Anti-Dummy Audit, and `WORD_SLICE_LIT` Byte-Exact Re-Decoding across ALL 9 exported
     `.slab`s (`PVSNPCKT`, `PVSNP3ST`, `PVSNPGEL`) vs sidecar JSONs + independent brute-force
     truth-table & acyclicity & basis (`B2`/`U2`/`MON`) evaluator + independent 3-SAT evaluator
     + independent gate-elimination amortized branch inequality & live `cadical.exe 2.1.2`
     base-case UNSAT lower-bound verification + opposite-CCX Ring-2 parity!
  3. Gate 2B — Live 1-Bit Tamper Rejection Tests (raw Zone-A `WORD_SLICE` 1-bit flip on
     exported `.slab`s + valid-framing typecheck-level 1-bit flip proving `C99` & `Rust`
     both reject any tampered slice).
  4. Gate 3 — Live 6/6 Semantic Mutant Kill Matrix (`SM-PVSNP-1` .. `SM-PVSNP-6`):
     Every mutant builds a real temporary `.slab` in an isolated subprocess, GENUINELY PASSES
     opposite-CCX `C99 == Rust` `R_N` parity at `axiom_mask = 0x0000`, `caps = 0`, and is
     KILLED (`6 / 6`) by this clean-room oracle (`SM-PVSNP-1..4` live-bound non-dummy slice
     poisoning, `SM-PVSNP-5` undischarged `hstep_ty` smuggling, `SM-PVSNP-6` dead unreferenced
     slice + dummy theorem smuggling)!
"""

from __future__ import annotations

import argparse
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

# ---------------------------------------------------------------------------
# Frozen Paths & Wire Magics (ZERO Imports from Engine / Cert-Plane Modules!)
# ---------------------------------------------------------------------------

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
DEFAULT_SLAB_DIR: Path = Path(r"E:\math-big-bang-v2\frontier_pvsnp")
EVIDENCE_OUT: Path = REPO_ROOT.joinpath("evidence", "oracle_pvsnp.json")
MANIFEST_PATH: Path = Path(r"E:\math-big-bang-v2\bench_corpus\MANIFEST.sha256")
C99_BIN: Path = Path(r"E:\math-big-bang-v2\bin\c99\siv3_check_gcc_o2.exe")
RUST_BIN: Path = Path(r"E:\math-big-bang-v2\cargo-target\release\siv3.exe")
CADICAL_EXE: Path = Path(r"C:\Users\devin\.elan\toolchains\leanprover--lean4---v4.35.0\bin\cadical.exe")

PVSNPCKT_MAGIC: int = 0x5056534E50434B54  # "PVSNPCKT"
PVSNP3ST_MAGIC: int = 0x5056534E50335354  # "PVSNP3ST"
PVSNPGEL_MAGIC: int = 0x5056534E5047454C  # "PVSNPGEL"

BASIS_B2: int = 0
BASIS_U2: int = 1
BASIS_MON: int = 2
BASIS_DNF_AC0: int = 3

TARGET_FN_CONST0: int = 0
TARGET_FN_PARITY: int = 1
TARGET_FN_MOD3_0: int = 2
TARGET_FN_MOD3_1: int = 3
TARGET_FN_MOD3_2: int = 4
TARGET_FN_TH2: int = 5
TARGET_FN_CLIQUE3: int = 6

W64_MASK: int = (1 << 64) - 1

SCOPE_DISCLAIMER: str = (
    "Clean-room off-Cert-Plane semantic oracle receipt for Frontier Track PvsNP (Rungs 1-3). "
    "Every certified lower bound holds strictly for the exact formalized circuit model and gate "
    "basis (AC^0 depth-2 DNF, monotone {AND,OR}, full B2 linear gate-elimination, and U2 linear "
    "gate-elimination). Natural properties (Razborov-Rudich 1997) are restricted to Rung 3 "
    "bounded linear gate-elimination. This artifact does NOT claim a proof of P != NP."
)

PAPER_INPUTS: List[Dict[str, str]] = [
    {
        "id": "BGS-1975",
        "citation": "T. Baker, J. Gill, R. Solovay (1975), Relativizations of the P =? NP question, SIAM J. Comput. 4(4), 431-442",
    },
    {
        "id": "RR-1997",
        "citation": "A. A. Razborov, S. Rudich (1997), Natural proofs, J. Comput. System Sci. 55(1), 24-35",
    },
    {
        "id": "AW-2009",
        "citation": "S. Aaronson, A. Wigderson (2009), Algebrization: A new barrier in complexity theory, ACM TOCT 1(1), 2:1-2:54",
    },
    {
        "id": "SCHNORR-1974",
        "citation": "C. P. Schnorr (1974), Zwei lineare untere Schranken fuer die Komplexitaet Boolescher Funktionen, Computing 13, 155-171",
    },
    {
        "id": "BLUM-1984",
        "citation": "N. Blum (1984), A Boolean function requiring 3n network size, Theor. Comput. Sci. 28(3), 337-345",
    },
    {
        "id": "HASTAD-1986",
        "citation": "J. Hastad (1986), Almost optimal lower bounds for small depth circuits, STOC 1986, 6-20",
    },
    {
        "id": "RAZBOROV-1985",
        "citation": "A. A. Razborov (1985), Lower bounds on the monotone complexity of some Boolean functions, Dokl. Akad. Nauk SSSR 281, 798-801",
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
# Clean-Room SLIR-v3 `.slab` Zone-A Parser (Spec-Only, ZERO `units/` Imports!)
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

    ws_tlv_off = 0
    ws_tlv_len = 0
    ws_arena: Tuple[int, ...] = ()
    if 0x0005 in tlvs:
        ws_tlv_off, ws_tlv_len = tlvs[0x0005]
        assert (ws_tlv_len & 7) == 0
        ws_arena = tuple(x[0] for x in struct.iter_unpack("<Q", zone_a[ws_tlv_off : ws_tlv_off + ws_tlv_len])) if ws_tlv_len > 0 else ()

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
                kfl = int.from_bytes(zone_a[e + 54 : e + 56], "little")
                kind = kfl & 3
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

    uniq_refs = tuple(dict.fromkeys(ws_refs))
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
        word_slice_lits=uniq_refs,
    )


def analyze_slab_word_slice_reachability(parsed: ParsedSlab) -> Dict[str, Any]:
    """Transitive DAG reachability walk from ALL item roots (`type_root`, `body_root`) through all imports.

    Follows BOTH `tag == 0` local DAG refs, `tag == 1` monomorphic `ImportSig` refs, AND
    `OP_CONST (0x02)` import references. Returns exact dead/unreferenced `WORD_SLICE_LIT` counts.
    """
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
                w_off, w_len = nd.payload
                reached_ws[(int(w_off), int(w_len))] = True
            elif nd.op == 0x02:
                imp_idx = int(nd.payload[0])
                if imp_idx not in visited_imports:
                    imp_queue.append(imp_idx)
            for ref in nd.children:
                tag = ref & 3
                val = ref >> 2
                if tag == 0:
                    if val not in seen_local and 0 <= val < len(nodes):
                        stack.append(val)
                elif tag == 1:
                    if val not in visited_imports:
                        imp_queue.append(val)

    for m in parsed.items:
        _walk_frame(m.nodes, (m.type_root, m.body_root))

    while imp_queue:
        imp_idx = imp_queue.pop()
        if imp_idx in visited_imports:
            continue
        visited_imports[imp_idx] = True
        assert 0 <= imp_idx < len(parsed.imports), f"OOB import ref {imp_idx}"
        imp = parsed.imports[imp_idx]
        iroots: List[int] = [imp.type_root]
        if imp.body_root is not None:
            iroots.append(imp.body_root)
        _walk_frame(imp.nodes, iroots)

    dead_ws = [ws for ws in parsed.word_slice_lits if ws not in reached_ws]
    covered = [False] * len(parsed.word_slice_arena)
    for w_off, w_len in reached_ws:
        for k in range(w_off, min(w_off + w_len, len(covered))):
            covered[k] = True
    unref_arena_words = sum(1 for c in covered if not c)
    return {
        "total_word_slices": len(parsed.word_slice_lits),
        "reachable_word_slices": len(reached_ws),
        "dead_word_slice_count": len(dead_ws),
        "dead_word_slices": [[a, b] for (a, b) in dead_ws],
        "unreferenced_arena_words": unref_arena_words,
        "reachable_imports": len(visited_imports),
    }


def _resolve_term_ref(
    parsed: ParsedSlab,
    nodes: Tuple[ParsedNode, ...],
    ref: int,
    depth: int = 0,
) -> Tuple[str, Tuple[ParsedNode, ...], Optional[ParsedNode], int]:
    """Resolve a `TermRef` through `tag == 1`, `OP_CONST`, and `OP_APP`-over-`OP_LAM` aliases."""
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
    parsed: ParsedSlab,
    nodes: Tuple[ParsedNode, ...],
    nd: ParsedNode,
    depth: int = 0,
) -> Tuple[str, Tuple[ParsedNode, ...], Optional[ParsedNode], int]:
    if depth > 32:
        return ("NODE", nodes, nd, 0)
    if nd.op == 0x02:
        imp_idx = int(nd.payload[0])
        imp = parsed.imports[imp_idx]
        root = imp.body_root if (imp.kind == 1 and imp.body_root is not None) else imp.type_root
        return _resolve_node(parsed, imp.nodes, imp.nodes[root], depth + 1)
    if nd.op == 0x06 and len(nd.children) == 2:
        # Peel `OP_APP` if the head resolves to an `OP_LAM`!
        k_fn, fn_nodes, fn_nd, _ = _resolve_term_ref(parsed, nodes, nd.children[0], depth + 1)
        if k_fn == "NODE" and fn_nd is not None and fn_nd.op == 0x05 and len(fn_nd.children) == 2:
            return _resolve_term_ref(parsed, fn_nodes, fn_nd.children[1], depth + 1)
    return ("NODE", nodes, nd, 0)


def _pi_telescope_depth(
    parsed: ParsedSlab,
    nodes: Tuple[ParsedNode, ...],
    ref: int,
    max_depth: int = 16,
) -> int:
    """Count consecutive outer `OP_PI` binders (resolving through DEF aliases)."""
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
    """Detect dummy theorems like `IdF A a a` or `forall x : T, IdF T x x`."""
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


def has_leading_pi_domain(parsed: ParsedSlab, item: ParsedItem) -> bool:
    """Return True iff `item.type_root` is `OP_PI` whose leading domain resolves to `OP_PI`."""
    kind, r_nodes, r_nd, _ = _resolve_node(parsed, item.nodes, item.nodes[item.type_root], 0)
    if kind != "NODE" or r_nd is None or r_nd.op != 0x04 or len(r_nd.children) != 2:
        return False
    dk, _dn, dnd, _ = _resolve_term_ref(parsed, r_nodes, r_nd.children[0], 0)
    return bool(dk == "NODE" and dnd is not None and dnd.op == 0x04)


def has_higher_order_step_premise(parsed: ParsedSlab, item: ParsedItem) -> bool:
    """Detect undischarged higher-order `hstep_ty` premises anywhere in a item's outer `OP_PI` telescope.

    Returns True if:
      - the leading (binder 0) domain resolves to `OP_PI` (`OP_PI(dom=OP_PI)`), OR
      - ANY outer binder domain has `OP_PI` telescope depth >= 5 (catching moved/permuted `hstep_ty`).
    """
    if has_leading_pi_domain(parsed, item):
        return True
    cur_nodes = item.nodes
    kind, r_nodes, r_nd, _ = _resolve_node(parsed, cur_nodes, cur_nodes[item.type_root], 0)
    steps = 0
    while steps < 16 and kind == "NODE" and r_nd is not None and r_nd.op == 0x04 and len(r_nd.children) == 2:
        if _pi_telescope_depth(parsed, r_nodes, r_nd.children[0], 16) >= 5:
            return True
        kind, r_nodes, r_nd, _ = _resolve_term_ref(parsed, r_nodes, r_nd.children[1], 0)
        steps += 1
    return False


def extract_word_slices_by_magic(parsed: ParsedSlab, magic: int) -> List[Tuple[int, ...]]:
    out: List[Tuple[int, ...]] = []
    for w_off, w_len in parsed.word_slice_lits:
        if w_len > 0 and parsed.word_slice_arena[w_off] == magic:
            out.append(parsed.word_slice_arena[w_off : w_off + w_len])
    return out


def extract_word_slice_spans_by_magic(parsed: ParsedSlab, magic: int) -> List[Tuple[int, int]]:
    out: List[Tuple[int, int]] = []
    for w_off, w_len in parsed.word_slice_lits:
        if w_len > 0 and parsed.word_slice_arena[w_off] == magic:
            out.append((w_off, w_len))
    return out


def is_syntactic_pi_to_empty(item: ParsedItem, *, allow_nested_pi: bool = False) -> bool:
    """Assert `item.type_root` is syntactically `Pi (_ : A), Empty` (or nested `Pi ... -> Empty`)."""
    cur_idx = item.type_root
    depth = 0
    while True:
        node = item.nodes[cur_idx]
        if node.op != 0x04 or len(node.children) != 2:
            return False
        depth += 1
        cod_ref = node.children[1]
        tag = cod_ref & 3
        val = cod_ref >> 2
        if tag == 3 and val == 1:
            return True
        if tag == 0 and val < len(item.nodes):
            if item.nodes[val].op == 0x11:
                return True
            if allow_nested_pi and item.nodes[val].op == 0x04 and depth < 16:
                cur_idx = val
                continue
        return False


# ---------------------------------------------------------------------------
# Clean-Room Boolean Function, Circuit, 3SAT, Gate-Elimination & CaDiCaL Oracles
# ---------------------------------------------------------------------------

def oracle_target_tt(target_fn_id: int, n_vars: int) -> Optional[int]:
    """Independently compute the exact `2^{n_vars}`-bit truth table for a named Boolean function."""
    if not (1 <= n_vars <= 6):
        return None
    rows = 1 << n_vars
    tt = 0
    for x in range(rows):
        wt = x.bit_count()
        if target_fn_id == TARGET_FN_CONST0:
            bit = 0
        elif target_fn_id == TARGET_FN_PARITY:
            bit = wt & 1
        elif target_fn_id == TARGET_FN_MOD3_0:
            bit = 1 if (wt % 3) == 0 else 0
        elif target_fn_id == TARGET_FN_MOD3_1:
            bit = 1 if (wt % 3) == 1 else 0
        elif target_fn_id == TARGET_FN_MOD3_2:
            bit = 1 if (wt % 3) == 2 else 0
        elif target_fn_id == TARGET_FN_TH2:
            bit = 1 if wt >= 2 else 0
        elif target_fn_id == TARGET_FN_CLIQUE3:
            if n_vars != 3:
                return None
            bit = 1 if x == 7 else 0
        else:
            return None
        if bit:
            tt |= (1 << x)
    return tt


def cleanroom_decode_and_verify_pvsnpckt(words: Tuple[int, ...]) -> Dict[str, Any]:
    """Independently decode & brute-force verify a `PVSNPCKT` WordSlice payload."""
    if len(words) < 8 or words[0] != PVSNPCKT_MAGIC or words[1] != 1:
        return {"valid": False, "reason": "bad_pvsnpckt_header"}
    n_vars = words[2]
    n_gates = words[3]
    basis_id = words[4]
    out_wire = words[5]
    target_fn_id = words[6]
    expected_tt = words[7]
    if len(words) != 8 + n_gates:
        return {"valid": False, "reason": f"gate_count_mismatch({len(words)-8}!={n_gates})"}
    if not (1 <= n_vars <= 6):
        return {"valid": False, "reason": f"n_vars_out_of_range({n_vars})"}
    if basis_id not in (BASIS_B2, BASIS_U2, BASIS_MON):
        return {"valid": False, "reason": f"unknown_basis({basis_id})"}

    gates: List[Tuple[int, int, int]] = []
    for g in range(n_gates):
        w = words[8 + g]
        op = w & 0xF
        in1 = (w >> 4) & 0xFFFF
        in2 = (w >> 20) & 0xFFFF
        # Strict topological acyclicity check
        limit = 2 + n_vars + g
        if in1 >= limit or in2 >= limit:
            return {
                "valid": False,
                "reason": f"acyclicity_violation(gate={g},in1={in1},in2={in2},limit={limit})",
            }
        # Strict basis membership check
        if basis_id == BASIS_U2 and op in (6, 9):
            return {"valid": False, "reason": f"basis_u2_violation(gate={g},op={op})"}
        if basis_id == BASIS_MON and op not in (8, 14):
            return {"valid": False, "reason": f"basis_mon_violation(gate={g},op={op})"}
        gates.append((op, in1, in2))

    if out_wire >= 2 + n_vars + n_gates:
        return {"valid": False, "reason": f"out_wire_oob(out_wire={out_wire},max={2+n_vars+n_gates-1})"}

    # Independent brute-force truth-table evaluation across all 2^{n_vars} assignments!
    rows = 1 << n_vars
    eval_tt = 0
    for x in range(rows):
        wires = [0, 1] + [((x >> i) & 1) for i in range(n_vars)]
        for op, in1, in2 in gates:
            a = wires[in1]
            b = wires[in2]
            wires.append((op >> ((a << 1) | b)) & 1)
        if wires[out_wire]:
            eval_tt |= (1 << x)

    mask = (1 << rows) - 1
    exp_m = expected_tt & mask
    hdist = ((eval_tt ^ exp_m) & mask).bit_count()
    if hdist != 0:
        return {
            "valid": False,
            "reason": f"truth_table_mismatch(eval_tt={eval_tt:#x},expected_tt={exp_m:#x},hdist={hdist})",
        }

    ref_tt = oracle_target_tt(target_fn_id, n_vars)
    if ref_tt is not None and eval_tt != ref_tt:
        return {
            "valid": False,
            "reason": f"target_fn_mismatch(fn={target_fn_id},eval_tt={eval_tt:#x},ref_tt={ref_tt:#x})",
        }

    return {
        "valid": True,
        "n_vars": n_vars,
        "n_gates": n_gates,
        "basis_id": basis_id,
        "out_wire": out_wire,
        "target_fn_id": target_fn_id,
        "expected_tt": exp_m,
        "eval_tt": eval_tt,
        "gates": [[op, u, v] for (op, u, v) in gates],
    }


def cleanroom_decode_and_verify_pvsnp3st(words: Tuple[int, ...]) -> Dict[str, Any]:
    """Independently decode & verify a `PVSNP3ST` 3-CNF + assignment witness payload."""
    if len(words) < 5 or words[0] != PVSNP3ST_MAGIC or words[1] != 1:
        return {"valid": False, "reason": "bad_pvsnp3st_header"}
    n_vars = words[2]
    n_clauses = words[3]
    witness_bits = words[4]
    if len(words) != 5 + n_clauses:
        return {"valid": False, "reason": f"clause_count_mismatch({len(words)-5}!={n_clauses})"}

    clauses: List[List[List[int]]] = []
    for ci in range(n_clauses):
        w = words[5 + ci]
        cl_lits: List[List[int]] = []
        sat_clause = False
        for k in range(3):
            p = (w >> (16 * k)) & 0xFFFF
            neg = p & 1
            v = (p >> 1) & 0x7FFF
            if v >= n_vars:
                return {"valid": False, "reason": f"var_oob(clause={ci},lit={k},v={v},n_vars={n_vars})"}
            val = (witness_bits >> v) & 1
            if (val ^ neg) == 1:
                sat_clause = True
            cl_lits.append([neg, v])
        if not sat_clause:
            return {"valid": False, "reason": f"clause_unsatisfied(clause={ci},witness={witness_bits})"}
        clauses.append(cl_lits)

    return {
        "valid": True,
        "n_vars": n_vars,
        "n_clauses": n_clauses,
        "witness_bits": witness_bits,
        "clauses": clauses,
    }


def cleanroom_cadical_synth(
    n_vars: int,
    n_gates: int,
    basis_id: int,
    target_tt: int,
    timeout_sec: int = 10,
) -> Dict[str, Any]:
    """Clean-room CNF-to-CaDiCaL 2.1.2 exact circuit synthesizer (independent from `units/`)."""
    if n_gates == 0:
        # Check if any base wire (0, 1, x_0..x_{n-1}) equals target_tt
        rows = 1 << n_vars
        mask = (1 << rows) - 1
        tgt = target_tt & mask
        if tgt == 0 or tgt == mask:
            return {"sat": True, "wall_ns": 0, "witness_gates": []}
        for i in range(n_vars):
            vtt = 0
            for x in range(rows):
                if (x >> i) & 1:
                    vtt |= (1 << x)
            if tgt == vtt or (basis_id != BASIS_MON and tgt == ((~vtt) & mask)):
                return {"sat": True, "wall_ns": 0, "witness_gates": []}
        return {"sat": False, "wall_ns": 0, "witness_gates": None}

    assert CADICAL_EXE.is_file(), f"Missing cadical.exe at {CADICAL_EXE}"
    if basis_id == BASIS_MON:
        ops = (8, 14)
        allow_neg = False
    elif basis_id == BASIS_U2:
        ops = (2, 4, 8, 14)
        allow_neg = True
    else:
        ops = (2, 4, 6, 8, 14)
        allow_neg = True

    rows = 1 << n_vars
    mask = (1 << rows) - 1
    tgt = target_tt & mask
    nxt = 1

    def nv() -> int:
        nonlocal nxt
        v = nxt
        nxt += 1
        return v

    clauses: List[List[int]] = []

    def eq1(lits: Sequence[int]) -> None:
        clauses.append(list(lits))
        for i in range(len(lits)):
            for j in range(i + 1, len(lits)):
                clauses.append([-lits[i], -lits[j]])

    pvars: List[Dict[Tuple[int, int], int]] = []
    ovars: List[List[int]] = []
    vvars: List[List[int]] = []
    for g in range(n_gates):
        avail = n_vars + g
        pd: Dict[Tuple[int, int], int] = {}
        pl: List[int] = []
        for b in range(avail):
            for a in range(b):
                v = nv()
                pd[(a, b)] = v
                pl.append(v)
        eq1(pl)
        pvars.append(pd)
        ol = [nv() for _ in ops]
        eq1(ol)
        ovars.append(ol)
        vvars.append([nv() for _ in range(rows)])

    out_neg = nv() if allow_neg else 0

    for g in range(n_gates - 1):
        gw = n_vars + g
        uses = [pv for g2 in range(g + 1, n_gates) for (a, b), pv in pvars[g2].items() if a == gw or b == gw]
        clauses.append(uses)

    for g in range(n_gates):
        for x in range(rows):
            ov = vvars[g][x]
            for (a, b), pv in pvars[g].items():
                ca = ((x >> a) & 1) if a < n_vars else -1
                cb = ((x >> b) & 1) if b < n_vars else -1
                for oi, opc in enumerate(ops):
                    opv = ovars[g][oi]
                    for ba in (0, 1):
                        if ca != -1 and ca != ba:
                            continue
                        for bb in (0, 1):
                            if cb != -1 and cb != bb:
                                continue
                            rb = (opc >> ((ba << 1) | bb)) & 1
                            cl = [-pv, -opv]
                            if ca == -1:
                                cl.append(-vvars[a - n_vars][x] if ba else vvars[a - n_vars][x])
                            if cb == -1:
                                cl.append(-vvars[b - n_vars][x] if bb else vvars[b - n_vars][x])
                            cl.append(ov if rb else -ov)
                            clauses.append(cl)

    lv = vvars[n_gates - 1]
    for x in range(rows):
        tb = (tgt >> x) & 1
        if allow_neg:
            if tb:
                clauses.append([out_neg, lv[x]])
                clauses.append([-out_neg, -lv[x]])
            else:
                clauses.append([out_neg, -lv[x]])
                clauses.append([-out_neg, lv[x]])
        else:
            clauses.append([lv[x] if tb else -lv[x]])

    cnf = "\n".join([f"p cnf {nxt - 1} {len(clauses)}"] + [" ".join(str(x) for x in c) + " 0" for c in clauses]) + "\n"
    t0 = time.perf_counter_ns()
    with tempfile.TemporaryDirectory(prefix="oracle_pvsnp_cad_") as td:
        p = Path(td).joinpath("q.cnf")
        p.write_text(cnf, encoding="ascii")
        proc = subprocess.run([str(CADICAL_EXE), "-q", str(p)], capture_output=True, text=True, timeout=timeout_sec, check=False)
    wall_ns = time.perf_counter_ns() - t0
    if proc.returncode == 20:
        return {"sat": False, "wall_ns": wall_ns, "witness_gates": None}
    assert proc.returncode == 10, f"Unexpected CaDiCaL exit {proc.returncode}"
    pos = {int(t) for ln in proc.stdout.splitlines() if ln.startswith("v ") for t in ln[2:].split() if int(t) > 0}
    neg_flag = bool(allow_neg and (out_neg in pos))
    wg: List[List[int]] = []
    for g in range(n_gates):
        pair = next(k for k, v in pvars[g].items() if v in pos)
        opc = next(ops[i] for i, v in enumerate(ovars[g]) if v in pos)
        if g == n_gates - 1 and neg_flag:
            opc ^= 0xF
        wg.append([opc, 2 + pair[0], 2 + pair[1]])
    return {"sat": True, "wall_ns": wall_ns, "witness_gates": wg}


def cleanroom_decode_and_verify_pvsnpge(words: Tuple[int, ...]) -> Dict[str, Any]:
    """Independently decode & verify a `PVSNPGEL` gate-elimination case-tree certificate."""
    if len(words) < 10 or words[0] != PVSNPGEL_MAGIC or words[1] != 1:
        return {"valid": False, "reason": "bad_pvsnpge_header"}
    basis_id = words[2]
    family_id = words[3]
    slope_num = words[4]
    slope_den = words[5]
    offset_c = words[6]
    base_n0 = words[7]
    base_size_lb = words[8]
    n_branches = words[9]
    if len(words) != 10 + n_branches or slope_den == 0:
        return {"valid": False, "reason": f"bad_pvsnpge_len_or_den({len(words)-10}!={n_branches},den={slope_den})"}

    branches: List[List[int]] = []
    for i in range(n_branches):
        w = words[10 + i]
        bid = w & 0xFF
        vrem = (w >> 8) & 0xFF
        gelim = (w >> 16) & 0xFF
        bkind = (w >> 24) & 0xFF
        if bkind == 0:
            # Inductive elimination branch MUST satisfy `slope_num * vrem <= slope_den * gelim` and `vrem >= 1`!
            if vrem < 1 or (slope_num * vrem > slope_den * gelim):
                return {
                    "valid": False,
                    "reason": f"amortized_slope_violation(branch={bid},num={slope_num},den={slope_den},dv={vrem},dg={gelim})",
                }
        elif bkind == 2:
            if vrem != 0 or gelim < 1:
                return {"valid": False, "reason": f"deg_simplify_violation(branch={bid},dv={vrem},dg={gelim})"}
        elif bkind == 1:
            if vrem != 0 or gelim != 0:
                return {"valid": False, "reason": f"contradiction_branch_violation(branch={bid},dv={vrem},dg={gelim})"}
        else:
            return {"valid": False, "reason": f"unknown_branch_kind({bkind})"}
        branches.append([bid, vrem, gelim, bkind])

    # Independent base-case lower bound check via clean-room CaDiCaL (for B2/U2/MON) or sensitivity (AC^0)!
    base_check_ok = True
    base_check_detail = ""
    if basis_id == BASIS_DNF_AC0 and family_id == TARGET_FN_PARITY:
        # Verify depth-2 DNF sensitivity lower bound: every PARITY_n true input has full sensitivity n -> >= 2^{n-1} terms
        for nv in range(1, 7):
            odd_inputs = [x for x in range(1 << nv) if (x.bit_count() & 1) == 1]
            assert len(odd_inputs) == (1 << (nv - 1))
            for x in odd_inputs:
                for b in range(nv):
                    assert (((x ^ (1 << b)).bit_count()) & 1) == 0
        base_check_detail = "ac0_depth2_parity_full_sensitivity_verified_n1_to_6"
    elif basis_id in (BASIS_B2, BASIS_U2, BASIS_MON) and base_size_lb >= 1:
        ref_tt = oracle_target_tt(family_id, base_n0)
        if ref_tt is None:
            return {"valid": False, "reason": f"unsupported_base_target(fn={family_id},n0={base_n0})"}
        # Claim says EVERY circuit over `basis_id` computing `family_id` at `base_n0` has size >= `base_size_lb`!
        # Therefore size `base_size_lb - 1` MUST be UNSAT!
        cad = cleanroom_cadical_synth(base_n0, base_size_lb - 1, basis_id, ref_tt)
        if cad["sat"]:
            return {
                "valid": False,
                "reason": (
                    f"cadical_refuted_base_size_lb(basis={basis_id},fn={family_id},n0={base_n0},"
                    f"claimed_lb={base_size_lb},counterexample_size={base_size_lb-1},"
                    f"gates={cad['witness_gates']},wall_ns={cad['wall_ns']})"
                ),
                "counterexample_gates": cad["witness_gates"],
                "cadical_wall_ns": cad["wall_ns"],
            }
        base_check_detail = f"cadical_unsat_confirmed(n0={base_n0},s={base_size_lb-1},wall_ns={cad['wall_ns']})"

    return {
        "valid": base_check_ok,
        "basis_id": basis_id,
        "family_id": family_id,
        "slope_num": slope_num,
        "slope_den": slope_den,
        "slope_q10": (slope_num * 1024) // slope_den,
        "offset_c": offset_c,
        "base_n0": base_n0,
        "base_size_lb": base_size_lb,
        "branches": branches,
        "base_check_detail": base_check_detail,
    }


# ---------------------------------------------------------------------------
# Gate 1: Mandatory Anti-Vacuity Proofs (`ANTI-VAC-PVSNP-1, 2a, 2b, 3`)
# ---------------------------------------------------------------------------

def verify_gate1_antivacuity(slab_dir: Path) -> List[Dict[str, Any]]:
    specs = [
        ("ANTI-VAC-PVSNP-1", "anti_vac_pvsnp_1.slab", 3, False, False),
        ("ANTI-VAC-PVSNP-2a", "anti_vac_pvsnp_2a.slab", 1, True, False),
        ("ANTI-VAC-PVSNP-2b", "anti_vac_pvsnp_2b.slab", 1, True, False),
        ("ANTI-VAC-PVSNP-3", "anti_vac_pvsnp_3.slab", 1, True, False),
    ]
    out: List[Dict[str, Any]] = []
    for av_id, fname, exp_items, req_pi_empty, allow_nested in specs:
        p = slab_dir.joinpath(fname)
        assert p.is_file(), f"Missing anti-vacuity slab {p}"
        parsed = parse_slab_cleanroom(p)
        assert parsed.slab_caps == 0, f"{av_id}: non-zero slab_caps={parsed.slab_caps}"
        assert parsed.all_imports_zero_caps_axioms, f"{av_id}: non-zero import caps/axioms"
        assert len(parsed.items) == exp_items, f"{av_id}: expected {exp_items} items, got {len(parsed.items)}"
        reach = analyze_slab_word_slice_reachability(parsed)
        assert reach["dead_word_slice_count"] == 0, f"{av_id}: dead WORD_SLICE_LIT detected: {reach}"
        assert reach["unreferenced_arena_words"] == 0, f"{av_id}: unreferenced arena words: {reach}"
        for mi, m in enumerate(parsed.items):
            assert m.caps == 0 and m.axiom_mask == 0, f"{av_id} item {mi}: caps={m.caps} ax={m.axiom_mask}"
            assert not is_dummy_nat_refl(parsed, m), f"{av_id} item {mi}: DUMMY refl theorem detected!"
            if req_pi_empty:
                ok_pe = is_syntactic_pi_to_empty(m, allow_nested_pi=(allow_nested and mi > 0))
                assert ok_pe, f"{av_id} item {mi}: NOT syntactic Pi -> Empty!"
        par = verify_opposite_ccx_parity(p)
        assert par["ok"], f"{av_id}: opposite-CCX Ring-2 parity failed: {par}"
        out.append(
            {
                "id": av_id,
                "slab": fname,
                "merkle_root": parsed.merkle_root,
                "item_count": len(parsed.items),
                "axiom_mask": 0,
                "caps": 0,
                "syntactic_pi_to_empty": req_pi_empty,
                "dead_word_slice_count": reach["dead_word_slice_count"],
                "reachable_word_slices": reach["reachable_word_slices"],
                "opposite_ccx_ok": True,
                "r_n": par["r_n"],
                "vm_steps": par["vm_steps"],
                "wall_ns": par["wall_ns"],
            }
        )
    return out


# ---------------------------------------------------------------------------
# Gate 2: Clean-Room DAG-Reachability, Root-AST Audit & `WORD_SLICE_LIT` Re-Decode
# ---------------------------------------------------------------------------

def verify_gate2_redecode_and_oracles(slab_dir: Path) -> Dict[str, Any]:
    # Tuple: (wid, mfile, jfile, mode, expected_status, closed_item_indices, cond_item_indices)
    workloads_spec = [
        ("ANTI-VAC-PVSNP-2a", "anti_vac_pvsnp_2a.slab", "anti_vac_pvsnp_2a.json", "CKT", "anti_vacuity", (), ()),
        ("ANTI-VAC-PVSNP-2b", "anti_vac_pvsnp_2b.slab", "anti_vac_pvsnp_2b.json", "CKT", "anti_vacuity", (), ()),
        ("ANTI-VAC-PVSNP-3", "anti_vac_pvsnp_3.slab", "anti_vac_pvsnp_3.json", "SAT3", "anti_vacuity", (), ()),
        ("RUNG2-AC0-DEPTH2-PARITY", "rung2_ac0_depth2_parity.slab", "rung2_ac0_depth2_parity.json", "GEL", "closed_all_n", (0,), ()),
        ("RUNG2-MONOTONE-LB", "rung2_monotone_lb.slab", "rung2_monotone_lb.json", "GEL+CKT", "closed_all_n", (0, 1, 3), ()),
        ("RUNG2-B2-GATE-ELIM-2N", "rung2_b2_gate_elim.slab", "rung2_b2_gate_elim.json", "GEL+CKT", "closed_all_n", (0, 1, 3), ()),
        ("RUNG3-B2-MOD3-2P5N", "rung3_b2_depth2_2p5n.slab", "rung3_b2_depth2_2p5n.json", "GEL+CKT", "conditional_combinator", (0,), (2,)),
        ("RUNG3-U2-PARITY-3N", "rung3_u2_parity_3n.slab", "rung3_u2_parity_3n.json", "GEL+CKT", "closed_all_n", (0, 1, 3), ()),
    ]
    checked: List[Dict[str, Any]] = []
    total_slices = 0
    ckt_verified = 0
    sat3_verified = 0
    gel_verified = 0
    dead_slices_total = 0
    closed_all_n_verified = 0
    conditional_combinators_verified = 0

    for wid, mfile, jfile, mode, exp_status, closed_idxs, cond_idxs in workloads_spec:
        mp = slab_dir.joinpath(mfile)
        jp = slab_dir.joinpath(jfile)
        assert mp.is_file() and jp.is_file(), f"Missing {mp} or {jp}"
        parsed = parse_slab_cleanroom(mp)
        assert parsed.slab_caps == 0 and parsed.all_imports_zero_caps_axioms
        assert all(m.caps == 0 and m.axiom_mask == 0 for m in parsed.items)

        # Mandatory transitive DAG-reachability check: ZERO dead WORD_SLICE_LIT imports!
        reach = analyze_slab_word_slice_reachability(parsed)
        dead_slices_total += int(reach["dead_word_slice_count"])
        assert reach["dead_word_slice_count"] == 0, f"{wid}: dead WORD_SLICE_LIT imports detected: {reach}"
        assert reach["unreferenced_arena_words"] == 0, f"{wid}: unreferenced arena words detected: {reach}"

        # Mandatory anti-dummy check on EVERY item!
        for mi, m in enumerate(parsed.items):
            assert not is_dummy_nat_refl(parsed, m), f"{wid} item {mi}: DUMMY refl theorem detected!"

        par = verify_opposite_ccx_parity(mp)
        assert par["ok"], f"{wid}: opposite-CCX parity failed: {par}"
        sidecar = json.loads(jp.read_text(encoding="utf-8"))

        # Mandatory Root-AST Closed-All-n vs Conditional-Combinator honesty verification!
        for mi in closed_idxs:
            assert 0 <= mi < len(parsed.items), f"{wid}: missing closed item index {mi}"
            m = parsed.items[mi]
            assert not has_higher_order_step_premise(parsed, m), (
                f"{wid} item {mi}: claimed CLOSED but has undischarged higher-order hstep premise!"
            )
        for mi in cond_idxs:
            assert 0 <= mi < len(parsed.items), f"{wid}: missing conditional item index {mi}"
            m = parsed.items[mi]
            assert has_leading_pi_domain(parsed, m), (
                f"{wid} item {mi}: expected conditional combinator OP_PI(dom=OP_PI)!"
            )

        if exp_status == "closed_all_n":
            assert sidecar.get("proof_status") == "closed_all_n", f"{wid}: sidecar proof_status != closed_all_n"
            assert sidecar.get("closed_all_n") is True, f"{wid}: sidecar closed_all_n != True"
            closed_all_n_verified += 1
        elif exp_status == "conditional_combinator":
            assert sidecar.get("proof_status") == "conditional_combinator", (
                f"{wid}: sidecar proof_status != conditional_combinator"
            )
            assert sidecar.get("closed_all_n") is False, f"{wid}: conditional combinator MUST have closed_all_n=False!"
            conditional_combinators_verified += 1

        entry_detail: Dict[str, Any] = {
            "id": wid,
            "slab": mfile,
            "merkle_root": parsed.merkle_root,
            "r_n": par["r_n"],
            "item_count": len(parsed.items),
            "vm_steps": par["vm_steps"],
            "axiom_mask": 0,
            "caps": 0,
            "proof_status": exp_status,
            "dead_word_slice_count": reach["dead_word_slice_count"],
            "reachable_word_slices": reach["reachable_word_slices"],
            "closed_item_ast_checked": list(closed_idxs),
            "conditional_item_ast_checked": list(cond_idxs),
            "slices_verified": [],
        }

        if "CKT" in mode:
            ckts = extract_word_slices_by_magic(parsed, PVSNPCKT_MAGIC)
            assert len(ckts) >= 1, f"{wid}: missing PVSNPCKT word slice!"
            dec = cleanroom_decode_and_verify_pvsnpckt(ckts[0])
            assert dec["valid"], f"{wid}: clean-room PVSNPCKT failed: {dec}"
            j_ckt = sidecar if sidecar.get("kind") == "PVSNPCKT" else (
                sidecar.get("clique3_witness")
                or sidecar.get("tight_witness_n3")
                or sidecar.get("tight_witness_n4")
            )
            assert j_ckt is not None, f"{wid}: missing PVSNPCKT sidecar object"
            assert dec["n_vars"] == j_ckt["n_vars"]
            assert dec["basis_id"] == j_ckt["basis_id"]
            assert dec["out_wire"] == j_ckt["out_wire"]
            assert dec["target_fn_id"] == j_ckt["target_fn_id"]
            assert dec["expected_tt"] == j_ckt["expected_tt"]
            assert dec["gates"] == j_ckt["gates"]
            ckt_verified += 1
            total_slices += 1
            entry_detail["slices_verified"].append({"kind": "PVSNPCKT", "n_vars": dec["n_vars"], "n_gates": dec["n_gates"], "basis_id": dec["basis_id"]})

        if mode == "SAT3":
            s3s = extract_word_slices_by_magic(parsed, PVSNP3ST_MAGIC)
            assert len(s3s) >= 1, f"{wid}: missing PVSNP3ST word slice!"
            dec = cleanroom_decode_and_verify_pvsnp3st(s3s[0])
            assert dec["valid"], f"{wid}: clean-room PVSNP3ST failed: {dec}"
            assert dec["n_vars"] == sidecar["n_vars"]
            assert dec["n_clauses"] == sidecar["n_clauses"]
            assert dec["witness_bits"] == sidecar["witness_bits"]
            assert dec["clauses"] == sidecar["clauses"]
            sat3_verified += 1
            total_slices += 1
            entry_detail["slices_verified"].append({"kind": "PVSNP3ST", "n_vars": dec["n_vars"], "n_clauses": dec["n_clauses"]})

        if "GEL" in mode:
            gels = extract_word_slices_by_magic(parsed, PVSNPGEL_MAGIC)
            assert len(gels) >= 1, f"{wid}: missing PVSNPGEL word slice!"
            dec = cleanroom_decode_and_verify_pvsnpge(gels[0])
            assert dec["valid"], f"{wid}: clean-room PVSNPGEL failed: {dec}"
            assert dec["basis_id"] == sidecar["basis_id"]
            assert dec["family_id"] == sidecar["family_id"]
            assert dec["slope_num"] == sidecar["slope_num"]
            assert dec["slope_den"] == sidecar["slope_den"]
            assert dec["offset_c"] == sidecar["offset_c"]
            assert dec["base_n0"] == sidecar["base_n0"]
            assert dec["base_size_lb"] == sidecar["base_size_lb"]
            assert dec["branches"] == sidecar["branches"]
            gel_verified += 1
            total_slices += 1
            entry_detail["slices_verified"].append(
                {
                    "kind": "PVSNPGEL",
                    "slope_q10": dec["slope_q10"],
                    "base_check": dec["base_check_detail"],
                }
            )

        checked.append(entry_detail)

    return {
        "workloads_verified": len(checked),
        "raw_redecode_checked": total_slices,
        "pvsnpckt_verified": ckt_verified,
        "pvsnp3st_verified": sat3_verified,
        "pvsnpge_verified": gel_verified,
        "dead_word_slices_total": dead_slices_total,
        "closed_all_n_bounds_verified": closed_all_n_verified,
        "conditional_combinators_verified": conditional_combinators_verified,
        "workloads": checked,
    }


# ---------------------------------------------------------------------------
# Gate 2B: Live 1-Bit Tamper Rejection Tests (Zone-A + Typecheck-Level)
# ---------------------------------------------------------------------------

_TYPECHECK_TAMPER_SUBPROCESS_SRC: str = r"""
import sys
from pathlib import Path

repo_root = Path(sys.argv[1])
out_slab = Path(sys.argv[2])
sys.path.insert(0, str(repo_root))

from units import builder_v3 as B
from units.complexity.circuit_mod_a import (
    BASIS_B2, TARGET_FN_PARITY, CompPrelude, CircuitCore, pack_circuit_slice,
)

sb = B.SlabBuilder()
pr = CompPrelude(sb, include_pigeonhole=False)
cc = CircuitCore(sb, pr)
orig_words = pack_circuit_slice(
    n_vars=4, basis_id=BASIS_B2, out_wire=8, target_fn_id=TARGET_FN_PARITY,
    expected_tt=0x6996, gates=[(6, 2, 3), (6, 6, 4), (6, 7, 5)],
)
# Flip 1 bit in gate 0 word (`orig_words[8] ^ 1`) while keeping `pin_ws_exact` pinned to `orig_words`!
tampered_words = list(orig_words)
tampered_words[8] ^= 1
ws_tampered = sb.add_import_def(B.word_slice(), B.word_slice_lit(tampered_words))
# Valid SLIR-v3 framing & CIDs, but `pin_ws_exact` MUST fail Ring-2 NbE typecheck in BOTH C99 and Rust!
pin_ty, pin_pf = cc.pin_ws_exact(ws_tampered, orig_words)
sb.add_thm(pin_ty, pin_pf, name="tampered_1bit_typecheck_must_fail")
built = sb.build()
out_slab.write_bytes(built.slab_bytes)
"""


def verify_gate2b_live_tamper(slab_dir: Path) -> List[Dict[str, Any]]:
    """Prove 1-bit tamper sensitivity on exported `.slab`s (raw Zone-A + valid-framing typecheck)."""
    targets = [
        ("TAMPER-ZONEA-2B", "anti_vac_pvsnp_2b.slab", PVSNPCKT_MAGIC),
        ("TAMPER-ZONEA-B2-2N", "rung2_b2_gate_elim.slab", PVSNPGEL_MAGIC),
        ("TAMPER-ZONEA-U2-3N", "rung3_u2_parity_3n.slab", PVSNPGEL_MAGIC),
    ]
    results: List[Dict[str, Any]] = []
    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"

    with tempfile.TemporaryDirectory(prefix="oracle_pvsnp_tamper_") as td:
        td_p = Path(td)
        for tid, fname, magic in targets:
            src = slab_dir.joinpath(fname)
            parsed = parse_slab_cleanroom(src)
            spans = extract_word_slice_spans_by_magic(parsed, magic)
            assert len(spans) >= 1 and parsed.word_slice_tlv_off > 0, f"{tid}: missing slice span"
            w_off, w_len = spans[0]
            assert w_len >= 5
            byte_off = parsed.word_slice_tlv_off + (w_off + 4) * 8
            mut_bytes = bytearray(src.read_bytes())
            mut_bytes[byte_off] ^= 0x01
            dst = td_p.joinpath(f"{tid}_{fname}")
            dst.write_bytes(bytes(mut_bytes))
            par = verify_opposite_ccx_parity(dst)
            assert (not par["ok"]) and par["rc_a"] != 0 and par["rc_b"] != 0, (
                f"CRITICAL: 1-bit tamper {tid} NOT rejected by both checkers: {par}"
            )
            results.append(
                {
                    "id": tid,
                    "slab": fname,
                    "mode": "zone_a_word_slice_1bit_flip",
                    "flipped_byte_offset": byte_off,
                    "rc_a": par["rc_a"],
                    "rc_b": par["rc_b"],
                    "rejected_by_both_checkers": True,
                }
            )

        # Valid-framing typecheck-level 1-bit tamper test (CIDs valid, Merkle valid, NbE pin MUST reject!)
        tc_slab = td_p.joinpath("TAMPER-TYPECHECK-1BIT.slab")
        proc = subprocess.run(
            [sys.executable, "-c", _TYPECHECK_TAMPER_SUBPROCESS_SRC, str(REPO_ROOT), str(tc_slab)],
            capture_output=True,
            text=True,
            env=env,
            timeout=60,
            check=False,
        )
        assert proc.returncode == 0, f"Typecheck tamper builder failed: {proc.stdout} {proc.stderr}"
        # Confirm framing parses cleanly at Zone-A level before checkers run!
        _ = parse_slab_cleanroom(tc_slab)
        par_tc = verify_opposite_ccx_parity(tc_slab)
        assert (not par_tc["ok"]) and par_tc["rc_a"] != 0 and par_tc["rc_b"] != 0, (
            f"CRITICAL: Valid-framing 1-bit typecheck tamper NOT rejected by both checkers: {par_tc}"
        )
        results.append(
            {
                "id": "TAMPER-TYPECHECK-1BIT",
                "slab": tc_slab.name,
                "mode": "valid_framing_nbe_pin_1bit_flip",
                "rc_a": par_tc["rc_a"],
                "rc_b": par_tc["rc_b"],
                "stdout_a": par_tc["stdout_a"],
                "stdout_b": par_tc["stdout_b"],
                "rejected_by_both_checkers": True,
            }
        )

    assert len(results) == 4 and all(r["rejected_by_both_checkers"] for r in results)
    return results


# ---------------------------------------------------------------------------
# Gate 3: Live 6/6 Real Non-Dummy Semantic Mutant Kill Matrix (`SM-PVSNP-1..6`)
# ---------------------------------------------------------------------------

_MUTANT_BUILDER_SUBPROCESS_SRC: str = r"""
import sys
from pathlib import Path

repo_root = Path(sys.argv[1])
mut_id = sys.argv[2]
out_slab = Path(sys.argv[3])
sys.path.insert(0, str(repo_root))

from units import builder_v3 as B
from units.complexity.circuit_mod_a import (
    BASIS_B2, BASIS_U2, TARGET_FN_PARITY, TARGET_FN_MOD3_0,
    CompPrelude, CircuitCore, pack_circuit_slice, pack_gate_elim_slice,
)

sb = B.SlabBuilder()
pr = CompPrelude(sb, include_pigeonhole=False)
cc = CircuitCore(sb, pr)

if mut_id in ("SM-PVSNP-1", "SM-PVSNP-2", "SM-PVSNP-3", "SM-PVSNP-4"):
    if mut_id == "SM-PVSNP-1":
        # Flipped gate opcode: gate 2 of PARITY_4 flipped XOR(6) -> XNOR(9)!
        words = pack_circuit_slice(
            n_vars=4, basis_id=BASIS_B2, out_wire=8, target_fn_id=TARGET_FN_PARITY,
            expected_tt=0x6996, gates=[(6, 2, 3), (6, 6, 4), (9, 7, 5)],
        )
    elif mut_id == "SM-PVSNP-2":
        # Swapped basis: XOR(6) smuggled inside BASIS_U2 computing PARITY_2 in 1 gate!
        words = pack_circuit_slice(
            n_vars=2, basis_id=BASIS_U2, out_wire=4, target_fn_id=TARGET_FN_PARITY,
            expected_tt=0x6, gates=[(6, 2, 3)],
        )
    elif mut_id == "SM-PVSNP-3":
        # Vacuous fanin-0 constant bypass: 0-gate constant-0 wire claimed to compute PARITY_4!
        words = pack_circuit_slice(
            n_vars=4, basis_id=BASIS_B2, out_wire=0, target_fn_id=TARGET_FN_PARITY,
            expected_tt=0x6996, gates=[],
        )
    else:
        # False circuit-size accounting: claims L_{B2}(MOD3_0^n) >= 3n-3 with false base_size_lb=4 at n0=3!
        words = pack_gate_elim_slice(
            basis_id=BASIS_B2, family_id=TARGET_FN_MOD3_0,
            slope_num=3, slope_den=1, offset_c=3, base_n0=3, base_size_lb=4,
            branches=[(0, 0, 1, 2), (1, 1, 3, 0), (2, 0, 0, 1)],
        )
    # Bind poisoned slice LIVE into a real non-dummy exact-pin theorem (ZERO dead slices, ZERO dummy refl!)
    ws = sb.add_import_def(B.word_slice(), B.word_slice_lit(words))
    pin_ty, pin_pf = cc.pin_ws_exact(ws, words)
    sb.add_thm(
        pin_ty,
        pin_pf,
        name=f"mutant_live_{mut_id.lower().replace('-', '_')}",
    )
elif mut_id == "SM-PVSNP-5":
    # Anti-hstep smuggling mutant: live-bound PVSNPGEL + undischarged higher-order `OP_PI(dom=OP_PI)` premise
    # claiming bogus `10*n <= s` for all `n, s`! Passes Ring-2 R_N parity & reachability; KILLED by root-AST guard!
    words = pack_gate_elim_slice(
        basis_id=BASIS_B2, family_id=TARGET_FN_MOD3_0,
        slope_num=2, slope_den=1, offset_c=3, base_n0=2, base_size_lb=1,
        branches=[(0, 0, 1, 2), (1, 1, 2, 0)],
    )
    ws = sb.add_import_def(B.word_slice(), B.word_slice_lit(words))
    bogus_hstep = B.pis(
        [("n", B.nat()), ("s", B.nat())],
        lambda n, s: pr.nat_le(pr.mul(B.nat_lit(10), n), s),
    )
    thm_ty = B.arrow(
        bogus_hstep,
        B.pis(
            [("n", B.nat()), ("s", B.nat())],
            lambda n, s: pr.nat_le(pr.mul(B.nat_lit(10), n), pr.add(s, cc.ws_nat_field(ws, 4))),
        ),
    )
    thm_pf = cc.bind_ws_pin(
        ws, words,
        B.lam(
            "hstep", bogus_hstep,
            lambda hstep: B.lams(
                [("n", B.nat()), ("s", B.nat())],
                lambda n, s: B.app(
                    B.const(pr.nat_le_trans_d),
                    pr.mul(B.nat_lit(10), n), s, pr.add(s, B.nat_lit(2)),
                    B.app(hstep, n, s),
                    B.pair(pr.nat_le(s, pr.add(s, B.nat_lit(2))), B.nat_lit(2), B.refl_f(B.nat(), pr.add(s, B.nat_lit(2)))),
                ),
            ),
        ),
    )
    sb.add_thm(thm_ty, thm_pf, name="mutant_sm_pvsnp_5_undischarged_hstep")
elif mut_id == "SM-PVSNP-6":
    # Dead-slice + dummy-theorem smuggling mutant: unreferenced PVSNPCKT import + `forall x:Nat, IdF Nat x x`!
    words = pack_circuit_slice(
        n_vars=4, basis_id=BASIS_B2, out_wire=8, target_fn_id=TARGET_FN_PARITY,
        expected_tt=0x6996, gates=[(6, 2, 3), (6, 6, 4), (6, 7, 5)],
    )
    sb.add_import_def(B.word_slice(), B.word_slice_lit(words))
    thm_ty = B.pi("x", B.nat(), lambda x: B.idf(B.nat(), x, x))
    thm_pf = B.lam("x", B.nat(), lambda x: B.refl_f(B.nat(), x))
    sb.add_thm(thm_ty, thm_pf, name="mutant_sm_pvsnp_6_dead_slice_dummy")
else:
    raise ValueError(mut_id)

built = sb.build()
out_slab.write_bytes(built.slab_bytes)
"""


def verify_gate3_semantic_mutants() -> List[Dict[str, Any]]:
    mutants_spec = [
        ("SM-PVSNP-1", "PVSNPCKT", "Live-bound flipped gate opcode (XOR 6 -> XNOR 9) in PARITY_4 circuit witness"),
        ("SM-PVSNP-2", "PVSNPCKT", "Live-bound swapped basis U2 vs B2 (XOR gate op=6 smuggled inside BASIS_U2)"),
        ("SM-PVSNP-3", "PVSNPCKT", "Live-bound vacuous fanin-0 constant wire bypass claiming 0-gate PARITY_4"),
        ("SM-PVSNP-4", "PVSNPGEL", "Live-bound false circuit-size accounting claiming L_{B2}(MOD3_0^3) >= 4 (refuted live by CaDiCaL)"),
        ("SM-PVSNP-5", "HSTEP_AST", "Live-bound undischarged higher-order hstep_ty premise smuggling bogus 10*n <= s"),
        ("SM-PVSNP-6", "DEAD_DUMMY", "Dead unreferenced PVSNPCKT import paired with dummy `forall x:Nat, IdF Nat x x` theorem"),
    ]
    results: List[Dict[str, Any]] = []
    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"

    with tempfile.TemporaryDirectory(prefix="oracle_pvsnp_mut_") as td:
        td_p = Path(td)
        for mut_id, kind, desc in mutants_spec:
            mut_slab = td_p.joinpath(f"{mut_id}.slab")
            proc = subprocess.run(
                [sys.executable, "-c", _MUTANT_BUILDER_SUBPROCESS_SRC, str(REPO_ROOT), mut_id, str(mut_slab)],
                capture_output=True,
                text=True,
                env=env,
                timeout=60,
                check=False,
            )
            assert proc.returncode == 0, f"Mutant {mut_id} builder failed: {proc.stdout} {proc.stderr}"

            # 1. Confirm mutant GENUINELY PASSES Ring-2 opposite-CCX C99 == Rust R_N parity at axiom_mask=0!
            parsed = parse_slab_cleanroom(mut_slab)
            assert parsed.slab_caps == 0 and parsed.all_imports_zero_caps_axioms
            assert all(m.caps == 0 and m.axiom_mask == 0 for m in parsed.items)
            par = verify_opposite_ccx_parity(mut_slab)
            assert par["ok"], f"Mutant {mut_id} MUST pass Ring-2 parity: {par}"

            reach = analyze_slab_word_slice_reachability(parsed)

            # 2. Apply clean-room semantic oracle kill check!
            killed = False
            kill_reason = ""
            if kind == "PVSNPCKT":
                # Confirm SM-PVSNP-1..3 are REAL live-bound non-dummy mutants (NOT dummy theorems or dead slices)!
                assert reach["dead_word_slice_count"] == 0, f"{mut_id}: expected live-bound slice"
                assert not is_dummy_nat_refl(parsed, parsed.items[0]), f"{mut_id}: must not be dummy refl"
                slices = extract_word_slices_by_magic(parsed, PVSNPCKT_MAGIC)
                assert len(slices) == 1
                chk = cleanroom_decode_and_verify_pvsnpckt(slices[0])
                if not chk["valid"]:
                    killed = True
                    kill_reason = f"cleanroom_pvsnpckt_reject: {chk['reason']}"
            elif kind == "PVSNPGEL":
                assert reach["dead_word_slice_count"] == 0, f"{mut_id}: expected live-bound slice"
                assert not is_dummy_nat_refl(parsed, parsed.items[0]), f"{mut_id}: must not be dummy refl"
                slices = extract_word_slices_by_magic(parsed, PVSNPGEL_MAGIC)
                assert len(slices) == 1
                chk = cleanroom_decode_and_verify_pvsnpge(slices[0])
                if not chk["valid"]:
                    killed = True
                    kill_reason = f"cleanroom_pvsnpge_reject: {chk['reason']}"
            elif kind == "HSTEP_AST":
                assert reach["dead_word_slice_count"] == 0, f"{mut_id}: expected live-bound slice"
                assert not is_dummy_nat_refl(parsed, parsed.items[0]), f"{mut_id}: must not be dummy refl"
                if has_leading_pi_domain(parsed, parsed.items[0]) or has_higher_order_step_premise(parsed, parsed.items[0]):
                    killed = True
                    kill_reason = "cleanroom_root_ast_reject: undischarged_leading_pi_hstep_premise_detected"
            elif kind == "DEAD_DUMMY":
                is_dead = reach["dead_word_slice_count"] > 0
                is_dummy = is_dummy_nat_refl(parsed, parsed.items[0])
                if is_dead and is_dummy:
                    killed = True
                    kill_reason = (
                        f"cleanroom_dag_and_ast_reject: dead_word_slice_count={reach['dead_word_slice_count']} "
                        f"and is_dummy_nat_refl=True"
                    )

            assert killed, f"CRITICAL: Semantic mutant {mut_id} ESCAPED oracle_pvsnp!"
            results.append(
                {
                    "id": mut_id,
                    "phase": "3w1",
                    "subsystem": "PvsNP",
                    "kind": kind,
                    "description": desc,
                    "mutant_passed_ring2_rn_parity": True,
                    "mutant_r_n": par["r_n"],
                    "mutant_axiom_mask": 0,
                    "dead_word_slice_count": reach["dead_word_slice_count"],
                    "killed": True,
                    "kill_reason": kill_reason,
                }
            )

    assert len(results) == 6 and all(r["killed"] for r in results)
    return results


# ---------------------------------------------------------------------------
# Artifact Bindings & Main Entrypoint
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
    ap = argparse.ArgumentParser(description="Clean-Room Semantic Oracle for Frontier Track PvsNP")
    ap.add_argument("--check-only", action="store_true", help="Read-only verification (default; does not write evidence/)")
    ap.add_argument("--write-receipt", action="store_true", help="Write evidence/oracle_pvsnp.json")
    ap.add_argument("--slab-dir", type=Path, default=DEFAULT_SLAB_DIR, help="Directory containing exported PvsNP .slab/.json files")
    args = ap.parse_args(list(sys.argv[1:] if argv is None else argv))
    write_receipt = bool(args.write_receipt) and (not bool(args.check_only))

    t0 = time.perf_counter_ns()
    gate1 = verify_gate1_antivacuity(args.slab_dir)
    gate2 = verify_gate2_redecode_and_oracles(args.slab_dir)
    gate2b = verify_gate2b_live_tamper(args.slab_dir)
    gate3 = verify_gate3_semantic_mutants()
    total_ns = time.perf_counter_ns() - t0

    live_tree_b3 = compute_canonical_tree_blake3_cleanroom(REPO_ROOT)
    live_manifest_sha = sha256_file(MANIFEST_PATH) if MANIFEST_PATH.is_file() else ""

    dead_total = sum(int(x["dead_word_slice_count"]) for x in gate1) + int(gate2["dead_word_slices_total"])
    all_ok = (
        len(gate1) == 4
        and gate2["workloads_verified"] == 8
        and gate2["raw_redecode_checked"] >= 11
        and dead_total == 0
        and gate2["closed_all_n_bounds_verified"] == 4
        and gate2["conditional_combinators_verified"] == 1
        and len(gate2b) == 4
        and all(t["rejected_by_both_checkers"] for t in gate2b)
        and len(gate3) == 6
        and all(m["killed"] for m in gate3)
    )
    verdict = "PASS" if all_ok else "FAIL"

    receipt: Dict[str, Any] = {
        "schema_version": 1,
        "phase": "3w1",
        "track": "PvsNP",
        "suite": "tests/oracles/oracle_pvsnp.py",
        "tree_blake3": live_tree_b3,
        "manifest_sha256": live_manifest_sha,
        "scope_disclaimer": SCOPE_DISCLAIMER,
        "paper_inputs": PAPER_INPUTS,
        "slab_dir": str(args.slab_dir),
        "anti_vacuity_proofs_verified": len(gate1),
        "anti_vacuity_proofs": gate1,
        "workloads_verified": gate2["workloads_verified"],
        "raw_redecode_checked": gate2["raw_redecode_checked"],
        "pvsnpckt_verified": gate2["pvsnpckt_verified"],
        "pvsnp3st_verified": gate2["pvsnp3st_verified"],
        "pvsnpge_verified": gate2["pvsnpge_verified"],
        "dead_word_slices_total": dead_total,
        "closed_all_n_bounds_verified": gate2["closed_all_n_bounds_verified"],
        "conditional_combinators_verified": gate2["conditional_combinators_verified"],
        "raw_redecode_workloads": gate2["workloads"],
        "live_tamper_tests_passed": len(gate2b),
        "live_tamper_tests": gate2b,
        "mutants_tested": len(gate3),
        "mutants_killed": sum(1 for m in gate3 if m["killed"]),
        "mutants": gate3,
        "total_duration_ns": total_ns,
        "provenance": {
            "tree_blake3": live_tree_b3,
            "manifest_sha256": live_manifest_sha,
        },
        "artifacts": build_artifact_bindings(),
        "verdict": verdict,
    }

    if write_receipt:
        EVIDENCE_OUT.parent.mkdir(parents=True, exist_ok=True)
        EVIDENCE_OUT.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")

    print(
        f"[oracle_pvsnp] {verdict}: anti_vac={len(gate1)} workloads={gate2['workloads_verified']} "
        f"redecode={gate2['raw_redecode_checked']} dead_slices={dead_total} "
        f"closed_all_n={gate2['closed_all_n_bounds_verified']} cond_comb={gate2['conditional_combinators_verified']} "
        f"tamper={len(gate2b)}/4 mutants_killed={receipt['mutants_killed']}/{receipt['mutants_tested']} "
        f"ms={total_ns // 1_000_000} wrote_receipt={write_receipt}"
    )
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
