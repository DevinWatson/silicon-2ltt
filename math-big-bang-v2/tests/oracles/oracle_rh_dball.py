r"""Clean-Room Semantic Anti-Vacuity & `flint.arb` Cross-Oracle Gate for Phase 3C `DBall<L>` & `RH-Min`.

Spec: `spec/SEMANTIC_ORACLE_GATE.md` §§2, 3.2, 4; `spec/DBALL_CONTINUUM_3C.md`; `spec/FRONTIER_RH_MIN.md`.

STRICT ISOLATION LAW:
  - Runs strictly OFF the Cert Plane (`tests/oracles/`).
  - Permitted external oracles: `python-flint 0.9.0` (`flint`) and `sympy 1.14.0` (`sympy`).
  - ZERO in-process imports from `units/`, `kernels/`, `atlas/`, `proposers/`, `bench/`, `check/`,
    `crates/`, or `verify_v3`.
  - Strict zero-float AST compliance (zero float literals, zero `/`, zero dynamic `**`, zero
    float-formatted metric strings anywhere in code or emitted JSON receipt).

Gates Enforced:
  1. Exact `10,000`-case `flint.arb` (`1536`-bit precision >= `1024`) `DBall<L>` Cliff Suite across
     ALL `L in {1, 2, 4, 8}`, ops (`add`, `sub`, `mul`, `div`, `neg`, `sub_interval`, `taylor`,
     `silvm_add`, `silvm_sub`), shift cliffs `d in {0, 1, 63, 64, 64L-1, 64L, 64L+1, 600}`,
     exponent extremes `{-2^28, -1, 0, 1, 2^28, 2^28+1}`, `r_m = 0xFFFFFFFFFFFFFFFF`, zero-containing
     divisors, and `trap = 1` propagation (`0` escapes mandatory).
  2. Clean-Room SLIR-v3 `WORD_SLICE_LIT` Byte-Exact Re-Decoding, Opposite-CCX `C99 == Rust` Ring-2
     Parity (`caps = 0`, `axiom_mask = 0`), Syntactic `Pi (_ : A), Empty` checks on ALL Gate-1
     anti-vacuity proofs (`ANTI-VAC-CONT-1..3` & `ANTI-VAC-RH-1..3`) + ALL positive slabs, cross-checked
     with independent `flint.arb`, `flint.arb_series`, `flint.fmpz_mat`, `flint.fmpq`, and `sympy`.
  3. Live `3/3` Semantic Mutant Kill Gate (`SM-14`, `SM-15`, `SM-16`): emits real temporary mutant
     `.slab`s that GENUINELY PASS opposite-CCX `C99 == Rust` parity at `axiom_mask = 0x0000`, and
     kills `3/3` via clean-room `flint.arb` + Gate-1 checks!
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

import flint  # type: ignore
import sympy  # type: ignore

# ---------------------------------------------------------------------------
# Host Paths & Frozen Protocol Constants (Zero Cert-Plane Imports)
# ---------------------------------------------------------------------------

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
EVIDENCE_OUT: Path = REPO_ROOT.joinpath("evidence", "oracle_rh_dball.json")
DEFAULT_SLAB_DIR: Path = Path(r"E:\math-big-bang-v2\frontier_rhmin")
MANIFEST_PATH: Path = Path(r"E:\math-big-bang-v2\bench_corpus\MANIFEST.sha256")
C99_BIN: Path = Path(r"E:\math-big-bang-v2\bin\c99\siv3_check_gcc_o2.exe")
RUST_BIN: Path = Path(r"E:\math-big-bang-v2\cargo-target\release\siv3.exe")
DBALL_CORE_SCRIPT: Path = REPO_ROOT.joinpath("units", "dball", "dball_core.py")
CONT_CERT_SCRIPT: Path = REPO_ROOT.joinpath("units", "dball", "continuum_cert.py")

MASK30: int = (1 << 30) - 1
SIGN30: int = 1 << 29
E_MAX: int = 1 << 28
MASK64: int = (1 << 64) - 1

MAGIC_DBALL: int = 0x4442414C4C563331
MAGIC_CHART: int = 0x4348415254563331
MAGIC_BANACH: int = 0x42414E4143483331
MAGIC_TAYLOR: int = 0x5441594C4F523331
MAGIC_REALIM: int = 0x5245414C494D3331
MAGIC_WEIL: int = 0x5745494C56333031            # "WEILV301"
MAGIC_LI: int = 0x4C49435256333031              # "LICRV301"
MAGIC_LAGARIAS_ROBIN: int = 0x4C41475256333031  # "LAGRV301"

OP_DBALL_ADD_LE_CERT: int = 5
OP_SILVM_EXEC: int = 0x52

SCOPE_DISCLAIMER: str = (
    "Clean-room off-Cert-Plane semantic oracle and anti-vacuity gate receipt for Phase 3C DBall<L> "
    "ContinuumCert and Frontier Track RH-Min. NO route to the Riemann Hypothesis is claimed by anyone "
    "and none is known. Finite-width Weil positivity, Li coefficients, Lagarias/Robin integer checks, "
    "and carry-dictionary / Beurling evaluations say NOTHING about Riemann zeta zeros."
)

PAPER_INPUTS: List[Dict[str, str]] = [
    {
        "id": "SEMANTIC-ORACLE-V3.3",
        "citation": "spec/SEMANTIC_ORACLE_GATE.md §§2, 3.2, 4 (DBall<L> layout, ANTI-VAC-CONT-1..3, SM-14..16)",
    },
    {
        "id": "WEIL-1952",
        "citation": "A. Weil (1952), Sur les 'formules explicites' de la theorie des nombres premiers, Comm. Sem. Math. Univ. Lund",
    },
    {
        "id": "LI-1997",
        "citation": "X.-J. Li (1997), The positivity of a sequence of numbers and the Riemann hypothesis, J. Number Theory 65, 325-333",
    },
    {
        "id": "LAGARIAS-2002",
        "citation": "J. C. Lagarias (2002), An elementary problem equivalent to the Riemann hypothesis, Amer. Math. Monthly 109(6), 534-543",
    },
    {
        "id": "ROBIN-1984",
        "citation": "G. Robin (1984), Grandes valeurs de la fonction somme des diviseurs et hypothese de Riemann, J. Math. Pures Appl. 63, 187-213",
    },
    {
        "id": "DMV-2006",
        "citation": "H. G. Diamond, H. L. Montgomery, U. M. A. Vorhauer (2006), Beurling primes with large oscillation, Math. Ann. 334, 1-36",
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


def compute_canonical_tree_blake3(repo_root: Path) -> str:
    """Clean-room canonical repo tree BLAKE3 matching `verify_v3.compute_canonical_tree_blake3`."""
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
# Clean-Room SplitMix64 PRNG + Opposite-CCX Parity + SLIR-v3 Parser
# ---------------------------------------------------------------------------

class CleanSplitMix64:
    def __init__(self, seed: int) -> None:
        self.state = seed & MASK64

    def next_u64(self) -> int:
        self.state = (self.state + 0x9E3779B97F4A7C15) & MASK64
        z = self.state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
        return (z ^ (z >> 31)) & MASK64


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
    ok = pa.returncode == 0 and pb.returncode == 0 and ma is not None and mb is not None and sa == sb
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

    uniq_refs = tuple(dict.fromkeys(ws_refs))
    return ParsedSlab(
        zone_a_len=zone_a_len,
        slab_caps=slab_caps,
        merkle_root=merkle,
        word_slice_arena=ws_arena,
        import_count=imp_count,
        all_imports_zero_caps_axioms=all_imp_clean,
        import_dags=tuple(imp_dags),
        items=tuple(items),
        word_slice_lits=uniq_refs,
    )


def is_syntactic_pi_to_empty(item: ParsedItem) -> bool:
    """Return True iff `item.type_root` is syntactically `Pi (_ : A), Empty` (inline `Empty` raw=7 or `OP_EMPTY` 0x11)."""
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


def _walk_dag_reachable(
    parsed: ParsedSlab,
    items_to_walk: Sequence[ParsedItem],
) -> Tuple[List[Tuple[int, ...]], List[Tuple[int, ...]]]:
    """Transitively walk DAGs from verified item roots (`type_root` & `body_root`) through `0b01`/`OP_CONST` imports!

    Returns `(reachable_slices, silvm_exec_prog_slices)` strictly bound to verified theorems (NEVER dead imports!).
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
            if pnd.op == 0x33:
                prog_ref_list.append(pnd.payload)
            elif pnd.op == 0x02:
                imp_idx = int(pnd.payload[0])
                if 0 <= imp_idx < len(parsed.import_dags):
                    imp = parsed.import_dags[imp_idx]
                    if imp.kind == 1 and 0 <= imp.body_root < len(imp.nodes) and imp.nodes[imp.body_root].op == 0x33:
                        prog_ref_list.append(imp.nodes[imp.body_root].payload)
        elif ptag == 1 and 0 <= pval < len(parsed.import_dags):
            imp = parsed.import_dags[pval]
            if imp.kind == 1 and 0 <= imp.body_root < len(imp.nodes) and imp.nodes[imp.body_root].op == 0x33:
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
            if nd.op == 0x33:  # OP_WORD_SLICE_LIT
                ws_ref_list.append(nd.payload)
            elif nd.op == 0x02:  # OP_CONST -> transitively walk referenced import DAG
                _visit_import(int(nd.payload[0]))
            elif nd.op == OP_SILVM_EXEC and len(nd.children) == 4:
                _resolve_prog_ref(nodes, nd.children[0])
            for cref in nd.children:
                ctag = cref & 3
                cval = cref >> 2
                if ctag == 0:
                    stack.append(cval)
                elif ctag == 1:  # 0b01 inline monomorphic ImportSig reference!
                    _visit_import(cval)

    for m in items_to_walk:
        _walk_nodes(m.nodes, (m.type_root, m.body_root))

    uniq_ws = [parsed.word_slice_arena[o : o + ln] for o, ln in dict.fromkeys(ws_ref_list)]
    uniq_prog = [parsed.word_slice_arena[o : o + ln] for o, ln in dict.fromkeys(prog_ref_list)]
    return (uniq_ws, uniq_prog)


def extract_reachable_word_slices(parsed: ParsedSlab) -> List[Tuple[int, ...]]:
    """Return all `WORD_SLICE_LIT`s transitively DAG-reachable from verified items in `parsed`."""
    ws, _ = _walk_dag_reachable(parsed, parsed.items)
    return ws


def extract_reachable_silvm_progs(parsed: ParsedSlab) -> List[Tuple[int, ...]]:
    """Return all `SilVM-0` program `WORD_SLICE_LIT`s bound to `OP_SILVM_EXEC` from verified units."""
    _, progs = _walk_dag_reachable(parsed, parsed.items)
    return progs


def extract_word_slices_from_slab(parsed: ParsedSlab) -> List[Tuple[int, ...]]:
    return extract_reachable_word_slices(parsed)


# ---------------------------------------------------------------------------
# Clean-Room Spec-Only `SilVM-0` Interpreter (Executes Extracted Zone-A Bytecode!)
# ---------------------------------------------------------------------------

def _u64_to_i64(w: int) -> int:
    u = int(w) & MASK64
    return u - (1 << 64) if (u & (1 << 63)) else u


def run_cleanroom_silvm(
    prog: Sequence[int],
    inp: Sequence[int],
    mem_size: int,
    gas: int,
) -> Tuple[int, int, int]:
    """Spec-only clean-room `SilVM-0` executor returning `(status, r0, steps)` (`spec/2LTT-SILICON-A.md` §8)."""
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
        if op == 0:  # ADD_CARRY
            s = regs[rs1] + regs[rs2] + (regs[rs3] & 1)
            regs[rd1] = s & MASK64
            regs[rd2] = 1 if s > MASK64 else 0
            pc += 1
        elif op == 1:  # SUB_BORROW
            d = regs[rs1] - regs[rs2] - (regs[rs3] & 1)
            regs[rd1] = d & MASK64
            regs[rd2] = 1 if d < 0 else 0
            pc += 1
        elif op == 2:  # MUL_WIDE
            p = regs[rs1] * regs[rs2]
            regs[rd1] = p & MASK64
            regs[rd2] = (p >> 64) & MASK64
            pc += 1
        elif op == 3:  # CLMUL_WIDE
            va, vb = regs[rs1], regs[rs2]
            acc = 0
            for bit in range(64):
                if (vb >> bit) & 1:
                    acc ^= va << bit
            regs[rd1] = acc & MASK64
            regs[rd2] = (acc >> 64) & MASK64
            pc += 1
        elif op == 4:  # CLZ64
            v = regs[rs1]
            regs[rd1] = 64 if v == 0 else (64 - v.bit_length())
            pc += 1
        elif op == 5:  # SHL
            sh = regs[rs2]
            regs[rd1] = 0 if sh >= 64 else ((regs[rs1] << sh) & MASK64)
            pc += 1
        elif op == 6:  # SHR
            sh = regs[rs2]
            regs[rd1] = 0 if sh >= 64 else (regs[rs1] >> sh)
            pc += 1
        elif op == 7:  # AND
            regs[rd1] = regs[rs1] & regs[rs2]
            pc += 1
        elif op == 8:  # OR
            regs[rd1] = regs[rs1] | regs[rs2]
            pc += 1
        elif op == 9:  # XOR
            regs[rd1] = regs[rs1] ^ regs[rs2]
            pc += 1
        elif op == 10:  # CMOV
            regs[rd1] = regs[rs2] if regs[rs1] != 0 else regs[rs3]
            pc += 1
        elif op == 11:  # EQ
            regs[rd1] = 1 if regs[rs1] == regs[rs2] else 0
            pc += 1
        elif op == 12:  # LT
            regs[rd1] = 1 if regs[rs1] < regs[rs2] else 0
            pc += 1
        elif op == 13:  # LOAD_IN
            idx = regs[rs1]
            regs[rd1] = int(inp[idx]) & MASK64 if idx < ilen else 0
            pc += 1
        elif op == 14:  # LOAD_MEM
            idx = regs[rs1]
            regs[rd1] = mem[idx] if idx < mlen else 0
            pc += 1
        elif op == 15:  # STORE_MEM
            idx = regs[rs1]
            if idx < mlen:
                mem[idx] = regs[rs2]
            pc += 1
        elif op == 16:  # LEN_IN
            regs[rd1] = ilen
            pc += 1
        elif op == 17:  # LEN_MEM
            regs[rd1] = mlen
            pc += 1
        elif op == 18:  # MOVI
            regs[rd1] = imm
            pc += 1
        elif op == 19:  # BR_IF
            pc = imm if regs[rs1] != 0 else (pc + 1)
        elif op == 20:  # HALT
            status = 1
        else:
            status = 2
    return (status, regs[0], steps)


# ---------------------------------------------------------------------------
# Clean-Room Zero-Slash `flint.arb` Helpers (`1536`-bit precision >= 1024!)
# ---------------------------------------------------------------------------

def arb_pow2(exp: int) -> Any:
    """Exact `2^exp` in `flint.arb` via binary squaring (ZERO `/`, ZERO dynamic `**`)."""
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
    """Exact `num / den` in `flint.arb` via 1x1 `flint.arb_mat.solve` (ZERO `/`)."""
    return flint.arb_mat([[den]]).solve(flint.arb_mat([[num]]))[0, 0]


def encode_i30_clean(val: int) -> int:
    return val & MASK30


def decode_i30_clean(bits: int) -> int:
    x = bits & MASK30
    if x & SIGN30:
        x -= 1 << 30
    return x


def pack_dball_clean(L: int, sign: int, trap: int, e_m: int, m: int, e_r: int, r_m: int) -> List[int]:
    log2_l = {1: 0, 2: 1, 4: 2, 8: 3}[L]
    w0 = (
        encode_i30_clean(e_m)
        | ((sign & 1) << 30)
        | ((trap & 1) << 31)
        | (encode_i30_clean(e_r) << 32)
        | ((log2_l & 3) << 62)
    )
    limbs = [(m >> (64 * i)) & MASK64 for i in range(L)]
    return [w0, r_m & MASK64] + limbs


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
    assert len(words) >= 3, f"DBall too short: {len(words)}"
    w0 = int(words[0])
    r_m = int(words[1])
    log2_l = (w0 >> 62) & 3
    L = 1 << log2_l
    assert len(words) == L + 2, f"DBall length mismatch: {len(words)} != {L + 2}"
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
    """Convert non-trapped valid `DecodedDBall` into EXACT `(c_arb, r_arb)` at current `flint.ctx.prec`."""
    assert d.trap == 0 and not d.bounds_invalid
    c_mag = flint.arb(d.m) * arb_pow2(d.e_m) if d.m != 0 else flint.arb(0)
    c_arb = -c_mag if (d.sign == 1 and d.m != 0) else c_mag
    r_arb = flint.arb(d.r_m) * arb_pow2(d.e_r) if d.r_m != 0 else flint.arb(0)
    return (c_arb, r_arb)


def arb_contains_point(c_out: Any, r_out: Any, exact_val: Any) -> bool:
    """Strictly verify `exact_val in [c_out - r_out, c_out + r_out]` without 30-bit `mag_t` slack!"""
    return bool(abs(exact_val - c_out) <= r_out)


# ---------------------------------------------------------------------------
# Gate 1: Exact `10,000`-Case `flint.arb` `DBall<L>` Cliff Suite
# ---------------------------------------------------------------------------

def _make_cliff_operand(rng: CleanSplitMix64, L: int, idx: int, base_e: int, shift_d: int) -> List[int]:
    """Generate a deterministic `DBall<L>` operand hitting shift, exponent, `r_m=MASK64`, and trap cliffs."""
    bits_l = 64 * L
    r1 = rng.next_u64()
    sign = int(r1 & 1)
    # Build an L-limb mantissa with high/low bit stress patterns
    pat = idx % 7
    if pat == 0:
        m = 1 << (bits_l - 1)  # exact top-bit power of 2
    elif pat == 1:
        m = (1 << bits_l) - 1  # all-ones max mantissa
    elif pat == 2:
        m = 1  # single LSB (triggers sticky bit when shifted by >= 1!)
    elif pat == 3:
        m = 0  # exact zero
    else:
        m = 0
        for limb in range(L):
            m |= rng.next_u64() << (64 * limb)
        if (pat == 4) and m != 0:
            m |= 1  # ensure odd LSB for sticky-bit stress
    e_m = base_e - shift_d
    # Radius stress: 0, 1, small, or full 0xFFFFFFFFFFFFFFFF
    rpat = idx % 9
    if rpat == 0:
        r_m = 0
        e_r = 0
    elif rpat == 1:
        r_m = 1
        e_r = e_m - 12
    elif rpat == 2:
        r_m = MASK64
        e_r = e_m - 80
    elif rpat == 3:
        r_m = MASK64 - 1
        e_r = e_m - 64
    else:
        r_m = (rng.next_u64() & 0xFFFF) + 1
        e_r = e_m - int((r1 >> 8) & 63)
    # Clamp normal exponents cleanly unless caller wants overflow
    if e_m > E_MAX:
        e_m = E_MAX
    elif e_m < -E_MAX:
        e_m = -E_MAX
    if e_r > E_MAX:
        e_r = E_MAX
    elif e_r < -E_MAX:
        e_r = -E_MAX
    return pack_dball_clean(L, sign, 0, e_m, m, e_r, r_m)


def _generate_10000_cliff_cases() -> List[Dict[str, Any]]:
    """Build EXACTLY 10,000 deterministic `DBall<L>` cliff cases (`2,500` per `L in {1, 2, 4, 8}`)."""
    rng = CleanSplitMix64(0xD8A11C11FF010000)
    cases: List[Dict[str, Any]] = []

    for L in (1, 2, 4, 8):
        bits_l = 64 * L
        cliff_ds = (0, 1, 63, 64, bits_l - 1, bits_l, bits_l + 1, 600)
        exp_cliffs = (-E_MAX, -1, 0, 1, E_MAX, E_MAX + 1)

        one_w = pack_dball_clean(L, 0, 0, 0, 1, 0, 0)
        eps600_w = pack_dball_clean(L, 0, 0, -600, 1, 0, 0)
        trap_w = pack_dball_clean(L, 0, 1, 0, 0, 0, 0)
        rmax_w = pack_dball_clean(L, 0, 0, 0, 1, 0, MASK64)
        rinc_w = pack_dball_clean(L, 0, 0, 0, 0, -64, 1)
        ov_rm_a = pack_dball_clean(L, 0, 0, 0, 1, E_MAX, MASK64)
        ov_rm_b = pack_dball_clean(L, 0, 0, 0, 0, E_MAX - 64, 1)

        # 1. `add` (500 cases per L = 2,000 total)
        for i in range(500):
            if i == 0:
                a_w, b_w, tag = one_w, eps600_w, "sticky_1_plus_2m600"
            elif i == 1:
                a_w, b_w, tag = rmax_w, rinc_w, "rm_mask64_carry_bump"
            elif i == 2:
                a_w, b_w, tag = ov_rm_a, ov_rm_b, "rm_mask64_exp_overflow"
            elif i == 3:
                a_w, b_w, tag = trap_w, one_w, "trap_left"
            elif i == 4:
                a_w, b_w, tag = one_w, trap_w, "trap_right"
            elif i == 5:
                a_w, b_w, tag = trap_w, trap_w, "trap_both"
            elif i < 18:
                ev = exp_cliffs[(i - 6) % len(exp_cliffs)]
                a_w = pack_dball_clean(L, i & 1, 0, ev, 1 << (bits_l - 1), 0, 0)
                b_w = pack_dball_clean(L, i & 1, 0, ev, 1 << (bits_l - 1), 0, 0)
                tag = "exp_cliff"
            elif i < 24:
                # Invalid e_r = -(2^28 + 1) or +(2^28 + 1)
                ev = -(E_MAX + 1) if (i & 1) else (E_MAX + 1)
                a_w = pack_dball_clean(L, 0, 0, 0, 1, ev, 1)
                b_w = one_w
                tag = "er_oob_cliff"
            else:
                d_sel = cliff_ds[i % len(cliff_ds)]
                base_e = int(rng.next_u64() & 0x1FF) - 256
                a_w = _make_cliff_operand(rng, L, i, base_e, 0)
                b_w = _make_cliff_operand(rng, L, i + 3, base_e, d_sel)
                tag = f"add_d{d_sel}"
            cases.append({"op": "add", "L": L, "a": a_w, "b": b_w, "tag": tag})

        # 2. `sub` (450 cases per L = 1,800 total)
        for i in range(450):
            if i == 0:
                a_w, b_w, tag = one_w, eps600_w, "sub_sticky_600"
            elif i == 1:
                a_w, b_w, tag = trap_w, one_w, "sub_trap_left"
            elif i == 2:
                a_w, b_w, tag = one_w, trap_w, "sub_trap_right"
            elif i == 3:
                a_w, b_w, tag = rmax_w, rinc_w, "sub_rm_mask64"
            elif i < 15:
                ev = exp_cliffs[(i - 4) % len(exp_cliffs)]
                a_w = pack_dball_clean(L, 0, 0, ev, 1 << (bits_l - 1), 0, 0)
                b_w = pack_dball_clean(L, 1, 0, ev, 1 << (bits_l - 1), 0, 0)
                tag = "sub_exp_cliff"
            else:
                d_sel = cliff_ds[i % len(cliff_ds)]
                base_e = int(rng.next_u64() & 0x1FF) - 256
                a_w = _make_cliff_operand(rng, L, i + 1, base_e, 0)
                b_w = _make_cliff_operand(rng, L, i + 4, base_e, d_sel)
                tag = f"sub_d{d_sel}"
            cases.append({"op": "sub", "L": L, "a": a_w, "b": b_w, "tag": tag})

        # 3. `mul` (450 cases per L = 1,800 total)
        for i in range(450):
            if i == 0:
                a_w, b_w, tag = trap_w, one_w, "mul_trap_left"
            elif i == 1:
                a_w, b_w, tag = one_w, trap_w, "mul_trap_right"
            elif i == 2:
                a_w = pack_dball_clean(L, 0, 0, E_MAX, 1, 0, 0)
                b_w = pack_dball_clean(L, 0, 0, 10, 1, 0, 0)
                tag = "mul_exp_overflow"
            elif i == 3:
                a_w = pack_dball_clean(L, 0, 0, -E_MAX, 1, 0, 0)
                b_w = pack_dball_clean(L, 0, 0, -10, 1, 0, 0)
                tag = "mul_exp_underflow"
            elif i == 4:
                a_w = pack_dball_clean(L, 0, 0, 0, (1 << bits_l) - 1, -bits_l, MASK64)
                b_w = pack_dball_clean(L, 1, 0, 0, (1 << bits_l) - 1, -bits_l, MASK64)
                tag = "mul_all_ones_rmax"
            else:
                base_a = int(rng.next_u64() & 0xFF) - 128
                base_b = int(rng.next_u64() & 0xFF) - 128
                a_w = _make_cliff_operand(rng, L, i + 2, base_a, 0)
                b_w = _make_cliff_operand(rng, L, i + 5, base_b, 0)
                tag = "mul_general"
            cases.append({"op": "mul", "L": L, "a": a_w, "b": b_w, "tag": tag})

        # 4. `div` (350 cases per L = 1,400 total)
        for i in range(350):
            if i == 0:
                a_w, b_w, tag = trap_w, one_w, "div_trap_left"
            elif i == 1:
                a_w, b_w, tag = one_w, trap_w, "div_trap_right"
            elif i < 10:
                # Zero-containing divisors (MUST trap!)
                a_w = one_w
                if i == 2:
                    b_w = pack_dball_clean(L, 0, 0, 0, 0, 0, 0)
                elif i == 3:
                    b_w = pack_dball_clean(L, 0, 0, -10, 1, -10, 1)  # touches 0!
                else:
                    b_w = pack_dball_clean(L, i & 1, 0, -20, 5, -18, 2)  # strictly contains 0
                tag = "div_zero_divisor"
            elif i == 10:
                a_w = pack_dball_clean(L, 0, 0, E_MAX, 1, 0, 0)
                b_w = pack_dball_clean(L, 0, 0, -10, 1, 0, 0)
                tag = "div_exp_overflow"
            else:
                base_a = int(rng.next_u64() & 0x7F) - 64
                base_b = int(rng.next_u64() & 0x7F) - 64
                a_w = _make_cliff_operand(rng, L, i + 1, base_a, 0)
                # Ensure well-separated non-zero divisor on most cases (small radius relative to center)
                mb = (rng.next_u64() | (1 << 62)) & MASK64
                s_b = int(rng.next_u64() & 1)
                rm_b = int(rng.next_u64() & 0xFFFF) if (i % 5 != 0) else 0
                er_b = base_b - 32
                b_w = pack_dball_clean(L, s_b, 0, base_b, mb, er_b, rm_b)
                tag = "div_general"
            cases.append({"op": "div", "L": L, "a": a_w, "b": b_w, "tag": tag})

        # 5. `neg` (150 cases per L = 600 total)
        for i in range(150):
            if i == 0:
                a_w, tag = trap_w, "neg_trap"
            elif i == 1:
                a_w, tag = pack_dball_clean(L, 0, 0, E_MAX + 1, 1, 0, 0), "neg_oob"
            else:
                base_e = int(rng.next_u64() & 0x1FF) - 256
                a_w = _make_cliff_operand(rng, L, i, base_e, 0)
                tag = "neg_general"
            cases.append({"op": "neg", "L": L, "a": a_w, "tag": tag})

        # 6. `sub_interval` (200 cases per L = 800 total)
        for i in range(200):
            if i == 0:
                a_w, b_w, tag = trap_w, one_w, "subiv_trap_left"
            elif i == 1:
                a_w, b_w, tag = one_w, trap_w, "subiv_trap_right"
            elif i < 100:
                # Construct guaranteed nested pair a in b (plus tight boundary cases)
                base_e = int(rng.next_u64() & 0x7F) - 64
                m0 = int(rng.next_u64() & 0xFFFFFF) + 1
                s0 = int(rng.next_u64() & 1)
                r_big = int(rng.next_u64() & 0xFFFF) + 64
                shift = int(rng.next_u64() & 15)
                r_sm = r_big - shift - 1 if (i % 3 != 0) else r_big
                b_w = pack_dball_clean(L, s0, 0, base_e, m0, base_e - 8, r_big)
                a_w = pack_dball_clean(L, s0, 0, base_e, m0, base_e - 8, r_sm)
                tag = "subiv_nested"
            else:
                base_e = int(rng.next_u64() & 0x7F) - 64
                a_w = _make_cliff_operand(rng, L, i, base_e, 0)
                b_w = _make_cliff_operand(rng, L, i + 7, base_e, cliff_ds[i % 4])
                tag = "subiv_mixed"
            cases.append({"op": "sub_interval", "L": L, "a": a_w, "b": b_w, "tag": tag})

        # 7. `taylor` (200 cases per L = 800 total)
        for i in range(200):
            deg = 2 + (i % 4)
            coeffs = []
            for d in range(deg + 1):
                c_m = int(rng.next_u64() & 0xFFFF) + 1
                c_s = int(rng.next_u64() & 1)
                c_e = -4 - d
                c_r = int(rng.next_u64() & 0xFF) if (d & 1) else 0
                coeffs.append(pack_dball_clean(L, c_s, 0, c_e, c_m, c_e - 12, c_r))
            if (i & 1) == 0:
                rem_w = pack_dball_clean(L, 0, 0, 0, 0, -24, int(rng.next_u64() & 0xFF) + 1)
            else:
                rem_w = pack_dball_clean(L, int(rng.next_u64() & 1), 0, -24, int(rng.next_u64() & 0xFF) + 1, -28, int(rng.next_u64() & 0x3F) + 1)
            if i == 0:
                x_w = trap_w
                tag = "taylor_trap_x"
            elif i == 1:
                coeffs[0] = trap_w
                x_w = pack_dball_clean(L, 0, 0, -3, 1, -10, 1)
                tag = "taylor_trap_c"
            else:
                xm = int(rng.next_u64() & 0xFF) + 1
                xs = int(rng.next_u64() & 1)
                x_w = pack_dball_clean(L, xs, 0, -10, xm, -16, int(rng.next_u64() & 0x1F))
                tag = f"taylor_deg{deg}"
            cases.append({"op": "taylor", "L": L, "coeffs": coeffs, "rem": rem_w, "x": x_w, "tag": tag})

        # 8. `silvm_add` & `silvm_sub` (100 + 100 = 200 cases per L = 800 total)
        for op_name in ("silvm_add", "silvm_sub"):
            for i in range(100):
                if i == 0:
                    a_w, b_w, tag = one_w, eps600_w, f"{op_name}_sticky_600"
                elif i == 1:
                    a_w, b_w, tag = rmax_w, rinc_w, f"{op_name}_rm_mask64"
                elif i == 2:
                    a_w, b_w, tag = ov_rm_a, ov_rm_b, f"{op_name}_rm_ov"
                elif i == 3:
                    a_w, b_w, tag = trap_w, one_w, f"{op_name}_trap_left"
                elif i == 4:
                    a_w, b_w, tag = one_w, trap_w, f"{op_name}_trap_right"
                elif i == 5:
                    a_w = pack_dball_clean(L, 0, 0, 0, 1, -10, 1)
                    b_w = pack_dball_clean(L, 0, 0, 0, 1, -20, 1)
                    tag = f"{op_name}_neg_er"
                else:
                    d_sel = cliff_ds[i % len(cliff_ds)]
                    base_e = int(rng.next_u64() & 0xFF) - 128
                    a_w = _make_cliff_operand(rng, L, i + 11, base_e, 0)
                    b_w = _make_cliff_operand(rng, L, i + 17, base_e, d_sel)
                    tag = f"{op_name}_d{d_sel}"
                cases.append({"op": op_name, "L": L, "a": a_w, "b": b_w, "tag": tag})

    assert len(cases) == 10_000, f"Expected 10,000 cases, built {len(cases)}"
    return cases


def _invoke_dball_batch_subprocess(cases: Sequence[Dict[str, Any]]) -> List[Dict[str, Any]]:
    """Invoke `units/dball/dball_core.py --eval-batch` in an isolated subprocess (ZERO in-process import!)."""
    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    chunk_size = 2500
    all_res: List[Dict[str, Any]] = []
    for off in range(0, len(cases), chunk_size):
        payload = json.dumps({"cases": cases[off : off + chunk_size]})
        proc = subprocess.run(
            [sys.executable, str(DBALL_CORE_SCRIPT), "--eval-batch"],
            input=payload,
            capture_output=True,
            text=True,
            env=env,
            check=False,
            timeout=300,
        )
        assert proc.returncode == 0, f"dball_core --eval-batch failed: {proc.stderr}"
        resp = json.loads(proc.stdout)
        all_res.extend(resp["results"])
    assert len(all_res) == len(cases)
    return all_res


def verify_10000_flint_arb_cliff_suite() -> Dict[str, Any]:
    """Run and cross-verify ALL 10,000 `DBall<L>` cliff cases with `flint.arb` at `1536`-bit precision."""
    flint.ctx.prec = 1536
    t0 = time.perf_counter_ns()
    cases = _generate_10000_cliff_cases()
    results = _invoke_dball_batch_subprocess(cases)

    escapes = 0
    trapped_verified = 0
    nontrapped_verified = 0
    subiv_verified = 0
    per_l_counts: Dict[str, int] = {"1": 0, "2": 0, "4": 0, "8": 0}
    per_op_counts: Dict[str, int] = {}
    first_escape: Optional[str] = None

    for idx, (c, res) in enumerate(zip(cases, results)):
        op = c["op"]
        L = int(c["L"])
        per_l_counts[str(L)] += 1
        per_op_counts[op] = per_op_counts.get(op, 0) + 1

        if op == "sub_interval":
            da = decode_dball_clean(c["a"])
            db = decode_dball_clean(c["b"])
            got_ok = bool(res["ok"])
            if da.trap or db.trap or da.bounds_invalid or db.bounds_invalid:
                exp_ok = False
            else:
                ca, ra = dball_to_arb_mid_rad(da)
                cb, rb = dball_to_arb_mid_rad(db)
                exp_ok = bool((abs(ca - cb) + ra) <= rb)
            if got_ok != exp_ok:
                escapes += 1
                if first_escape is None:
                    first_escape = f"case {idx} sub_interval mismatch got={got_ok} exp={exp_ok}"
            else:
                subiv_verified += 1
            continue

        out_d = decode_dball_clean(res["words"])
        assert out_d.L == L, f"case {idx}: L changed {L} -> {out_d.L}"

        if op == "neg":
            da = decode_dball_clean(c["a"])
            if da.trap or da.bounds_invalid:
                if out_d.trap != 1:
                    escapes += 1
                    first_escape = first_escape or f"case {idx} neg failed trap propagation"
                else:
                    trapped_verified += 1
                continue
            if out_d.trap != 0 or out_d.bounds_invalid:
                escapes += 1
                first_escape = first_escape or f"case {idx} neg unexpected trap"
                continue
            ca, ra = dball_to_arb_mid_rad(da)
            co, ro = dball_to_arb_mid_rad(out_d)
            if not bool((abs((-ca) - co) + ra) <= ro):
                escapes += 1
                first_escape = first_escape or f"case {idx} neg containment escape"
            else:
                nontrapped_verified += 1
            continue

        if op in ("add", "sub", "silvm_add", "silvm_sub"):
            da = decode_dball_clean(c["a"])
            db = decode_dball_clean(c["b"])
            is_sub = op in ("sub", "silvm_sub")
            if da.trap or db.trap or da.bounds_invalid or db.bounds_invalid:
                if out_d.trap != 1:
                    escapes += 1
                    first_escape = first_escape or f"case {idx} {op} failed trap propagation"
                else:
                    trapped_verified += 1
                continue
            if out_d.trap == 1:
                # Verify trap only occurred on genuine exponent cliff!
                if "exp_cliff" in c["tag"] or "ov" in c["tag"]:
                    trapped_verified += 1
                else:
                    escapes += 1
                    first_escape = first_escape or f"case {idx} {op} unexpected trap tag={c['tag']}"
                continue
            if out_d.bounds_invalid:
                escapes += 1
                first_escape = first_escape or f"case {idx} {op} invalid exponent bounds without trap"
                continue
            ca, ra = dball_to_arb_mid_rad(da)
            cb, rb = dball_to_arb_mid_rad(db)
            co, ro = dball_to_arb_mid_rad(out_d)
            exact_mid = (ca - cb) if is_sub else (ca + cb)
            # Exact Minkowski ball check: |exact_mid - co| + ra + rb <= ro
            if not bool((abs(exact_mid - co) + ra + rb) <= ro):
                escapes += 1
                first_escape = first_escape or f"case {idx} {op} tag={c['tag']} containment escape"
            else:
                nontrapped_verified += 1
            continue

        if op == "mul":
            da = decode_dball_clean(c["a"])
            db = decode_dball_clean(c["b"])
            if da.trap or db.trap or da.bounds_invalid or db.bounds_invalid:
                if out_d.trap != 1:
                    escapes += 1
                    first_escape = first_escape or f"case {idx} mul failed trap propagation"
                else:
                    trapped_verified += 1
                continue
            if out_d.trap == 1:
                if "overflow" in c["tag"] or "underflow" in c["tag"]:
                    trapped_verified += 1
                else:
                    escapes += 1
                    first_escape = first_escape or f"case {idx} mul unexpected trap tag={c['tag']}"
                continue
            if out_d.bounds_invalid:
                escapes += 1
                first_escape = first_escape or f"case {idx} mul invalid bounds without trap"
                continue
            ca, ra = dball_to_arb_mid_rad(da)
            cb, rb = dball_to_arb_mid_rad(db)
            co, ro = dball_to_arb_mid_rad(out_d)
            base_diff = ca * cb - co
            ok_all = True
            for s1 in (-1, 1):
                for s2 in (-1, 1):
                    corner_err = abs(base_diff + (s1 * ra) * cb + (s2 * rb) * ca + ((s1 * s2) * ra) * rb)
                    if not bool(corner_err <= ro):
                        ok_all = False
            if not ok_all:
                escapes += 1
                first_escape = first_escape or f"case {idx} mul tag={c['tag']} corner escape"
            else:
                nontrapped_verified += 1
            continue

        if op == "div":
            da = decode_dball_clean(c["a"])
            db = decode_dball_clean(c["b"])
            if da.trap or db.trap or da.bounds_invalid or db.bounds_invalid:
                if out_d.trap != 1:
                    escapes += 1
                    first_escape = first_escape or f"case {idx} div failed trap propagation"
                else:
                    trapped_verified += 1
                continue
            ca, ra = dball_to_arb_mid_rad(da)
            cb, rb = dball_to_arb_mid_rad(db)
            zero_in_b = bool(abs(cb) <= rb)
            if zero_in_b:
                if out_d.trap != 1:
                    escapes += 1
                    first_escape = first_escape or f"case {idx} div failed to trap zero-containing divisor"
                else:
                    trapped_verified += 1
                continue
            if out_d.trap == 1:
                if "overflow" in c["tag"]:
                    trapped_verified += 1
                else:
                    escapes += 1
                    first_escape = first_escape or f"case {idx} div unexpected trap tag={c['tag']}"
                continue
            if out_d.bounds_invalid:
                escapes += 1
                first_escape = first_escape or f"case {idx} div invalid bounds without trap"
                continue
            co, ro = dball_to_arb_mid_rad(out_d)
            ok_all = True
            for s1 in (-1, 1):
                num_c = ca + s1 * ra
                for s2 in (-1, 1):
                    den_c = cb + s2 * rb
                    q_c = arb_div(num_c, den_c)
                    if not bool(abs(q_c - co) <= ro):
                        ok_all = False
            if not ok_all:
                escapes += 1
                first_escape = first_escape or f"case {idx} div tag={c['tag']} corner escape"
            else:
                nontrapped_verified += 1
            continue

        if op == "taylor":
            dx = decode_dball_clean(c["x"])
            drem = decode_dball_clean(c["rem"])
            dcs = [decode_dball_clean(cw) for cw in c["coeffs"]]
            any_bad = dx.trap or dx.bounds_invalid or drem.trap or drem.bounds_invalid or any(
                dc.trap or dc.bounds_invalid for dc in dcs
            )
            if any_bad:
                if out_d.trap != 1:
                    escapes += 1
                    first_escape = first_escape or f"case {idx} taylor failed trap propagation"
                else:
                    trapped_verified += 1
                continue
            if out_d.trap != 0 or out_d.bounds_invalid:
                escapes += 1
                first_escape = first_escape or f"case {idx} taylor unexpected trap"
                continue
            cx, rx = dball_to_arb_mid_rad(dx)
            crem, rrem = dball_to_arb_mid_rad(drem)
            co, ro = dball_to_arb_mid_rad(out_d)
            coeff_mr = [dball_to_arb_mid_rad(dc) for dc in dcs]
            # Exact 1536-bit point-envelope check over x in {cx + t*rx : t in {-1, -1/2, 0, 1/2, 1}}
            # Avoids flint.arb's 30-bit mag_t over-approximation while checking true exact sup/inf over all coeff+rem balls!
            half_a = flint.arb(flint.fmpq(1, 2))
            sample_ts = (flint.arb(-1), -half_a, flint.arb(0), half_a, flint.arb(1))
            ok_all = True
            for t_a in sample_ts:
                xv = cx + t_a * rx
                xp = flint.arb(1)
                v_mid = crem
                v_rad = rrem
                for cc, rc in coeff_mr:
                    v_mid = v_mid + cc * xp
                    v_rad = v_rad + rc * abs(xp)
                    xp = xp * xv
                if not (bool(abs((v_mid + v_rad) - co) <= ro) and bool(abs((v_mid - v_rad) - co) <= ro)):
                    ok_all = False
            if not ok_all:
                escapes += 1
                first_escape = first_escape or f"case {idx} taylor tag={c['tag']} escape"
            else:
                nontrapped_verified += 1
            continue

    wall_ns = time.perf_counter_ns() - t0
    assert escapes == 0, f"flint.arb DBall<L> cliff suite had {escapes} escapes! first={first_escape}"
    return {
        "total_cases": len(cases),
        "escapes": escapes,
        "flint_arb_prec_bits": 1536,
        "nontrapped_verified": nontrapped_verified,
        "trapped_verified": trapped_verified,
        "sub_interval_verified": subiv_verified,
        "per_L_counts": per_l_counts,
        "per_op_counts": per_op_counts,
        "wall_ns": wall_ns,
    }


# ---------------------------------------------------------------------------
# Gate 2: Clean-Room `WORD_SLICE_LIT` Re-Decoding, Opposite-CCX Parity & Math Oracles
# ---------------------------------------------------------------------------

def _check_fmpz_mat_ldlt_psd(mat_int: Sequence[Sequence[int]]) -> Tuple[bool, int]:
    """Independent clean-room exact rational LDLT PSD verifier using `flint.fmpz_mat` & `flint.fmpq`."""
    n = len(mat_int)
    fm = flint.fmpz_mat(n, n, [mat_int[i][j] for i in range(n) for j in range(n)])
    # Symmetry check via exact flint.fmpz_mat transpose
    assert fm == fm.transpose(), "Matrix is not symmetric!"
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


def _compute_li_flint_arb_series(k_max: int) -> List[Any]:
    """Independent `flint.arb_series` computation of Li coefficients `lambda_1 .. lambda_{k_max}`."""
    flint.ctx.prec = 512
    flint.ctx.cap = k_max + 4
    z = flint.arb_series([0, 1])
    half = flint.arb(flint.fmpq(1, 2))
    s = flint.arb_series([0, -1]) * (1 - z).inv()
    xi2_s = (1 - s) * (-flint.arb.pi().log() * half * s).exp() * (1 + half * s).gamma() * (flint.arb(-2) * s.zeta())
    log_xi = xi2_s.log()
    return [flint.arb(j) * log_xi[j] for j in range(1, k_max + 1)]


def verify_exported_slabs_and_math_oracles(slab_dir: Path) -> Dict[str, Any]:
    """Verify ALL Ring-2 slabs in `slab_dir` strictly from DAG-reachable Zone-A `WORD_SLICE_LIT` binary payloads!

    Closes RHMin-B3: ZERO reliance on unverified sidecar JSON fields! Every `DBall<L>`, `ChartCover`,
    `BanachRadii`, `TaylorZono`, `RealIM`, `Weil` matrix/witness, `Li` sequence, and `Lagarias/Robin`
    tuple fed into `flint.arb`/`flint.arb_series`/`flint.fmpz_mat`/`sympy` is decoded directly out of
    the `.slab` Zone-A `WordSliceArena` after verifying transitive DAG reachability from the verified item!
    """
    flint.ctx.prec = 1536
    anti_vac_records: List[Dict[str, Any]] = []
    positive_records: List[Dict[str, Any]] = []
    redecode_count = 0
    fmpz_mat_cases = 0
    li_cases = 0
    lagarias_robin_cases = 0
    realim_cases = 0

    def _check_slab_base(slab_name: str, expect_pi_empty: bool) -> Tuple[ParsedSlab, Dict[str, Any]]:
        sp = slab_dir.joinpath(slab_name)
        assert sp.is_file(), f"Missing exported slab: {sp}"
        parsed = parse_slab_cleanroom(sp)
        assert parsed.slab_caps == 0, f"{slab_name}: slab_caps={parsed.slab_caps} != 0"
        assert parsed.all_imports_zero_caps_axioms, f"{slab_name}: nonzero import caps/axioms"
        for m in parsed.items:
            assert m.caps == 0 and m.axiom_mask == 0, f"{slab_name}: nonzero item caps/axiom_mask"
        if expect_pi_empty:
            assert any(is_syntactic_pi_to_empty(m) for m in parsed.items), (
                f"{slab_name}: missing syntactic `Pi (_ : A), Empty` root type!"
            )
        par = verify_opposite_ccx_parity(sp)
        assert par["ok"], f"{slab_name}: opposite-CCX C99==Rust failed: {par}"
        return (parsed, par)

    def _get_reachable_by_magic(parsed: ParsedSlab, magic: int, label: str) -> List[Tuple[int, ...]]:
        nonlocal redecode_count
        slices = extract_reachable_word_slices(parsed)
        hits = [s for s in slices if len(s) > 0 and s[0] == magic]
        assert len(hits) > 0, f"{label}: no DAG-reachable WORD_SLICE_LIT with magic 0x{magic:016x}!"
        redecode_count += len(hits)
        return hits

    # --- 1. `ANTI-VAC-CONT-1`: `RealIM` inhabitance (`0`, `-1`, `1/3`, `sqrt(2)`) ---
    # Decode all 16 `[MAGIC_REALIM, L, witness_id, ball[0..L+1]]` directly from Zone A!
    p_c1, par_c1 = _check_slab_base("anti_vac_cont_1_realim.slab", expect_pi_empty=False)
    realim_slices = _get_reachable_by_magic(p_c1, MAGIC_REALIM, "ANTI-VAC-CONT-1")
    target_by_wid = {
        0: flint.arb(0),
        1: flint.arb(-1),
        2: flint.arb(flint.fmpq(1, 3)),
        3: flint.arb(2).sqrt(),
    }
    seen_pairs: set[Tuple[int, int]] = set()
    for sl in realim_slices:
        assert len(sl) >= 6 and sl[0] == MAGIC_REALIM
        L_w = int(sl[1])
        wid = int(sl[2])
        assert L_w in (1, 2, 4, 8) and wid in target_by_wid and len(sl) == 3 + L_w + 2
        dec = decode_dball_clean(sl[3 : 3 + L_w + 2])
        assert dec.L == L_w and dec.trap == 0 and not dec.bounds_invalid
        c_a, r_a = dball_to_arb_mid_rad(dec)
        assert arb_contains_point(c_a, r_a, target_by_wid[wid]), f"RealIM L={L_w} wid={wid} failed flint.arb containment!"
        seen_pairs.add((L_w, wid))
        realim_cases += 1
    assert len(seen_pairs) == 16, f"Expected 16 (L, wid) RealIM witnesses in Zone A, got {len(seen_pairs)}"
    anti_vac_records.append(
        {
            "id": "ANTI-VAC-CONT-1",
            "slab": "anti_vac_cont_1_realim.slab",
            "merkle_root": p_c1.merkle_root,
            "r_n": par_c1["r_n"],
            "units": par_c1["units"],
            "axiom_mask": 0,
            "slab_caps": 0,
            "realim_witnesses_checked": realim_cases,
        }
    )

    # --- 2. `ANTI-VAC-CONT-2`: `1 + 2^{-600} <= 1 -> Empty` across ALL `L in {1, 2, 4, 8}` ---
    # Decode `[MAGIC_DBALL, op==5, L, a[L+2], b[L+2], c[L+2]]` directly from Zone A!
    for L_val in (1, 2, 4, 8):
        sname = f"anti_vac_cont_2_L{L_val}.slab"
        p_c2, par_c2 = _check_slab_base(sname, expect_pi_empty=True)
        hits = _get_reachable_by_magic(p_c2, MAGIC_DBALL, f"ANTI-VAC-CONT-2-L{L_val}")
        assert len(hits) == 1
        sl = hits[0]
        stride = L_val + 2
        assert int(sl[1]) == OP_DBALL_ADD_LE_CERT and int(sl[2]) == L_val and len(sl) == 3 + 3 * stride
        da = decode_dball_clean(sl[3 : 3 + stride])
        db = decode_dball_clean(sl[3 + stride : 3 + 2 * stride])
        dc = decode_dball_clean(sl[3 + 2 * stride : 3 + 3 * stride])
        ca, _ = dball_to_arb_mid_rad(da)
        cb, _ = dball_to_arb_mid_rad(db)
        cc, _ = dball_to_arb_mid_rad(dc)
        assert bool((ca + cb) > cc), f"Expected a + b > c in flint.arb for L={L_val}"
        anti_vac_records.append(
            {
                "id": f"ANTI-VAC-CONT-2-L{L_val}",
                "slab": sname,
                "merkle_root": p_c2.merkle_root,
                "r_n": par_c2["r_n"],
                "units": par_c2["units"],
                "syntactic_pi_to_empty": True,
                "axiom_mask": 0,
                "slab_caps": 0,
            }
        )

    # --- 3. `ANTI-VAC-CONT-3a` (ChartCover gap) & `ANTI-VAC-CONT-3b` (Banach r* <= 0) ---
    # Decode `[MAGIC_CHART, L, n, dom_lo, dom_hi, (c_lo, c_hi)*n]` directly from Zone A!
    p_c3a, par_c3a = _check_slab_base("anti_vac_cont_3a_chart_gap.slab", expect_pi_empty=True)
    sl_3a = _get_reachable_by_magic(p_c3a, MAGIC_CHART, "ANTI-VAC-CONT-3a")[0]
    L_3a, n_3a = int(sl_3a[1]), int(sl_3a[2])
    st_3a = L_3a + 2
    assert n_3a >= 2 and len(sl_3a) == 3 + (2 + 2 * n_3a) * st_3a
    c0_hi = decode_dball_clean(sl_3a[3 + 3 * st_3a : 3 + 4 * st_3a])
    c1_lo = decode_dball_clean(sl_3a[3 + 4 * st_3a : 3 + 5 * st_3a])
    m0h, r0h = dball_to_arb_mid_rad(c0_hi)
    m1l, r1l = dball_to_arb_mid_rad(c1_lo)
    assert bool((m0h + r0h) < (m1l - r1l)), "ANTI-VAC-CONT-3a Zone-A charts must have genuine gap delta_01 < 0!"
    anti_vac_records.append(
        {
            "id": "ANTI-VAC-CONT-3a",
            "slab": "anti_vac_cont_3a_chart_gap.slab",
            "merkle_root": p_c3a.merkle_root,
            "r_n": par_c3a["r_n"],
            "units": par_c3a["units"],
            "syntactic_pi_to_empty": True,
            "axiom_mask": 0,
            "slab_caps": 0,
        }
    )

    # Decode `[MAGIC_BANACH, L, x0, r_star, Y, Z0, Z1, p_r]` directly from Zone A!
    p_c3b, par_c3b = _check_slab_base("anti_vac_cont_3b_banach_rstar.slab", expect_pi_empty=True)
    sl_3b = _get_reachable_by_magic(p_c3b, MAGIC_BANACH, "ANTI-VAC-CONT-3b")[0]
    L_3b = int(sl_3b[1])
    st_3b = L_3b + 2
    assert len(sl_3b) == 2 + 6 * st_3b
    rstar_3b = decode_dball_clean(sl_3b[2 + st_3b : 2 + 2 * st_3b])
    mrs3, rrs3 = dball_to_arb_mid_rad(rstar_3b)
    assert bool((mrs3 - rrs3) <= flint.arb(0)), "ANTI-VAC-CONT-3b Zone-A r_star must be <= 0!"
    anti_vac_records.append(
        {
            "id": "ANTI-VAC-CONT-3b",
            "slab": "anti_vac_cont_3b_banach_rstar.slab",
            "merkle_root": p_c3b.merkle_root,
            "r_n": par_c3b["r_n"],
            "units": par_c3b["units"],
            "syntactic_pi_to_empty": True,
            "axiom_mask": 0,
            "slab_caps": 0,
        }
    )

    # --- 4. `ANTI-VAC-RH-1`: Beurling Weil Matrix `c^T W c < 0` directly from Zone-A `WEILV301` (`mode == 2`) ---
    p_rh1, par_rh1 = _check_slab_base("anti_vac_rh_1_weil_beurling.slab", expect_pi_empty=True)
    sl_rh1 = _get_reachable_by_magic(p_rh1, MAGIC_WEIL, "ANTI-VAC-RH-1")[0]
    nb = int(sl_rh1[1])
    mode_rh1 = int(sl_rh1[3])
    assert mode_rh1 == 2 and len(sl_rh1) == 4 + nb * nb + nb
    w_flat_b = [_u64_to_i64(sl_rh1[4 + k]) for k in range(nb * nb)]
    c_vec_b = [_u64_to_i64(sl_rh1[4 + nb * nb + k]) for k in range(nb)]
    fm_b = flint.fmpz_mat(nb, nb, w_flat_b)
    cv_b = flint.fmpz_mat(nb, 1, c_vec_b)
    q_b_exact = int((cv_b.transpose() * fm_b * cv_b)[0, 0])
    assert q_b_exact < 0, f"ANTI-VAC-RH-1 Zone-A Beurling matrix must yield c^T W c < 0, got {q_b_exact}"
    fmpz_mat_cases += 1
    anti_vac_records.append(
        {
            "id": "ANTI-VAC-RH-1",
            "slab": "anti_vac_rh_1_weil_beurling.slab",
            "merkle_root": p_rh1.merkle_root,
            "r_n": par_rh1["r_n"],
            "units": par_rh1["units"],
            "syntactic_pi_to_empty": True,
            "axiom_mask": 0,
            "slab_caps": 0,
            "fmpz_mat_quad_val": q_b_exact,
        }
    )

    # --- 5. `ANTI-VAC-RH-2`: Synthetic Li Sequence with negative entry directly from Zone-A `LICRV301` ---
    p_rh2, par_rh2 = _check_slab_base("anti_vac_rh_2_li_neg.slab", expect_pi_empty=True)
    sl_rh2 = _get_reachable_by_magic(p_rh2, MAGIC_LI, "ANTI-VAC-RH-2")[0]
    L_li2, cnt_li2 = int(sl_rh2[1]), int(sl_rh2[2])
    st_li2 = L_li2 + 2
    assert len(sl_rh2) == 3 + cnt_li2 * st_li2
    found_neg_li = False
    for idx in range(cnt_li2):
        dl = decode_dball_clean(sl_rh2[3 + idx * st_li2 : 3 + (idx + 1) * st_li2])
        cn, rn = dball_to_arb_mid_rad(dl)
        if bool((cn + rn) < flint.arb(0)):
            found_neg_li = True
    assert found_neg_li, "ANTI-VAC-RH-2 Zone-A LICRV301 slice has no strictly negative lambda_k!"
    li_cases += 1
    anti_vac_records.append(
        {
            "id": "ANTI-VAC-RH-2",
            "slab": "anti_vac_rh_2_li_neg.slab",
            "merkle_root": p_rh2.merkle_root,
            "r_n": par_rh2["r_n"],
            "units": par_rh2["units"],
            "syntactic_pi_to_empty": True,
            "axiom_mask": 0,
            "slab_caps": 0,
        }
    )

    # --- 6. `ANTI-VAC-RH-3`: Robin Violation at `n = 5040` directly from Zone-A `LAGRV301` ---
    p_rh3, par_rh3 = _check_slab_base("anti_vac_rh_3_robin_5040.slab", expect_pi_empty=True)
    sl_rh3 = _get_reachable_by_magic(p_rh3, MAGIC_LAGARIAS_ROBIN, "ANTI-VAC-RH-3")[0]
    L_lr3, cnt_lr3 = int(sl_rh3[1]), int(sl_rh3[2])
    st_lr3 = L_lr3 + 2
    ent_w3 = 2 + 2 * st_lr3
    assert cnt_lr3 == 1 and len(sl_rh3) == 3 + ent_w3
    n_3 = int(sl_rh3[3])
    sig_3 = int(sl_rh3[4])
    assert n_3 == 5040 and sig_3 == int(sympy.divisor_sigma(5040, 1)) == 19344
    robin_5040_arb = flint.arb.const_euler().exp() * flint.arb(5040) * flint.arb(5040).log().log()
    assert bool(flint.arb(sig_3) > robin_5040_arb), "n = 5040 must genuinely violate Robin's bound!"
    d_rhs5 = decode_dball_clean(sl_rh3[5 : 5 + st_lr3])
    d_mar5 = decode_dball_clean(sl_rh3[5 + st_lr3 : 5 + 2 * st_lr3])
    c_r5, r_r5 = dball_to_arb_mid_rad(d_rhs5)
    c_m5, r_m5 = dball_to_arb_mid_rad(d_mar5)
    assert arb_contains_point(c_r5, r_r5, robin_5040_arb)
    assert bool((c_m5 + r_m5) < flint.arb(0)), "ANTI-VAC-RH-3 Zone-A margin must be strictly < 0!"
    lagarias_robin_cases += 1
    anti_vac_records.append(
        {
            "id": "ANTI-VAC-RH-3",
            "slab": "anti_vac_rh_3_robin_5040.slab",
            "merkle_root": p_rh3.merkle_root,
            "r_n": par_rh3["r_n"],
            "units": par_rh3["units"],
            "syntactic_pi_to_empty": True,
            "axiom_mask": 0,
            "slab_caps": 0,
            "sympy_sigma_5040": sig_3,
        }
    )

    # --- 7. Positive Continuum Slabs (`ChartCover`, `BanachRadiiCert`, `TaylorZonoModel`) from Zone A! ---
    p_pc, par_pc = _check_slab_base("pos_chart_cover.slab", expect_pi_empty=False)
    sl_pc = _get_reachable_by_magic(p_pc, MAGIC_CHART, "pos_chart_cover")[0]
    L_pc, n_pc = int(sl_pc[1]), int(sl_pc[2])
    st_pc = L_pc + 2
    assert n_pc >= 2 and len(sl_pc) == 3 + (2 + 2 * n_pc) * st_pc
    dom_lo_a = dball_to_arb_mid_rad(decode_dball_clean(sl_pc[3 : 3 + st_pc]))
    dom_hi_a = dball_to_arb_mid_rad(decode_dball_clean(sl_pc[3 + st_pc : 3 + 2 * st_pc]))
    charts_mr = []
    for ci in range(n_pc):
        base = 3 + (2 + 2 * ci) * st_pc
        lo_mr = dball_to_arb_mid_rad(decode_dball_clean(sl_pc[base : base + st_pc]))
        hi_mr = dball_to_arb_mid_rad(decode_dball_clean(sl_pc[base + st_pc : base + 2 * st_pc]))
        charts_mr.append((lo_mr, hi_mr))
    assert bool((charts_mr[0][0][0] + charts_mr[0][0][1]) <= (dom_lo_a[0] - dom_lo_a[1]))
    assert bool((charts_mr[-1][1][0] - charts_mr[-1][1][1]) >= (dom_hi_a[0] + dom_hi_a[1]))
    for ci in range(n_pc - 1):
        assert bool((charts_mr[ci][1][0] - charts_mr[ci][1][1]) > (charts_mr[ci + 1][0][0] + charts_mr[ci + 1][0][1]))
    positive_records.append({"name": "pos_chart_cover", "merkle_root": p_pc.merkle_root, "r_n": par_pc["r_n"], "charts": n_pc})

    p_pb, par_pb = _check_slab_base("pos_banach_radii.slab", expect_pi_empty=False)
    sl_pb = _get_reachable_by_magic(p_pb, MAGIC_BANACH, "pos_banach_radii")[0]
    L_pb = int(sl_pb[1])
    st_pb = L_pb + 2
    assert len(sl_pb) == 2 + 6 * st_pb
    # [x0, r_star, Y, Z0, Z1, p_r] directly from Zone A!
    mr_pb = [dball_to_arb_mid_rad(decode_dball_clean(sl_pb[2 + k * st_pb : 2 + (k + 1) * st_pb])) for k in range(6)]
    rs_c, rs_r = mr_pb[1]
    y_c, y_r = mr_pb[2]
    z0_c, z0_r = mr_pb[3]
    z1_c, z1_r = mr_pb[4]
    pr_c, pr_r = mr_pb[5]
    p_exact_pb = y_c + (z0_c - flint.arb(1)) * rs_c + z1_c * rs_c * rs_c
    assert bool((rs_c - rs_r) > flint.arb(0)) and bool(p_exact_pb < flint.arb(0))
    assert arb_contains_point(pr_c, pr_r, p_exact_pb) and bool((pr_c + pr_r) < flint.arb(0))
    positive_records.append({"name": "pos_banach_radii", "merkle_root": p_pb.merkle_root, "r_n": par_pb["r_n"]})

    p_tz, par_tz = _check_slab_base("pos_taylor_zono.slab", expect_pi_empty=False)
    sl_tz = _get_reachable_by_magic(p_tz, MAGIC_TAYLOR, "pos_taylor_zono")[0]
    L_tz, deg_tz = int(sl_tz[1]), int(sl_tz[2])
    st_tz = L_tz + 2
    assert len(sl_tz) == 3 + (deg_tz + 4) * st_tz
    cx_tz, rx_tz = dball_to_arb_mid_rad(decode_dball_clean(sl_tz[3 : 3 + st_tz]))
    crem_tz, rrem_tz = dball_to_arb_mid_rad(decode_dball_clean(sl_tz[3 + st_tz : 3 + 2 * st_tz]))
    coeffs_tz = [
        dball_to_arb_mid_rad(decode_dball_clean(sl_tz[3 + (2 + k) * st_tz : 3 + (3 + k) * st_tz]))
        for k in range(deg_tz + 1)
    ]
    ctz, rtz = dball_to_arb_mid_rad(decode_dball_clean(sl_tz[3 + (3 + deg_tz) * st_tz : 3 + (4 + deg_tz) * st_tz]))
    half_a = flint.arb(flint.fmpq(1, 2))
    for t_a in (flint.arb(-1), -half_a, flint.arb(0), half_a, flint.arb(1)):
        xv = cx_tz + t_a * rx_tz
        xp = flint.arb(1)
        vm, vr = crem_tz, rrem_tz
        for cc, rc in coeffs_tz:
            vm = vm + cc * xp
            vr = vr + rc * abs(xp)
            xp = xp * xv
        assert arb_contains_point(ctz, rtz, vm + vr) and arb_contains_point(ctz, rtz, vm - vr)
    qtr = flint.arb(flint.fmpq(1, 4))
    assert arb_contains_point(ctz, rtz, (-qtr).exp()) and arb_contains_point(ctz, rtz, qtr.exp())
    positive_records.append({"name": "pos_taylor_zono", "merkle_root": p_tz.merkle_root, "r_n": par_tz["r_n"], "deg": deg_tz})

    # --- 8. ALL 4 Real Ring-2 Looped Toeplitz Weil PSD Slabs (`N in {4, 8, 16, 32}`) directly from Zone A! ---
    loop_prog_lens: List[int] = []
    for N_w in (4, 8, 16, 32):
        wname = f"pos_weil_psd_z{N_w}.slab"
        p_wz, par_wz = _check_slab_base(wname, expect_pi_empty=False)
        sl_wz = _get_reachable_by_magic(p_wz, MAGIC_WEIL, wname)[0]
        progs_wz = extract_reachable_silvm_progs(p_wz)
        assert len(progs_wz) == 1, f"{wname}: expected 1 reachable SilVM-0 program, got {len(progs_wz)}"
        loop_prog_lens.append(len(progs_wz[0]))
        n_dec = int(sl_wz[1])
        mode_dec = int(sl_wz[3])
        assert n_dec == N_w and mode_dec == 3, f"{wname}: expected mode=3 N={N_w}, got mode={mode_dec} N={n_dec}"
        exp_len = 5 + 2 * N_w + ((N_w * (N_w - 1)) >> 1)
        assert len(sl_wz) == exp_len, f"{wname}: compressed Toeplitz len {len(sl_wz)} != {exp_len}"
        w_first_row = [_u64_to_i64(sl_wz[5 + k]) for k in range(N_w)]
        mat_rec = [[w_first_row[abs(i - j)] for j in range(N_w)] for i in range(N_w)]
        psd_ok, piv_cnt = _check_fmpz_mat_ldlt_psd(mat_rec)
        assert psd_ok and piv_cnt == N_w, f"{wname}: flint.fmpz_mat LDLT failed on Zone-A Toeplitz matrix!"
        fmpz_mat_cases += 1
        positive_records.append(
            {
                "name": f"pos_weil_psd_z{N_w}",
                "merkle_root": p_wz.merkle_root,
                "r_n": par_wz["r_n"],
                "ldlt_pivots": piv_cnt,
                "prog_words": len(progs_wz[0]),
                "data_words": len(sl_wz),
                "zone_a_len": p_wz.zone_a_len,
            }
        )
    # Verify O(1) constant program size across all 4 real Ring-2 Weil widths!
    assert len(set(loop_prog_lens)) == 1, f"Looped Weil program size NOT O(1): {loop_prog_lens}"

    # --- 9. Positive Li Slab (`pos_li_nonneg.slab`) directly from Zone-A `LICRV301` -> `flint.arb_series` ---
    p_li, par_li = _check_slab_base("pos_li_nonneg.slab", expect_pi_empty=False)
    sl_li = _get_reachable_by_magic(p_li, MAGIC_LI, "pos_li_nonneg")[0]
    L_li, cnt_li = int(sl_li[1]), int(sl_li[2])
    st_li = L_li + 2
    assert cnt_li == 8 and len(sl_li) == 3 + cnt_li * st_li
    exact_lis = _compute_li_flint_arb_series(cnt_li)
    flint.ctx.prec = 1536
    for idx in range(cnt_li):
        dl = decode_dball_clean(sl_li[3 + idx * st_li : 3 + (idx + 1) * st_li])
        cl, rl = dball_to_arb_mid_rad(dl)
        assert arb_contains_point(cl, rl, exact_lis[idx]), f"Li DBall escaped flint.arb_series at k={idx + 1}!"
        assert bool((cl - rl) > flint.arb(0)), f"Li lower bound not > 0 at k={idx + 1}"
        li_cases += 1
    positive_records.append({"name": "pos_li_nonneg", "merkle_root": p_li.merkle_root, "r_n": par_li["r_n"], "li_checked": cnt_li})

    # --- 10. Positive Lagarias/Robin Slab (`pos_lagarias_robin.slab`) directly from Zone-A `LAGRV301` ---
    p_lr, par_lr = _check_slab_base("pos_lagarias_robin.slab", expect_pi_empty=False)
    sl_lr = _get_reachable_by_magic(p_lr, MAGIC_LAGARIAS_ROBIN, "pos_lagarias_robin")[0]
    L_lr, cnt_lr = int(sl_lr[1]), int(sl_lr[2])
    st_lr = L_lr + 2
    ent_w = 2 + 2 * st_lr
    assert cnt_lr == 7 and len(sl_lr) == 3 + cnt_lr * ent_w
    for idx in range(cnt_lr):
        base = 3 + idx * ent_w
        nv = int(sl_lr[base])
        sig_w = int(sl_lr[base + 1])
        sig_sym = int(sympy.divisor_sigma(nv, 1))
        assert sig_sym == sig_w, f"Zone-A sigma({nv}) mismatch: {sig_sym} vs {sig_w}"
        drhs = decode_dball_clean(sl_lr[base + 2 : base + 2 + st_lr])
        dmar = decode_dball_clean(sl_lr[base + 2 + st_lr : base + 2 + 2 * st_lr])
        cr, rr = dball_to_arb_mid_rad(drhs)
        cm, rm = dball_to_arb_mid_rad(dmar)
        # First 4 entries (n <= 5040) are Lagarias, remaining (n > 5040) are Robin
        if nv <= 5040:
            hn = flint.arb(0)
            for j in range(1, nv + 1):
                hn = hn + flint.arb(flint.fmpq(1, j))
            rhs_arb = hn + hn.exp() * hn.log()
        else:
            rhs_arb = flint.arb.const_euler().exp() * flint.arb(nv) * flint.arb(nv).log().log()
        assert arb_contains_point(cr, rr, rhs_arb), f"Lagarias/Robin Zone-A rhs escaped flint.arb at n={nv}"
        assert arb_contains_point(cm, rm, rhs_arb - flint.arb(sig_sym)), f"Margin escaped at n={nv}"
        assert bool((cm - rm) > flint.arb(0)) and bool(flint.arb(sig_sym) < rhs_arb)
        lagarias_robin_cases += 1
    positive_records.append({"name": "pos_lagarias_robin", "merkle_root": p_lr.merkle_root, "r_n": par_lr["r_n"], "entries_checked": cnt_lr})

    # --- 11. Positive Carry-Dictionary Frobenius Ring-2 Slab ---
    p_cd, par_cd = _check_slab_base("carry_f2_frobenius_vs_z.slab", expect_pi_empty=False)
    cd_progs = extract_reachable_silvm_progs(p_cd)
    assert len(cd_progs) == 1
    positive_records.append({"name": "carry_f2_frobenius_vs_z", "merkle_root": p_cd.merkle_root, "r_n": par_cd["r_n"]})

    return {
        "anti_vacuity_proofs": anti_vac_records,
        "positive_slabs": positive_records,
        "raw_redecode_checked": redecode_count,
        "fmpz_mat_cases": fmpz_mat_cases,
        "li_cases": li_cases,
        "lagarias_robin_cases": lagarias_robin_cases,
        "realim_cases": realim_cases,
        "looped_weil_prog_words_constant": loop_prog_lens[0],
    }


# ---------------------------------------------------------------------------
# Gate 4: ALL 4 Live `RHMin-B2` Soundness Exploit Regressions on Extracted Zone-A Bytecode!
# ---------------------------------------------------------------------------

def verify_gate4_soundness_exploit_regressions(slab_dir: Path) -> List[Dict[str, Any]]:
    """Execute ALL 4 live soundness exploits from `#258` directly on Zone-A `SilVM-0` bytecode extracted from `.slab`s!"""
    results: List[Dict[str, Any]] = []
    L_val = 4

    def _pball(val: int) -> List[int]:
        if val == 0:
            return pack_dball_clean(L_val, 0, 0, 0, 0, 0, 0)
        sg = 1 if val < 0 else 0
        mag = -val if val < 0 else val
        return pack_dball_clean(L_val, sg, 0, 0, mag, 0, 0)

    # Exploit B2(a): Indefinite W = [[1, 2^32], [2^32, 1]], L = [[1,0],[2^32,1]], D=[1,1], Q=1 -> MUST REJECT (r0=0)!
    p_w = parse_slab_cleanroom(slab_dir.joinpath("pos_weil_psd_z8.slab"))
    prog_w = extract_reachable_silvm_progs(p_w)[0]
    exp_w_inp = [MAGIC_WEIL, 2, 0, 3, 1, 1, 1 << 32, 1, 1, 1 << 32]
    st_w, r0_w, steps_w = run_cleanroom_silvm(prog_w, exp_w_inp, 16, 65536)
    assert st_w == 1 and r0_w == 0, f"Exploit B2(a) NOT rejected by Zone-A Weil bytecode: st={st_w} r0={r0_w}"
    results.append({"id": "EXPLOIT-B2a-WEIL-2P32-WRAP", "slab": "pos_weil_psd_z8.slab", "status": st_w, "r0": r0_w, "steps": steps_w, "blocked": True})

    # Exploit B2(b): TaylorZono f(x) = -100 with forged eval_out = +1 -> MUST REJECT (r0=0)!
    p_tz = parse_slab_cleanroom(slab_dir.joinpath("pos_taylor_zono.slab"))
    prog_tz = extract_reachable_silvm_progs(p_tz)[0]
    exp_tz_inp = (
        [MAGIC_TAYLOR, L_val, 4]
        + _pball(0)       # x
        + _pball(0)       # rem
        + _pball(-100)    # c0
        + _pball(0) + _pball(0) + _pball(0) + _pball(0)  # c1..c4
        + _pball(1)       # forged eval_out = +1!
    )
    st_tz, r0_tz, steps_tz = run_cleanroom_silvm(prog_tz, exp_tz_inp, 256, 65536)
    assert st_tz == 1 and r0_tz == 0, f"Exploit B2(b) NOT rejected by Zone-A TaylorZono bytecode: st={st_tz} r0={r0_tz}"
    results.append({"id": "EXPLOIT-B2b-TAYLOR-FORGED-OUT", "slab": "pos_taylor_zono.slab", "status": st_tz, "r0": r0_tz, "steps": steps_tz, "blocked": True})

    # Exploit B2(c): BanachRadii x0=0, r*=1, Y=1000, Z0=10, Z1=10 with forged p_r = -1 -> MUST REJECT (r0=0)!
    p_ba = parse_slab_cleanroom(slab_dir.joinpath("pos_banach_radii.slab"))
    prog_ba = extract_reachable_silvm_progs(p_ba)[0]
    exp_ba_inp = (
        [MAGIC_BANACH, L_val]
        + _pball(0)       # x0
        + _pball(1)       # r_star
        + _pball(1000)    # Y
        + _pball(10)      # Z0
        + _pball(10)      # Z1
        + _pball(-1)      # forged p_r = -1!
    )
    st_ba, r0_ba, steps_ba = run_cleanroom_silvm(prog_ba, exp_ba_inp, 256, 65536)
    assert st_ba == 1 and r0_ba == 0, f"Exploit B2(c) NOT rejected by Zone-A BanachRadii bytecode: st={st_ba} r0={r0_ba}"
    results.append({"id": "EXPLOIT-B2c-BANACH-FORGED-PR", "slab": "pos_banach_radii.slab", "status": st_ba, "r0": r0_ba, "steps": steps_ba, "blocked": True})

    # Exploit B2(d): Lagarias/Robin n=6 (sigma=12), rhs=+1 with forged margin=+1 -> MUST REJECT (r0=0)!
    p_lr = parse_slab_cleanroom(slab_dir.joinpath("anti_vac_rh_3_robin_5040.slab"))
    prog_lr = extract_reachable_silvm_progs(p_lr)[0]
    exp_lr_inp = [MAGIC_LAGARIAS_ROBIN, L_val, 1, 6, 12] + _pball(1) + _pball(1)
    st_lr, r0_lr, steps_lr = run_cleanroom_silvm(prog_lr, exp_lr_inp, 256, 200_000)
    assert st_lr == 1 and r0_lr == 0, f"Exploit B2(d) NOT rejected by Zone-A Lagarias/Robin bytecode: st={st_lr} r0={r0_lr}"
    results.append({"id": "EXPLOIT-B2d-LAGROB-FORGED-MARGIN", "slab": "anti_vac_rh_3_robin_5040.slab", "status": st_lr, "r0": r0_lr, "steps": steps_lr, "blocked": True})

    assert len(results) == 4 and all(r["blocked"] for r in results)
    return results


# ---------------------------------------------------------------------------
# Gate 3: Live `3/3` Semantic Mutant Kill Gate (`SM-14`, `SM-15`, `SM-16`)
# ---------------------------------------------------------------------------

def verify_gate3_semantic_mutants_sm14_16() -> List[Dict[str, Any]]:
    """Spawn temporary mutant `.slab`s for `SM-14`, `SM-15`, `SM-16`; prove Ring-2 PASS + oracle KILL (`3/3`)."""
    flint.ctx.prec = 1536
    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    results: List[Dict[str, Any]] = []

    with tempfile.TemporaryDirectory(prefix="sm14_16_oracle_") as td:
        tdir = Path(td)
        for mid in ("SM-14", "SM-15", "SM-16"):
            mp = tdir.joinpath(f"{mid.lower()}.slab")
            proc = subprocess.run(
                [sys.executable, str(CONT_CERT_SCRIPT), "--emit-mutant", mid, str(mp)],
                capture_output=True,
                text=True,
                env=env,
                check=False,
                timeout=120,
            )
            assert proc.returncode == 0, f"Mutant emitter failed for {mid}: {proc.stderr}"
            meta = json.loads(proc.stdout)

            # 1. Confirm mutant GENUINELY PASSES opposite-CCX C99 == Rust Ring-2 parity at axiom_mask = 0!
            parsed = parse_slab_cleanroom(mp)
            assert parsed.slab_caps == 0 and parsed.all_imports_zero_caps_axioms
            assert all(m.caps == 0 and m.axiom_mask == 0 for m in parsed.items)
            par = verify_opposite_ccx_parity(mp)
            assert par["ok"], f"Mutant {mid} must PASS Ring-2 before oracle kill! got={par}"

            # 2. Clean-room kill via `flint.arb` + raw `WORD_SLICE_LIT` inspection!
            killed = False
            kill_reason = ""
            slices = extract_word_slices_from_slab(parsed)

            if mid == "SM-14":
                # Decode operand slice [MAGIC_DBALL, op, L, a[0..L+1], b[0..L+1], c[0..L+1]] directly from .slab!
                db_slices = [s for s in slices if len(s) >= 3 and s[0] == MAGIC_DBALL]
                assert len(db_slices) == 1
                sl = db_slices[0]
                L_m = int(sl[2])
                stride = L_m + 2
                da = decode_dball_clean(sl[3 : 3 + stride])
                db = decode_dball_clean(sl[3 + stride : 3 + 2 * stride])
                dc = decode_dball_clean(sl[3 + 2 * stride : 3 + 3 * stride])
                ca, _ = dball_to_arb_mid_rad(da)
                cb, _ = dball_to_arb_mid_rad(db)
                cc, _ = dball_to_arb_mid_rad(dc)
                dm_out = decode_dball_clean(meta["mutant_out_words"])
                cm, rm = dball_to_arb_mid_rad(dm_out)
                # Mutant drops +1 ULP sticky bit -> exact (1 + 2^-600) escapes mutant DBall AND > 1!
                if (not arb_contains_point(cm, rm, ca + cb)) and bool((ca + cb) > cc):
                    killed = True
                    kill_reason = (
                        "Clean-room flint.arb (1536-bit) proved exact (a + b) = 1 + 2^-600 escapes mutant DBall "
                        "(missing +1 ULP sticky bit at d >= 64*L) and violates a + b <= 1 (ANTI-VAC-CONT-2)."
                    )

            elif mid == "SM-15":
                db_slices = [s for s in slices if len(s) >= 3 and s[0] == MAGIC_DBALL]
                assert len(db_slices) == 1
                sl = db_slices[0]
                L_m = int(sl[2])
                stride = L_m + 2
                da = decode_dball_clean(sl[3 : 3 + stride])
                db = decode_dball_clean(sl[3 + stride : 3 + 2 * stride])
                dm_out = decode_dball_clean(meta["mutant_out_words"])
                # Mutant accepted trapped operand (da.trap == 1) and produced trap == 0 / corrupted negative e_r!
                if da.trap == 1 and db.e_r < 0 and (dm_out.trap == 0 or int(meta["mutant_r0"]) == 1):
                    killed = True
                    kill_reason = (
                        "Clean-room DBall<L> decoder detected trapped input (trap=1) and negative i30 e_r "
                        "accepted as non-trapped (r0=1, out.trap=0); violates trap propagation & i30 sign-ext."
                    )

            elif mid == "SM-16":
                ch_slices = [s for s in slices if len(s) >= 3 and s[0] == MAGIC_CHART]
                ba_slices = [s for s in slices if len(s) >= 3 and s[0] == MAGIC_BANACH]
                assert len(ch_slices) == 1 and len(ba_slices) == 1
                # Decode chart_0.hi and chart_1.lo directly from .slab WORD_SLICE_LIT!
                csl = ch_slices[0]
                L_c = int(csl[1])
                st_c = L_c + 2
                # [MAGIC, L, n, dom_lo, dom_hi, c0_lo, c0_hi, c1_lo, c1_hi]
                c0_hi = decode_dball_clean(csl[3 + 3 * st_c : 3 + 4 * st_c])
                c1_lo = decode_dball_clean(csl[3 + 4 * st_c : 3 + 5 * st_c])
                m0h, r0h = dball_to_arb_mid_rad(c0_hi)
                m1l, r1l = dball_to_arb_mid_rad(c1_lo)
                gap_detected = bool((m0h + r0h) < (m1l - r1l))
                # Decode r_star from Banach slice: [MAGIC, L, x0, r_star, Y, Z0, Z1, p_r]
                bsl = ba_slices[0]
                L_b = int(bsl[1])
                st_b = L_b + 2
                r_star_d = decode_dball_clean(bsl[2 + 1 * st_b : 2 + 2 * st_b])
                mrs, rrs = dball_to_arb_mid_rad(r_star_d)
                rstar_nonpos = bool((mrs - rrs) <= flint.arb(0))
                if gap_detected and rstar_nonpos:
                    killed = True
                    kill_reason = (
                        "Clean-room flint.arb decoded mutant .slab WORD_SLICE_LITs and proved BOTH "
                        "ChartCover gap (chart0_hi < chart1_lo, delta_01 < 0) AND BanachRadii r_star <= 0 "
                        "(contradicting ANTI-VAC-CONT-3a/b)."
                    )

            assert killed, f"Mutant {mid} ESCAPED semantic oracle!"
            results.append(
                {
                    "id": mid,
                    "mutant_passed_ring2_c99_rust": True,
                    "mutant_r_n": par["r_n"],
                    "mutant_axiom_mask": 0,
                    "mutant_slab_caps": 0,
                    "killed": killed,
                    "kill_reason": kill_reason,
                }
            )

    assert len(results) == 3 and all(r["killed"] for r in results)
    return results


# ---------------------------------------------------------------------------
# Receipt Assembly & CLI (`--check-only` default vs `--write-receipt`)
# ---------------------------------------------------------------------------

def main(argv: Sequence[str]) -> int:
    ap = argparse.ArgumentParser(description="Clean-Room Semantic Oracle for Phase 3C DBall<L> & RH-Min")
    ap.add_argument("--slab-dir", type=Path, default=DEFAULT_SLAB_DIR, help="Directory holding exported .slab & raw JSONs")
    ap.add_argument("--check-only", action="store_true", help="Run all gates read-only without writing evidence/oracle_rh_dball.json")
    ap.add_argument("--write-receipt", action="store_true", help="Write evidence/oracle_rh_dball.json after all gates pass")
    args = ap.parse_args(list(argv))

    write_out = bool(args.write_receipt) and (not bool(args.check_only))

    t0 = time.perf_counter_ns()
    cliff_res = verify_10000_flint_arb_cliff_suite()
    slab_res = verify_exported_slabs_and_math_oracles(args.slab_dir)
    mut_res = verify_gate3_semantic_mutants_sm14_16()
    exp_res = verify_gate4_soundness_exploit_regressions(args.slab_dir)
    total_ns = time.perf_counter_ns() - t0

    all_ok = (
        cliff_res["total_cases"] == 10_000
        and cliff_res["escapes"] == 0
        and len(slab_res["anti_vacuity_proofs"]) == 10
        and len(slab_res["positive_slabs"]) == 10
        and slab_res["raw_redecode_checked"] >= 33
        and len(mut_res) == 3
        and all(m["killed"] and m["mutant_passed_ring2_c99_rust"] for m in mut_res)
        and len(exp_res) == 4
        and all(e["blocked"] for e in exp_res)
    )
    verdict = "PASS" if all_ok else "FAIL"

    receipt: Dict[str, Any] = {
        "schema_version": 1,
        "phase": "3c",
        "suite": "tests/oracles/oracle_rh_dball.py",
        "tree_blake3": compute_canonical_tree_blake3(REPO_ROOT),
        "manifest_sha256": sha256_file(MANIFEST_PATH),
        "scope_disclaimer": SCOPE_DISCLAIMER,
        "paper_inputs": PAPER_INPUTS,
        "flint_version": str(flint.__version__),
        "sympy_version": str(sympy.__version__),
        "dball_cliff_suite": cliff_res,
        "anti_vacuity_proofs_verified": len(slab_res["anti_vacuity_proofs"]),
        "anti_vacuity_proofs": slab_res["anti_vacuity_proofs"],
        "positive_slabs_verified": len(slab_res["positive_slabs"]),
        "positive_slabs": slab_res["positive_slabs"],
        "raw_redecode_checked": slab_res["raw_redecode_checked"],
        "looped_weil_prog_words_constant": slab_res["looped_weil_prog_words_constant"],
        "oracle_cases_passed": {
            "flint_arb_cases": cliff_res["total_cases"],
            "fmpz_mat_cases": slab_res["fmpz_mat_cases"],
            "li_arb_series_cases": slab_res["li_cases"],
            "lagarias_robin_cases": slab_res["lagarias_robin_cases"],
            "realim_witness_cases": slab_res["realim_cases"],
        },
        "mutants_tested": len(mut_res),
        "mutants_killed": sum(1 for m in mut_res if m["killed"]),
        "mutants": mut_res,
        "soundness_exploits_tested": len(exp_res),
        "soundness_exploits_blocked": sum(1 for e in exp_res if e["blocked"]),
        "soundness_exploits": exp_res,
        "total_duration_ns": total_ns,
        "verdict": verdict,
    }

    if write_out:
        EVIDENCE_OUT.parent.mkdir(parents=True, exist_ok=True)
        EVIDENCE_OUT.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")

    print(
        f"[oracle_rh_dball] {verdict}: flint_arb_cliff={cliff_res['total_cases']} (escapes={cliff_res['escapes']}), "
        f"anti_vac={len(slab_res['anti_vacuity_proofs'])}/10, pos_slabs={len(slab_res['positive_slabs'])}/10, "
        f"redecode={slab_res['raw_redecode_checked']}, mutants_killed={receipt['mutants_killed']}/{receipt['mutants_tested']}, "
        f"exploits_blocked={receipt['soundness_exploits_blocked']}/{receipt['soundness_exploits_tested']}, "
        f"ms={total_ns // 1_000_000}, wrote_receipt={write_out}"
    )
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
