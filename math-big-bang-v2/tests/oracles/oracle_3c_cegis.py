r"""Clean-Room Off-Cert-Plane Semantic Oracle & Anti-Vacuity Gate for Phase 3C (`IW-CEGIS-EG` & `IM-CO-CEGIS`).

Spec: `spec/CEGIS_COINDUCTION_3C.md`, `spec/SEMANTIC_ORACLE_GATE.md` (§§3.5, 4: `IM-NEG-1..4`, `SM-17`, `SM-18`).

Strict Isolation Law:
  - Runs strictly OFF the Cert Plane (`tests/oracles/`).
  - ZERO imports from `units/`, `kernels/`, `atlas/`, `proposers/`, `bench/`, `check/`,
    `crates/`, `verify_v3`, or `gpu_runtime`! Uses ONLY Python standard library + live host
    binaries (`siv3_check_gcc_o2.exe`, `siv3.exe`) + isolated subprocess mutant emitter.
  - Strictly ZERO floats, ZERO `/` float division, and ZERO float-formatted metric strings.

Gates Enforced:
  1. Gate 1 — Mandatory Ring-2 Anti-Vacuity Proofs (7 `.slab`s at `axiom_mask = 0x0000`, `caps = 0`,
     live opposite-CCX `C99 == Rust` `R_N` parity, syntactic `Pi (_ : A), Empty`, `dead_slices == 0`,
     exact mathematical failure classification):
     - `anti_vac_iw_listb_noncomm.slab`
     - `anti_vac_iw_binnat_carry.slab`
     - `anti_vac_im_neg_1_bad_c0.slab`       (`IM-NEG-1`: `c_0 = 1`, false `0 = 1`)
     - `anti_vac_im_neg_2a_msb_on_lsb.slab`  (`IM-NEG-2a`: MSB rule on LSB 2-adic witness)
     - `anti_vac_im_neg_2b_lsb_on_msb.slab`  (`IM-NEG-2b`: LSB rule on MSB signed-digit witness)
     - `anti_vac_im_neg_3_wrapped_tail.slab` (`IM-NEG-3`: `DEF`-wrapped `TAIL` hiding unguarded `COIH`)
     - `anti_vac_im_neg_4_apartness_p2.slab` (`IM-NEG-4`: `|P_k| = 2` non-apartness)
  2. Gate 2 — Clean-Room SLIR-v3 Zone-A Parser, Transitive DAG-Reachability (`dead_slices == 0`,
     `unreferenced_arena_words == 0`), Closed Root-AST Audit (ZERO `OP_PI` domains on closed positive
     theorems, ZERO dummy `IdF x x` items), Direct Zone-A `WORD_SLICE_LIT` Re-Decoding (`IWSEMSIG`,
     `IMBISIM1`, `IMCOIH31`, `IMAPR31` — ZERO sidecar reliance!), and opposite-CCX Ring-2 parity across
     ALL 16 Phase 3C CEGIS/Coinduction `.slab`s (6 `IW-CEGIS-EG` + 10 `IM-CO-CEGIS`).
  3. Gate 2B — Clean-Room Spec-Only `SilVM-0` Live Adversarial Exploit Probes directly on extracted
     Zone-A bytecode from verified slabs (`13` live exploit probes covering `IM-NEG-1..4`, carry
     overflow, dead-end states, `|F| > 64`, 2-hop chained `DEF` wrappers, cyclic `DEF`s, invalid
     signed digits, tight `|P_2| = 3` acceptance boundary, and forged `IWSEMSIG` fuel-overflow collisions).
  4. Gate 2C — Live 1-Bit Zone-A Tamper Rejection Tests proving both `C99` and `Rust` reject tampered slabs.
  5. Gate 3 — Live `2/2` Semantic Mutant Kill Gate (`SM-17` & `SM-18`, `SEMANTIC_ORACLE_GATE.md` §4):
     Each mutant builds a live `.slab` in an isolated subprocess, GENUINELY PASSES live opposite-CCX
     `C99 == Rust` Ring-2 `R_N` parity at `axiom_mask = 0x0000`, `caps = 0`, and is KILLED (`2 / 2`)
     by BOTH clean-room Zone-A payload decoding AND live `SilVM-0` exploit probing on extracted Zone-A
     bytecode!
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
DEFAULT_SLAB_DIR: Path = Path(r"E:\math-big-bang-v2\phase3c_cegis")
EVIDENCE_OUT: Path = REPO_ROOT.joinpath("evidence", "oracle_3c_cegis.json")
MANIFEST_PATH: Path = Path(r"E:\math-big-bang-v2\bench_corpus\MANIFEST.sha256")
C99_BIN: Path = Path(r"E:\math-big-bang-v2\bin\c99\siv3_check_gcc_o2.exe")
RUST_BIN: Path = Path(r"E:\math-big-bang-v2\cargo-target\release\siv3.exe")
MUTANT_EMITTER_SCRIPT: Path = REPO_ROOT.joinpath("units", "cegis", "im_co_cegis.py")

IWSEMSIG_MAGIC: int = 0x495753454D534947  # "IWSEMSIG"
IMBISIM1_MAGIC: int = 0x494D424953494D31  # "IMBISIM1"
IMCOIH31_MAGIC: int = 0x494D434F49483331  # "IMCOIH31"
IMAPR31_MAGIC: int = 0x494D415052333100   # "IMAPR31\0"

MODE_MSB: int = 0
MODE_LSB: int = 1
MAX_FRONTIER_STATES: int = 64
MAX_FRONTIER_TRANS: int = 256
MAX_RADIX: int = 16
MAX_CARRY_BOUND: int = 64

COP_VAR: int = 0
COP_CONST: int = 1
COP_CONS: int = 2
COP_TAIL: int = 3
COP_HEAD: int = 4
COP_COIH: int = 5
COP_DEF_REF: int = 6
COIH_INF: int = 1_000_000

MASK64: int = (1 << 64) - 1
MASK38: int = (1 << 38) - 1

SCOPE_DISCLAIMER: str = (
    "Clean-room off-Cert-Plane semantic oracle receipt for Phase 3C Wave 2 "
    "(IW-CEGIS-EG inductive dominoes and predicative IM-CO-CEGIS coinductive bisimulation). "
    "Every certified claim holds strictly for the formalized Module-A finite inductive/coinductive "
    "theorems, bounded lag-invariant bisimulation frontiers (|F| <= 64), unfolded-DEF causal COIH "
    "specs, signed-digit apartness witnesses (|P_k| >= 3), and 64-witness IW-SemSig fuel-masking "
    "tables checked directly from Zone-A binary .slab payloads. Finite witnesses and GPU screening "
    "never prove universal statements by themselves; all universal claims are certified exclusively "
    "by Ring-2 opposite-CCX Module-A proofs at axiom_mask = 0x0000, caps = 0. "
    "This artifact does NOT claim a proof of RH or any open millenium problem."
)

PAPER_INPUTS: List[Dict[str, str]] = [
    {
        "id": "HEDBERG-1998",
        "citation": "M. Hedberg (1998), A coherence theorem for Martin-Loef's type theory, J. Funct. Program. 8(4), 413-436",
    },
    {
        "id": "MCBRIDE-1999",
        "citation": "C. McBride (1999), Dependently Typed Functional Programs and their Proofs (Fording for indexed inductive families), PhD Thesis, Univ. of Edinburgh",
    },
    {
        "id": "BUNDY-1993",
        "citation": "A. Bundy, A. Stevens, F. van Harmelen, A. Ireland, A. Smaill (1993), Rippling: A heuristic for guiding inductive proofs, Artif. Intell. 62(2), 185-253",
    },
    {
        "id": "POUS-2016",
        "citation": "D. Pous (2016), Coinduction All the Way Up, LICS 2016, 307-316 (replaced here by strictly predicative Nat-iterated Module-A causal combinators; no impredicative join used)",
    },
    {
        "id": "AVIZIENIS-1961",
        "citation": "A. Avizienis (1961), Signed-digit number representations for fast parallel arithmetic, IRE Trans. Electron. Comput. EC-10(3), 389-400",
    },
    {
        "id": "COCKETT-2001",
        "citation": "J. R. B. Cockett (2001), Deforestation, program transformation, and cut-elimination (MSB/LSB stream transducers and signed-digit apartness threshold |P_k| >= 3)",
    },
]

# Expected 16 Phase 3C CEGIS & Coinduction `.slab` files
EXPECTED_POSITIVE_SLABS: Tuple[str, ...] = (
    "iw_listb_inductive_laws.slab",
    "iw_binnat_carry_laws.slab",
    "iw_vec_fording_hedberg.slab",
    "iw_cegis_semsig_witness.slab",
    "pos_im_msb_signed_digit.slab",
    "pos_im_lsb_2adic_carry_save.slab",
    "pos_im_causal_combinator_bisim.slab",
    "pos_im_coih_guarded.slab",
    "pos_im_apartness_p3.slab",
)

EXPECTED_ANTI_VAC_SLABS: Tuple[Tuple[str, str], ...] = (
    ("anti_vac_iw_listb_noncomm.slab", "pure_mod_a_pi_empty"),
    ("anti_vac_iw_binnat_carry.slab", "pure_mod_a_pi_empty"),
    ("anti_vac_im_neg_1_bad_c0.slab", "IM-NEG-1"),
    ("anti_vac_im_neg_2a_msb_on_lsb.slab", "IM-NEG-2a"),
    ("anti_vac_im_neg_2b_lsb_on_msb.slab", "IM-NEG-2b"),
    ("anti_vac_im_neg_3_wrapped_tail.slab", "IM-NEG-3"),
    ("anti_vac_im_neg_4_apartness_p2.slab", "IM-NEG-4"),
)


def _u64_to_i64(w: int) -> int:
    u = int(w) & MASK64
    return u - (1 << 64) if (u & (1 << 63)) else u


def _i64_to_u64(v: int) -> int:
    return int(v) & MASK64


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


# ---------------------------------------------------------------------------
# Clean-Room Spec-Only SLIR-v3 `.slab` Zone-A Parser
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


# ---------------------------------------------------------------------------
# Transitive DAG Reachability, Closed Root-AST Audit, & OP_VM_RUN Extraction
# ---------------------------------------------------------------------------

def analyze_slab_word_slice_reachability(parsed: ParsedSlab) -> Dict[str, Any]:
    """Transitive DAG reachability walk from ALL item roots (`type_root`, `body_root`) through all imports."""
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
        k_fn, fn_nodes, fn_nd, _ = _resolve_term_ref(parsed, nodes, nd.children[0], depth + 1)
        if k_fn == "NODE" and fn_nd is not None and fn_nd.op == 0x05 and len(fn_nd.children) == 2:
            return _resolve_term_ref(parsed, fn_nodes, fn_nd.children[1], depth + 1)
    return ("NODE", nodes, nd, 0)


def is_dummy_reflexive_idf(parsed: ParsedSlab, item: ParsedItem) -> bool:
    """Detect dummy theorems like `IdF A x x` or `forall ..., IdF A x x`."""
    cur_nodes = item.nodes
    kind, r_nodes, r_nd, _ = _resolve_node(parsed, cur_nodes, cur_nodes[item.type_root], 0)
    steps = 0
    while steps < 16 and kind == "NODE" and r_nd is not None and r_nd.op == 0x04 and len(r_nd.children) == 2:
        kind, r_nodes, r_nd, _ = _resolve_term_ref(parsed, r_nodes, r_nd.children[1], 0)
        steps += 1
    if kind == "NODE" and r_nd is not None and r_nd.op == 0x28 and len(r_nd.children) == 3:
        if r_nd.children[1] == r_nd.children[2]:
            return True
    return False


def has_any_outer_pi_domain(parsed: ParsedSlab, item: ParsedItem) -> bool:
    """Return True iff ANY outer `OP_PI` binder in `item.type_root` has a domain resolving to `OP_PI`.

    Catches BOTH leading `OP_PI(dom=OP_PI)` AND permuted/moved undischarged step hypotheses!
    """
    cur_nodes = item.nodes
    kind, r_nodes, r_nd, _ = _resolve_node(parsed, cur_nodes, cur_nodes[item.type_root], 0)
    steps = 0
    while steps < 24 and kind == "NODE" and r_nd is not None and r_nd.op == 0x04 and len(r_nd.children) == 2:
        dk, _dn, dnd, _ = _resolve_term_ref(parsed, r_nodes, r_nd.children[0], 0)
        if dk == "NODE" and dnd is not None and dnd.op == 0x04:
            return True
        kind, r_nodes, r_nd, _ = _resolve_term_ref(parsed, r_nodes, r_nd.children[1], 0)
        steps += 1
    return False


def is_syntactic_pi_to_empty(item: ParsedItem) -> bool:
    """Assert `item.type_root` is syntactically `Pi (_ : A), Empty`."""
    node = item.nodes[item.type_root]
    if node.op != 0x04 or len(node.children) != 2:
        return False
    cod_ref = node.children[1]
    tag = cod_ref & 3
    val = cod_ref >> 2
    if tag == 3 and val == 1:
        return True
    if tag == 0 and val < len(item.nodes) and item.nodes[val].op == 0x11:
        return True
    return False


def _resolve_word_slice_ref(
    parsed: ParsedSlab, nodes: Tuple[ParsedNode, ...], ref: int
) -> Optional[Tuple[int, ...]]:
    kind, _rn, rnd, _ = _resolve_term_ref(parsed, nodes, ref, 0)
    if kind == "NODE" and rnd is not None and rnd.op == 0x33:
        w_off, w_len = rnd.payload
        return parsed.word_slice_arena[int(w_off) : int(w_off) + int(w_len)]
    return None


def _resolve_word64_lit_ref(
    parsed: ParsedSlab, nodes: Tuple[ParsedNode, ...], ref: int
) -> Optional[int]:
    kind, _rn, rnd, _ = _resolve_term_ref(parsed, nodes, ref, 0)
    if kind == "NODE" and rnd is not None and rnd.op == 0x31:
        return int(rnd.payload)
    return None


class ExtractedVmRun(NamedTuple):
    item_idx: int
    prog_words: Tuple[int, ...]
    data_words: Tuple[int, ...]
    mem_len: int
    fuel: int


def _resolve_vm_state_mem_len(
    parsed: ParsedSlab, nodes: Tuple[ParsedNode, ...], ref: int
) -> Optional[int]:
    """Extract initial memory slice length from `OP_VM_STATE_MK (0x35)` child 18."""
    kind, r_nodes, r_nd, _ = _resolve_term_ref(parsed, nodes, ref, 0)
    if kind != "NODE" or r_nd is None or r_nd.op != 0x35 or len(r_nd.children) != 19:
        return None
    mem_ref = r_nd.children[18]
    mk, m_nodes, m_nd, _ = _resolve_term_ref(parsed, r_nodes, mem_ref, 0)
    if mk != "NODE" or m_nd is None:
        return None
    if m_nd.op == 0x33:
        return int(m_nd.payload[1])
    if m_nd.op == 0x50 and len(m_nd.children) == 1:
        return _resolve_word64_lit_ref(parsed, m_nodes, m_nd.children[0])
    return None


def extract_vm_runs_from_slab(parsed: ParsedSlab) -> List[ExtractedVmRun]:
    """Extract all reachable `OP_SILVM_EXEC` (`0x52`) invocations directly from Zone-A DAGs."""
    runs: List[ExtractedVmRun] = []
    for mi, m in enumerate(parsed.items):
        seen_local: Dict[int, bool] = {}
        stack: List[int] = [m.type_root, m.body_root]
        while stack:
            ni = stack.pop()
            if ni in seen_local or not (0 <= ni < len(m.nodes)):
                continue
            seen_local[ni] = True
            nd = m.nodes[ni]
            if nd.op == 0x52 and len(nd.children) == 4:
                # OP_SILVM_EXEC(prog, inp, st, gas)
                pw = _resolve_word_slice_ref(parsed, m.nodes, nd.children[0])
                dw = _resolve_word_slice_ref(parsed, m.nodes, nd.children[1])
                ml = _resolve_vm_state_mem_len(parsed, m.nodes, nd.children[2])
                fl = _resolve_word64_lit_ref(parsed, m.nodes, nd.children[3])
                if pw is not None and dw is not None and ml is not None and fl is not None:
                    runs.append(ExtractedVmRun(mi, pw, dw, ml, fl))
            for ref in nd.children:
                if (ref & 3) == 0:
                    val = ref >> 2
                    if val not in seen_local:
                        stack.append(val)
    return runs


# ---------------------------------------------------------------------------
# Clean-Room Spec-Only `SilVM-0` Interpreter (`spec/2LTT-SILICON-A.md` §8)
# ---------------------------------------------------------------------------

_SILVM_UNUSED_MASKS: Tuple[int, ...] = (
    0x0000_003F_FFFF_FFFF,  # 0 ADD_CARRY
    0x0000_003F_FFFF_FFFF,  # 1 SUB_BORROW
    0x0000_03FF_FFFF_FFFF,  # 2 MUL_WIDE
    0x0000_03FF_FFFF_FFFF,  # 3 CLMUL_WIDE
    0x003C_3FFF_FFFF_FFFF,  # 4 CLZ64
    0x003C_03FF_FFFF_FFFF,  # 5 SHL
    0x003C_03FF_FFFF_FFFF,  # 6 SHR
    0x003C_03FF_FFFF_FFFF,  # 7 AND
    0x003C_03FF_FFFF_FFFF,  # 8 OR
    0x003C_03FF_FFFF_FFFF,  # 9 XOR
    0x003C_003F_FFFF_FFFF,  # 10 CMOV
    0x003C_03FF_FFFF_FFFF,  # 11 EQ
    0x003C_03FF_FFFF_FFFF,  # 12 LT
    0x003C_3FFF_FFFF_FFFF,  # 13 LOAD_IN
    0x003C_3FFF_FFFF_FFFF,  # 14 LOAD_MEM
    0x03FC_03FF_FFFF_FFFF,  # 15 STORE_MEM
    0x003F_FFFF_FFFF_FFFF,  # 16 LEN_IN
    0x003F_FFFF_FFFF_FFFF,  # 17 LEN_MEM
    0x003F_FFC0_0000_0000,  # 18 MOVI
    0x03FC_3FC0_0000_0000,  # 19 BR_IF
    0x03FF_FFFF_FFFF_FFFF,  # 20 HALT
)


def silvm0_exec(
    prog: Sequence[int],
    inp: Sequence[int],
    mem_len: int,
    fuel: int,
) -> Tuple[int, int, int]:
    """Clean-room `SilVM-0` interpreter returning `(status, r0, steps)`.

    status: 0 = running (out of fuel), 1 = HALT_OK, 2 = TRAP.
    """
    plen = len(prog)
    ilen = len(inp)
    regs = [0] * 16
    mem = [0] * mem_len
    pc = 0
    status = 0
    steps = 0

    while steps < fuel and status == 0:
        if pc >= plen:
            status = 2
            break
        inst = prog[pc] & MASK64
        op = (inst >> 58) & 0x3F
        if op >= 21 or (inst & _SILVM_UNUSED_MASKS[op]) != 0:
            status = 2
            break
        rd1 = (inst >> 54) & 0xF
        rd2 = (inst >> 50) & 0xF
        rs1 = (inst >> 46) & 0xF
        rs2 = (inst >> 42) & 0xF
        rs3 = (inst >> 38) & 0xF
        imm = inst & MASK38
        steps += 1
        next_pc = pc + 1

        if op == 0:  # ADD_CARRY
            a = regs[rs1]
            b = regs[rs2]
            c = regs[rs3] & 1
            tot = a + b + c
            regs[rd1] = tot & MASK64
            regs[rd2] = (tot >> 64) & 1
        elif op == 1:  # SUB_BORROW
            a = regs[rs1]
            b = regs[rs2]
            bw = regs[rs3] & 1
            sub = b + bw
            if a < sub:
                regs[rd1] = ((1 << 64) + a - sub) & MASK64
                regs[rd2] = 1
            else:
                regs[rd1] = (a - sub) & MASK64
                regs[rd2] = 0
        elif op == 2:  # MUL_WIDE
            prod = regs[rs1] * regs[rs2]
            regs[rd1] = prod & MASK64
            regs[rd2] = (prod >> 64) & MASK64
        elif op == 3:  # CLMUL_WIDE
            a = regs[rs1]
            b = regs[rs2]
            acc = 0
            for bi in range(64):
                if (b >> bi) & 1:
                    acc ^= a << bi
            regs[rd1] = acc & MASK64
            regs[rd2] = (acc >> 64) & MASK64
        elif op == 4:  # CLZ64
            a = regs[rs1]
            regs[rd1] = 64 if a == 0 else (64 - a.bit_length())
        elif op == 5:  # SHL
            s = regs[rs2]
            regs[rd1] = 0 if s >= 64 else ((regs[rs1] << s) & MASK64)
        elif op == 6:  # SHR
            s = regs[rs2]
            regs[rd1] = 0 if s >= 64 else (regs[rs1] >> s)
        elif op == 7:  # AND
            regs[rd1] = regs[rs1] & regs[rs2]
        elif op == 8:  # OR
            regs[rd1] = regs[rs1] | regs[rs2]
        elif op == 9:  # XOR
            regs[rd1] = regs[rs1] ^ regs[rs2]
        elif op == 10:  # CMOV
            regs[rd1] = regs[rs2] if regs[rs1] != 0 else regs[rs3]
        elif op == 11:  # EQ
            regs[rd1] = 1 if regs[rs1] == regs[rs2] else 0
        elif op == 12:  # LT
            regs[rd1] = 1 if regs[rs1] < regs[rs2] else 0
        elif op == 13:  # LOAD_IN
            idx = regs[rs1]
            regs[rd1] = inp[idx] & MASK64 if idx < ilen else 0
        elif op == 14:  # LOAD_MEM
            idx = regs[rs1]
            regs[rd1] = mem[idx] if idx < mem_len else 0
        elif op == 15:  # STORE_MEM
            idx = regs[rs1]
            if idx < mem_len:
                mem[idx] = regs[rs2]
        elif op == 16:  # LEN_IN
            regs[rd1] = ilen
        elif op == 17:  # LEN_MEM
            regs[rd1] = mem_len
        elif op == 18:  # MOVI
            regs[rd1] = imm
        elif op == 19:  # BR_IF
            if regs[rs1] != 0:
                if imm >= plen:
                    status = 2
                    break
                next_pc = imm
        elif op == 20:  # HALT
            status = 1
            break
        pc = next_pc

    return (status, regs[0], steps)


# ---------------------------------------------------------------------------
# Clean-Room Independent Mathematical Decoders (`IWSEMSIG`, `IMBISIM1`, `IMCOIH31`, `IMAPR31`)
# ---------------------------------------------------------------------------

def oracle_decode_iwsemsig(words: Sequence[int]) -> Dict[str, Any]:
    """Independently decode & verify an `IWSEMSIG` Zone-A WordSlice payload.

    Frozen layout (`spec/CEGIS_COINDUCTION_3C.md` §3):
      `[MAGIC, ver=1, family_id, num_pairs, (vl, vr, common, agree, disagree, req, admit)...]`
    """
    if len(words) < 4 or words[0] != IWSEMSIG_MAGIC or words[1] != 1:
        return {"valid": False, "reason": "bad_iwsemsig_header"}
    family_id = int(words[2])
    num_pairs = int(words[3])
    if num_pairs < 1 or len(words) != 4 + 7 * num_pairs:
        return {"valid": False, "reason": f"bad_iwsemsig_len(num_pairs={num_pairs},words={len(words)})"}
    admitted = 0
    truncated_blocked = 0
    disagreed_blocked = 0
    for p in range(num_pairs):
        b = 4 + 7 * p
        vl = int(words[b]) & MASK64
        vr = int(words[b + 1]) & MASK64
        common_rec = int(words[b + 2]) & MASK64
        agree = int(words[b + 3]) & MASK64
        disagree = int(words[b + 4]) & MASK64
        req = int(words[b + 5])
        admit = int(words[b + 6])
        common = vl & vr
        if common_rec != common:
            return {"valid": False, "reason": f"pair_{p}_common_mismatch"}
        if (agree | disagree) != common:
            return {"valid": False, "reason": f"pair_{p}_union_mismatch"}
        if (agree & disagree) != 0:
            return {"valid": False, "reason": f"pair_{p}_overlap_nonzero"}
        if req < 1 or req > 64:
            return {"valid": False, "reason": f"pair_{p}_bad_req({req})"}
        pop = common.bit_count()
        exp_admit = 1 if (disagree == 0 and pop >= req) else 0
        if admit != exp_admit:
            return {
                "valid": False,
                "reason": f"pair_{p}_admit_mismatch(admit={admit},exp={exp_admit},pop={pop},req={req},disagree={disagree:#x})",
            }
        if admit == 1:
            admitted += 1
        elif disagree == 0 and pop < req:
            truncated_blocked += 1
        else:
            disagreed_blocked += 1
    return {
        "valid": True,
        "reason": "ok",
        "num_pairs": num_pairs,
        "family_id": family_id,
        "admitted": admitted,
        "truncated_blocked": truncated_blocked,
        "disagreed_blocked": disagreed_blocked,
    }


def oracle_decode_imbisim1(words: Sequence[int]) -> Dict[str, Any]:
    """Independently decode & verify an `IMBISIM1` Zone-A WordSlice payload."""
    if len(words) < 7 or words[0] != IMBISIM1_MAGIC or words[1] != 1:
        return {"valid": False, "reason": "bad_imbisim1_header"}
    mode = int(words[2])
    r = int(words[3])
    b_bound = int(words[4])
    n_states = int(words[5])
    n_trans = int(words[6])
    if mode not in (MODE_MSB, MODE_LSB):
        return {"valid": False, "reason": f"invalid_mode({mode})"}
    if not (2 <= r <= MAX_RADIX):
        return {"valid": False, "reason": f"radix_oob({r})"}
    if not (1 <= b_bound <= MAX_CARRY_BOUND):
        return {"valid": False, "reason": f"carry_bound_oob({b_bound})"}
    if not (1 <= n_states <= MAX_FRONTIER_STATES):
        return {"valid": False, "reason": f"frontier_states_oob({n_states})"}
    if not (n_states <= n_trans <= MAX_FRONTIER_TRANS):
        return {"valid": False, "reason": f"frontier_trans_oob({n_trans})"}
    if len(words) != 7 + n_states + 4 * n_trans:
        return {"valid": False, "reason": f"word_len_mismatch({len(words)}!={7+n_states+4*n_trans})"}

    carries = [_u64_to_i64(words[7 + q]) for q in range(n_states)]
    if carries[0] != 0:
        return {"valid": False, "reason": f"bad_c0_nonzero(c_0={carries[0]})", "mode": mode, "c_0": carries[0]}
    for q, c in enumerate(carries):
        if abs(c) > b_bound:
            return {"valid": False, "reason": f"carry_oob(q={q},c={c},B={b_bound})", "mode": mode}

    covered = [False] * n_states
    t_off = 7 + n_states
    for t in range(n_trans):
        base = t_off + 4 * t
        q = int(words[base])
        d1 = _u64_to_i64(words[base + 1])
        d2 = _u64_to_i64(words[base + 2])
        q_next = int(words[base + 3])
        if q >= n_states or q_next >= n_states:
            return {"valid": False, "reason": f"state_oob(t={t},q={q},qn={q_next})", "mode": mode}
        if abs(d1) > r or abs(d2) > r:
            return {"valid": False, "reason": f"digit_oob(t={t},d1={d1},d2={d2},r={r})", "mode": mode}
        c_cur = carries[q]
        c_nxt = carries[q_next]
        if mode == MODE_MSB:
            if c_nxt != r * c_cur + d1 - d2:
                return {
                    "valid": False,
                    "reason": f"msb_recurrence_mismatch(t={t},c_next={c_nxt},expected={r*c_cur+d1-d2})",
                    "mode": mode,
                }
        else:
            if d1 + c_cur != d2 + r * c_nxt:
                return {
                    "valid": False,
                    "reason": f"lsb_recurrence_mismatch(t={t},lhs={d1+c_cur},rhs={d2+r*c_nxt})",
                    "mode": mode,
                }
        covered[q] = True

    for q, cov in enumerate(covered):
        if not cov:
            return {"valid": False, "reason": f"uncovered_dead_end_state(q={q})", "mode": mode}

    return {
        "valid": True,
        "reason": "ok",
        "mode": mode,
        "mode_name": "MSB" if mode == MODE_MSB else "LSB",
        "r": r,
        "B": b_bound,
        "n_states": n_states,
        "n_trans": n_trans,
        "c_0": carries[0],
        "carries": carries,
    }


def oracle_decode_imcoih31(words: Sequence[int]) -> Dict[str, Any]:
    """Independently decode & verify an `IMCOIH31` Zone-A WordSlice payload WITH mandatory transparent DEF unfolding.

    Frozen layout (`spec/CEGIS_COINDUCTION_3C.md` §3):
      `[MAGIC, ver=1, num_defs, root_node, num_nodes, def_roots[0..D-1], nodes[0..N-1]]`
    """
    if len(words) < 5 or words[0] != IMCOIH31_MAGIC or words[1] != 1:
        return {"valid": False, "reason": "bad_imcoih31_header"}
    num_defs = int(words[2])
    root_id = int(words[3])
    num_nodes = int(words[4])
    if num_defs > 32 or not (1 <= num_nodes <= 128) or root_id >= num_nodes:
        return {"valid": False, "reason": f"imcoih31_bounds_oob(D={num_defs},root={root_id},N={num_nodes})"}
    if len(words) != 5 + num_defs + num_nodes:
        return {"valid": False, "reason": "imcoih31_len_mismatch"}

    def_roots = [int(words[5 + i]) for i in range(num_defs)]
    for dr in def_roots:
        if dr >= num_nodes:
            return {"valid": False, "reason": "def_root_oob"}

    nodes: List[Tuple[int, int, int]] = []
    for i in range(num_nodes):
        w = int(words[5 + num_defs + i])
        op = w & 0xFF
        a = (w >> 8) & 0xFFFF
        b = (w >> 24) & 0xFFFF
        if op > COP_DEF_REF:
            return {"valid": False, "reason": f"unknown_coih_op({op})"}
        nodes.append((op, a, b))

    # Independent DFS with cycle detection & full transparent DEF unfolding!
    def_state = [0] * num_defs  # 0=unvisited, 1=active, 2=done
    def_delta: List[int] = [COIH_INF] * num_defs

    def _eval_node(nid: int, active_nodes: List[int]) -> Tuple[bool, int, str]:
        if nid >= num_nodes:
            return (False, -COIH_INF, "node_oob")
        if nid in active_nodes:
            return (False, -COIH_INF, "cyclic_node_dag")
        op, a, b = nodes[nid]
        if op in (COP_VAR, COP_CONST):
            return (True, COIH_INF, "ok")
        if op == COP_COIH:
            return (True, 0, "ok")
        nxt_active = active_nodes + [nid]
        if op == COP_CONS:
            ok1, d1, r1 = _eval_node(a, nxt_active)
            if not ok1:
                return (False, -COIH_INF, r1)
            ok2, d2, r2 = _eval_node(b, nxt_active)
            if not ok2:
                return (False, -COIH_INF, r2)
            # Head `a` cannot contain unguarded COIH (no guard on head); tail `b` gets +1 productive guard!
            if d1 < COIH_INF:
                return (False, -COIH_INF, "coih_in_head_arg_of_cons")
            return (True, COIH_INF if d2 >= COIH_INF else d2 + 1, "ok")
        if op == COP_TAIL:
            ok1, d1, r1 = _eval_node(a, nxt_active)
            if not ok1:
                return (False, -COIH_INF, r1)
            return (True, COIH_INF if d1 >= COIH_INF else d1 - 1, "ok")
        if op == COP_HEAD:
            ok1, d1, r1 = _eval_node(a, nxt_active)
            if not ok1:
                return (False, -COIH_INF, r1)
            if d1 < COIH_INF:
                return (False, -COIH_INF, "coih_under_head")
            return (True, COIH_INF, "ok")
        if op == COP_DEF_REF:
            if a >= num_defs:
                return (False, -COIH_INF, "def_id_oob")
            if def_state[a] == 1:
                return (False, -COIH_INF, f"cyclic_def_ref({a})")
            if def_state[a] == 0:
                def_state[a] = 1
                okd, dd, rd = _eval_node(def_roots[a], [])
                if not okd:
                    return (False, -COIH_INF, rd)
                def_delta[a] = dd
                def_state[a] = 2
            ok_arg, d_arg, r_arg = _eval_node(b, nxt_active)
            if not ok_arg:
                return (False, -COIH_INF, r_arg)
            # Unfolded DEF semantics: `def_a(arg)` adds `def_delta[a]` (which captures `TAIL` = -1, `CONS` = +1)
            # when `def_a` body references its parameter `VAR(0)`, or carries `COIH` inside `def_a` itself!
            # Check exact substitution by evaluating `def_roots[a]` with `VAR(0) := b`!
            return _eval_substituted(def_roots[a], b, active_defs={a})
        return (False, -COIH_INF, "invalid_op")

    def _eval_substituted(nid: int, arg_nid: int, active_defs: set[int]) -> Tuple[bool, int, str]:
        op, a, b = nodes[nid]
        if op == COP_VAR:
            if a == 0:
                return _eval_node(arg_nid, [])
            return (True, COIH_INF, "ok")
        if op == COP_CONST:
            return (True, COIH_INF, "ok")
        if op == COP_COIH:
            return (True, 0, "ok")
        if op == COP_CONS:
            ok1, d1, r1 = _eval_substituted(a, arg_nid, active_defs)
            if not ok1:
                return (False, -COIH_INF, r1)
            ok2, d2, r2 = _eval_substituted(b, arg_nid, active_defs)
            if not ok2:
                return (False, -COIH_INF, r2)
            if d1 < COIH_INF:
                return (False, -COIH_INF, "coih_in_head_arg_of_cons")
            return (True, COIH_INF if d2 >= COIH_INF else d2 + 1, "ok")
        if op == COP_TAIL:
            ok1, d1, r1 = _eval_substituted(a, arg_nid, active_defs)
            if not ok1:
                return (False, -COIH_INF, r1)
            return (True, COIH_INF if d1 >= COIH_INF else d1 - 1, "ok")
        if op == COP_HEAD:
            ok1, d1, r1 = _eval_substituted(a, arg_nid, active_defs)
            if not ok1:
                return (False, -COIH_INF, r1)
            if d1 < COIH_INF:
                return (False, -COIH_INF, "coih_under_head")
            return (True, COIH_INF, "ok")
        if op == COP_DEF_REF:
            if a >= num_defs or a in active_defs:
                return (False, -COIH_INF, f"cyclic_or_oob_def({a})")
            # Substitute `b` under current `arg_nid` first by checking whether `b` is VAR(0) or a node
            # Build nested substitution closure:
            return _eval_nested_def(def_roots[a], b, arg_nid, active_defs | {a})
        return (False, -COIH_INF, "invalid_op")

    def _eval_nested_def(
        inner_nid: int, outer_arg_expr: int, outer_param_nid: int, active_defs: set[int]
    ) -> Tuple[bool, int, str]:
        op, a, b = nodes[inner_nid]
        if op == COP_VAR:
            if a == 0:
                return _eval_substituted(outer_arg_expr, outer_param_nid, active_defs)
            return (True, COIH_INF, "ok")
        if op == COP_CONST:
            return (True, COIH_INF, "ok")
        if op == COP_COIH:
            return (True, 0, "ok")
        if op == COP_CONS:
            ok1, d1, r1 = _eval_nested_def(a, outer_arg_expr, outer_param_nid, active_defs)
            if not ok1:
                return (False, -COIH_INF, r1)
            ok2, d2, r2 = _eval_nested_def(b, outer_arg_expr, outer_param_nid, active_defs)
            if not ok2:
                return (False, -COIH_INF, r2)
            if d1 < COIH_INF:
                return (False, -COIH_INF, "coih_in_head_arg_of_cons")
            return (True, COIH_INF if d2 >= COIH_INF else d2 + 1, "ok")
        if op == COP_TAIL:
            ok1, d1, r1 = _eval_nested_def(a, outer_arg_expr, outer_param_nid, active_defs)
            if not ok1:
                return (False, -COIH_INF, r1)
            return (True, COIH_INF if d1 >= COIH_INF else d1 - 1, "ok")
        if op == COP_HEAD:
            ok1, d1, r1 = _eval_nested_def(a, outer_arg_expr, outer_param_nid, active_defs)
            if not ok1:
                return (False, -COIH_INF, r1)
            if d1 < COIH_INF:
                return (False, -COIH_INF, "coih_under_head")
            return (True, COIH_INF, "ok")
        if op == COP_DEF_REF:
            if a >= num_defs or a in active_defs:
                return (False, -COIH_INF, f"cyclic_or_oob_def({a})")
            # Compute net depth shift of inner DEF `a` applied to `b`
            ok_b, db, rb = _eval_nested_def(b, outer_arg_expr, outer_param_nid, active_defs)
            if not ok_b:
                return (False, -COIH_INF, rb)
            ok_d, dd, rd = _eval_node(def_roots[a], [])
            if not ok_d:
                return (False, -COIH_INF, rd)
            # Compute parameter shift of def `a` (how much depth `VAR(0)` receives inside `def_roots[a]`)
            ok_s, shift_a = _param_shift(def_roots[a], active_defs | {a})
            if not ok_s:
                return (False, -COIH_INF, "coih_or_head_in_def")
            cand_arg = COIH_INF if (db >= COIH_INF or shift_a >= COIH_INF) else (db + shift_a)
            return (True, min(dd, cand_arg), "ok")
        return (False, -COIH_INF, "invalid_op")

    def _param_shift(nid: int, active_defs: set[int]) -> Tuple[bool, int]:
        op, a, b = nodes[nid]
        if op == COP_VAR:
            return (True, 0 if a == 0 else COIH_INF)
        if op in (COP_CONST, COP_COIH):
            return (True, COIH_INF)
        if op == COP_CONS:
            ok1, s1 = _param_shift(a, active_defs)
            ok2, s2 = _param_shift(b, active_defs)
            if not ok1 or not ok2 or s1 < COIH_INF:
                return (False, -COIH_INF)
            return (True, COIH_INF if s2 >= COIH_INF else s2 + 1)
        if op == COP_TAIL:
            ok1, s1 = _param_shift(a, active_defs)
            if not ok1:
                return (False, -COIH_INF)
            return (True, COIH_INF if s1 >= COIH_INF else s1 - 1)
        if op == COP_HEAD:
            ok1, s1 = _param_shift(a, active_defs)
            if not ok1 or s1 < COIH_INF:
                return (False, -COIH_INF)
            return (True, COIH_INF)
        if op == COP_DEF_REF:
            if a >= num_defs or a in active_defs:
                return (False, -COIH_INF)
            ok1, s1 = _param_shift(def_roots[a], active_defs | {a})
            ok2, s2 = _param_shift(b, active_defs)
            if not ok1 or not ok2:
                return (False, -COIH_INF)
            if s1 >= COIH_INF or s2 >= COIH_INF:
                return (True, COIH_INF)
            return (True, s1 + s2)
        return (False, -COIH_INF)

    ok, min_depth, reason = _eval_node(root_id, [])
    if not ok:
        return {"valid": False, "reason": reason, "min_coih_depth": min_depth}
    if min_depth < 1:
        return {
            "valid": False,
            "reason": f"coih_unguarded_depth_lt_1(min_depth={min_depth})",
            "min_coih_depth": min_depth,
        }
    return {
        "valid": True,
        "reason": "ok",
        "num_defs": num_defs,
        "num_nodes": num_nodes,
        "min_coih_depth": min_depth,
    }


def oracle_decode_imapr31(words: Sequence[int]) -> Dict[str, Any]:
    """Independently decode & verify an `IMAPR31` Zone-A signed-digit apartness payload (`|P_k| >= 3`).

    Frozen layout (`spec/CEGIS_COINDUCTION_3C.md` §3):
      `[MAGIC, ver=1, r=2, prefix_len, d1[0..k-1](i64), d2[0..k-1](i64)]`
    """
    if len(words) < 4 or words[0] != IMAPR31_MAGIC or words[1] != 1:
        return {"valid": False, "reason": "bad_imapr31_header"}
    radix = int(words[2])
    k = int(words[3])
    if radix != 2 or not (1 <= k <= 48) or len(words) != 4 + 2 * k:
        return {"valid": False, "reason": f"bad_imapr31_bounds(r={radix},k={k},words={len(words)})"}
    d1 = [_u64_to_i64(words[4 + j]) for j in range(k)]
    d2 = [_u64_to_i64(words[4 + k + j]) for j in range(k)]
    for j in range(k):
        if d1[j] not in (-1, 0, 1) or d2[j] not in (-1, 0, 1):
            return {"valid": False, "reason": f"invalid_signed_digit(j={j},d1={d1[j]},d2={d2[j]})"}
    p_k = 0
    for j in range(k):
        p_k = 2 * p_k + d1[j] - d2[j]
    abs_p = abs(p_k)
    if abs_p < 3:
        return {
            "valid": False,
            "reason": f"apartness_threshold_not_met(P_k={p_k},abs_P_k={abs_p},required>=3)",
            "k": k,
            "P_k": p_k,
            "abs_P_k": abs_p,
        }
    return {
        "valid": True,
        "reason": "ok",
        "k": k,
        "P_k": p_k,
        "abs_P_k": abs_p,
    }


# ---------------------------------------------------------------------------
# Clean-Room Builders for Live Adversarial `SilVM-0` Exploit Probes
# ---------------------------------------------------------------------------

def _enc_imbisim1(
    mode: int, r: int, b_bound: int, carries: Sequence[int], transitions: Sequence[Tuple[int, int, int, int]]
) -> Tuple[int, ...]:
    out = [IMBISIM1_MAGIC, 1, mode, r, b_bound, len(carries), len(transitions)]
    out.extend(_i64_to_u64(c) for c in carries)
    for q, d1, d2, qn in transitions:
        out.extend((q, _i64_to_u64(d1), _i64_to_u64(d2), qn))
    return tuple(out)


def _pack_coih(op: int, a: int = 0, b: int = 0) -> int:
    return (op & 0xFF) | ((a & 0xFFFF) << 8) | ((b & 0xFFFF) << 24)


def _enc_imcoih31(def_roots: Sequence[int], nodes: Sequence[Tuple[int, int, int]], root_id: int) -> Tuple[int, ...]:
    out = [IMCOIH31_MAGIC, 1, len(def_roots), root_id, len(nodes)]
    out.extend(int(r) for r in def_roots)
    out.extend(_pack_coih(op, a, b) for (op, a, b) in nodes)
    return tuple(out)


def _enc_imapr31(d1: Sequence[int], d2: Sequence[int]) -> Tuple[int, ...]:
    assert len(d1) == len(d2)
    return (IMAPR31_MAGIC, 1, 2, len(d1)) + tuple(_i64_to_u64(x) for x in d1) + tuple(_i64_to_u64(x) for x in d2)


def _enc_iwsemsig(family_id: int, rows: Sequence[Tuple[int, int, int, int, int, int, int]]) -> Tuple[int, ...]:
    out = [IWSEMSIG_MAGIC, 1, family_id, len(rows)]
    for vl, vr, com, ag, dis, req, adm in rows:
        out.extend((vl & MASK64, vr & MASK64, com & MASK64, ag & MASK64, dis & MASK64, req & MASK64, adm & MASK64))
    return tuple(out)


# ---------------------------------------------------------------------------
# Audit Single `.slab` (Gates 1 & 2)
# ---------------------------------------------------------------------------

def audit_single_slab(
    slab_path: Path,
    *,
    is_anti_vac: bool,
    expected_tag: str,
) -> Dict[str, Any]:
    """Perform full clean-room audit of one Phase 3C `.slab` file."""
    assert slab_path.is_file(), f"Missing slab: {slab_path}"
    parsed = parse_slab_cleanroom(slab_path)
    par = verify_opposite_ccx_parity(slab_path)
    reach = analyze_slab_word_slice_reachability(parsed)

    item_checks: List[Dict[str, Any]] = []
    all_zero_caps = parsed.slab_caps == 0 and parsed.all_imports_zero_caps_axioms
    all_zero_axioms = parsed.all_imports_zero_caps_axioms
    any_outer_pi = False
    any_dummy_idf = False
    all_pi_empty = True

    for mi, m in enumerate(parsed.items):
        if m.caps != 0:
            all_zero_caps = False
        if m.axiom_mask != 0:
            all_zero_axioms = False
        outer_pi = has_any_outer_pi_domain(parsed, m)
        dummy_idf = is_dummy_reflexive_idf(parsed, m)
        pi_empty = is_syntactic_pi_to_empty(m)
        if not is_anti_vac:
            if outer_pi:
                any_outer_pi = True
            if dummy_idf:
                any_dummy_idf = True
        else:
            if not pi_empty:
                all_pi_empty = False
        item_checks.append(
            {
                "item_idx": mi,
                "kind": m.kind,
                "caps": m.caps,
                "axiom_mask": m.axiom_mask,
                "has_outer_pi_domain": outer_pi,
                "is_dummy_reflexive_idf": dummy_idf,
                "is_syntactic_pi_to_empty": pi_empty,
            }
        )

    # Extract all Zone-A `OP_VM_RUN` invocations & decode their payloads directly from Zone-A bytes!
    vm_runs = extract_vm_runs_from_slab(parsed)
    decoded_slices: List[Dict[str, Any]] = []
    vm_replay_ok = True
    payload_semantic_ok = True

    for vr in vm_runs:
        st, r0, steps = silvm0_exec(vr.prog_words, vr.data_words, vr.mem_len, vr.fuel)
        exp_r0 = 0 if is_anti_vac else 1
        if st != 1 or r0 != exp_r0:
            vm_replay_ok = False
        magic = vr.data_words[0] if vr.data_words else 0
        if magic == IWSEMSIG_MAGIC:
            dec = oracle_decode_iwsemsig(vr.data_words)
            if is_anti_vac:
                if dec["valid"]:
                    payload_semantic_ok = False
            else:
                if not dec["valid"] or dec["truncated_blocked"] < 1 or dec["admitted"] < 1:
                    payload_semantic_ok = False
            kind_str = "IWSEMSIG"
        elif magic == IMBISIM1_MAGIC:
            dec = oracle_decode_imbisim1(vr.data_words)
            if is_anti_vac:
                if dec["valid"]:
                    payload_semantic_ok = False
                if expected_tag == "IM-NEG-1" and not dec["reason"].startswith("bad_c0_nonzero"):
                    payload_semantic_ok = False
                if expected_tag == "IM-NEG-2a" and not dec["reason"].startswith("msb_recurrence_mismatch"):
                    payload_semantic_ok = False
                if expected_tag == "IM-NEG-2b" and not dec["reason"].startswith("lsb_recurrence_mismatch"):
                    payload_semantic_ok = False
            else:
                if not dec["valid"]:
                    payload_semantic_ok = False
                if slab_path.name == "pos_im_msb_signed_digit.slab" and dec.get("mode") != MODE_MSB:
                    payload_semantic_ok = False
                if slab_path.name == "pos_im_lsb_2adic_carry_save.slab" and dec.get("mode") != MODE_LSB:
                    payload_semantic_ok = False
            kind_str = "IMBISIM1"
        elif magic == IMCOIH31_MAGIC:
            dec = oracle_decode_imcoih31(vr.data_words)
            if is_anti_vac:
                if dec["valid"]:
                    payload_semantic_ok = False
                if expected_tag == "IM-NEG-3" and not dec["reason"].startswith("coih_unguarded_depth_lt_1"):
                    payload_semantic_ok = False
            else:
                if not dec["valid"] or dec["min_coih_depth"] < 1:
                    payload_semantic_ok = False
            kind_str = "IMCOIH31"
        elif magic == IMAPR31_MAGIC:
            dec = oracle_decode_imapr31(vr.data_words)
            if is_anti_vac:
                if dec["valid"]:
                    payload_semantic_ok = False
                if expected_tag == "IM-NEG-4" and dec.get("abs_P_k") != 2:
                    payload_semantic_ok = False
            else:
                if not dec["valid"] or dec["abs_P_k"] < 3:
                    payload_semantic_ok = False
            kind_str = "IMAPR31"
        else:
            dec = {"valid": False, "reason": f"unknown_slice_magic({magic:#x})"}
            payload_semantic_ok = False
            kind_str = "UNKNOWN"

        decoded_slices.append(
            {
                "item_idx": vr.item_idx,
                "magic": kind_str,
                "vm_status": st,
                "vm_r0": r0,
                "vm_steps": steps,
                "expected_r0": exp_r0,
                "decoded": dec,
            }
        )

    passed = (
        par["ok"]
        and all_zero_caps
        and all_zero_axioms
        and reach["dead_word_slice_count"] == 0
        and reach["unreferenced_arena_words"] == 0
        and vm_replay_ok
        and payload_semantic_ok
        and (all_pi_empty if is_anti_vac else (not any_outer_pi and not any_dummy_idf))
    )

    return {
        "file": slab_path.name,
        "tag": expected_tag,
        "is_anti_vac": is_anti_vac,
        "byte_len": slab_path.stat().st_size,
        "merkle_root": parsed.merkle_root,
        "parity": par,
        "all_zero_caps": all_zero_caps,
        "all_zero_axioms": all_zero_axioms,
        "reachability": reach,
        "any_outer_pi_domain": any_outer_pi,
        "any_dummy_reflexive_idf": any_dummy_idf,
        "all_syntactic_pi_to_empty": all_pi_empty,
        "item_count": len(parsed.items),
        "item_checks": item_checks,
        "decoded_slices": decoded_slices,
        "vm_replay_ok": vm_replay_ok,
        "payload_semantic_ok": payload_semantic_ok,
        "passed": passed,
    }


# ---------------------------------------------------------------------------
# Gate 2B — Live Adversarial `SilVM-0` Exploit Probes on Extracted Zone-A Bytecode
# ---------------------------------------------------------------------------

def run_live_silvm_exploit_probes(slab_dir: Path) -> Dict[str, Any]:
    """Extract REAL `SilVM-0` bytecodes directly from Zone A of exported positive slabs and run 13 live probes."""
    msb_runs = extract_vm_runs_from_slab(parse_slab_cleanroom(slab_dir.joinpath("pos_im_msb_signed_digit.slab")))
    coih_runs = extract_vm_runs_from_slab(parse_slab_cleanroom(slab_dir.joinpath("pos_im_coih_guarded.slab")))
    apr_runs = extract_vm_runs_from_slab(parse_slab_cleanroom(slab_dir.joinpath("pos_im_apartness_p3.slab")))
    iw_runs = extract_vm_runs_from_slab(parse_slab_cleanroom(slab_dir.joinpath("iw_cegis_semsig_witness.slab")))

    assert msb_runs and coih_runs and apr_runs and iw_runs, "Missing SilVM-0 bytecodes in positive slabs"
    bisim_prog = msb_runs[0].prog_words
    coih_prog = coih_runs[0].prog_words
    apr_prog = apr_runs[0].prog_words
    iw_prog = iw_runs[0].prog_words

    probes: List[Tuple[str, Tuple[int, ...], Tuple[int, ...], int, int, int]] = [
        # (probe_id, prog, data, mem_len, fuel, expected_r0)
        (
            "PROBE-01-IM-NEG-1-bad-c0",
            bisim_prog,
            _enc_imbisim1(MODE_MSB, 2, 1, (1,), ((0, 0, 1, 0),)),
            80,
            50_000,
            0,
        ),
        (
            "PROBE-02-IM-NEG-2a-msb-on-lsb",
            bisim_prog,
            _enc_imbisim1(MODE_MSB, 2, 1, (0, 1), ((0, 1, -1, 1), (1, 1, 0, 1))),
            80,
            50_000,
            0,
        ),
        (
            "PROBE-03-IM-NEG-2b-lsb-on-msb",
            bisim_prog,
            _enc_imbisim1(MODE_LSB, 2, 1, (0, 1), ((0, 1, 0, 1), (1, -1, 0, 1))),
            80,
            50_000,
            0,
        ),
        (
            "PROBE-04-IMBISIM-carry-overflow",
            bisim_prog,
            _enc_imbisim1(MODE_MSB, 2, 1, (0, 2), ((0, 1, -1, 1), (1, -1, 1, 1))),
            80,
            50_000,
            0,
        ),
        (
            "PROBE-05-IMBISIM-dead-end-state",
            bisim_prog,
            _enc_imbisim1(MODE_MSB, 2, 1, (0, 1), ((0, 1, 0, 1),)),
            80,
            50_000,
            0,
        ),
        (
            "PROBE-06-IMBISIM-frontier-gt-64",
            bisim_prog,
            _enc_imbisim1(MODE_MSB, 2, 1, tuple([0] * 65), tuple((q, 0, 0, q) for q in range(65))),
            80,
            50_000,
            0,
        ),
        (
            "PROBE-07-IM-NEG-3-def-wrapped-tail-2hop",
            coih_prog,
            _enc_imcoih31(
                def_roots=(1, 2),
                nodes=(
                    (COP_VAR, 0, 0),       # 0: var 0
                    (COP_TAIL, 0, 0),      # 1: DEF0(x) = TAIL(x)
                    (COP_DEF_REF, 0, 0),   # 2: DEF1(x) = DEF0(x) (2-hop transparent wrapper!)
                    (COP_COIH, 0, 0),      # 3: COIH
                    (COP_DEF_REF, 1, 3),   # 4: DEF1(COIH) -> TAIL(COIH) (depth -1)
                    (COP_CONST, 0, 0),     # 5: head
                    (COP_CONS, 5, 4),      # 6: CONS(c, DEF1(COIH)) -> depth 0 < 1!
                ),
                root_id=6,
            ),
            384,
            50_000,
            0,
        ),
        (
            "PROBE-08-IMCOIH-cyclic-def",
            coih_prog,
            _enc_imcoih31(
                def_roots=(1,),
                nodes=(
                    (COP_VAR, 0, 0),       # 0
                    (COP_DEF_REF, 0, 0),   # 1: DEF0(x) = DEF0(x) cycle!
                    (COP_COIH, 0, 0),      # 2
                    (COP_DEF_REF, 0, 2),   # 3: DEF0(COIH)
                ),
                root_id=3,
            ),
            384,
            50_000,
            0,
        ),
        (
            "PROBE-09-IM-NEG-4-apartness-p2-a",
            apr_prog,
            _enc_imapr31((1, -1, -1), (0, 1, 1)),  # P_3 = -2 -> |P_3| = 2 -> MUST NOT REFUTE!
            16,
            20_000,
            0,
        ),
        (
            "PROBE-10-IM-NEG-4-apartness-p2-b",
            apr_prog,
            _enc_imapr31((1, 1, -1, -1), (0, 1, 1, 1)),  # equal 1/2 streams, P_4 = 2 -> MUST NOT REFUTE!
            16,
            20_000,
            0,
        ),
        (
            "PROBE-11-IMAPR-invalid-digit-2",
            apr_prog,
            _enc_imapr31((2, 0), (0, 0)),
            16,
            20_000,
            0,
        ),
        (
            "PROBE-12-IMAPR-tight-p3-accept",
            apr_prog,
            _enc_imapr31((1, 0), (-1, 1)),  # P_2 = 2*(1-(-1)) + (0-1) = 3 -> MUST ACCEPT (r0=1)!
            16,
            20_000,
            1,
        ),
        (
            "PROBE-13-IWSEMSIG-forged-fuel-overflow-admit",
            iw_prog,
            _enc_iwsemsig(
                0,
                ((0x0000_0000_FFFF_FFFF, 0x0000_0000_FFFF_FFFF, 0x0000_0000_FFFF_FFFF, 0x0000_0000_FFFF_FFFF, 0, 48, 1),),
            ),
            16,
            20_000,
            0,
        ),
    ]

    results: List[Dict[str, Any]] = []
    passed_cnt = 0
    for pid, prog, data, mlen, fuel, exp_r0 in probes:
        st, r0, steps = silvm0_exec(prog, data, mlen, fuel)
        ok = st == 1 and r0 == exp_r0
        if ok:
            passed_cnt += 1
        results.append(
            {
                "probe_id": pid,
                "status": st,
                "r0": r0,
                "expected_r0": exp_r0,
                "steps": steps,
                "passed": ok,
            }
        )

    return {
        "probes_total": len(probes),
        "probes_passed": passed_cnt,
        "all_passed": passed_cnt == len(probes),
        "results": results,
    }


# ---------------------------------------------------------------------------
# Gate 2C — Live 1-Bit Zone-A Tamper Rejection Tests
# ---------------------------------------------------------------------------

def run_tamper_rejection_tests(slab_dir: Path) -> Dict[str, Any]:
    """Flip 1 bit directly inside the Zone-A `IMBISIM1` / `IWSEMSIG` payload words and confirm C99 & Rust BOTH reject."""
    targets = (
        ("pos_im_msb_signed_digit.slab", IMBISIM1_MAGIC),
        ("iw_cegis_semsig_witness.slab", IWSEMSIG_MAGIC),
    )
    cases: List[Dict[str, Any]] = []
    all_rejected = True

    with tempfile.TemporaryDirectory(prefix="oracle_3c_tamper_") as td:
        tdir = Path(td)
        for name, expected_magic in targets:
            src = slab_dir.joinpath(name)
            parsed = parse_slab_cleanroom(src)
            # Locate the exact `WORD_SLICE_LIT` span carrying `expected_magic`
            target_span: Optional[Tuple[int, int]] = None
            for w_off, w_len in parsed.word_slice_lits:
                if w_len > 0 and parsed.word_slice_arena[w_off] == expected_magic:
                    target_span = (w_off, w_len)
                    break
            assert target_span is not None, f"Could not find magic {expected_magic:#x} in {name}"
            raw = bytearray(src.read_bytes())
            # Flip bit 0 of the magic word inside Zone-A WordSliceArena!
            flip_off = parsed.word_slice_tlv_off + 8 * target_span[0]
            raw[flip_off] ^= 0x01
            tampered_p = tdir.joinpath(f"tampered_{name}")
            tampered_p.write_bytes(bytes(raw))
            par = verify_opposite_ccx_parity(tampered_p)
            both_rejected = (par["rc_a"] != 0) and (par["rc_b"] != 0) and (not par["ok"])
            if not both_rejected:
                all_rejected = False
            cases.append(
                {
                    "file": name,
                    "target_magic": hex(expected_magic),
                    "flip_byte_offset": flip_off,
                    "rc_c99": par["rc_a"],
                    "rc_rust": par["rc_b"],
                    "both_rejected": both_rejected,
                }
            )

    return {
        "tamper_cases_total": len(cases),
        "tamper_cases_rejected": sum(1 for c in cases if c["both_rejected"]),
        "all_rejected": all_rejected,
        "cases": cases,
    }


# ---------------------------------------------------------------------------
# Gate 3 — Live `2/2` Semantic Mutant Kill Gate (`SM-17` & `SM-18`)
# ---------------------------------------------------------------------------

def run_semantic_mutant_kill_gate() -> Dict[str, Any]:
    """Spawn `SM-17` & `SM-18`, confirm BOTH genuinely pass opposite-CCX Ring-2 parity, and KILL `2 / 2`!"""
    mutants: List[Dict[str, Any]] = []
    killed = 0

    with tempfile.TemporaryDirectory(prefix="oracle_3c_mutants_") as td:
        tdir = Path(td)

        # ---- SM-17: omitted mandatory c_0 == 0 lock (certifies IM-NEG-1 `0 = 1`) ----
        sm17_p = tdir.joinpath("sm17.slab")
        emit17 = subprocess.run(
            [sys.executable, str(MUTANT_EMITTER_SCRIPT), "--emit-mutant", "SM-17", str(sm17_p)],
            capture_output=True,
            text=True,
            check=False,
            timeout=120,
        )
        assert emit17.returncode == 0, f"SM-17 emit failed: {emit17.stderr}"
        p17 = parse_slab_cleanroom(sm17_p)
        par17 = verify_opposite_ccx_parity(sm17_p)
        r17 = analyze_slab_word_slice_reachability(p17)
        runs17 = extract_vm_runs_from_slab(p17)
        ring2_passed_17 = (
            par17["ok"]
            and p17.slab_caps == 0
            and p17.all_imports_zero_caps_axioms
            and all(m.caps == 0 and m.axiom_mask == 0 for m in p17.items)
            and r17["dead_word_slice_count"] == 0
        )
        assert ring2_passed_17, f"SM-17 failed Ring-2 admission prerequisite: {par17}"
        assert len(runs17) == 1
        dec17 = oracle_decode_imbisim1(runs17[0].data_words)
        # Live SilVM-0 probe: feed IM-NEG-1 to mutant's extracted Zone-A bytecode -> catches r0 == 1!
        st17, r0_17, _ = silvm0_exec(
            runs17[0].prog_words,
            _enc_imbisim1(MODE_MSB, 2, 1, (1,), ((0, 0, 1, 0),)),
            80,
            50_000,
        )
        kill_17_payload = (not dec17["valid"]) and dec17["reason"].startswith("bad_c0_nonzero")
        kill_17_probe = (st17 == 1) and (r0_17 == 1)  # mutant WRONGLY accepted IM-NEG-1!
        killed_17 = ring2_passed_17 and kill_17_payload and kill_17_probe
        if killed_17:
            killed += 1
        mutants.append(
            {
                "mutant_id": "SM-17",
                "ring2_parity_passed": ring2_passed_17,
                "r_n": par17["r_n"],
                "dead_word_slices": r17["dead_word_slice_count"],
                "killed_by_payload_decoder": kill_17_payload,
                "payload_rejection_reason": dec17["reason"],
                "killed_by_live_bytecode_probe": kill_17_probe,
                "mutant_bytecode_r0_on_im_neg_1": r0_17,
                "killed": killed_17,
            }
        )

        # ---- SM-18: swapped MSB/LSB recurrence (Item 0) AND omitted DEF unfolding before COIH guard (Item 1) ----
        sm18_p = tdir.joinpath("sm18.slab")
        emit18 = subprocess.run(
            [sys.executable, str(MUTANT_EMITTER_SCRIPT), "--emit-mutant", "SM-18", str(sm18_p)],
            capture_output=True,
            text=True,
            check=False,
            timeout=120,
        )
        assert emit18.returncode == 0, f"SM-18 emit failed: {emit18.stderr}"
        p18 = parse_slab_cleanroom(sm18_p)
        par18 = verify_opposite_ccx_parity(sm18_p)
        r18 = analyze_slab_word_slice_reachability(p18)
        runs18 = extract_vm_runs_from_slab(p18)
        ring2_passed_18 = (
            par18["ok"]
            and p18.slab_caps == 0
            and p18.all_imports_zero_caps_axioms
            and all(m.caps == 0 and m.axiom_mask == 0 for m in p18.items)
            and r18["dead_word_slice_count"] == 0
        )
        assert ring2_passed_18, f"SM-18 failed Ring-2 admission prerequisite: {par18}"
        assert len(runs18) == 2

        dec18a = oracle_decode_imbisim1(runs18[0].data_words)
        dec18b = oracle_decode_imcoih31(runs18[1].data_words)

        st18a, r0_18a, _ = silvm0_exec(
            runs18[0].prog_words,
            _enc_imbisim1(MODE_MSB, 2, 1, (0, 1), ((0, 1, -1, 1), (1, 1, 0, 1))),
            80,
            50_000,
        )
        st18b, r0_18b, _ = silvm0_exec(
            runs18[1].prog_words,
            _enc_imcoih31(
                def_roots=(1,),
                nodes=(
                    (COP_VAR, 0, 0),
                    (COP_TAIL, 0, 0),
                    (COP_COIH, 0, 0),
                    (COP_DEF_REF, 0, 2),
                    (COP_CONST, 0, 0),
                    (COP_CONS, 4, 3),
                ),
                root_id=5,
            ),
            384,
            50_000,
        )
        kill_18a_payload = (not dec18a["valid"]) and dec18a["reason"].startswith("msb_recurrence_mismatch")
        kill_18a_probe = (st18a == 1) and (r0_18a == 1)  # mutant WRONGLY accepted IM-NEG-2a!
        kill_18b_payload = (not dec18b["valid"]) and dec18b["reason"].startswith("coih_unguarded_depth_lt_1")
        kill_18b_probe = (st18b == 1) and (r0_18b == 1)  # mutant WRONGLY accepted IM-NEG-3!
        killed_18 = ring2_passed_18 and kill_18a_payload and kill_18a_probe and kill_18b_payload and kill_18b_probe
        if killed_18:
            killed += 1
        mutants.append(
            {
                "mutant_id": "SM-18",
                "ring2_parity_passed": ring2_passed_18,
                "r_n": par18["r_n"],
                "dead_word_slices": r18["dead_word_slice_count"],
                "killed_18a_msb_lsb_payload": kill_18a_payload,
                "reason_18a": dec18a["reason"],
                "killed_18a_live_probe": kill_18a_probe,
                "mutant_bytecode_r0_on_im_neg_2a": r0_18a,
                "killed_18b_coih_def_payload": kill_18b_payload,
                "reason_18b": dec18b["reason"],
                "killed_18b_live_probe": kill_18b_probe,
                "mutant_bytecode_r0_on_im_neg_3": r0_18b,
                "killed": killed_18,
            }
        )

    return {
        "mutants_tested": len(mutants),
        "mutants_killed": killed,
        "all_killed": killed == len(mutants) and len(mutants) == 2,
        "mutants": mutants,
    }


# ---------------------------------------------------------------------------
# Full Clean-Room Oracle Runner & Receipt Emitter
# ---------------------------------------------------------------------------

def run_oracle_3c_cegis(slab_dir: Path, *, write_receipt: bool = False) -> Dict[str, Any]:
    t0_ns = time.perf_counter_ns()
    pos_audits: List[Dict[str, Any]] = []
    anti_vac_audits: List[Dict[str, Any]] = []

    for fname in EXPECTED_POSITIVE_SLABS:
        pos_audits.append(audit_single_slab(slab_dir.joinpath(fname), is_anti_vac=False, expected_tag="POSITIVE"))

    for fname, tag in EXPECTED_ANTI_VAC_SLABS:
        anti_vac_audits.append(audit_single_slab(slab_dir.joinpath(fname), is_anti_vac=True, expected_tag=tag))

    all_pos_ok = all(a["passed"] for a in pos_audits)
    all_av_ok = all(a["passed"] for a in anti_vac_audits)
    total_dead_slices = sum(a["reachability"]["dead_word_slice_count"] for a in pos_audits + anti_vac_audits)
    total_unref_words = sum(a["reachability"]["unreferenced_arena_words"] for a in pos_audits + anti_vac_audits)
    raw_redecode_checked = sum(len(a["decoded_slices"]) for a in pos_audits + anti_vac_audits)

    probes = run_live_silvm_exploit_probes(slab_dir)
    tamper = run_tamper_rejection_tests(slab_dir)
    mutants = run_semantic_mutant_kill_gate()

    tree_b3 = compute_canonical_tree_blake3_cleanroom(REPO_ROOT)
    manifest_sha = sha256_file(MANIFEST_PATH) if MANIFEST_PATH.is_file() else ""

    all_passed = (
        all_pos_ok
        and all_av_ok
        and total_dead_slices == 0
        and total_unref_words == 0
        and raw_redecode_checked >= 14
        and probes["all_passed"]
        and tamper["all_rejected"]
        and mutants["all_killed"]
        and bool(manifest_sha)
    )
    verdict = "PASS" if all_passed else "FAIL"
    wall_ns = time.perf_counter_ns() - t0_ns

    receipt: Dict[str, Any] = {
        "schema_version": "oracle_3c_cegis.v1",
        "phase": "3c",
        "track": "3C-CEGIS-COINDUCTION",
        "verdict": verdict,
        "tree_blake3": tree_b3,
        "manifest_sha256": manifest_sha,
        "slab_dir": str(slab_dir),
        "wall_ns": wall_ns,
        "scope_disclaimer": SCOPE_DISCLAIMER,
        "paper_inputs": PAPER_INPUTS,
        "summary": {
            "positive_slabs_total": len(pos_audits),
            "positive_slabs_passed": sum(1 for a in pos_audits if a["passed"]),
            "anti_vacuity_proofs_total": len(anti_vac_audits),
            "anti_vacuity_proofs_verified": sum(1 for a in anti_vac_audits if a["passed"]),
            "total_dead_word_slices": total_dead_slices,
            "total_unreferenced_arena_words": total_unref_words,
            "raw_redecode_checked": raw_redecode_checked,
            "im_neg_cases": 5,
            "live_silvm_exploit_probes_passed": probes["probes_passed"],
            "live_silvm_exploit_probes_total": probes["probes_total"],
            "tamper_cases_rejected": tamper["tamper_cases_rejected"],
            "tamper_cases_total": tamper["tamper_cases_total"],
            "mutants_tested": mutants["mutants_tested"],
            "mutants_killed": mutants["mutants_killed"],
        },
        "anti_vacuity_proofs": [
            {
                "file": a["file"],
                "tag": a["tag"],
                "merkle_root": a["merkle_root"],
                "r_n": a["parity"]["r_n"],
                "all_syntactic_pi_to_empty": a["all_syntactic_pi_to_empty"],
                "passed": a["passed"],
            }
            for a in anti_vac_audits
        ],
        "positive_slabs": pos_audits,
        "anti_vacuity_slabs": anti_vac_audits,
        "live_silvm_exploit_probes": probes,
        "tamper_rejection": tamper,
        "semantic_mutant_kill_gate": mutants,
    }

    if write_receipt:
        EVIDENCE_OUT.parent.mkdir(parents=True, exist_ok=True)
        EVIDENCE_OUT.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    return receipt


def main(argv: Sequence[str]) -> int:
    ap = argparse.ArgumentParser(description="Clean-Room Off-Cert-Plane Semantic Oracle for Phase 3C CEGIS/Coinduction")
    ap.add_argument("--slab-dir", type=Path, default=DEFAULT_SLAB_DIR)
    ap.add_argument("--check-only", action="store_true", help="Default read-only mode (do not write evidence/)")
    ap.add_argument("--write-receipt", action="store_true", help="Write evidence/oracle_3c_cegis.json")
    ap.add_argument("--json-out", type=Path, default=None, help="Optional extra path for JSON output")
    args = ap.parse_args(list(argv))

    write_out = bool(args.write_receipt) and (not bool(args.check_only))
    rec = run_oracle_3c_cegis(args.slab_dir, write_receipt=write_out)
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(rec, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    s = rec["summary"]
    print(
        f"[oracle_3c_cegis] verdict={rec['verdict']} "
        f"pos={s['positive_slabs_passed']}/{s['positive_slabs_total']} "
        f"anti_vac={s['anti_vacuity_proofs_verified']}/{s['anti_vacuity_proofs_total']} "
        f"dead_slices={s['total_dead_word_slices']} "
        f"redecoded={s['raw_redecode_checked']} "
        f"probes={s['live_silvm_exploit_probes_passed']}/{s['live_silvm_exploit_probes_total']} "
        f"tamper={s['tamper_cases_rejected']}/{s['tamper_cases_total']} "
        f"mutants={s['mutants_killed']}/{s['mutants_tested']}"
    )
    return 0 if rec["verdict"] == "PASS" else 1


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
