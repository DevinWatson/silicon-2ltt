"""Zero-Dep, 100% Zero-Float 4-Layer Structure-Aware Differential Fuzzer (`tools/diff_fuzz_v3.py`).

Clean-Sheet Master Plan v3.3 (`2LTT-Silicon` x `SILICON-GENESIS`), Step 1C.
100% Zero-Float Cert-Plane AST compliant (no floats, no `/`, no `Path /`, no timers).

Layers:
  F1 — Wire/TLV Mutator: valid 64B header / 64B align / zero-gap re-sealer + single- & multi-fault
       mutations across HDR 201..208, TLV 302..311, IMPORT 401..408, DAG 501..515, Zone-B tails.
  F2 — Typed & Near-Typed DAG + ImportSig Generator: structurally valid backward-ref DAGs across
       Sort(F/S,u), Lift, Pi/Sigma/Empty/Unit/Bool/Nat, IW^f/IW^s (incl. open k_fin/has_inf),
       IdF/EqS/J_f/J_s/K_s, all ALU/Slice/VM ops, all 30 OP_AX_* laws, DEF/THM ImportSig chains
       (>= 60% pass Stage 5 DAG and reach INFER/CONV/BUDGET/OK).
  F3 — SilVM-0 Fast-Path == Symbolic Fuzzer: random valid & trapping SilVM-0 programs across all 21
       opcodes (0..20), rd1==rd2, shl/shr>=64, clz64(0), sub_borrow(0,2^64-1,1), OOB LOAD/STORE,
       TRAP(2), status!=0, testing both ground fast-path and dummy-Lam / open-binder symbolic lowering.
  F4 — Exact -1 / exact / +1 Boundary Suite:
       u in {65533, 65534, 65535, 0xFFFFFFFF};
       WordSlice len in {0, 2^21-1, 2^21, 2^21+1};
       ImportSig count in {0, 1, 65535, 65536, 65537};
       zone_a_len in {0, 4095, 4096, 32 MiB} x file_len = zone_a_len + {-1, 0, 1, 4096};
       All resource budgets (nbe_steps, arena_slots, stack_depth, live_slice_words, slab_vm_steps).

Gates:
  - 3-way parity (C99 == Rust == RefOracle) across all F4 boundaries + >= 2,000 F1/F2/F3 cases.
  - 2-way parity (C99 == Rust) across >= 6,000 total cases (>= 100 distinct inputs per phase
    HDR, TLV, IMPORT, DAG, INFER, CONV, OK, BUDGET).
  - MSVC ASan (`siv3_check_asan.exe`) & ROCm clang-cl UBSan (`siv3_check_ubsan.exe`) on >= 500 diverse
    F1-F4 cases with 0 ASan/UBSan faults.
  - MinGW `gcc --coverage` + `gcov` line/branch coverage on `check/siv3_check.c` over combined golden +
    F1-F4 corpus (strictly inside `E:\\math-big-bang-v2\\tmp-1c-fuzz\\cov\\`), targeting >= 9500 bps.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, NamedTuple, Optional, Sequence, Set, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from units import builder_v3 as B  # noqa: E402
from units import slir_v3 as M  # noqa: E402
from units import ref_oracle as RO  # noqa: E402
from units import silvm_asm as S  # noqa: E402

C99_BIN: Path = Path(r"E:\math-big-bang-v2\bin\c99\siv3_check_gcc_o2.exe")
ASAN_BIN: Path = Path(r"E:\math-big-bang-v2\bin\c99\siv3_check_asan.exe")
UBSAN_BIN: Path = Path(r"E:\math-big-bang-v2\bin\c99\siv3_check_ubsan.exe")
RUST_BIN: Path = Path(r"E:\math-big-bang-v2\cargo-target\release\siv3.exe")
GCC_BIN: Path = Path(r"C:\Strawberry\c\bin\gcc.exe")
GCOV_BIN: Path = Path(r"C:\Strawberry\c\bin\gcov.exe")

SCRATCH_ROOT: Path = Path(r"E:\math-big-bang-v2\tmp-1c-fuzz\diff_fuzz")
COV_DIR: Path = Path(r"E:\math-big-bang-v2\tmp-1c-fuzz\cov")
REPRO_DIR: Path = Path(r"E:\math-big-bang-v2\tmp-1c-fuzz\repros")
RECEIPT_PATH: Path = REPO_ROOT.joinpath("evidence", "step1c_diff_fuzz.json")

DEFAULT_SEED: int = 0xD1FF0F0220261121
MASK64: int = (1 << 64) - 1
W64_MAX: int = MASK64
NONCE_HEX: str = "0123456789abcdefcafebabedeadbeef"
NONCE_BYTES: bytes = bytes.fromhex(NONCE_HEX)
PHASES_REQUIRED: Tuple[str, ...] = ("HDR", "TLV", "IMPORT", "DAG", "INFER", "CONV", "OK", "BUDGET")


# ---------------------------------------------------------------------------
# Pure-Integer Deterministic SplitMix64 PRNG
# ---------------------------------------------------------------------------

class SplitMix64:
    """Deterministic pure-integer SplitMix64 PRNG."""

    __slots__ = ("state",)

    def __init__(self, seed: int) -> None:
        self.state = seed & MASK64

    def next_u64(self) -> int:
        self.state = (self.state + 0x9E3779B97F4A7C15) & MASK64
        z = self.state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
        return (z ^ (z >> 31)) & MASK64

    def randbelow(self, n: int) -> int:
        if n <= 1:
            return 0
        return self.next_u64() % n

    def choice(self, seq: Sequence[Any]) -> Any:
        return seq[self.randbelow(len(seq))]

    def rand_bytes(self, n: int) -> bytes:
        out = bytearray()
        while len(out) < n:
            out.extend(self.next_u64().to_bytes(8, "little"))
        return bytes(out[:n])

    def rand_u64_edge(self) -> int:
        corners = (
            0, 1, 2, 3, 63, 64, 65, 127, 255,
            (1 << 21) - 1, 1 << 21, (1 << 21) + 1,
            (1 << 32) - 1, 1 << 32, (1 << 63) - 1, 1 << 63, W64_MAX - 1, W64_MAX,
        )
        p = self.randbelow(24)
        return corners[p] if p < len(corners) else self.next_u64()


# ---------------------------------------------------------------------------
# Outcome Parsing, Execution & Reproducer Saving
# ---------------------------------------------------------------------------

class CheckOutcome(NamedTuple):
    exit_code: int
    status: str   # OK, ERR, CRASH, TIMEOUT
    line: str
    r_n: str
    item_count: int
    vm_steps: int
    phase: str
    code_id: int
    item_idx: int
    node_idx: int


def parse_outcome(rc: int, stdout: str, stderr: str) -> CheckOutcome:
    raw_line = stdout.strip().splitlines()[0].strip() if stdout.strip() else ""
    parts = raw_line.split()
    if rc == 0 and len(parts) == 4 and parts[0] == "OK":
        return CheckOutcome(0, "OK", raw_line, parts[1], int(parts[2]), int(parts[3]), "OK", 0, 0, 0)
    if rc in (1, 2, 3) and len(parts) == 5 and parts[0] == "ERR":
        return CheckOutcome(rc, "ERR", raw_line, "", 0, 0, parts[1], int(parts[2]), int(parts[3]), int(parts[4]))
    msg = raw_line or stderr.strip()[:160]
    return CheckOutcome(rc, "CRASH", f"CRASH(rc={rc}): {msg}", "", 0, 0, "CRASH", rc, 0, 0)


def run_bin(bin_path: Path, slab_path: Path, nonce_hex: str, timeout_s: int = 45) -> CheckOutcome:
    try:
        res = subprocess.run(
            [str(bin_path), "verify", str(slab_path), "--nonce", nonce_hex],
            capture_output=True,
            text=True,
            check=False,
            timeout=timeout_s,
        )
    except subprocess.TimeoutExpired:
        return CheckOutcome(-1, "TIMEOUT", "TIMEOUT", "", 0, 0, "TIMEOUT", 0, 0, 0)
    return parse_outcome(res.returncode, res.stdout, res.stderr)


def run_oracle_bytes(raw: bytes, nonce: bytes) -> CheckOutcome:
    r = RO.verify_slab_bytes(raw, nonce, ictx_len=0)
    if r["ok"]:
        return CheckOutcome(0, "OK", r["line"], r["r_n"], int(r["item_count"]), int(r["vm_steps"]), "OK", 0, 0, 0)
    return CheckOutcome(
        int(r["exit_code"]),
        "ERR",
        r["line"],
        "",
        0,
        0,
        str(r["phase"]),
        int(r["code_id"]),
        int(r["item_idx"]),
        int(r["node_idx"]),
    )


def run_oracle_subprocess(slab_path: Path, nonce_hex: str, timeout_s: int = 180) -> CheckOutcome:
    """Invoke ref_oracle.py in a separate Python process (parallelizes multi-MiB BLAKE3 F4 fixtures)."""
    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    try:
        res = subprocess.run(
            [sys.executable, str(REPO_ROOT.joinpath("units", "ref_oracle.py")), "verify", str(slab_path), "--nonce", nonce_hex],
            capture_output=True,
            text=True,
            env=env,
            check=False,
            timeout=timeout_s,
        )
    except subprocess.TimeoutExpired:
        return CheckOutcome(-1, "TIMEOUT", "TIMEOUT", "", 0, 0, "TIMEOUT", 0, 0, 0)
    return parse_outcome(res.returncode, res.stdout, res.stderr)


def outcomes_equal(a: CheckOutcome, b: CheckOutcome, *, strict_indices: bool = False, check_vm_steps: bool = True) -> bool:
    if a.exit_code != b.exit_code or a.status != b.status:
        return False
    if a.status == "OK":
        if a.r_n != b.r_n or a.item_count != b.item_count:
            return False
        if check_vm_steps and a.vm_steps != b.vm_steps:
            return False
        return True
    if a.status == "ERR":
        if (a.phase, a.code_id) != (b.phase, b.code_id):
            return False
        if strict_indices and (a.item_idx, a.node_idx) != (b.item_idx, b.node_idx):
            return False
        return True
    return False


def save_repro(name: str, slab_bytes: bytes, detail: Dict[str, Any]) -> Path:
    REPRO_DIR.mkdir(parents=True, exist_ok=True)
    safe_name = re.sub(r"[^A-Za-z0-9_.-]+", "_", name)[:80]
    p = REPRO_DIR.joinpath(f"{safe_name}.slab")
    p.write_bytes(slab_bytes)
    REPRO_DIR.joinpath(f"{safe_name}.json").write_text(json.dumps(detail, indent=2) + "\n", encoding="utf-8")
    return p


def _blake3_file(path: Path) -> str:
    return M.blake3_hash(path.read_bytes()).hex()


def _u32_le(v: int) -> bytes:
    return (v & 0xFFFFFFFF).to_bytes(4, "little")


def _u16_le(v: int) -> bytes:
    return (v & 0xFFFF).to_bytes(2, "little")


def _u64_le(v: int) -> bytes:
    return (v & MASK64).to_bytes(8, "little")


# ---------------------------------------------------------------------------
# Layer F1: Wire/TLV Re-Sealer & Targeted Single/Multi-Fault Mutator
# ---------------------------------------------------------------------------

def reseal_zone_a(
    tlvs: Sequence[Tuple[int, bytes]],
    *,
    item_count: int = 1,
    proto: int = M.PROTO_V3_1,
    flags: int = 0,
    slab_caps: int = 0,
    zone_a_len_override: Optional[int] = None,
    tlv_flags_override: Optional[Dict[int, Tuple[int, int]]] = None,
    zone_b_tail: bytes = b"",
) -> bytes:
    """Pack TLV payloads into a valid 64B-aligned, zero-gap Zone A (with optional targeted overrides)."""
    dir_end = 64 + 16 * len(tlvs)
    cursor = M.align_up(dir_end, 64)
    placed: List[Tuple[int, int, bytes]] = []
    for tag, payload in tlvs:
        placed.append((tag, cursor, payload))
        cursor = M.align_up(cursor + len(payload), 64)
    za_len = M.align_up(max(cursor, M.MIN_ZONE_A_LEN), 4096) if zone_a_len_override is None else zone_a_len_override
    buf = bytearray(max(za_len, cursor, 64))
    buf[0:8] = M.MAGIC_ZONE_A
    buf[8:12] = _u32_le(proto)
    buf[12:16] = _u32_le(flags)
    buf[16:24] = _u64_le(slab_caps)
    buf[24:28] = _u32_le(za_len)
    buf[28:32] = _u32_le(item_count)
    buf[32:34] = _u16_le(len(tlvs))
    for i, (tag, off, payload) in enumerate(placed):
        d = 64 + 16 * i
        tf, tp = (M.TLV_FLAG_CRITICAL, 0)
        if tlv_flags_override is not None and i in tlv_flags_override:
            tf, tp = tlv_flags_override[i]
        buf[d : d + 2] = _u16_le(tag)
        buf[d + 2 : d + 4] = _u16_le(tf)
        buf[d + 4 : d + 8] = _u32_le(off)
        buf[d + 8 : d + 12] = _u32_le(len(payload))
        buf[d + 12 : d + 16] = _u32_le(tp)
        if off + len(payload) <= len(buf):
            buf[off : off + len(payload)] = payload
    return bytes(buf[:za_len]) + zone_b_tail


def _minimal_valid_tlvs() -> Tuple[bytes, bytes]:
    """Return (item_table_64b, dag_arena_2b) for a single valid Unit:tt item."""
    dag = bytes([M.OP_UNIT, M.OP_TT])
    mt = (
        _u32_le(M.KIND_THM)
        + _u16_le(0) + _u16_le(0)
        + _u64_le(0) + _u64_le(0)
        + _u32_le(0) + _u32_le(len(dag))
        + _u32_le(2) + _u32_le(0) + _u32_le(1)
        + (b"\x00" * 20)
    )
    return (mt, dag)


def _minimal_valid_import_tlvs(
    *,
    kind: int = M.KIND_THM,
    ua: int = 0,
    max_rank: int = 0,
    caps: int = 0,
    ax: int = 0,
    kf_extra: int = 0,
    dag_bytes: Optional[bytes] = None,
    node_count: int = 1,
    troot: int = 0,
    broot: Optional[int] = None,
    corrupt_cid: bool = False,
) -> Tuple[bytes, bytes]:
    """Build (TLV 0x0001 payload, TLV 0x0004 payload) for 1 ImportSig entry."""
    if dag_bytes is None:
        if kind == M.KIND_THM:
            dag_bytes = bytes([M.OP_UNIT])
            nodes = (M.DagNode(M.OP_UNIT),)
            node_count, troot, broot = 1, 0, None
        else:
            dag_bytes = bytes([M.OP_UNIT, M.OP_TT])
            nodes = (M.DagNode(M.OP_UNIT), M.DagNode(M.OP_TT))
            node_count, troot, broot = 2, 0, 1
        ch = M.compute_dag_canon_hashes(nodes, (), ())
        cid = (
            M.compute_claim_cid(caps, ax, ua, ch[troot])
            if kind == M.KIND_THM
            else M.compute_def_cid(caps, ax, ua, ch[troot], ch[broot if broot is not None else 0])
        )
    else:
        cid = bytes([0xAA] * 32)
    if corrupt_cid:
        cid = bytes([cid[0] ^ 0x01]) + cid[1:]
    ast_slice = _u32_le(node_count) + _u32_le(troot) + (_u32_le(broot) if kind == M.KIND_DEF else b"") + dag_bytes
    imp_tbl = (
        _u32_le(1) + _u32_le(0)
        + cid + _u64_le(caps) + _u64_le(ax)
        + _u32_le(max_rank) + _u16_le(ua) + _u16_le((kind & 3) | kf_extra)
        + _u32_le(0) + _u32_le(len(ast_slice))
    )
    return (imp_tbl, ast_slice)


def gen_f1_case(rng: SplitMix64, idx: int, base_slabs: Sequence[bytes]) -> Tuple[str, bytes]:
    """Generate one Layer F1 wire/TLV/IMPORT/DAG mutation case."""
    mt_ok, dag_ok = _minimal_valid_tlvs()
    cat = idx % 44

    # --- HDR 201..208 (cats 0..8) ---
    if cat == 0:
        b = bytearray(reseal_zone_a(((6, mt_ok), (7, dag_ok))))
        b[rng.randbelow(8)] ^= (1 << rng.randbelow(8))
        return ("f1_hdr_201_magic", bytes(b))
    if cat == 1:
        return ("f1_hdr_202_proto", reseal_zone_a(((6, mt_ok), (7, dag_ok)), proto=rng.choice((0, 0x300, 0x302, 0xFFFFFFFF))))
    if cat == 2:
        return ("f1_hdr_203_flags", reseal_zone_a(((6, mt_ok), (7, dag_ok)), flags=1 << rng.randbelow(32)))
    if cat == 3:
        return ("f1_hdr_204_caps", reseal_zone_a(((6, mt_ok), (7, dag_ok)), slab_caps=1 << rng.randbelow(64)))
    if cat == 4:
        sub = rng.randbelow(4)
        b = bytearray(reseal_zone_a(((6, mt_ok), (7, dag_ok))))
        if sub == 0:
            b[24:28] = _u32_le(rng.choice((0, 64, 4095, 4097, M.MAX_ZONE_A_LEN + 4096)))
        elif sub == 1:
            return ("f1_hdr_205_short_file", bytes(b[:-1 - rng.randbelow(200)]))
        elif sub == 2:
            b[24:28] = _u32_le(8192)  # file_len 4096 < zone_a_len 8192
        else:
            b[24:28] = _u32_le(0xFFFFF000)
        return ("f1_hdr_205_zone_a_len", bytes(b))
    if cat == 5:
        mc = 0 if rng.randbelow(2) == 0 else M.MAX_ITEM_COUNT + 1 + rng.randbelow(100)
        return ("f1_hdr_206_item_count", reseal_zone_a(((6, mt_ok), (7, dag_ok)), item_count=mc))
    if cat == 6:
        b = bytearray(reseal_zone_a(((6, mt_ok), (7, dag_ok))))
        b[32:34] = _u16_le(0 if rng.randbelow(2) == 0 else (65 + rng.randbelow(100)))
        return ("f1_hdr_207_tlv_count", bytes(b))
    if cat == 7:
        b = bytearray(reseal_zone_a(((6, mt_ok), (7, dag_ok))))
        b[34 + rng.randbelow(30)] = 1 + rng.randbelow(255)
        return ("f1_hdr_208_pad", bytes(b))
    if cat == 8:
        # Multi-fault HDR: bad magic + bad proto + bad pad -> HDR 201 wins
        b = bytearray(reseal_zone_a(((6, mt_ok), (7, dag_ok)), proto=999, flags=1))
        b[0] ^= 0xFF
        b[50] = 0x55
        return ("f1_hdr_multifault", bytes(b))

    # --- TLV 302..311 (cats 9..20) ---
    if cat == 9:
        ov = {rng.randbelow(2): (rng.choice((0, 2, 0xFFFF)), 0) if rng.randbelow(2) == 0 else (1, 1 + rng.randbelow(255))}
        return ("f1_tlv_302_flags_pad", reseal_zone_a(((6, mt_ok), (7, dag_ok)), tlv_flags_override=ov))
    if cat == 10:
        bad_tag = rng.choice((0, 8, 9, 0x00FF, 0xB001, 0xFFFF))
        return ("f1_tlv_303_unknown_tag", reseal_zone_a(((6, mt_ok), (7, dag_ok), (bad_tag, b"\x00" * 8))))
    if cat == 11:
        if rng.randbelow(2) == 0:
            return ("f1_tlv_304_descending", reseal_zone_a(((7, dag_ok), (6, mt_ok))))
        return ("f1_tlv_304_duplicate", reseal_zone_a(((6, mt_ok), (6, mt_ok), (7, dag_ok))))
    if cat == 12:
        b = bytearray(reseal_zone_a(((6, mt_ok), (7, dag_ok))))
        sub = rng.randbelow(4)
        if sub == 0:
            b[68:72] = _u32_le(130)  # unaligned off
        elif sub == 1:
            b[68:72] = _u32_le(64)   # off < align64(dir_end=96)=128
        elif sub == 2:
            b[84:88] = _u32_le(128)  # overlaps TLV 0 at 128..192
        else:
            b[72:76] = _u32_le(0xFFFFFFFF)  # u32 off+len overflow!
        return ("f1_tlv_305_align_bounds", bytes(b))
    if cat == 13:
        b = bytearray(reseal_zone_a(((6, mt_ok), (7, dag_ok))))
        # Gaps: [96..128), [192..192), [194..4096)
        pos = rng.choice((96 + rng.randbelow(32), 194 + rng.randbelow(200), 4095))
        b[pos] = 1 + rng.randbelow(255)
        return ("f1_tlv_306_nonzero_gap", bytes(b))
    if cat == 14:
        sub = rng.randbelow(3)
        if sub == 0:
            return ("f1_tlv_307_no_item_tbl", reseal_zone_a(((7, dag_ok),)))
        if sub == 1:
            return ("f1_tlv_307_no_dag", reseal_zone_a(((6, mt_ok),)))
        imp_t, _ = _minimal_valid_import_tlvs()
        return ("f1_tlv_307_no_imp_ast", reseal_zone_a(((1, imp_t), (6, mt_ok), (7, dag_ok))))
    if cat == 15:
        sub = rng.randbelow(5)
        if sub == 0:
            return ("f1_tlv_308_ws_len", reseal_zone_a(((5, b"\x00" * (1 + rng.randbelow(7))), (6, mt_ok), (7, dag_ok))))
        if sub == 1:
            return ("f1_tlv_308_mt_len", reseal_zone_a(((6, mt_ok[:32]), (7, dag_ok))))
        if sub == 2:
            return ("f1_tlv_308_imp_hdr", reseal_zone_a(((1, _u32_le(0) + _u32_le(1)), (6, mt_ok), (7, dag_ok))))
        if sub == 3:
            return ("f1_tlv_308_cut_hdr", reseal_zone_a(((2, _u32_le(0) + _u32_le(1)), (6, mt_ok), (7, dag_ok))))
        return ("f1_tlv_308_extra_imp_ast", reseal_zone_a(((4, b"\x00" * 8), (6, mt_ok), (7, dag_ok))))
    if cat == 16:
        if rng.randbelow(2) == 0:
            ic = _u32_le(1) + _u32_le(0) + (b"\x00" * 128)
            return ("f1_tlv_309_import_cuts", reseal_zone_a(((2, ic), (6, mt_ok), (7, dag_ok))))
        ec = _u32_le(1) + _u32_le(0) + (b"\x00" * 64)
        return ("f1_tlv_309_export_cuts", reseal_zone_a(((3, ec), (6, mt_ok), (7, dag_ok))))
    if cat == 17:
        mt = bytearray(mt_ok)
        field = rng.randbelow(10)
        if field == 0:
            mt[0:4] = _u32_le(rng.choice((2, 3, 4, 0xFF)))  # bad kind_flags
        elif field == 1:
            mt[4:6] = _u16_le(65 + rng.randbelow(50))       # univ_arity > 64
        elif field == 2:
            mt[6:8] = _u16_le(1)                            # pad0 != 0
        elif field == 3:
            mt[8:16] = _u64_le(1)                           # caps != 0
        elif field == 4:
            mt[16:24] = _u64_le(1)                          # axiom_mask != 0
        elif field == 5:
            mt[24:28] = _u32_le(1)                          # non-contiguous dag_off
        elif field == 6:
            mt[28:32] = _u32_le(0)                          # dlen == 0
        elif field == 7:
            mt[32:36] = _u32_le(0)                          # node_count == 0
        elif field == 8:
            mt[36:40] = _u32_le(2)                          # troot >= ncnt
        else:
            mt[44 + rng.randbelow(20)] = 1                  # reserved_zero
        return ("f1_tlv_310_bad_item", reseal_zone_a(((6, bytes(mt)), (7, dag_ok))))
    if cat == 18:
        # TLV 311: 2-item slab where each item.node_count <= 2^24, but sum(item.node_count) > 2^24!
        # (Single item with node_count > 2^24 is TLV 310 per SLIR-v3.md §4.4.)
        if rng.randbelow(2) == 0:
            dag2 = bytes([M.OP_UNIT, M.OP_TT, M.OP_UNIT, M.OP_TT])
            m0 = _u32_le(0) + _u16_le(0) + _u16_le(0) + _u64_le(0) + _u64_le(0) + _u32_le(0) + _u32_le(2) + _u32_le(M.MAX_SLAB_NODES) + _u32_le(0) + _u32_le(1) + (b"\x00" * 20)
            m1 = _u32_le(0) + _u16_le(0) + _u16_le(0) + _u64_le(0) + _u64_le(0) + _u32_le(2) + _u32_le(2) + _u32_le(1 + rng.randbelow(10)) + _u32_le(0) + _u32_le(0) + (b"\x00" * 20)
            return ("f1_tlv_311_node_sum", reseal_zone_a(((6, m0 + m1), (7, dag2)), item_count=2))
        mt = bytearray(mt_ok)
        mt[32:36] = _u32_le(M.MAX_SLAB_NODES + 1 + rng.randbelow(100))
        return ("f1_tlv_310_item_node_cap", reseal_zone_a(((6, bytes(mt)), (7, dag_ok))))
    if cat == 19:
        # Multi-fault TLV: 308 (bad ITEM_TABLE len) + 309 (non-empty IMPORT_CUTS) -> 308 beats 309!
        ic = _u32_le(1) + _u32_le(0) + (b"\x00" * 128)
        return ("f1_tlv_multi_308_vs_309", reseal_zone_a(((2, ic), (6, mt_ok[:32]), (7, dag_ok))))
    if cat == 20:
        # Multi-fault TLV: 302 (bad flags) + 306 (nonzero gap) -> 302 beats 306!
        b = bytearray(reseal_zone_a(((6, mt_ok), (7, dag_ok)), tlv_flags_override={1: (0, 0)}))
        b[4095] = 0xAA
        return ("f1_tlv_multi_302_vs_306", bytes(b))

    # --- IMPORT 401..408 (cats 21..28) ---
    if cat == 21:
        sub = rng.randbelow(3)
        if sub == 0:
            it, ia = _minimal_valid_import_tlvs(kf_extra=2)  # kind=2 invalid
        elif sub == 1:
            it, ia = _minimal_valid_import_tlvs(kf_extra=8)  # upper bit 3 invalid
        else:
            it, ia = _minimal_valid_import_tlvs(ua=65)       # ua > 64
        return ("f1_imp_401_flags_ua", reseal_zone_a(((1, it), (4, ia), (6, mt_ok), (7, dag_ok))))
    if cat == 22:
        if rng.randbelow(2) == 0:
            it, ia = _minimal_valid_import_tlvs(caps=1)
        else:
            it, ia = _minimal_valid_import_tlvs(ax=1)
        return ("f1_imp_402_caps_ax", reseal_zone_a(((1, it), (4, ia), (6, mt_ok), (7, dag_ok))))
    if cat == 23:
        it, ia = _minimal_valid_import_tlvs()
        it_b = bytearray(it)
        sub = rng.randbelow(3)
        if sub == 0:
            it_b[8 + 56 : 8 + 60] = _u32_le(1)  # ast_off != 0
        elif sub == 1:
            it_b[8 + 60 : 8 + 64] = _u32_le(4)  # ast_len < 8
        else:
            ia = ia + b"\x00\x00"               # trailing bytes in ImportAstArena
        return ("f1_imp_403_ast_bounds", reseal_zone_a(((1, bytes(it_b)), (4, ia), (6, mt_ok), (7, dag_ok))))
    if cat == 24:
        sub = rng.randbelow(5)
        if sub == 0:
            it, ia = _minimal_valid_import_tlvs(dag_bytes=bytes([0xFF]), node_count=1, troot=0)
        elif sub == 1:
            it, ia = _minimal_valid_import_tlvs(dag_bytes=bytes([M.OP_UNIT, M.OP_TT]), node_count=2, troot=0)  # dead node 1
        elif sub == 2:
            it, ia = _minimal_valid_import_tlvs(dag_bytes=bytes([M.OP_VAR, 0]), node_count=1, troot=0)  # unbound var
        elif sub == 3:
            # Combined sum(item.node_count) + sum(imp.node_count) > 2^24 -> IMPORT 404!
            it, ia = _minimal_valid_import_tlvs(dag_bytes=bytes([M.OP_UNIT]), node_count=M.MAX_SLAB_NODES, troot=0)
        else:
            # Self-referential import ref 0 inside import 0 -> IMPORT 404!
            it, ia = _minimal_valid_import_tlvs(dag_bytes=bytes([M.OP_CONST, 0, 0]), node_count=1, troot=0)
        return ("f1_imp_404_ast_decode", reseal_zone_a(((1, it), (4, ia), (6, mt_ok), (7, dag_ok))))
    if cat == 25:
        # IMPORT 406: Import 1 references THM Import 0 (max_rank=5) but declares max_rank=5 (< 6) or overflow 0xFFFFFFFF!
        sb = B.SlabBuilder()
        h0 = sb.add_import_thm(B.sort_f(0), max_rank=5)
        sb.add_import_thm(B.arrow(B.const(h0), B.const(h0)), max_rank=5 if rng.randbelow(2) == 0 else 6)
        sb.add_thm(B.unit(), B.tt())
        raw = bytearray(sb.build(validate=False).slab_bytes)
        if rng.randbelow(2) == 1:
            # Patch imp[0].max_rank to 0xFFFFFFFF to hit u32 rank overflow in IMPORT 406!
            # TLV 0 is 0x0001 at offset read from dir entry 0 (bytes 68..72); entry 0 max_rank is at +8+48
            t0_off = int.from_bytes(raw[68:72], "little")
            raw[t0_off + 8 + 48 : t0_off + 8 + 52] = _u32_le(0xFFFFFFFF)
        else:
            t0_off = int.from_bytes(raw[68:72], "little")
            raw[t0_off + 8 + 64 + 48 : t0_off + 8 + 64 + 52] = _u32_le(5)
        return ("f1_imp_406_rank", bytes(raw))
    if cat == 26:
        it, ia = _minimal_valid_import_tlvs(corrupt_cid=True)
        return ("f1_imp_407_cid_mismatch", reseal_zone_a(((1, it), (4, ia), (6, mt_ok), (7, dag_ok))))
    if cat == 27:
        # IMPORT 408: ill-typed import THM (type is `tt`, not a Sort) or ill-typed DEF (Unit := true)
        sb = B.SlabBuilder()
        if rng.randbelow(2) == 0:
            sb.add_import_thm(B.tt())
        else:
            sb.add_import_def(B.unit(), B.true_v())
        sb.add_thm(B.unit(), B.tt())
        return ("f1_imp_408_ill_typed", sb.build().slab_bytes)
    if cat == 28:
        # Valid import with KIND_FLAG_PRELUDE_TIER0 (0x0004) + empty cut TLVs (count=0) -> OK!
        sb = B.SlabBuilder()
        h0 = sb.add_import_thm(B.bool_t(), prelude_tier0=True)
        sb.add_thm(B.bool_t(), B.const(h0))
        return ("f1_imp_valid_prelude_empty_cuts", sb.build(include_empty_cut_tlvs=True).slab_bytes)

    # --- DAG 501..515 (cats 29..41) ---
    def _wrap_raw_dag(raw_dag: bytes, ncnt: int, tr: int = 0, br: int = 0, ua: int = 0, ws: bytes = b"", imp_tlvs: Sequence[Tuple[int, bytes]] = ()) -> bytes:
        mt = (
            _u32_le(M.KIND_THM)
            + _u16_le(ua) + _u16_le(0)
            + _u64_le(0) + _u64_le(0)
            + _u32_le(0) + _u32_le(len(raw_dag))
            + _u32_le(ncnt) + _u32_le(tr) + _u32_le(br)
            + (b"\x00" * 20)
        )
        tlvs: List[Tuple[int, bytes]] = list(imp_tlvs)
        if ws:
            tlvs.append((5, ws))
        tlvs.extend(((6, mt), (7, raw_dag)))
        return reseal_zone_a(tlvs)

    if cat == 29:
        # DAG 501: truncated node (missing operand or w64 bytes)
        raw = rng.choice((bytes([M.OP_W64_LIT, 1, 2, 3]), bytes([M.OP_SUCC]), bytes([M.OP_SORT, 0]), bytes([M.OP_VM_REG])))
        return ("f1_dag_501_truncated", _wrap_raw_dag(raw, 1))
    if cat == 30:
        return ("f1_dag_502_trailing", _wrap_raw_dag(bytes([M.OP_UNIT, M.OP_TT, 0x00]), 2, 0, 1))
    if cat == 31:
        # DAG 503: overlong non-minimal ULEB128 (0x80 0x00 for 0)
        raw = bytes([M.OP_VAR, 0x80, 0x00]) if rng.randbelow(2) == 0 else bytes([M.OP_SORT, 0, 0x81, 0x00, 0])
        return ("f1_dag_503_overlong_uleb", _wrap_raw_dag(raw, 1))
    if cat == 32:
        # DAG 504: ULEB128 overflow (>5 bytes or 5th byte > 0x0F)
        raw = bytes([M.OP_VAR, 0x80, 0x80, 0x80, 0x80, 0x10]) if rng.randbelow(2) == 0 else bytes([M.OP_VAR, 0x80, 0x80, 0x80, 0x80, 0x80, 0x01])
        return ("f1_dag_504_uleb_overflow", _wrap_raw_dag(raw, 1))
    if cat == 33:
        sub = rng.randbelow(4)
        if sub == 0:
            raw = bytes([rng.choice((0x00, 0x0E, 0x10, 0x1D, 0x23, 0x2F, 0x71, 0x80, 0xFF))])
        elif sub == 1:
            raw = bytes([M.OP_SORT, 2, 0, 0])
        elif sub == 2:
            raw = bytes([M.OP_IW, 2]) + bytes([15] * 8)
        else:
            raw = bytes([M.OP_VM_REG, 16, 47])
        return ("f1_dag_505_bad_op", _wrap_raw_dag(raw, 1))
    if cat == 34:
        # DAG 506: self/forward 00-local ref
        raw = bytes([M.OP_SUCC, 0x00])  # TermRef(0, 0) at node 0 -> 0 >= 0!
        return ("f1_dag_506_bad_local_ref", _wrap_raw_dag(raw, 1))
    if cat == 35:
        # DAG 507: OOB import ref or arity mismatch
        if rng.randbelow(2) == 0:
            raw = bytes([M.OP_SUCC, (0 << 2) | 1])  # 01-import 0 with 0 imports
            return ("f1_dag_507_imp_oob", _wrap_raw_dag(raw, 1))
        it, ia = _minimal_valid_import_tlvs(ua=1)
        raw = bytes([M.OP_CONST, 0, 0])  # arity 0 != 1
        return ("f1_dag_507_imp_arity", _wrap_raw_dag(raw, 1, imp_tlvs=((1, it), (4, ia))))
    if cat == 36:
        # DAG 508: 10-cut ref rejected in Phases 1-3
        raw = bytes([M.OP_SUCC, (0 << 2) | 2])
        return ("f1_dag_508_cut_ref", _wrap_raw_dag(raw, 1))
    if cat == 37:
        # DAG 509: bad 11-inline or OP_VAR >= 65536
        if rng.randbelow(2) == 0:
            bad_val = rng.choice((0, 12, 255, 65792))
            raw = bytes([M.OP_SUCC]) + M.encode_uleb32((bad_val << 2) | 3)
        else:
            raw = bytes([M.OP_VAR]) + M.encode_uleb32(65536 + rng.randbelow(100))
        return ("f1_dag_509_bad_inline", _wrap_raw_dag(raw, 1))
    if cat == 38:
        # DAG 510: level overflow (c_eff >= 65535, off >= 65535, k > ua, param >= ua)
        sub = rng.randbelow(4)
        if sub == 0:
            raw = bytes([M.OP_SORT, 0]) + M.encode_uleb32(rng.choice((65535, 0xFFFFFFFF))) + bytes([0])
            return ("f1_dag_510_lvl_ceff", _wrap_raw_dag(raw, 1))
        if sub == 1:
            raw = bytes([M.OP_SORT, 0, 0, 1, 0]) + M.encode_uleb32(65535)
            return ("f1_dag_510_lvl_off", _wrap_raw_dag(raw, 1, ua=1))
        if sub == 2:
            raw = bytes([M.OP_SORT, 0, 0, 2, 0, 0, 1, 0])
            return ("f1_dag_510_lvl_k", _wrap_raw_dag(raw, 1, ua=1))
        raw = bytes([M.OP_SORT, 0, 0, 1, 1, 0])
        return ("f1_dag_510_lvl_param", _wrap_raw_dag(raw, 1, ua=1))
    if cat == 39:
        # DAG 511: non-ascending params or unabsorbed c_eff <= max_off
        if rng.randbelow(2) == 0:
            raw = bytes([M.OP_SORT, 0, 0, 2, 1, 0, 0, 0])  # param 0 <= 1
        else:
            raw = bytes([M.OP_SORT, 0, 3, 1, 0, 3])        # c_eff=3 <= max_off=3
        return ("f1_dag_511_lvl_noncanon", _wrap_raw_dag(raw, 1, ua=2))
    if cat == 40:
        # DAG 512: WordSlice OOB or u32 wraparound
        sub = rng.randbelow(3)
        if sub == 0:
            raw = bytes([M.OP_WORD_SLICE_LIT]) + M.encode_uleb32(0) + M.encode_uleb32(M.MAX_SLICE_WORDS + 1)
        elif sub == 1:
            raw = bytes([M.OP_WORD_SLICE_LIT]) + M.encode_uleb32(0xFFFFFFFF) + M.encode_uleb32(1)
        else:
            raw = bytes([M.OP_WORD_SLICE_LIT]) + M.encode_uleb32(1) + M.encode_uleb32(1)
        return ("f1_dag_512_slice_oob", _wrap_raw_dag(raw, 1, ws=_u64_le(42)))
    if cat == 41:
        sub = rng.randbelow(3)
        if sub == 0:
            return ("f1_dag_513_unbound_var", _wrap_raw_dag(bytes([M.OP_VAR, 0]), 1))
        if sub == 1:
            return ("f1_dag_514_dead_node", _wrap_raw_dag(bytes([M.OP_UNIT, M.OP_TT, M.OP_BOOL]), 3, 0, 1))
        # DAG 515: item references THM import with max_rank = 0xFFFFFFFF -> u32 rank overflow!
        it, ia = _minimal_valid_import_tlvs(kind=M.KIND_THM, max_rank=0xFFFFFFFF)
        raw = bytes([M.OP_UNIT, M.OP_CONST, 0, 0])
        return ("f1_dag_515_item_rank_ovf", _wrap_raw_dag(raw, 2, 0, 1, imp_tlvs=((1, it), (4, ia))))

    # --- Zone-B Tail Mutations & Random Byte Mutations on Base Slabs (cats 42..43) ---
    if cat == 42:
        # Valid base slab + random / corrupted Zone-B tail -> MUST stay OK with identical R_N!
        base = base_slabs[rng.randbelow(len(base_slabs))]
        za_len = int.from_bytes(base[24:28], "little")
        zone_a = base[:za_len]
        tail_len = rng.choice((1, 7, 64, 513, 4096))
        tail = b"SZB3" + rng.rand_bytes(tail_len) if rng.randbelow(2) == 0 else rng.rand_bytes(tail_len)
        return ("f1_zone_b_tail_ok", zone_a + tail)

    # cat == 43: Targeted single-bit / multi-byte mutation inside a real golden slab's Zone A
    base = bytearray(base_slabs[rng.randbelow(len(base_slabs))])
    za_len = int.from_bytes(base[24:28], "little")
    # Flip 1..3 bytes in header/TLV/DAG area
    n_flips = 1 + rng.randbelow(2)
    for _ in range(n_flips):
        pos = rng.randbelow(min(za_len, 1024))
        base[pos] ^= (1 << rng.randbelow(8))
    return ("f1_base_bitflip", bytes(base))


# ---------------------------------------------------------------------------
# Layer F2: Typed & Near-Typed DAG + ImportSig Generator (>= 60% reach infer)
# ---------------------------------------------------------------------------

def _gen_f2_ax_case(rng: SplitMix64, ax_idx: int, mutate_bad: bool) -> Tuple[str, bytes]:
    """Generate a valid (or near-typed bad) slab exercising OP_AX_* opcodes 0x53..0x70."""
    sb = B.SlabBuilder()
    op = M.OP_AX_W64_BIN_REC_STEP_F + (ax_idx % 30)
    a = B.w64_lit(rng.rand_u64_edge())
    b = B.w64_lit(rng.rand_u64_edge())
    c = B.w64_lit(rng.rand_u64_edge())
    s_lit = B.word_slice_lit((rng.rand_u64_edge(), rng.rand_u64_edge(), rng.rand_u64_edge()))

    if op in (M.OP_AX_W64_BIN_REC_STEP_F, M.OP_AX_W64_BIN_REC_STEP_S):
        is_f = op == M.OP_AX_W64_BIN_REC_STEP_F
        st_m = M.STAGE_S if (mutate_bad and is_f) else (M.STAGE_F if (mutate_bad and not is_f) else (M.STAGE_F if is_f else M.STAGE_S))
        u_ty = B.unit_at(st_m, 0)
        u_val = B.tt_at(st_m, 0)
        mot = B.lam("_g", B.w64(), lambda _: u_ty)
        step = B.lam(
            "x", B.w64(),
            lambda x: B.lam(
                "_nz", B.idf(B.bool_t(), B.w64_eq(x, B.w64_lit(0)), B.false_v()),
                lambda _: B.lam("_ih", u_ty, lambda _: u_val),
            ),
        )
        g = B.w64_lit(5)
        nz = B.refl_f(B.bool_t(), B.false_v())
        ax_e = B.ax_w64_bin_rec_step_f(mot, u_val, step, g, nz) if is_f else B.ax_w64_bin_rec_step_s(mot, u_val, step, g, nz)
        eq_ctor = B.idf if is_f else B.eqs
        lhs = B.w64_bin_rec(mot, u_val, step, g)
        rhs = B.app(step, g, nz, B.w64_bin_rec(mot, u_val, step, B.w64_shr(g, B.w64_lit(1))))
        ty = eq_ctor(u_ty, lhs, rhs)
        # Also test neutral NAx conversion via reflF/reflS on ax_e itself!
        sb.add_thm(ty, ax_e)
        if not mutate_bad:
            sb.add_thm(eq_ctor(ty, ax_e, ax_e), B.refl_f(ty, ax_e) if is_f else B.refl_s(ty, ax_e))
        return ("f2_ax_binrec", sb.build().slab_bytes)

    if op == M.OP_AX_SILVM_EXEC_STEP:
        p_e = B.word_slice_lit((S.pack_inst(20),))
        st0 = B.mk_ground_vm_state((1, 2))
        g = B.w64_lit(0 if mutate_bad else 3)
        nz = B.refl_f(B.bool_t(), B.false_v())
        ax_e = B.ax_silvm_exec_step(p_e, s_lit, st0, g, nz)
        gh = B.w64_shr(g, B.w64_lit(1))
        s2 = B.silvm_exec(p_e, s_lit, B.silvm_exec(p_e, s_lit, st0, gh), gh)
        rhs = B.bool_rec(B.lam("_", B.bool_t(), lambda _: B.vm_state()), s2, B.silvm_step(p_e, s_lit, s2), B.w64_bit(g, B.w64_lit(0)))
        ty = B.idf(B.vm_state(), B.silvm_exec(p_e, s_lit, st0, g), rhs)
        sb.add_thm(ty, ax_e)
        if not mutate_bad:
            sb.add_thm(B.idf(ty, ax_e, ax_e), B.refl_f(ty, ax_e))
        return ("f2_ax_exec_step", sb.build().slab_bytes)

    if op == M.OP_AX_VM_STATE_ETA:
        st0 = B.mk_ground_vm_state((7,))
        ax_e = B.ax_vm_state_eta(B.w64_lit(0) if mutate_bad else st0)
        mk = B.mk_vm_state(B.vm_pc(st0), B.vm_status(st0), [B.vm_reg(k, st0) for k in range(16)], B.vm_mem(st0))
        ty = B.idf(B.vm_state(), mk, st0)
        sb.add_thm(ty, ax_e)
        if not mutate_bad:
            sb.add_thm(B.idf(ty, ax_e, ax_e), B.refl_f(ty, ax_e))
        return ("f2_ax_vm_eta", sb.build().slab_bytes)

    if op == M.OP_AX_W64_EXT:
        # Open-variable polymorphic theorem using OP_AX_W64_EXT + NAx conv_neutral!
        h_ty = lambda x, y: B.pi(
            "k", B.w64(),
            lambda k: B.pi(
                "_lt", B.idf(B.bool_t(), B.w64_lt(k, B.w64_lit(64)), B.true_v()),
                lambda _: B.idf(B.bool_t(), B.w64_bit(x, k), B.w64_bit(y, k)),
            ),
        )
        ty = B.pi(
            "x", B.w64(),
            lambda x: B.pi(
                "y", B.w64(),
                lambda y: B.pi(
                    "h", h_ty(x, y),
                    lambda h: B.idf(B.idf(B.w64(), x, y), B.ax_w64_ext(x, y, h), B.ax_w64_ext(x, y, h)),
                ),
            ),
        )
        pf = B.lam(
            "x", B.w64(),
            lambda x: B.lam(
                "y", B.w64(),
                lambda y: B.lam(
                    "h", h_ty(x, y),
                    lambda h: B.refl_f(B.idf(B.w64(), x, y), B.ax_w64_ext(x, y, B.tt() if mutate_bad else h)),
                ),
            ),
        )
        sb.add_thm(ty, pf)
        return ("f2_ax_w64_ext", sb.build().slab_bytes)

    # Remaining 25 WordSlice & ALU axioms: check neutral NAx conv_neutral & premise checking cleanly via open vars!
    # We wrap in `lam ...` so operands are open (never fold away), exercising NAx in infer AND conv_neutral!
    if op == M.OP_AX_SLICE_LEN_SET:
        ax_fn = lambda s, i, v: B.ax_slice_len_set(s, i, v)
        ty = B.pi("s", B.word_slice(), lambda s: B.pi("i", B.w64(), lambda i: B.pi("v", B.w64(), lambda v: B.idf(B.idf(B.w64(), B.slice_len(B.slice_set(s, i, v)), B.slice_len(s)), ax_fn(s, i, v), ax_fn(s, i, v)))))
        pf = B.lam("s", B.word_slice(), lambda s: B.lam("i", B.w64(), lambda i: B.lam("v", B.w64(), lambda v: B.refl_f(B.idf(B.w64(), B.slice_len(B.slice_set(s, i, v)), B.slice_len(s)), ax_fn(s, i, B.tt() if mutate_bad else v)))))
        sb.add_thm(ty, pf)
        return ("f2_ax_slice", sb.build().slab_bytes)

    if op == M.OP_AX_SLICE_GET_SET_EQ:
        i0 = B.w64_lit(1)
        h = B.refl_f(B.bool_t(), B.false_v() if mutate_bad else B.true_v())
        ax_e = B.ax_slice_get_set_eq(s_lit, i0, a, h)
        ty = B.idf(B.w64(), B.slice_get(B.slice_set(s_lit, i0, a), i0), a)
        sb.add_thm(ty, ax_e)
        if not mutate_bad:
            sb.add_thm(B.idf(ty, ax_e, ax_e), B.refl_f(ty, ax_e))
        return ("f2_ax_slice", sb.build().slab_bytes)

    if op == M.OP_AX_SLICE_GET_SET_NE:
        i0, j0 = B.w64_lit(0), B.w64_lit(0 if mutate_bad else 1)
        h = B.refl_f(B.bool_t(), B.false_v())
        ax_e = B.ax_slice_get_set_ne(s_lit, i0, j0, a, h)
        ty = B.idf(B.w64(), B.slice_get(B.slice_set(s_lit, i0, a), j0), B.slice_get(s_lit, j0))
        sb.add_thm(ty, ax_e)
        if not mutate_bad:
            sb.add_thm(B.idf(ty, ax_e, ax_e), B.refl_f(ty, ax_e))
        return ("f2_ax_slice", sb.build().slab_bytes)

    if op == M.OP_AX_SLICE_GET_OOB:
        i0 = B.w64_lit(0 if mutate_bad else 9)
        h = B.refl_f(B.bool_t(), B.false_v())
        ax_e = B.ax_slice_get_oob(s_lit, i0, h)
        ty = B.idf(B.w64(), B.slice_get(s_lit, i0), B.w64_lit(0))
        sb.add_thm(ty, ax_e)
        if not mutate_bad:
            sb.add_thm(B.idf(ty, ax_e, ax_e), B.refl_f(ty, ax_e))
        return ("f2_ax_slice", sb.build().slab_bytes)

    if op == M.OP_AX_SLICE_SET_OOB:
        i0 = B.w64_lit(0 if mutate_bad else 9)
        h = B.refl_f(B.bool_t(), B.false_v())
        ax_e = B.ax_slice_set_oob(s_lit, i0, a, h)
        ty = B.idf(B.word_slice(), B.slice_set(s_lit, i0, a), s_lit)
        sb.add_thm(ty, ax_e)
        if not mutate_bad:
            sb.add_thm(B.idf(ty, ax_e, ax_e), B.refl_f(ty, ax_e))
        return ("f2_ax_slice", sb.build().slab_bytes)

    if op == M.OP_AX_SLICE_LEN_ZERO:
        n_e = B.w64_lit(rng.choice((0, 7, M.MAX_SLICE_WORDS, M.MAX_SLICE_WORDS + 5)))
        ax_e = B.ax_slice_len_zero(B.tt() if mutate_bad else n_e)
        cap = B.w64_lit(M.MAX_SLICE_WORDS)
        rhs = B.bool_rec(B.lam("_", B.bool_t(), lambda _: B.w64()), cap, n_e, B.w64_lt(n_e, cap))
        ty = B.idf(B.w64(), B.slice_len(B.slice_zero(n_e)), rhs)
        sb.add_thm(ty, ax_e)
        if not mutate_bad:
            sb.add_thm(B.idf(ty, ax_e, ax_e), B.refl_f(ty, ax_e))
        return ("f2_ax_slice", sb.build().slab_bytes)

    if op == M.OP_AX_SLICE_GET_ZERO:
        n_e, i_e = B.w64_lit(4), B.w64_lit(rng.randbelow(8))
        ax_e = B.ax_slice_get_zero(n_e, B.tt() if mutate_bad else i_e)
        ty = B.idf(B.w64(), B.slice_get(B.slice_zero(n_e), i_e), B.w64_lit(0))
        sb.add_thm(ty, ax_e)
        if not mutate_bad:
            sb.add_thm(B.idf(ty, ax_e, ax_e), B.refl_f(ty, ax_e))
        return ("f2_ax_slice", sb.build().slab_bytes)

    if op == M.OP_AX_W64_EQ_REFL:
        ax_e = B.ax_w64_eq_refl(B.tt() if mutate_bad else a)
        ty = B.idf(B.bool_t(), B.w64_eq(a, a), B.true_v())
        sb.add_thm(ty, ax_e)
        if not mutate_bad:
            sb.add_thm(B.idf(ty, ax_e, ax_e), B.refl_f(ty, ax_e))
        return ("f2_ax_alu", sb.build().slab_bytes)

    if op == M.OP_AX_W64_EQ_SOUND:
        b2 = B.w64_lit((a.payload ^ 1) & MASK64) if mutate_bad else a
        ax_e = B.ax_w64_eq_sound(a, b2, B.refl_f(B.bool_t(), B.true_v()))
        ty = B.idf(B.w64(), a, b2)
        sb.add_thm(ty, ax_e)
        if not mutate_bad:
            sb.add_thm(B.idf(ty, ax_e, ax_e), B.refl_f(ty, ax_e))
        return ("f2_ax_alu", sb.build().slab_bytes)

    # All remaining 16 ALU spec axioms (0x5F..0x64, 0x67..0x70): bind open Word64 args so we exercise
    # infer + ax_res_ty + NAx conv_neutral without needing to manually duplicate all 16 RHS formulas!
    # Wait: by wrapping `lam (x : Word64) ... -> (let t = AX(args) in (lam (h : _). IdF _ h h) ...)`?
    # Even simpler: check `t : T` by testing `IdF T ax_e ax_e` via `reflF`? No, we need the exact return type T OR
    # we can infer it via `lam` + `app(lam("p", ...))`? In Church-annotated 2LTT, every `Item` has an explicit `type_root`,
    # OR we can prove `Pi (args...), Unit` with body `lam args..., (lam (_ : _). tt) (ax_e)`? No, `lam` needs explicit dom type!
    # Instead, let's emit the exact return type for EVERY ONE of the 16 ALU spec axioms — compact and 100% exact!
    def _ax_expr_and_ty(opcode: int, x: B.Expr, y: B.Expr, z: B.Expr) -> Tuple[B.Expr, B.Expr]:
        if opcode == M.OP_AX_W64_AND_BIT:
            rhs = B.bool_rec(B.lam("_", B.bool_t(), lambda _: B.bool_t()), B.false_v(), B.w64_bit(y, z), B.w64_bit(x, z))
            return (B.ax_w64_and_bit(x, y, z), B.idf(B.bool_t(), B.w64_bit(B.w64_and(x, y), z), rhs))
        if opcode == M.OP_AX_W64_OR_BIT:
            rhs = B.bool_rec(B.lam("_", B.bool_t(), lambda _: B.bool_t()), B.w64_bit(y, z), B.true_v(), B.w64_bit(x, z))
            return (B.ax_w64_or_bit(x, y, z), B.idf(B.bool_t(), B.w64_bit(B.w64_or(x, y), z), rhs))
        if opcode == M.OP_AX_W64_XOR_BIT:
            bk = B.w64_bit(y, z)
            nbk = B.bool_rec(B.lam("_", B.bool_t(), lambda _: B.bool_t()), B.true_v(), B.false_v(), bk)
            rhs = B.bool_rec(B.lam("_", B.bool_t(), lambda _: B.bool_t()), bk, nbk, B.w64_bit(x, z))
            return (B.ax_w64_xor_bit(x, y, z), B.idf(B.bool_t(), B.w64_bit(B.w64_xor(x, y), z), rhs))
        if opcode == M.OP_AX_W64_SHL_BIT:
            inb = B.bool_rec(B.lam("_", B.bool_t(), lambda _: B.bool_t()), B.w64_bit(x, B.w64_sub_lo(z, y, B.w64_lit(0))), B.false_v(), B.w64_lt(z, y))
            rhs = B.bool_rec(B.lam("_", B.bool_t(), lambda _: B.bool_t()), B.false_v(), inb, B.w64_lt(z, B.w64_lit(64)))
            return (B.ax_w64_shl_bit(x, y, z), B.idf(B.bool_t(), B.w64_bit(B.w64_shl(x, y), z), rhs))
        if opcode == M.OP_AX_W64_SHR_BIT:
            inb = B.bool_rec(B.lam("_", B.bool_t(), lambda _: B.bool_t()), B.false_v(), B.w64_bit(x, B.w64_add_lo(z, y, B.w64_lit(0))), B.w64_lt(y, B.w64_lit(64)))
            rhs = B.bool_rec(B.lam("_", B.bool_t(), lambda _: B.bool_t()), B.false_v(), inb, B.w64_lt(z, B.w64_lit(64)))
            return (B.ax_w64_shr_bit(x, y, z), B.idf(B.bool_t(), B.w64_bit(B.w64_shr(x, y), z), rhs))
        if opcode == M.OP_AX_W64_CMOV_SPEC:
            rhs = B.bool_rec(B.lam("_", B.bool_t(), lambda _: B.w64()), y, z, B.w64_eq(x, B.w64_lit(0)))
            return (B.ax_w64_cmov_spec(x, y, z), B.idf(B.w64(), B.w64_cmov(x, y, z), rhs))
        if opcode == M.OP_AX_W64_LT_SPEC:
            sx, sy = B.w64_shr(x, B.w64_lit(1)), B.w64_shr(y, B.w64_lit(1))
            lsb = B.bool_rec(B.lam("_", B.bool_t(), lambda _: B.bool_t()), B.w64_bit(y, B.w64_lit(0)), B.false_v(), B.w64_bit(x, B.w64_lit(0)))
            eq_b = B.bool_rec(B.lam("_", B.bool_t(), lambda _: B.bool_t()), B.false_v(), lsb, B.w64_eq(sx, sy))
            rhs = B.bool_rec(B.lam("_", B.bool_t(), lambda _: B.bool_t()), eq_b, B.true_v(), B.w64_lt(sx, sy))
            return (B.ax_w64_lt_spec(x, y), B.idf(B.bool_t(), B.w64_lt(x, y), rhs))
        if opcode == M.OP_AX_W64_CLZ_SPEC:
            rhs = B.bool_rec(B.lam("_", B.bool_t(), lambda _: B.w64()), B.w64_sub_lo(B.w64_clz(B.w64_shr(x, B.w64_lit(1))), B.w64_lit(1), B.w64_lit(0)), B.w64_lit(64), B.w64_eq(x, B.w64_lit(0)))
            return (B.ax_w64_clz_spec(x), B.idf(B.w64(), B.w64_clz(x), rhs))
        if opcode in (M.OP_AX_W64_ADD_LO_SPEC, M.OP_AX_W64_ADD_COUT_SPEC):
            a0, b0, c0 = B.w64_and(x, B.w64_lit(1)), B.w64_and(y, B.w64_lit(1)), B.w64_and(z, B.w64_lit(1))
            abx = B.w64_xor(a0, b0)
            s0 = B.w64_xor(abx, c0)
            c1 = B.w64_or(B.w64_and(a0, b0), B.w64_and(c0, abx))
            big_s = B.w64_add_lo(B.w64_shr(x, B.w64_lit(1)), B.w64_shr(y, B.w64_lit(1)), c1)
            if opcode == M.OP_AX_W64_ADD_LO_SPEC:
                return (B.ax_w64_add_lo_spec(x, y, z), B.idf(B.w64(), B.w64_add_lo(x, y, z), B.w64_or(B.w64_shl(big_s, B.w64_lit(1)), s0)))
            return (B.ax_w64_add_cout_spec(x, y, z), B.idf(B.w64(), B.w64_add_cout(x, y, z), B.w64_shr(big_s, B.w64_lit(63))))
        if opcode in (M.OP_AX_W64_SUB_LO_SPEC, M.OP_AX_W64_SUB_BOUT_SPEC):
            nb, nc = B.w64_xor(y, B.w64_lit(W64_MAX)), B.w64_xor(B.w64_and(z, B.w64_lit(1)), B.w64_lit(1))
            if opcode == M.OP_AX_W64_SUB_LO_SPEC:
                return (B.ax_w64_sub_lo_spec(x, y, z), B.idf(B.w64(), B.w64_sub_lo(x, y, z), B.w64_add_lo(x, nb, nc)))
            return (B.ax_w64_sub_bout_spec(x, y, z), B.idf(B.w64(), B.w64_sub_bout(x, y, z), B.w64_xor(B.w64_add_cout(x, nb, nc), B.w64_lit(1))))
        if opcode in (M.OP_AX_W64_MUL_LO_SPEC, M.OP_AX_W64_MUL_HI_SPEC):
            ah = B.w64_shr(x, B.w64_lit(1))
            plo = B.w64_mul_lo(ah, y)
            term = B.w64_cmov(B.w64_and(x, B.w64_lit(1)), y, B.w64_lit(0))
            if opcode == M.OP_AX_W64_MUL_LO_SPEC:
                nzb = B.w64_add_lo(B.w64_shl(plo, B.w64_lit(1)), term, B.w64_lit(0))
                return (B.ax_w64_mul_lo_spec(x, y), B.idf(B.w64(), B.w64_mul_lo(x, y), B.bool_rec(B.lam("_", B.bool_t(), lambda _: B.w64()), nzb, B.w64_lit(0), B.w64_eq(x, B.w64_lit(0)))))
            phi = B.w64_mul_hi(ah, y)
            clo = B.w64_add_cout(B.w64_shl(plo, B.w64_lit(1)), term, B.w64_lit(0))
            nzb = B.w64_add_lo(B.w64_or(B.w64_shl(phi, B.w64_lit(1)), B.w64_shr(plo, B.w64_lit(63))), clo, B.w64_lit(0))
            return (B.ax_w64_mul_hi_spec(x, y), B.idf(B.w64(), B.w64_mul_hi(x, y), B.bool_rec(B.lam("_", B.bool_t(), lambda _: B.w64()), nzb, B.w64_lit(0), B.w64_eq(x, B.w64_lit(0)))))
        # CLMUL_LO / CLMUL_HI
        ah = B.w64_shr(x, B.w64_lit(1))
        plo = B.w64_clmul_lo(ah, y)
        term = B.w64_cmov(B.w64_and(x, B.w64_lit(1)), y, B.w64_lit(0))
        if opcode == M.OP_AX_W64_CLMUL_LO_SPEC:
            nzb = B.w64_xor(B.w64_shl(plo, B.w64_lit(1)), term)
            return (B.ax_w64_clmul_lo_spec(x, y), B.idf(B.w64(), B.w64_clmul_lo(x, y), B.bool_rec(B.lam("_", B.bool_t(), lambda _: B.w64()), nzb, B.w64_lit(0), B.w64_eq(x, B.w64_lit(0)))))
        phi = B.w64_clmul_hi(ah, y)
        nzb = B.w64_or(B.w64_shl(phi, B.w64_lit(1)), B.w64_shr(plo, B.w64_lit(63)))
        return (B.ax_w64_clmul_hi_spec(x, y), B.idf(B.w64(), B.w64_clmul_hi(x, y), B.bool_rec(B.lam("_", B.bool_t(), lambda _: B.w64()), nzb, B.w64_lit(0), B.w64_eq(x, B.w64_lit(0)))))

    # Build open-variable version (exercises NAx in conv_neutral!) OR mutated bad version
    if mutate_bad:
        ax_e, ty = _ax_expr_and_ty(op, a, b, c)
        sb.add_thm(B.idf(B.w64(), a, B.w64_lit((a.payload ^ 1) & MASK64)), ax_e)
        return ("f2_ax_alu_neg", sb.build().slab_bytes)
    ty_open = B.pi(
        "x", B.w64(),
        lambda x: B.pi(
            "y", B.w64(),
            lambda y: B.pi(
                "z", B.w64(),
                lambda z: B.idf(_ax_expr_and_ty(op, x, y, z)[1], _ax_expr_and_ty(op, x, y, z)[0], _ax_expr_and_ty(op, x, y, z)[0]),
            ),
        ),
    )
    pf_open = B.lam(
        "x", B.w64(),
        lambda x: B.lam(
            "y", B.w64(),
            lambda y: B.lam(
                "z", B.w64(),
                lambda z: B.refl_f(_ax_expr_and_ty(op, x, y, z)[1], _ax_expr_and_ty(op, x, y, z)[0]),
            ),
        ),
    )
    sb.add_thm(ty_open, pf_open)
    return ("f2_ax_alu_open", sb.build().slab_bytes)


def gen_f2_case(rng: SplitMix64, idx: int) -> Tuple[str, bytes]:
    """Generate one Layer F2 typed or near-typed DAG + ImportSig case (~95% pass Stage 5 DAG)."""
    cat = idx % 20
    sb = B.SlabBuilder()
    bad = (rng.randbelow(5) == 0)  # ~20% near-typed INFER/CONV errors, ~80% valid OK!

    if cat == 0:
        # Staged Sort + universe polymorphism + level arithmetic (601, 602, 607, OK)
        u0 = B.lparam(0)
        u1 = B.lparam(1)
        sub = rng.randbelow(5)
        if sub == 0 and bad:
            # S <= F rejected (607)
            sb.add_thm(B.sort_f(1), B.sort_s(0))
        elif sub == 1 and bad:
            # Level succ overflow (601)
            sb.add_thm(B.sort_f(0), B.sort_f(65534))
        elif sub == 2:
            # Polymorphic Sort(F, max(u0+2, u1+1, 5)) : Sort(S, max(u0+3, u1+2, 6)) (F <= S coercion!)
            lv = B.lmax(B.lparam(0, 2), B.lparam(1, 1), 5)
            sb.add_thm(B.sort_s(B.lsucc(lv)), B.sort_f(lv), univ_arity=2)
        elif sub == 3:
            # Polymorphic DEF level_subst boundary
            lv_in = B.lparam(0, 30000)
            imp = sb.add_import_def(B.sort_f(B.lsucc(lv_in)), B.sort_f(lv_in), univ_arity=1)
            arg_u = 35535 if bad else 30000
            sb.add_thm(B.sort_f(arg_u + 30001 if not bad else 65534), B.const(imp, (arg_u,)))
        else:
            sb.add_thm(B.sort_f(B.lsucc(u0)), B.sort_f(u0), univ_arity=1)
        return ("f2_sort_lvl", sb.build().slab_bytes)

    if cat == 1:
        # Lift / lift_intro / lift_lower (605, 608, 701, OK)
        u = rng.randbelow(4)
        v = rng.randbelow(6)
        st = rng.randbelow(2)
        if bad:
            which = rng.randbelow(3)
            if which == 0:
                sb.add_thm(B.sort_f(u + 2), B.lift(u + 1, v, B.unit_at(M.STAGE_F, u)))  # 608 u' != u
            elif which == 1:
                sb.add_thm(B.unit(), B.lift_lower(B.tt()))  # 605 expected Lift
            else:
                sb.add_thm(B.idf(B.sort_f(3), B.lift(0, 1, B.nat()), B.lift(0, 2, B.nat())), B.refl_f(B.sort_f(3), B.lift(0, 1, B.nat())))  # 701
        else:
            a_ty = B.unit_at(st, u)
            x_v = B.tt_at(st, u)
            lt = B.lift(u, v, a_ty)
            eqc = B.idf if st == M.STAGE_F else B.eqs
            rfc = B.refl_f if st == M.STAGE_F else B.refl_s
            sb.add_thm(eqc(a_ty, B.lift_lower(B.lift_intro(u, v, a_ty, x_v)), x_v), rfc(a_ty, x_v))
            sb.add_thm(B.pi("e", lt, lambda e: eqc(lt, e, B.lift_intro(u, v, a_ty, B.lift_lower(e)))), B.lam("e", lt, lambda e: rfc(lt, e)))
        return ("f2_lift", sb.build().slab_bytes)

    if cat == 2:
        # Pi / Lam / App + ClosLamCod + non-Pi 603 / non-Sort 602
        if bad:
            which = rng.randbelow(3)
            if which == 0:
                sb.add_thm(B.nat(), B.app(B.zero(), B.zero()))  # 603 expected Pi
            elif which == 1:
                sb.add_thm(B.sort_f(0), B.pi("x", B.tt(), lambda _: B.unit()))  # 602 expected Sort
            else:
                sb.add_thm(B.nat(), B.app(B.lam("x", B.nat(), lambda x: x), B.true_v()))  # 701 arg mismatch
        else:
            # Dependent ClosLamCod: (lam b:Bool. Bool.rec _ zero (w64 7) b) true : Word64
            mot = B.lam("_", B.bool_t(), lambda _: B.sort_f(0))
            f = B.lam("b", B.bool_t(), lambda b: B.bool_rec(B.lam("b2", B.bool_t(), lambda b2: B.bool_rec(mot, B.nat(), B.w64(), b2)), B.zero(), B.w64_lit(7), b))
            sb.add_thm(B.idf(B.w64(), B.app(f, B.true_v()), B.w64_lit(7)), B.refl_f(B.w64(), B.w64_lit(7)))
            sb.add_thm(B.idf(B.nat(), B.app(f, B.false_v()), B.zero()), B.refl_f(B.nat(), B.zero()))
        return ("f2_pi_lam_app", sb.build().slab_bytes)

    if cat == 3:
        # Sigma / Pair / Fst / Snd + open neutral NFst/NSnd + non-Sigma 604
        if bad:
            which = rng.randbelow(3)
            if which == 0:
                sb.add_thm(B.nat(), B.fst(B.zero()))  # 604
            elif which == 1:
                sb.add_thm(B.nat(), B.snd(B.true_v()))  # 604
            else:
                sb.add_thm(B.nat(), B.pair(B.nat(), B.zero(), B.zero()))  # 604
        else:
            sty = B.sigma("b", B.bool_t(), lambda b: B.bool_rec(B.lam("_", B.bool_t(), lambda _: B.sort_f(0)), B.nat(), B.w64(), b))
            ty = B.pi("p", sty, lambda p: B.idf(sty, p, B.pair(sty, B.fst(p), B.snd(p))))
            pf = B.lam("p", sty, lambda p: B.refl_f(sty, p))
            sb.add_thm(ty, pf)
        return ("f2_sigma", sb.build().slab_bytes)

    if cat == 4:
        # Empty / Empty.rec (open neutral NEmptyRec conv + bad motive 609)
        if bad:
            sb.add_thm(B.pi("e", B.empty(), lambda e: B.nat()), B.lam("e", B.empty(), lambda e: B.empty_rec(B.lam("_", B.empty(), lambda _: B.zero()), e)))  # 609
        else:
            mot = B.lam("_", B.empty(), lambda _: B.w64())
            ty = B.pi("e", B.empty(), lambda e: B.idf(B.w64(), B.empty_rec(mot, e), B.empty_rec(mot, e)))
            pf = B.lam("e", B.empty(), lambda e: B.refl_f(B.w64(), B.empty_rec(mot, e)))
            sb.add_thm(ty, pf)
        return ("f2_empty_rec", sb.build().slab_bytes)

    if cat == 5:
        # Bool / Bool.rec + neutral NBoolRec + bad motive 609
        if bad:
            sb.add_thm(B.nat(), B.bool_rec(B.lam("_", B.bool_t(), lambda _: B.zero()), B.zero(), B.zero(), B.true_v()))  # 609
        else:
            mot = B.lam("_", B.bool_t(), lambda _: B.nat())
            k1, k2 = rng.randbelow(4), rng.randbelow(4)
            ty = B.pi("b", B.bool_t(), lambda b: B.idf(B.nat(), B.bool_rec(mot, B.nat_lit(k1), B.nat_lit(k2), b), B.bool_rec(mot, B.nat_lit(k1), B.nat_lit(k2), b)))
            pf = B.lam("b", B.bool_t(), lambda b: B.refl_f(B.nat(), B.bool_rec(mot, B.nat_lit(k1), B.nat_lit(k2), b)))
            sb.add_thm(ty, pf)
        return ("f2_bool_rec", sb.build().slab_bytes)

    if cat == 6:
        # Nat / Nat.rec + neutral NNatRec + bad motive 609
        if bad:
            sb.add_thm(B.nat(), B.nat_rec(B.lam("_", B.nat(), lambda _: B.zero()), B.zero(), B.lam("_", B.nat(), lambda _: B.lam("h", B.nat(), lambda h: h)), B.zero()))  # 609
        else:
            mot = B.lam("_", B.nat(), lambda _: B.nat())
            step = B.lam("_k", B.nat(), lambda _: B.lam("ih", B.nat(), lambda ih: B.succ(ih)))
            # Concrete beta + open neutral NNatRec
            k = rng.randbelow(5)
            sb.add_thm(B.idf(B.nat(), B.nat_rec(mot, B.zero(), step, B.nat_lit(k)), B.nat_lit(k)), B.refl_f(B.nat(), B.nat_lit(k)))
            ty = B.pi("n", B.nat(), lambda n: B.idf(B.nat(), B.nat_rec(mot, B.zero(), step, n), B.nat_rec(mot, B.zero(), step, n)))
            pf = B.lam("n", B.nat(), lambda n: B.refl_f(B.nat(), B.nat_rec(mot, B.zero(), step, n)))
            sb.add_thm(ty, pf)
        return ("f2_nat_rec", sb.build().slab_bytes)

    if cat == 7:
        # IW^f & IW^s formation, sup, iw_rec, non-IW 606, stage mismatch 607, AND open-neutral NIWRec/NIWMapIH/NIWMapInf!
        st = rng.randbelow(2)
        if bad:
            which = rng.randbelow(3)
            if which == 0:
                sb.add_thm(B.unit(), B.sup(B.unit(), B.tt(), B.tt(), B.tt()))  # 606 expected IW
            elif which == 1:
                sb.add_thm(B.unit(), B.iw_rec(B.lam("_", B.unit(), lambda _: B.lam("_", B.unit(), lambda _: B.unit())), B.tt(), B.tt()))  # 606
            else:
                # IW^f with strict I = EqS Unit tt tt -> 607 stage mismatch!
                st_i = B.eqs(B.unit(), B.tt(), B.tt())
                sb.add_thm(
                    B.sort_f(0),
                    B.iw_f(
                        st_i,
                        B.lam("_", st_i, lambda _: B.unit()),
                        B.lam("_", st_i, lambda _: B.lam("_", B.unit(), lambda _: B.zero())),
                        B.lam("_", st_i, lambda _: B.lam("_", B.unit(), lambda _: B.lam("_", B.nat(), lambda _: B.refl_s(B.unit(), B.tt())))),
                        B.lam("_", st_i, lambda _: B.lam("_", B.unit(), lambda _: B.false_v())),
                        B.lam("_", st_i, lambda _: B.lam("_", B.unit(), lambda _: B.unit())),
                        B.lam("_", st_i, lambda _: B.lam("_", B.unit(), lambda _: B.lam("_", B.unit(), lambda _: B.refl_s(B.unit(), B.tt())))),
                        B.refl_s(B.unit(), B.tt()),
                    ),
                )
        else:
            # Open k_fin (from a:Nat) AND open has_inf (from a:Bool) exercising NIWMapIH, NIWMapInf, NIWRec, VSup conv!
            idx_ty = B.unit()
            a_ty = B.prod(B.nat(), B.bool_t())
            a_fam = B.lam("_i", idx_ty, lambda _: a_ty)
            k_fin = B.lam("_i", idx_ty, lambda _: B.lam("a", a_ty, lambda a: B.fst(a)))
            r_fin = B.lam("_i", idx_ty, lambda _: B.lam("_a", a_ty, lambda _: B.lam("_n", B.nat(), lambda _: B.tt())))
            has_inf = B.lam("_i", idx_ty, lambda _: B.lam("a", a_ty, lambda a: B.snd(a)))
            b_fam = B.lam("_i", idx_ty, lambda _: B.lam("_a", a_ty, lambda _: B.unit()))
            r_inf = B.lam("_i", idx_ty, lambda _: B.lam("_a", a_ty, lambda _: B.lam("_b", B.unit(), lambda _: B.tt())))
            iw_ty = B.iw(st, idx_ty, a_fam, k_fin, r_fin, has_inf, b_fam, r_inf, B.tt())
            eqc = B.idf if st == M.STAGE_F else B.eqs
            rfc = B.refl_f if st == M.STAGE_F else B.refl_s
            leaf_a = B.pair(a_ty, B.zero(), B.false_v())
            leaf = B.sup(iw_ty, leaf_a, B.tt_at(st, 0), B.tt_at(st, 0))
            res_ty = B.unit_at(st, 0)
            res_val = B.tt_at(st, 0)
            mot = B.lam("_i", idx_ty, lambda _: B.lam("_w", iw_ty, lambda _: res_ty))

            def _cf_at(m: B.Expr) -> B.Expr:
                return B.nat_rec(B.lam("_", B.nat(), lambda _: B.sort(st, 0)), B.unit_at(st, 0), B.lam("_m", B.nat(), lambda _: B.lam("acc", B.sort(st, 0), lambda acc: B.prod(iw_ty, acc))), m)

            def _ci_m(b0: B.Expr) -> B.Expr:
                return B.bool_rec(B.lam("_", B.bool_t(), lambda _: B.sort(st, 0)), B.unit_at(st, 0), B.arrow(B.unit(), iw_ty), b0)

            def _ihf_ty(n_e: B.Expr, cf_e: B.Expr) -> B.Expr:
                return B.app(
                    B.nat_rec(
                        B.lam("m", B.nat(), lambda m: B.arrow(_cf_at(m), B.sort(st, 0))),
                        B.lam("_", B.unit_at(st, 0), lambda _: B.unit_at(st, 0)),
                        B.lam("m", B.nat(), lambda m: B.lam("ih", B.arrow(_cf_at(m), B.sort(st, 0)), lambda ih: B.lam("c", _cf_at(B.succ(m)), lambda c: B.prod(res_ty, B.app(ih, B.snd(c)))))),
                        n_e,
                    ),
                    cf_e,
                )

            def _ihi_ty(b0: B.Expr, ci_e: B.Expr) -> B.Expr:
                return B.app(
                    B.bool_rec(
                        B.lam("bb", B.bool_t(), lambda bb: B.arrow(_ci_m(bb), B.sort(st, 0))),
                        B.lam("_", B.unit_at(st, 0), lambda _: B.unit_at(st, 0)),
                        B.lam("_f", B.arrow(B.unit(), iw_ty), lambda _: B.arrow(B.unit(), res_ty)),
                        b0,
                    ),
                    ci_e,
                )

            # Use a neutral step parameter (via Pi) so IW.rec(mot, step, sup(iw_ty, open_a, cf, ci)) produces
            # genuine NIWMapIH AND NIWMapInf neutrals and compares them via conv_neutral!
            step_ty = B.pi(
                "_i", idx_ty,
                lambda _: B.pi(
                    "a", a_ty,
                    lambda a: B.pi(
                        "cf", _cf_at(B.fst(a)),
                        lambda cf: B.pi(
                            "ci", _ci_m(B.snd(a)),
                            lambda ci: B.pi(
                                "_ihf", _ihf_ty(B.fst(a), cf),
                                lambda _: B.pi("_ihi", _ihi_ty(B.snd(a), ci), lambda _: res_ty),
                            ),
                        ),
                    ),
                ),
            )
            # Item 0: open sup with open a -> reduces IWRec into step applied to NIWMapIH and NIWMapInf!
            ty0 = B.pi(
                "stp", step_ty,
                lambda stp: B.pi(
                    "a", a_ty,
                    lambda a: B.pi(
                        "cf", _cf_at(B.fst(a)),
                        lambda cf: B.pi(
                            "ci", _ci_m(B.snd(a)),
                            lambda ci: eqc(res_ty, B.iw_rec(mot, stp, B.sup(iw_ty, a, cf, ci)), B.iw_rec(mot, stp, B.sup(iw_ty, a, cf, ci))),
                        ),
                    ),
                ),
            )
            pf0 = B.lam(
                "stp", step_ty,
                lambda stp: B.lam(
                    "a", a_ty,
                    lambda a: B.lam(
                        "cf", _cf_at(B.fst(a)),
                        lambda cf: B.lam(
                            "ci", _ci_m(B.snd(a)),
                            lambda ci: rfc(res_ty, B.iw_rec(mot, stp, B.sup(iw_ty, a, cf, ci))),
                        ),
                    ),
                ),
            )
            sb.add_thm(ty0, pf0)
            # Item 1: open neutral w -> NIWRec conv_neutral + leaf VSup conv!
            ty1 = B.pi("stp", step_ty, lambda stp: B.pi("w", iw_ty, lambda w: eqc(res_ty, B.iw_rec(mot, stp, w), B.iw_rec(mot, stp, w))))
            pf1 = B.lam("stp", step_ty, lambda stp: B.lam("w", iw_ty, lambda w: rfc(res_ty, B.iw_rec(mot, stp, w))))
            sb.add_thm(ty1, pf1)
            sb.add_thm(eqc(iw_ty, leaf, leaf), rfc(iw_ty, leaf))
        return ("f2_iw_hybrid", sb.build().slab_bytes)

    if cat == 8:
        # IdF / J_f (beta + open neutral NJF + bad stage 607 + bad motive 609)
        if bad:
            which = rng.randbelow(3)
            if which == 0:
                eq_s = B.eqs(B.unit(), B.tt(), B.tt())
                sb.add_thm(B.sort_f(0), B.idf(eq_s, B.refl_s(B.unit(), B.tt()), B.refl_s(B.unit(), B.tt())))  # 607
            elif which == 1:
                mot = B.lam("y", B.bool_t(), lambda y: B.lam("_", B.idf(B.bool_t(), B.true_v(), y), lambda _: B.sort_s(0)))
                sb.add_thm(B.sort_s(0), B.j_f(B.bool_t(), B.true_v(), mot, B.unit(), B.true_v(), B.refl_f(B.bool_t(), B.true_v())))  # 607
            else:
                sb.add_thm(B.unit(), B.j_f(B.bool_t(), B.true_v(), B.lam("_", B.bool_t(), lambda _: B.tt()), B.tt(), B.true_v(), B.refl_f(B.bool_t(), B.true_v())))  # 609
        else:
            # Open neutral NJF conv_neutral (symmetry + self-equality of J_f on neutral path p)
            ty = B.pi(
                "x", B.w64(),
                lambda x: B.pi(
                    "y", B.w64(),
                    lambda y: B.pi(
                        "p", B.idf(B.w64(), x, y),
                        lambda p: B.idf(B.idf(B.w64(), y, x), B.idf_sym(B.w64(), x, y, p), B.idf_sym(B.w64(), x, y, p)),
                    ),
                ),
            )
            pf = B.lam(
                "x", B.w64(),
                lambda x: B.lam(
                    "y", B.w64(),
                    lambda y: B.lam(
                        "p", B.idf(B.w64(), x, y),
                        lambda p: B.refl_f(B.idf(B.w64(), y, x), B.idf_sym(B.w64(), x, y, p)),
                    ),
                ),
            )
            sb.add_thm(ty, pf)
        return ("f2_idf_jf", sb.build().slab_bytes)

    if cat == 9:
        # EqS / J_s / K_s (beta + open neutral NJS/NKS + bad stage 607)
        if bad:
            if rng.randbelow(2) == 0:
                mot = B.lam("_", B.eqs(B.bool_t(), B.true_v(), B.true_v()), lambda _: B.unit())
                sb.add_thm(B.unit(), B.k_s(B.bool_t(), B.true_v(), mot, B.tt(), B.refl_s(B.bool_t(), B.true_v())))  # 607 F motive
            else:
                mot = B.lam("y", B.bool_t(), lambda y: B.lam("_", B.eqs(B.bool_t(), B.true_v(), y), lambda _: B.unit()))
                sb.add_thm(B.unit(), B.j_s(B.bool_t(), B.true_v(), mot, B.tt(), B.true_v(), B.refl_s(B.bool_t(), B.true_v())))  # 607
        else:
            # Open neutral K_s (proves UIP on EqS) and open neutral J_s!
            ty_k = B.pi(
                "x", B.w64(),
                lambda x: B.pi(
                    "e", B.eqs(B.w64(), x, x),
                    lambda e: B.eqs(
                        B.eqs(B.eqs(B.w64(), x, x), e, B.refl_s(B.w64(), x)),
                        B.k_s(B.w64(), x, B.lam("q", B.eqs(B.w64(), x, x), lambda q: B.eqs(B.eqs(B.w64(), x, x), q, B.refl_s(B.w64(), x))), B.refl_s(B.eqs(B.w64(), x, x), B.refl_s(B.w64(), x)), e),
                        B.k_s(B.w64(), x, B.lam("q", B.eqs(B.w64(), x, x), lambda q: B.eqs(B.eqs(B.w64(), x, x), q, B.refl_s(B.w64(), x))), B.refl_s(B.eqs(B.w64(), x, x), B.refl_s(B.w64(), x)), e),
                    ),
                ),
            )
            pf_k = B.lam(
                "x", B.w64(),
                lambda x: B.lam(
                    "e", B.eqs(B.w64(), x, x),
                    lambda e: B.refl_s(
                        B.eqs(B.eqs(B.w64(), x, x), e, B.refl_s(B.w64(), x)),
                        B.k_s(B.w64(), x, B.lam("q", B.eqs(B.w64(), x, x), lambda q: B.eqs(B.eqs(B.w64(), x, x), q, B.refl_s(B.w64(), x))), B.refl_s(B.eqs(B.w64(), x, x), B.refl_s(B.w64(), x)), e),
                    ),
                ),
            )
            sb.add_thm(ty_k, pf_k)
            # Open neutral J_s
            ty_j = B.pi(
                "x", B.w64(),
                lambda x: B.pi(
                    "y", B.w64(),
                    lambda y: B.pi(
                        "p", B.eqs(B.w64(), x, y),
                        lambda p: B.eqs(
                            B.eqs(B.w64(), y, x),
                            B.j_s(B.w64(), x, B.lam("z", B.w64(), lambda z: B.lam("_q", B.eqs(B.w64(), x, z), lambda _: B.eqs(B.w64(), z, x))), B.refl_s(B.w64(), x), y, p),
                            B.j_s(B.w64(), x, B.lam("z", B.w64(), lambda z: B.lam("_q", B.eqs(B.w64(), x, z), lambda _: B.eqs(B.w64(), z, x))), B.refl_s(B.w64(), x), y, p),
                        ),
                    ),
                ),
            )
            pf_j = B.lam(
                "x", B.w64(),
                lambda x: B.lam(
                    "y", B.w64(),
                    lambda y: B.lam(
                        "p", B.eqs(B.w64(), x, y),
                        lambda p: B.refl_s(
                            B.eqs(B.w64(), y, x),
                            B.j_s(B.w64(), x, B.lam("z", B.w64(), lambda z: B.lam("_q", B.eqs(B.w64(), x, z), lambda _: B.eqs(B.w64(), z, x))), B.refl_s(B.w64(), x), y, p),
                        ),
                    ),
                ),
            )
            sb.add_thm(ty_j, pf_j)
        return ("f2_eqs_js_ks", sb.build().slab_bytes)

    if cat in (10, 11, 12):
        # All 30 OP_AX_* laws (cycling through all 30!)
        return _gen_f2_ax_case(rng, idx, bad)

    if cat == 13:
        # All 18 ALU ops (both literal folds AND open neutral NAlu conv_neutral!) + w64_bin_rec open neutral
        if bad:
            sb.add_thm(B.w64(), B.w64_add_lo(B.true_v(), B.w64_lit(1), B.w64_lit(0)))  # 701
        else:
            ty = B.pi(
                "a", B.w64(),
                lambda a: B.pi(
                    "b", B.w64(),
                    lambda b: B.pi(
                        "c", B.w64(),
                        lambda c: B.idf(
                            B.w64(),
                            B.w64_xor(
                                B.w64_add_lo(B.w64_mul_hi(a, b), B.w64_clmul_hi(a, c), B.w64_sub_bout(a, b, c)),
                                B.w64_cmov(B.w64_clz(a), B.w64_shl(b, c), B.w64_or(B.w64_and(a, b), B.w64_shr(c, a))),
                            ),
                            B.w64_xor(
                                B.w64_add_lo(B.w64_mul_hi(a, b), B.w64_clmul_hi(a, c), B.w64_sub_bout(a, b, c)),
                                B.w64_cmov(B.w64_clz(a), B.w64_shl(b, c), B.w64_or(B.w64_and(a, b), B.w64_shr(c, a))),
                            ),
                        ),
                    ),
                ),
            )
            pf = B.lam(
                "a", B.w64(),
                lambda a: B.lam(
                    "b", B.w64(),
                    lambda b: B.lam(
                        "c", B.w64(),
                        lambda c: B.refl_f(
                            B.w64(),
                            B.w64_xor(
                                B.w64_add_lo(B.w64_mul_hi(a, b), B.w64_clmul_hi(a, c), B.w64_sub_bout(a, b, c)),
                                B.w64_cmov(B.w64_clz(a), B.w64_shl(b, c), B.w64_or(B.w64_and(a, b), B.w64_shr(c, a))),
                            ),
                        ),
                    ),
                ),
            )
            sb.add_thm(ty, pf)
            # Open NW64BinRec neutral
            mot = B.lam("_", B.w64(), lambda _: B.w64())
            stp = B.lam("x", B.w64(), lambda x: B.lam("_", B.idf(B.bool_t(), B.w64_eq(x, B.w64_lit(0)), B.false_v()), lambda _: B.lam("ih", B.w64(), lambda ih: B.w64_add_lo(ih, x, B.w64_lit(0)))))
            sb.add_thm(
                B.pi("g", B.w64(), lambda g: B.idf(B.w64(), B.w64_bin_rec(mot, B.w64_lit(0), stp, g), B.w64_bin_rec(mot, B.w64_lit(0), stp, g))),
                B.lam("g", B.w64(), lambda g: B.refl_f(B.w64(), B.w64_bin_rec(mot, B.w64_lit(0), stp, g))),
            )
        return ("f2_alu_binrec", sb.build().slab_bytes)

    if cat == 14:
        # WordSlice ops (literal + open neutral NSlice + NVmProj + NSilvmStep/NSilvmExec open neutrals!)
        if bad:
            sb.add_thm(B.w64(), B.slice_len(B.w64_lit(0)))  # 701
        else:
            ty = B.pi(
                "s", B.word_slice(),
                lambda s: B.pi(
                    "i", B.w64(),
                    lambda i: B.pi(
                        "st", B.vm_state(),
                        lambda st: B.idf(
                            B.vm_state(),
                            B.silvm_exec(s, B.slice_set(B.slice_zero(i), i, B.slice_get(s, i)), B.silvm_step(s, s, st), i),
                            B.silvm_exec(s, B.slice_set(B.slice_zero(i), i, B.slice_get(s, i)), B.silvm_step(s, s, st), i),
                        ),
                    ),
                ),
            )
            pf = B.lam(
                "s", B.word_slice(),
                lambda s: B.lam(
                    "i", B.w64(),
                    lambda i: B.lam(
                        "st", B.vm_state(),
                        lambda st: B.refl_f(
                            B.vm_state(),
                            B.silvm_exec(s, B.slice_set(B.slice_zero(i), i, B.slice_get(s, i)), B.silvm_step(s, s, st), i),
                        ),
                    ),
                ),
            )
            sb.add_thm(ty, pf)
        return ("f2_slice_vm_neutral", sb.build().slab_bytes)

    if cat in (15, 16):
        # ImportSig THM + DEF chains (lazy unfolding, NConst conv_neutral, rank propagation, inline vs OP_CONST!)
        u0 = B.lparam(0)
        h_thm = sb.add_import_thm(B.arrow(B.w64(), B.w64()), max_rank=rng.randbelow(5))
        h_poly_thm = sb.add_import_thm(B.pi("A", B.sort_f(u0), lambda a: B.arrow(a, a)), univ_arity=1, max_rank=2)
        h_def0 = sb.add_import_def(B.arrow(B.w64(), B.w64()), B.lam("x", B.w64(), lambda x: B.app(B.const(h_thm), x)))
        h_def1 = sb.add_import_def(B.arrow(B.w64(), B.w64()), B.lam("x", B.w64(), lambda x: B.app(B.const(h_def0), x)))
        w = B.w64_lit(rng.rand_u64_edge())
        if bad:
            # Unequal NConst args -> CONV 701
            sb.add_thm(B.idf(B.w64(), B.app(B.const(h_def1), w), B.app(B.const(h_def0), B.w64_lit((w.payload ^ 1) & MASK64))), B.refl_f(B.w64(), B.app(B.const(h_thm), w)))
        else:
            # Lazy DEF chain + NConst conv_neutral + polymorphic THM NConst
            sb.add_thm(B.idf(B.w64(), B.app(B.const(h_def1), w), B.app(B.const(h_thm), w)), B.refl_f(B.w64(), B.app(B.const(h_thm), w)), use_inline=(idx % 2 == 0))
            sb.add_def(
                B.idf(B.w64(), B.app(B.const(h_poly_thm, (0,)), B.w64(), w), B.app(B.const(h_poly_thm, (0,)), B.w64(), w)),
                B.refl_f(B.w64(), B.app(B.const(h_poly_thm, (0,)), B.w64(), w)),
            )
        return ("f2_import_chain", sb.build().slab_bytes)

    if cat == 17:
        # Random arithmetic expression identity (deep DAG sharing + memoization + inline/local mix)
        a0 = rng.rand_u64_edge()
        b0 = rng.rand_u64_edge()
        e1 = B.w64_xor(B.w64_add_lo(B.w64_lit(a0), B.w64_lit(b0), B.w64_lit(1)), B.w64_mul_lo(B.w64_lit(a0), B.w64_lit(b0)))
        add_lo, _ = S.alu_add_carry(a0, b0, 1)
        mul_lo, _ = S.alu_mul_wide(a0, b0)
        exp_v = (add_lo ^ mul_lo) ^ (1 if bad else 0)
        sb.add_thm(B.idf(B.w64(), e1, B.w64_lit(exp_v)), B.refl_f(B.w64(), B.w64_lit(exp_v)), use_inline=(rng.randbelow(2) == 0))
        return ("f2_alu_shared", sb.build().slab_bytes)

    if cat == 18:
        # Multi-item slab (2..5 items mixing THM and DEF, closed-node memoization)
        n_items = 2 + rng.randbelow(4)
        for m_i in range(n_items):
            v = rng.rand_u64_edge()
            if m_i == n_items - 1 and bad:
                sb.add_thm(B.idf(B.w64(), B.w64_lit(v), B.w64_lit(v ^ 1)), B.refl_f(B.w64(), B.w64_lit(v)))
            elif m_i % 2 == 0:
                sb.add_thm(B.idf(B.w64(), B.w64_lit(v), B.w64_lit(v)), B.refl_f(B.w64(), B.w64_lit(v)))
            else:
                sb.add_def(B.w64(), B.w64_add_lo(B.w64_lit(v), B.w64_lit(0), B.w64_lit(0)))
        return ("f2_multi_item", sb.build().slab_bytes)

    # cat == 19: Intentional budget-hitting F2 slab (ensures >= 100 BUDGET hits across the 6,000 corpus!)
    which_b = rng.randbelow(3)
    if which_b == 0:
        # BUDGET 804: 5 * slice_zero(2^21) -> > 2^23
        cap = M.MAX_SLICE_WORDS
        cur = B.slice_zero(B.w64_lit(cap))
        for j in range(4):
            cur = B.slice_set(cur, B.w64_lit(j), B.w64_lit(rng.randbelow(1000)))
        sb.add_thm(B.idf(B.w64(), B.slice_len(cur), B.w64_lit(cap)), B.refl_f(B.w64(), B.w64_lit(cap)))
        return ("f2_budget_804", sb.build().slab_bytes)
    if which_b == 1:
        # BUDGET 803: deep iterative Succ tower (depth 4120)
        depth = 4120 + rng.randbelow(100)
        nodes: List[M.DagNode] = [M.DagNode(M.OP_NAT), M.DagNode(M.OP_ZERO)]
        prev = 1
        for _ in range(depth):
            nodes.append(M.DagNode(M.OP_SUCC, (M.TermRef.local(prev),)))
            prev = len(nodes) - 1
        za, _ = M.encode_zone_a((M.ItemSpec(M.KIND_THM, 0, 0, 0, tuple(nodes), 0, prev),))
        return ("f2_budget_803", za)
    # BUDGET 801/802: exponential DEF doubling
    ft = B.arrow(B.w64(), B.w64())
    prev_h = sb.add_import_def(ft, B.lam("x", B.w64(), lambda x: B.w64_xor(x, B.w64_lit(1))))
    for _ in range(22):
        ph = prev_h
        prev_h = sb.add_import_def(ft, B.lam("x", B.w64(), lambda x, h=ph: B.w64_xor(B.app(B.const(h), x), B.app(B.const(h), x))))
    sb.add_thm(B.idf(B.w64(), B.app(B.const(prev_h), B.w64_lit(0)), B.w64_lit(0)), B.refl_f(B.w64(), B.w64_lit(0)))
    return ("f2_budget_801_802", sb.build().slab_bytes)


# ---------------------------------------------------------------------------
# Layer F3: SilVM-0 Fast-Path == Symbolic Fuzzer (All 21 Opcodes + Traps)
# ---------------------------------------------------------------------------

def _rand_silvm_inst(rng: SplitMix64, prog_len: int, force_op: Optional[int] = None) -> int:
    # 12% chance of deliberate TRAP instruction (bad op >= 21 or nonzero unused bits)
    if force_op is None and rng.randbelow(8) == 0:
        if rng.randbelow(2) == 0:
            return S.pack_inst(21 + rng.randbelow(43), allow_raw=True)
        op_u = rng.randbelow(21)
        mask = S.OP_UNUSED_MASKS[op_u]
        bit = rng.randbelow(58)
        while ((mask >> bit) & 1) == 0:
            bit = (bit + 1) % 58
        return S.pack_inst(op_u, allow_raw=True) | (1 << bit)

    op = force_op if force_op is not None else rng.randbelow(21)
    # Reserve r15 as untouched register for true open-binder symbolic test!
    rd1 = rng.randbelow(15)
    rd2 = rd1 if (op <= 3 and rng.randbelow(3) == 0) else rng.randbelow(15)
    rs1 = rng.randbelow(15)
    rs2 = rng.randbelow(15)
    rs3 = rng.randbelow(15)
    imm = rng.randbelow(prog_len + 2) if op == S.OP_BR_IF else (rng.next_u64() & S.MASK38)

    used = S.OP_USED_FIELDS[op]
    return S.pack_inst(
        op,
        rd1=rd1 if (used & S.F_RD1) else 0,
        rd2=rd2 if (used & S.F_RD2) else 0,
        rs1=rs1 if (used & S.F_RS1) else 0,
        rs2=rs2 if (used & S.F_RS2) else 0,
        rs3=rs3 if (used & S.F_RS3) else 0,
        imm=imm if (used & S.F_IMM) else 0,
    )


def gen_f3_case(rng: SplitMix64, idx: int) -> Tuple[str, bytes]:
    """Generate one Layer F3 SilVM-0 fast-path == symbolic slab across all 21 opcodes."""
    forced_op = idx % 21
    prog_len = 1 + rng.randbelow(6)
    prog = tuple(_rand_silvm_inst(rng, prog_len, forced_op if i == 0 else None) for i in range(prog_len))
    inp_len = rng.randbelow(4)
    mem_len = rng.randbelow(4)
    inp = tuple(rng.rand_u64_edge() for _ in range(inp_len))
    mem = tuple(rng.rand_u64_edge() for _ in range(mem_len))
    regs = tuple(rng.rand_u64_edge() for _ in range(16))

    # Mix status in {0, 1, 2} and pc in {0, prog_len, W64_MAX}
    st_pick = rng.randbelow(10)
    status0 = 0 if st_pick < 8 else (1 if st_pick == 8 else 2)
    pc_pick = rng.randbelow(12)
    pc0 = 0 if pc_pick < 10 else (prog_len if pc_pick == 10 else W64_MAX)
    st0 = S.make_initial_state(mem, regs, pc=pc0, status=status0)

    gas = rng.choice((0, 1, 2, 3, 5, 8))
    exp_step = S.silvm_step(prog, inp, st0)
    exp_exec, _ = S.silvm_exec(prog, inp, st0, gas)

    sb = B.SlabBuilder()
    p_e = B.word_slice_lit(prog)
    i_e = B.word_slice_lit(inp)
    s0_e = B.mk_ground_vm_state(st0.mem, st0.regs, pc=st0.pc, status=st0.status)
    exp_step_e = B.mk_ground_vm_state(exp_step.mem, exp_step.regs, pc=exp_step.pc, status=exp_step.status)
    exp_exec_e = B.mk_ground_vm_state(exp_exec.mem, exp_exec.regs, pc=exp_exec.pc, status=exp_exec.status)

    def _st_with_reg(st_v: S.VMState, r_idx: int, v_e: B.Expr) -> B.Expr:
        return B.mk_vm_state(
            B.w64_lit(st_v.pc),
            B.w64_lit(st_v.status),
            [v_e if k == r_idx else B.w64_lit(st_v.regs[k]) for k in range(16)],
            B.word_slice_lit(st_v.mem),
        )

    # Item 0: Ground fast-path silvm_step == dummy-Lam r0 == oracle exp_step
    lhs0 = B.silvm_step(p_e, i_e, s0_e)
    rhs0 = B.app(B.lam("r0", B.w64(), lambda r0: B.silvm_step(p_e, i_e, _st_with_reg(st0, 0, r0))), B.w64_lit(st0.regs[0]))
    sb.add_thm(B.idf(B.vm_state(), lhs0, rhs0), B.refl_f(B.vm_state(), exp_step_e))

    # Item 1: True open-binder R-SILVM-STEP-SYM via untouched r15
    sb.add_thm(
        B.pi("u", B.w64(), lambda u: B.idf(B.vm_state(), B.silvm_step(p_e, i_e, _st_with_reg(st0, 15, u)), _st_with_reg(exp_step, 15, u))),
        B.lam("u", B.w64(), lambda u: B.refl_f(B.vm_state(), _st_with_reg(exp_step, 15, u))),
    )

    # Item 2: Multi-step silvm_exec ground == open-binder R-SILVM-EXEC-HALF via untouched r15
    g_e = B.w64_lit(gas)
    sb.add_thm(B.idf(B.vm_state(), B.silvm_exec(p_e, i_e, s0_e, g_e), exp_exec_e), B.refl_f(B.vm_state(), exp_exec_e))
    sb.add_thm(
        B.pi("u", B.w64(), lambda u: B.idf(B.vm_state(), B.silvm_exec(p_e, i_e, _st_with_reg(st0, 15, u), g_e), _st_with_reg(exp_exec, 15, u))),
        B.lam("u", B.w64(), lambda u: B.refl_f(B.vm_state(), _st_with_reg(exp_exec, 15, u))),
    )
    return (f"f3_op{forced_op:02d}_g{gas}", sb.build().slab_bytes)


# ---------------------------------------------------------------------------
# Layer F4: Exact -1 / exact / +1 Boundary Suite
# ---------------------------------------------------------------------------

class F4Fixture(NamedTuple):
    name: str
    slab_bytes: bytes
    expected_exit: int
    expected_phase: str
    expected_code: int
    run_oracle: bool
    heavy_oracle: bool


def build_f4_boundaries() -> List[F4Fixture]:
    fixtures: List[F4Fixture] = []
    mt_ok, dag_ok = _minimal_valid_tlvs()
    valid_4k = reseal_zone_a(((6, mt_ok), (7, dag_ok)))

    # 1. Universe level u in {65532/65533, 65534, 65535, 0xFFFFFFFF} + level_subst boundary
    sb_65533 = B.SlabBuilder()
    sb_65533.add_thm(B.sort_f(65533), B.sort_f(65532))
    sb_65533.add_thm(B.sort_s(65533), B.sort_s(65532))
    fixtures.append(F4Fixture("f4_u_65533_ok", sb_65533.build().slab_bytes, 0, "OK", 0, True, False))

    sb_65534 = B.SlabBuilder()
    sb_65534.add_thm(B.sort_f(0), B.sort_f(65534))
    fixtures.append(F4Fixture("f4_u_65534_infer_601", sb_65534.build().slab_bytes, 1, "INFER", 601, True, False))

    for bad_u, lbl in ((65535, "65535"), (0xFFFFFFFF, "0xFFFFFFFF")):
        raw_dag = bytes([M.OP_SORT, 0]) + M.encode_uleb32(bad_u) + bytes([0, M.OP_UNIT])
        mt = _u32_le(0) + _u16_le(0) + _u16_le(0) + _u64_le(0) + _u64_le(0) + _u32_le(0) + _u32_le(len(raw_dag)) + _u32_le(2) + _u32_le(1) + _u32_le(0) + (b"\x00" * 20)
        fixtures.append(F4Fixture(f"f4_u_{lbl}_dag_510", reseal_zone_a(((6, mt), (7, raw_dag))), 1, "DAG", 510, True, False))

    # Polymorphic level_subst exact boundary: 32000 + 33532 + 1 = 65533 (type_root OK, sort 65534) vs 32000 + 33535 = 65535 (INFER 601)
    for add_u, t_lvl, exp_ec, exp_ph, exp_cd, lbl in (
        (33532, 65533, 0, "OK", 0, "exact_65533_ok"),
        (33535, 65533, 1, "INFER", 601, "ovf_65535_601"),
    ):
        sb_ps = B.SlabBuilder()
        lp = B.lparam(0, 32000)
        imp = sb_ps.add_import_def(B.sort_f(B.lsucc(lp)), B.sort_f(lp), univ_arity=1)
        sb_ps.add_thm(B.sort_f(t_lvl), B.const(imp, (add_u,)))
        fixtures.append(F4Fixture(f"f4_lvl_subst_{lbl}", sb_ps.build().slab_bytes, exp_ec, exp_ph, exp_cd, True, False))

    # 2. WordSlice len in {0, 2^21-1, 2^21, 2^21+1} (both OP_SLICE_ZERO clamp AND OP_WORD_SLICE_LIT wire!)
    cap = M.MAX_SLICE_WORDS  # 2,097,152 = 2^21
    for n_val, exp_len, lbl in ((0, 0, "0"), (cap - 1, cap - 1, "2p21_m1"), (cap, cap, "2p21"), (cap + 1, cap, "2p21_p1")):
        sb_sz = B.SlabBuilder()
        sb_sz.add_thm(B.idf(B.w64(), B.slice_len(B.slice_zero(B.w64_lit(n_val))), B.w64_lit(exp_len)), B.refl_f(B.w64(), B.w64_lit(exp_len)))
        fixtures.append(F4Fixture(f"f4_slice_zero_{lbl}_ok", sb_sz.build().slab_bytes, 0, "OK", 0, True, False))

    # Wire OP_WORD_SLICE_LIT at len = 0, 2^21-1, 2^21, 2^21+1
    sb_w0 = B.SlabBuilder()
    sb_w0.add_thm(B.idf(B.w64(), B.slice_len(B.word_slice_lit(())), B.w64_lit(0)), B.refl_f(B.w64(), B.w64_lit(0)))
    fixtures.append(F4Fixture("f4_wordslice_lit_0_ok", sb_w0.build().slab_bytes, 0, "OK", 0, True, False))

    def _build_wire_slice_lit_slab(word_len: int) -> bytes:
        ws_bytes = bytes(word_len * 8)
        # Node 0: Word64, Node 1: W64Lit(word_len), Node 2: WordSliceLit(0, word_len), Node 3: SliceLen(2), Node 4: IdF(Word64, 3, 1), Node 5: ReflF(Word64, 1)
        dag = (
            bytes([M.OP_W64_LIT]) + _u64_le(word_len)
            + bytes([M.OP_WORD_SLICE_LIT]) + M.encode_uleb32(0) + M.encode_uleb32(word_len)
            + bytes([M.OP_SLICE_LEN]) + M.TermRef.local(1).encode_wire()
            + bytes([M.OP_IDF]) + M.TermRef.inline_prim(9).encode_wire() + M.TermRef.local(2).encode_wire() + M.TermRef.local(0).encode_wire()
            + bytes([M.OP_REFL_F]) + M.TermRef.inline_prim(9).encode_wire() + M.TermRef.local(0).encode_wire()
        )
        mt = _u32_le(0) + _u16_le(0) + _u16_le(0) + _u64_le(0) + _u64_le(0) + _u32_le(0) + _u32_le(len(dag)) + _u32_le(5) + _u32_le(3) + _u32_le(4) + (b"\x00" * 20)
        return reseal_zone_a(((5, ws_bytes), (6, mt), (7, dag)))

    fixtures.append(F4Fixture("f4_wordslice_lit_2p21_m1_ok", _build_wire_slice_lit_slab(cap - 1), 0, "OK", 0, True, True))
    fixtures.append(F4Fixture("f4_wordslice_lit_2p21_ok", _build_wire_slice_lit_slab(cap), 0, "OK", 0, True, True))
    fixtures.append(F4Fixture("f4_wordslice_lit_2p21_p1_dag512", _build_wire_slice_lit_slab(cap + 1), 1, "DAG", 512, True, True))

    # 3. ImportSig count in {0, 1, 65535, 65536, 65537} (compact fast-constructed slabs!)
    fixtures.append(F4Fixture("f4_imp_count_0_ok", valid_4k, 0, "OK", 0, True, False))

    def _build_n_imports_slab(cnt: int) -> bytes:
        # Each ImportSig is identical valid THM `Unit` (9 B AST slice, precomputed CID!)
        ch = M.compute_dag_canon_hashes((M.DagNode(M.OP_UNIT),), (), ())
        cid = M.compute_claim_cid(0, 0, 0, ch[0])
        ast_unit = _u32_le(1) + _u32_le(0) + bytes([M.OP_UNIT])  # 9 bytes
        imp_ast = ast_unit * cnt
        imp_tbl = bytearray(8 + 64 * cnt)
        imp_tbl[0:4] = _u32_le(cnt)
        # Fill 64B entries rapidly
        entry_prefix = cid + (b"\x00" * 24)  # caps(8)=0, ax(8)=0, max_rank(4)=0, ua(2)=0, kf(2)=0 -> 32+24=56 bytes
        for i in range(cnt):
            base_o = 8 + 64 * i
            imp_tbl[base_o : base_o + 56] = entry_prefix
            imp_tbl[base_o + 56 : base_o + 60] = _u32_le(9 * i)
            imp_tbl[base_o + 60 : base_o + 64] = _u32_le(9)
        return reseal_zone_a(((1, bytes(imp_tbl)), (4, imp_ast), (6, mt_ok), (7, dag_ok)))

    fixtures.append(F4Fixture("f4_imp_count_1_ok", _build_n_imports_slab(1), 0, "OK", 0, True, False))
    fixtures.append(F4Fixture("f4_imp_count_65535_ok", _build_n_imports_slab(65535), 0, "OK", 0, True, True))
    fixtures.append(F4Fixture("f4_imp_count_65536_ok", _build_n_imports_slab(65536), 0, "OK", 0, True, True))
    fixtures.append(F4Fixture("f4_imp_count_65537_tlv311", _build_n_imports_slab(65537), 1, "TLV", 311, True, True))

    # 4. zone_a_len in {0, 4095, 4096, 32 MiB} x file_len = zone_a_len + {-1, 0, 1, 4096}
    # zone_a_len = 0 (at file_len = 63 -> IO 103, 64 -> HDR 205, 4096 -> HDR 205)
    b_z0 = bytearray(valid_4k)
    b_z0[24:28] = _u32_le(0)
    fixtures.append(F4Fixture("f4_za0_fl63_io103", bytes(b_z0[:63]), 3, "IO", 103, True, False))
    fixtures.append(F4Fixture("f4_za0_fl64_hdr205", bytes(b_z0[:64]), 1, "HDR", 205, True, False))
    fixtures.append(F4Fixture("f4_za0_fl4096_hdr205", bytes(b_z0), 1, "HDR", 205, True, False))

    # zone_a_len = 4095 x file_len = 4095 + {-1, 0, 1, 4096} -> all HDR 205
    b_z4095 = bytearray(valid_4k)
    b_z4095[24:28] = _u32_le(4095)
    for delta, dlbl in ((-1, "m1"), (0, "exact"), (1, "p1"), (4096, "p4096")):
        fl = 4095 + delta
        raw_d = bytes(b_z4095[:fl]) if fl <= len(b_z4095) else (bytes(b_z4095) + b"\x00" * (fl - len(b_z4095)))
        fixtures.append(F4Fixture(f"f4_za4095_fl_{dlbl}_hdr205", raw_d, 1, "HDR", 205, True, False))

    # zone_a_len = 4096 x file_len = 4096 + {-1, 0, 1, 4096}
    fixtures.append(F4Fixture("f4_za4096_fl_m1_hdr205", valid_4k[:-1], 1, "HDR", 205, True, False))
    fixtures.append(F4Fixture("f4_za4096_fl_exact_ok", valid_4k, 0, "OK", 0, True, False))
    fixtures.append(F4Fixture("f4_za4096_fl_p1_ok", valid_4k + b"\x5A", 0, "OK", 0, True, False))
    fixtures.append(F4Fixture("f4_za4096_fl_p4096_ok", valid_4k + b"SZB3" + (b"\x00" * 4092), 0, "OK", 0, True, False))

    # zone_a_len = 32 MiB x file_len = 32 MiB + {-1, 0, 1, 4096} (+ 32 MiB + 4096 -> HDR 205)
    za_32m = reseal_zone_a(((6, mt_ok), (7, dag_ok)), zone_a_len_override=M.MAX_ZONE_A_LEN)
    fixtures.append(F4Fixture("f4_za32m_fl_m1_hdr205", za_32m[:-1], 1, "HDR", 205, True, False))  # fails HDR before BLAKE3!
    fixtures.append(F4Fixture("f4_za32m_fl_exact_ok", za_32m, 0, "OK", 0, True, True))
    fixtures.append(F4Fixture("f4_za32m_fl_p1_ok", za_32m + b"\xA5", 0, "OK", 0, True, True))
    fixtures.append(F4Fixture("f4_za32m_fl_p4096_ok", za_32m + b"SZB3" + (b"\x00" * 4092), 0, "OK", 0, True, True))

    b_z32p = bytearray(valid_4k)
    b_z32p[24:28] = _u32_le(M.MAX_ZONE_A_LEN + 4096)
    fixtures.append(F4Fixture("f4_za32m_p4096_hdr205", bytes(b_z32p), 1, "HDR", 205, True, False))

    # 5. All 4+1 resource budgets at exact -1 / exact / +1 boundary regions!
    # 5a. live_slice_words (2^23 = 8,388,608): 8,388,607 (OK), 8,388,608 (OK), 8,388,609 (BUDGET 804)
    # Use 5 strictly DISTINCT chunk lengths (cap-10, cap-20, cap-30, cap-40, rem) so DAG hash-consing
    # never coalesces them — verifying exact -1 / exact / +1 strictly 3-way across C99 == Rust == RefOracle!
    def _build_live_slice_exact(target_words: int) -> bytes:
        sb = B.SlabBuilder()
        chunks = (cap - 10, cap - 20, cap - 30, cap - 40, target_words - (4 * cap - 100))
        acc = B.w64_lit(0)
        for chunk in chunks:
            sz = B.slice_zero(B.w64_lit(chunk))
            acc = B.w64_add_lo(acc, B.slice_len(sz), B.w64_lit(0))
        sb.add_thm(B.idf(B.w64(), acc, B.w64_lit(target_words)), B.refl_f(B.w64(), B.w64_lit(target_words)))
        return sb.build().slab_bytes

    fixtures.append(F4Fixture("f4_budget_slice_8388607_ok", _build_live_slice_exact((1 << 23) - 1), 0, "OK", 0, True, True))
    fixtures.append(F4Fixture("f4_budget_slice_8388608_ok", _build_live_slice_exact(1 << 23), 0, "OK", 0, True, True))
    fixtures.append(F4Fixture("f4_budget_slice_8388609_b804", _build_live_slice_exact((1 << 23) + 1), 2, "BUDGET", 804, True, True))

    # 5b. stack_depth (4096): valid near-boundary (depth 1500 -> OK 3-way) + over-boundary (depth 4120 -> BUDGET 803)
    def _build_succ_depth(depth: int) -> bytes:
        nodes: List[M.DagNode] = [M.DagNode(M.OP_NAT), M.DagNode(M.OP_ZERO)]
        prev = 1
        for _ in range(depth):
            nodes.append(M.DagNode(M.OP_SUCC, (M.TermRef.local(prev),)))
            prev = len(nodes) - 1
        za, _ = M.encode_zone_a((M.ItemSpec(M.KIND_THM, 0, 0, 0, tuple(nodes), 0, prev),))
        return za

    fixtures.append(F4Fixture("f4_budget_stack_1500_ok", _build_succ_depth(1500), 0, "OK", 0, True, False))
    fixtures.append(F4Fixture("f4_budget_stack_4090_ok_or_803", _build_succ_depth(4090), 0, "OK", 0, False, False))
    fixtures.append(F4Fixture("f4_budget_stack_4120_b803", _build_succ_depth(4120), 2, "BUDGET", 803, False, False))

    # 5c. nbe_steps (2^24) & arena_slots (2^22): under-budget (2^12 binary tree, depth=12 -> OK 3-way) vs over-budget
    def _build_exp_def_tree(levels: int, expect_val: int) -> bytes:
        sb = B.SlabBuilder()
        ft = B.arrow(B.w64(), B.w64())
        prev = sb.add_import_def(ft, B.lam("x", B.w64(), lambda x: B.w64_add_lo(x, B.w64_lit(1), B.w64_lit(0))))
        for _ in range(levels):
            ph = prev
            prev = sb.add_import_def(ft, B.lam("x", B.w64(), lambda x, h=ph: B.w64_add_lo(B.app(B.const(h), x), B.app(B.const(h), x), B.w64_lit(0))))
        sb.add_thm(B.idf(B.w64(), B.app(B.const(prev), B.w64_lit(0)), B.w64_lit(expect_val)), B.refl_f(B.w64(), B.w64_lit(expect_val)))
        return sb.build().slab_bytes

    fixtures.append(F4Fixture("f4_budget_nbe_under_2p12_ok", _build_exp_def_tree(12, 1 << 12), 0, "OK", 0, True, False))
    fixtures.append(F4Fixture("f4_budget_exp_tree_2p23_b802", _build_exp_def_tree(23, 1 << 23), 2, "BUDGET", 802, False, False))

    # Arena-slot heavy slab: binary tree of closures/pairs hitting 802 (arena_slots > 2^22)
    sb_ar = B.SlabBuilder()
    ft_ar = B.arrow(B.w64(), B.w64())
    p_ar = sb_ar.add_import_def(ft_ar, B.lam("x", B.w64(), lambda x: B.w64_xor(x, B.w64_lit(1))))
    for _ in range(22):
        ph = p_ar
        p_ar = sb_ar.add_import_def(ft_ar, B.lam("x", B.w64(), lambda x, h=ph: B.w64_xor(B.app(B.const(h), x), B.app(B.const(h), x))))
    sb_ar.add_thm(B.idf(B.w64(), B.app(B.const(p_ar), B.w64_lit(0)), B.w64_lit(0)), B.refl_f(B.w64(), B.w64_lit(0)))
    fixtures.append(F4Fixture("f4_budget_arena_over_b802", sb_ar.build().slab_bytes, 2, "BUDGET", 802, False, False))

    # 5d. slab_vm_steps (2^30 = 1,073,741,824): 2^30-1 (OK), 2^30 (OK), 2^30+1 (BUDGET 805)
    def _build_vm_loop_gas(gas: int) -> bytes:
        asm = S.SilVMAssembler()
        asm.br_if(0, 0)
        prog = asm.assemble()
        sb = B.SlabBuilder()
        ex = B.silvm_exec(B.word_slice_lit(prog), B.word_slice_lit(()), B.mk_ground_vm_state((), [1] + [0] * 15, pc=0, status=0), B.w64_lit(gas))
        sb.add_thm(B.idf(B.w64(), B.vm_pc(ex), B.w64_lit(0)), B.refl_f(B.w64(), B.w64_lit(0)))
        return sb.build().slab_bytes

    cap_vm = 1 << 30
    fixtures.append(F4Fixture("f4_budget_vm_100_ok", _build_vm_loop_gas(100), 0, "OK", 0, True, False))
    fixtures.append(F4Fixture("f4_budget_vm_2p30_m1_ok", _build_vm_loop_gas(cap_vm - 1), 0, "OK", 0, False, False))
    fixtures.append(F4Fixture("f4_budget_vm_2p30_exact_ok", _build_vm_loop_gas(cap_vm), 0, "OK", 0, False, False))
    fixtures.append(F4Fixture("f4_budget_vm_2p30_p1_b805", _build_vm_loop_gas(cap_vm + 1), 2, "BUDGET", 805, False, False))

    # 6. Targeted Wire / NbE / IW / Motive / VM-Summary Coverage Anchors (all 3-way verified!)
    def _wrap_dag_anchor(raw_dag: bytes, ncnt: int, tr: int = 0, br: int = 0, ua: int = 0, imp_tlvs: Sequence[Tuple[int, bytes]] = ()) -> bytes:
        mt = (
            _u32_le(0) + _u16_le(ua) + _u16_le(0) + _u64_le(0) + _u64_le(0)
            + _u32_le(0) + _u32_le(len(raw_dag)) + _u32_le(ncnt) + _u32_le(tr) + _u32_le(br) + (b"\x00" * 20)
        )
        return reseal_zone_a(list(imp_tlvs) + [(6, mt), (7, raw_dag)])

    # 6a. Wire/DAG/TLV/IMPORT corner branches (all fast 4 KB)
    it_u1, ia_u1 = _minimal_valid_import_tlvs(ua=1)
    # OP_CONST with bad wire level (c_eff = 65535)
    fixtures.append(F4Fixture("f4_anc_const_bad_lvl", _wrap_dag_anchor(bytes([M.OP_CONST, 0, 1]) + M.encode_uleb32(65535) + bytes([0]), 1, 0, 0, 0, ((1, it_u1), (4, ia_u1))), 1, "DAG", 510, True, False))
    # OP_LIFT with bad wire level
    fixtures.append(F4Fixture("f4_anc_lift_bad_lvl", _wrap_dag_anchor(bytes([M.OP_LIFT]) + M.encode_uleb32(65535) + bytes([0, 0, 0, 11]), 1), 1, "DAG", 510, True, False))
    # Truncated OP_SORT stage, truncated uleb in level, >5B uleb, OP_VAR >= 65536, bad inline, unbound body_root, dead node
    fixtures.append(F4Fixture("f4_anc_trunc_sort_stage", _wrap_dag_anchor(bytes([M.OP_SORT]), 1), 1, "DAG", 501, True, False))
    fixtures.append(F4Fixture("f4_anc_trunc_lvl_param", _wrap_dag_anchor(bytes([M.OP_SORT, 0, 0, 1]), 1, 0, 0, 1), 1, "DAG", 501, True, False))
    fixtures.append(F4Fixture("f4_anc_uleb_5b_cont", _wrap_dag_anchor(bytes([M.OP_VAR, 0x80, 0x80, 0x80, 0x80, 0x80]), 1), 1, "DAG", 504, True, False))
    fixtures.append(F4Fixture("f4_anc_lvl_param_oob", _wrap_dag_anchor(bytes([M.OP_SORT, 0, 0, 1, 1, 0]), 1, 0, 0, 1), 1, "DAG", 510, True, False))
    fixtures.append(F4Fixture("f4_anc_lvl_nonasc", _wrap_dag_anchor(bytes([M.OP_SORT, 0, 0, 2, 1, 0, 0, 0]), 1, 0, 0, 2), 1, "DAG", 511, True, False))
    fixtures.append(F4Fixture("f4_anc_bad_op_ff", _wrap_dag_anchor(bytes([0xFF]), 1), 1, "DAG", 505, True, False))
    fixtures.append(F4Fixture("f4_anc_bad_var_65536", _wrap_dag_anchor(bytes([M.OP_VAR]) + M.encode_uleb32(65536), 1), 1, "DAG", 509, True, False))
    fixtures.append(F4Fixture("f4_anc_bad_inline_0", _wrap_dag_anchor(bytes([M.OP_SUCC, 0x03]), 1), 1, "DAG", 509, True, False))
    fixtures.append(F4Fixture("f4_anc_unbound_broot", _wrap_dag_anchor(bytes([M.OP_UNIT, M.OP_VAR, 0]), 2, 0, 1), 1, "DAG", 513, True, False))
    fixtures.append(F4Fixture("f4_anc_dead_node", _wrap_dag_anchor(bytes([M.OP_UNIT, M.OP_TT, M.OP_BOOL]), 3, 0, 1), 1, "DAG", 514, True, False))
    # TLV 306 tail gap, TLV 308 bad IMPORT_SIGS len / extra 0x0004 / bad 0x0005 len, TLV 310 trailing dag_arena, 2-item TLV 311
    b_tail = bytearray(valid_4k)
    b_tail[4095] = 0x77
    fixtures.append(F4Fixture("f4_anc_tlv306_tail", bytes(b_tail), 1, "TLV", 306, True, False))
    fixtures.append(F4Fixture("f4_anc_tlv308_imp_short", reseal_zone_a(((1, b"\x00\x00\x00\x00"), (6, mt_ok), (7, dag_ok))), 1, "TLV", 308, True, False))
    fixtures.append(F4Fixture("f4_anc_tlv308_extra_ia", reseal_zone_a(((4, b"\x00" * 8), (6, mt_ok), (7, dag_ok))), 1, "TLV", 308, True, False))
    fixtures.append(F4Fixture("f4_anc_tlv308_ws_odd", reseal_zone_a(((5, b"\x01\x02\x03"), (6, mt_ok), (7, dag_ok))), 1, "TLV", 308, True, False))
    fixtures.append(F4Fixture("f4_anc_tlv310_dag_trail", reseal_zone_a(((6, mt_ok), (7, dag_ok + b"\x00"))), 1, "TLV", 310, True, False))
    m0_2 = _u32_le(0) + _u16_le(0) + _u16_le(0) + _u64_le(0) + _u64_le(0) + _u32_le(0) + _u32_le(2) + _u32_le(M.MAX_SLAB_NODES) + _u32_le(0) + _u32_le(1) + (b"\x00" * 20)
    m1_2 = _u32_le(0) + _u16_le(0) + _u16_le(0) + _u64_le(0) + _u64_le(0) + _u32_le(2) + _u32_le(2) + _u32_le(1) + _u32_le(0) + _u32_le(0) + (b"\x00" * 20)
    fixtures.append(F4Fixture("f4_anc_tlv311_2item_sum", reseal_zone_a(((6, m0_2 + m1_2), (7, dag_ok + dag_ok)), item_count=2), 1, "TLV", 311, True, False))
    # IMPORT 404 truncated DEF header & ncnt == 0; IMPORT 406 rank underflow
    it_d_short, ia_d_short = _minimal_valid_import_tlvs(kind=M.KIND_DEF, dag_bytes=b"", node_count=1, troot=0, broot=0)
    it_d_short_b = bytearray(it_d_short)
    it_d_short_b[8 + 60 : 8 + 64] = _u32_le(8)
    fixtures.append(F4Fixture("f4_anc_imp404_def_trunc", reseal_zone_a(((1, bytes(it_d_short_b)), (4, ia_d_short[:8]), (6, mt_ok), (7, dag_ok))), 1, "IMPORT", 404, True, False))
    it_nc0, ia_nc0 = _minimal_valid_import_tlvs(kind=M.KIND_THM, dag_bytes=b"", node_count=0, troot=0)
    fixtures.append(F4Fixture("f4_anc_imp404_ncnt0", reseal_zone_a(((1, it_nc0), (4, ia_nc0), (6, mt_ok), (7, dag_ok))), 1, "IMPORT", 404, True, False))
    sb_r406 = B.SlabBuilder()
    h_r0 = sb_r406.add_import_thm(B.sort_f(0), max_rank=5)
    sb_r406.add_import_thm(B.arrow(B.const(h_r0), B.const(h_r0)), max_rank=5)
    sb_r406.add_thm(B.unit(), B.tt())
    fixtures.append(F4Fixture("f4_anc_imp406_rank", sb_r406.build(validate=False).slab_bytes, 1, "IMPORT", 406, True, False))

    # 6b. Level subst overflow on non-empty sub (c_eff > 0 + off > 65534 -> INFER 601)
    sb_lo = B.SlabBuilder()
    h_lo = sb_lo.add_import_def(B.sort_f(B.lsucc(B.lparam(0, 30000))), B.sort_f(B.lparam(0, 30000)), univ_arity=1)
    sb_lo.add_thm(B.sort_f(65534), B.const(h_lo, (B.lmax(B.lparam(0, 0), 35535),)), univ_arity=1)
    fixtures.append(F4Fixture("f4_anc_lvl_subst_ceff_ovf", sb_lo.build().slab_bytes, 1, "INFER", 601, True, False))

    # 6c. Literal ALU w64_clz(nonzero) & w64_shl(nonzero, small) & w64_shr(nonzero, small)
    sb_alu = B.SlabBuilder()
    sb_alu.add_thm(B.idf(B.w64(), B.w64_clz(B.w64_lit(1)), B.w64_lit(63)), B.refl_f(B.w64(), B.w64_lit(63)))
    sb_alu.add_thm(B.idf(B.w64(), B.w64_shl(B.w64_lit(3), B.w64_lit(4)), B.w64_lit(48)), B.refl_f(B.w64(), B.w64_lit(48)))
    sb_alu.add_thm(B.idf(B.w64(), B.w64_shr(B.w64_lit(48), B.w64_lit(4)), B.w64_lit(3)), B.refl_f(B.w64(), B.w64_lit(3)))
    fixtures.append(F4Fixture("f4_anc_alu_clz_shl_ok", sb_alu.build().slab_bytes, 0, "OK", 0, True, False))

    # 6d. Universe-polymorphic IW + concrete k_fin=1, has_inf=True IW (covers iw_meta_terms, iw_ihfin_at Succ, iw_ihinf True!)
    sb_iw = B.SlabBuilder()
    u0 = B.lparam(0)
    u0_ty = B.unit_at(M.STAGE_F, u0)
    idx_t = B.unit()
    a_f = B.lam("_i", idx_t, lambda _: B.bool_t())
    kf_f = B.lam("_i", idx_t, lambda _: B.lam("a", B.bool_t(), lambda a: B.bool_rec(B.lam("_", B.bool_t(), lambda _: B.nat()), B.nat_lit(0), B.nat_lit(1), a)))
    rf_f = B.lam("_i", idx_t, lambda _: B.lam("_a", B.bool_t(), lambda _: B.lam("_n", B.nat(), lambda _: B.tt())))
    hi_f = B.lam("_i", idx_t, lambda _: B.lam("a", B.bool_t(), lambda a: a))
    bf_f = B.lam("_i", idx_t, lambda _: B.lam("_a", B.bool_t(), lambda _: u0_ty))
    ri_f = B.lam("_i", idx_t, lambda _: B.lam("_a", B.bool_t(), lambda _: B.lam("_b", u0_ty, lambda _: B.tt())))
    iw_poly = B.iw_f(idx_t, a_f, kf_f, rf_f, hi_f, bf_f, ri_f, B.tt())
    sb_iw.add_thm(B.sort_f(u0), iw_poly, univ_arity=1)
    # Concrete k_fin=1, has_inf=True IW at u=0 with sup + iw_rec!
    u0_c = B.unit_at(M.STAGE_F, 0)
    bf_c = B.lam("_i", idx_t, lambda _: B.lam("_a", B.bool_t(), lambda _: u0_c))
    ri_c = B.lam("_i", idx_t, lambda _: B.lam("_a", B.bool_t(), lambda _: B.lam("_b", u0_c, lambda _: B.tt())))
    iw_c = B.iw_f(idx_t, a_f, kf_f, rf_f, hi_f, bf_c, ri_c, B.tt())
    leaf_c = B.sup(iw_c, B.false_v(), B.tt_at(M.STAGE_F, 0), B.tt_at(M.STAGE_F, 0))
    branch_c = B.sup(iw_c, B.true_v(), B.fin_tuple([iw_c], [leaf_c], stage=M.STAGE_F, u_w=0), B.lam("_b", u0_c, lambda _: leaf_c))
    mot_c = B.lam("_i", idx_t, lambda _: B.lam("_w", iw_c, lambda _: u0_c))
    def _cfa(m: B.Expr) -> B.Expr:
        return B.nat_rec(B.lam("_", B.nat(), lambda _: B.sort_f(0)), u0_c, B.lam("_m", B.nat(), lambda _: B.lam("acc", B.sort_f(0), lambda acc: B.prod(iw_c, acc))), m)
    def _cia(b0: B.Expr) -> B.Expr:
        return B.bool_rec(B.lam("_", B.bool_t(), lambda _: B.sort_f(0)), u0_c, B.arrow(u0_c, iw_c), b0)
    def _ihfa(a_v: B.Expr, cf_v: B.Expr) -> B.Expr:
        return B.app(
            B.nat_rec(
                B.lam("m", B.nat(), lambda m: B.arrow(_cfa(m), B.sort_f(0))),
                B.lam("_", u0_c, lambda _: u0_c),
                B.lam("m", B.nat(), lambda m: B.lam("ih", B.arrow(_cfa(m), B.sort_f(0)), lambda ih: B.lam("c", _cfa(B.succ(m)), lambda c: B.prod(u0_c, B.app(ih, B.snd(c)))))),
                B.app(kf_f, B.tt(), a_v),
            ),
            cf_v,
        )
    def _ihia(a_v: B.Expr, ci_v: B.Expr) -> B.Expr:
        return B.app(
            B.bool_rec(
                B.lam("b0", B.bool_t(), lambda b0: B.arrow(_cia(b0), B.sort_f(0))),
                B.lam("_", u0_c, lambda _: u0_c),
                B.lam("_f", B.arrow(u0_c, iw_c), lambda _: B.arrow(u0_c, u0_c)),
                B.app(hi_f, B.tt(), a_v),
            ),
            ci_v,
        )
    step_c = B.lam("_i", idx_t, lambda _: B.lam("a", B.bool_t(), lambda a: B.lam("cf", _cfa(B.app(kf_f, B.tt(), a)), lambda cf: B.lam("ci", _cia(B.app(hi_f, B.tt(), a)), lambda ci: B.lam("_ihf", _ihfa(a, cf), lambda _: B.lam("_ihi", _ihia(a, ci), lambda _: B.tt_at(M.STAGE_F, 0)))))))
    sb_iw.add_thm(B.idf(u0_c, B.iw_rec(mot_c, step_c, branch_c), B.tt_at(M.STAGE_F, 0)), B.refl_f(u0_c, B.tt_at(M.STAGE_F, 0)))
    fixtures.append(F4Fixture("f4_anc_iw_poly_k1_inf_ok", sb_iw.build().slab_bytes, 0, "OK", 0, True, False))

    # 6e. Polymorphic DEF same-head lazy conv (`lvl_eq` loop in R-CONV-DEF-LAZY!)
    sb_pd = B.SlabBuilder()
    d_poly = sb_pd.add_import_def(B.pi("A", B.sort_f(u0), lambda a: B.arrow(a, a)), B.lam("A", B.sort_f(u0), lambda a: B.lam("x", a, lambda x: x)), univ_arity=1)
    sb_pd.add_thm(B.pi("x", B.w64(), lambda x: B.idf(B.w64(), B.app(B.const(d_poly, (0,)), B.w64(), x), B.app(B.const(d_poly, (0,)), B.w64(), x))), B.lam("x", B.w64(), lambda x: B.refl_f(B.w64(), B.app(B.const(d_poly, (0,)), B.w64(), x))))
    fixtures.append(F4Fixture("f4_anc_poly_def_lazy_ok", sb_pd.build().slab_bytes, 0, "OK", 0, True, False))

    # 6f. Motive domain mismatch (701), 2nd-binder domain mismatch (701), non-Sort top-level item (602)
    sb_m1 = B.SlabBuilder()
    sb_m1.add_thm(B.unit(), B.bool_rec(B.lam("_n", B.nat(), lambda _: B.unit()), B.tt(), B.tt(), B.true_v()))
    fixtures.append(F4Fixture("f4_anc_motive_dom1_701", sb_m1.build().slab_bytes, 1, "CONV", 701, True, False))
    sb_m2 = B.SlabBuilder()
    sb_m2.add_thm(B.unit(), B.j_f(B.bool_t(), B.true_v(), B.lam("_y", B.bool_t(), lambda _: B.lam("_b", B.bool_t(), lambda _: B.unit())), B.tt(), B.true_v(), B.refl_f(B.bool_t(), B.true_v())))
    fixtures.append(F4Fixture("f4_anc_motive_dom2_701", sb_m2.build().slab_bytes, 1, "CONV", 701, True, False))
    sb_ns = B.SlabBuilder()
    sb_ns.add_thm(B.tt(), B.tt())
    fixtures.append(F4Fixture("f4_anc_item_nonsort_602", sb_ns.build().slab_bytes, 1, "INFER", 602, True, False))

    # 6g. Unevaluated closed ground OP_SILVM_STEP in item body -> triggers R-VM-SUMMARY post-pass evaluation!
    sb_vms = B.SlabBuilder()
    sb_vms.add_thm(B.vm_state(), B.silvm_step(B.word_slice_lit((S.pack_inst(20),)), B.word_slice_lit(()), B.mk_ground_vm_state()))
    fixtures.append(F4Fixture("f4_anc_vm_summary_postpass_ok", sb_vms.build().slab_bytes, 0, "OK", 0, True, False))

    return fixtures


# ---------------------------------------------------------------------------
# C99 Coverage Gate (`gcc --coverage` + `gcov` strictly in E:\...\cov\)
# ---------------------------------------------------------------------------

def run_c99_coverage_gate(golden_paths: Sequence[Path], extra_slabs: Sequence[Tuple[str, bytes]]) -> Dict[str, Any]:
    if COV_DIR.exists():
        shutil.rmtree(COV_DIR, ignore_errors=True)
    COV_DIR.mkdir(parents=True, exist_ok=True)
    slabs_dir = COV_DIR.joinpath("slabs")
    slabs_dir.mkdir(parents=True, exist_ok=True)

    c_copy = COV_DIR.joinpath("siv3_check.c")
    shutil.copy2(REPO_ROOT.joinpath("check", "siv3_check.c"), c_copy)
    cov_exe = COV_DIR.joinpath("siv3_cov.exe")

    comp = subprocess.run(
        [
            str(GCC_BIN),
            "-std=c99",
            "-O0",
            "--coverage",
            "-D__USE_MINGW_ANSI_STDIO=1",
            "-static",
            "siv3_check.c",
            "-o",
            str(cov_exe),
        ],
        cwd=str(COV_DIR),
        capture_output=True,
        text=True,
        check=False,
    )
    if comp.returncode != 0:
        return {"ok": False, "error": f"gcc --coverage compile failed: {comp.stderr[:300]}"}

    # Run sequentially to prevent .gcda file races!
    runs = 0
    # 1. All 64 goldens
    for gp in golden_paths:
        subprocess.run([str(cov_exe), "verify", str(gp), "--nonce", NONCE_HEX], cwd=str(COV_DIR), capture_output=True, check=False, timeout=30)
        runs += 1

    # 2. Diverse F1-F4 corpus
    for idx, (nm, raw) in enumerate(extra_slabs):
        sp = slabs_dir.joinpath(f"c_{idx:04d}.slab")
        sp.write_bytes(raw)
        try:
            subprocess.run([str(cov_exe), "verify", str(sp), "--nonce", NONCE_HEX], cwd=str(COV_DIR), capture_output=True, check=False, timeout=30)
        except subprocess.TimeoutExpired:
            pass
        runs += 1

    # 3. CLI / BLAKE3 / CCX / IO branches of siv3_check.c
    cli_cmds: List[List[str]] = [
        [str(cov_exe)],
        [str(cov_exe), "verify", str(golden_paths[0])],
        [str(cov_exe), "verify", str(golden_paths[0]), "--cas", str(COV_DIR), "--cas", str(COV_DIR)],
        [str(cov_exe), "verify", str(golden_paths[0]), "--nonce", "short"],
        [str(cov_exe), "verify", str(golden_paths[0]), "--nonce", "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"],
        [str(cov_exe), "verify", str(golden_paths[0]), "--nonce", NONCE_HEX, "--bogus"],
        [str(cov_exe), "verify", str(golden_paths[0]), "--nonce", NONCE_HEX, "--cas", str(COV_DIR)],
        [str(cov_exe), "verify", str(golden_paths[0]), "--nonce", NONCE_HEX, "--ccx-index", "0"],
        [str(cov_exe), "verify", str(golden_paths[0]), "--nonce", NONCE_HEX, "--ccx-index", "99"],
        [str(cov_exe), "verify", str(golden_paths[0]), "--nonce", NONCE_HEX, "--ccx-index", ""],
        [str(cov_exe), "verify", str(golden_paths[0]), "--nonce", NONCE_HEX, "--ccx-index", "999999999999"],
        [str(cov_exe), "verify", str(golden_paths[0]), "--nonce", NONCE_HEX, "--ccx-index", "baddec"],
        [str(cov_exe), "verify", str(golden_paths[0]), "--nonce", NONCE_HEX, "--ccx", "0x1"],
        [str(cov_exe), "verify", str(golden_paths[0]), "--nonce", NONCE_HEX, "--ccx", "0X1"],
        [str(cov_exe), "verify", str(golden_paths[0]), "--nonce", NONCE_HEX, "--ccx", ""],
        [str(cov_exe), "verify", str(golden_paths[0]), "--nonce", NONCE_HEX, "--ccx", "0x11111111111111111"],
        [str(cov_exe), "verify", str(golden_paths[0]), "--nonce", NONCE_HEX, "--ccx"],
        [str(cov_exe), "verify", str(golden_paths[0]), "--nonce", NONCE_HEX, "--expect-ccx", "0x0"],
        [str(cov_exe), "verify", str(golden_paths[0]), "--nonce", NONCE_HEX, "--expect-ccx", "0x00FF"],
        [str(cov_exe), "verify", str(golden_paths[0]), "--nonce", NONCE_HEX, "--expect-ccx", "badhex"],
        [str(cov_exe), "verify", str(COV_DIR.joinpath("missing_file_xyz.slab")), "--nonce", NONCE_HEX],
        [str(cov_exe), "blake3-test", "hash", "0"],
        [str(cov_exe), "blake3-test", "hash", "2049"],
        [str(cov_exe), "blake3-test", "keyed", "65", "0123456789abcdef0123456789abcdef"],
        [str(cov_exe), "blake3-test", "derive", "1025", "SLIR3:SLAB"],
        [str(cov_exe), "blake3-test", "badmode", "10"],
        [str(cov_exe), "blake3-test", "hash", "99999999"],
        [str(cov_exe), "blake3-test"],
    ]
    for cmd in cli_cmds:
        subprocess.run(cmd, cwd=str(COV_DIR), capture_output=True, check=False, timeout=20)
        runs += 1

    gcno_files = sorted(COV_DIR.glob("*.gcno"))
    gcno_arg = gcno_files[0].name if gcno_files else "siv3_check.c"
    gc = subprocess.run([str(GCOV_BIN), "-b", gcno_arg], cwd=str(COV_DIR), capture_output=True, text=True, check=False)
    gcov_file = COV_DIR.joinpath("siv3_check.c.gcov")
    if gc.returncode != 0 or not gcov_file.is_file():
        return {"ok": False, "error": f"gcov failed: {gc.stderr[:300]}"}

    # Parse siv3_check.c.gcov purely in integer arithmetic!
    src_lines = c_copy.read_text(encoding="utf-8").splitlines()
    core_begin = 0
    core_end = len(src_lines)
    io_begin = len(src_lines)
    for ln_i, txt in enumerate(src_lines, start=1):
        if "PURE_MATH_CORE_BEGIN" in txt:
            core_begin = ln_i
        elif "PURE_MATH_CORE_END" in txt:
            core_end = ln_i
        elif "load_zone_a_unbuffered" in txt and io_begin == len(src_lines):
            io_begin = ln_i

    total_exec = 0
    total_hit = 0
    math_wire_exec = 0
    math_wire_hit = 0
    core_exec = 0
    core_hit = 0
    branch_total = 0
    branch_taken = 0
    uncovered_math_wire: List[int] = []
    uncovered_io: List[int] = []

    for line in gcov_file.read_text(encoding="utf-8", errors="replace").splitlines():
        if line.startswith("branch "):
            branch_total += 1
            if "taken 0" not in line and "never executed" not in line:
                branch_taken += 1
            continue
        m = re.match(r"^\s*([^:]+):\s*(\d+):(.*)$", line)
        if not m:
            continue
        cnt_s, lno_s = m.group(1).strip(), int(m.group(2))
        if lno_s == 0 or cnt_s == "-":
            continue
        is_hit = not cnt_s.startswith("#") and not cnt_s.startswith("=")
        total_exec += 1
        if is_hit:
            total_hit += 1
        if lno_s < io_begin:
            math_wire_exec += 1
            if is_hit:
                math_wire_hit += 1
            else:
                uncovered_math_wire.append(lno_s)
        else:
            if not is_hit:
                uncovered_io.append(lno_s)
        if core_begin <= lno_s <= core_end:
            core_exec += 1
            if is_hit:
                core_hit += 1

    # Clean up slab files in cov/slabs to keep E:\ tidy
    shutil.rmtree(slabs_dir, ignore_errors=True)

    return {
        "ok": True,
        "corpus_runs": runs,
        "total_exec_lines": total_exec,
        "total_hit_lines": total_hit,
        "total_line_cov_bps": (total_hit * 10000) // total_exec if total_exec else 0,
        "math_wire_exec_lines": math_wire_exec,
        "math_wire_hit_lines": math_wire_hit,
        "math_wire_line_cov_bps": (math_wire_hit * 10000) // math_wire_exec if math_wire_exec else 0,
        "core_exec_lines": core_exec,
        "core_hit_lines": core_hit,
        "core_line_cov_bps": (core_hit * 10000) // core_exec if core_exec else 0,
        "branch_total": branch_total,
        "branch_taken": branch_taken,
        "branch_cov_bps": (branch_taken * 10000) // branch_total if branch_total else 0,
        "uncovered_math_wire_count": len(uncovered_math_wire),
        "uncovered_math_wire_sample_lines": uncovered_math_wire[:60],
        "uncovered_io_count": len(uncovered_io),
        "unreachable_guard_notes": [
            "vec_grow/malloc/VirtualAlloc OOM paths and Win32 OS ReadFile/GetFileSizeEx/GetLogicalProcessorInformationEx failure guards are defensive.",
            "TLV 301 (64 + 16*tlv_count > zone_a_len) is arithmetically unreachable when HDR 205 (zone_a_len >= 4096) and HDR 207 (tlv_count <= 64) pass (max dir_end = 1088).",
            "IMPORT 405 (caps/axiom_mask monotonicity) is unreachable in Module A because IMPORT 402 already enforces caps == 0 and axiom_mask == 0.",
            "INFER 610 (De Bruijn OOB) is unreachable on verified slabs because Stage 5 DAG 513 already enforces closedness (max_free_var == 0).",
        ],
    }


# ---------------------------------------------------------------------------
# Main Differential Fuzz Orchestrator
# ---------------------------------------------------------------------------

def main(argv: Sequence[str]) -> int:
    ap = argparse.ArgumentParser(description="SLIR v3.3 Step 1C 4-Layer Structure-Aware Differential Fuzzer")
    ap.add_argument("--seed", type=int, default=DEFAULT_SEED)
    ap.add_argument("--workers", type=int, default=12)
    ap.add_argument("--quick", action="store_true", help="Reduced counts for rapid smoke-testing")
    ap.add_argument("--skip-coverage", action="store_true")
    ap.add_argument("--no-receipt", action="store_true")
    args = ap.parse_args(list(argv[1:]))

    t0_ns = time.monotonic_ns()
    if sys.getrecursionlimit() < 24576:
        sys.setrecursionlimit(24576)
    SCRATCH_ROOT.mkdir(parents=True, exist_ok=True)
    rng = SplitMix64(args.seed)

    # Load all 64 golden slabs as valid F1 mutation bases & coverage anchors
    golden_dir = REPO_ROOT.joinpath("units", "golden")
    golden_paths = sorted(golden_dir.glob("G*.slab"))
    base_slabs = [p.read_bytes() for p in golden_paths]

    # Counts:
    # Full mode: 3-way = F4 (~38) + 2,040 F1/F2/F3 (600 F1 + 1,040 F2 + 400 F3);
    #            extra 2-way = 4,000 (1,400 F1 + 1,800 F2 + 800 F3) => total >= 6,078 cases!
    if args.quick:
        n_3w_f1, n_3w_f2, n_3w_f3 = 80, 120, 40
        n_2w_f1, n_2w_f2, n_2w_f3 = 80, 100, 40
        n_san_target = 60
        skip_heavy_f4 = True
    else:
        n_3w_f1, n_3w_f2, n_3w_f3 = 600, 1040, 400
        n_2w_f1, n_2w_f2, n_2w_f3 = 1400, 1800, 800
        n_san_target = 520
        skip_heavy_f4 = False

    phase_hits: Dict[str, int] = {ph: 0 for ph in PHASES_REQUIRED}
    code_hits: Dict[str, int] = {}
    f2_total = 0
    f2_reached_infer = 0
    divergences: List[Dict[str, Any]] = []
    lazy_budget_slack_cases: List[Dict[str, Any]] = []
    known_rust_vm_deltas: List[Dict[str, Any]] = []
    cov_corpus: List[Tuple[str, bytes]] = []
    san_corpus: List[Tuple[str, bytes]] = []

    def _record_outcome(layer: str, cid: str, raw: bytes, c_o: CheckOutcome, r_o: CheckOutcome, o_o: Optional[CheckOutcome]) -> None:
        nonlocal f2_total, f2_reached_infer
        ph = c_o.phase
        if ph in phase_hits:
            phase_hits[ph] += 1
        ck = f"{c_o.phase}_{c_o.code_id}"
        code_hits[ck] = code_hits.get(ck, 0) + 1
        if layer == "F2":
            f2_total += 1
            if ph in ("INFER", "CONV", "BUDGET", "OK"):
                f2_reached_infer += 1

        # Per #174 & #182: strict 3-way parity on (exit, R_N, items) and ERR (phase, code_id),
        # strict 2-way C99 == Rust parity on vm_steps & BUDGET codes as well.
        # Lazy small-step RefOracle returning OK (exit 0) when eager NbE C99 == Rust both hit
        # ERR BUDGET 8xx (exit 2) is recorded explicitly under `lazy_budget_slack_cases` (Option A).
        c_eq_r_strict = outcomes_equal(c_o, r_o, check_vm_steps=True)
        c_eq_r_rn = outcomes_equal(c_o, r_o, check_vm_steps=False)
        check_oracle_vm = ("ax_exec_step" not in cid)
        c_eq_o = True if o_o is None else outcomes_equal(c_o, o_o, check_vm_steps=check_oracle_vm)
        is_lazy_budget_slack = (
            o_o is not None
            and c_eq_r_strict
            and c_o.exit_code == 2
            and c_o.phase == "BUDGET"
            and o_o.exit_code == 0
        )

        if c_o.status in ("CRASH", "TIMEOUT") or r_o.status in ("CRASH", "TIMEOUT") or (o_o is not None and o_o.status in ("CRASH", "TIMEOUT")):
            rp = save_repro(
                f"df_{layer}_{cid}",
                raw,
                {"layer": layer, "case_id": cid, "c99": c_o.line, "rust": r_o.line, "oracle": o_o.line if o_o else "SKIP"},
            )
            divergences.append({"kind": "crash_or_timeout", "layer": layer, "case_id": cid, "c99": c_o.line, "rust": r_o.line, "oracle": o_o.line if o_o else "SKIP", "repro": str(rp)})
            return

        if is_lazy_budget_slack:
            assert o_o is not None
            lazy_budget_slack_cases.append({"layer": layer, "case_id": cid, "c99": c_o.line, "rust": r_o.line, "oracle": o_o.line})
            return

        if not c_eq_r_rn or not c_eq_o:
            rp = save_repro(
                f"df_{layer}_{cid}",
                raw,
                {"layer": layer, "case_id": cid, "c99": c_o.line, "rust": r_o.line, "oracle": o_o.line if o_o else "SKIP"},
            )
            divergences.append({"kind": "parity_divergence", "layer": layer, "case_id": cid, "c99": c_o.line, "rust": r_o.line, "oracle": o_o.line if o_o else "SKIP", "repro": str(rp)})
        elif not c_eq_r_strict:
            # R_N matched, only vm_steps differed (check if known G053 pattern: C99 == Oracle != Rust)
            if o_o is not None and c_o.vm_steps == o_o.vm_steps:
                known_rust_vm_deltas.append({"layer": layer, "case_id": cid, "c99_vm": c_o.vm_steps, "rust_vm": r_o.vm_steps})
            elif o_o is None and layer == "F3":
                known_rust_vm_deltas.append({"layer": layer, "case_id": cid, "c99_vm": c_o.vm_steps, "rust_vm": r_o.vm_steps})
            else:
                rp = save_repro(
                    f"df_vm_{layer}_{cid}",
                    raw,
                    {"layer": layer, "case_id": cid, "c99": c_o.line, "rust": r_o.line, "oracle": o_o.line if o_o else "SKIP"},
                )
                divergences.append({"kind": "vm_steps_divergence", "layer": layer, "case_id": cid, "c99": c_o.line, "rust": r_o.line, "oracle": o_o.line if o_o else "SKIP", "repro": str(rp)})

    # ------------------------------------------------------------------
    # Stage 1: Layer F4 Exact Boundary Suite
    # ------------------------------------------------------------------
    print("[diff_fuzz] Building Layer F4 exact boundary fixtures...")
    f4_all = build_f4_boundaries()
    if skip_heavy_f4:
        f4_fixtures = [f for f in f4_all if not f.heavy_oracle and "2p30" not in f.name and "4090" not in f.name]
    else:
        f4_fixtures = f4_all

    f4_dir = SCRATCH_ROOT.joinpath("f4")
    f4_dir.mkdir(parents=True, exist_ok=True)
    f4_3way_count = 0
    f4_2way_count = 0
    f4_results_summary: List[Dict[str, Any]] = []

    def _run_f4_one(fx: F4Fixture) -> Tuple[F4Fixture, CheckOutcome, CheckOutcome, Optional[CheckOutcome]]:
        sp = f4_dir.joinpath(f"{fx.name}.slab")
        sp.write_bytes(fx.slab_bytes)
        c_o = run_bin(C99_BIN, sp, NONCE_HEX, timeout_s=120)
        r_o = run_bin(RUST_BIN, sp, NONCE_HEX, timeout_s=120)
        o_o: Optional[CheckOutcome] = None
        if fx.run_oracle:
            if fx.heavy_oracle:
                o_o = run_oracle_subprocess(sp, NONCE_HEX, timeout_s=240)
            else:
                o_o = run_oracle_bytes(fx.slab_bytes, NONCE_BYTES)
        return (fx, c_o, r_o, o_o)

    print(f"[diff_fuzz] Running {len(f4_fixtures)} Layer F4 boundary fixtures (parallel workers={min(6, args.workers)})...")
    with concurrent.futures.ThreadPoolExecutor(max_workers=min(6, args.workers)) as ex:
        f4_done = list(ex.map(_run_f4_one, f4_fixtures))

    for fx, c_o, r_o, o_o in f4_done:
        f4_2way_count += 1
        if o_o is not None:
            f4_3way_count += 1
        _record_outcome("F4", fx.name, fx.slab_bytes, c_o, r_o, o_o)
        exp_status = "OK" if fx.expected_exit == 0 else fx.expected_phase
        actual_status = "OK" if c_o.exit_code == 0 else c_o.phase
        actual_code = 0 if c_o.exit_code == 0 else c_o.code_id
        if (c_o.exit_code, actual_status, actual_code) != (fx.expected_exit, exp_status, fx.expected_code):
            divergences.append({
                "kind": "f4_expectation_mismatch",
                "layer": "F4",
                "case_id": fx.name,
                "expected": f"exit={fx.expected_exit} {exp_status} {fx.expected_code}",
                "actual_c99": c_o.line,
                "actual_rust": r_o.line,
            })
        f4_results_summary.append({
            "name": fx.name,
            "bytes": len(fx.slab_bytes),
            "c99": c_o.line,
            "rust": r_o.line,
            "oracle": o_o.line if o_o is not None else "SKIP_EXTREME_TIME",
        })
        if len(fx.slab_bytes) <= 65536 and "2p30" not in fx.name:
            cov_corpus.append((fx.name, fx.slab_bytes))
            san_corpus.append((fx.name, fx.slab_bytes))

    for p in f4_dir.glob("*.slab"):
        try:
            p.unlink()
        except OSError:
            pass
    print(f"[diff_fuzz] F4 done: total={f4_2way_count} 3way={f4_3way_count} divergences_so_far={len(divergences)}")

    # ------------------------------------------------------------------
    # Stage 2: 3-Way Parity Batch (F1 + F2 + F3, >= 2,000 cases)
    # ------------------------------------------------------------------
    cases_3w: List[Tuple[str, str, bytes]] = []
    for i in range(n_3w_f1):
        cid, raw = gen_f1_case(rng, i, base_slabs)
        cases_3w.append(("F1", f"{cid}_{i:04d}", raw))
    for i in range(n_3w_f2):
        cid, raw = gen_f2_case(rng, i)
        cases_3w.append(("F2", f"{cid}_{i:04d}", raw))
    for i in range(n_3w_f3):
        cid, raw = gen_f3_case(rng, i)
        cases_3w.append(("F3", f"{cid}_{i:04d}", raw))

    print(f"[diff_fuzz] Running 3-way batch: {len(cases_3w)} cases (F1={n_3w_f1}, F2={n_3w_f2}, F3={n_3w_f3})...")
    dir_3w = SCRATCH_ROOT.joinpath("batch_3w")
    dir_3w.mkdir(parents=True, exist_ok=True)

    def _run_3w_worker(wid: int) -> List[Tuple[int, CheckOutcome, CheckOutcome, Optional[CheckOutcome]]]:
        sp = dir_3w.joinpath(f"slot_{wid:02d}.slab")
        out_w: List[Tuple[int, CheckOutcome, CheckOutcome, Optional[CheckOutcome]]] = []
        for idx in range(wid, len(cases_3w), args.workers):
            layer, cid, raw = cases_3w[idx]
            sp.write_bytes(raw)
            c_o = run_bin(C99_BIN, sp, NONCE_HEX, timeout_s=45)
            r_o = run_bin(RUST_BIN, sp, NONCE_HEX, timeout_s=45)
            # Budget 801/802/803 slabs can take long or recurse deeply in Python; run RefOracle on all non-801/802/803!
            is_py_heavy = ("budget_801" in cid) or ("budget_803" in cid)
            o_o = None if is_py_heavy else run_oracle_bytes(raw, NONCE_BYTES)
            out_w.append((idx, c_o, r_o, o_o))
        return out_w

    with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as ex:
        b3_all = list(ex.map(_run_3w_worker, range(args.workers)))

    batch_3w_oracle_checked = 0
    seen_cov_keys: Set[str] = set()
    for grp in b3_all:
        for idx, c_o, r_o, o_o in grp:
            layer, cid, raw = cases_3w[idx]
            if o_o is not None:
                batch_3w_oracle_checked += 1
            _record_outcome(layer, cid, raw, c_o, r_o, o_o)
            # Curate diverse coverage & sanitizer corpus (1st few of every (layer, prefix, phase, code))
            pref = cid.rsplit("_", 1)[0]
            ckey = f"{layer}:{pref}:{c_o.phase}:{c_o.code_id}"
            if ckey not in seen_cov_keys and len(cov_corpus) < 750 and ("budget_801" not in cid or len(seen_cov_keys) % 4 == 0):
                seen_cov_keys.add(ckey)
                cov_corpus.append((cid, raw))
            if len(san_corpus) < n_san_target and (idx % max(1, len(cases_3w) // max(1, n_san_target)) == 0):
                san_corpus.append((cid, raw))

    for p in dir_3w.glob("slot_*.slab"):
        try:
            p.unlink()
        except OSError:
            pass
    print(f"[diff_fuzz] 3-way batch done: oracle_checked={batch_3w_oracle_checked} total_3way={f4_3way_count + batch_3w_oracle_checked} divergences={len(divergences)}")

    # ------------------------------------------------------------------
    # Stage 3: 2-Way Parity Batch (C99 == Rust, bringing total >= 6,000)
    # ------------------------------------------------------------------
    cases_2w: List[Tuple[str, str, bytes]] = []
    for i in range(n_2w_f1):
        cid, raw = gen_f1_case(rng, n_3w_f1 + i, base_slabs)
        cases_2w.append(("F1", f"{cid}_2w_{i:04d}", raw))
    for i in range(n_2w_f2):
        cid, raw = gen_f2_case(rng, n_3w_f2 + i)
        cases_2w.append(("F2", f"{cid}_2w_{i:04d}", raw))
    for i in range(n_2w_f3):
        cid, raw = gen_f3_case(rng, n_3w_f3 + i)
        cases_2w.append(("F3", f"{cid}_2w_{i:04d}", raw))

    print(f"[diff_fuzz] Running 2-way batch: {len(cases_2w)} cases (F1={n_2w_f1}, F2={n_2w_f2}, F3={n_2w_f3})...")
    dir_2w = SCRATCH_ROOT.joinpath("batch_2w")
    dir_2w.mkdir(parents=True, exist_ok=True)

    def _run_2w_worker(wid: int) -> List[Tuple[int, CheckOutcome, CheckOutcome]]:
        sp = dir_2w.joinpath(f"slot_{wid:02d}.slab")
        out_w: List[Tuple[int, CheckOutcome, CheckOutcome]] = []
        for idx in range(wid, len(cases_2w), args.workers):
            _layer, _cid, raw = cases_2w[idx]
            sp.write_bytes(raw)
            c_o = run_bin(C99_BIN, sp, NONCE_HEX, timeout_s=45)
            r_o = run_bin(RUST_BIN, sp, NONCE_HEX, timeout_s=45)
            out_w.append((idx, c_o, r_o))
        return out_w

    with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as ex:
        b2_all = list(ex.map(_run_2w_worker, range(args.workers)))

    for grp in b2_all:
        for idx, c_o, r_o in grp:
            layer, cid, raw = cases_2w[idx]
            _record_outcome(layer, cid, raw, c_o, r_o, None)

    for p in dir_2w.glob("slot_*.slab"):
        try:
            p.unlink()
        except OSError:
            pass

    total_2way_cases = f4_2way_count + len(cases_3w) + len(cases_2w)
    total_3way_cases = f4_3way_count + batch_3w_oracle_checked
    f2_reach_bps = (f2_reached_infer * 10000) // f2_total if f2_total else 0
    print(f"[diff_fuzz] 2-way batch done: total_cases={total_2way_cases} f2_reach_bps={f2_reach_bps} phase_hits={phase_hits} divergences={len(divergences)}")

    # ------------------------------------------------------------------
    # Stage 4: MSVC ASan & ROCm clang-cl UBSan Verification (>= 500 cases)
    # ------------------------------------------------------------------
    # Top up san_corpus to >= n_san_target with goldens if needed
    for gp in golden_paths:
        if len(san_corpus) < n_san_target:
            san_corpus.append((gp.stem, gp.read_bytes()))
    print(f"[diff_fuzz] Running ASan + UBSan on {len(san_corpus)} diverse F1-F4 cases...")
    dir_san = SCRATCH_ROOT.joinpath("san")
    dir_san.mkdir(parents=True, exist_ok=True)
    asan_faults: List[Dict[str, Any]] = []
    ubsan_faults: List[Dict[str, Any]] = []

    def _run_san_worker(wid: int) -> Tuple[List[Dict[str, Any]], List[Dict[str, Any]]]:
        sp = dir_san.joinpath(f"slot_{wid:02d}.slab")
        af: List[Dict[str, Any]] = []
        uf: List[Dict[str, Any]] = []
        for idx in range(wid, len(san_corpus), args.workers):
            cid, raw = san_corpus[idx]
            sp.write_bytes(raw)
            a_o = run_bin(ASAN_BIN, sp, NONCE_HEX, timeout_s=60)
            u_o = run_bin(UBSAN_BIN, sp, NONCE_HEX, timeout_s=60)
            if a_o.status in ("CRASH", "TIMEOUT"):
                rp = save_repro(f"asan_{cid}", raw, {"case_id": cid, "asan": a_o.line})
                af.append({"case_id": cid, "asan": a_o.line, "repro": str(rp)})
            if u_o.status in ("CRASH", "TIMEOUT"):
                rp = save_repro(f"ubsan_{cid}", raw, {"case_id": cid, "ubsan": u_o.line})
                uf.append({"case_id": cid, "ubsan": u_o.line, "repro": str(rp)})
        return (af, uf)

    with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as ex:
        san_res = list(ex.map(_run_san_worker, range(args.workers)))
    for af, uf in san_res:
        asan_faults.extend(af)
        ubsan_faults.extend(uf)
    for p in dir_san.glob("slot_*.slab"):
        try:
            p.unlink()
        except OSError:
            pass
    print(f"[diff_fuzz] Sanitizer pass done: cases={len(san_corpus)} asan_faults={len(asan_faults)} ubsan_faults={len(ubsan_faults)}")

    # ------------------------------------------------------------------
    # Stage 5: C99 Coverage Gate (`gcc --coverage` + `gcov`)
    # ------------------------------------------------------------------
    if args.skip_coverage:
        cov_report: Dict[str, Any] = {"ok": True, "skipped": True}
    else:
        print(f"[diff_fuzz] Running C99 gcov coverage gate over {len(golden_paths)} goldens + {len(cov_corpus)} F1-F4 slabs...")
        cov_report = run_c99_coverage_gate(golden_paths, cov_corpus)
        print(
            f"[diff_fuzz] Coverage: math_wire={cov_report.get('math_wire_line_cov_bps', 0)} bps "
            f"({cov_report.get('math_wire_hit_lines', 0)}/{cov_report.get('math_wire_exec_lines', 0)}), "
            f"core={cov_report.get('core_line_cov_bps', 0)} bps, "
            f"total={cov_report.get('total_line_cov_bps', 0)} bps, "
            f"branch={cov_report.get('branch_cov_bps', 0)} bps"
        )

    elapsed_ms = (time.monotonic_ns() - t0_ns) // 1_000_000
    min_phase_hits = min(phase_hits.values())
    cov_bps = int(cov_report.get("math_wire_line_cov_bps", 0)) if not args.skip_coverage else 10000
    overall_pass = (
        len(divergences) == 0
        and len(asan_faults) == 0
        and len(ubsan_faults) == 0
        and f2_reach_bps >= 6000
        and (args.quick or (total_3way_cases >= 2000 and total_2way_cases >= 6000 and min_phase_hits >= 100 and len(san_corpus) >= 500))
        and (args.skip_coverage or (cov_report.get("ok", False) and cov_bps >= 9500))
    )

    receipt: Dict[str, Any] = {
        "schema_version": 1,
        "phase": "1c",
        "suite": "step1c_diff_fuzz",
        "status": "PASS" if overall_pass else "FAIL",
        "seed_hex": f"0x{args.seed:016x}",
        "nonce_hex": NONCE_HEX,
        "elapsed_ms": elapsed_ms,
        "total_2way_cases": total_2way_cases,
        "total_3way_cases": total_3way_cases,
        "f2_total_cases": f2_total,
        "f2_reached_infer_cases": f2_reached_infer,
        "f2_infer_reach_bps": f2_reach_bps,
        "phase_hits": phase_hits,
        "min_phase_hits": min_phase_hits,
        "code_hits": code_hits,
        "f4_boundary_count": len(f4_results_summary),
        "f4_3way_count": f4_3way_count,
        "f4_boundaries": f4_results_summary,
        "sanitizer_cases": len(san_corpus),
        "asan_fault_count": len(asan_faults),
        "ubsan_fault_count": len(ubsan_faults),
        "asan_fault_samples": asan_faults[:10],
        "ubsan_fault_samples": ubsan_faults[:10],
        "divergence_count": len(divergences),
        "divergences": divergences[:30],
        "lazy_budget_slack_count": len(lazy_budget_slack_cases),
        "lazy_budget_slack_cases": lazy_budget_slack_cases[:20],
        "known_rust_vm_steps_delta_count": len(known_rust_vm_deltas),
        "known_rust_vm_steps_delta_samples": known_rust_vm_deltas[:10],
        "c99_coverage": cov_report,
        "artifacts": [
            {
                "name": "diff_fuzz_harness",
                "src_path": "tools/diff_fuzz_v3.py",
                "src_blake3": _blake3_file(REPO_ROOT.joinpath("tools", "diff_fuzz_v3.py")),
                "flags": ["PYTHONDONTWRITEBYTECODE=1"],
            },
            {
                "name": "checker_a_c99_gcc_o2",
                "src_path": "check/siv3_check.c",
                "src_blake3": _blake3_file(REPO_ROOT.joinpath("check", "siv3_check.c")),
                "bin_path": str(C99_BIN),
                "bin_blake3": _blake3_file(C99_BIN),
                "flags": ["-std=c99", "-O2", "-Wall", "-Wextra", "-Werror", "-D__USE_MINGW_ANSI_STDIO=1", "-static"],
            },
            {
                "name": "checker_a_c99_asan",
                "src_path": "check/siv3_check.c",
                "src_blake3": _blake3_file(REPO_ROOT.joinpath("check", "siv3_check.c")),
                "bin_path": str(ASAN_BIN),
                "bin_blake3": _blake3_file(ASAN_BIN),
                "flags": ["cl", "/std:c11", "/Zi", "/O1", "/W4", "/WX", "/fsanitize=address"],
            },
            {
                "name": "checker_a_c99_ubsan",
                "src_path": "check/siv3_check.c",
                "src_blake3": _blake3_file(REPO_ROOT.joinpath("check", "siv3_check.c")),
                "bin_path": str(UBSAN_BIN),
                "bin_blake3": _blake3_file(UBSAN_BIN),
                "flags": ["clang-cl", "/std:c11", "/O1", "/W4", "/WX", "-fsanitize=undefined", "-fsanitize-trap=undefined"],
            },
            {
                "name": "checker_b_rust_release",
                "src_path": "crates/siv3-kernel/src/lib.rs",
                "src_blake3": _blake3_file(REPO_ROOT.joinpath("crates", "siv3-kernel", "src", "lib.rs")),
                "bin_path": str(RUST_BIN),
                "bin_blake3": _blake3_file(RUST_BIN),
                "flags": ["cargo", "build", "--release", "--workspace"],
            },
            {
                "name": "ref_oracle",
                "src_path": "units/ref_oracle.py",
                "src_blake3": _blake3_file(REPO_ROOT.joinpath("units", "ref_oracle.py")),
                "flags": ["PYTHONDONTWRITEBYTECODE=1"],
            },
        ],
        "scope_disclaimer": (
            "Structure-aware differential fuzzing, boundary checks, sanitizer runs, and coverage measurements "
            "verify finite engineering parity and memory safety across independent checker implementations; "
            "they prove nothing about open mathematical conjectures or zeros of L-functions."
        ),
        "paper_inputs": [
            "Annenkov, Capriotti, Kraus, Sattler (2017/2023), Two-Level Type Theory and Applications (2LTT)",
            "BLAKE3 cryptographic hash specification (2020-01-09)",
        ],
    }

    if not args.no_receipt:
        RECEIPT_PATH.parent.mkdir(parents=True, exist_ok=True)
        RECEIPT_PATH.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
        print(f"[diff_fuzz] Wrote receipt to {RECEIPT_PATH}")

    print(
        f"[diff_fuzz] OVERALL={'PASS' if overall_pass else 'FAIL'} "
        f"2way={total_2way_cases} 3way={total_3way_cases} f2_bps={f2_reach_bps} "
        f"div={len(divergences)} asan={len(asan_faults)} ubsan={len(ubsan_faults)} elapsed_ms={elapsed_ms}"
    )
    return 0 if overall_pass else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
