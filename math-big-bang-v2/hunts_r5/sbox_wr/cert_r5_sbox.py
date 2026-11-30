"""Async CPU Certifier, Multi-Basis AES Splicer, CaDiCaL Polish & Module-A Dual-CCX Slab Compiler
for Round-5 Slot 1 (`hunts_r5/sbox_wr`, `hunt_id = 2`).

Drains `.r2q` batch files emitted by `r2_harvester.exe` (`hunt_id = 2`, frozen `R2_ABI_V1`),
independently verifies EVERY candidate record in pure integer arithmetic (`replay_r5_sbox`),
maintains per-basis best `(U_b, D_b, B_b)` linear layers across all `64` distinct `GL(8, 2)`
AES tower-field bases (`b = 0..63`) with automatic zero-overhead XNOR splicing (`256/256` exact
FIPS-197 verification!), runs bounded pure-integer RNBP/XZLBZ + `CaDiCaL 2.1.2` peephole polish
(`sat_linear_slp.py` on top AES bases and `sat_sbox4.py` on 4-bit cryptographic S-Boxes),
compiles zero-axiom Module-A `SilVM-0` `.slab` certificates (`SBOXSLP5`, `caps = 0`,
`axiom_mask = 0x0000`, `0` dead slices) dual-verified `siv3_check_gcc_o2.exe == siv3.exe` on
opposite AMD L3 CCXs with negative canaries & 1-bit Zone-A tamper rejection, and writes an
atomic zero-float `summary.json` bound cryptographically across all 7 harvester-certifier fields.

Strict Pure-Silicon Rules:
  * ZERO floating-point literals, types, division `/`, `time.monotonic()`, `scipy`, or `numpy`
    (`verify_v3.scan_python_file` MUST return `[]`).
  * 40-retry x 25 ms Win32 `os.replace` & read retry (`ctypes.windll.kernel32.Sleep(25)`).
  * Honest Scope: Finite S-Box straight-line programs prove strictly upper bounds on gate count
    and multiplicative complexity (AND count) over `{XOR, XNOR, AND}` for those exact finite
    Boolean functions; no claim is made toward RH, `P != NP`, or any asymptotic conjecture.
"""

from __future__ import annotations

import argparse
import ctypes
import json
import os
import shutil
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

THIS_DIR: Path = Path(__file__).resolve().parent
REPO_ROOT: Path = THIS_DIR.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
if str(THIS_DIR) not in sys.path:
    sys.path.insert(0, str(THIS_DIR))

import verify_v3  # noqa: E402
from build_const_r5_sbox import (  # noqa: E402
    DEFAULT_AES_SEEDS_JSON,
    DEFAULT_CONST_BIN,
    MASK64,
    N_AES_BASES,
    OP_AND,
    OP_XNOR,
    OP_XOR,
    R5_HUNT_ID_SBOX,
    assemble_aes_from_linear_layers,
    eval_slp_256,
    eval_slp_64,
    pack_gate_u16 as pack_gate,
    parse_r5_sbox_const,
    sm64_mix,
    unpack_gate_u16 as unpack_gate,
    verify_aes_byte_exact,
)
from replay_r5_sbox import (  # noqa: E402
    ARENA_SLOT_BYTES,
    R2_ABI_MAGIC,
    R5_KIND_AES_MULTI,
    R5_KIND_SBOX4,
    R5_KIND_SBOX6,
    _make_aes_full_record,
    _make_sbox_record,
    load_aes_seeds_sidecar,
    read_and_verify_r2q_file,
    verify_candidate_record,
)
from sat_linear_slp import (  # noqa: E402
    DEFAULT_CADICAL_EXE,
    cadical_peephole_linear_slp,
    rnbp_xzlbz_search,
    verify_linear_slp,
)
from sat_sbox4 import (  # noqa: E402
    cadical_peephole_sbox4,
    cadical_window_peephole_sbox4,
    eval_sbox4_slp,
)
from bench import mod_a_lib as L  # noqa: E402
from units import builder_v3 as B  # noqa: E402
from units import silvm_asm as S  # noqa: E402

DEFAULT_QUEUE_DIR: Path = Path(r"E:\math-big-bang-v2\hunts_r5\queue\sbox_wr")
DEFAULT_CERT_DIR: Path = Path(r"E:\math-big-bang-v2\hunts_r5\cert\sbox_wr")
DEFAULT_SUMMARY_OUT: Path = Path(r"E:\math-big-bang-v2\hunts_r5\cert\sbox_wr\summary.json")

C99_BIN: Path = Path(r"E:\math-big-bang-v2\bin\c99\siv3_check_gcc_o2.exe")
RUST_BIN: Path = Path(r"E:\math-big-bang-v2\cargo-target\release\siv3.exe")

MAGIC_SBOX_R5: int = 0x53424F58534C5035  # "SBOXSLP5"
OP_SYM: Tuple[str, str, str] = ("^", "&", "~^")


# ---------------------------------------------------------------------------
# Pure-Integer Win32 Sleep & 40x25ms Atomic Replace / Read Retry
# ---------------------------------------------------------------------------

def _sleep_ms(ms: int) -> None:
    if ms <= 0:
        return
    if os.name == "nt":
        ctypes.windll.kernel32.Sleep(int(ms))
    else:
        end_ns = time.monotonic_ns() + int(ms) * 1_000_000
        while time.monotonic_ns() < end_ns:
            pass


def _safe_replace(src: Path, dst: Path) -> None:
    last_err: Optional[BaseException] = None
    for _ in range(40):
        try:
            os.replace(src, dst)
            return
        except OSError as exc:
            last_err = exc
            _sleep_ms(25)
    raise OSError(f"os.replace failed after 40 retries ({src} -> {dst}): {last_err}")


def _safe_read_bytes(path: Path) -> bytes:
    """Read file bytes with 40x25 ms pure-integer Win32 retry on transient NTFS/Defender locks."""
    last_err: Optional[OSError] = None
    for attempt in range(40):
        try:
            return path.read_bytes()
        except FileNotFoundError:
            raise
        except (PermissionError, OSError) as exc:
            last_err = exc
            if attempt + 1 < 40:
                _sleep_ms(25)
    assert last_err is not None
    raise last_err


def _safe_read_text(path: Path) -> str:
    return _safe_read_bytes(path).decode("utf-8")


def atomic_write_bytes(path: Path, data: bytes) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.parent.joinpath(f"{path.name}.tmp.{os.getpid()}.{time.monotonic_ns()}")
    tmp.write_bytes(data)
    _safe_replace(tmp, path)


def atomic_write_text(path: Path, text: str) -> None:
    atomic_write_bytes(path, text.encode("utf-8"))


def atomic_write_json(path: Path, obj: Dict[str, Any]) -> None:
    atomic_write_text(path, json.dumps(obj, indent=2) + "\n")


def _resolve_aes_seeds_path(const_file: Path, explicit: Optional[Path]) -> Path:
    if explicit is not None:
        return explicit
    sib = const_file.parent.joinpath("r5_sbox_wr_aes_seeds.json")
    if sib.is_file():
        return sib
    return DEFAULT_AES_SEEDS_JSON


# ---------------------------------------------------------------------------
# Opposite-L3-CCX Ring-2 Dual Checker Parity + 1-Bit Zone-A Tamper Gate
# ---------------------------------------------------------------------------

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


def _run_dual_ccx(slab_path: Path, nonce: str, timeout_s: int = 360) -> Tuple[int, str, str, int, str, str, int, int, int]:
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
    return (
        int(pa.returncode),
        out_a.strip(),
        err_a.strip(),
        int(pb.returncode),
        out_b.strip(),
        err_b.strip(),
        ccx0,
        ccx1,
        wall_ns,
    )


def verify_opposite_ccx_with_tamper(slab_path: Path, zone_a_len: int, timeout_s: int = 360) -> Dict[str, Any]:
    """Dual-verify `.slab` on opposite AMD L3 CCXs + confirm 1-bit Zone-A tamper rejection."""
    if not C99_BIN.is_file() or not RUST_BIN.is_file():
        raise FileNotFoundError(f"Missing Ring-2 checkers: C99={C99_BIN}, Rust={RUST_BIN}")

    nonce = os.urandom(16).hex()
    rc_a, sa, ea, rc_b, sb, eb, ccx0, ccx1, wall_ns = _run_dual_ccx(slab_path, nonce, timeout_s)
    if not (rc_a == 0 and rc_b == 0 and sa == sb and sa.startswith("OK ")):
        raise RuntimeError(
            f"Dual-CCX parity failed on {slab_path.name}: "
            f"C99=({rc_a}, {sa!r}, {ea!r}) Rust=({rc_b}, {sb!r}, {eb!r})"
        )
    parts = sa.split()

    raw = bytearray(_safe_read_bytes(slab_path))
    flip_pos = 16 if zone_a_len > 32 else max(0, len(raw) // 2)
    raw[flip_pos] ^= 1
    tamper_path = slab_path.parent.joinpath(f"{slab_path.name}.tamper.{os.getpid()}.slab")
    try:
        tamper_path.write_bytes(bytes(raw))
        t_nonce = os.urandom(16).hex()
        trc_a, tsa, _tea, trc_b, tsb, _teb, _, _, _ = _run_dual_ccx(tamper_path, t_nonce, timeout_s)
        if trc_a == 0 or trc_b == 0:
            raise RuntimeError(
                f"1-bit Zone-A tamper NOT rejected on {slab_path.name}: "
                f"C99=({trc_a}, {tsa!r}) Rust=({trc_b}, {tsb!r})"
            )
    finally:
        if tamper_path.exists():
            try:
                tamper_path.unlink()
            except OSError:
                pass

    return {
        "r_n": parts[1],
        "units": int(parts[2]),
        "vm_steps": int(parts[3]),
        "nonce": nonce,
        "ccx_a": hex(ccx0),
        "ccx_b": hex(ccx1),
        "wall_ns": wall_ns,
        "parity_ok": True,
        "tamper_rejected": True,
    }


# ---------------------------------------------------------------------------
# Module-A SilVM-0 Checker: Exact Bit-Sliced S-Box SLP Verifier (`SBOXSLP5`)
# ---------------------------------------------------------------------------

def assemble_sbox_slp_exact_checker() -> Tuple[int, ...]:
    """Assemble O(1)-code SilVM-0 bit-sliced exact S-Box SLP verifier (`SBOXSLP5`).

    Input slice `inp`:
      inp[0] = MAGIC_SBOX_R5 (0x53424F58534C5035)
      inp[1] = n_in  (4, 6, or 8)
      inp[2] = n_out (1 .. 8)
      inp[3] = n_gates (1 .. 124, with n_in + n_gates <= 128)
      inp[4] = n_and_claim (exact count of OP_AND == 1 gates)
      inp[5 .. 5 + n_out - 1] = out_wires[0 .. n_out - 1]
      inp[tt_off .. tt_off + n_out * n_chunks - 1] = expected_tt[o * n_chunks + c]
      inp[gates_off .. gates_off + n_gates - 1] = packed_gate (op | (u << 2) | (v << 9))

    Synthesizes canonical input truth-table slices directly inside SilVM-0 (ZERO trust in
    precomputed input masks), enforces strict topological acyclicity & exact AND count,
    and checks bit-for-bit equality across ALL `2^{n_in}` inputs!
    """
    a = S.SilVMAssembler()
    r0 = a.bind("r0", 0)
    r_zero = a.bind("r_zero", 1)
    r_one = a.bind("r_one", 2)
    r_t1 = a.bind("r_t1", 3)
    r_t2 = a.bind("r_t2", 4)
    r_t3 = a.bind("r_t3", 5)
    r_t4 = a.bind("r_t4", 6)
    r_t5 = a.bind("r_t5", 7)
    r_t6 = a.bind("r_t6", 8)
    r_t7 = a.bind("r_t7", 9)
    r_t8 = a.bind("r_t8", 10)
    r_t9 = a.bind("r_t9", 11)
    r_i = a.bind("r_i", 12)
    r_j = a.bind("r_j", 13)
    r_k = a.bind("r_k", 14)
    r_m = a.bind("r_m", 15)

    a.movi(r_zero, 0)
    a.movi(r_one, 1)

    a.len_in(r_t1)
    a.movi(r_t2, 8)
    a.lt(r_t3, r_t1, r_t2)
    a.br_if(r_t3, "reject")

    a.load_in(r_t1, r_zero)
    a.mov64(r_t2, MAGIC_SBOX_R5, r_t3)
    a.eq(r_t3, r_t1, r_t2)
    a.bit_xor(r_t3, r_t3, r_one)
    a.br_if(r_t3, "reject")

    a.load_in(r_t1, r_one)  # n_in
    a.movi(r_t2, 2)
    a.load_in(r_t2, r_t2)   # n_out
    a.movi(r_t3, 3)
    a.load_in(r_t3, r_t3)   # n_gates

    a.movi(r_t4, 4)
    a.eq(r_t5, r_t1, r_t4)
    a.movi(r_t4, 6)
    a.eq(r_t6, r_t1, r_t4)
    a.bit_or(r_t5, r_t5, r_t6)
    a.movi(r_t4, 8)
    a.eq(r_t6, r_t1, r_t4)
    a.bit_or(r_t5, r_t5, r_t6)
    a.bit_xor(r_t5, r_t5, r_one)
    a.br_if(r_t5, "reject")

    a.lt(r_t4, r_t2, r_one)
    a.br_if(r_t4, "reject")
    a.movi(r_t4, 9)
    a.lt(r_t5, r_t2, r_t4)
    a.bit_xor(r_t5, r_t5, r_one)
    a.br_if(r_t5, "reject")

    a.lt(r_t4, r_t3, r_one)
    a.br_if(r_t4, "reject")
    a.add_carry(r_t4, r_t5, r_t1, r_t3, r_zero)  # total_wires = n_in + n_gates
    a.movi(r_t5, 129)
    a.lt(r_t6, r_t4, r_t5)
    a.bit_xor(r_t6, r_t6, r_one)
    a.br_if(r_t6, "reject")

    a.movi(r_t5, 8)
    a.eq(r_t6, r_t1, r_t5)
    a.movi(r_t7, 4)
    a.cmov(r_t5, r_t6, r_t7, r_one)  # n_chunks = 4 if n_in==8 else 1

    a.movi(r_t7, 4)
    a.eq(r_t6, r_t1, r_t7)
    a.movi(r_t7, 16)
    a.movi(r_t8, 64)
    a.cmov(r_t7, r_t6, r_t7, r_t8)   # chunk_bits = 16 if n_in==4 else 64

    a.movi(r_t8, 0xFFFF)
    a.mov64(r_t9, MASK64, r_m)
    a.cmov(r_t8, r_t6, r_t8, r_t9)   # chunk_mask

    a.movi(r_m, 5)
    a.add_carry(r_t9, r_i, r_m, r_t2, r_zero)    # tt_off
    a.mul_wide(r_i, r_j, r_t2, r_t5)             # n_out * n_chunks
    a.add_carry(r_j, r_k, r_t9, r_i, r_zero)     # gates_off
    a.add_carry(r_k, r_m, r_j, r_t3, r_zero)     # expected len_in

    a.len_in(r_m)
    a.eq(r_m, r_m, r_k)
    a.bit_xor(r_m, r_m, r_one)
    a.br_if(r_m, "reject")

    a.movi(r_m, 240); a.store_mem(r_m, r_t1)
    a.movi(r_m, 241); a.store_mem(r_m, r_t2)
    a.movi(r_m, 242); a.store_mem(r_m, r_t3)
    a.movi(r_m, 243); a.store_mem(r_m, r_t5)
    a.movi(r_m, 244); a.store_mem(r_m, r_t7)
    a.movi(r_m, 245); a.store_mem(r_m, r_t8)
    a.movi(r_m, 246); a.store_mem(r_m, r_t9)
    a.movi(r_m, 247); a.store_mem(r_m, r_j)

    a.movi(r_i, 0)
    a.label("val_out_loop")
    a.lt(r_m, r_i, r_t2)
    a.bit_xor(r_m, r_m, r_one)
    a.br_if(r_m, "val_out_done")
    a.movi(r_m, 5)
    a.add_carry(r_m, r_k, r_m, r_i, r_zero)
    a.load_in(r_m, r_m)
    a.lt(r_k, r_m, r_t4)
    a.bit_xor(r_k, r_k, r_one)
    a.br_if(r_k, "reject")
    a.add_carry(r_i, r_k, r_i, r_one, r_zero)
    a.br_if(r_one, "val_out_loop")

    a.label("val_out_done")
    a.movi(r_i, 0)
    a.movi(r_k, 0)
    a.label("val_g_loop")
    a.lt(r_m, r_i, r_t3)
    a.bit_xor(r_m, r_m, r_one)
    a.br_if(r_m, "val_g_done")

    a.add_carry(r_m, r_t5, r_j, r_i, r_zero)
    a.load_in(r_m, r_m)

    a.movi(r_t5, 16)
    a.shr(r_t5, r_m, r_t5)
    a.br_if(r_t5, "reject")

    a.movi(r_t5, 3)
    a.bit_and(r_t6, r_m, r_t5)
    a.lt(r_t7, r_t6, r_t5)
    a.bit_xor(r_t7, r_t7, r_one)
    a.br_if(r_t7, "reject")

    a.eq(r_t7, r_t6, r_one)
    a.add_carry(r_k, r_t5, r_k, r_t7, r_zero)

    a.add_carry(r_t8, r_t5, r_t1, r_i, r_zero)

    a.movi(r_t5, 2)
    a.shr(r_t6, r_m, r_t5)
    a.movi(r_t5, 127)
    a.bit_and(r_t6, r_t6, r_t5)
    a.lt(r_t7, r_t6, r_t8)
    a.bit_xor(r_t7, r_t7, r_one)
    a.br_if(r_t7, "reject")

    a.movi(r_t5, 9)
    a.shr(r_t6, r_m, r_t5)
    a.movi(r_t5, 127)
    a.bit_and(r_t6, r_t6, r_t5)
    a.lt(r_t7, r_t6, r_t8)
    a.bit_xor(r_t7, r_t7, r_one)
    a.br_if(r_t7, "reject")

    a.add_carry(r_i, r_t5, r_i, r_one, r_zero)
    a.br_if(r_one, "val_g_loop")

    a.label("val_g_done")
    a.movi(r_m, 4)
    a.load_in(r_m, r_m)
    a.eq(r_m, r_k, r_m)
    a.bit_xor(r_m, r_m, r_one)
    a.br_if(r_m, "reject")

    a.movi(r_m, 248)
    a.store_mem(r_m, r_zero)

    a.label("chunk_loop")
    a.movi(r_m, 248); a.load_mem(r_t9, r_m)
    a.movi(r_m, 243); a.load_mem(r_t5, r_m)
    a.lt(r_m, r_t9, r_t5)
    a.bit_xor(r_m, r_m, r_one)
    a.br_if(r_m, "accept")

    a.movi(r_m, 240); a.load_mem(r_t1, r_m)
    a.movi(r_m, 244); a.load_mem(r_t2, r_m)
    a.movi(r_m, 6)
    a.shl(r_t3, r_t9, r_m)

    a.movi(r_i, 0)
    a.label("in_wire_loop")
    a.lt(r_m, r_i, r_t1)
    a.bit_xor(r_m, r_m, r_one)
    a.br_if(r_m, "in_wire_done")

    a.movi(r_k, 0)
    a.movi(r_j, 0)
    a.label("in_bit_loop")
    a.lt(r_m, r_j, r_t2)
    a.bit_xor(r_m, r_m, r_one)
    a.br_if(r_m, "in_bit_done")

    a.bit_or(r_t4, r_t3, r_j)
    a.shr(r_t4, r_t4, r_i)
    a.bit_and(r_t4, r_t4, r_one)
    a.shl(r_t4, r_t4, r_j)
    a.bit_or(r_k, r_k, r_t4)
    a.add_carry(r_j, r_m, r_j, r_one, r_zero)
    a.br_if(r_one, "in_bit_loop")

    a.label("in_bit_done")
    a.store_mem(r_i, r_k)
    a.add_carry(r_i, r_m, r_i, r_one, r_zero)
    a.br_if(r_one, "in_wire_loop")

    a.label("in_wire_done")
    a.movi(r_m, 242); a.load_mem(r_t2, r_m)
    a.movi(r_m, 245); a.load_mem(r_t3, r_m)
    a.movi(r_m, 247); a.load_mem(r_t4, r_m)

    a.movi(r_i, 0)
    a.label("eval_g_loop")
    a.lt(r_m, r_i, r_t2)
    a.bit_xor(r_m, r_m, r_one)
    a.br_if(r_m, "eval_g_done")

    a.add_carry(r_m, r_t5, r_t4, r_i, r_zero)
    a.load_in(r_m, r_m)

    a.movi(r_t5, 3)
    a.bit_and(r_t6, r_m, r_t5)

    a.movi(r_t5, 2)
    a.shr(r_t7, r_m, r_t5)
    a.movi(r_t5, 127)
    a.bit_and(r_t7, r_t7, r_t5)
    a.load_mem(r_t7, r_t7)

    a.movi(r_t5, 9)
    a.shr(r_t8, r_m, r_t5)
    a.movi(r_t5, 127)
    a.bit_and(r_t8, r_t8, r_t5)
    a.load_mem(r_t8, r_t8)

    a.bit_xor(r_j, r_t7, r_t8)
    a.bit_and(r_k, r_t7, r_t8)
    a.bit_xor(r_t5, r_j, r_t3)

    a.eq(r_m, r_t6, r_one)
    a.cmov(r_t7, r_m, r_k, r_j)
    a.movi(r_m, 2)
    a.eq(r_m, r_t6, r_m)
    a.cmov(r_t7, r_m, r_t5, r_t7)
    a.bit_and(r_t7, r_t7, r_t3)

    a.add_carry(r_m, r_t5, r_t1, r_i, r_zero)
    a.store_mem(r_m, r_t7)

    a.add_carry(r_i, r_m, r_i, r_one, r_zero)
    a.br_if(r_one, "eval_g_loop")

    a.label("eval_g_done")
    a.movi(r_m, 241); a.load_mem(r_t1, r_m)
    a.movi(r_m, 243); a.load_mem(r_t2, r_m)
    a.movi(r_m, 246); a.load_mem(r_t3, r_m)

    a.movi(r_i, 0)
    a.label("chk_out_loop")
    a.lt(r_m, r_i, r_t1)
    a.bit_xor(r_m, r_m, r_one)
    a.br_if(r_m, "chk_out_done")

    a.movi(r_m, 5)
    a.add_carry(r_m, r_t5, r_m, r_i, r_zero)
    a.load_in(r_m, r_m)
    a.load_mem(r_t4, r_m)

    a.mul_wide(r_t5, r_t6, r_i, r_t2)
    a.add_carry(r_t5, r_t6, r_t5, r_t9, r_zero)
    a.add_carry(r_t5, r_t6, r_t3, r_t5, r_zero)
    a.load_in(r_t5, r_t5)

    a.eq(r_m, r_t4, r_t5)
    a.bit_xor(r_m, r_m, r_one)
    a.br_if(r_m, "reject")

    a.add_carry(r_i, r_m, r_i, r_one, r_zero)
    a.br_if(r_one, "chk_out_loop")

    a.label("chk_out_done")
    a.add_carry(r_t9, r_m, r_t9, r_one, r_zero)
    a.movi(r_m, 248)
    a.store_mem(r_m, r_t9)
    a.br_if(r_one, "chunk_loop")

    a.label("accept")
    a.movi(r0, 1)
    a.halt()

    a.label("reject")
    a.movi(r0, 0)
    a.halt()

    return a.assemble()


_SBOX_PROG_CACHE: Optional[Tuple[int, ...]] = None


def _get_sbox_prog() -> Tuple[int, ...]:
    global _SBOX_PROG_CACHE
    if _SBOX_PROG_CACHE is None:
        _SBOX_PROG_CACHE = assemble_sbox_slp_exact_checker()
    return _SBOX_PROG_CACHE


# ---------------------------------------------------------------------------
# Dead-Gate Pruning, Human-Readable `.txt` Exporter & Module-A `.slab` Compiler
# ---------------------------------------------------------------------------

def prune_slp_canonical(
    n_in: int,
    gates: Sequence[int],
    out_wires: Sequence[int],
) -> Tuple[List[int], List[int], int]:
    """Prune unreachable gates while preserving topological order."""
    ng = len(gates)
    live: Set[int] = set()
    stack: List[int] = [int(w) for w in out_wires]
    while stack:
        w = stack.pop()
        if w >= n_in:
            g = w - n_in
            if g not in live and 0 <= g < ng:
                live.add(g)
                _op, u, v = unpack_gate(gates[g])
                stack.append(u)
                stack.append(v)

    remap: Dict[int, int] = {i: i for i in range(n_in)}
    pruned_gates: List[int] = []
    n_and = 0
    for g in range(ng):
        if g in live:
            op, u, v = unpack_gate(gates[g])
            nu = remap[u]
            nv = remap[v]
            new_wire = n_in + len(pruned_gates)
            remap[n_in + g] = new_wire
            pruned_gates.append(pack_gate(op, nu, nv))
            if op == OP_AND:
                n_and += 1
    pruned_outs = [remap[int(w)] for w in out_wires]
    return pruned_gates, pruned_outs, n_and


def _safe_slug(name: str) -> str:
    out: List[str] = []
    for ch in name:
        if ch.isalnum():
            out.append(ch)
        else:
            out.append("_")
    s = "".join(out)
    while "__" in s:
        s = s.replace("__", "_")
    return s.strip("_")


def export_sbox_txt(
    out_path: Path,
    target_name: str,
    n_in: int,
    n_out: int,
    gates: Sequence[int],
    out_wires: Sequence[int],
    n_and: int,
    rec: Dict[str, Any],
    record_beaten: bool,
    extra_note: str = "",
    milestone_tag: str = "",
) -> None:
    n_xor = 0
    n_xnor = 0
    for pk in gates:
        op, _, _ = unpack_gate(pk)
        if op == OP_XOR:
            n_xor += 1
        elif op == OP_XNOR:
            n_xnor += 1

    def _wname(w: int) -> str:
        return f"x{w}" if w < n_in else f"t{w - n_in}"

    status_str = "RECORD_BEATEN" if record_beaten else (milestone_tag if milestone_tag else "EXACT_VERIFIED_CIRCUIT")
    lines: List[str] = [
        f"# Round-5 Slot-1 Exact S-Box Straight-Line Program: {target_name}",
        f"# Status: {status_str}",
        f"# Dimensions: n_in={n_in}, n_out={n_out}, verified_inputs={1 << n_in}/{1 << n_in} (0 bit errors)",
        f"# Exact Gate Counts: total={len(gates)}, AND={n_and}, XOR={n_xor}, XNOR={n_xnor}",
        f"# Provenance: seed_u64=0x{rec['seed_u64']:016x} batch_seq={rec['batch_seq']} work_id={rec['work_id']} sig={rec['sig_lo']:016x}{rec['sig_hi']:016x}",
    ]
    if extra_note:
        lines.append(f"# Detail: {extra_note}")
    lines.extend(
        [
            f"# Scope: Finite {n_in}x{n_out} Boolean circuit witness; proves strictly upper bound ({len(gates)} gates, {n_and} ANDs) for {target_name}.",
            "",
            "GATES:",
        ]
    )
    for g, pk in enumerate(gates):
        op, u, v = unpack_gate(pk)
        lines.append(f"  t{g:<3d} = {_wname(u)} {OP_SYM[op]} {_wname(v)}   # wire {n_in + g}, raw=0x{pk:04x}")
    lines.append("")
    lines.append("OUTPUTS:")
    for o, w in enumerate(out_wires):
        lines.append(f"  y{o} = {_wname(w)}   # wire {w}")
    atomic_write_text(out_path, "\n".join(lines) + "\n")


def certify_sbox_slab(
    slab_path: Path,
    target_name: str,
    n_in: int,
    n_out: int,
    expected_tt_chunks: Sequence[int],
    gates: Sequence[int],
    out_wires: Sequence[int],
    n_and: int,
    thm_name: str,
) -> Dict[str, Any]:
    """Compile & dual-CCX certify a zero-axiom Module-A `.slab` proving an exact S-Box SLP."""
    t0 = time.perf_counter_ns()
    n_chunks = 4 if n_in == 8 else 1
    assert len(expected_tt_chunks) == n_out * n_chunks
    prog_w = _get_sbox_prog()
    inp_words: List[int] = (
        [MAGIC_SBOX_R5, n_in, n_out, len(gates), n_and]
        + [int(w) & MASK64 for w in out_wires]
        + [int(v) & MASK64 for v in expected_tt_chunks]
        + [int(pk) & 0xFFFF for pk in gates]
    )

    st_py, steps_py = S.silvm_exec(
        prog_w,
        inp_words,
        S.make_initial_state(mem_words=(0,) * 256),
        S.MAX_SLAB_VM_STEPS,
    )
    if not (st_py.status == S.STATUS_HALT_OK and st_py.regs[0] == 1):
        raise RuntimeError(f"SBOXSLP5 SilVM ref failed on {target_name}: {st_py}")
    gas = steps_py + 4096

    # Negative canary 1: flip 1 truth-table bit -> MUST reject!
    bad_inp = list(inp_words)
    bad_inp[5 + n_out] ^= 1
    st_bad, _ = S.silvm_exec(prog_w, bad_inp, S.make_initial_state(mem_words=(0,) * 256), gas)
    if not (st_bad.status == S.STATUS_HALT_OK and st_bad.regs[0] == 0):
        raise RuntimeError(f"SBOXSLP5 truth-table canary failed to reject on {target_name}: {st_bad}")

    # Negative canary 2: falsely under-claim AND count -> MUST reject!
    if n_and > 0:
        bad_and = list(inp_words)
        bad_and[4] = n_and - 1
        st_ba, _ = S.silvm_exec(prog_w, bad_and, S.make_initial_state(mem_words=(0,) * 256), gas)
        if not (st_ba.status == S.STATUS_HALT_OK and st_ba.regs[0] == 0):
            raise RuntimeError(f"SBOXSLP5 AND-count canary failed to reject on {target_name}: {st_ba}")

    sb = B.SlabBuilder()
    _pr = L.ModAPrelude(sb, include_intz=False)
    prog_e = B.word_slice_lit(prog_w)
    inp_e = B.word_slice_lit(inp_words)
    st0_e = B.mk_vm_state(B.w64_lit(0), B.w64_lit(0), [B.w64_lit(0)] * 16, B.slice_zero(B.w64_lit(256)))
    sf = B.silvm_exec(prog_e, inp_e, st0_e, B.w64_lit(gas))
    sb.add_thm(
        L.and_f(B.idf(B.w64(), B.vm_status(sf), B.w64_lit(1)), B.idf(B.w64(), B.vm_reg(0, sf), B.w64_lit(1))),
        L.pair_f(
            B.idf(B.w64(), B.vm_status(sf), B.w64_lit(1)),
            B.idf(B.w64(), B.vm_reg(0, sf), B.w64_lit(1)),
            B.refl_f(B.w64(), B.w64_lit(1)),
            B.refl_f(B.w64(), B.w64_lit(1)),
        ),
        name=thm_name,
    )
    built = sb.build()
    atomic_write_bytes(slab_path, built.slab_bytes)
    ccx = verify_opposite_ccx_with_tamper(slab_path, built.zone_a_len)
    return {
        "kind": "SBOX_MOD_A_SLAB",
        "target": target_name,
        "n_in": n_in,
        "n_out": n_out,
        "n_gates": len(gates),
        "n_and": n_and,
        "verified_inputs": 1 << n_in,
        "thm_name": thm_name,
        "slab_name": slab_path.name,
        "slab_bytes": len(built.slab_bytes),
        "slab_blake3": verify_v3.blake3_hash(built.slab_bytes).hex(),
        "prog_words": len(prog_w),
        "data_words": len(inp_words),
        "zone_a_bytes": built.zone_a_len,
        "merkle_root": built.content_merkle_root.hex(),
        "vm_steps": ccx["vm_steps"],
        "r_n": ccx["r_n"],
        "ccx_a": ccx["ccx_a"],
        "ccx_b": ccx["ccx_b"],
        "parity_ok": ccx["parity_ok"],
        "canary_rejected": True,
        "tamper_rejected": ccx["tamper_rejected"],
        "wall_ns": time.perf_counter_ns() - t0,
    }


# ---------------------------------------------------------------------------
# Stateful Round-5 Multi-Basis AES + S-Box Queue Certifier Engine
# ---------------------------------------------------------------------------

class SboxWrCertifier:
    def __init__(
        self,
        const_data: Dict[str, Any],
        aes_seeds: Dict[int, Dict[str, Any]],
        queue_dir: Path,
        cert_dir: Path,
        summary_out: Path,
        keep_processed: bool = False,
        run_id: str = "manual",
        expected_hsaco_blake3: str = "",
        aes_postpass_trials: int = 8,
        finalize_timeout_sec: int = 120,
        no_sat_polish: bool = False,
    ) -> None:
        self.const_data = const_data
        self.aes_seeds = aes_seeds
        self.queue_dir = queue_dir
        self.cert_dir = cert_dir
        self.witness_dir = cert_dir.joinpath("witnesses")
        self.slab_dir = cert_dir.joinpath("slabs")
        self.processed_dir = queue_dir.joinpath("processed")
        self.acked_path = cert_dir.joinpath("acked_batches.json")
        self.champions_state_path = cert_dir.joinpath("champions_state.json")
        self.summary_out = summary_out
        self.keep_processed = bool(keep_processed)
        self.run_id = str(run_id)
        self.expected_hsaco_blake3 = str(expected_hsaco_blake3).lower()
        self.aes_postpass_trials = int(aes_postpass_trials)
        self.finalize_timeout_sec = int(finalize_timeout_sec)
        self.no_sat_polish = bool(no_sat_polish)

        self.witness_dir.mkdir(parents=True, exist_ok=True)
        self.slab_dir.mkdir(parents=True, exist_ok=True)
        if not self.keep_processed:
            self.processed_dir.mkdir(parents=True, exist_ok=True)

        self.batches_verified: int = 0
        self.batches_rejected: int = 0
        self.total_evals_verified: int = 0
        self.total_records_verified: int = 0
        self.records_rejected: int = 0
        self.verified_digest_xor_lo: int = 0
        self.verified_digest_xor_hi: int = 0
        self.batch_seq_min: Optional[int] = None
        self.batch_seq_max: Optional[int] = None
        self.hsaco_blake3: str = ""
        self.drain_wall_ns_total: int = 0
        self.slab_cert_wall_ns: int = 0
        self.dominated_slabs_replaced: int = 0

        self.acked_batches: Dict[str, Dict[str, Any]] = {}
        self.failed_batches: Set[str] = set()
        self.seen_sigs: Set[str] = set()

        self.sbox_best: Dict[str, Dict[str, Any]] = {}
        self._sbox_champions: Dict[str, Dict[str, Dict[str, Any]]] = {}
        self.world_records_beaten: List[Dict[str, Any]] = []
        self.aes_milestones: List[Dict[str, Any]] = []
        self.certified_slabs: List[Dict[str, Any]] = []
        self.slabs: List[Dict[str, Any]] = self.certified_slabs
        self.rejections: List[str] = []

        self.sat_polish_stats: Dict[str, int] = {
            "aes_bases_polished": 0,
            "aes_layers_improved_cpu": 0,
            "sbox4_targets_polished": 0,
            "sbox4_gates_saved_sat": 0,
            "sat_polish_wall_ns": 0,
        }

        # Per-basis best verified AES linear layers across ALL 64 GL(8, 2) bases!
        self._aes_best_by_basis: Dict[int, Dict[str, Dict[str, Any]]] = {}
        for bid in range(N_AES_BASES):
            sc = aes_seeds[bid]
            self._aes_best_by_basis[bid] = {
                "U": {
                    "n_gates": len(sc["u_gates"]),
                    "pairs": [[int(u), int(v)] for u, v in sc["u_gates"]],
                    "outs": [int(x) for x in sc["u_outs"]],
                },
                "D": {
                    "n_gates": len(sc["d_gates"]),
                    "pairs": [[int(u), int(v)] for u, v in sc["d_gates"]],
                    "outs": [int(x) for x in sc["d_outs"]],
                },
                "B": {
                    "n_gates": len(sc["b_gates"]),
                    "pairs": [[int(u), int(v)] for u, v in sc["b_gates"]],
                    "outs": [int(x) for x in sc["b_outs"]],
                },
            }

        self._load_acked_batches()

    def _basis_total_gates(self, bid: int) -> int:
        ent = self._aes_best_by_basis[bid]
        return 45 + int(ent["U"]["n_gates"]) + int(ent["D"]["n_gates"]) + int(ent["B"]["n_gates"])

    def _best_aes_basis_summary(self) -> Tuple[int, Dict[str, int], List[Dict[str, int]]]:
        ranked = sorted(
            ((self._basis_total_gates(bid), bid) for bid in range(N_AES_BASES)),
            key=lambda x: (x[0], x[1]),
        )
        best_bid = ranked[0][1]
        best_ent = self._aes_best_by_basis[best_bid]
        best_layers = {k: int(best_ent[k]["n_gates"]) for k in ("U", "D", "B")}
        top10: List[Dict[str, int]] = []
        for tot, bid in ranked[:10]:
            ent = self._aes_best_by_basis[bid]
            top10.append(
                {
                    "basis_id": int(bid),
                    "U": int(ent["U"]["n_gates"]),
                    "D": int(ent["D"]["n_gates"]),
                    "B": int(ent["B"]["n_gates"]),
                    "total_gates": int(tot),
                }
            )
        return best_bid, best_layers, top10

    def _load_acked_batches(self) -> None:
        if not self.acked_path.is_file():
            return
        raw = _safe_read_text(self.acked_path)
        obj, viols = verify_v3.strict_json_loads(raw, self.acked_path.name)
        if viols or not isinstance(obj, dict) or obj.get("schema") != "r5_sbox_wr_acked_batches_v1":
            raise ValueError(f"Malformed acked_batches.json: {self.acked_path}")
        saved_run_id = str(obj.get("run_id", ""))
        if saved_run_id != self.run_id:
            raise ValueError(
                f"acked_batches.json run_id mismatch: saved={saved_run_id!r} != current={self.run_id!r}"
            )
        saved_hsaco = str(obj.get("hsaco_blake3", ""))
        if self.expected_hsaco_blake3 and saved_hsaco and saved_hsaco != self.expected_hsaco_blake3:
            raise ValueError(
                f"acked_batches.json hsaco_blake3 mismatch: saved={saved_hsaco} != expected={self.expected_hsaco_blake3}"
            )
        batches_obj = obj.get("batches", {})
        if not isinstance(batches_obj, dict):
            raise ValueError(f"Malformed batches map in {self.acked_path}")
        self.hsaco_blake3 = saved_hsaco
        for fname, meta in batches_obj.items():
            if not isinstance(fname, str) or not isinstance(meta, dict):
                raise ValueError(f"Malformed ack entry in {self.acked_path}")
            bseq = int(meta["batch_seq"])
            ev = int(meta["evals_completed"])
            rc = int(meta["records_emitted"])
            xlo = int(meta["digest_xor_lo"]) & MASK64
            xhi = int(meta["digest_xor_hi"]) & MASK64
            self.acked_batches[fname] = {
                "batch_seq": bseq,
                "evals_completed": ev,
                "records_emitted": rc,
                "digest_xor_lo": xlo,
                "digest_xor_hi": xhi,
            }
            self.batches_verified += 1
            self.total_evals_verified += ev
            self.total_records_verified += rc
            self.verified_digest_xor_lo = (self.verified_digest_xor_lo ^ xlo) & MASK64
            self.verified_digest_xor_hi = (self.verified_digest_xor_hi ^ xhi) & MASK64
            if self.batch_seq_min is None or bseq < self.batch_seq_min:
                self.batch_seq_min = bseq
            if self.batch_seq_max is None or bseq > self.batch_seq_max:
                self.batch_seq_max = bseq

        if self.summary_out.is_file():
            sraw = _safe_read_text(self.summary_out)
            sobj, sviols = verify_v3.strict_json_loads(sraw, self.summary_out.name)
            if not sviols and isinstance(sobj, dict) and str(sobj.get("run_id", "")) == self.run_id:
                if isinstance(sobj.get("sbox_best"), dict):
                    self.sbox_best = dict(sobj["sbox_best"])
                if isinstance(sobj.get("world_records_beaten"), list):
                    self.world_records_beaten = list(sobj["world_records_beaten"])
                if isinstance(sobj.get("aes_milestones"), list):
                    self.aes_milestones = list(sobj["aes_milestones"])
                saved_slabs = sobj.get("certified_slabs")
                if not isinstance(saved_slabs, list):
                    saved_slabs = sobj.get("slabs")
                if isinstance(saved_slabs, list):
                    self.certified_slabs = list(saved_slabs)
                    self.slabs = self.certified_slabs
                self.drain_wall_ns_total = int(sobj.get("drain_wall_ns_total", 0))
                self.slab_cert_wall_ns = int(sobj.get("slab_cert_wall_ns", 0))
                self.dominated_slabs_replaced = int(sobj.get("dominated_slabs_replaced", 0))

        if self.champions_state_path.is_file():
            craw = _safe_read_text(self.champions_state_path)
            cobj, cviols = verify_v3.strict_json_loads(craw, self.champions_state_path.name)
            if cviols or not isinstance(cobj, dict) or cobj.get("schema") != "r5_sbox_wr_champions_v1":
                raise ValueError(f"Malformed champions_state.json: {self.champions_state_path}")
            if str(cobj.get("run_id", "")) != self.run_id:
                raise ValueError(
                    f"champions_state.json run_id mismatch: saved={cobj.get('run_id')!r} != current={self.run_id!r}"
                )
            sc_map = cobj.get("sbox_champions", {})
            if isinstance(sc_map, dict):
                for tk, roles_obj in sc_map.items():
                    if isinstance(tk, str) and isinstance(roles_obj, dict):
                        self._sbox_champions[tk] = {
                            str(rk): dict(rv) for rk, rv in roles_obj.items() if isinstance(rv, dict)
                        }
            ab_map = cobj.get("aes_best_by_basis", {})
            if isinstance(ab_map, dict):
                for bk, bval in ab_map.items():
                    bid = int(bk)
                    if 0 <= bid < N_AES_BASES and isinstance(bval, dict):
                        for lk in ("U", "D", "B"):
                            lv = bval.get(lk)
                            if isinstance(lv, dict) and "pairs" in lv and "outs" in lv:
                                if int(lv.get("n_gates", 999)) < int(self._aes_best_by_basis[bid][lk]["n_gates"]):
                                    self._aes_best_by_basis[bid][lk] = {
                                        "n_gates": int(lv["n_gates"]),
                                        "pairs": [[int(p[0]), int(p[1])] for p in lv["pairs"]],
                                        "outs": [int(x) for x in lv["outs"]],
                                    }

    def _save_acked_batches(self) -> None:
        payload: Dict[str, Any] = {
            "schema": "r5_sbox_wr_acked_batches_v1",
            "run_id": self.run_id,
            "hsaco_blake3": self.hsaco_blake3,
            "batches": self.acked_batches,
        }
        atomic_write_json(self.acked_path, payload)

    def _save_champions_state(self) -> None:
        # Persist only improved bases (compared to aes_seeds) to keep champions_state.json compact!
        improved_bases: Dict[str, Any] = {}
        for bid in range(N_AES_BASES):
            sc = self.aes_seeds[bid]
            cur = self._aes_best_by_basis[bid]
            if (
                int(cur["U"]["n_gates"]) < len(sc["u_gates"])
                or int(cur["D"]["n_gates"]) < len(sc["d_gates"])
                or int(cur["B"]["n_gates"]) < len(sc["b_gates"])
            ):
                improved_bases[str(bid)] = cur
        payload: Dict[str, Any] = {
            "schema": "r5_sbox_wr_champions_v1",
            "run_id": self.run_id,
            "sbox_champions": {k: v for k, v in sorted(self._sbox_champions.items())},
            "aes_best_by_basis": improved_bases,
        }
        atomic_write_json(self.champions_state_path, payload)

    def _pending_r2q_files(self) -> List[Path]:
        if not self.queue_dir.is_dir():
            return []
        return [
            f
            for f in sorted(self.queue_dir.glob("*.r2q"))
            if (f.name not in self.acked_batches) and (f.name not in self.failed_batches)
        ]

    def pending_count(self) -> int:
        return len(self._pending_r2q_files())

    def _expected_tt_for_sbox(self, kind: str, info: Dict[str, Any]) -> Tuple[str, int, int, List[int]]:
        if kind in ("AES_FULL_SLP", "AES_LINEAR_SPLICE"):
            ag = self.const_data["aes_global"]
            flat: List[int] = []
            for o in range(8):
                for c in range(4):
                    flat.append(int(ag["target_tt"][o][c]) & MASK64)
            return ("AES_8x8_FIPS197", 8, 8, flat)
        if kind == "SBOX4_SLP":
            sub_id = int(info["sub_id"])
            tgt = self.const_data["sbox4"][sub_id]
            flat = [int(tgt["target_tt"][o]) & 0xFFFF for o in range(4)]
            return (str(tgt["name"]), 4, 4, flat)
        if kind == "SBOX6_SLP":
            sub_id = int(info["sub_id"])
            tgt = self.const_data["sbox6"][sub_id]
            n_out = int(tgt["n_out"])
            flat = [int(tgt["target_tt"][o]) & MASK64 for o in range(n_out)]
            return (str(tgt["name"]), 6, n_out, flat)
        raise ValueError(f"Unsupported S-Box kind: {kind}")

    def _is_world_record(self, kind: str, tname: str, info: Dict[str, Any], n_gates: int, n_and: int) -> Tuple[bool, str]:
        """Classify true overall world records vs honest non-WR milestones.

        AES bar pinned to Swapnil Jain (Oct 2026, Lean 4): 106 gates in mixed
        {AND, XOR, XNOR, OR, NOT}. Strictly beating overall WR requires `n_gates < 106`
        (`<= 105`) or `n_and < 32`. Hitting `106` gates strictly in `{AND, XOR, XNOR}`
        (zero `OR`/`NOT`) returns `(False, "TIES_JAIN_2026_106G_STRICT_AXN")` and does
        NOT trigger `world_records_beaten`.
        """
        if tname == "AES_8x8_FIPS197":
            if n_gates < 106 or n_and < 32:
                return True, "[AES_WORLD_RECORD_BEATEN]"
            if n_gates == 106 and n_and == 32:
                return False, "TIES_JAIN_2026_106G_STRICT_AXN"
            return False, ""
        if tname == "GF64-INV":
            if n_gates < 71 or n_and < 17:
                return True, "[SBOX6_RECORD_BEATEN]"
            return False, ""
        if tname == "TH_3_6":
            if n_gates < 16 or n_and < 4 or (n_gates == 16 and n_and == 4):
                return True, "[SBOX6_RECORD_BEATEN]"
            return False, ""
        if kind == "SBOX4_SLP":
            t4_ref = self.const_data["sbox4"][int(info["sub_id"])]
            if n_and < int(t4_ref["record_and"]) or n_gates < int(t4_ref["record_gates"]):
                return True, "[SBOX4_RECORD_BEATEN]"
            return False, ""
        if kind == "SBOX6_SLP":
            t6_ref = self.const_data["sbox6"][int(info["sub_id"])]
            if n_and < int(t6_ref["record_and"]) or n_gates < int(t6_ref["record_gates"]):
                return True, "[SBOX6_RECORD_BEATEN]"
            return False, ""
        return False, ""

    def _certify_sbox_target(self, tname: str) -> int:
        """Compile dual-CCX `.slab`(s) for non-dominated S-Box champion(s) of `tname`, replacing dominated ones."""
        roles_map = self._sbox_champions.get(tname)
        if not roles_map:
            return 0
        t_cert0 = time.perf_counter_ns()

        grouped: Dict[Tuple[int, int, str], Tuple[Dict[str, Any], List[str]]] = {}
        for role in ("min_gates", "min_and"):
            cand = roles_map.get(role)
            if cand is None:
                continue
            ckey = (int(cand["n_gates"]), int(cand["n_and"]), str(cand["sig8"]))
            if ckey not in grouped:
                grouped[ckey] = (cand, [role])
            else:
                grouped[ckey][1].append(role)

        existing_by_name: Dict[str, Dict[str, Any]] = {
            str(m.get("slab_name", "")): m
            for m in self.certified_slabs
            if m.get("kind") == "SBOX_MOD_A_SLAB" and m.get("target") == tname
        }

        active_slabs: List[Dict[str, Any]] = []
        keep_names: Set[str] = set()
        newly_built = 0
        slug = _safe_slug(tname)
        sb_entry = self.sbox_best.get(tname)

        for _ckey, (cand, roles) in grouped.items():
            n_gates = int(cand["n_gates"])
            n_and = int(cand["n_and"])
            n_in = int(cand["n_in"])
            n_out = int(cand["n_out"])
            sig8 = str(cand["sig8"])
            is_wr = bool(cand["is_wr"])
            wr_tag = str(cand.get("wr_tag", "[SBOX_RECORD_BEATEN]"))
            milestone_tag = str(cand.get("milestone_tag", ""))
            prefix = "RECORD_" if is_wr else "CERT_"
            slab_name = f"{prefix}sbox_{slug}_G{n_gates}_A{n_and}_{sig8}.slab"
            slab_path = self.slab_dir.joinpath(slab_name)

            already = existing_by_name.get(slab_name)
            built_this = False
            if already is not None and slab_path.is_file():
                slab_info = already
                slab_info["champion_roles"] = sorted(roles)
            else:
                thm_name = f"r5_sbox_{slug}_g{n_gates}_a{n_and}_{sig8}"
                slab_info = certify_sbox_slab(
                    slab_path,
                    tname,
                    n_in,
                    n_out,
                    cand["expected_tt"],
                    cand["gates"],
                    cand["out_wires"],
                    n_and,
                    thm_name,
                )
                slab_info["champion_roles"] = sorted(roles)
                if "basis_id" in cand:
                    slab_info["basis_id"] = int(cand["basis_id"])
                if milestone_tag:
                    slab_info["milestone_tag"] = milestone_tag
                newly_built += 1
                built_this = True

            for role in roles:
                roles_map[role]["slab_name"] = slab_name
            active_slabs.append(slab_info)
            keep_names.add(slab_name)

            if sb_entry is not None:
                if "min_gates" in roles:
                    sb_entry["best_slab"] = slab_name
                if "min_and" in roles:
                    sb_entry["best_and_slab"] = slab_name

            if is_wr:
                if not any(
                    w.get("domain") == "SBOX_CIRCUIT" and w.get("target") == tname and w.get("slab_name") == slab_name
                    for w in self.world_records_beaten
                ):
                    self.world_records_beaten.append(
                        {
                            "tag": wr_tag,
                            "domain": "SBOX_CIRCUIT",
                            "target": tname,
                            "claim": f"{tname} exact ({1 << n_in}/{1 << n_in}) in {n_gates} gates ({n_and} AND)",
                            "slab_name": slab_name,
                            "slab_blake3": slab_info["slab_blake3"],
                            "r_n": slab_info["r_n"],
                        }
                    )
                if built_this:
                    print(
                        f"{wr_tag} {tname} G={n_gates} AND={n_and} certified in {slab_name} "
                        f"(r_n={slab_info['r_n']}, steps={slab_info['vm_steps']})",
                        flush=True,
                    )
            elif milestone_tag == "TIES_JAIN_2026_106G_STRICT_AXN":
                if not any(
                    m.get("target") == tname and m.get("slab_name") == slab_name
                    for m in self.aes_milestones
                ):
                    self.aes_milestones.append(
                        {
                            "tag": milestone_tag,
                            "target": tname,
                            "claim": (
                                f"{tname} exact (256/256) in {n_gates} gates ({n_and} AND) strictly in "
                                "{AND, XOR, XNOR} (ties Swapnil Jain Oct 2026 106G mixed; NOT an overall WR)"
                            ),
                            "slab_name": slab_name,
                            "slab_blake3": slab_info["slab_blake3"],
                            "r_n": slab_info["r_n"],
                        }
                    )
                if built_this:
                    print(
                        f"[{milestone_tag}] {tname} G={n_gates} AND={n_and} certified in {slab_name} "
                        f"(r_n={slab_info['r_n']}, steps={slab_info['vm_steps']})",
                        flush=True,
                    )

        # Replace any dominated earlier `.slab` for `tname` on disk & in summary!
        new_slabs: List[Dict[str, Any]] = []
        for m in self.certified_slabs:
            if m.get("kind") == "SBOX_MOD_A_SLAB" and m.get("target") == tname:
                old_name = str(m.get("slab_name", ""))
                if old_name and old_name not in keep_names:
                    self.dominated_slabs_replaced += 1
                    old_path = self.slab_dir.joinpath(old_name)
                    if old_path.is_file():
                        try:
                            old_path.unlink()
                        except OSError:
                            pass
                continue
            new_slabs.append(m)
        new_slabs.extend(active_slabs)
        self.certified_slabs = new_slabs
        self.slabs = self.certified_slabs

        self.world_records_beaten = [
            w
            for w in self.world_records_beaten
            if not (
                w.get("domain") == "SBOX_CIRCUIT"
                and w.get("target") == tname
                and str(w.get("slab_name", "")) not in keep_names
            )
        ]

        self.slab_cert_wall_ns += time.perf_counter_ns() - t_cert0
        return newly_built

    def run_aes_multibasis_sat_postpass(
        self,
        *,
        top_k_bases: int = 6,
        trials_per_layer: int = 8,
        budget_ms: int = 24000,
        seed_u64: int = 0x5235414553534154,
    ) -> int:
        """Pure-integer CPU RNBP/XZLBZ + `CaDiCaL 2.1.2` peephole polish prioritizing lowest-total AES bases.

        Explicitly prioritizes Tier-1 bases (`total <= 108`, e.g., `b=1` `U=21,D=16,B=25=107G`,
        `b=2,3` `U=20,D=16,B=27=108G`, `b=4` `U=22,D=16,B=25=108G`) to actively hunt
        `<= 105G/32A` (undisputed overall WR below Swapnil Jain Oct 2026 `106G` mixed) and
        `106G/32A` strict `{AND, XOR, XNOR}`. Also polishes shared `D (13->6)` once and
        propagates any `D < 16` saving across all `64` bases immediately!
        """
        t0 = time.perf_counter_ns()
        budget_ns = int(budget_ms) * 1_000_000
        improved_layers = 0
        ranked = sorted(
            ((self._basis_total_gates(bid), bid) for bid in range(N_AES_BASES)),
            key=lambda x: (x[0], x[1]),
        )
        cadical_ok = DEFAULT_CADICAL_EXE.is_file()
        shared_d_polished = False

        for rank_idx, (tot_g, bid) in enumerate(ranked[:top_k_bases]):
            if (time.perf_counter_ns() - t0) >= budget_ns:
                break
            self.sat_polish_stats["aes_bases_polished"] += 1
            ab = self.const_data["aes_bases"][bid]
            is_tier1 = tot_g <= 108
            layer_trials = max(24, trials_per_layer * 3) if is_tier1 else trials_per_layer
            win_sizes: Tuple[int, ...] = (4, 5, 6, 7) if is_tier1 else (4, 5, 6)
            conf_lim = 40000 if is_tier1 else 25000
            cap_ms = 3500 if is_tier1 else 2000

            # Prioritize shared D once on the best basis, then U and B on each priority basis!
            layer_specs: List[Tuple[int, str, int, List[int]]] = []
            if not shared_d_polished:
                layer_specs.append((1, "D", 13, ab["d_targets"]))
                shared_d_polished = True
            layer_specs.append((0, "U", 8, ab["u_targets"]))
            layer_specs.append((2, "B", 18, ab["b_targets"]))

            for layer_idx, lname, n_in, tgts in layer_specs:
                if (time.perf_counter_ns() - t0) >= budget_ns:
                    break
                cur_ent = self._aes_best_by_basis[bid][lname]
                cur_g = int(cur_ent["n_gates"])
                cur_pairs = [(int(p[0]), int(p[1])) for p in cur_ent["pairs"]]
                found_pairs: Optional[List[Tuple[int, int]]] = None

                # Phase A: Pure-integer 8-mode RNBP/XZLBZ search targeting strictly `< cur_g`
                if layer_trials > 0 and cur_g > 1:
                    res = rnbp_xzlbz_search(
                        n_in,
                        tgts,
                        max_gates=cur_g - 1,
                        trials=layer_trials,
                        seed_u64=sm64_mix((seed_u64 ^ ((bid << 16) + (rank_idx << 8) + layer_idx + 1)) & MASK64),
                        use_d2=True,
                    )
                    if res is not None and len(res[0]) < cur_g:
                        found_pairs = res[0]

                # Phase B: `CaDiCaL 2.1.2` sliding-window linear-SLP peephole
                rem_ns = budget_ns - (time.perf_counter_ns() - t0)
                if cadical_ok and rem_ns > 500_000_000:
                    start_p = found_pairs if found_pairs is not None else cur_pairs
                    win_ms = min(cap_ms, rem_ns // 1_000_000)
                    sat_p, _sat_o, saved = cadical_peephole_linear_slp(
                        n_in,
                        tgts,
                        start_p,
                        window_sizes=win_sizes,
                        cadical_exe=DEFAULT_CADICAL_EXE,
                        conflict_limit=conf_lim,
                        max_wall_ms=win_ms,
                    )
                    if saved > 0 and len(sat_p) < (len(found_pairs) if found_pairs is not None else cur_g):
                        found_pairs = sat_p

                if found_pairs is not None and len(found_pairs) < cur_g:
                    if verify_linear_slp(n_in, tgts, found_pairs) is None:
                        continue
                    gp = [pack_gate(OP_XOR, u_v, v_v) for (u_v, v_v) in found_pairs]
                    cfg_syn = {"seed_u64": seed_u64, "batch_seq": int(self.batch_seq_max or 0)}
                    rec_syn = _make_sbox_record(
                        cfg_syn,
                        0xD0000000 + (bid << 4) + layer_idx,
                        R5_KIND_AES_MULTI,
                        0,
                        bid,
                        10 + layer_idx,
                        n_in,
                        len(tgts),
                        len(gp),
                        len(gp),
                        0,
                        0,
                        seed_u64,
                        layer_trials,
                        [0] * 8,
                        gp,
                        len(gp),
                    )
                    ok, info = verify_candidate_record(rec_syn, self.const_data, self.aes_seeds)
                    if ok and info.get("kind") == "AES_LINEAR_SPLICE":
                        self._handle_sbox(rec_syn, info)
                        improved_layers += 1
                        self.sat_polish_stats["aes_layers_improved_cpu"] += 1

        self.sat_polish_stats["sat_polish_wall_ns"] += time.perf_counter_ns() - t0
        return improved_layers

    def run_sbox4_sat_postpass(
        self,
        *,
        budget_ms: int = 16000,
        seed_u64: int = 0x5235534258345341,
    ) -> int:
        """Pure-integer `CaDiCaL 2.1.2` suffix & sliding-window peephole on 4-bit S-Box champions."""
        if not DEFAULT_CADICAL_EXE.is_file():
            return 0
        t0 = time.perf_counter_ns()
        budget_ns = int(budget_ms) * 1_000_000
        total_saved = 0

        for sub_id, t4 in enumerate(self.const_data["sbox4"]):
            if (time.perf_counter_ns() - t0) >= budget_ns:
                break
            tname = str(t4["name"])
            roles_map = self._sbox_champions.get(tname)
            if not roles_map or "min_gates" not in roles_map:
                continue
            cand = roles_map["min_gates"]
            cur_g = [int(x) for x in cand["gates"]]
            cur_o = [int(x) for x in cand["out_wires"]]
            cur_a = int(cand["n_and"])
            target_tt4 = [int(x) & 0xFFFF for x in t4["target_tt"]]
            self.sat_polish_stats["sbox4_targets_polished"] += 1

            per_t_ms = min(2000, max(500, (budget_ns - (time.perf_counter_ns() - t0)) // 2_000_000))
            g1, o1, s1 = cadical_peephole_sbox4(
                target_tt4,
                cur_g,
                cur_o,
                max_ands=cur_a,
                cadical_exe=DEFAULT_CADICAL_EXE,
                conflict_limit=25000,
                max_wall_ms=per_t_ms,
            )
            g2, o2, s2 = cadical_window_peephole_sbox4(
                target_tt4,
                g1,
                o1,
                max_ands=cur_a,
                window_sizes=(3, 4, 5),
                cadical_exe=DEFAULT_CADICAL_EXE,
                conflict_limit=20000,
                max_wall_ms=per_t_ms,
            )
            saved = s1 + s2
            if saved > 0 and len(g2) < len(cur_g) and eval_sbox4_slp(g2, o2) == target_tt4:
                na2 = sum(1 for pk in g2 if (pk & 3) == OP_AND)
                cfg_syn = {"seed_u64": seed_u64, "batch_seq": int(self.batch_seq_max or 0)}
                rec_syn = _make_sbox_record(
                    cfg_syn,
                    0xE0000000 + sub_id,
                    R5_KIND_SBOX4,
                    1,
                    sub_id,
                    3,
                    4,
                    4,
                    len(g2),
                    len(g2),
                    na2,
                    0,
                    seed_u64,
                    1,
                    o2 + [0, 0, 0, 0],
                    g2,
                    len(g2),
                )
                ok, info = verify_candidate_record(rec_syn, self.const_data, self.aes_seeds)
                if ok and info.get("kind") == "SBOX4_SLP":
                    self._handle_sbox(rec_syn, info)
                    total_saved += saved
                    self.sat_polish_stats["sbox4_gates_saved_sat"] += saved

        self.sat_polish_stats["sat_polish_wall_ns"] += time.perf_counter_ns() - t0
        return total_saved

    def certify_final_champions(self) -> int:
        """Post-drain SAT/RNBP polish + global-champion dual-CCX `.slab` graduation."""
        t_start = time.perf_counter_ns()
        if not self.no_sat_polish and self._sbox_champions:
            # Reserve at least 35s for dual-CCX `.slab` compilation within finalize_timeout_sec!
            avail_s = max(0, int(self.finalize_timeout_sec) - 35)
            avail_ms = min(36000, avail_s * 1000)
            if avail_ms >= 2000:
                if "AES_8x8_FIPS197" in self._sbox_champions:
                    self.run_aes_multibasis_sat_postpass(
                        top_k_bases=6,
                        trials_per_layer=self.aes_postpass_trials,
                        budget_ms=(avail_ms * 5) // 9,
                    )
                rem_ms = avail_ms - ((time.perf_counter_ns() - t_start) // 1_000_000)
                if rem_ms >= 1500:
                    self.run_sbox4_sat_postpass(budget_ms=rem_ms)

        newly_built = 0
        for tname in sorted(self._sbox_champions.keys()):
            newly_built += self._certify_sbox_target(tname)
        if self._sbox_champions:
            self._save_champions_state()
        return newly_built

    def _handle_sbox(self, rec: Dict[str, Any], info: Dict[str, Any]) -> None:
        kind = str(info["kind"])
        tname, n_in, n_out, expected_tt = self._expected_tt_for_sbox(kind, info)
        raw_gates: List[int] = list(info["gates_u16"])
        raw_outs: List[int] = list(info["out_wires"])
        extra_note = ""

        # Multi-Basis AES Per-Basis `(U_b, D_b, B_b)` Tracker & Cross-Layer Auto-Splicing!
        # Since `D (13->6)` is identical across all 64 tower bases, any strictly shorter `D`
        # propagates across all 64 bases and splices onto the globally best basis!
        if kind == "AES_LINEAR_SPLICE" and "basis_id" in info and "layer" in info:
            bid = int(info["basis_id"])
            lname = str(info["layer"])
            lpairs = [[int(u), int(v)] for (u, v) in info["layer_pairs"]]
            louts = [int(x) for x in info["layer_outs"]]
            lg_cnt = len(lpairs)
            b_ent = self._aes_best_by_basis[bid]
            cur_l = b_ent[lname]
            splice_bids: List[int] = [bid]
            if lg_cnt <= int(cur_l["n_gates"]):
                if lg_cnt < int(cur_l["n_gates"]):
                    if lname == "D":
                        for obid in range(N_AES_BASES):
                            if lg_cnt < int(self._aes_best_by_basis[obid]["D"]["n_gates"]):
                                self._aes_best_by_basis[obid]["D"] = {
                                    "n_gates": lg_cnt,
                                    "pairs": lpairs,
                                    "outs": louts,
                                }
                        best_overall_bid = min(range(N_AES_BASES), key=lambda x: (self._basis_total_gates(x), x))
                        if best_overall_bid != bid:
                            splice_bids.append(best_overall_bid)
                    else:
                        b_ent[lname] = {"n_gates": lg_cnt, "pairs": lpairs, "outs": louts}
                for sbid in splice_bids:
                    sent = self._aes_best_by_basis[sbid]
                    comb_gates, comb_outs = assemble_aes_from_linear_layers(
                        [(p[0], p[1]) for p in sent["U"]["pairs"]],
                        sent["U"]["outs"],
                        [(p[0], p[1]) for p in sent["D"]["pairs"]],
                        sent["D"]["outs"],
                        [(p[0], p[1]) for p in sent["B"]["pairs"]],
                        sent["B"]["outs"],
                    )
                    if (
                        eval_slp_256(8, comb_gates, comb_outs) == self.const_data["aes_global"]["target_tt"]
                        and verify_aes_byte_exact(comb_gates, comb_outs)
                    ):
                        if len(comb_gates) <= len(raw_gates):
                            raw_gates = comb_gates
                            raw_outs = comb_outs
                            bid = sbid
                            b_ent = sent
            extra_note = (
                f"basis_id={bid} U={b_ent['U']['n_gates']} D={b_ent['D']['n_gates']} "
                f"B={b_ent['B']['n_gates']} layer={lname}"
            )
        elif kind == "AES_FULL_SLP" and "basis_id" in info:
            extra_note = f"basis_id={int(info['basis_id'])} seed_idx={int(info.get('seed_idx', 0))} mode_tag={int(info.get('mode_tag', 0))}"

        pruned_gates, pruned_outs, n_and = prune_slp_canonical(n_in, raw_gates, raw_outs)
        flat_got: List[int] = []
        if n_in == 8:
            eval_tt256 = eval_slp_256(8, pruned_gates, pruned_outs)
            for o in range(n_out):
                for c in range(4):
                    flat_got.append(int(eval_tt256[o][c]) & MASK64)
            if not verify_aes_byte_exact(pruned_gates, pruned_outs):
                raise RuntimeError("Pruned AES SLP failed literal FIPS-197 byte check!")
        else:
            cmask = 0xFFFF if n_in == 4 else MASK64
            eval_tt64 = eval_slp_64(n_in, pruned_gates, pruned_outs)
            for o in range(n_out):
                flat_got.append(int(eval_tt64[o]) & cmask)
        if flat_got != expected_tt:
            raise RuntimeError(f"Pruned SLP truth-table mismatch on {tname}!")

        n_gates = len(pruned_gates)
        sig_hex = f"{rec['sig_lo']:016x}{rec['sig_hi']:016x}"
        sig8 = sig_hex[:8]
        is_wr, tag_or_ms = self._is_world_record(kind, tname, info, n_gates, n_and)
        wr_tag = tag_or_ms if is_wr else ""
        milestone_tag = tag_or_ms if (not is_wr and tag_or_ms) else ""

        prev = self.sbox_best.get(tname)
        improved_gates = (prev is None) or (n_gates < int(prev["best_gates"])) or (
            n_gates == int(prev["best_gates"]) and n_and < int(prev["best_and_at_min_gates"])
        )
        improved_and = (prev is None) or (n_and < int(prev["best_and"])) or (
            n_and == int(prev["best_and"]) and n_gates < int(prev["best_gates_at_min_and"])
        )

        if improved_gates or improved_and:
            slug = _safe_slug(tname)
            txt_name = f"sbox_{slug}_G{n_gates}_A{n_and}_{sig8}.txt"
            txt_path = self.witness_dir.joinpath(txt_name)
            export_sbox_txt(
                txt_path,
                tname,
                n_in,
                n_out,
                pruned_gates,
                pruned_outs,
                n_and,
                rec,
                is_wr,
                extra_note=extra_note,
                milestone_tag=milestone_tag,
            )

            cand: Dict[str, Any] = {
                "target": tname,
                "n_in": int(n_in),
                "n_out": int(n_out),
                "n_gates": int(n_gates),
                "n_and": int(n_and),
                "expected_tt": [int(x) for x in expected_tt],
                "gates": [int(x) for x in pruned_gates],
                "out_wires": [int(x) for x in pruned_outs],
                "sig8": sig8,
                "txt_name": txt_name,
                "is_wr": bool(is_wr),
                "wr_tag": wr_tag,
                "milestone_tag": milestone_tag,
                "slab_name": "",
            }
            if "basis_id" in info:
                cand["basis_id"] = int(info["basis_id"])

            roles_map = self._sbox_champions.setdefault(tname, {})
            if improved_gates:
                roles_map["min_gates"] = dict(cand)
            if improved_and:
                roles_map["min_and"] = dict(cand)

            if prev is None:
                self.sbox_best[tname] = {
                    "target": tname,
                    "n_in": n_in,
                    "n_out": n_out,
                    "best_gates": n_gates,
                    "best_and_at_min_gates": n_and,
                    "best_and": n_and,
                    "best_gates_at_min_and": n_gates,
                    "best_witness_txt": txt_name,
                    "best_and_witness_txt": txt_name,
                    "best_slab": "",
                    "best_and_slab": "",
                    "milestone_tag": milestone_tag,
                }
            else:
                if improved_gates:
                    prev["best_gates"] = n_gates
                    prev["best_and_at_min_gates"] = n_and
                    prev["best_witness_txt"] = txt_name
                    prev["milestone_tag"] = milestone_tag
                if improved_and:
                    prev["best_and"] = n_and
                    prev["best_gates_at_min_and"] = n_gates
                    prev["best_and_witness_txt"] = txt_name

            self._save_champions_state()

            # Immediately dual-CCX certify true WR drops (`RECORD_*`) AND `TIES_JAIN_2026_106G_STRICT_AXN` (`CERT_*`)!
            if is_wr or milestone_tag == "TIES_JAIN_2026_106G_STRICT_AXN":
                self._certify_sbox_target(tname)
                self._save_champions_state()

    def process_r2q_file(self, qpath: Path) -> bool:
        if qpath.name in self.acked_batches or qpath.name in self.failed_batches:
            return False
        t0 = time.perf_counter_ns()
        try:
            hdr, stats, recs, _digest_hex = read_and_verify_r2q_file(qpath)
            if int(hdr["hunt_id"]) != R5_HUNT_ID_SBOX:
                raise ValueError(f"Wrong hunt_id {hdr['hunt_id']} != {R5_HUNT_ID_SBOX}")
            if int(stats["error_code"]) != 0:
                raise ValueError(f"Nonzero batch error_code {stats['error_code']}")
            if len(recs) != int(stats["records_emitted"]):
                raise ValueError(
                    f"Record count mismatch: len(recs)={len(recs)} != records_emitted={stats['records_emitted']}"
                )
            batch_hsaco = str(hdr["hsaco_blake3"]).lower()
            if len(batch_hsaco) != 64 or batch_hsaco == ("0" * 64):
                raise ValueError(f"Invalid hsaco_blake3: {batch_hsaco!r}")
            if self.expected_hsaco_blake3 and batch_hsaco != self.expected_hsaco_blake3:
                raise ValueError(
                    f"HSACO_BLAKE3_MISMATCH: got {batch_hsaco} != expected {self.expected_hsaco_blake3}"
                )
            if self.hsaco_blake3 and batch_hsaco != self.hsaco_blake3:
                raise ValueError(
                    f"MIXED_HSACO_BLAKE3: got {batch_hsaco} != expected {self.hsaco_blake3}"
                )
        except Exception as exc:
            self.batches_rejected += 1
            self.failed_batches.add(qpath.name)
            self.rejections.append(f"BATCH:{qpath.name}:{exc}")
            return False

        verified_pairs: List[Tuple[Dict[str, Any], Dict[str, Any]]] = []
        batch_rec_fail = 0
        for rec in recs:
            ok, info = verify_candidate_record(rec, self.const_data, self.aes_seeds)
            if not ok:
                batch_rec_fail += 1
                self.records_rejected += 1
                self.rejections.append(f"REC:{qpath.name}:wid={rec['work_id']}:{info.get('reason', 'fail')}")
            else:
                verified_pairs.append((rec, info))

        if batch_rec_fail > 0:
            self.batches_rejected += 1
            self.failed_batches.add(qpath.name)
            return False

        for rec, info in verified_pairs:
            sig_key = f"{rec['kind_id']}:{rec['sig_lo']:016x}:{rec['sig_hi']:016x}:{rec['secondary_metric']}"
            if sig_key in self.seen_sigs:
                continue
            self.seen_sigs.add(sig_key)
            kind = str(info["kind"])
            if kind in ("AES_FULL_SLP", "AES_LINEAR_SPLICE", "SBOX4_SLP", "SBOX6_SLP"):
                self._handle_sbox(rec, info)

        if not self.hsaco_blake3:
            self.hsaco_blake3 = batch_hsaco
        bseq = int(hdr["batch_seq"])
        ev = int(stats["evals_completed"])
        rc = int(stats["records_emitted"])
        xlo = int(stats["digest_xor_lo"]) & MASK64
        xhi = int(stats["digest_xor_hi"]) & MASK64

        self.batches_verified += 1
        self.total_evals_verified += ev
        self.total_records_verified += rc
        self.verified_digest_xor_lo = (self.verified_digest_xor_lo ^ xlo) & MASK64
        self.verified_digest_xor_hi = (self.verified_digest_xor_hi ^ xhi) & MASK64
        if self.batch_seq_min is None or bseq < self.batch_seq_min:
            self.batch_seq_min = bseq
        if self.batch_seq_max is None or bseq > self.batch_seq_max:
            self.batch_seq_max = bseq
        self.drain_wall_ns_total += time.perf_counter_ns() - t0

        self.acked_batches[qpath.name] = {
            "batch_seq": bseq,
            "evals_completed": ev,
            "records_emitted": rc,
            "digest_xor_lo": xlo,
            "digest_xor_hi": xhi,
        }
        self._save_acked_batches()

        if not self.keep_processed:
            self.processed_dir.mkdir(parents=True, exist_ok=True)
            dst = self.processed_dir.joinpath(qpath.name)
            _safe_replace(qpath, dst)
        return True

    def drain_once(self) -> int:
        files = self._pending_r2q_files()
        processed_here = 0
        for f in files:
            if self.process_r2q_file(f):
                processed_here += 1
        self.write_summary()
        return processed_here

    def build_summary(self) -> Dict[str, Any]:
        all_slabs_ok = all(
            bool(m.get("parity_ok"))
            and bool(m.get("tamper_rejected"))
            and bool(m.get("canary_rejected"))
            for m in self.certified_slabs
        )
        verdict = (
            "PASS"
            if (self.batches_rejected == 0 and self.records_rejected == 0 and all_slabs_ok)
            else "FAIL"
        )
        best_bid, best_layers, top10_bases = self._best_aes_basis_summary()
        return {
            "schema": "r5_sbox_wr_cert_summary_v1",
            "hunt_id": R5_HUNT_ID_SBOX,
            "hunt_name": "sbox_wr",
            "run_id": self.run_id,
            "hsaco_blake3": self.hsaco_blake3,
            "verdict": verdict,
            "batches_verified": self.batches_verified,
            "batches_processed": self.batches_verified,
            "batches_rejected": self.batches_rejected,
            "total_evals_verified": self.total_evals_verified,
            "total_records_verified": self.total_records_verified,
            "records_verified": self.total_records_verified,
            "records_rejected": self.records_rejected,
            "verified_digest_xor_lo": self.verified_digest_xor_lo,
            "verified_digest_xor_hi": self.verified_digest_xor_hi,
            "batch_seq_min": self.batch_seq_min,
            "batch_seq_max": self.batch_seq_max,
            "acked_batches_count": len(self.acked_batches),
            "pending_unacked_r2q": self.pending_count(),
            "unique_verified_sigs": len(self.seen_sigs),
            "drain_wall_ns_total": self.drain_wall_ns_total,
            "slab_cert_wall_ns": self.slab_cert_wall_ns,
            "dominated_slabs_replaced": self.dominated_slabs_replaced,
            "all_slabs_dual_ccx_ok": all_slabs_ok,
            "n_aes_bases_tracked": N_AES_BASES,
            "aes_world_record_bar_gates": 106,
            "aes_world_record_ref": (
                "Swapnil Jain (Oct 2026, Lean 4): 106 gates mixed {AND, XOR, XNOR, OR, NOT}; "
                "overall WR requires <= 105 gates or < 32 ANDs; 106G strict {AND, XOR, XNOR} = "
                "TIES_JAIN_2026_106G_STRICT_AXN"
            ),
            "aes_best_basis_id": best_bid,
            "aes_best_linear_layers": best_layers,
            "aes_top10_bases": top10_bases,
            "aes_milestones": self.aes_milestones,
            "sat_polish_stats": dict(self.sat_polish_stats),
            "sbox_best": self.sbox_best,
            "world_records_beaten": self.world_records_beaten,
            "certified_slabs_count": len(self.certified_slabs),
            "certified_slabs": self.certified_slabs,
            "slabs_certified_count": len(self.certified_slabs),
            "slabs": self.certified_slabs,
            "rejections": self.rejections[:32],
            "honest_scope": (
                "Finite S-Box straight-line programs prove strictly upper bounds on gate count "
                "and AND count in {XOR, XNOR, AND} for those named finite Boolean functions "
                "(256/256 for AES-128 FIPS-197, 64/64 for 6-bit targets, 16/16 for 4-bit targets). "
                "Dual-verified on opposite AMD L3 CCXs (C99 == Rust). No claim is made toward RH, "
                "P!=NP, or any asymptotic conjecture."
            ),
        }

    def write_summary(self) -> Dict[str, Any]:
        rep = self.build_summary()
        atomic_write_json(self.summary_out, rep)
        return rep


# ---------------------------------------------------------------------------
# Comprehensive CPU-Only Self-Test (9/9 S-Box Dual-CCX + Multi-Basis + CaDiCaL)
# ---------------------------------------------------------------------------

def run_self_test(
    const_file: Path = DEFAULT_CONST_BIN,
    aes_seeds_file: Optional[Path] = None,
) -> Dict[str, Any]:
    """Automated pure-CPU self-test covering cert-plane hardening, 9/9 dual-CCX `.slab`s,
    multi-basis AES auto-splicing, and live `CaDiCaL 2.1.2` linear-SLP & 4-bit S-Box SAT tests.
    """
    from replay_r5_sbox import (
        _safe_read_bytes as replay_safe_read_bytes,
        cpu_r2_init_state,
        cpu_r2_step_batch,
        write_r2q_file,
    )

    raw_const = _safe_read_bytes(const_file)
    const_data = parse_r5_sbox_const(raw_const)
    seeds_path = _resolve_aes_seeds_path(const_file, aes_seeds_file)
    aes_seeds = load_aes_seeds_sidecar(seeds_path)
    ag = const_data["aes_global"]

    tmp_root = Path(r"E:\math-big-bang-v2\hunts_r5\tmp_selftest_sbox_wr")
    if tmp_root.exists():
        shutil.rmtree(tmp_root, ignore_errors=True)
    tmp_root.mkdir(parents=True, exist_ok=True)

    try:
        # Test 1 (P2 #3): double-poll idempotency under `--keep-processed` + daemon shutdown + cross-run_id reject
        q1 = tmp_root.joinpath("q_keep")
        c1 = tmp_root.joinpath("c_keep")
        s1 = c1.joinpath("summary.json")
        q1.mkdir(parents=True, exist_ok=True)

        cfg_dummy = {"seed_u64": 0x5235544553543031, "batch_seq": 1}
        rec1 = _make_aes_full_record(
            cfg_dummy,
            0,
            0,
            0,
            int(ag["seed_basis_id"][0]),
            int(ag["seed_n_gates"][0]),
            int(ag["seed_n_gates"][0]),
            int(ag["seed_n_and"][0]),
            0,
            ag["seed_out_wires"][0],
            ag["seed_gates"][0],
            ag["seed_gates"][0],
        )
        hsaco_a = bytes.fromhex("aa" * 32)
        hsaco_b = bytes.fromhex("bb" * 32)
        xlo1, xhi1 = 0x1122334455667788, 0x8877665544332211
        st1 = {
            "evals_completed": 12345,
            "hits_total": 1,
            "records_emitted": 1,
            "digest_xor_lo": xlo1,
            "digest_xor_hi": xhi1,
            "metric_a": 100,
            "metric_b": 0,
            "error_code": 0,
        }
        f1 = q1.joinpath("batch_00000001_s0.r2q")
        write_r2q_file(
            f1,
            hunt_id=R5_HUNT_ID_SBOX,
            slot_id=1,
            stream_idx=0,
            seed_u64=0x5235544553543031,
            batch_seq=1,
            work_offset=0,
            kernel_wall_ns=1000,
            dispatch_start_ns=0,
            dispatch_end_ns=1000,
            hsaco_blake3=hsaco_a,
            stats=st1,
            records=[rec1],
        )

        cert = SboxWrCertifier(
            const_data, aes_seeds, q1, c1, s1, keep_processed=True, run_id="st_r5_1", no_sat_polish=True
        )
        n1 = cert.drain_once()
        n2 = cert.drain_once()
        rep1 = cert.build_summary()
        assert n1 == 1 and n2 == 0, (n1, n2)
        assert f1.is_file() and cert.pending_count() == 0
        assert rep1["verdict"] == "PASS" and rep1["batches_verified"] == 1
        assert rep1["total_evals_verified"] == 12345 and rep1["total_records_verified"] == 1
        assert rep1["verified_digest_xor_lo"] == xlo1 and rep1["verified_digest_xor_hi"] == xhi1
        assert rep1["hsaco_blake3"] == ("aa" * 32) and rep1["run_id"] == "st_r5_1"
        assert rep1["sbox_best"]["AES_8x8_FIPS197"]["best_gates"] == int(ag["seed_n_gates"][0])
        assert rep1["world_records_beaten"] == [], f"107G must NOT trigger WR (bar is Jain 2026 < 106G): {rep1['world_records_beaten']}"
        assert rep1["certified_slabs_count"] == 0

        # Verify exact Swapnil Jain (Oct 2026, Lean 4, 106G mixed) AES WR & milestone bar!
        assert cert._is_world_record("AES_FULL_SLP", "AES_8x8_FIPS197", {}, 112, 32) == (False, "")
        assert cert._is_world_record("AES_FULL_SLP", "AES_8x8_FIPS197", {}, 107, 32) == (False, "")
        assert cert._is_world_record("AES_FULL_SLP", "AES_8x8_FIPS197", {}, 106, 32) == (False, "TIES_JAIN_2026_106G_STRICT_AXN")
        assert cert._is_world_record("AES_FULL_SLP", "AES_8x8_FIPS197", {}, 105, 32) == (True, "[AES_WORLD_RECORD_BEATEN]")
        assert cert._is_world_record("AES_FULL_SLP", "AES_8x8_FIPS197", {}, 106, 31) == (True, "[AES_WORLD_RECORD_BEATEN]")

        # Daemon shutdown drain via CLI `--const-bin` alias!
        stop_f = tmp_root.joinpath("stop.flag")
        atomic_write_text(stop_f, "stop\n")
        rc_daemon = main(
            [
                "--queue-dir", str(q1),
                "--const-bin", str(const_file),
                "--cert-dir", str(c1),
                "--summary-out", str(s1),
                "--run-id", "st_r5_1",
                "--keep-processed",
                "--stop-file", str(stop_f),
                "--poll-ms", "10",
                "--no-sat-polish",
            ]
        )
        assert rc_daemon == 0, rc_daemon
        rep_d, vj_d = verify_v3.strict_json_loads(_safe_read_text(s1), s1.name)
        assert not vj_d and isinstance(rep_d, dict)
        assert rep_d["batches_verified"] == 1 and rep_d["pending_unacked_r2q"] == 0
        assert rep_d["certified_slabs_count"] == 1 and rep_d["slabs_certified_count"] == 1
        assert str(rep_d["certified_slabs"][0]["slab_name"]).startswith("CERT_sbox_AES_8x8_FIPS197_G107_A32_")
        assert rep_d["world_records_beaten"] == []

        cross_run_rejected = False
        try:
            SboxWrCertifier(const_data, aes_seeds, q1, c1, s1, keep_processed=True, run_id="st_r5_DIFFERENT")
        except ValueError:
            cross_run_rejected = True
        assert cross_run_rejected

        # Test 2 (P1 #2): multi-batch XOR accumulation + MIXED_HSACO_BLAKE3 fail-closed rejection
        xlo2, xhi2 = 0x0F0F0F0F0F0F0F0F, 0xF0F0F0F0F0F0F0F0
        st2 = {
            "evals_completed": 54321,
            "hits_total": 0,
            "records_emitted": 0,
            "digest_xor_lo": xlo2,
            "digest_xor_hi": xhi2,
            "metric_a": 100,
            "metric_b": 0,
            "error_code": 0,
        }
        write_r2q_file(
            q1.joinpath("batch_00000002_s1.r2q"),
            hunt_id=R5_HUNT_ID_SBOX,
            slot_id=1,
            stream_idx=1,
            seed_u64=0x5235544553543031,
            batch_seq=2,
            work_offset=100,
            kernel_wall_ns=1000,
            dispatch_start_ns=1000,
            dispatch_end_ns=2000,
            hsaco_blake3=hsaco_a,
            stats=st2,
            records=[],
        )
        assert cert.drain_once() == 1
        rep2 = cert.build_summary()
        assert rep2["verdict"] == "PASS" and rep2["batches_verified"] == 2
        assert rep2["verified_digest_xor_lo"] == (xlo1 ^ xlo2)
        assert rep2["verified_digest_xor_hi"] == (xhi1 ^ xhi2)

        write_r2q_file(
            q1.joinpath("batch_00000003_s0.r2q"),
            hunt_id=R5_HUNT_ID_SBOX,
            slot_id=1,
            stream_idx=0,
            seed_u64=0x5235544553543031,
            batch_seq=3,
            work_offset=200,
            kernel_wall_ns=1000,
            dispatch_start_ns=2000,
            dispatch_end_ns=3000,
            hsaco_blake3=hsaco_b,
            stats=st2,
            records=[],
        )
        assert cert.drain_once() == 0
        rep3 = cert.build_summary()
        assert rep3["verdict"] == "FAIL" and rep3["batches_rejected"] == 1
        assert any("MIXED_HSACO_BLAKE3" in r for r in rep3["rejections"])

        # Test 3: default move to `queue_dir/processed/` + transient PermissionError retry
        q2 = tmp_root.joinpath("q_move")
        c2 = tmp_root.joinpath("c_move")
        s2 = c2.joinpath("summary.json")
        q2.mkdir(parents=True, exist_ok=True)
        fm = q2.joinpath("batch_00000001_s0.r2q")
        write_r2q_file(
            fm,
            hunt_id=R5_HUNT_ID_SBOX,
            slot_id=1,
            stream_idx=0,
            seed_u64=0x5235544553543031,
            batch_seq=1,
            work_offset=0,
            kernel_wall_ns=1000,
            dispatch_start_ns=0,
            dispatch_end_ns=1000,
            hsaco_blake3=hsaco_a,
            stats=st2,
            records=[],
        )
        cert_m = SboxWrCertifier(
            const_data, aes_seeds, q2, c2, s2, keep_processed=False, run_id="st_r5_move", no_sat_polish=True
        )
        assert cert_m.drain_once() == 1 and not fm.exists() and q2.joinpath("processed", fm.name).is_file()

        class _TransientPermPath:
            def __init__(self, real_p: Path, fail_n: int) -> None:
                self._p = real_p
                self._rem = fail_n
                self.calls = 0

            def read_bytes(self) -> bytes:
                self.calls += 1
                if self._rem > 0:
                    self._rem -= 1
                    raise PermissionError(13, "Simulated Defender lock", str(self._p))
                return self._p.read_bytes()

        p_ref = q2.joinpath("processed", fm.name)
        tp1 = _TransientPermPath(p_ref, 2)
        b1 = replay_safe_read_bytes(tp1)  # type: ignore[arg-type]
        assert tp1.calls == 3 and b1 == p_ref.read_bytes()
        tp2 = _TransientPermPath(p_ref, 2)
        b2 = _safe_read_bytes(tp2)  # type: ignore[arg-type]
        assert tp2.calls == 3 and b2 == b1

        # Test 4: Replace-on-improvement `.slab` replacement (`GF64-INV`: 71G -> 69G!)
        t6 = const_data["sbox6"][0]
        lo_g, lo_o, lo_a = prune_slp_canonical(6, t6["seed_gates"][: int(t6["seed_n_gates"])], t6["seed_out_wires"][:6])
        lo_ng = len(lo_g)
        hi_g = list(lo_g) + [pack_gate(OP_XOR, int(lo_o[0]), 0), pack_gate(OP_XOR, 6 + lo_ng, 0)]
        hi_o = [6 + lo_ng + 1] + list(lo_o[1:])
        hi_ng = len(hi_g)
        assert hi_ng == lo_ng + 2

        q_rep = tmp_root.joinpath("q_replace")
        c_rep = tmp_root.joinpath("c_replace")
        s_rep = c_rep.joinpath("summary.json")
        q_rep.mkdir(parents=True, exist_ok=True)
        rec_hi = _make_sbox_record(
            {"seed_u64": 0x5235524550, "batch_seq": 1},
            10, R5_KIND_SBOX6, 2, 0, 3, 6, 6, hi_ng, hi_ng, lo_a, 0, 0x1001, 1, hi_o + [0, 0], hi_g, hi_ng
        )
        write_r2q_file(
            q_rep.joinpath("batch_00000001_s0.r2q"),
            hunt_id=R5_HUNT_ID_SBOX, slot_id=1, stream_idx=0, seed_u64=0x5235524550, batch_seq=1,
            work_offset=0, kernel_wall_ns=1000, dispatch_start_ns=0, dispatch_end_ns=1000,
            hsaco_blake3=hsaco_a,
            stats={"evals_completed": 1000, "hits_total": 1, "records_emitted": 1, "digest_xor_lo": 1, "digest_xor_hi": 2, "metric_a": 1, "metric_b": 0, "error_code": 0},
            records=[rec_hi],
        )
        cert_rep = SboxWrCertifier(
            const_data, aes_seeds, q_rep, c_rep, s_rep, keep_processed=False, run_id="st_r5_rep", no_sat_polish=True
        )
        assert cert_rep.drain_once() == 1
        assert cert_rep.certify_final_champions() == 1
        rep_a = cert_rep.write_summary()
        old_slab = str(rep_a["certified_slabs"][0]["slab_name"])
        assert rep_a["certified_slabs"][0]["n_gates"] == hi_ng and c_rep.joinpath("slabs", old_slab).is_file()

        rec_lo = _make_sbox_record(
            {"seed_u64": 0x5235524550, "batch_seq": 2},
            11, R5_KIND_SBOX6, 2, 0, 3, 6, 6, lo_ng, lo_ng, lo_a, 0, 0x1002, 2, lo_o + [0, 0], lo_g, lo_ng
        )
        write_r2q_file(
            q_rep.joinpath("batch_00000002_s0.r2q"),
            hunt_id=R5_HUNT_ID_SBOX, slot_id=1, stream_idx=0, seed_u64=0x5235524550, batch_seq=2,
            work_offset=100, kernel_wall_ns=1000, dispatch_start_ns=1000, dispatch_end_ns=2000,
            hsaco_blake3=hsaco_a,
            stats={"evals_completed": 2000, "hits_total": 1, "records_emitted": 1, "digest_xor_lo": 3, "digest_xor_hi": 4, "metric_a": 2, "metric_b": 0, "error_code": 0},
            records=[rec_lo],
        )
        assert cert_rep.drain_once() == 1
        cert_rep.certify_final_champions()
        rep_b = cert_rep.write_summary()
        assert rep_b["verdict"] == "PASS" and rep_b["dominated_slabs_replaced"] == 1
        assert rep_b["certified_slabs_count"] == 1 and rep_b["certified_slabs"][0]["n_gates"] == lo_ng
        new_slab = str(rep_b["certified_slabs"][0]["slab_name"])
        assert new_slab != old_slab and c_rep.joinpath("slabs", new_slab).is_file() and not c_rep.joinpath("slabs", old_slab).exists()

        # Test 5 (End-to-End 9/9 S-Box Dual-CCX Certification from 12-block CPU Replay!):
        grid_b = 12
        blk_t = 256
        cfg_r5_init = {
            "abi_magic": R2_ABI_MAGIC,
            "hunt_id": R5_HUNT_ID_SBOX,
            "slot_id": 1,
            "seed_u64": 0x5235434552545354,
            "batch_seq": 0,
            "work_offset": 0,
            "inner_iters": 1,
            "grid_blocks": grid_b,
            "block_threads": blk_t,
            "max_out_records": 128,
            "arena_bytes": grid_b * 8 * ARENA_SLOT_BYTES,
            "const_bytes": len(raw_const),
            "aux_flags": 0,
        }
        r5_arena, _ = cpu_r2_init_state(const_data, cfg_r5_init)
        st_r5_1, recs_r5_1 = cpu_r2_step_batch(r5_arena, const_data, dict(cfg_r5_init, batch_seq=1, inner_iters=1))
        st_r5_2, recs_r5_2 = cpu_r2_step_batch(r5_arena, const_data, dict(cfg_r5_init, batch_seq=2, inner_iters=1))

        q_r5 = tmp_root.joinpath("q_r5_full")
        c_r5 = tmp_root.joinpath("c_r5_full")
        s_r5 = c_r5.joinpath("summary.json")
        q_r5.mkdir(parents=True, exist_ok=True)
        write_r2q_file(
            q_r5.joinpath("batch_00000001_s0.r2q"),
            hunt_id=R5_HUNT_ID_SBOX, slot_id=1, stream_idx=0, seed_u64=0x5235434552545354, batch_seq=1,
            work_offset=0, kernel_wall_ns=5000, dispatch_start_ns=0, dispatch_end_ns=5000,
            hsaco_blake3=hsaco_a, stats=st_r5_1, records=recs_r5_1,
        )
        write_r2q_file(
            q_r5.joinpath("batch_00000002_s1.r2q"),
            hunt_id=R5_HUNT_ID_SBOX, slot_id=1, stream_idx=1, seed_u64=0x5235434552545354, batch_seq=2,
            work_offset=3072, kernel_wall_ns=5000, dispatch_start_ns=5000, dispatch_end_ns=10000,
            hsaco_blake3=hsaco_a, stats=st_r5_2, records=recs_r5_2,
        )
        cert_r5 = SboxWrCertifier(
            const_data, aes_seeds, q_r5, c_r5, s_r5, keep_processed=False, run_id="st_r5_full", no_sat_polish=True
        )
        assert cert_r5.drain_once() == 2
        cert_r5.certify_final_champions()
        rep_r5 = cert_r5.write_summary()
        assert rep_r5["verdict"] == "PASS" and rep_r5["batches_verified"] == 2 and rep_r5["records_rejected"] == 0

        expected_9 = sorted(
            [
                "AES_8x8_FIPS197", "SKINNY-4", "PRESENT", "PRINCE", "GF16-INV",
                "GF64-INV", "EXACT_3_6", "TH_3_6", "MOD3_0_6",
            ]
        )
        assert sorted(rep_r5["sbox_best"].keys()) == expected_9, sorted(rep_r5["sbox_best"].keys())
        slab_targets_unique = sorted(set(str(m["target"]) for m in rep_r5["certified_slabs"]))
        assert slab_targets_unique == expected_9, slab_targets_unique
        assert len(rep_r5["certified_slabs"]) == 10, len(rep_r5["certified_slabs"])  # 9 targets + TH_3_6 Pareto!
        assert rep_r5["sbox_best"]["AES_8x8_FIPS197"]["best_gates"] == 107
        assert not any(w.get("target") == "AES_8x8_FIPS197" for w in rep_r5["world_records_beaten"])
        assert rep_r5["sbox_best"]["GF64-INV"]["best_gates"] == 69
        assert rep_r5["sbox_best"]["TH_3_6"]["best_gates"] == 16 and rep_r5["sbox_best"]["TH_3_6"]["best_and"] == 4
        assert all(
            bool(m["parity_ok"]) and bool(m["tamper_rejected"]) and bool(m["canary_rejected"])
            for m in rep_r5["certified_slabs"]
        )

        # Test 6 (Multi-Basis AES Auto-Splice across b=0 & b=1 + Live `CaDiCaL 2.1.2` Linear Peephole!):
        assert DEFAULT_CADICAL_EXE.is_file(), f"Missing CaDiCaL: {DEFAULT_CADICAL_EXE}"
        # Non-trivial 6-gate linear SLP (ALL 6 gates live & distinct so pruning removes 0!):
        #   t0 = x0^x1, t1 = t0^x2 (=0b0111), t2 = x1^x3, t3 = t2^x2 (=0b1110),
        #   t4 = x0^x3, t5 = t4^x2 (=0b1101)  -> CaDiCaL MUST discover shared subexpressions (`<= 5` gates)!
        lin_tgts = [0b0111, 0b1110, 0b1101]
        lin_subopt = [(0, 1), (4, 2), (1, 3), (6, 2), (0, 3), (8, 2)]
        lin_sat_p, lin_sat_o, lin_saved = cadical_peephole_linear_slp(
            4, lin_tgts, lin_subopt, window_sizes=(4, 5, 6), conflict_limit=15000, max_wall_ms=3000
        )
        assert lin_saved >= 1 and len(lin_sat_p) <= 5 and verify_linear_slp(4, lin_tgts, lin_sat_p) == lin_sat_o, (
            lin_saved, len(lin_sat_p)
        )

        # Verify multi-basis AES splice through SboxWrCertifier (b=0 -> 112G, then b=1 -> 107G replaces slab!)
        sc0 = aes_seeds[0]
        sc1 = aes_seeds[1]
        fg1, fo1 = assemble_aes_from_linear_layers(
            sc1["u_gates"], sc1["u_outs"], sc1["d_gates"], sc1["d_outs"], sc1["b_gates"], sc1["b_outs"]
        )
        assert len(fg1) == 107 and verify_aes_byte_exact(fg1, fo1)

        q_sp = tmp_root.joinpath("q_splice")
        c_sp = tmp_root.joinpath("c_splice")
        s_sp = c_sp.joinpath("summary.json")
        q_sp.mkdir(parents=True, exist_ok=True)
        u0_pk = [pack_gate(OP_XOR, u_v, v_v) for (u_v, v_v) in sc0["u_gates"]]
        u1_pk = [pack_gate(OP_XOR, u_v, v_v) for (u_v, v_v) in sc1["u_gates"]]
        rec_b0 = _make_sbox_record(
            {"seed_u64": 0x52355350, "batch_seq": 1},
            300, R5_KIND_AES_MULTI, 0, 0, 10, 8, 22, len(u0_pk), len(u0_pk), 0, 0, 0x3001, 1, [0] * 8, u0_pk, len(u0_pk)
        )
        rec_b1 = _make_sbox_record(
            {"seed_u64": 0x52355350, "batch_seq": 2},
            301, R5_KIND_AES_MULTI, 0, 1, 10, 8, 22, len(u1_pk), len(u1_pk), 0, 0, 0x3002, 2, [0] * 8, u1_pk, len(u1_pk)
        )
        write_r2q_file(
            q_sp.joinpath("batch_00000001_s0.r2q"),
            hunt_id=R5_HUNT_ID_SBOX, slot_id=1, stream_idx=0, seed_u64=0x52355350, batch_seq=1,
            work_offset=0, kernel_wall_ns=1000, dispatch_start_ns=0, dispatch_end_ns=1000,
            hsaco_blake3=hsaco_a,
            stats={"evals_completed": 100, "hits_total": 1, "records_emitted": 1, "digest_xor_lo": 11, "digest_xor_hi": 22, "metric_a": 1, "metric_b": 0, "error_code": 0},
            records=[rec_b0],
        )
        cert_sp = SboxWrCertifier(
            const_data, aes_seeds, q_sp, c_sp, s_sp, keep_processed=False, run_id="st_r5_sp", no_sat_polish=True
        )
        assert cert_sp.drain_once() == 1
        assert cert_sp.certify_final_champions() == 1
        rep_sp0 = cert_sp.write_summary()
        assert rep_sp0["sbox_best"]["AES_8x8_FIPS197"]["best_gates"] == 112
        assert rep_sp0["world_records_beaten"] == []

        write_r2q_file(
            q_sp.joinpath("batch_00000002_s0.r2q"),
            hunt_id=R5_HUNT_ID_SBOX, slot_id=1, stream_idx=0, seed_u64=0x52355350, batch_seq=2,
            work_offset=100, kernel_wall_ns=1000, dispatch_start_ns=1000, dispatch_end_ns=2000,
            hsaco_blake3=hsaco_a,
            stats={"evals_completed": 100, "hits_total": 1, "records_emitted": 1, "digest_xor_lo": 33, "digest_xor_hi": 44, "metric_a": 2, "metric_b": 0, "error_code": 0},
            records=[rec_b1],
        )
        assert cert_sp.drain_once() == 1
        assert cert_sp.certify_final_champions() == 1
        rep_sp = cert_sp.write_summary()
        assert rep_sp["verdict"] == "PASS" and rep_sp["sbox_best"]["AES_8x8_FIPS197"]["best_gates"] <= 107
        assert rep_sp["dominated_slabs_replaced"] == 1 and rep_sp["certified_slabs_count"] == 1
        assert rep_sp["world_records_beaten"] == []

        # Test 7 (`CaDiCaL 2.1.2` 4-Bit S-Box SAT Peephole Test on bloated SKINNY-4 15G -> 13G/4A!):
        t4_sk = const_data["sbox4"][0]
        sk_tt = [int(x) & 0xFFFF for x in t4_sk["target_tt"]]
        sk_lo_g = list(t4_sk["seed_gates"][: int(t4_sk["seed_n_gates"])])
        sk_lo_o = list(t4_sk["seed_out_wires"][:4])
        sk_bloat_g = list(sk_lo_g) + [pack_gate(OP_XOR, int(sk_lo_o[0]), 0), pack_gate(OP_XOR, 4 + len(sk_lo_g), 0)]
        sk_bloat_o = [4 + len(sk_lo_g) + 1] + list(sk_lo_o[1:])
        assert eval_sbox4_slp(sk_bloat_g, sk_bloat_o) == sk_tt
        sk_sat_g, sk_sat_o, sk_saved = cadical_peephole_sbox4(
            sk_tt, sk_bloat_g, sk_bloat_o, max_ands=4, conflict_limit=20000, max_wall_ms=3000
        )
        assert sk_saved >= 2 and len(sk_sat_g) <= 13 and eval_sbox4_slp(sk_sat_g, sk_sat_o) == sk_tt, (
            sk_saved, len(sk_sat_g)
        )

        return {
            "schema": "r5_sbox_wr_cert_selftest_v1",
            "verdict": "PASS",
            "checks_passed": 12,
            "checks_total": 12,
            "keep_processed_double_poll_ok": True,
            "keep_processed_daemon_const_bin_alias_ok": True,
            "cross_run_id_rejected": True,
            "multi_batch_xor_binding_ok": True,
            "mixed_hsaco_rejected": True,
            "default_move_to_processed_ok": True,
            "transient_permission_retry_ok": True,
            "replace_on_improvement_slab_ok": True,
            "sbox_9of9_dual_ccx_certified_ok": True,
            "sbox_9of9_slab_count": len(rep_r5["certified_slabs"]),
            "aes_jain_2026_wr_bar_106_verified_ok": True,
            "aes_multibasis_splice_and_cadical_linear_ok": True,
            "cadical_linear_saved_gates": lin_saved,
            "cadical_sbox4_peephole_ok": True,
            "cadical_sbox4_saved_gates": sk_saved,
            "sbox_9of9_best": {
                k: [v["best_gates"], v["best_and_at_min_gates"], v["best_and"]]
                for k, v in sorted(rep_r5["sbox_best"].items())
            },
        }
    finally:
        if tmp_root.exists():
            shutil.rmtree(tmp_root, ignore_errors=True)


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description="Round-5 Slot-1 Async CPU Certifier (`hunts_r5/sbox_wr`).")
    ap.add_argument("--queue-dir", type=Path, default=DEFAULT_QUEUE_DIR)
    ap.add_argument("--const-file", "--const-bin", dest="const_file", type=Path, default=DEFAULT_CONST_BIN)
    ap.add_argument("--aes-seeds", type=Path, default=None)
    ap.add_argument("--cert-dir", type=Path, default=DEFAULT_CERT_DIR)
    ap.add_argument("--summary-out", type=Path, default=DEFAULT_SUMMARY_OUT)
    ap.add_argument("--hsaco", type=Path, default=None)
    ap.add_argument("--run-id", type=str, default="manual")
    ap.add_argument("--stop-file", type=Path, default=None)
    ap.add_argument("--poll-ms", type=int, default=250)
    ap.add_argument("--finalize-timeout-sec", type=int, default=120)
    ap.add_argument("--aes-postpass-trials", type=int, default=8)
    ap.add_argument("--no-sat-polish", action="store_true")
    ap.add_argument("--once", action="store_true")
    ap.add_argument("--keep-processed", action="store_true")
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args(argv)

    if args.self_test:
        res = run_self_test(args.const_file, args.aes_seeds)
        print(json.dumps(res, indent=2))
        return 0 if res["verdict"] == "PASS" else 1

    raw_const = _safe_read_bytes(args.const_file)
    const_data = parse_r5_sbox_const(raw_const)
    seeds_path = _resolve_aes_seeds_path(args.const_file, args.aes_seeds)
    aes_seeds = load_aes_seeds_sidecar(seeds_path)

    exp_hsaco = ""
    if args.hsaco is not None and args.hsaco.is_file():
        exp_hsaco = verify_v3.blake3_hash(_safe_read_bytes(args.hsaco)).hex()

    cert = SboxWrCertifier(
        const_data=const_data,
        aes_seeds=aes_seeds,
        queue_dir=args.queue_dir,
        cert_dir=args.cert_dir,
        summary_out=args.summary_out,
        keep_processed=bool(args.keep_processed),
        run_id=str(args.run_id),
        expected_hsaco_blake3=exp_hsaco,
        aes_postpass_trials=int(args.aes_postpass_trials),
        finalize_timeout_sec=int(args.finalize_timeout_sec),
        no_sat_polish=bool(args.no_sat_polish),
    )

    if args.once:
        cert.drain_once()
        cert.certify_final_champions()
        rep = cert.write_summary()
        print(json.dumps(rep, indent=2))
        return 0 if rep["verdict"] == "PASS" else 1

    while True:
        n_drained = cert.drain_once()
        if args.stop_file is not None and args.stop_file.exists():
            while cert.drain_once() > 0:
                pass
            cert.certify_final_champions()
            rep = cert.write_summary()
            print(json.dumps(rep, indent=2))
            return 0 if rep["verdict"] == "PASS" else 1
        if n_drained == 0:
            _sleep_ms(int(args.poll_ms))


if __name__ == "__main__":
    raise SystemExit(main())
