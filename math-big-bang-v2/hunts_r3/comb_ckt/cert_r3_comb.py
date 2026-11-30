"""Async CPU Certifier & Module-A Dual-CCX Slab Compiler for Round-3 Slot-2 (`hunts_r3/comb_ckt`).

Drains `.r2q` batch files emitted by `r2_harvester.exe` (`hunt_id = 3`, frozen `R2_ABI_V1`),
independently verifies EVERY candidate record in pure integer arithmetic (`replay_r3_comb`),
exports human-readable `.txt` adjacency matrices & S-Box gate lists, compiles zero-axiom
Module-A `SilVM-0` `.slab` certificates (`caps = 0`, `axiom_mask = 0x0000`, `0` dead slices)
with negative canary & 1-bit Zone-A tamper rejection dual-verified `siv3_check_gcc_o2.exe == siv3.exe`
on opposite AMD L3 CCXs, and writes an atomic zero-float `summary.json`.

Strict Rules:
  * ZERO floating-point literals, types, or division (`verify_v3` Tier-1 = `0`).
  * 40-retry x 25 ms Win32 `os.replace` retry (`ctypes.windll.kernel32.Sleep(25)`).
  * Honest Scope: Finite Ramsey graphs prove strictly `R(s, t) >= n + 1` and finite S-Box
    SLPs prove strictly upper bounds on circuit size / multiplicative complexity for those
    exact finite functions; no claim is made toward RH, `P != NP`, or asymptotic conjectures.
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

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import verify_v3  # noqa: E402
from hunts_r3.comb_ckt.build_const_r3_comb import (  # noqa: E402
    DEFAULT_CONST_BIN,
    OP_AND,
    OP_XNOR,
    OP_XOR,
    assemble_aes_from_linear_layers,
    build_aes_113_const,
    eval_slp_64,
    eval_slp_256,
    pack_gate_u16 as pack_gate,
    parse_r3_comb_const as parse_comb_const,
    sm64_mix,
    unpack_gate_u16 as unpack_gate,
)
from hunts_r3.comb_ckt.replay_r3_comb import (  # noqa: E402
    ARENA_SLOT_BYTES,
    R2_ABI_MAGIC,
    R3_HUNT_ID_COMB,
    _make_sbox_record,
    read_and_verify_r2q_file,
    verify_candidate_record,
)
from bench import mod_a_lib as L  # noqa: E402
from units import builder_v3 as B  # noqa: E402
from units import silvm_asm as S  # noqa: E402

DEFAULT_QUEUE_DIR: Path = Path(r"E:\math-big-bang-v2\hunts_r3\queue\comb_ckt")
DEFAULT_CERT_DIR: Path = Path(r"E:\math-big-bang-v2\hunts_r3\cert\comb_ckt")
DEFAULT_SUMMARY_OUT: Path = Path(r"E:\math-big-bang-v2\hunts_r3\cert\comb_ckt\summary.json")

C99_BIN: Path = Path(r"E:\math-big-bang-v2\bin\c99\siv3_check_gcc_o2.exe")
RUST_BIN: Path = Path(r"E:\math-big-bang-v2\cargo-target\release\siv3.exe")

MAGIC_RAMSEY_R3: int = 0x52414D5345595233
MAGIC_SBOX_R3: int = 0x53424F58534C5033

MASK64: int = (1 << 64) - 1
OP_SYM: Tuple[str, str, str] = ("^", "&", "~^")


# ---------------------------------------------------------------------------
# Pure-Integer Win32 Sleep & 40x25ms Atomic Replace (`WinError 5` Hardened)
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

    # 1-bit Zone-A tamper rejection test on a temporary copy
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
# Module-A SilVM-0 Checker 1: Exact Exhaustive Ramsey Clique-Freeness (`RAMSEYR3`)
# ---------------------------------------------------------------------------

def assemble_ramsey_exact_checker() -> Tuple[int, ...]:
    """Assemble O(1)-code SilVM-0 exhaustive bitmask Ramsey verifier.

    Input slice `inp`:
      inp[0] = MAGIC_RAMSEY_R3 (0x52414D5345595233)
      inp[1] = n  (1 <= n <= 63)
      inp[2] = s  (2 <= s <= 12, forbidden clique size in G)
      inp[3] = t  (2 <= t <= 12, forbidden clique size in complement(G))
      inp[4 .. 4 + n - 1] = adj[0 .. n - 1] (symmetric, zero diagonal, upper bits 0)

    Memory slice `mem` (16 u64 words):
      mem[0..12] = DFS stack `cur_mask` at recursion depth `sp`
      mem[14]    = phase (0 => check K_s(G) == 0, 1 => check K_t(comp(G)) == 0)
      mem[15]    = mask_n = (1 << n) - 1

    Halts with `status = 1, reg[0] = 1` iff `adj` is a valid undirected loopless graph
    on `n` vertices with `#K_s(G) == 0` AND `#K_t(complement(G)) == 0`; else `reg[0] = 0`.
    """
    a = S.SilVMAssembler()
    r0 = a.bind("r0", 0)         # return value (1=PASS, 0=FAIL) / scratch
    r_zero = a.bind("r_zero", 1) # constant 0
    r_one = a.bind("r_one", 2)   # constant 1
    r_n = a.bind("r_n", 3)       # n
    r_maskn = a.bind("r_maskn", 4)  # (1 << n) - 1
    r_i = a.bind("r_i", 5)       # loop index / sp
    r_j = a.bind("r_j", 6)       # inner loop index / k_lim (k - 2)
    r_row = a.bind("r_row", 7)   # adj[i] / cur_m
    r_t1 = a.bind("r_t1", 8)
    r_t2 = a.bind("r_t2", 9)
    r_t3 = a.bind("r_t3", 10)
    r_t4 = a.bind("r_t4", 11)
    r_t5 = a.bind("r_t5", 12)
    r_phase = a.bind("r_phase", 13)
    r_four = a.bind("r_four", 14)
    r_63 = a.bind("r_63", 15)

    a.movi(r_zero, 0)
    a.movi(r_one, 1)
    a.movi(r_four, 4)
    a.movi(r_63, 63)

    # Check len_in >= 5
    a.len_in(r_t1)
    a.movi(r_t2, 5)
    a.lt(r_t3, r_t1, r_t2)
    a.br_if(r_t3, "reject")

    # Check magic inp[0] == MAGIC_RAMSEY_R3
    a.load_in(r_t1, r_zero)
    a.mov64(r_t2, MAGIC_RAMSEY_R3, r_t3)
    a.eq(r_t3, r_t1, r_t2)
    a.bit_xor(r_t3, r_t3, r_one)
    a.br_if(r_t3, "reject")

    # Load n = inp[1]; check 1 <= n <= 63
    a.load_in(r_n, r_one)
    a.lt(r_t1, r_n, r_one)
    a.br_if(r_t1, "reject")
    a.movi(r_t2, 64)
    a.lt(r_t1, r_n, r_t2)
    a.bit_xor(r_t1, r_t1, r_one)
    a.br_if(r_t1, "reject")

    # Check len_in == 4 + n
    a.len_in(r_t1)
    a.add_carry(r_t2, r_t3, r_n, r_four, r_zero)
    a.eq(r_t3, r_t1, r_t2)
    a.bit_xor(r_t3, r_t3, r_one)
    a.br_if(r_t3, "reject")

    # Check 2 <= s <= 12 and 2 <= t <= 12
    a.movi(r_t1, 2)
    a.load_in(r_t2, r_t1)
    a.lt(r_t3, r_t2, r_t1)
    a.br_if(r_t3, "reject")
    a.movi(r_t4, 13)
    a.lt(r_t3, r_t2, r_t4)
    a.bit_xor(r_t3, r_t3, r_one)
    a.br_if(r_t3, "reject")

    a.movi(r_t1, 3)
    a.load_in(r_t2, r_t1)
    a.movi(r_t1, 2)
    a.lt(r_t3, r_t2, r_t1)
    a.br_if(r_t3, "reject")
    a.lt(r_t3, r_t2, r_t4)
    a.bit_xor(r_t3, r_t3, r_one)
    a.br_if(r_t3, "reject")

    # Compute mask_n = (1 << n) - 1
    a.shl(r_t1, r_one, r_n)
    a.sub_borrow(r_maskn, r_t2, r_t1, r_one, r_zero)
    a.movi(r_t1, 15)
    a.store_mem(r_t1, r_maskn)

    # Validate graph: upper bits == 0, diagonal == 0, symmetry adj[i][j] == adj[j][i]
    a.movi(r_i, 0)
    a.label("val_i_loop")
    a.lt(r_t1, r_i, r_n)
    a.bit_xor(r_t1, r_t1, r_one)
    a.br_if(r_t1, "val_done")

    a.add_carry(r_t1, r_t2, r_i, r_four, r_zero)
    a.load_in(r_row, r_t1)

    # Upper bits clear: (row & mask_n) == row
    a.bit_and(r_t1, r_row, r_maskn)
    a.eq(r_t2, r_t1, r_row)
    a.bit_xor(r_t2, r_t2, r_one)
    a.br_if(r_t2, "reject")

    # Zero diagonal: (row >> i) & 1 == 0
    a.shr(r_t1, r_row, r_i)
    a.bit_and(r_t1, r_t1, r_one)
    a.br_if(r_t1, "reject")

    # Symmetry for j = i + 1 .. n - 1
    a.add_carry(r_j, r_t2, r_i, r_one, r_zero)
    a.label("val_j_loop")
    a.lt(r_t1, r_j, r_n)
    a.bit_xor(r_t1, r_t1, r_one)
    a.br_if(r_t1, "val_i_next")

    a.shr(r_t1, r_row, r_j)
    a.bit_and(r_t1, r_t1, r_one)
    a.add_carry(r_t2, r_t3, r_j, r_four, r_zero)
    a.load_in(r_t2, r_t2)
    a.shr(r_t2, r_t2, r_i)
    a.bit_and(r_t2, r_t2, r_one)
    a.bit_xor(r_t3, r_t1, r_t2)
    a.br_if(r_t3, "reject")

    a.add_carry(r_j, r_t2, r_j, r_one, r_zero)
    a.br_if(r_one, "val_j_loop")

    a.label("val_i_next")
    a.add_carry(r_i, r_t2, r_i, r_one, r_zero)
    a.br_if(r_one, "val_i_loop")

    a.label("val_done")
    # Two-phase exhaustive DFS:
    #   phase = 0 -> check K_s(G) == 0 (k = inp[2])
    #   phase = 1 -> check K_t(comp(G)) == 0 (k = inp[3])
    a.movi(r_phase, 0)
    a.label("phase_start")
    a.movi(r_t1, 2)
    a.add_carry(r_t1, r_t2, r_t1, r_phase, r_zero)
    a.load_in(r_t2, r_t1)                # k in {2..12}
    a.movi(r_t1, 2)
    a.sub_borrow(r_j, r_t3, r_t2, r_t1, r_zero)  # r_j = k - 2 (leaf check depth!)

    # Init DFS stack: sp = 0, mem[0] = mask_n
    a.movi(r_i, 0)
    a.store_mem(r_zero, r_maskn)

    a.label("dfs_loop")
    a.load_mem(r_row, r_i)               # cur_m = mem[sp]
    a.eq(r_t1, r_row, r_zero)
    a.br_if(r_t1, "dfs_pop")

    # Pop highest set bit v = 63 - clz64(cur_m)
    a.clz64(r_t1, r_row)
    a.sub_borrow(r_t2, r_t3, r_63, r_t1, r_zero)  # r_t2 = v
    a.shl(r_t3, r_one, r_t2)                      # r_t3 = 1 << v
    a.bit_xor(r_row, r_row, r_t3)                 # cur_m ^= (1 << v)
    a.store_mem(r_i, r_row)                       # save remaining siblings at sp

    # Load nbr(v) in G (phase=0) or complement(G) (phase=1)
    a.add_carry(r_t4, r_t5, r_t2, r_four, r_zero)
    a.load_in(r_t4, r_t4)                         # adj[v]
    a.bit_xor(r_t5, r_t4, r_maskn)                # comp_adj[v] (bit v cleared by & cur_m!)
    a.cmov(r_t4, r_phase, r_t5, r_t4)             # nbr = phase ? comp : adj
    a.bit_and(r_t1, r_row, r_t4)                  # nxt = cur_m & nbr

    # If nxt == 0, continue at current sp
    a.eq(r_t2, r_t1, r_zero)
    a.br_if(r_t2, "dfs_loop")

    # nxt != 0! If sp == k - 2, we found a K_k clique -> REJECT!
    a.eq(r_t2, r_i, r_j)
    a.br_if(r_t2, "reject")

    # Otherwise push nxt onto sp + 1
    a.add_carry(r_i, r_t3, r_i, r_one, r_zero)
    a.store_mem(r_i, r_t1)
    a.br_if(r_one, "dfs_loop")

    a.label("dfs_pop")
    a.eq(r_t1, r_i, r_zero)
    a.br_if(r_t1, "phase_done")
    a.sub_borrow(r_i, r_t2, r_i, r_one, r_zero)
    a.br_if(r_one, "dfs_loop")

    a.label("phase_done")
    a.br_if(r_phase, "accept")
    a.movi(r_phase, 1)
    a.br_if(r_one, "phase_start")

    a.label("accept")
    a.movi(r0, 1)
    a.halt()

    a.label("reject")
    a.movi(r0, 0)
    a.halt()

    return a.assemble()


# ---------------------------------------------------------------------------
# Module-A SilVM-0 Checker 2: Exact Bit-Sliced S-Box SLP Verifier (`SBOXSLP3`)
# ---------------------------------------------------------------------------

def assemble_sbox_slp_exact_checker() -> Tuple[int, ...]:
    """Assemble O(1)-code SilVM-0 bit-sliced exact S-Box SLP verifier.

    Input slice `inp`:
      inp[0] = MAGIC_SBOX_R3 (0x53424F58534C5033)
      inp[1] = n_in  (4, 6, or 8)
      inp[2] = n_out (1 .. 8)
      inp[3] = n_gates (1 .. 192, with n_in + n_gates <= 192)
      inp[4] = n_and_claim (exact count of OP_AND == 1 gates)
      inp[5 .. 5 + n_out - 1] = out_wires[0 .. n_out - 1]
      inp[tt_off .. tt_off + n_out * n_chunks - 1] = expected_tt[o * n_chunks + c]
      inp[gates_off .. gates_off + n_gates - 1] = packed_gate (op | (u << 2) | (v << 9))

    Memory slice `mem` (256 u64 words):
      mem[0 .. n_in + n_gates - 1] = bit-sliced wire values for active 64-input chunk `c`
      mem[240] = n_in
      mem[241] = n_out
      mem[242] = n_gates
      mem[243] = n_chunks (4 if n_in == 8 else 1)
      mem[244] = chunk_bits (16 if n_in == 4 else 64)
      mem[245] = chunk_mask (0xFFFF if n_in == 4 else 0xFFFFFFFFFFFFFFFF)
      mem[246] = tt_off (= 5 + n_out)
      mem[247] = gates_off (= 5 + n_out + n_out * n_chunks)
      mem[248] = cur_chunk `c`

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

    # Check len_in >= 8
    a.len_in(r_t1)
    a.movi(r_t2, 8)
    a.lt(r_t3, r_t1, r_t2)
    a.br_if(r_t3, "reject")

    # Check magic inp[0] == MAGIC_SBOX_R3
    a.load_in(r_t1, r_zero)
    a.mov64(r_t2, MAGIC_SBOX_R3, r_t3)
    a.eq(r_t3, r_t1, r_t2)
    a.bit_xor(r_t3, r_t3, r_one)
    a.br_if(r_t3, "reject")

    # Load header fields: n_in, n_out, n_gates, n_and_claim
    a.load_in(r_t1, r_one)  # n_in
    a.movi(r_t2, 2)
    a.load_in(r_t2, r_t2)   # n_out
    a.movi(r_t3, 3)
    a.load_in(r_t3, r_t3)   # n_gates

    # Check n_in in {4, 6, 8}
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

    # Check 1 <= n_out <= 8
    a.lt(r_t4, r_t2, r_one)
    a.br_if(r_t4, "reject")
    a.movi(r_t4, 9)
    a.lt(r_t5, r_t2, r_t4)
    a.bit_xor(r_t5, r_t5, r_one)
    a.br_if(r_t5, "reject")

    # Check 1 <= n_gates and n_in + n_gates <= 128
    a.lt(r_t4, r_t3, r_one)
    a.br_if(r_t4, "reject")
    a.add_carry(r_t4, r_t5, r_t1, r_t3, r_zero)  # total_wires = n_in + n_gates
    a.movi(r_t5, 129)
    a.lt(r_t6, r_t4, r_t5)
    a.bit_xor(r_t6, r_t6, r_one)
    a.br_if(r_t6, "reject")

    # Derive n_chunks, chunk_bits, chunk_mask
    a.movi(r_t5, 8)
    a.eq(r_t6, r_t1, r_t5)       # is8
    a.movi(r_t7, 4)
    a.cmov(r_t5, r_t6, r_t7, r_one)  # n_chunks = 4 if n_in==8 else 1

    a.movi(r_t7, 4)
    a.eq(r_t6, r_t1, r_t7)       # is4
    a.movi(r_t7, 16)
    a.movi(r_t8, 64)
    a.cmov(r_t7, r_t6, r_t7, r_t8)   # chunk_bits = 16 if n_in==4 else 64

    a.movi(r_t8, 0xFFFF)
    a.mov64(r_t9, MASK64, r_m)
    a.cmov(r_t8, r_t6, r_t8, r_t9)   # chunk_mask

    # Compute tt_off = 5 + n_out, gates_off = tt_off + n_out * n_chunks
    a.movi(r_m, 5)
    a.add_carry(r_t9, r_i, r_m, r_t2, r_zero)    # tt_off
    a.mul_wide(r_i, r_j, r_t2, r_t5)             # n_out * n_chunks
    a.add_carry(r_j, r_k, r_t9, r_i, r_zero)     # gates_off
    a.add_carry(r_k, r_m, r_j, r_t3, r_zero)     # expected len_in

    a.len_in(r_m)
    a.eq(r_m, r_m, r_k)
    a.bit_xor(r_m, r_m, r_one)
    a.br_if(r_m, "reject")

    # Store parameters in mem[240..247]
    a.movi(r_m, 240); a.store_mem(r_m, r_t1)  # n_in
    a.movi(r_m, 241); a.store_mem(r_m, r_t2)  # n_out
    a.movi(r_m, 242); a.store_mem(r_m, r_t3)  # n_gates
    a.movi(r_m, 243); a.store_mem(r_m, r_t5)  # n_chunks
    a.movi(r_m, 244); a.store_mem(r_m, r_t7)  # chunk_bits
    a.movi(r_m, 245); a.store_mem(r_m, r_t8)  # chunk_mask
    a.movi(r_m, 246); a.store_mem(r_m, r_t9)  # tt_off
    a.movi(r_m, 247); a.store_mem(r_m, r_j)   # gates_off

    # Validate out_wires[0..n_out-1] < n_in + n_gates (r_t4)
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
    # Validate all gates[0..n_gates-1]: upper bits 0, op <= 2, u < n_in+g, v < n_in+g; count ANDs
    a.movi(r_i, 0)   # g = 0
    a.movi(r_k, 0)   # and_cnt = 0
    a.label("val_g_loop")
    a.lt(r_m, r_i, r_t3)
    a.bit_xor(r_m, r_m, r_one)
    a.br_if(r_m, "val_g_done")

    a.add_carry(r_m, r_t5, r_j, r_i, r_zero)
    a.load_in(r_m, r_m)              # pk = inp[gates_off + g]

    # Check (pk >> 16) == 0
    a.movi(r_t5, 16)
    a.shr(r_t5, r_m, r_t5)
    a.br_if(r_t5, "reject")

    # op = pk & 3 <= 2
    a.movi(r_t5, 3)
    a.bit_and(r_t6, r_m, r_t5)
    a.lt(r_t7, r_t6, r_t5)           # op < 3
    a.bit_xor(r_t7, r_t7, r_one)
    a.br_if(r_t7, "reject")

    # and_cnt += (op == 1)
    a.eq(r_t7, r_t6, r_one)
    a.add_carry(r_k, r_t5, r_k, r_t7, r_zero)

    # limit = n_in + g
    a.add_carry(r_t8, r_t5, r_t1, r_i, r_zero)

    # u = (pk >> 2) & 127 < limit
    a.movi(r_t5, 2)
    a.shr(r_t6, r_m, r_t5)
    a.movi(r_t5, 127)
    a.bit_and(r_t6, r_t6, r_t5)
    a.lt(r_t7, r_t6, r_t8)
    a.bit_xor(r_t7, r_t7, r_one)
    a.br_if(r_t7, "reject")

    # v = (pk >> 9) & 127 < limit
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
    # Check and_cnt == inp[4] (n_and_claim)
    a.movi(r_m, 4)
    a.load_in(r_m, r_m)
    a.eq(r_m, r_k, r_m)
    a.bit_xor(r_m, r_m, r_one)
    a.br_if(r_m, "reject")

    # Chunk loop: c = 0 .. n_chunks - 1
    a.movi(r_m, 248)
    a.store_mem(r_m, r_zero)

    a.label("chunk_loop")
    a.movi(r_m, 248); a.load_mem(r_t9, r_m)  # c
    a.movi(r_m, 243); a.load_mem(r_t5, r_m)  # n_chunks
    a.lt(r_m, r_t9, r_t5)
    a.bit_xor(r_m, r_m, r_one)
    a.br_if(r_m, "accept")

    # Synthesize canonical input wire slices mem[0..n_in-1] directly from x = (c << 6) | b!
    a.movi(r_m, 240); a.load_mem(r_t1, r_m)  # n_in
    a.movi(r_m, 244); a.load_mem(r_t2, r_m)  # chunk_bits
    a.movi(r_m, 6)
    a.shl(r_t3, r_t9, r_m)                   # base_x = c << 6

    a.movi(r_i, 0)                           # i = 0 .. n_in - 1
    a.label("in_wire_loop")
    a.lt(r_m, r_i, r_t1)
    a.bit_xor(r_m, r_m, r_one)
    a.br_if(r_m, "in_wire_done")

    a.movi(r_k, 0)                           # acc = 0
    a.movi(r_j, 0)                           # b = 0 .. chunk_bits - 1
    a.label("in_bit_loop")
    a.lt(r_m, r_j, r_t2)
    a.bit_xor(r_m, r_m, r_one)
    a.br_if(r_m, "in_bit_done")

    a.bit_or(r_t4, r_t3, r_j)                # x = base_x | b
    a.shr(r_t4, r_t4, r_i)
    a.bit_and(r_t4, r_t4, r_one)             # bit = (x >> i) & 1
    a.shl(r_t4, r_t4, r_j)                   # bit << b
    a.bit_or(r_k, r_k, r_t4)
    a.add_carry(r_j, r_m, r_j, r_one, r_zero)
    a.br_if(r_one, "in_bit_loop")

    a.label("in_bit_done")
    a.store_mem(r_i, r_k)
    a.add_carry(r_i, r_m, r_i, r_one, r_zero)
    a.br_if(r_one, "in_wire_loop")

    a.label("in_wire_done")
    # Evaluate all gates g = 0 .. n_gates - 1
    a.movi(r_m, 242); a.load_mem(r_t2, r_m)  # n_gates
    a.movi(r_m, 245); a.load_mem(r_t3, r_m)  # chunk_mask
    a.movi(r_m, 247); a.load_mem(r_t4, r_m)  # gates_off

    a.movi(r_i, 0)                           # g = 0
    a.label("eval_g_loop")
    a.lt(r_m, r_i, r_t2)
    a.bit_xor(r_m, r_m, r_one)
    a.br_if(r_m, "eval_g_done")

    a.add_carry(r_m, r_t5, r_t4, r_i, r_zero)
    a.load_in(r_m, r_m)                      # pk

    a.movi(r_t5, 3)
    a.bit_and(r_t6, r_m, r_t5)               # op in {0, 1, 2}

    a.movi(r_t5, 2)
    a.shr(r_t7, r_m, r_t5)
    a.movi(r_t5, 127)
    a.bit_and(r_t7, r_t7, r_t5)              # u
    a.load_mem(r_t7, r_t7)                   # wu = mem[u]

    a.movi(r_t5, 9)
    a.shr(r_t8, r_m, r_t5)
    a.movi(r_t5, 127)
    a.bit_and(r_t8, r_t8, r_t5)              # v
    a.load_mem(r_t8, r_t8)                   # wv = mem[v]

    # Compute XOR, AND, XNOR and select via cmov!
    a.bit_xor(r_j, r_t7, r_t8)               # vx = wu ^ wv
    a.bit_and(r_k, r_t7, r_t8)               # va = wu & wv
    a.bit_xor(r_t5, r_j, r_t3)               # vn = (wu ^ wv) ^ chunk_mask

    a.eq(r_m, r_t6, r_one)                   # is_and
    a.cmov(r_t7, r_m, r_k, r_j)              # op==1 ? va : vx
    a.movi(r_m, 2)
    a.eq(r_m, r_t6, r_m)                     # is_xnor
    a.cmov(r_t7, r_m, r_t5, r_t7)            # op==2 ? vn : prev
    a.bit_and(r_t7, r_t7, r_t3)              # mask to chunk_mask

    a.add_carry(r_m, r_t5, r_t1, r_i, r_zero)  # wire_idx = n_in + g
    a.store_mem(r_m, r_t7)

    a.add_carry(r_i, r_m, r_i, r_one, r_zero)
    a.br_if(r_one, "eval_g_loop")

    a.label("eval_g_done")
    # Verify all outputs o = 0 .. n_out - 1 for chunk c (r_t9)
    a.movi(r_m, 241); a.load_mem(r_t1, r_m)  # n_out
    a.movi(r_m, 243); a.load_mem(r_t2, r_m)  # n_chunks
    a.movi(r_m, 246); a.load_mem(r_t3, r_m)  # tt_off

    a.movi(r_i, 0)                           # o = 0
    a.label("chk_out_loop")
    a.lt(r_m, r_i, r_t1)
    a.bit_xor(r_m, r_m, r_one)
    a.br_if(r_m, "chk_out_done")

    a.movi(r_m, 5)
    a.add_carry(r_m, r_t5, r_m, r_i, r_zero)
    a.load_in(r_m, r_m)                      # ow = out_wires[o]
    a.load_mem(r_t4, r_m)                    # got = mem[ow]

    # exp = inp[tt_off + o * n_chunks + c]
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
    # c += 1; store mem[248]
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


_RAMSEY_PROG_CACHE: Optional[Tuple[int, ...]] = None
_SBOX_PROG_CACHE: Optional[Tuple[int, ...]] = None


def _get_ramsey_prog() -> Tuple[int, ...]:
    global _RAMSEY_PROG_CACHE
    if _RAMSEY_PROG_CACHE is None:
        _RAMSEY_PROG_CACHE = assemble_ramsey_exact_checker()
    return _RAMSEY_PROG_CACHE


def _get_sbox_prog() -> Tuple[int, ...]:
    global _SBOX_PROG_CACHE
    if _SBOX_PROG_CACHE is None:
        _SBOX_PROG_CACHE = assemble_sbox_slp_exact_checker()
    return _SBOX_PROG_CACHE


# ---------------------------------------------------------------------------
# Dead-Gate Pruning & Human-Readable `.txt` Witness Exporters
# ---------------------------------------------------------------------------

def prune_slp_canonical(
    n_in: int,
    gates: Sequence[int],
    out_wires: Sequence[int],
) -> Tuple[List[int], List[int], int]:
    """Prune unreachable gates while preserving topological order.

    Returns `(pruned_gates, pruned_out_wires, n_and)`.
    """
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


def _ramsey_name(tgt: Dict[str, Any]) -> str:
    return f"R({tgt['s']},{tgt['t']})>={int(tgt['n']) + 1}"


def export_ramsey_txt(
    out_path: Path,
    tgt: Dict[str, Any],
    adj: Sequence[int],
    ks: int,
    kt: int,
    energy: int,
    rec: Dict[str, Any],
    world_record_beaten: bool,
) -> None:
    n = int(tgt["n"])
    s = int(tgt["s"])
    t = int(tgt["t"])
    rname = _ramsey_name(tgt)
    degs = [row.bit_count() for row in adj]
    edges: List[Tuple[int, int]] = []
    for i in range(n):
        for j in range(i + 1, n):
            if (adj[i] >> j) & 1:
                edges.append((i, j))
    lines: List[str] = [
        f"# Round-3 Slot-2 Ramsey Witness: {rname}",
        f"# Status: {'WORLD_RECORD_BEATEN (E==0)' if world_record_beaten else ('CALIBRATION_E0_PROVED' if (energy == 0 and tgt['is_calibration']) else 'NEAR_MISS')}",
        f"# Target: ridx={tgt['ridx']} n={n} s={s} t={t} survey_lb={tgt['survey_lb']} survey_ub={tgt['survey_ub']}",
        f"# Exact Counts: #K_{s}(G) = {ks}, #K_{t}(comp(G)) = {kt}, Energy E = {energy}",
        f"# Edges: {len(edges)} / {n * (n - 1) // 2}, Degree range: [{min(degs)}, {max(degs)}]",
        f"# Provenance: seed_u64=0x{rec['seed_u64']:016x} batch_seq={rec['batch_seq']} work_id={rec['work_id']} sig={rec['sig_lo']:016x}{rec['sig_hi']:016x}",
        f"# Scope: Finite graph witness on {n} vertices; E==0 proves strictly R({s},{t}) >= {n + 1}.",
        "",
        "ADJACENCY_MATRIX:",
    ]
    for i in range(n):
        row_s = "".join("1" if ((adj[i] >> j) & 1) else "0" for j in range(n))
        lines.append(f"  v{i:02d} (deg={degs[i]:2d}): {row_s}")
    lines.append("")
    lines.append("ADJ_U64_HEX:")
    for i in range(n):
        lines.append(f"  adj[{i:02d}] = 0x{adj[i]:016x}")
    lines.append("")
    lines.append(f"EDGE_LIST ({len(edges)} edges):")
    chunk_e: List[str] = []
    for u, v in edges:
        chunk_e.append(f"({u},{v})")
        if len(chunk_e) == 12:
            lines.append("  " + " ".join(chunk_e))
            chunk_e = []
    if chunk_e:
        lines.append("  " + " ".join(chunk_e))
    atomic_write_text(out_path, "\n".join(lines) + "\n")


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

    lines: List[str] = [
        f"# Round-3 Slot-2 Exact S-Box Straight-Line Program: {target_name}",
        f"# Status: {'RECORD_BEATEN' if record_beaten else 'EXACT_VERIFIED_CIRCUIT'}",
        f"# Dimensions: n_in={n_in}, n_out={n_out}, verified_inputs={1 << n_in}/{1 << n_in} (0 bit errors)",
        f"# Exact Gate Counts: total={len(gates)}, AND={n_and}, XOR={n_xor}, XNOR={n_xnor}",
        f"# Provenance: seed_u64=0x{rec['seed_u64']:016x} batch_seq={rec['batch_seq']} work_id={rec['work_id']} sig={rec['sig_lo']:016x}{rec['sig_hi']:016x}",
        f"# Scope: Finite {n_in}x{n_out} Boolean circuit witness; proves strictly upper bound ({len(gates)} gates, {n_and} ANDs) for {target_name}.",
        "",
        "GATES:",
    ]
    for g, pk in enumerate(gates):
        op, u, v = unpack_gate(pk)
        lines.append(f"  t{g:<3d} = {_wname(u)} {OP_SYM[op]} {_wname(v)}   # wire {n_in + g}, raw=0x{pk:04x}")
    lines.append("")
    lines.append("OUTPUTS:")
    for o, w in enumerate(out_wires):
        lines.append(f"  y{o} = {_wname(w)}   # wire {w}")
    atomic_write_text(out_path, "\n".join(lines) + "\n")


# ---------------------------------------------------------------------------
# Module-A `.slab` Certifiers (Ramsey & S-Box, Dual-CCX + Canary + Tamper)
# ---------------------------------------------------------------------------

def certify_ramsey_slab(
    slab_path: Path,
    tgt: Dict[str, Any],
    adj: Sequence[int],
    thm_name: str,
) -> Dict[str, Any]:
    """Compile & dual-CCX certify a zero-axiom Module-A `.slab` proving `#K_s(G)=0 && #K_t(comp(G))=0`."""
    t0 = time.perf_counter_ns()
    n = int(tgt["n"])
    s = int(tgt["s"])
    t = int(tgt["t"])
    rname = _ramsey_name(tgt)
    prog_w = _get_ramsey_prog()
    inp_words: List[int] = [MAGIC_RAMSEY_R3, n, s, t] + [int(adj[i]) & MASK64 for i in range(n)]

    # Reference Python execution to determine exact gas bound + confirm PASS
    st_py, steps_py = S.silvm_exec(
        prog_w,
        inp_words,
        S.make_initial_state(mem_words=(0,) * 16),
        S.MAX_SLAB_VM_STEPS,
    )
    if not (st_py.status == S.STATUS_HALT_OK and st_py.regs[0] == 1):
        raise RuntimeError(f"RAMSEYR3 SilVM ref failed on {rname}: {st_py}")
    gas = steps_py + 4096

    # Negative canary: lower s -> s - 1 (guaranteed to contain K_{s-1} for all n >= R(s-1, t)!)
    bad_inp = list(inp_words)
    bad_inp[2] = max(2, s - 1)
    st_bad, _ = S.silvm_exec(prog_w, bad_inp, S.make_initial_state(mem_words=(0,) * 16), gas)
    if not (st_bad.status == S.STATUS_HALT_OK and st_bad.regs[0] == 0):
        raise RuntimeError(f"RAMSEYR3 negative canary failed to reject s-1 on {rname}: {st_bad}")

    # Compile Module-A `.slab` (caps=0, axiom_mask=0x0000, 0 dead slices)
    sb = B.SlabBuilder()
    _pr = L.ModAPrelude(sb, include_intz=False)
    prog_e = B.word_slice_lit(prog_w)
    inp_e = B.word_slice_lit(inp_words)
    st0_e = B.mk_vm_state(B.w64_lit(0), B.w64_lit(0), [B.w64_lit(0)] * 16, B.slice_zero(B.w64_lit(16)))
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
        "kind": "RAMSEY_MOD_A_SLAB",
        "target": rname,
        "n": n,
        "s": s,
        "t": t,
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
        [MAGIC_SBOX_R3, n_in, n_out, len(gates), n_and]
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
        raise RuntimeError(f"SBOXSLP3 SilVM ref failed on {target_name}: {st_py}")
    gas = steps_py + 4096

    # Negative canary 1: flip 1 truth-table bit -> MUST reject!
    bad_inp = list(inp_words)
    bad_inp[5 + n_out] ^= 1
    st_bad, _ = S.silvm_exec(prog_w, bad_inp, S.make_initial_state(mem_words=(0,) * 256), gas)
    if not (st_bad.status == S.STATUS_HALT_OK and st_bad.regs[0] == 0):
        raise RuntimeError(f"SBOXSLP3 truth-table canary failed to reject on {target_name}: {st_bad}")

    # Negative canary 2: falsely under-claim AND count -> MUST reject!
    if n_and > 0:
        bad_and = list(inp_words)
        bad_and[4] = n_and - 1
        st_ba, _ = S.silvm_exec(prog_w, bad_and, S.make_initial_state(mem_words=(0,) * 256), gas)
        if not (st_ba.status == S.STATUS_HALT_OK and st_ba.regs[0] == 0):
            raise RuntimeError(f"SBOXSLP3 AND-count canary failed to reject on {target_name}: {st_ba}")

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
# Stateful Queue Certifier Engine
# ---------------------------------------------------------------------------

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


def cpu_rnbp_linear_search(
    n_in: int,
    targets: Sequence[int],
    max_gates: int,
    trials: int,
    seed_u64: int,
) -> Optional[Tuple[List[Tuple[int, int]], List[int]]]:
    """Pure-integer CPU Boyar-Peralta / RNBP / A1-A2 linear SLP minimizer (ZERO floats!).

    Searches for a strictly smaller linear XOR circuit (`len(pairs) <= max_gates`) computing
    all `targets` over `GF(2)^{n_in}`. Returns `(pairs, out_wires)` if found, else `None`.
    """
    n_tgt = len(targets)
    best_pairs: Optional[List[Tuple[int, int]]] = None
    best_outs: Optional[List[int]] = None
    cur_lim = int(max_gates)

    for tr in range(int(trials)):
        algo = tr & 3
        tr_seed = sm64_mix((seed_u64 ^ (tr * 0x9E3779B97F4A7C15)) & MASK64)
        base: List[int] = [1 << i for i in range(n_in)]
        base_set: Set[int] = set(base)
        reps: List[List[int]] = [[b for b in range(n_in) if (t >> b) & 1] for t in targets]
        dist: List[int] = [max(0, t.bit_count() - 1) for t in targets]
        pairs: List[Tuple[int, int]] = []
        aborted = False

        for it in range(cur_lim + 2):
            if all(d == 0 for d in dist):
                break
            if len(pairs) >= cur_lim:
                aborted = True
                break

            d1_list = [ti for ti in range(n_tgt) if dist[ti] == 1]
            if d1_list:
                sel_ti = d1_list[(sm64_mix(tr_seed ^ (it << 40)) & 0xFFFF) % len(d1_list)]
                tv = targets[sel_ti]
                u_p, v_p = -1, -1
                for i in range(len(base)):
                    want = tv ^ base[i]
                    if want in base_set:
                        j = base.index(want)
                        if j != i:
                            u_p, v_p = (i, j) if i < j else (j, i)
                            break
                if u_p < 0:
                    aborted = True
                    break
                w = base[u_p] ^ base[v_p]
                new_idx = len(base)
                pairs.append((u_p, v_p))
                base.append(w)
                base_set.add(w)
                for tj in range(n_tgt):
                    if dist[tj] == 0:
                        continue
                    if targets[tj] == w:
                        dist[tj] = 0
                        reps[tj] = [new_idx]
                        continue
                    if u_p in reps[tj] and v_p in reps[tj]:
                        reps[tj] = [x for x in reps[tj] if x != u_p and x != v_p] + [new_idx]
                        if len(reps[tj]) - 1 < dist[tj]:
                            dist[tj] = len(reps[tj]) - 1
                    rem = targets[tj] ^ w
                    if rem in base_set:
                        dist[tj] = 1
                    elif dist[tj] >= 3:
                        for bval in base[:-1]:
                            if (rem ^ bval) in base_set:
                                dist[tj] = 2
                                break
                continue

            nb = len(base)
            in_rep_mask = [0] * nb
            for tj in range(n_tgt):
                if dist[tj] > 1:
                    bit = 1 << tj
                    for wi in reps[tj]:
                        in_rep_mask[wi] |= bit

            best_key = (1 << 64) - 1
            best_choice: Optional[Tuple[int, int, List[int]]] = None
            seen_w = set(base_set)
            for i in range(nb):
                bi = base[i]
                mi = in_rep_mask[i]
                for j in range(i + 1, nb):
                    w = bi ^ base[j]
                    if w in seen_w:
                        continue
                    seen_w.add(w)
                    shared = mi & in_rep_mask[j]
                    nd = list(dist)
                    imp = False
                    n_d1 = 0
                    sh_cnt = 0
                    for tj in range(n_tgt):
                        d0 = nd[tj]
                        if d0 <= 1:
                            continue
                        d1 = d0
                        if (shared >> tj) & 1:
                            sh_cnt += 1
                            cand_d = len(reps[tj]) - 2
                            if cand_d < d1:
                                d1 = cand_d
                        rem = targets[tj] ^ w
                        if rem in base_set:
                            d1 = 1
                        elif d1 >= 3:
                            for bval in base:
                                if (rem ^ bval) in base_set:
                                    d1 = 2
                                    break
                        if d1 == 1:
                            n_d1 += 1
                        if d1 < d0:
                            nd[tj] = d1
                            imp = True
                    if not imp:
                        continue
                    s1 = sum(nd)
                    s2 = sum(x * x for x in nd)
                    tie = sm64_mix(tr_seed ^ (it << 40) ^ (i << 16) ^ j) & 0x3FF
                    s2_cl = min(4095, s2)
                    if algo == 0:
                        sc = (s1 << 22) | ((4095 - s2_cl) << 10) | tie
                    elif algo == 1:
                        sc = (s1 << 22) | (tie << 12) | (4095 - s2_cl)
                    elif algo == 2:
                        m2 = min(4095, s2 + (n_d1 << 3))
                        sc = (s1 << 22) | ((4095 - m2) << 10) | tie
                    else:
                        m2 = min(4095, s2 + (n_d1 * 6) + (sh_cnt << 2))
                        sc = (s1 << 22) | ((4095 - m2) << 10) | tie
                    ck = (sc << 32) | (i << 16) | j
                    if ck < best_key:
                        best_key = ck
                        best_choice = (i, j, nd)

            if best_choice is None:
                aborted = True
                break
            u_p, v_p, best_nd = best_choice
            w = base[u_p] ^ base[v_p]
            new_idx = len(base)
            pairs.append((u_p, v_p))
            base.append(w)
            base_set.add(w)
            for tj in range(n_tgt):
                if u_p in reps[tj] and v_p in reps[tj]:
                    reps[tj] = [x for x in reps[tj] if x != u_p and x != v_p] + [new_idx]
            dist = best_nd

        if (not aborted) and all(d == 0 for d in dist) and len(pairs) <= cur_lim:
            wire_of = {val: idx for idx, val in enumerate(base)}
            if all(t in wire_of for t in targets):
                best_pairs = pairs
                best_outs = [wire_of[t] for t in targets]
                cur_lim = len(pairs) - 1
                if cur_lim <= 0:
                    break

    if best_pairs is not None and best_outs is not None:
        return best_pairs, best_outs
    return None


class CombCktCertifier:
    def __init__(
        self,
        const_data: Dict[str, Any],
        queue_dir: Path,
        cert_dir: Path,
        summary_out: Path,
        keep_processed: bool = False,
        run_id: str = "manual",
        aes_postpass_trials: int = 0,
    ) -> None:
        self.const_data = const_data
        self.queue_dir = queue_dir
        self.cert_dir = cert_dir
        self.witness_dir = cert_dir.joinpath("witnesses")
        self.slab_dir = cert_dir.joinpath("slabs")
        self.processed_dir = queue_dir.joinpath("processed")
        self.acked_path = cert_dir.joinpath("acked_batches.json")
        self.champions_state_path = cert_dir.joinpath("champions_state.json")
        self.summary_out = summary_out
        self.keep_processed = keep_processed
        self.run_id = str(run_id)
        self.aes_postpass_trials = int(aes_postpass_trials)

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
        self.ramsey_best: Dict[str, Dict[str, Any]] = {}
        self.ramsey_e0_certified_ridx: Set[int] = set()
        self.sbox_best: Dict[str, Dict[str, Any]] = {}
        self._ramsey_e0_champions: Dict[int, Dict[str, Any]] = {}
        self._sbox_champions: Dict[str, Dict[str, Dict[str, Any]]] = {}
        self.world_records_beaten: List[Dict[str, Any]] = []
        self.certified_slabs: List[Dict[str, Any]] = []
        self.slabs: List[Dict[str, Any]] = self.certified_slabs
        self.rejections: List[str] = []

        # Track best verified AES linear layers (U=23, D=16, B=29) for cross-layer auto-splicing!
        bl = build_aes_113_const()
        self._aes_best_layers: Dict[str, Dict[str, Any]] = {
            "U": {"n_gates": len(bl["u_gates"]), "pairs": [[int(u), int(v)] for u, v in bl["u_gates"]], "outs": [int(x) for x in bl["u_outs"]]},
            "D": {"n_gates": len(bl["d_gates"]), "pairs": [[int(u), int(v)] for u, v in bl["d_gates"]], "outs": [int(x) for x in bl["d_outs"]]},
            "B": {"n_gates": len(bl["b_gates"]), "pairs": [[int(u), int(v)] for u, v in bl["b_gates"]], "outs": [int(x) for x in bl["b_outs"]]},
        }

        # Pre-populate expected Ramsey target table
        for tgt in const_data["ramsey_targets"]:
            self.ramsey_best[str(tgt["ridx"])] = {
                "ridx": tgt["ridx"],
                "name": _ramsey_name(tgt),
                "n": tgt["n"],
                "s": tgt["s"],
                "t": tgt["t"],
                "is_calibration": tgt["is_calibration"],
                "survey_lb": tgt["survey_lb"],
                "survey_ub": tgt["survey_ub"],
                "min_seed_E": tgt.get("min_seed_E"),
                "best_E": None,
                "best_ks": None,
                "best_kt": None,
                "e0_count": 0,
                "best_witness_txt": "",
                "best_slab": "",
            }

        self._load_acked_batches()

    def _load_acked_batches(self) -> None:
        """Load persisted acknowledged batch manifest if present (fail-closed on run_id mismatch)."""
        if not self.acked_path.is_file():
            return
        raw = _safe_read_text(self.acked_path)
        obj, viols = verify_v3.strict_json_loads(raw, self.acked_path.name)
        if viols or not isinstance(obj, dict) or obj.get("schema") != "r3_comb_ckt_acked_batches_v1":
            raise ValueError(f"Malformed acked_batches.json: {self.acked_path}")
        saved_run_id = str(obj.get("run_id", ""))
        if saved_run_id != self.run_id:
            raise ValueError(
                f"acked_batches.json run_id mismatch: saved={saved_run_id!r} != current={self.run_id!r}"
            )
        saved_hsaco = str(obj.get("hsaco_blake3", ""))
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

        # Restore previously certified witness & slab state for the same run_id if summary exists
        if self.summary_out.is_file():
            sraw = _safe_read_text(self.summary_out)
            sobj, sviols = verify_v3.strict_json_loads(sraw, self.summary_out.name)
            if not sviols and isinstance(sobj, dict) and str(sobj.get("run_id", "")) == self.run_id:
                if isinstance(sobj.get("ramsey_best"), dict):
                    self.ramsey_best = dict(sobj["ramsey_best"])
                    for k, v in self.ramsey_best.items():
                        if isinstance(v, dict) and v.get("best_slab"):
                            self.ramsey_e0_certified_ridx.add(int(k))
                if isinstance(sobj.get("sbox_best"), dict):
                    self.sbox_best = dict(sobj["sbox_best"])
                if isinstance(sobj.get("world_records_beaten"), list):
                    self.world_records_beaten = list(sobj["world_records_beaten"])
                saved_slabs = sobj.get("certified_slabs")
                if not isinstance(saved_slabs, list):
                    saved_slabs = sobj.get("slabs")
                if isinstance(saved_slabs, list):
                    self.certified_slabs = list(saved_slabs)
                    self.slabs = self.certified_slabs
                self.drain_wall_ns_total = int(sobj.get("drain_wall_ns_total", 0))
                self.slab_cert_wall_ns = int(sobj.get("slab_cert_wall_ns", 0))
                self.dominated_slabs_replaced = int(sobj.get("dominated_slabs_replaced", 0))

        # Restore deferred champion witness payloads for the same run_id (fail-closed on run_id mismatch)
        if self.champions_state_path.is_file():
            craw = _safe_read_text(self.champions_state_path)
            cobj, cviols = verify_v3.strict_json_loads(craw, self.champions_state_path.name)
            if cviols or not isinstance(cobj, dict) or cobj.get("schema") != "r3_comb_ckt_champions_v1":
                raise ValueError(f"Malformed champions_state.json: {self.champions_state_path}")
            if str(cobj.get("run_id", "")) != self.run_id:
                raise ValueError(
                    f"champions_state.json run_id mismatch: saved={cobj.get('run_id')!r} != current={self.run_id!r}"
                )
            rc_map = cobj.get("ramsey_e0_champions", {})
            if isinstance(rc_map, dict):
                for rk, rv in rc_map.items():
                    if isinstance(rv, dict):
                        self._ramsey_e0_champions[int(rk)] = dict(rv)
            sc_map = cobj.get("sbox_champions", {})
            if isinstance(sc_map, dict):
                for tk, roles_obj in sc_map.items():
                    if isinstance(tk, str) and isinstance(roles_obj, dict):
                        self._sbox_champions[tk] = {
                            str(rk): dict(rv) for rk, rv in roles_obj.items() if isinstance(rv, dict)
                        }
            al_map = cobj.get("aes_best_layers", {})
            if isinstance(al_map, dict):
                for lk in ("U", "D", "B"):
                    lv = al_map.get(lk)
                    if isinstance(lv, dict) and "pairs" in lv and "outs" in lv:
                        if int(lv.get("n_gates", 999)) < int(self._aes_best_layers[lk]["n_gates"]):
                            self._aes_best_layers[lk] = {
                                "n_gates": int(lv["n_gates"]),
                                "pairs": [[int(p[0]), int(p[1])] for p in lv["pairs"]],
                                "outs": [int(x) for x in lv["outs"]],
                            }

    def _save_acked_batches(self) -> None:
        payload: Dict[str, Any] = {
            "schema": "r3_comb_ckt_acked_batches_v1",
            "run_id": self.run_id,
            "hsaco_blake3": self.hsaco_blake3,
            "batches": self.acked_batches,
        }
        atomic_write_json(self.acked_path, payload)

    def _save_champions_state(self) -> None:
        payload: Dict[str, Any] = {
            "schema": "r3_comb_ckt_champions_v1",
            "run_id": self.run_id,
            "ramsey_e0_champions": {str(k): v for k, v in sorted(self._ramsey_e0_champions.items())},
            "sbox_champions": {k: v for k, v in sorted(self._sbox_champions.items())},
            "aes_best_layers": self._aes_best_layers,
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
            aes = self.const_data["aes"]
            flat: List[int] = []
            for o in range(8):
                for c in range(4):
                    flat.append(int(aes["target_tt"][o][c]) & MASK64)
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

    def _certify_ramsey_target(self, ridx: int) -> int:
        """Ensure the E==0 Ramsey champion for `ridx` has a dual-CCX `.slab` in `certified_slabs`."""
        cand = self._ramsey_e0_champions.get(ridx)
        if cand is None:
            return 0
        t_cert0 = time.perf_counter_ns()
        tgt = self.const_data["ramsey_targets"][ridx]
        rname = _ramsey_name(tgt)
        sig8 = str(cand["sig8"])
        is_wr = bool(cand["is_wr"])
        slug = _safe_slug(rname)
        prefix = "WORLD_RECORD_" if is_wr else "CAL_"
        slab_name = f"{prefix}ramsey_r{ridx}_{slug}_{sig8}.slab"
        slab_path = self.slab_dir.joinpath(slab_name)

        existing = [
            m
            for m in self.certified_slabs
            if m.get("kind") == "RAMSEY_MOD_A_SLAB" and m.get("target") == rname
        ]
        already: Optional[Dict[str, Any]] = None
        for m in existing:
            if m.get("slab_name") == slab_name and slab_path.is_file():
                already = m
                break

        newly_built = 0
        if already is not None:
            slab_info = already
            slab_info["champion_roles"] = ["ramsey_e0"]
        else:
            thm_name = f"r3_ramsey_r{ridx}_{slug}_{sig8}"
            slab_info = certify_ramsey_slab(slab_path, tgt, cand["adj"], thm_name)
            slab_info["champion_roles"] = ["ramsey_e0"]
            newly_built = 1

        # Replace any dominated/obsolete Ramsey `.slab` for this exact target
        new_slabs: List[Dict[str, Any]] = []
        for m in self.certified_slabs:
            if m.get("kind") == "RAMSEY_MOD_A_SLAB" and m.get("target") == rname:
                old_name = str(m.get("slab_name", ""))
                if old_name and old_name != slab_name:
                    self.dominated_slabs_replaced += 1
                    old_path = self.slab_dir.joinpath(old_name)
                    if old_path.is_file():
                        try:
                            old_path.unlink()
                        except OSError:
                            pass
                continue
            new_slabs.append(m)
        new_slabs.append(slab_info)
        self.certified_slabs = new_slabs
        self.slabs = self.certified_slabs

        self.ramsey_e0_certified_ridx.add(ridx)
        cand["slab_name"] = slab_name
        entry = self.ramsey_best[str(ridx)]
        entry["best_slab"] = slab_name

        if is_wr:
            self.world_records_beaten = [
                w
                for w in self.world_records_beaten
                if not (w.get("domain") == "RAMSEY" and w.get("target") == rname and w.get("slab_name") != slab_name)
            ]
            if not any(
                w.get("domain") == "RAMSEY" and w.get("target") == rname and w.get("slab_name") == slab_name
                for w in self.world_records_beaten
            ):
                self.world_records_beaten.append(
                    {
                        "tag": "[WORLD_RECORD_BEATEN]",
                        "domain": "RAMSEY",
                        "target": rname,
                        "claim": f"R({tgt['s']},{tgt['t']}) >= {int(tgt['n']) + 1}",
                        "slab_name": slab_name,
                        "slab_blake3": slab_info["slab_blake3"],
                        "r_n": slab_info["r_n"],
                    }
                )
            if newly_built:
                print(
                    f"[WORLD_RECORD_BEATEN] RAMSEY {rname} (E==0) certified in {slab_name} "
                    f"(r_n={slab_info['r_n']}, steps={slab_info['vm_steps']})",
                    flush=True,
                )

        self.slab_cert_wall_ns += time.perf_counter_ns() - t_cert0
        return newly_built

    def _certify_sbox_target(self, tname: str) -> int:
        """Compile dual-CCX `.slab`(s) for non-dominated S-Box champion(s) of `tname`, replacing dominated ones."""
        roles_map = self._sbox_champions.get(tname)
        if not roles_map:
            return 0
        t_cert0 = time.perf_counter_ns()

        # Deduplicate active global champions (`min_gates` and `min_and`) by (n_gates, n_and, sig8)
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
            is_aes_wr = bool(cand.get("is_aes_wr", False))
            prefix = "RECORD_" if is_wr else "CERT_"
            slab_name = f"{prefix}sbox_{slug}_G{n_gates}_A{n_and}_{sig8}.slab"
            slab_path = self.slab_dir.joinpath(slab_name)

            already = existing_by_name.get(slab_name)
            built_this = False
            if already is not None and slab_path.is_file():
                slab_info = already
                slab_info["champion_roles"] = sorted(roles)
            else:
                thm_name = f"r3_sbox_{slug}_g{n_gates}_a{n_and}_{sig8}"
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
                is_sbox4_wr = bool(cand.get("is_sbox4_wr", False))
                tag = "[AES_RECORD_BEATEN]" if is_aes_wr else ("[SBOX4_RECORD_BEATEN]" if is_sbox4_wr else "[SBOX6_RECORD_BEATEN]")
                if not any(
                    w.get("domain") == "SBOX_CIRCUIT" and w.get("target") == tname and w.get("slab_name") == slab_name
                    for w in self.world_records_beaten
                ):
                    self.world_records_beaten.append(
                        {
                            "tag": tag,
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
                        f"{tag} {tname} G={n_gates} AND={n_and} certified in {slab_name} "
                        f"(r_n={slab_info['r_n']}, steps={slab_info['vm_steps']})",
                        flush=True,
                    )

        # Replace any dominated earlier `.slab` for `tname` in `certified_slabs`!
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

        # Keep `world_records_beaten` aligned with active non-dominated `.slab`s on disk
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

    def run_aes_linear_cpu_postpass(
        self,
        trials_per_layer: int = 4,
        seed_u64: int = 0x414553524E425034,
    ) -> int:
        """Pure-integer CPU RNBP/BP/A1-A2 post-pass on AES linear layers U, D, B.

        Whenever a strictly smaller layer (`U < best_U`, `D < best_D`, or `B < best_B`) is found,
        automatically splices it into the full 8-bit AES S-Box SLP, verifies all 256/256 FIPS-197
        inputs, and routes it through `_handle_sbox` to certify a `< 113`-gate dual-CCX `.slab`!
        Returns the number of improved layers spliced.
        """
        if trials_per_layer <= 0:
            return 0
        aes = self.const_data["aes"]
        improved_layers = 0
        specs = (
            (0, "U", 8, aes["u_targets"]),
            (1, "D", 13, aes["d_targets"]),
            (2, "B", 18, aes["b_targets"]),
        )
        for layer_idx, lname, n_in, tgts in specs:
            cur_g = int(self._aes_best_layers[lname]["n_gates"])
            if cur_g <= 1:
                continue
            res = cpu_rnbp_linear_search(
                n_in,
                tgts,
                max_gates=cur_g - 1,
                trials=trials_per_layer,
                seed_u64=sm64_mix((seed_u64 ^ ((layer_idx + 1) * 0x517CC1B727220A95)) & MASK64),
            )
            if res is None:
                continue
            pairs, _outs = res
            gp = [pack_gate(OP_XOR, u_v, v_v) for (u_v, v_v) in pairs]
            cfg_syn = {"seed_u64": seed_u64, "batch_seq": int(self.batch_seq_max or 0)}
            rec_syn = _make_sbox_record(
                cfg_syn,
                0xC0000000 + layer_idx,
                0,
                0,
                10 + layer_idx,
                n_in,
                len(tgts),
                len(gp),
                len(gp),
                0,
                0,
                seed_u64,
                trials_per_layer,
                [0] * 8,
                gp,
                len(gp),
            )
            ok, info = verify_candidate_record(rec_syn, self.const_data)
            if ok and info.get("kind") == "AES_LINEAR_SPLICE":
                self._handle_sbox(rec_syn, info)
                improved_layers += 1
        return improved_layers

    def certify_final_champions(self) -> int:
        """Post-drain global-champion `.slab` graduation with ZERO early-bird cap saturation.

        Every Ramsey target (`ridx = 0..5`) that reached `E == 0` and every S-Box target's
        global best (`min_gates` and non-dominated `min_and`) is guaranteed a dual-CCX
        `C99 == Rust` Module-A `.slab` + `.txt` witness, replacing any dominated earlier
        `.slab` for that target in `certified_slabs`.
        """
        if self.aes_postpass_trials > 0 and "AES_8x8_FIPS197" in self._sbox_champions:
            self.run_aes_linear_cpu_postpass(trials_per_layer=self.aes_postpass_trials)
        newly_built = 0
        for ridx in sorted(self._ramsey_e0_champions.keys()):
            newly_built += self._certify_ramsey_target(ridx)
        for tname in sorted(self._sbox_champions.keys()):
            newly_built += self._certify_sbox_target(tname)
        if self._ramsey_e0_champions or self._sbox_champions:
            self._save_champions_state()
        return newly_built

    def _handle_ramsey(self, rec: Dict[str, Any], info: Dict[str, Any]) -> None:
        ridx = int(info["ridx"])
        key = str(ridx)
        tgt = self.const_data["ramsey_targets"][ridx]
        rname = _ramsey_name(tgt)
        energy = int(info["energy"])
        ks = int(info["ks"])
        kt = int(info["kt"])
        adj: List[int] = list(info["adj"])
        sig_hex = f"{rec['sig_lo']:016x}{rec['sig_hi']:016x}"
        sig8 = sig_hex[:8]
        entry = self.ramsey_best[key]

        is_wr = (energy == 0) and (int(tgt["is_calibration"]) == 0)
        if energy == 0:
            entry["e0_count"] += 1

        prev_e = entry["best_E"]
        improved = (prev_e is None) or (energy < int(prev_e))

        txt_name = str(entry.get("best_witness_txt", ""))
        if improved or is_wr or (energy == 0 and ridx not in self._ramsey_e0_champions):
            slug = _safe_slug(rname)
            txt_name = f"ramsey_r{ridx}_{slug}_E{energy}_{sig8}.txt"
            txt_path = self.witness_dir.joinpath(txt_name)
            export_ramsey_txt(txt_path, tgt, adj, ks, kt, energy, rec, is_wr)
            if improved or (energy == 0 and ridx not in self._ramsey_e0_champions):
                entry["best_E"] = energy
                entry["best_ks"] = ks
                entry["best_kt"] = kt
                entry["best_witness_txt"] = txt_name

        # Global-champion graduation (ZERO early-bird cap):
        # - Open world records `ridx = 1..5` (`E == 0`): register & certify IMMEDIATELY (and
        #   re-verified present in `certify_final_champions()`).
        # - Calibration `ridx = 0` (`E == 0`): register champion now; compile `.slab` cleanly
        #   in post-drain `certify_final_champions()` so live CPU drain stays >= 5x real-time!
        if energy == 0:
            if is_wr or (ridx not in self._ramsey_e0_champions):
                self._ramsey_e0_champions[ridx] = {
                    "ridx": ridx,
                    "target": rname,
                    "n": int(tgt["n"]),
                    "s": int(tgt["s"]),
                    "t": int(tgt["t"]),
                    "is_wr": bool(is_wr),
                    "adj": [int(x) for x in adj],
                    "sig8": sig8,
                    "txt_name": txt_name,
                    "slab_name": "",
                }
                self._save_champions_state()
                if is_wr:
                    self._certify_ramsey_target(ridx)
                    self._save_champions_state()

    def _handle_sbox(self, rec: Dict[str, Any], info: Dict[str, Any]) -> None:
        kind = str(info["kind"])
        tname, n_in, n_out, expected_tt = self._expected_tt_for_sbox(kind, info)
        raw_gates: List[int] = list(info["gates_u16"])
        raw_outs: List[int] = list(info["out_wires"])

        # Auto-splice improved AES linear layers (U, D, B) across records!
        if kind == "AES_LINEAR_SPLICE" and "layer" in info and "layer_pairs" in info and "layer_outs" in info:
            lname = str(info["layer"])
            lpairs = [[int(u), int(v)] for (u, v) in info["layer_pairs"]]
            louts = [int(x) for x in info["layer_outs"]]
            lg_cnt = len(lpairs)
            cur_l = self._aes_best_layers.get(lname)
            if cur_l is not None and lg_cnt <= int(cur_l["n_gates"]):
                if lg_cnt < int(cur_l["n_gates"]):
                    self._aes_best_layers[lname] = {"n_gates": lg_cnt, "pairs": lpairs, "outs": louts}
                comb_gates, comb_outs = assemble_aes_from_linear_layers(
                    [(p[0], p[1]) for p in self._aes_best_layers["U"]["pairs"]],
                    self._aes_best_layers["U"]["outs"],
                    [(p[0], p[1]) for p in self._aes_best_layers["D"]["pairs"]],
                    self._aes_best_layers["D"]["outs"],
                    [(p[0], p[1]) for p in self._aes_best_layers["B"]["pairs"]],
                    self._aes_best_layers["B"]["outs"],
                )
                if eval_slp_256(8, comb_gates, comb_outs) == self.const_data["aes"]["target_tt"]:
                    if len(comb_gates) <= len(raw_gates):
                        raw_gates = comb_gates
                        raw_outs = comb_outs

        # Prune dead gates into canonical minimal topological SLP and re-verify!
        pruned_gates, pruned_outs, n_and = prune_slp_canonical(n_in, raw_gates, raw_outs)
        flat_got: List[int] = []
        if n_in == 8:
            eval_tt256 = eval_slp_256(8, pruned_gates, pruned_outs)
            for o in range(n_out):
                for c in range(4):
                    flat_got.append(int(eval_tt256[o][c]) & MASK64)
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

        is_aes_wr = (tname == "AES_8x8_FIPS197") and (n_gates < 113 or n_and < 32)
        is_gf64_wr = (tname == "GF64-INV") and (n_and < 17 or n_gates < 71)
        is_sbox4_wr = False
        if kind == "SBOX4_SLP":
            t4_ref = self.const_data["sbox4"][int(info["sub_id"])]
            is_sbox4_wr = (n_and < int(t4_ref["record_and"])) or (n_gates < int(t4_ref["record_gates"]))
        is_sym6_wr = False
        if kind == "SBOX6_SLP" and int(info["sub_id"]) > 0:
            t6_ref = self.const_data["sbox6"][int(info["sub_id"])]
            is_sym6_wr = (n_and < int(t6_ref["record_and"])) or (n_gates < int(t6_ref["record_gates"]))
        is_wr = is_aes_wr or is_gf64_wr or is_sbox4_wr or is_sym6_wr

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
            export_sbox_txt(txt_path, tname, n_in, n_out, pruned_gates, pruned_outs, n_and, rec, is_wr)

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
                "is_aes_wr": bool(is_aes_wr),
                "is_gf64_wr": bool(is_gf64_wr),
                "is_sbox4_wr": bool(is_sbox4_wr),
                "slab_name": "",
            }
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
                }
            else:
                if improved_gates:
                    prev["best_gates"] = n_gates
                    prev["best_and_at_min_gates"] = n_and
                    prev["best_witness_txt"] = txt_name
                if improved_and:
                    prev["best_and"] = n_and
                    prev["best_gates_at_min_and"] = n_gates
                    prev["best_and_witness_txt"] = txt_name

            self._save_champions_state()

            # Immediately dual-CCX certify any AES / GF64-INV world-record improvement (replacing
            # any dominated earlier `.slab`); defer non-WR targets cleanly to post-drain
            # `certify_final_champions()` so intermediate drops never stall live CPU drain!
            if is_wr:
                self._certify_sbox_target(tname)
                self._save_champions_state()

    def process_r2q_file(self, qpath: Path) -> bool:
        if qpath.name in self.acked_batches or qpath.name in self.failed_batches:
            return False
        t0 = time.perf_counter_ns()
        try:
            hdr, stats, recs, _digest_hex = read_and_verify_r2q_file(qpath)
            if int(hdr["hunt_id"]) != R3_HUNT_ID_COMB:
                raise ValueError(f"Wrong hunt_id {hdr['hunt_id']} != {R3_HUNT_ID_COMB}")
            if int(stats["error_code"]) != 0:
                raise ValueError(f"Nonzero batch error_code {stats['error_code']}")
            if len(recs) != int(stats["records_emitted"]):
                raise ValueError(
                    f"Record count mismatch: len(recs)={len(recs)} != records_emitted={stats['records_emitted']}"
                )
            batch_hsaco = str(hdr["hsaco_blake3"]).lower()
            if len(batch_hsaco) != 64 or batch_hsaco == ("0" * 64):
                raise ValueError(f"Invalid hsaco_blake3: {batch_hsaco!r}")
            if self.hsaco_blake3 and batch_hsaco != self.hsaco_blake3:
                raise ValueError(
                    f"MIXED_HSACO_BLAKE3: got {batch_hsaco} != expected {self.hsaco_blake3}"
                )
        except Exception as exc:
            self.batches_rejected += 1
            self.failed_batches.add(qpath.name)
            self.rejections.append(f"BATCH:{qpath.name}:{exc}")
            return False

        # Verify ALL records in the batch before crediting the batch (fail-closed!)
        verified_pairs: List[Tuple[Dict[str, Any], Dict[str, Any]]] = []
        batch_rec_fail = 0
        for rec in recs:
            ok, info = verify_candidate_record(rec, self.const_data)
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
            if kind == "RAMSEY":
                self._handle_ramsey(rec, info)
            elif kind in ("AES_FULL_SLP", "AES_LINEAR_SPLICE", "SBOX4_SLP", "SBOX6_SLP"):
                self._handle_sbox(rec, info)

        # Pin HSACO digest and credit exact batch counters & XOR digest!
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

        # Queue file disposal:
        # - `--keep-processed`: leave file untouched in queue_dir; `acked_batches` prevents re-processing!
        # - default: move verified `.r2q` to `queue_dir/processed/` via 40x25ms Win32 retry.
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
        return {
            "schema": "r3_comb_ckt_cert_summary_v1",
            "hunt_id": R3_HUNT_ID_COMB,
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
            "ramsey_best": self.ramsey_best,
            "sbox_best": self.sbox_best,
            "aes_best_linear_layers": {
                k: int(self._aes_best_layers[k]["n_gates"]) for k in ("U", "D", "B")
            },
            "world_records_beaten": self.world_records_beaten,
            "certified_slabs_count": len(self.certified_slabs),
            "certified_slabs": self.certified_slabs,
            "slabs_certified_count": len(self.certified_slabs),
            "slabs": self.certified_slabs,
            "rejections": self.rejections[:32],
            "honest_scope": (
                "Finite Ramsey graphs with E==0 prove strictly R(s,t) >= n+1; finite S-Box SLPs "
                "prove strictly upper bounds on gate count and AND count for those named Boolean "
                "functions. No claim is made toward RH, P!=NP, or any asymptotic conjecture."
            ),
        }

    def write_summary(self) -> Dict[str, Any]:
        rep = self.build_summary()
        atomic_write_json(self.summary_out, rep)
        return rep


def run_self_test(const_file: Path = DEFAULT_CONST_BIN) -> Dict[str, Any]:
    """Automated regression tests for P2 #3, P1 #2, retry reads, & Finding #4 champion replacement."""
    from hunts_r3.comb_ckt.replay_r3_comb import (
        _make_sbox_record,
        _safe_read_bytes as replay_safe_read_bytes,
        write_r2q_file,
    )

    raw_const = _safe_read_bytes(const_file)
    const_data = parse_comb_const(raw_const)
    aes = const_data["aes"]

    tmp_root = Path(r"E:\math-big-bang-v2\hunts_r3\tmp_selftest_comb")
    if tmp_root.exists():
        shutil.rmtree(tmp_root, ignore_errors=True)
    tmp_root.mkdir(parents=True, exist_ok=True)

    try:
        q1 = tmp_root.joinpath("q_keep")
        c1 = tmp_root.joinpath("c_keep")
        s1 = c1.joinpath("summary.json")
        q1.mkdir(parents=True, exist_ok=True)

        cfg_dummy = {"seed_u64": 0x5233544553543031, "batch_seq": 1}
        rec1 = _make_sbox_record(
            cfg_dummy,
            0,
            0,
            1,
            0,
            8,
            8,
            int(aes["seed_n_gates"]),
            int(aes["seed_n_gates"]),
            int(aes["seed_n_and"]),
            0,
            0,
            0,
            aes["seed_out_wires"],
            aes["seed_gates"],
            0,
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
            hunt_id=R3_HUNT_ID_COMB,
            slot_id=2,
            stream_idx=0,
            seed_u64=0x5233544553543031,
            batch_seq=1,
            work_offset=0,
            kernel_wall_ns=1000,
            dispatch_start_ns=0,
            dispatch_end_ns=1000,
            hsaco_blake3=hsaco_a,
            stats=st1,
            records=[rec1],
        )

        # Test 1 (P2 #3): poll same `.r2q` twice with --keep-processed -> batches_verified MUST stay 1!
        cert = CombCktCertifier(const_data, q1, c1, s1, keep_processed=True, run_id="st_run_1")
        n1 = cert.drain_once()
        n2 = cert.drain_once()
        rep1 = cert.build_summary()
        assert n1 == 1 and n2 == 0, (n1, n2)
        assert f1.is_file(), "File must remain in queue_dir under --keep-processed"
        assert cert.pending_count() == 0, cert.pending_count()
        assert rep1["verdict"] == "PASS"
        assert rep1["batches_verified"] == 1
        assert rep1["total_evals_verified"] == 12345
        assert rep1["total_records_verified"] == 1
        assert rep1["verified_digest_xor_lo"] == xlo1
        assert rep1["verified_digest_xor_hi"] == xhi1
        assert rep1["hsaco_blake3"] == ("aa" * 32)
        assert rep1["run_id"] == "st_run_1"
        assert rep1["batch_seq_min"] == 1 and rep1["batch_seq_max"] == 1

        # Test 1b: full daemon shutdown drain with --keep-processed + pre-existing --stop-file
        # recovers persisted champion state, calls `certify_final_champions()`, and exits cleanly!
        stop_f = tmp_root.joinpath("stop.flag")
        atomic_write_text(stop_f, "stop\n")
        rc_daemon = main(
            [
                "--queue-dir", str(q1),
                "--const-file", str(const_file),
                "--cert-dir", str(c1),
                "--summary-out", str(s1),
                "--run-id", "st_run_1",
                "--keep-processed",
                "--stop-file", str(stop_f),
                "--poll-ms", "10",
            ]
        )
        assert rc_daemon == 0, rc_daemon
        rep_d, vj_d = verify_v3.strict_json_loads(_safe_read_text(s1), s1.name)
        assert not vj_d and isinstance(rep_d, dict)
        assert rep_d["batches_verified"] == 1 and rep_d["pending_unacked_r2q"] == 0
        assert rep_d["verified_digest_xor_lo"] == xlo1 and rep_d["verified_digest_xor_hi"] == xhi1
        assert rep_d["certified_slabs_count"] == 1 and rep_d["slabs_certified_count"] == 1
        assert "AES_8x8_FIPS197" in rep_d["sbox_best"]
        assert rep_d["sbox_best"]["AES_8x8_FIPS197"]["best_slab"] != ""

        # Test 1c: cross-run_id reuse of same cert_dir MUST fail-closed!
        cross_run_rejected = False
        try:
            CombCktCertifier(const_data, q1, c1, s1, keep_processed=True, run_id="st_run_DIFFERENT")
        except ValueError:
            cross_run_rejected = True
        assert cross_run_rejected, "Cross-run_id reuse of acked_batches.json must raise ValueError!"

        # Test 2 (P1 #2): 2nd valid batch XOR accumulates cleanly; 3rd batch with different HSACO fails closed!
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
        f2 = q1.joinpath("batch_00000002_s1.r2q")
        write_r2q_file(
            f2,
            hunt_id=R3_HUNT_ID_COMB,
            slot_id=2,
            stream_idx=1,
            seed_u64=0x5233544553543031,
            batch_seq=2,
            work_offset=100,
            kernel_wall_ns=1000,
            dispatch_start_ns=1000,
            dispatch_end_ns=2000,
            hsaco_blake3=hsaco_a,
            stats=st2,
            records=[],
        )
        n3 = cert.drain_once()
        rep2 = cert.build_summary()
        assert n3 == 1 and rep2["verdict"] == "PASS"
        assert rep2["batches_verified"] == 2
        assert rep2["total_evals_verified"] == 12345 + 54321
        assert rep2["total_records_verified"] == 1
        assert rep2["verified_digest_xor_lo"] == (xlo1 ^ xlo2)
        assert rep2["verified_digest_xor_hi"] == (xhi1 ^ xhi2)
        assert rep2["batch_seq_min"] == 1 and rep2["batch_seq_max"] == 2

        f3 = q1.joinpath("batch_00000003_s0.r2q")
        write_r2q_file(
            f3,
            hunt_id=R3_HUNT_ID_COMB,
            slot_id=2,
            stream_idx=0,
            seed_u64=0x5233544553543031,
            batch_seq=3,
            work_offset=200,
            kernel_wall_ns=1000,
            dispatch_start_ns=2000,
            dispatch_end_ns=3000,
            hsaco_blake3=hsaco_b,
            stats=st2,
            records=[],
        )
        n4 = cert.drain_once()
        rep3 = cert.build_summary()
        assert n4 == 0 and rep3["verdict"] == "FAIL"
        assert rep3["batches_verified"] == 2 and rep3["batches_rejected"] == 1
        assert any("MIXED_HSACO_BLAKE3" in r for r in rep3["rejections"])

        # Test 3: default mode (without --keep-processed) moves verified `.r2q` to `queue_dir/processed/`!
        q2 = tmp_root.joinpath("q_move")
        c2 = tmp_root.joinpath("c_move")
        s2 = c2.joinpath("summary.json")
        q2.mkdir(parents=True, exist_ok=True)
        fm = q2.joinpath("batch_00000001_s0.r2q")
        write_r2q_file(
            fm,
            hunt_id=R3_HUNT_ID_COMB,
            slot_id=2,
            stream_idx=0,
            seed_u64=0x5233544553543031,
            batch_seq=1,
            work_offset=0,
            kernel_wall_ns=1000,
            dispatch_start_ns=0,
            dispatch_end_ns=1000,
            hsaco_blake3=hsaco_a,
            stats=st2,
            records=[],
        )
        cert_m = CombCktCertifier(const_data, q2, c2, s2, keep_processed=False, run_id="st_run_move")
        nm = cert_m.drain_once()
        assert nm == 1 and not fm.exists() and q2.joinpath("processed", fm.name).is_file()
        assert cert_m.pending_count() == 0

        # Test 4 (Blocker 2): transient PermissionError retry in both replay & cert `_safe_read_bytes`!
        class _TransientPermPath:
            def __init__(self, real_p: Path, fail_n: int) -> None:
                self._p = real_p
                self._rem = fail_n
                self.calls = 0

            def read_bytes(self) -> bytes:
                self.calls += 1
                if self._rem > 0:
                    self._rem -= 1
                    raise PermissionError(13, "Simulated Defender transient lock", str(self._p))
                return self._p.read_bytes()

        p_ref = q2.joinpath("processed", fm.name)
        tp1 = _TransientPermPath(p_ref, 2)
        b1 = replay_safe_read_bytes(tp1)  # type: ignore[arg-type]
        assert tp1.calls == 3 and b1 == p_ref.read_bytes()
        tp2 = _TransientPermPath(p_ref, 2)
        b2 = _safe_read_bytes(tp2)  # type: ignore[arg-type]
        assert tp2.calls == 3 and b2 == b1

        # Test 5 (Finding #4): Replace-on-improvement regression test + zero early-bird cap saturation!
        # Batch 1 certifies a higher-gate exact `GF64-INV` circuit (`L + 2` gates via two live
        # self-cancelling XOR gates on `y0`); Batch 2 later improves it to `L` gates, proving
        # `certify_final_champions()` replaces the dominated earlier `.slab` cleanly in
        # `certified_slabs` and on disk; Batch 3 adds `AES_8x8_FIPS197` proving zero cap saturation!
        t6 = const_data["sbox6"][0]
        raw_g6 = list(t6["seed_gates"][: int(t6["seed_n_gates"])])
        raw_o6 = list(t6["seed_out_wires"][:6])
        lo_gates, lo_outs, lo_and = prune_slp_canonical(6, raw_g6, raw_o6)
        lo_ng = len(lo_gates)
        hi_gates = list(lo_gates)
        y0_w = int(lo_outs[0])
        hi_gates.append(pack_gate(OP_XOR, y0_w, 0))
        hi_gates.append(pack_gate(OP_XOR, 6 + lo_ng, 0))
        hi_outs = [6 + lo_ng + 1] + list(lo_outs[1:])
        hi_ng = len(hi_gates)
        assert hi_ng == lo_ng + 2 and hi_ng <= 80

        q_rep = tmp_root.joinpath("q_replace")
        c_rep = tmp_root.joinpath("c_replace")
        s_rep = c_rep.joinpath("summary.json")
        q_rep.mkdir(parents=True, exist_ok=True)

        cfg_r1 = {"seed_u64": 0x52335245504C3031, "batch_seq": 1}
        rec_hi = _make_sbox_record(
            cfg_r1, 10, 2, 0, 3, 6, 6, hi_ng, hi_ng, lo_and, 0, 0x1001, 1, hi_outs, hi_gates, hi_ng
        )
        write_r2q_file(
            q_rep.joinpath("batch_00000001_s0.r2q"),
            hunt_id=R3_HUNT_ID_COMB,
            slot_id=2,
            stream_idx=0,
            seed_u64=0x52335245504C3031,
            batch_seq=1,
            work_offset=0,
            kernel_wall_ns=1000,
            dispatch_start_ns=0,
            dispatch_end_ns=1000,
            hsaco_blake3=hsaco_a,
            stats={
                "evals_completed": 1000,
                "hits_total": 1,
                "records_emitted": 1,
                "digest_xor_lo": 0x1010,
                "digest_xor_hi": 0x2020,
                "metric_a": 10,
                "metric_b": 0,
                "error_code": 0,
            },
            records=[rec_hi],
        )
        cert_rep = CombCktCertifier(const_data, q_rep, c_rep, s_rep, keep_processed=False, run_id="st_run_replace")
        assert cert_rep.drain_once() == 1
        assert cert_rep.certify_final_champions() == 1
        rep_a = cert_rep.write_summary()
        assert rep_a["verdict"] == "PASS"
        assert rep_a["certified_slabs_count"] == 1
        assert rep_a["certified_slabs"][0]["target"] == "GF64-INV"
        assert rep_a["certified_slabs"][0]["n_gates"] == hi_ng
        old_slab_name = str(rep_a["certified_slabs"][0]["slab_name"])
        assert c_rep.joinpath("slabs", old_slab_name).is_file()

        # Later batch improves `GF64-INV` from `hi_ng` down to `lo_ng` -> MUST replace earlier `.slab`!
        cfg_r2 = {"seed_u64": 0x52335245504C3031, "batch_seq": 2}
        rec_lo = _make_sbox_record(
            cfg_r2, 11, 2, 0, 3, 6, 6, lo_ng, lo_ng, lo_and, 0, 0x1002, 2, lo_outs, lo_gates, lo_ng
        )
        write_r2q_file(
            q_rep.joinpath("batch_00000002_s0.r2q"),
            hunt_id=R3_HUNT_ID_COMB,
            slot_id=2,
            stream_idx=0,
            seed_u64=0x52335245504C3031,
            batch_seq=2,
            work_offset=100,
            kernel_wall_ns=1000,
            dispatch_start_ns=1000,
            dispatch_end_ns=2000,
            hsaco_blake3=hsaco_a,
            stats={
                "evals_completed": 2000,
                "hits_total": 1,
                "records_emitted": 1,
                "digest_xor_lo": 0x3030,
                "digest_xor_hi": 0x4040,
                "metric_a": 20,
                "metric_b": 0,
                "error_code": 0,
            },
            records=[rec_lo],
        )
        assert cert_rep.drain_once() == 1
        assert cert_rep.certify_final_champions() == 1
        rep_b = cert_rep.write_summary()
        assert rep_b["verdict"] == "PASS"
        assert rep_b["batches_verified"] == 2
        assert rep_b["certified_slabs_count"] == 1 and rep_b["slabs_certified_count"] == 1
        assert rep_b["dominated_slabs_replaced"] == 1
        assert rep_b["certified_slabs"][0]["target"] == "GF64-INV"
        assert rep_b["certified_slabs"][0]["n_gates"] == lo_ng
        assert rep_b["certified_slabs"][0]["n_and"] == lo_and
        assert rep_b["certified_slabs"][0]["parity_ok"] is True
        assert rep_b["certified_slabs"][0]["tamper_rejected"] is True
        new_slab_name = str(rep_b["certified_slabs"][0]["slab_name"])
        assert new_slab_name != old_slab_name
        assert rep_b["sbox_best"]["GF64-INV"]["best_gates"] == lo_ng
        assert rep_b["sbox_best"]["GF64-INV"]["best_slab"] == new_slab_name
        assert c_rep.joinpath("slabs", new_slab_name).is_file()
        assert not c_rep.joinpath("slabs", old_slab_name).exists()

        # Batch 3 adds `AES_8x8_FIPS197` proving multi-target graduation with zero cap saturation!
        cfg_r3 = {"seed_u64": 0x52335245504C3031, "batch_seq": 3}
        rec_aes = _make_sbox_record(
            cfg_r3,
            12,
            0,
            1,
            0,
            8,
            8,
            int(aes["seed_n_gates"]),
            int(aes["seed_n_gates"]),
            int(aes["seed_n_and"]),
            0,
            0,
            0,
            aes["seed_out_wires"],
            aes["seed_gates"],
            0,
        )
        write_r2q_file(
            q_rep.joinpath("batch_00000003_s1.r2q"),
            hunt_id=R3_HUNT_ID_COMB,
            slot_id=2,
            stream_idx=1,
            seed_u64=0x52335245504C3031,
            batch_seq=3,
            work_offset=200,
            kernel_wall_ns=1000,
            dispatch_start_ns=2000,
            dispatch_end_ns=3000,
            hsaco_blake3=hsaco_a,
            stats={
                "evals_completed": 3000,
                "hits_total": 1,
                "records_emitted": 1,
                "digest_xor_lo": 0x5050,
                "digest_xor_hi": 0x6060,
                "metric_a": 30,
                "metric_b": 0,
                "error_code": 0,
            },
            records=[rec_aes],
        )
        assert cert_rep.drain_once() == 1
        assert cert_rep.certify_final_champions() == 1
        rep_c = cert_rep.write_summary()
        assert rep_c["verdict"] == "PASS"
        assert rep_c["certified_slabs_count"] == 2
        cert_targets = sorted(str(m["target"]) for m in rep_c["certified_slabs"])
        assert cert_targets == ["AES_8x8_FIPS197", "GF64-INV"], cert_targets

        # Test 6 (Round-4 End-to-End 6/6 Ramsey Non-Regression + 9/9 S-Box Dual-CCX Coverage!):
        # Execute 2 batches of bit-exact CPU replay across 20 blocks (10 Ramsey + 10 S-Box),
        # drain through CombCktCertifier, verify ALL 6/6 Ramsey targets obey `best_E <= min_seed_E`
        # (R(4,6)<=72, R(3,10)<=40, R(3,11)<=47) and ALL 9/9 S-Box targets receive dual-CCX `.slab`s!
        from hunts_r3.comb_ckt.replay_r3_comb import (
            _make_aes_full_record,
            cpu_r2_init_state,
            cpu_r2_step_batch,
        )
        grid_b = 20
        blk_t = 256
        cfg_r4_init = {
            "abi_magic": R2_ABI_MAGIC,
            "hunt_id": R3_HUNT_ID_COMB,
            "slot_id": 2,
            "seed_u64": 0x5234434552545354,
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
        r4_arena, _ = cpu_r2_init_state(const_data, cfg_r4_init)
        cfg_r4_b1 = dict(cfg_r4_init, batch_seq=1, inner_iters=1)
        st_r4_1, recs_r4_1 = cpu_r2_step_batch(r4_arena, const_data, cfg_r4_b1)
        cfg_r4_b2 = dict(cfg_r4_init, batch_seq=2, inner_iters=1)
        st_r4_2, recs_r4_2 = cpu_r2_step_batch(r4_arena, const_data, cfg_r4_b2)

        q_r4 = tmp_root.joinpath("q_r4_full")
        c_r4 = tmp_root.joinpath("c_r4_full")
        s_r4 = c_r4.joinpath("summary.json")
        q_r4.mkdir(parents=True, exist_ok=True)
        write_r2q_file(
            q_r4.joinpath("batch_00000001_s0.r2q"),
            hunt_id=R3_HUNT_ID_COMB,
            slot_id=2,
            stream_idx=0,
            seed_u64=0x5234434552545354,
            batch_seq=1,
            work_offset=0,
            kernel_wall_ns=5000,
            dispatch_start_ns=0,
            dispatch_end_ns=5000,
            hsaco_blake3=hsaco_a,
            stats=st_r4_1,
            records=recs_r4_1,
        )
        write_r2q_file(
            q_r4.joinpath("batch_00000002_s1.r2q"),
            hunt_id=R3_HUNT_ID_COMB,
            slot_id=2,
            stream_idx=1,
            seed_u64=0x5234434552545354,
            batch_seq=2,
            work_offset=5120,
            kernel_wall_ns=5000,
            dispatch_start_ns=5000,
            dispatch_end_ns=10000,
            hsaco_blake3=hsaco_a,
            stats=st_r4_2,
            records=recs_r4_2,
        )
        cert_r4 = CombCktCertifier(const_data, q_r4, c_r4, s_r4, keep_processed=False, run_id="st_r4_full")
        assert cert_r4.drain_once() == 2
        cert_r4.certify_final_champions()
        rep_r4 = cert_r4.write_summary()
        assert rep_r4["verdict"] == "PASS"
        assert rep_r4["batches_verified"] == 2 and rep_r4["records_rejected"] == 0

        # Assert 6/6 Ramsey targets present with ZERO seed regression!
        for ridx in range(6):
            rb = rep_r4["ramsey_best"][str(ridx)]
            min_se = int(const_data["ramsey_targets"][ridx]["min_seed_E"])
            assert rb["best_E"] is not None, f"Missing Ramsey target ridx={ridx}"
            assert int(rb["best_E"]) <= min_se, f"Ramsey regression ridx={ridx}: {rb['best_E']} > {min_se}"
        assert int(rep_r4["ramsey_best"]["1"]["best_E"]) <= 72
        assert int(rep_r4["ramsey_best"]["3"]["best_E"]) <= 40
        assert int(rep_r4["ramsey_best"]["5"]["best_E"]) <= 47

        # Assert 9/9 S-Box targets present & ALL 9 dual-CCX `.slab` certified!
        expected_9_sboxes = sorted(
            [
                "AES_8x8_FIPS197", "SKINNY-4", "PRESENT", "PRINCE", "GF16-INV",
                "GF64-INV", "EXACT_3_6", "TH_3_6", "MOD3_0_6",
            ]
        )
        assert sorted(rep_r4["sbox_best"].keys()) == expected_9_sboxes, sorted(rep_r4["sbox_best"].keys())
        sbox_slab_targets = sorted(
            str(m["target"]) for m in rep_r4["certified_slabs"] if m.get("kind") == "SBOX_MOD_A_SLAB"
        )
        assert sbox_slab_targets == expected_9_sboxes, sbox_slab_targets
        assert all(
            bool(m["parity_ok"]) and bool(m["tamper_rejected"]) and bool(m["canary_rejected"])
            for m in rep_r4["certified_slabs"]
        )

        # Test 7 (AES Linear-Layer Auto-Splice + Mode-4 Diff + CPU RNBP Post-Pass!):
        # Start a fresh certifier with an artificially bloated 115-gate AES circuit (+2 self-cancelling
        # XOR gates in U) + 15-gate SKINNY-4 (+2 XORs); then feed verified AES_LINEAR_SPLICE U (23G),
        # D (16G), B (29G), mode_tag=4 AES diff, AND SKINNY-4 13G/4A -> confirm automatic splicing,
        # 256/256 & 16/16 verification, and dual-CCX replace-on-improvement!
        bl_aes = build_aes_113_const()
        q_sp = tmp_root.joinpath("q_splice")
        c_sp = tmp_root.joinpath("c_splice")
        s_sp = c_sp.joinpath("summary.json")
        q_sp.mkdir(parents=True, exist_ok=True)

        # Bloated U layer (25 XORs -> 115G AES)
        u_bloat_pairs = list(bl_aes["u_gates"]) + [(bl_aes["u_outs"][0], 0), (8 + len(bl_aes["u_gates"]), 0)]
        u_bloat_pk = [pack_gate(OP_XOR, u_v, v_v) for (u_v, v_v) in u_bloat_pairs]
        u_opt_pk = [pack_gate(OP_XOR, u_v, v_v) for (u_v, v_v) in bl_aes["u_gates"]]
        d_opt_pk = [pack_gate(OP_XOR, u_v, v_v) for (u_v, v_v) in bl_aes["d_gates"]]
        b_opt_pk = [pack_gate(OP_XOR, u_v, v_v) for (u_v, v_v) in bl_aes["b_gates"]]

        # Bloated SKINNY-4 (15G/4A) -> improved SKINNY-4 (13G/4A)
        t4_sk = const_data["sbox4"][0]
        sk_lo_g = list(t4_sk["seed_gates"][: int(t4_sk["seed_n_gates"])])
        sk_lo_o = list(t4_sk["seed_out_wires"][:4])
        sk_hi_g = list(sk_lo_g) + [pack_gate(OP_XOR, sk_lo_o[0], 0), pack_gate(OP_XOR, 4 + len(sk_lo_g), 0)]
        sk_hi_o = [4 + len(sk_lo_g) + 1] + list(sk_lo_o[1:])

        cfg_sp1 = {"seed_u64": 0x523453504C494345, "batch_seq": 1}
        rec_u_bloat = _make_sbox_record(
            cfg_sp1, 200, 0, 0, 10, 8, 22, len(u_bloat_pk), len(u_bloat_pk), 0, 0,
            0x2001, 1, [0] * 8, u_bloat_pk, len(u_bloat_pk)
        )
        rec_sk_hi = _make_sbox_record(
            cfg_sp1, 201, 1, 0, 2, 4, 4, len(sk_hi_g), len(sk_hi_g), 4, 0,
            0x2002, 1, sk_hi_o, sk_hi_g, len(sk_hi_g)
        )
        write_r2q_file(
            q_sp.joinpath("batch_00000001_s0.r2q"),
            hunt_id=R3_HUNT_ID_COMB,
            slot_id=2,
            stream_idx=0,
            seed_u64=0x523453504C494345,
            batch_seq=1,
            work_offset=0,
            kernel_wall_ns=1000,
            dispatch_start_ns=0,
            dispatch_end_ns=1000,
            hsaco_blake3=hsaco_a,
            stats={"evals_completed": 200, "hits_total": 2, "records_emitted": 2, "digest_xor_lo": 1, "digest_xor_hi": 2, "metric_a": 1, "metric_b": 0, "error_code": 0},
            records=[rec_u_bloat, rec_sk_hi],
        )
        cert_sp = CombCktCertifier(const_data, q_sp, c_sp, s_sp, keep_processed=False, run_id="st_r4_splice")
        # Pretend cert_sp started at U=25 so U=23 strictly improves and splices!
        cert_sp._aes_best_layers["U"] = {
            "n_gates": len(u_bloat_pairs),
            "pairs": [[u_v, v_v] for (u_v, v_v) in u_bloat_pairs],
            "outs": [8 + len(bl_aes["u_gates"]) + 1] + list(bl_aes["u_outs"][1:]),
        }
        assert cert_sp.drain_once() == 1
        assert cert_sp.certify_final_champions() == 2
        rep_sp1 = cert_sp.write_summary()
        assert rep_sp1["sbox_best"]["AES_8x8_FIPS197"]["best_gates"] == 115
        assert rep_sp1["sbox_best"]["SKINNY-4"]["best_gates"] == 15

        # Batch 2 sends improved U (23G), D (16G), B (29G), mode_tag=4 AES diff, and SKINNY-4 (13G/4A)
        cfg_sp2 = {"seed_u64": 0x523453504C494345, "batch_seq": 2}
        diff_g = list(aes["seed_gates"])
        for gi, pk in enumerate(diff_g):
            op_g, gu_g, gv_g = unpack_gate(pk)
            if op_g == OP_XOR and gu_g != gv_g:
                diff_g[gi] = pack_gate(OP_XOR, gv_g, gu_g)
                break
        rec_u_opt = _make_sbox_record(cfg_sp2, 210, 0, 0, 10, 8, 22, len(u_opt_pk), len(u_opt_pk), 0, 0, 0x2010, 2, [0] * 8, u_opt_pk, len(u_opt_pk))
        rec_d_opt = _make_sbox_record(cfg_sp2, 211, 0, 0, 11, 13, 6, len(d_opt_pk), len(d_opt_pk), 0, 0, 0x2011, 2, [0] * 8, d_opt_pk, len(d_opt_pk))
        rec_b_opt = _make_sbox_record(cfg_sp2, 212, 0, 0, 12, 18, 8, len(b_opt_pk), len(b_opt_pk), 0, 0, 0x2012, 2, [0] * 8, b_opt_pk, len(b_opt_pk))
        rec_m4 = _make_aes_full_record(cfg_sp2, 213, 4, int(aes["seed_n_gates"]), 113, 32, 0x2013, aes["seed_out_wires"], diff_g, aes["seed_gates"])
        rec_sk_lo = _make_sbox_record(cfg_sp2, 214, 1, 0, 2, 4, 4, len(sk_lo_g), len(sk_lo_g), 4, 0, 0x2014, 2, sk_lo_o, sk_lo_g, len(sk_lo_g))
        write_r2q_file(
            q_sp.joinpath("batch_00000002_s0.r2q"),
            hunt_id=R3_HUNT_ID_COMB,
            slot_id=2,
            stream_idx=0,
            seed_u64=0x523453504C494345,
            batch_seq=2,
            work_offset=200,
            kernel_wall_ns=1000,
            dispatch_start_ns=1000,
            dispatch_end_ns=2000,
            hsaco_blake3=hsaco_a,
            stats={"evals_completed": 500, "hits_total": 5, "records_emitted": 5, "digest_xor_lo": 3, "digest_xor_hi": 4, "metric_a": 2, "metric_b": 0, "error_code": 0},
            records=[rec_u_opt, rec_d_opt, rec_b_opt, rec_m4, rec_sk_lo],
        )
        assert cert_sp.drain_once() == 1
        cert_sp.run_aes_linear_cpu_postpass(trials_per_layer=2)
        assert cert_sp.certify_final_champions() == 2
        rep_sp2 = cert_sp.write_summary()
        assert rep_sp2["verdict"] == "PASS"
        assert rep_sp2["sbox_best"]["AES_8x8_FIPS197"]["best_gates"] == 113
        assert rep_sp2["sbox_best"]["SKINNY-4"]["best_gates"] == 13
        assert rep_sp2["dominated_slabs_replaced"] == 2
        assert rep_sp2["aes_best_linear_layers"] == {"U": 23, "D": 16, "B": 29}

        # Test 8 (RAMSEYR3 Module-A Dual-CCX `.slab` Check on exact C_5 proving R(3,3) >= 6):
        c5_tgt = {"ridx": 99, "n": 5, "s": 3, "t": 3, "is_calibration": 1}
        c5_adj = [0b10010, 0b00101, 0b01010, 0b10100, 0b01001]
        c5_slab = c_sp.joinpath("slabs", "CAL_ramsey_c5_selftest.slab")
        c5_info = certify_ramsey_slab(c5_slab, c5_tgt, c5_adj, "r4_selftest_ramsey_c5")
        assert c5_info["parity_ok"] is True and c5_info["tamper_rejected"] is True and c5_info["canary_rejected"] is True

        return {
            "schema": "r4_comb_ckt_cert_selftest_v1",
            "verdict": "PASS",
            "checks_passed": 12,
            "checks_total": 12,
            "keep_processed_double_poll_ok": True,
            "keep_processed_daemon_shutdown_ok": True,
            "cross_run_id_rejected": True,
            "multi_batch_xor_binding_ok": True,
            "mixed_hsaco_rejected": True,
            "default_move_to_processed_ok": True,
            "transient_permission_retry_ok": True,
            "replace_on_improvement_slab_ok": True,
            "ramsey_6of6_non_regression_ok": True,
            "sbox_9of9_dual_ccx_certified_ok": True,
            "aes_linear_auto_splice_and_postpass_ok": True,
            "ramsey_mod_a_dual_ccx_ok": True,
            "ramsey_6of6_best_E": {str(r): rep_r4["ramsey_best"][str(r)]["best_E"] for r in range(6)},
            "sbox_9of9_certified_count": len(sbox_slab_targets),
        }
    finally:
        if tmp_root.exists():
            shutil.rmtree(tmp_root, ignore_errors=True)


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description="Round-4 Slot-2 Async CPU Certifier (`hunts_r3/comb_ckt`).")
    ap.add_argument("--queue-dir", type=Path, default=DEFAULT_QUEUE_DIR)
    ap.add_argument("--const-file", type=Path, default=DEFAULT_CONST_BIN)
    ap.add_argument("--cert-dir", type=Path, default=DEFAULT_CERT_DIR)
    ap.add_argument("--summary-out", type=Path, default=DEFAULT_SUMMARY_OUT)
    ap.add_argument("--run-id", type=str, default="manual")
    ap.add_argument("--stop-file", type=Path, default=None)
    ap.add_argument("--poll-ms", type=int, default=250)
    ap.add_argument("--aes-postpass-trials", type=int, default=4)
    ap.add_argument("--once", action="store_true")
    ap.add_argument("--keep-processed", action="store_true")
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args(argv)

    if args.self_test:
        res = run_self_test(args.const_file)
        print(json.dumps(res, indent=2))
        return 0 if res["verdict"] == "PASS" else 1

    raw_const = _safe_read_bytes(args.const_file)
    const_data = parse_comb_const(raw_const)
    cert = CombCktCertifier(
        const_data=const_data,
        queue_dir=args.queue_dir,
        cert_dir=args.cert_dir,
        summary_out=args.summary_out,
        keep_processed=bool(args.keep_processed),
        run_id=str(args.run_id),
        aes_postpass_trials=int(args.aes_postpass_trials),
    )

    if args.once:
        cert.drain_once()
        cert.certify_final_champions()
        rep = cert.write_summary()
        print(json.dumps(rep, indent=2))
        return 0 if rep["verdict"] == "PASS" else 1

    # Continuous daemon loop until `--stop-file` appears and 0 unacknowledged files remain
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
