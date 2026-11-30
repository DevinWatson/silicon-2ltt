"""Async CPU Certifier Daemon for Round-3 Slot-0 GF(2) Tensor-Rank Harvester (`hunts_r3/tensor_f2`).

Continuously polls `E:\\math-big-bang-v2\\hunts_r3\\queue\\tensor_f2\\*.r2q` (or `--queue-dir`):
  * Verifies every batch file's `R2_ABI_V1` framing & trailing 32-byte official BLAKE3-256;
  * Reassembles multi-chunk `R2CandidateRecord`s into exact `(U, V, W)` matrices (r <= 128)
    and independently verifies `sum_{l=1}^r u_l (x) v_l (x) w_l == <n, m, p>` over GF(2)
    on ALL `(n*m) * (m*p)` basis matrix pairs with `0` errors;
  * Exports human-readable bilinear `.txt` formulas (`M_1 = (a_11 + a_22) * (b_11 + b_22)`, ...);
  * Compiles certified champion discoveries into standalone `O(1)`-code Module-A `SilVM-0`
    `.slab` certificates (`GF2MMR3`, negative canary verified, `axiom_mask = 0x0000`, `caps = 0`,
    `0` dead slices, `0` undischarged `hstep`), dual-verified on opposite AMD L3 CCXs
    (`siv3_check_gcc_o2.exe == siv3.exe` with fresh 128-bit CSPRNG `--nonce`) + 1-bit Zone-A tamper check;
  * Flags `[WORLD_RECORD_BEATEN]` explicitly if ANY shape drops strictly below its pinned
    2025/2026 GF(2) world record (`23, 29, 38, 47, 47, 60, 76, 93`);
  * Uses 40-retry x 25 ms pure-integer Win32 `os.replace` retry (`kernel32.Sleep(25)`) to defeat
    Windows Defender `WinError 5` lock contention.

Strictly pure-integer: ZERO floats, ZERO `/` float division, ZERO `time.perf_counter()`.
"""

from __future__ import annotations

import argparse
import ctypes
import json
import os
import sys
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from bench import mod_a_lib as L  # noqa: E402
import gpu_runtime as GR  # noqa: E402
from units import builder_v3 as B  # noqa: E402
from units import silvm_asm as S  # noqa: E402
from units.complexity.circuit_mod_a import verify_opposite_ccx_parity  # noqa: E402
from hunts_r3.tensor_f2.build_const_r3_f2 import (  # noqa: E402
    DEFAULT_CONST_BIN,
    MASK64,
    R3_F2_NUM_SHAPES,
    hash_scheme_f2,
    parse_r3_f2_const,
    verify_gf2_mm,
)
from hunts_r3.tensor_f2.replay_r3_f2 import (  # noqa: E402
    R2_ABI_MAGIC,
    R2_HUNT_ID_TENSOR_F2,
    R2_PAYLOAD_U64_COUNT,
    R3_F2_TRIPLES_PER_CHUNK,
    cpu_init_state,
    cpu_step_batch,
    read_and_verify_r2q_file,
    reassemble_and_verify_batch_records,
    write_r2q_file,
)
from hunts_r3.tensor_f2.sat_local_reduce_f2 import (  # noqa: E402
    CADICAL_EXE,
    sat_local_reduce_f2,
)

DEFAULT_QUEUE_DIR: Path = Path(r"E:\math-big-bang-v2\hunts_r3\queue\tensor_f2")
DEFAULT_CERT_DIR: Path = Path(r"E:\math-big-bang-v2\hunts_r3\cert\tensor_f2")
DEFAULT_SUMMARY_OUT: Path = DEFAULT_CERT_DIR.joinpath("summary.json")

GF2MMR3_MAGIC: int = 0x4746324D4D523301  # "GF2MMR3\x01"
SILVM_MEM_WORDS: int = 16


def _utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def _sleep_ms(ms: int) -> None:
    if ms <= 0:
        return
    if os.name == "nt":
        ctypes.windll.kernel32.Sleep(ctypes.c_uint32(int(ms)))
    else:
        sec = (int(ms) + 999) // 1000
        if sec > 0:
            time.sleep(sec)


def _atomic_replace(src: Path, dst: Path, max_retries: int = 40, retry_sleep_ms: int = 25) -> None:
    """Windows NTFS/Defender-resilient atomic replace using 40x25ms pure-integer Win32 Sleep retries."""
    last_exc: Optional[BaseException] = None
    for attempt in range(max_retries):
        try:
            os.replace(src, dst)
            return
        except PermissionError as exc:
            last_exc = exc
        except OSError as exc:
            we = exc.winerror if os.name == "nt" else 0
            if we in (5, 32, 33) or exc.errno in (13, 16):
                last_exc = exc
            else:
                raise
        if attempt + 1 < max_retries:
            _sleep_ms(retry_sleep_ms)
    if last_exc is not None:
        raise last_exc


def _safe_read_bytes(path: Path, max_retries: int = 40, retry_sleep_ms: int = 25) -> bytes:
    """Windows NTFS/Defender-resilient file read using 40x25ms pure-integer Win32 Sleep retries."""
    last_exc: Optional[BaseException] = None
    for attempt in range(max_retries):
        try:
            return path.read_bytes()
        except PermissionError as exc:
            last_exc = exc
        except OSError as exc:
            we = exc.winerror if os.name == "nt" else 0
            if we in (5, 32, 33) or exc.errno in (13, 16):
                last_exc = exc
            else:
                raise
        if attempt + 1 < max_retries:
            _sleep_ms(retry_sleep_ms)
    if last_exc is not None:
        raise last_exc
    return path.read_bytes()


def _safe_read_text(path: Path, max_retries: int = 40, retry_sleep_ms: int = 25) -> str:
    return _safe_read_bytes(path, max_retries=max_retries, retry_sleep_ms=retry_sleep_ms).decode("utf-8")


def _atomic_write_text(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.parent.joinpath(f"{path.name}.tmp.{os.getpid()}")
    tmp.write_text(text, encoding="utf-8")
    _atomic_replace(tmp, path)


def _atomic_write_bytes(path: Path, data: bytes) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.parent.joinpath(f"{path.name}.tmp.{os.getpid()}")
    tmp.write_bytes(data)
    _atomic_replace(tmp, path)


def _atomic_write_json(path: Path, obj: Dict[str, Any]) -> None:
    _atomic_write_text(path, json.dumps(obj, indent=2) + "\n")


def _tamper_check_slab(slab_path: Path, zone_a_len: int) -> bool:
    """Flip 1 bit inside Zone A of a temp copy and confirm BOTH C99 and Rust reject it."""
    raw = bytearray(_safe_read_bytes(slab_path))
    if len(raw) < 64 or zone_a_len <= 0:
        return False
    flip_pos = min(len(raw) - 1, 40 + (zone_a_len // 2))
    raw[flip_pos] ^= 1
    tmp_p = slab_path.parent.joinpath(f".tamper_chk_{os.getpid()}.slab")
    try:
        tmp_p.write_bytes(bytes(raw))
        par = verify_opposite_ccx_parity(tmp_p)
        return (par["rc_a"] != 0) and (par["rc_b"] != 0) and (not par["ok"])
    finally:
        if tmp_p.is_file():
            try:
                tmp_p.unlink()
            except OSError:
                pass


# ---------------------------------------------------------------------------
# Human-Readable Bilinear `.txt` Formula Exporter
# ---------------------------------------------------------------------------

def _fmt_mat_sum(mask: int, rows: int, cols: int, prefix: str) -> str:
    terms: List[str] = []
    for r in range(rows):
        for c in range(cols):
            if (mask >> (r * cols + c)) & 1:
                terms.append(f"{prefix}_{r + 1}{c + 1}")
    if not terms:
        return "0"
    if len(terms) == 1:
        return terms[0]
    return "(" + " + ".join(terms) + ")"


def format_bilinear_txt(wit: Dict[str, Any]) -> str:
    n = int(wit["n"])
    m = int(wit["m"])
    p = int(wit["p"])
    rk = int(wit["rank"])
    wr = int(wit["record_rank"])
    sb = int(wit["schoolbook_rank"])
    u_list: Sequence[int] = wit["U"]
    v_list: Sequence[int] = wit["V"]
    w_list: Sequence[int] = wit["W"]

    status = "WORLD_RECORD_BEATEN" if wit["world_record_beaten"] else ("WORLD_RECORD_TIED" if wit["world_record_tied"] else "VERIFIED_IMPROVEMENT")
    lines: List[str] = [
        f"# Round-3 GF(2) Matrix-Multiplication Scheme: <{n}, {m}, {p}> ({wit['shape_name']})",
        f"# Status: {status} | Rank: {rk} | Pinned 2025/2026 F2 Record: {wr} | Schoolbook: {sb}",
        f"# Verified Exact Over GF(2): 0 / {(n * m) * (m * p)} basis-pair errors",
        f"# Provenance: batch_seq={wit['batch_seq']} work_id={wit['work_id']} seed_idx={wit['seed_idx']} step={wit['best_step_idx']}",
        f"# Canonical 128-bit Digest: sig_lo={hex(wit['sig_lo'])} sig_hi={hex(wit['sig_hi'])}",
        "# Scope Notice: Valid strictly over GF(2) (mod 2); lifting to Z is NOT implied.",
        "",
        "# --- Bilinear Products M_1 .. M_r (over GF(2)) ---",
    ]
    for idx in range(rk):
        lhs = _fmt_mat_sum(u_list[idx], n, m, "a")
        rhs = _fmt_mat_sum(v_list[idx], m, p, "b")
        lines.append(f"M_{idx + 1:<3d} = {lhs} * {rhs}")

    lines.append("")
    lines.append("# --- Output Entries c_ij (XOR sums over GF(2)) ---")
    for i in range(n):
        for j in range(p):
            bit = i * p + j
            used = [f"M_{t + 1}" for t in range(rk) if (w_list[t] >> bit) & 1]
            expr = " + ".join(used) if used else "0"
            lines.append(f"c_{i + 1}{j + 1} = {expr}")

    lines.append("")
    lines.append("# --- Raw Hex Bitmasks (u_t, v_t, w_t) ---")
    for idx in range(rk):
        lines.append(f"T_{idx + 1:<3d} = ({hex(u_list[idx])}, {hex(v_list[idx])}, {hex(w_list[idx])})")

    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------
# O(1)-Code Module-A `SilVM-0` Exact GF(2) Matrix-Multiplication Verifier
# ---------------------------------------------------------------------------

_CACHED_SILVM_PROG: Optional[Tuple[int, ...]] = None


def assemble_gf2_mm_silvm_verifier() -> Tuple[int, ...]:
    """Assemble constant O(1)-code SilVM-0 verifier checking exact GF(2) MM on ALL (nm)(mp) basis pairs!

    Input slice `inp`:
      inp[0] = GF2MMR3_MAGIC (0x4746324D4D523301)
      inp[1] = n (1..5), inp[2] = m (1..5), inp[3] = p (1..5), inp[4] = rank (1..128)
      inp[5 + 3*t + 0..2] = (U[t], V[t], W[t]) for t = 0..rank-1

    Halts with `status == 1 (STATUS_HALT_OK)` and `r0 == 1` IFF every triple is nonzero,
    within `(dim_a, dim_b, dim_c)` bit bounds, and for EVERY basis pair `(E_{i,k1}, E_{k2,j})`,
    the XOR sum of `W[t]` over `{t : a in U[t] and b in V[t]}` equals `delta_{k1,k2} * E_{i,j}`!
    """
    global _CACHED_SILVM_PROG
    if _CACHED_SILVM_PROG is not None:
        return _CACHED_SILVM_PROG

    a = S.SilVMAssembler()
    # Memory slots (16 words total):
    M_N, M_M, M_P, M_R, M_END = 0, 1, 2, 3, 4
    M_I, M_K1, M_K2, M_J = 5, 6, 7, 8
    M_ABIT, M_EXP = 9, 10
    M_MA, M_MB, M_MC = 12, 13, 14

    def _st(slot: int, reg: str, tmp: str) -> None:
        a.movi(tmp, slot)
        a.store_mem(tmp, reg)

    def _ld(reg: str, slot: int, tmp: str) -> None:
        a.movi(tmp, slot)
        a.load_mem(reg, tmp)

    # Permanent constants: r14 = 0, r15 = 1
    a.movi("r14", 0)
    a.movi("r15", 1)
    a.movi("r0", 0)

    # Check len_in >= 8
    a.len_in("r1")
    a.movi("r2", 8)
    a.lt("r3", "r1", "r2")
    a.br_if("r3", "fail")

    # Check inp[0] == GF2MMR3_MAGIC
    a.load_in("r1", "r14")
    a.mov64("r2", GF2MMR3_MAGIC, "r3")
    a.eq("r3", "r1", "r2")
    a.eq("r3", "r3", "r14")
    a.br_if("r3", "fail")

    # Load n, m, p, rank -> mem[0..3] and validate 1 <= n,m,p <= 5 and 1 <= rank <= 128
    a.movi("r1", 1); a.load_in("r2", "r1"); _st(M_N, "r2", "r1")
    a.eq("r3", "r2", "r14"); a.br_if("r3", "fail")
    a.movi("r4", 6); a.lt("r3", "r2", "r4"); a.eq("r3", "r3", "r14"); a.br_if("r3", "fail")

    a.movi("r1", 2); a.load_in("r5", "r1"); _st(M_M, "r5", "r1")
    a.eq("r3", "r5", "r14"); a.br_if("r3", "fail")
    a.lt("r3", "r5", "r4"); a.eq("r3", "r3", "r14"); a.br_if("r3", "fail")

    a.movi("r1", 3); a.load_in("r6", "r1"); _st(M_P, "r6", "r1")
    a.eq("r3", "r6", "r14"); a.br_if("r3", "fail")
    a.lt("r3", "r6", "r4"); a.eq("r3", "r3", "r14"); a.br_if("r3", "fail")

    a.movi("r1", 4); a.load_in("r7", "r1"); _st(M_R, "r7", "r1")
    a.eq("r3", "r7", "r14"); a.br_if("r3", "fail")
    a.movi("r4", 129); a.lt("r3", "r7", "r4"); a.eq("r3", "r3", "r14"); a.br_if("r3", "fail")

    # Check len_in == 5 + 3 * rank; store M_END = 5 + 3 * rank
    a.movi("r8", 3)
    a.mul_wide("r9", "r10", "r7", "r8")
    a.movi("r8", 5)
    a.add_carry("r9", "r10", "r9", "r8", "r14")
    _st(M_END, "r9", "r1")
    a.len_in("r11")
    a.eq("r3", "r11", "r9")
    a.eq("r3", "r3", "r14")
    a.br_if("r3", "fail")

    # Compute bitmasks mask_a = (1 << (n*m)) - 1, mask_b = (1 << (m*p)) - 1, mask_c = (1 << (n*p)) - 1
    # r2=n, r5=m, r6=p
    a.mul_wide("r8", "r10", "r2", "r5")
    a.shl("r8", "r15", "r8")
    a.sub_borrow("r8", "r10", "r8", "r15", "r14")
    _st(M_MA, "r8", "r1")

    a.mul_wide("r8", "r10", "r5", "r6")
    a.shl("r8", "r15", "r8")
    a.sub_borrow("r8", "r10", "r8", "r15", "r14")
    _st(M_MB, "r8", "r1")

    a.mul_wide("r8", "r10", "r2", "r6")
    a.shl("r8", "r15", "r8")
    a.sub_borrow("r8", "r10", "r8", "r15", "r14")
    _st(M_MC, "r8", "r1")

    # Validate all rank triples: nonzero and strictly within (mask_a, mask_b, mask_c)
    _ld("r3", M_END, "r1")
    _ld("r10", M_MA, "r1")
    _ld("r11", M_MB, "r1")
    _ld("r12", M_MC, "r1")
    a.movi("r4", 5)
    a.movi("r13", 3)
    a.label("loop_chk_bounds")
    a.load_in("r6", "r4")
    a.eq("r7", "r6", "r14"); a.br_if("r7", "fail")
    a.bit_and("r7", "r6", "r10"); a.eq("r7", "r7", "r6"); a.eq("r7", "r7", "r14"); a.br_if("r7", "fail")

    a.add_carry("r8", "r9", "r4", "r15", "r14")
    a.load_in("r6", "r8")
    a.eq("r7", "r6", "r14"); a.br_if("r7", "fail")
    a.bit_and("r7", "r6", "r11"); a.eq("r7", "r7", "r6"); a.eq("r7", "r7", "r14"); a.br_if("r7", "fail")

    a.add_carry("r8", "r9", "r8", "r15", "r14")
    a.load_in("r6", "r8")
    a.eq("r7", "r6", "r14"); a.br_if("r7", "fail")
    a.bit_and("r7", "r6", "r12"); a.eq("r7", "r7", "r6"); a.eq("r7", "r7", "r14"); a.br_if("r7", "fail")

    a.add_carry("r4", "r9", "r4", "r13", "r14")
    a.lt("r7", "r4", "r3")
    a.br_if("r7", "loop_chk_bounds")

    # Exact verification over ALL basis pairs (i, k1, k2, j):
    _st(M_I, "r14", "r1")
    a.label("loop_i")
    _st(M_K1, "r14", "r1")
    a.label("loop_k1")
    # a_bit = 1 << (i * m + k1)
    _ld("r2", M_I, "r1")
    _ld("r3", M_M, "r1")
    _ld("r4", M_K1, "r1")
    a.mul_wide("r5", "r6", "r2", "r3")
    a.add_carry("r5", "r6", "r5", "r4", "r14")
    a.shl("r5", "r15", "r5")
    _st(M_ABIT, "r5", "r1")

    _st(M_K2, "r14", "r1")
    a.label("loop_k2")
    _st(M_J, "r14", "r1")
    a.label("loop_j")
    # b_bit -> r1 = 1 << (k2 * p + j)
    _ld("r2", M_K2, "r1")
    _ld("r3", M_P, "r1")
    _ld("r4", M_J, "r1")
    a.mul_wide("r5", "r6", "r2", "r3")
    a.add_carry("r5", "r6", "r5", "r4", "r14")
    a.shl("r1", "r15", "r5")  # r1 = b_bit!

    # expected -> M_EXP = (k1 == k2) ? (1 << (i * p + j)) : 0
    _ld("r5", M_I, "r6")
    a.mul_wide("r7", "r8", "r5", "r3")
    a.add_carry("r7", "r8", "r7", "r4", "r14")
    a.shl("r7", "r15", "r7")
    _ld("r5", M_K1, "r6")
    a.eq("r6", "r5", "r2")  # r2 still holds k2!
    a.cmov("r7", "r6", "r7", "r14")
    _st(M_EXP, "r7", "r6")

    # Inner branchless loop over t = 0..rank-1:
    # r1 = b_bit, r2 = a_bit, r3 = end_off, r4 = off(5), r5 = acc(0), r13 = 3
    _ld("r2", M_ABIT, "r6")
    _ld("r3", M_END, "r6")
    a.movi("r4", 5)
    a.movi("r5", 0)
    a.movi("r13", 3)

    a.label("loop_t")
    a.load_in("r6", "r4")
    a.add_carry("r7", "r12", "r4", "r15", "r14")
    a.load_in("r8", "r7")
    a.add_carry("r7", "r12", "r7", "r15", "r14")
    a.load_in("r9", "r7")
    a.bit_and("r6", "r6", "r2")
    a.bit_and("r8", "r8", "r1")
    a.cmov("r10", "r6", "r9", "r14")
    a.cmov("r10", "r8", "r10", "r14")
    a.bit_xor("r5", "r5", "r10")
    a.add_carry("r4", "r12", "r4", "r13", "r14")
    a.lt("r11", "r4", "r3")
    a.br_if("r11", "loop_t")

    # Assert acc == expected
    _ld("r6", M_EXP, "r1")
    a.eq("r7", "r5", "r6")
    a.eq("r7", "r7", "r14")
    a.br_if("r7", "fail")

    # j++ < p
    _ld("r2", M_J, "r1")
    _ld("r3", M_P, "r1")
    a.add_carry("r2", "r6", "r2", "r15", "r14")
    _st(M_J, "r2", "r1")
    a.lt("r7", "r2", "r3")
    a.br_if("r7", "loop_j")

    # k2++ < m
    _ld("r2", M_K2, "r1")
    _ld("r3", M_M, "r1")
    a.add_carry("r2", "r6", "r2", "r15", "r14")
    _st(M_K2, "r2", "r1")
    a.lt("r7", "r2", "r3")
    a.br_if("r7", "loop_k2")

    # k1++ < m
    _ld("r2", M_K1, "r1")
    _ld("r3", M_M, "r1")
    a.add_carry("r2", "r6", "r2", "r15", "r14")
    _st(M_K1, "r2", "r1")
    a.lt("r7", "r2", "r3")
    a.br_if("r7", "loop_k1")

    # i++ < n
    _ld("r2", M_I, "r1")
    _ld("r3", M_N, "r1")
    a.add_carry("r2", "r6", "r2", "r15", "r14")
    _st(M_I, "r2", "r1")
    a.lt("r7", "r2", "r3")
    a.br_if("r7", "loop_i")

    a.movi("r0", 1)
    a.halt()

    a.label("fail")
    a.movi("r0", 0)
    a.halt()

    _CACHED_SILVM_PROG = a.assemble()
    return _CACHED_SILVM_PROG


def certify_gf2_mm_slab(
    out_dir: Path,
    cert_name: str,
    wit: Dict[str, Any],
    run_tamper: bool = True,
) -> Dict[str, Any]:
    """Compile & opposite-CCX dual-verify a standalone Module-A SilVM-0 `.slab` for any <n,m,p> F2 scheme!"""
    t0 = time.perf_counter_ns()
    n = int(wit["n"])
    m = int(wit["m"])
    p = int(wit["p"])
    rk = int(wit["rank"])
    u_list: Sequence[int] = wit["U"]
    v_list: Sequence[int] = wit["V"]
    w_list: Sequence[int] = wit["W"]

    assert verify_gf2_mm(n, m, p, u_list, v_list, w_list) == 0

    prog_w = assemble_gf2_mm_silvm_verifier()
    inp_list: List[int] = [GF2MMR3_MAGIC, n, m, p, rk]
    for t in range(rk):
        inp_list.append(int(u_list[t]) & MASK64)
        inp_list.append(int(v_list[t]) & MASK64)
        inp_list.append(int(w_list[t]) & MASK64)
    inp_words = tuple(inp_list)

    # Exact safe gas budget (plenty of headroom, << 2^30)
    est_steps = 512 + (rk * 32) + ((n * m) * (m * p) * (rk * 16 + 64))
    gas = max(65536, est_steps * 2)

    # 1. Negative canary in reference Python SilVM-0: flip bit 0 of U[0] -> MUST halt with r0 == 0!
    bad_inp = list(inp_words)
    bad_inp[5] ^= 1
    st_bad, _ = S.silvm_exec(prog_w, tuple(bad_inp), S.make_initial_state(mem_words=(0,) * SILVM_MEM_WORDS), gas)
    assert st_bad.status == S.STATUS_HALT_OK and st_bad.regs[0] == 0, "GF2MMR3 negative canary failed!"

    # 2. Compile standalone Module-A `.slab` (`axiom_mask = 0x0000`, `caps = 0`, 0 dead slices, 0 hstep)
    sb = B.SlabBuilder()
    _pr = L.ModAPrelude(sb, include_intz=False)
    prog_e = B.word_slice_lit(prog_w)
    inp_e = B.word_slice_lit(inp_words)
    st0_e = B.mk_vm_state(B.w64_lit(0), B.w64_lit(0), [B.w64_lit(0)] * 16, B.slice_zero(B.w64_lit(SILVM_MEM_WORDS)))
    sf = B.silvm_exec(prog_e, inp_e, st0_e, B.w64_lit(gas))
    sb.add_thm(
        L.and_f(B.idf(B.w64(), B.vm_status(sf), B.w64_lit(1)), B.idf(B.w64(), B.vm_reg(0, sf), B.w64_lit(1))),
        L.pair_f(
            B.idf(B.w64(), B.vm_status(sf), B.w64_lit(1)),
            B.idf(B.w64(), B.vm_reg(0, sf), B.w64_lit(1)),
            B.refl_f(B.w64(), B.w64_lit(1)),
            B.refl_f(B.w64(), B.w64_lit(1)),
        ),
        name=f"r3_f2_mm_{n}x{m}x{p}_rank{rk}",
    )
    built = sb.build()

    out_dir.mkdir(parents=True, exist_ok=True)
    slab_path = out_dir.joinpath(f"{cert_name}.slab")
    _atomic_write_bytes(slab_path, built.slab_bytes)

    # 3. Opposite AMD L3 CCX Dual Parity (`siv3_check_gcc_o2.exe == siv3.exe` with fresh CSPRNG `--nonce`)
    par = verify_opposite_ccx_parity(slab_path)
    steps_used = int(par["vm_steps"]) if par.get("vm_steps") is not None else 0
    tamper_ok = _tamper_check_slab(slab_path, built.zone_a_len) if (par["ok"] and run_tamper) else False
    slab_b3 = GR.blake3_hash(built.slab_bytes).hex()

    return {
        "cert_name": cert_name,
        "slab_name": cert_name,
        "slab_path": str(slab_path),
        "slab_bytes": len(built.slab_bytes),
        "slab_blake3": slab_b3,
        "zone_a_bytes": built.zone_a_len,
        "tidx": int(wit["tidx"]),
        "shape": [n, m, p],
        "rank": rk,
        "record_rank": int(wit["record_rank"]),
        "world_record_beaten": bool(wit["world_record_beaten"]),
        "sig_lo_hex": hex(int(wit["sig_lo"])),
        "sig_hi_hex": hex(int(wit["sig_hi"])),
        "prog_words": len(prog_w),
        "data_words": len(inp_words),
        "silvm_steps": int(steps_used),
        "negative_canary_rejected": True,
        "tamper_1bit_rejected": bool(tamper_ok),
        "dual_ccx_parity": par,
        "cert_wall_ns": time.perf_counter_ns() - t0,
    }


# ---------------------------------------------------------------------------
# Async Queue Certifier Class
# ---------------------------------------------------------------------------

class R3TensorF2Certifier:
    def __init__(
        self,
        queue_dir: Path,
        const_file: Path,
        cert_dir: Path,
        summary_out: Path,
        run_id: str = "manual",
        max_slabs_per_poll: int = 4,
        keep_processed: bool = False,
        enable_sat_polish: bool = True,
        sat_time_budget_ms: int = 2500,
        sat_conflict_budget: int = 8000,
    ) -> None:
        self.queue_dir = queue_dir
        self.const_file = const_file
        self.cert_dir = cert_dir
        self.slab_dir = cert_dir.joinpath("slabs")
        self.formula_dir = cert_dir.joinpath("formulas")
        self.acked_batches_path = cert_dir.joinpath("acked_batches.json")
        self.summary_out = summary_out
        self.run_id = str(run_id)
        self.max_slabs_per_poll = max_slabs_per_poll
        self.keep_processed = keep_processed
        self.enable_sat_polish = bool(enable_sat_polish)
        self.sat_time_budget_ms = max(100, int(sat_time_budget_ms))
        self.sat_conflict_budget = max(100, int(sat_conflict_budget))

        self.started_utc = _utc_now()
        self.t_start_ns = time.perf_counter_ns()
        self.const_data = parse_r3_f2_const(_safe_read_bytes(const_file))

        self.hsaco_blake3: str = ""
        self.batches_verified: int = 0
        self.batches_rejected: int = 0
        self.total_evals_observed: int = 0
        self.total_evals_verified: int = 0
        self.total_hits_observed: int = 0
        self.records_verified: int = 0
        self.records_rejected: int = 0
        self.witnesses_verified: int = 0
        self.unique_schemes: int = 0
        self.verified_digest_xor_lo: int = 0
        self.verified_digest_xor_hi: int = 0
        self.batch_seq_min: Optional[int] = None
        self.batch_seq_max: Optional[int] = None
        self.seen_sigs: set[Tuple[int, int, int]] = set()
        self.acked_batches: set[str] = set()
        self.errors: List[str] = []

        self.best_by_shape: Dict[str, Dict[str, Any]] = {}
        self._best_wit_by_shape: Dict[str, Dict[str, Any]] = {}
        self._wr_wit_queue: List[Tuple[str, Dict[str, Any]]] = []
        self._certified_by_shape: Dict[str, Dict[str, Any]] = {}
        self._sat_polished_sigs: set[Tuple[str, int, int]] = set()
        self.world_records_beaten: List[Dict[str, Any]] = []
        self.formulas_exported: List[str] = []
        self.certified_slabs: List[Dict[str, Any]] = []
        self.certified_slab_keys: set[str] = set()
        self.sat_polishes_attempted: int = 0
        self.sat_reductions_found: int = 0
        self.sat_polish_wall_ns: int = 0
        self.sat_reduction_events: List[Dict[str, Any]] = []
        self.queue_drain_wall_ns: int = 0
        self.slab_cert_wall_ns: int = 0

        self.cert_dir.mkdir(parents=True, exist_ok=True)
        self.slab_dir.mkdir(parents=True, exist_ok=True)
        self.formula_dir.mkdir(parents=True, exist_ok=True)
        self._load_acked_batches()

    def _load_acked_batches(self) -> None:
        if not self.acked_batches_path.is_file():
            return
        try:
            raw = json.loads(_safe_read_text(self.acked_batches_path))
        except Exception as exc:
            self.errors.append(f"acked_batches_corrupt:{exc}")
            return
        if not isinstance(raw, dict):
            self.errors.append("acked_batches_not_object")
            return
        prev_run = str(raw.get("run_id", ""))
        if prev_run and prev_run != self.run_id:
            self.errors.append(f"acked_batches_run_id_mismatch:expected={self.run_id}:got={prev_run}")
            return
        names = raw.get("acked_batches", [])
        if isinstance(names, list):
            for nm in names:
                if isinstance(nm, str) and nm:
                    self.acked_batches.add(nm)

    def _save_acked_batches(self) -> None:
        payload = {
            "schema": "r3_acked_batches_v1",
            "run_id": self.run_id,
            "updated_utc": _utc_now(),
            "acked_count": len(self.acked_batches),
            "acked_batches": sorted(self.acked_batches),
        }
        _atomic_write_json(self.acked_batches_path, payload)

    def pending_r2q_files(self) -> List[Path]:
        if not self.queue_dir.is_dir():
            return []
        return [p for p in sorted(self.queue_dir.glob("*.r2q")) if p.name not in self.acked_batches]

    def pending_r2q_count(self) -> int:
        return len(self.pending_r2q_files())

    def _export_formula_txt(self, wit: Dict[str, Any]) -> str:
        tidx = int(wit["tidx"])
        n, m, p = int(wit["n"]), int(wit["m"]), int(wit["p"])
        rk = int(wit["rank"])
        sig8 = f"{int(wit['sig_lo']) & 0xFFFFFFFF:08x}"
        tag = "WR_BEATEN_" if wit["world_record_beaten"] else ""
        fname = f"{tag}r3_f2_t{tidx}_{n}x{m}x{p}_rank{rk}_{sig8}.txt"
        fpath = self.formula_dir.joinpath(fname)
        _atomic_write_text(fpath, format_bilinear_txt(wit))
        s_path = str(fpath)
        if s_path not in self.formulas_exported:
            self.formulas_exported.append(s_path)
        return s_path

    def process_queue_once(self) -> int:
        pending = self.pending_r2q_files()
        if not pending:
            return 0

        proc_dir = self.queue_dir.joinpath("processed")
        rej_dir = self.queue_dir.joinpath("rejected")
        processed_count = 0
        acked_changed = False
        t_drain0 = time.perf_counter_ns()

        for qpath in pending:
            qname = qpath.name
            try:
                parsed = read_and_verify_r2q_file(qpath)
            except Exception as exc:
                self.batches_rejected += 1
                self.errors.append(f"r2q_reject:{qname}:{exc}")
                self.acked_batches.add(qname)
                acked_changed = True
                if not self.keep_processed:
                    rej_dir.mkdir(parents=True, exist_ok=True)
                    _atomic_replace(qpath, rej_dir.joinpath(qname))
                continue

            hdr = parsed["header"]
            st = parsed["stats"]
            if hdr["hunt_id"] != R2_HUNT_ID_TENSOR_F2 or st["error_code"] != 0:
                self.batches_rejected += 1
                self.errors.append(f"batch_fault:{qname}:hunt={hdr['hunt_id']}:err={st['error_code']}")
                self.acked_batches.add(qname)
                acked_changed = True
                if not self.keep_processed:
                    rej_dir.mkdir(parents=True, exist_ok=True)
                    _atomic_replace(qpath, rej_dir.joinpath(qname))
                continue

            # Fail closed on missing/zero or mixed hsaco_blake3 across batches!
            batch_hsaco = str(hdr.get("hsaco_blake3", "")).lower()
            if len(batch_hsaco) != 64 or batch_hsaco == ("0" * 64):
                self.batches_rejected += 1
                self.errors.append(f"hsaco_invalid:{qname}:got={batch_hsaco}")
                self.acked_batches.add(qname)
                acked_changed = True
                if not self.keep_processed:
                    rej_dir.mkdir(parents=True, exist_ok=True)
                    _atomic_replace(qpath, rej_dir.joinpath(qname))
                continue
            if self.hsaco_blake3 and batch_hsaco != self.hsaco_blake3:
                self.batches_rejected += 1
                self.errors.append(
                    f"hsaco_mismatch:{qname}:expected={self.hsaco_blake3}:got={batch_hsaco}"
                )
                self.acked_batches.add(qname)
                acked_changed = True
                if not self.keep_processed:
                    rej_dir.mkdir(parents=True, exist_ok=True)
                    _atomic_replace(qpath, rej_dir.joinpath(qname))
                continue

            emitted_recs = int(st["records_emitted"])
            if int(hdr["record_count"]) != emitted_recs or len(parsed["records"]) != emitted_recs:
                self.batches_rejected += 1
                self.errors.append(
                    f"record_count_mismatch:{qname}:hdr={hdr['record_count']}:stats={emitted_recs}:len={len(parsed['records'])}"
                )
                self.acked_batches.add(qname)
                acked_changed = True
                if not self.keep_processed:
                    rej_dir.mkdir(parents=True, exist_ok=True)
                    _atomic_replace(qpath, rej_dir.joinpath(qname))
                continue

            wits, errs = reassemble_and_verify_batch_records(parsed["records"], self.const_data)
            chunks_sum = sum(int(w["n_chunks"]) for w in wits)
            if errs or chunks_sum != emitted_recs:
                self.batches_rejected += 1
                self.records_rejected += max(1, len(errs))
                for e in errs[:16]:
                    self.errors.append(f"wit_reject:{qname}:{e}")
                if not errs and chunks_sum != emitted_recs:
                    self.errors.append(f"chunk_sum_mismatch:{qname}:chunks={chunks_sum}:emitted={emitted_recs}")
                self.acked_batches.add(qname)
                acked_changed = True
                if not self.keep_processed:
                    rej_dir.mkdir(parents=True, exist_ok=True)
                    _atomic_replace(qpath, rej_dir.joinpath(qname))
                continue

            if not self.hsaco_blake3:
                self.hsaco_blake3 = batch_hsaco

            self.batches_verified += 1
            batch_evals = int(st["evals_completed"])
            self.total_evals_observed += batch_evals
            self.total_evals_verified += batch_evals
            self.total_hits_observed += int(st["hits_total"])
            self.verified_digest_xor_lo = (self.verified_digest_xor_lo ^ (int(st["digest_xor_lo"]) & MASK64)) & MASK64
            self.verified_digest_xor_hi = (self.verified_digest_xor_hi ^ (int(st["digest_xor_hi"]) & MASK64)) & MASK64
            bseq = int(hdr["batch_seq"])
            if self.batch_seq_min is None or bseq < self.batch_seq_min:
                self.batch_seq_min = bseq
            if self.batch_seq_max is None or bseq > self.batch_seq_max:
                self.batch_seq_max = bseq

            for w in wits:
                self.witnesses_verified += 1
                self.records_verified += int(w["n_chunks"])
                tidx = int(w["tidx"])
                tk = str(tidx)
                sig_key = (tidx, int(w["sig_lo"]), int(w["sig_hi"]))
                is_new_sig = sig_key not in self.seen_sigs
                if is_new_sig:
                    self.seen_sigs.add(sig_key)
                    self.unique_schemes += 1

                if w["world_record_beaten"] and is_new_sig:
                    fpath = self._export_formula_txt(w)
                    wr_ckey = f"WR_r3_f2_t{tidx}_{w['n']}x{w['m']}x{w['p']}_r{w['rank']}_{int(w['sig_lo']) & 0xFFFFFFFF:08x}"
                    self._wr_wit_queue.append((wr_ckey, w))
                    wr_entry = {
                        "flag": "[WORLD_RECORD_BEATEN]",
                        "tidx": tidx,
                        "shape_name": w["shape_name"],
                        "shape": [w["n"], w["m"], w["p"]],
                        "rank": int(w["rank"]),
                        "previous_world_record": int(w["record_rank"]),
                        "sig_lo_hex": hex(w["sig_lo"]),
                        "sig_hi_hex": hex(w["sig_hi"]),
                        "formula_txt": fpath,
                        "batch_seq": int(w["batch_seq"]),
                        "work_id": int(w["work_id"]),
                    }
                    self.world_records_beaten.append(wr_entry)
                    print(
                        f"[WORLD_RECORD_BEATEN] {w['shape_name']} <{w['n']},{w['m']},{w['p']}> "
                        f"rank={w['rank']} < WR={w['record_rank']} sig={hex(w['sig_lo'])} txt={fpath}",
                        flush=True,
                    )

                prev = self.best_by_shape.get(tk)
                if prev is None or int(w["rank"]) < int(prev["rank"]):
                    fpath = self._export_formula_txt(w)
                    self.best_by_shape[tk] = {
                        "tidx": tidx,
                        "shape_name": w["shape_name"],
                        "shape": [w["n"], w["m"], w["p"]],
                        "rank": int(w["rank"]),
                        "record_rank": int(w["record_rank"]),
                        "schoolbook_rank": int(w["schoolbook_rank"]),
                        "world_record_beaten": bool(w["world_record_beaten"]),
                        "world_record_tied": bool(w["world_record_tied"]),
                        "seed_idx": int(w["seed_idx"]),
                        "work_id": int(w["work_id"]),
                        "batch_seq": int(w["batch_seq"]),
                        "sig_lo_hex": hex(w["sig_lo"]),
                        "sig_hi_hex": hex(w["sig_hi"]),
                        "formula_txt": fpath,
                        "slab_name": "",
                        "slab_path": "",
                        "slab_name": "",
                        "slab_path": "",
                        "slab_blake3": "",
                    }
                    tag = "WR_" if w["world_record_beaten"] else ""
                    ckey = f"{tag}r3_f2_t{tidx}_{w['n']}x{w['m']}x{w['p']}_r{w['rank']}"
                    self._best_wit_by_shape[tk] = {"ckey": ckey, "wit": w}

            self.acked_batches.add(qname)
            acked_changed = True
            if not self.keep_processed:
                proc_dir.mkdir(parents=True, exist_ok=True)
                _atomic_replace(qpath, proc_dir.joinpath(qname))
            processed_count += 1

        if acked_changed:
            self._save_acked_batches()
        self.queue_drain_wall_ns += time.perf_counter_ns() - t_drain0

        # Live pass: IMMEDIATELY certify any [WORLD_RECORD_BEATEN] discoveries;
        # defer non-WR global champions to `certify_final_champions()` so early-bird
        # intermediate ranks NEVER saturate a slab cap or stall live queue drain!
        if self._wr_wit_queue:
            t_cert0 = time.perf_counter_ns()
            self._drain_wr_slabs()
            self.slab_cert_wall_ns += time.perf_counter_ns() - t_cert0

        return processed_count

    def _record_shape_slab(self, tk: str, meta: Dict[str, Any]) -> None:
        """Install global-best `.slab` for shape `tk`, replacing any dominated earlier `.slab`."""
        prev = self._certified_by_shape.get(tk)
        if prev is not None and int(meta["rank"]) > int(prev["rank"]):
            return
        if prev is not None and str(prev.get("slab_path", "")) != str(meta.get("slab_path", "")):
            old_p = Path(str(prev["slab_path"]))
            if old_p.is_file():
                try:
                    old_p.unlink()
                except OSError:
                    pass
        self._certified_by_shape[tk] = meta
        self.certified_slab_keys.add(str(meta["cert_name"]))
        if tk in self.best_by_shape and int(self.best_by_shape[tk]["rank"]) == int(meta["rank"]):
            self.best_by_shape[tk]["slab_name"] = str(meta["slab_name"])
            self.best_by_shape[tk]["slab_path"] = str(meta["slab_path"])
            self.best_by_shape[tk]["slab_name"] = str(meta["slab_name"])
            self.best_by_shape[tk]["slab_path"] = str(meta["slab_path"])
            self.best_by_shape[tk]["slab_blake3"] = str(meta["slab_blake3"])
        self.certified_slabs = [
            self._certified_by_shape[k]
            for k in sorted(self._certified_by_shape.keys(), key=int)
        ]

    def _drain_wr_slabs(self) -> int:
        built = 0
        while self._wr_wit_queue:
            wr_ckey, wr_wit = self._wr_wit_queue.pop(0)
            tk = str(int(wr_wit["tidx"]))
            prev = self._certified_by_shape.get(tk)
            if prev is not None and int(wr_wit["rank"]) >= int(prev["rank"]):
                continue
            meta = certify_gf2_mm_slab(self.slab_dir, wr_ckey, wr_wit, run_tamper=True)
            self._record_shape_slab(tk, meta)
            built += 1
        return built

    def _try_sat_polish_shape(self, tk: str) -> bool:
        """Run bounded pure-integer CaDiCaL local sub-tensor rank reduction on shape `tk`'s champion."""
        if not self.enable_sat_polish or not CADICAL_EXE.is_file():
            return False
        entry = self._best_wit_by_shape.get(tk)
        if entry is None:
            return False
        wit = entry["wit"]
        sig_key = (tk, int(wit["sig_lo"]), int(wit["sig_hi"]))
        if sig_key in self._sat_polished_sigs:
            return False
        self._sat_polished_sigs.add(sig_key)

        n, m, p = int(wit["n"]), int(wit["m"]), int(wit["p"])
        old_rk = int(wit["rank"])
        t_sat0 = time.perf_counter_ns()
        self.sat_polishes_attempted += 1
        res = sat_local_reduce_f2(
            n, m, p,
            wit["U"], wit["V"], wit["W"],
            k_min=4,
            k_max=8,
            conflict_budget=self.sat_conflict_budget,
            time_budget_ms=self.sat_time_budget_ms,
            max_subsets_per_pass=32,
            flip_diversify_steps=16,
            seed_u64=int(wit["sig_lo"]) ^ (int(wit["tidx"]) << 48),
            cadical_exe=CADICAL_EXE,
        )
        self.sat_polish_wall_ns += time.perf_counter_ns() - t_sat0
        if not res.get("ok") or not res.get("reduced"):
            return False

        new_u = list(res["U"])
        new_v = list(res["V"])
        new_w = list(res["W"])
        new_rk = len(new_u)
        if new_rk >= old_rk or verify_gf2_mm(n, m, p, new_u, new_v, new_w) != 0:
            self.errors.append(f"sat_polish_verify_fail:t{tk}")
            return False

        new_slo, new_shi = hash_scheme_f2(new_u, new_v, new_w)
        wr = int(wit["record_rank"])
        wr_beaten = bool(new_rk < wr)
        wr_tied = bool(new_rk == wr)
        new_wit = dict(wit)
        new_wit["rank"] = new_rk
        new_wit["U"] = new_u
        new_wit["V"] = new_v
        new_wit["W"] = new_w
        new_wit["sig_lo"] = new_slo
        new_wit["sig_hi"] = new_shi
        new_wit["world_record_beaten"] = wr_beaten
        new_wit["world_record_tied"] = wr_tied

        fpath = self._export_formula_txt(new_wit)
        self._sat_polished_sigs.add((tk, new_slo, new_shi))
        self.sat_reductions_found += 1
        ev = {
            "tidx": int(wit["tidx"]),
            "shape_name": wit["shape_name"],
            "shape": [n, m, p],
            "from_rank": old_rk,
            "to_rank": new_rk,
            "sat_hits": int(res.get("sat_hits", 0)),
            "direct_hits": int(res.get("direct_hits", 0)),
            "sat_calls": int(res.get("sat_calls", 0)),
            "sig_lo_hex": hex(new_slo),
            "sig_hi_hex": hex(new_shi),
            "formula_txt": fpath,
            "world_record_beaten": wr_beaten,
        }
        self.sat_reduction_events.append(ev)

        self.best_by_shape[tk] = {
            "tidx": int(wit["tidx"]),
            "shape_name": wit["shape_name"],
            "shape": [n, m, p],
            "rank": new_rk,
            "record_rank": wr,
            "schoolbook_rank": int(wit["schoolbook_rank"]),
            "world_record_beaten": wr_beaten,
            "world_record_tied": wr_tied,
            "seed_idx": int(wit["seed_idx"]),
            "work_id": int(wit["work_id"]),
            "batch_seq": int(wit["batch_seq"]),
            "sig_lo_hex": hex(new_slo),
            "sig_hi_hex": hex(new_shi),
            "formula_txt": fpath,
            "slab_name": "",
            "slab_path": "",
            "slab_name": "",
            "slab_path": "",
            "slab_blake3": "",
            "sat_reduced_from_rank": old_rk,
        }
        tag = "WR_SAT_" if wr_beaten else "SAT_"
        ckey = f"{tag}r3_f2_t{int(wit['tidx'])}_{n}x{m}x{p}_r{new_rk}"
        self._best_wit_by_shape[tk] = {"ckey": ckey, "wit": new_wit}

        if wr_beaten:
            self.world_records_beaten.append({
                "flag": "[WORLD_RECORD_BEATEN]",
                "tidx": int(wit["tidx"]),
                "shape_name": wit["shape_name"],
                "shape": [n, m, p],
                "rank": new_rk,
                "previous_world_record": wr,
                "sig_lo_hex": hex(new_slo),
                "sig_hi_hex": hex(new_shi),
                "formula_txt": fpath,
                "batch_seq": int(wit["batch_seq"]),
                "work_id": int(wit["work_id"]),
                "source": "cadical_local_sat",
            })
            print(
                f"[WORLD_RECORD_BEATEN][CaDiCaL] {wit['shape_name']} <{n},{m},{p}> "
                f"rank={old_rk}->{new_rk} < WR={wr} sig={hex(new_slo)} txt={fpath}",
                flush=True,
            )
        return True

    def certify_final_champions(self) -> int:
        """Post-drain global-champion graduation: run bounded pure-integer CaDiCaL local
        sub-tensor rank-reduction on each shape's champion, then compile dual-CCX `.slab`
        strictly for the lowest-rank verified scheme of EVERY shape in `best_by_shape`,
        replacing any dominated earlier `.slab` so 100% of `best_by_shape` have `slab_name != ""`.
        """
        t_cert0 = time.perf_counter_ns()
        built_cnt = self._drain_wr_slabs()
        for tk in sorted(self._best_wit_by_shape.keys(), key=int):
            self._try_sat_polish_shape(tk)
            entry = self._best_wit_by_shape[tk]
            wit = entry["wit"]
            ckey = str(entry["ckey"])
            rk = int(wit["rank"])
            sig_lo_h = hex(int(wit["sig_lo"]))
            sig_hi_h = hex(int(wit["sig_hi"]))
            cur = self._certified_by_shape.get(tk)
            if (
                cur is not None
                and int(cur["rank"]) == rk
                and str(cur.get("sig_lo_hex", "")) == sig_lo_h
                and str(cur.get("sig_hi_hex", "")) == sig_hi_h
                and Path(str(cur.get("slab_path", ""))).is_file()
            ):
                if tk in self.best_by_shape:
                    self.best_by_shape[tk]["slab_name"] = str(cur["slab_name"])
                    self.best_by_shape[tk]["slab_path"] = str(cur["slab_path"])
                    self.best_by_shape[tk]["slab_name"] = str(cur["slab_name"])
                    self.best_by_shape[tk]["slab_path"] = str(cur["slab_path"])
                    self.best_by_shape[tk]["slab_blake3"] = str(cur["slab_blake3"])
                continue
            meta = certify_gf2_mm_slab(self.slab_dir, ckey, wit, run_tamper=True)
            self._record_shape_slab(tk, meta)
            built_cnt += 1
        self.slab_cert_wall_ns += time.perf_counter_ns() - t_cert0
        return built_cnt

    def build_summary(self) -> Dict[str, Any]:
        all_slabs_ok = all(
            bool(m["dual_ccx_parity"]["ok"])
            and bool(m["tamper_1bit_rejected"])
            and bool(m["negative_canary_rejected"])
            for m in self.certified_slabs
        )
        verdict = (
            "PASS"
            if (
                self.batches_rejected == 0
                and self.records_rejected == 0
                and all_slabs_ok
                and len(self.errors) == 0
            )
            else "FAIL"
        )
        pending_now = self.pending_r2q_count()
        return {
            "schema": "r3_tensor_f2_cert_summary_v1",
            "verdict": verdict,
            "run_id": self.run_id,
            "hunt_id": R2_HUNT_ID_TENSOR_F2,
            "hunt_name": "tensor_f2",
            "started_utc": self.started_utc,
            "updated_utc": _utc_now(),
            "uptime_ns": time.perf_counter_ns() - self.t_start_ns,
            "const_blake3": self.const_data["blake3"],
            "hsaco_blake3": self.hsaco_blake3,
            "batches_verified": self.batches_verified,
            "total_evals_verified": self.total_evals_verified,
            "total_records_verified": self.records_verified,
            "verified_digest_xor_lo": self.verified_digest_xor_lo,
            "verified_digest_xor_hi": self.verified_digest_xor_hi,
            "batch_seq_min": self.batch_seq_min,
            "batch_seq_max": self.batch_seq_max,
            "acked_batches_count": len(self.acked_batches),
            "pending_r2q_count": pending_now,
            "scope_disclaimer": (
                "All certified bilinear decompositions in hunts_r3/tensor_f2 hold strictly for the "
                "exact finite matrix-multiplication shapes <n, m, p> over GF(2) (mod 2). "
                "GF(2) tensor rank upper bounds do NOT automatically lift to Z, Q, or R."
            ),
            "pinned_2025_2026_f2_records": [
                {
                    "tidx": int(s["tidx"]),
                    "name": s["name"],
                    "shape": [int(s["n"]), int(s["m"]), int(s["p"])],
                    "schoolbook_rank": int(s["schoolbook_rank"]),
                    "record_rank": int(s["record_rank"]),
                    "seed_ranks": list(s["seed_ranks"]),
                }
                for s in self.const_data["shapes"]
            ],
            "totals": {
                "batches_verified": self.batches_verified,
                "batches_rejected": self.batches_rejected,
                "total_evals_observed": self.total_evals_observed,
                "total_evals_verified": self.total_evals_verified,
                "total_hits_observed": self.total_hits_observed,
                "records_verified": self.records_verified,
                "total_records_verified": self.records_verified,
                "records_rejected": self.records_rejected,
                "witnesses_verified": self.witnesses_verified,
                "unique_schemes": self.unique_schemes,
                "verified_digest_xor_lo": self.verified_digest_xor_lo,
                "verified_digest_xor_hi": self.verified_digest_xor_hi,
                "batch_seq_min": self.batch_seq_min,
                "batch_seq_max": self.batch_seq_max,
                "acked_batches_count": len(self.acked_batches),
                "pending_r2q_count": pending_now,
                "world_records_beaten_count": len(self.world_records_beaten),
                "formulas_exported_count": len(self.formulas_exported),
                "certified_slabs_count": len(self.certified_slabs),
                "all_slabs_dual_ccx_ok": all_slabs_ok,
                "all_best_shapes_certified": all(
                    bool(v.get("slab_name")) for v in self.best_by_shape.values()
                ),
                "sat_polishes_attempted": self.sat_polishes_attempted,
                "sat_reductions_found": self.sat_reductions_found,
                "sat_polish_wall_ns": self.sat_polish_wall_ns,
                "queue_drain_wall_ns": self.queue_drain_wall_ns,
                "slab_cert_wall_ns": self.slab_cert_wall_ns,
            },
            "world_records_beaten": self.world_records_beaten,
            "sat_local_reductions": self.sat_reduction_events,
            "best_by_shape": self.best_by_shape,
            "certified_slabs": self.certified_slabs,
            "errors": self.errors,
        }

    def write_summary(self) -> Dict[str, Any]:
        s = self.build_summary()
        _atomic_write_json(self.summary_out, s)
        return s


# ---------------------------------------------------------------------------
# Automated Pure-CPU Regression Self-Test (`--self-test`: P2 #3 + P1 #2)
# ---------------------------------------------------------------------------

def _make_valid_r2q_records_from_scheme(
    const_data: Dict[str, Any],
    tidx: int,
    seed_idx: int,
    u_list: Sequence[int],
    v_list: Sequence[int],
    w_list: Sequence[int],
    batch_seq: int,
    seed_u64: int,
    work_id: int,
) -> List[Dict[str, Any]]:
    sm = const_data["shapes"][tidx]
    rk = len(u_list)
    assert verify_gf2_mm(int(sm["n"]), int(sm["m"]), int(sm["p"]), u_list, v_list, w_list) == 0
    wr = int(sm["record_rank"])
    wr_beaten = 1 if rk < wr else 0
    sig_lo, sig_hi = hash_scheme_f2(u_list, v_list, w_list)
    n_chunks = (rk + R3_F2_TRIPLES_PER_CHUNK - 1) // R3_F2_TRIPLES_PER_CHUNK
    score = (wr_beaten << 40) | ((256 - rk) << 16) | (tidx << 8) | seed_idx
    shape_word = (
        int(sm["dim_a"])
        | (int(sm["dim_b"]) << 8)
        | (int(sm["dim_c"]) << 16)
        | (int(sm["schoolbook_rank"]) << 24)
        | (int(sm["n"]) << 40)
        | (int(sm["m"]) << 48)
        | (int(sm["p"]) << 56)
    ) & MASK64

    recs: List[Dict[str, Any]] = []
    for c in range(n_chunks):
        pl = [0] * R2_PAYLOAD_U64_COUNT
        pl[0] = (
            tidx
            | (rk << 8)
            | (c << 16)
            | (n_chunks << 24)
            | (seed_idx << 32)
            | (0 << 40)
            | (wr << 48)
            | (wr_beaten << 56)
        ) & MASK64
        pl[1] = 0
        t0 = c * R3_F2_TRIPLES_PER_CHUNK
        for g in range(7):
            k0 = t0 + (g << 1)
            k1 = k0 + 1
            u0 = int(u_list[k0]) if k0 < rk else 0
            v0 = int(v_list[k0]) if k0 < rk else 0
            ww0 = int(w_list[k0]) if k0 < rk else 0
            u1 = int(u_list[k1]) if k1 < rk else 0
            v1 = int(v_list[k1]) if k1 < rk else 0
            ww1 = int(w_list[k1]) if k1 < rk else 0
            pl[2 + g * 3 + 0] = (u0 | (v0 << 32)) & MASK64
            pl[2 + g * 3 + 1] = (ww0 | (u1 << 32)) & MASK64
            pl[2 + g * 3 + 2] = (v1 | (ww1 << 32)) & MASK64
        pl[23] = shape_word
        recs.append({
            "seed_u64": seed_u64,
            "batch_seq": batch_seq,
            "work_id": work_id,
            "hunt_id": R2_HUNT_ID_TENSOR_F2,
            "kind_id": 1 + tidx,
            "score_q16": score,
            "secondary_metric": (tidx << 32) | (wr_beaten << 16) | rk,
            "sig_lo": sig_lo,
            "sig_hi": sig_hi,
            "payload_u64": pl,
        })
    return recs


def _make_valid_r2q_records_from_seed(
    const_data: Dict[str, Any],
    tidx: int,
    seed_idx: int,
    batch_seq: int,
    seed_u64: int,
    work_id: int,
) -> List[Dict[str, Any]]:
    sd = const_data["seeds"][tidx][seed_idx]
    rk = int(sd["rank"])
    return _make_valid_r2q_records_from_scheme(
        const_data,
        tidx=tidx,
        seed_idx=seed_idx,
        u_list=[int(x) for x in sd["U"][:rk]],
        v_list=[int(x) for x in sd["V"][:rk]],
        w_list=[int(x) for x in sd["W"][:rk]],
        batch_seq=batch_seq,
        seed_u64=seed_u64,
        work_id=work_id,
    )


def _apply_one_exact_plus(
    u_in: Sequence[int],
    v_in: Sequence[int],
    w_in: Sequence[int],
    i: int,
    j: int,
) -> Tuple[List[int], List[int], List[int]]:
    u = list(u_in)
    v = list(v_in)
    w = list(w_in)
    ui, vi, wi = u[i], v[i], w[i]
    uj, vj, wj = u[j], v[j], w[j]
    u.append(ui)
    v.append(vi ^ vj)
    w.append(wj)
    w[i] = wi ^ wj
    u[j] = ui ^ uj
    return u, v, w


def run_self_test(const_file: Path = DEFAULT_CONST_BIN) -> Dict[str, Any]:
    """Automated regression tests for P2 #3 (--keep-processed idempotency/drain) & P1 #2 (run/HSACO/digest binding)."""
    import shutil

    const_data = parse_r3_f2_const(_safe_read_bytes(const_file))
    tmp_root = Path(r"E:\math-big-bang-v2\hunts_r3").joinpath(f"tmp_cert_f2_selftest_{os.getpid()}")
    if tmp_root.exists():
        shutil.rmtree(tmp_root, ignore_errors=True)

    try:
        hsaco_a = GR.blake3_hash(b"r3_tensor_f2_hsaco_selftest_A")
        hsaco_b = GR.blake3_hash(b"r3_tensor_f2_hsaco_selftest_B")
        dlo_1 = 0x1122334455667788
        dhi_1 = 0x99AABBCCDDEEFF01
        dlo_2 = 0x0F0E0D0C0B0A0908
        dhi_2 = 0x0102030405060708

        # --- Test 1: P2 #3 double-poll with --keep-processed (must count ONCE + reload idempotently) ---
        q1 = tmp_root.joinpath("t1_queue")
        c1 = tmp_root.joinpath("t1_cert")
        s1 = c1.joinpath("summary.json")
        recs1 = _make_valid_r2q_records_from_seed(const_data, tidx=0, seed_idx=0, batch_seq=7, seed_u64=42, work_id=99)
        st1 = {
            "evals_completed": 12345,
            "hits_total": 1,
            "records_emitted": len(recs1),
            "digest_xor_lo": dlo_1,
            "digest_xor_hi": dhi_1,
            "metric_a": 1,
            "metric_b": 4,
            "error_code": 0,
        }
        qfile1 = q1.joinpath("batch_00000007_s0.r2q")
        write_r2q_file(qfile1, R2_HUNT_ID_TENSOR_F2, 0, 0, 42, 7, 0, 1000, 100, 1100, hsaco_a, st1, recs1)

        cert1 = R3TensorF2Certifier(
            q1, const_file, c1, s1, run_id="selftest_keep_1", keep_processed=True, enable_sat_polish=False,
        )
        p1 = cert1.process_queue_once()
        p2 = cert1.process_queue_once()
        cert1.certify_final_champions()
        sum1 = cert1.write_summary()
        assert p1 == 1, f"expected poll1==1, got {p1}"
        assert p2 == 0, f"expected poll2==0, got {p2}"
        assert qfile1.is_file(), "keep_processed must leave .r2q untouched in queue_dir"
        assert cert1.acked_batches_path.is_file(), "acked_batches.json must be persisted"
        assert cert1.pending_r2q_count() == 0, "pending_r2q_count must exclude acked batches"
        assert sum1["verdict"] == "PASS", f"sum1 verdict FAIL: {sum1['errors']}"
        assert sum1["run_id"] == "selftest_keep_1"
        assert sum1["hsaco_blake3"] == hsaco_a.hex()
        assert sum1["batches_verified"] == 1 and sum1["totals"]["batches_verified"] == 1
        assert sum1["total_evals_verified"] == 12345
        assert sum1["total_records_verified"] == len(recs1)
        assert sum1["verified_digest_xor_lo"] == dlo_1
        assert sum1["verified_digest_xor_hi"] == dhi_1
        assert sum1["batch_seq_min"] == 7 and sum1["batch_seq_max"] == 7
        assert sum1["best_by_shape"]["0"]["slab_name"] != ""
        assert sum1["totals"]["all_best_shapes_certified"] is True

        # Reloading with same run_id must NOT re-process the already-acked .r2q file
        cert1_re = R3TensorF2Certifier(q1, const_file, c1, s1, run_id="selftest_keep_1", keep_processed=True)
        assert cert1_re.pending_r2q_count() == 0 and cert1_re.process_queue_once() == 0

        # Reloading with a DIFFERENT run_id on the same cert_dir must fail closed!
        cert1_bad_run = R3TensorF2Certifier(q1, const_file, c1, s1, run_id="other_run_id", keep_processed=True)
        assert cert1_bad_run.build_summary()["verdict"] == "FAIL"

        # --- Test 2: Full daemon shutdown drain with --keep-processed + --stop-file (NO hang!) ---
        q2 = tmp_root.joinpath("t2_queue")
        c2 = tmp_root.joinpath("t2_cert")
        s2 = c2.joinpath("summary.json")
        stop2 = tmp_root.joinpath("stop2.flag")
        write_r2q_file(q2.joinpath("batch_00000007_s0.r2q"), R2_HUNT_ID_TENSOR_F2, 0, 0, 42, 7, 0, 1000, 100, 1100, hsaco_a, st1, recs1)
        recs2 = _make_valid_r2q_records_from_seed(const_data, tidx=0, seed_idx=1, batch_seq=9, seed_u64=42, work_id=100)
        st2 = {
            "evals_completed": 54321,
            "hits_total": 1,
            "records_emitted": len(recs2),
            "digest_xor_lo": dlo_2,
            "digest_xor_hi": dhi_2,
            "metric_a": 1,
            "metric_b": 4,
            "error_code": 0,
        }
        write_r2q_file(q2.joinpath("batch_00000009_s1.r2q"), R2_HUNT_ID_TENSOR_F2, 0, 1, 42, 9, 64, 1200, 200, 1400, hsaco_a, st2, recs2)
        stop2.write_text("stop\n", encoding="utf-8")

        rc2 = main([
            "--queue-dir", str(q2),
            "--const-file", str(const_file),
            "--cert-dir", str(c2),
            "--summary-out", str(s2),
            "--stop-file", str(stop2),
            "--run-id", "selftest_daemon_keep",
            "--poll-ms", "10",
            "--keep-processed",
            "--no-sat-polish",
        ])
        assert rc2 == 0, f"daemon --keep-processed exited rc={rc2}"
        sum2 = json.loads(_safe_read_text(s2))
        assert sum2["verdict"] == "PASS"
        assert sum2["run_id"] == "selftest_daemon_keep"
        assert sum2["batches_verified"] == 2
        assert sum2["total_evals_verified"] == 12345 + 54321
        assert sum2["total_records_verified"] == len(recs1) + len(recs2)
        assert sum2["verified_digest_xor_lo"] == (dlo_1 ^ dlo_2)
        assert sum2["verified_digest_xor_hi"] == (dhi_1 ^ dhi_2)
        assert sum2["batch_seq_min"] == 7 and sum2["batch_seq_max"] == 9
        assert sum2["pending_r2q_count"] == 0
        assert sum2["totals"]["all_slabs_dual_ccx_ok"] is True

        # --- Test 3: Mixed hsaco_blake3 across batches MUST fail closed! ---
        q3 = tmp_root.joinpath("t3_queue")
        c3 = tmp_root.joinpath("t3_cert")
        s3 = c3.joinpath("summary.json")
        write_r2q_file(q3.joinpath("batch_00000001_s0.r2q"), R2_HUNT_ID_TENSOR_F2, 0, 0, 42, 1, 0, 1000, 100, 1100, hsaco_a, st1, recs1)
        write_r2q_file(q3.joinpath("batch_00000002_s0.r2q"), R2_HUNT_ID_TENSOR_F2, 0, 0, 42, 2, 64, 1000, 200, 1200, hsaco_b, st2, recs2)
        cert3 = R3TensorF2Certifier(q3, const_file, c3, s3, run_id="selftest_mixed_hsaco", keep_processed=True)
        cert3.process_queue_once()
        sum3 = cert3.build_summary()
        assert sum3["verdict"] == "FAIL", "mixed hsaco_blake3 MUST fail closed"
        assert sum3["batches_verified"] == 1 and sum3["totals"]["batches_rejected"] == 1
        assert any("hsaco_mismatch" in e for e in sum3["errors"])

        # --- Test 4: Finding #4 regression — rank 51 in batch 1, rank 49 in batch 2 ---
        # Must NOT stop at rank 51 or leave dominated rank-51 in certified_slabs;
        # final certified_slabs MUST certify rank 49 (replacing dominated rank 51)
        # AND certify EVERY shape in best_by_shape even when max_slabs_per_poll=1!
        q4 = tmp_root.joinpath("t4_queue")
        c4 = tmp_root.joinpath("t4_cert")
        s4 = c4.joinpath("summary.json")
        sd_444_49 = const_data["seeds"][3][0]
        assert int(sd_444_49["rank"]) == 49
        u49 = [int(x) for x in sd_444_49["U"][:49]]
        v49 = [int(x) for x in sd_444_49["V"][:49]]
        w49 = [int(x) for x in sd_444_49["W"][:49]]
        # Two exact Kauers-Moosbauer plus moves lift rank 49 -> exact verified rank 51!
        u50, v50, w50 = _apply_one_exact_plus(u49, v49, w49, 0, 1)
        u51, v51, w51 = _apply_one_exact_plus(u50, v50, w50, 2, 3)
        assert len(u51) == 51 and verify_gf2_mm(4, 4, 4, u51, v51, w51) == 0

        recs_b1 = _make_valid_r2q_records_from_scheme(
            const_data, tidx=3, seed_idx=1, u_list=u51, v_list=v51, w_list=w51,
            batch_seq=1, seed_u64=77, work_id=501,
        )
        recs_b2 = (
            _make_valid_r2q_records_from_scheme(
                const_data, tidx=3, seed_idx=0, u_list=u49, v_list=v49, w_list=w49,
                batch_seq=2, seed_u64=77, work_id=502,
            )
            + _make_valid_r2q_records_from_seed(
                const_data, tidx=1, seed_idx=0, batch_seq=2, seed_u64=77, work_id=503,
            )
        )
        st_b1 = {
            "evals_completed": 1000,
            "hits_total": 1,
            "records_emitted": len(recs_b1),
            "digest_xor_lo": dlo_1,
            "digest_xor_hi": dhi_1,
            "metric_a": 1,
            "metric_b": 1,
            "error_code": 0,
        }
        st_b2 = {
            "evals_completed": 2000,
            "hits_total": 2,
            "records_emitted": len(recs_b2),
            "digest_xor_lo": dlo_2,
            "digest_xor_hi": dhi_2,
            "metric_a": 2,
            "metric_b": 2,
            "error_code": 0,
        }
        write_r2q_file(q4.joinpath("batch_00000001_s0.r2q"), R2_HUNT_ID_TENSOR_F2, 0, 0, 77, 1, 0, 1000, 100, 1100, hsaco_a, st_b1, recs_b1)
        cert4 = R3TensorF2Certifier(
            q4, const_file, c4, s4, run_id="selftest_replace_champ",
            max_slabs_per_poll=1, keep_processed=True, enable_sat_polish=False,
        )
        assert cert4.process_queue_once() == 1
        # Simulate an earlier certification pass having already certified rank 51!
        assert cert4.certify_final_champions() == 1
        assert len(cert4.certified_slabs) == 1 and int(cert4.certified_slabs[0]["rank"]) == 51
        old_slab_51 = Path(str(cert4.certified_slabs[0]["slab_path"]))

        # Now batch 2 arrives with improved rank 49 for tidx=3 AND a second shape tidx=1!
        write_r2q_file(q4.joinpath("batch_00000002_s0.r2q"), R2_HUNT_ID_TENSOR_F2, 0, 0, 77, 2, 64, 1000, 200, 1200, hsaco_a, st_b2, recs_b2)
        assert cert4.process_queue_once() == 1
        assert cert4.certify_final_champions() == 2
        sum4 = cert4.write_summary()
        assert sum4["verdict"] == "PASS", f"sum4 verdict FAIL: {sum4['errors']}"
        assert sum4["totals"]["all_best_shapes_certified"] is True
        assert sum4["totals"]["all_slabs_dual_ccx_ok"] is True
        assert len(sum4["best_by_shape"]) == 2
        assert len(sum4["certified_slabs"]) == 2
        assert int(sum4["best_by_shape"]["3"]["rank"]) == 49
        assert sum4["best_by_shape"]["3"]["slab_name"] != ""
        assert sum4["best_by_shape"]["1"]["slab_name"] != ""
        slabs_by_tidx = {int(m["tidx"]): m for m in sum4["certified_slabs"]}
        assert set(slabs_by_tidx.keys()) == {1, 3}
        assert int(slabs_by_tidx[3]["rank"]) == 49, f"Expected rank 49 certified, got {slabs_by_tidx[3]['rank']}"
        assert slabs_by_tidx[3]["slab_name"] == sum4["best_by_shape"]["3"]["slab_name"]
        assert slabs_by_tidx[1]["slab_name"] == sum4["best_by_shape"]["1"]["slab_name"]
        assert not old_slab_51.exists(), "Dominated rank-51 .slab must be replaced cleanly"

        # --- Test 5: End-to-End CaDiCaL Local Sub-Tensor SAT Reduction -> Formula -> Dual-CCX .slab! ---
        # Feed naive <3,3,3> schoolbook (rank 27) into certifier with `enable_sat_polish=True`.
        # `certify_final_champions()` MUST invoke CaDiCaL 2.1.2, strictly drop rank 27 -> <= 26,
        # verify 0 GF(2) errors, export formula .txt, and compile+dual-CCX verify the reduced .slab!
        q5 = tmp_root.joinpath("t5_queue")
        c5 = tmp_root.joinpath("t5_cert")
        s5 = c5.joinpath("summary.json")
        recs_sb27 = _make_valid_r2q_records_from_seed(
            const_data, tidx=0, seed_idx=3, batch_seq=1, seed_u64=555, work_id=777,
        )
        st_sb27 = {
            "evals_completed": 500,
            "hits_total": 1,
            "records_emitted": len(recs_sb27),
            "digest_xor_lo": dlo_1,
            "digest_xor_hi": dhi_1,
            "metric_a": 1,
            "metric_b": 1,
            "error_code": 0,
        }
        write_r2q_file(q5.joinpath("batch_00000001_s0.r2q"), R2_HUNT_ID_TENSOR_F2, 0, 0, 555, 1, 0, 1000, 100, 1100, hsaco_a, st_sb27, recs_sb27)
        cert5 = R3TensorF2Certifier(
            q5, const_file, c5, s5, run_id="selftest_cadical_sat",
            keep_processed=True, enable_sat_polish=True,
            sat_time_budget_ms=4000, sat_conflict_budget=25000,
        )
        assert cert5.process_queue_once() == 1
        assert int(cert5.best_by_shape["0"]["rank"]) == 27
        assert cert5.certify_final_champions() == 1
        sum5 = cert5.write_summary()
        assert sum5["verdict"] == "PASS", f"sum5 verdict FAIL: {sum5['errors']}"
        assert sum5["totals"]["sat_reductions_found"] >= 1, "CaDiCaL SAT polish must reduce schoolbook 27!"
        sat_final_rk = int(sum5["best_by_shape"]["0"]["rank"])
        assert sat_final_rk <= 26, f"Expected SAT rank <= 26, got {sat_final_rk}"
        assert sum5["best_by_shape"]["0"]["slab_name"] != ""
        assert sum5["best_by_shape"]["0"]["slab_name"] == sum5["best_by_shape"]["0"]["slab_name"]
        assert sum5["totals"]["all_slabs_dual_ccx_ok"] is True
        assert sum5["totals"]["all_best_shapes_certified"] is True
        assert int(sum5["certified_slabs"][0]["rank"]) == sat_final_rk

        # --- Test 6: All 8/8 Shapes (t0..t7) Batch-1 Baseline Coverage -> 8/8 Dual-CCX .slab! ---
        q6 = tmp_root.joinpath("t6_queue")
        c6 = tmp_root.joinpath("t6_cert")
        s6 = c6.joinpath("summary.json")
        raw_const = _safe_read_bytes(const_file)
        cfg_b1 = {
            "abi_magic": R2_ABI_MAGIC,
            "hunt_id": R2_HUNT_ID_TENSOR_F2,
            "slot_id": 0,
            "seed_u64": 0x5234463254363838,
            "batch_seq": 1,
            "work_offset": 0,
            "inner_iters": 4,
            "grid_blocks": 1,
            "block_threads": 256,
            "max_out_records": 512,
            "arena_bytes": 17 * 4096,
            "const_bytes": len(raw_const),
            "aux_flags": 0,
        }
        a0_6, _ = cpu_init_state(const_data, dict(cfg_b1, batch_seq=0))
        _a1_6, st6_b1, recs6_b1 = cpu_step_batch(a0_6, const_data, cfg_b1)
        write_r2q_file(q6.joinpath("batch_00000001_s0.r2q"), R2_HUNT_ID_TENSOR_F2, 0, 0, cfg_b1["seed_u64"], 1, 0, 1000, 100, 1100, hsaco_a, st6_b1, recs6_b1)
        cert6 = R3TensorF2Certifier(
            q6, const_file, c6, s6, run_id="selftest_8of8_shapes",
            keep_processed=True, enable_sat_polish=False,
        )
        assert cert6.process_queue_once() == 1
        assert cert6.certify_final_champions() == R3_F2_NUM_SHAPES
        sum6 = cert6.write_summary()
        assert sum6["verdict"] == "PASS", f"sum6 verdict FAIL: {sum6['errors']}"
        assert len(sum6["best_by_shape"]) == R3_F2_NUM_SHAPES, f"Expected 8/8 shapes, got {sorted(sum6['best_by_shape'].keys())}"
        assert len(sum6["certified_slabs"]) == R3_F2_NUM_SHAPES
        assert sum6["totals"]["all_best_shapes_certified"] is True
        assert sum6["totals"]["all_slabs_dual_ccx_ok"] is True

        return {
            "self_test_verdict": "PASS",
            "tests": {
                "keep_processed_double_poll_idempotent": True,
                "keep_processed_reload_idempotent": True,
                "acked_batches_cross_run_id_rejected": True,
                "daemon_keep_processed_clean_shutdown_drain": True,
                "digest_xor_and_seq_binding_exact": True,
                "mixed_hsaco_blake3_fail_closed": True,
                "early_bird_rank51_replaced_by_rank49_global_champion": True,
                "cadical_sat_local_reduction_27_to_reduced_slab": True,
                "cadical_sat_test5_final_rank": sat_final_rk,
                "all_8_of_8_shapes_batch1_baseline_dual_ccx_certified": True,
            },
        }
    finally:
        if tmp_root.exists():
            shutil.rmtree(tmp_root, ignore_errors=True)


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description="Async CPU Certifier Daemon for Round-4 Slot-0 GF(2) Tensor-Rank Harvester")
    ap.add_argument("--queue-dir", type=Path, default=DEFAULT_QUEUE_DIR)
    ap.add_argument("--const-file", type=Path, default=DEFAULT_CONST_BIN)
    ap.add_argument("--cert-dir", type=Path, default=DEFAULT_CERT_DIR)
    ap.add_argument("--summary-out", type=Path, default=DEFAULT_SUMMARY_OUT)
    ap.add_argument("--run-id", type=str, default="manual", help="Run identifier bound into summary.json and acked_batches.json")
    ap.add_argument("--stop-file", type=Path, default=None)
    ap.add_argument("--once", action="store_true", help="Process pending .r2q files once and exit")
    ap.add_argument("--self-test", action="store_true", help="Run automated P2 #3, P1 #2, CaDiCaL SAT & 8/8 regression tests")
    ap.add_argument("--poll-ms", type=int, default=250)
    ap.add_argument("--max-slabs-per-poll", type=int, default=4)
    ap.add_argument("--keep-processed", action="store_true", help="Do not move processed .r2q files (tracked via acked_batches.json)")
    ap.add_argument("--no-sat-polish", action="store_true", help="Disable CaDiCaL local sub-tensor SAT polishing on final champions")
    ap.add_argument("--sat-time-ms", type=int, default=2500, help="Per-shape CaDiCaL SAT time budget in ms during finalization")
    ap.add_argument("--sat-conflicts", type=int, default=8000, help="Per-subset CaDiCaL conflict budget")
    args = ap.parse_args(argv)

    if args.self_test:
        res = run_self_test(const_file=args.const_file)
        print(json.dumps(res, indent=2))
        return 0 if res.get("self_test_verdict") == "PASS" else 1

    cert = R3TensorF2Certifier(
        queue_dir=args.queue_dir,
        const_file=args.const_file,
        cert_dir=args.cert_dir,
        summary_out=args.summary_out,
        run_id=args.run_id,
        max_slabs_per_poll=args.max_slabs_per_poll,
        keep_processed=args.keep_processed,
        enable_sat_polish=(not args.no_sat_polish),
        sat_time_budget_ms=args.sat_time_ms,
        sat_conflict_budget=args.sat_conflicts,
    )

    if args.once:
        cert.process_queue_once()
        cert.certify_final_champions()
        summary = cert.write_summary()
        print(json.dumps(summary, indent=2))
        return 0 if summary["verdict"] == "PASS" else 1

    cert.write_summary()
    while True:
        n_proc = cert.process_queue_once()
        if n_proc > 0:
            cert.write_summary()
        if args.stop_file is not None and args.stop_file.is_file():
            while cert.pending_r2q_count() > 0:
                if cert.process_queue_once() == 0:
                    break
            cert.certify_final_champions()
            summary = cert.write_summary()
            return 0 if summary["verdict"] == "PASS" else 1
        _sleep_ms(args.poll_ms)


if __name__ == "__main__":
    raise SystemExit(main())
