"""Async CPU Certifier, Hybrid CaDiCaL CEGAR Repair & Dual-CCX Slab Compiler (`hunts_r5/ramsey_wr`).

Drains `.r2q` batch files emitted by `r2_harvester.exe` (`hunt_id = 1`, Slot 0, frozen `R2_ABI_V1`),
independently verifies EVERY 1-chunk (`n <= 49`) and 2-chunk (`n > 49`, e.g. `R(5,6)>=59`)
Ramsey candidate record in pure integer arithmetic (`replay_r5_ramsey`), triggers bounded
pure-integer `CaDiCaL 2.1.2` partial-graph CEGAR SAT repair (`sat_repair_ramsey`) on low-energy
global champions, compiles zero-axiom Module-A `SilVM-0` `RAMSEYR3` `.slab` certificates
(`caps = 0`, `axiom_mask = 0x0000`, `0` dead slices) dual-verified `siv3_check_gcc_o2.exe == siv3.exe`
on opposite AMD L3 CCXs (with fresh 128-bit CSPRNG `--nonce`, negative canary, and 1-bit Zone-A
tamper rejection), and writes an atomic zero-float `summary.json` with exact 7-field crypto binding.

Strict Rules:
  * ZERO floating-point literals, types, `/` true division, or `time.monotonic()`.
  * 40-retry x 25 ms Win32 `os.replace` & read retry (`ctypes.windll.kernel32.Sleep(25)`).
  * Honest Scope: Finite Ramsey graphs with `E == 0` prove strictly `R(s, t) >= n + 1`; no claim
    is made toward RH, `P != NP`, or any asymptotic conjecture.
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
from bench import mod_a_lib as L  # noqa: E402
from build_const_r5_ramsey import (  # noqa: E402
    DEFAULT_CONST_BIN,
    MASK64,
    N_TARGETS,
    comp_adj,
    count_cliques_exact,
    pack_upper_tri26,
    parse_r5_ramsey_const,
    validate_graph,
)
from units import builder_v3 as B  # noqa: E402
from units import silvm_asm as S  # noqa: E402
from replay_r5_ramsey import (  # noqa: E402
    ARENA_HEADER_BYTES,
    ARENA_SLOT_BYTES,
    DEFAULT_HSACO_PATH,
    R2_ABI_MAGIC,
    R5_HUNT_ID_RAMSEY,
    make_ramsey_records,
    ramsey_hash_ut26,
    read_and_verify_r2q_file,
    verify_batch_records,
)
from sat_repair_ramsey import (  # noqa: E402
    DEFAULT_CADICAL_BIN,
    make_synthetic_perturbed_r45,
    repair_ramsey_cegar,
)

DEFAULT_QUEUE_DIR: Path = Path(r"E:\math-big-bang-v2\hunts_r5\queue\ramsey_wr")
DEFAULT_CERT_DIR: Path = Path(r"E:\math-big-bang-v2\hunts_r5\cert\ramsey_wr")
DEFAULT_SUMMARY_OUT: Path = Path(r"E:\math-big-bang-v2\hunts_r5\cert\ramsey_wr\summary.json")

C99_BIN: Path = Path(r"E:\math-big-bang-v2\bin\c99\siv3_check_gcc_o2.exe")
RUST_BIN: Path = Path(r"E:\math-big-bang-v2\cargo-target\release\siv3.exe")

MAGIC_RAMSEY_R3: int = 0x52414D5345595233


# ---------------------------------------------------------------------------
# Pure-Integer Win32 Sleep & 40x25ms Atomic File I/O (`WinError 5` Hardened)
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
# Module-A SilVM-0 Exhaustive Ramsey Clique-Freeness Verifier (`RAMSEYR3`)
# ---------------------------------------------------------------------------

def assemble_ramsey_exact_checker() -> Tuple[int, ...]:
    """Assemble O(1)-code SilVM-0 exhaustive bitmask Ramsey verifier (`1 <= n <= 63`, `2 <= s,t <= 12`)."""
    a = S.SilVMAssembler()
    r0 = a.bind("r0", 0)
    r_zero = a.bind("r_zero", 1)
    r_one = a.bind("r_one", 2)
    r_n = a.bind("r_n", 3)
    r_maskn = a.bind("r_maskn", 4)
    r_i = a.bind("r_i", 5)
    r_j = a.bind("r_j", 6)
    r_row = a.bind("r_row", 7)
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

    a.len_in(r_t1)
    a.movi(r_t2, 5)
    a.lt(r_t3, r_t1, r_t2)
    a.br_if(r_t3, "reject")

    a.load_in(r_t1, r_zero)
    a.mov64(r_t2, MAGIC_RAMSEY_R3, r_t3)
    a.eq(r_t3, r_t1, r_t2)
    a.bit_xor(r_t3, r_t3, r_one)
    a.br_if(r_t3, "reject")

    a.load_in(r_n, r_one)
    a.lt(r_t1, r_n, r_one)
    a.br_if(r_t1, "reject")
    a.movi(r_t2, 64)
    a.lt(r_t1, r_n, r_t2)
    a.bit_xor(r_t1, r_t1, r_one)
    a.br_if(r_t1, "reject")

    a.len_in(r_t1)
    a.add_carry(r_t2, r_t3, r_n, r_four, r_zero)
    a.eq(r_t3, r_t1, r_t2)
    a.bit_xor(r_t3, r_t3, r_one)
    a.br_if(r_t3, "reject")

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

    a.shl(r_t1, r_one, r_n)
    a.sub_borrow(r_maskn, r_t2, r_t1, r_one, r_zero)
    a.movi(r_t1, 15)
    a.store_mem(r_t1, r_maskn)

    a.movi(r_i, 0)
    a.label("val_i_loop")
    a.lt(r_t1, r_i, r_n)
    a.bit_xor(r_t1, r_t1, r_one)
    a.br_if(r_t1, "val_done")

    a.add_carry(r_t1, r_t2, r_i, r_four, r_zero)
    a.load_in(r_row, r_t1)

    a.bit_and(r_t1, r_row, r_maskn)
    a.eq(r_t2, r_t1, r_row)
    a.bit_xor(r_t2, r_t2, r_one)
    a.br_if(r_t2, "reject")

    a.shr(r_t1, r_row, r_i)
    a.bit_and(r_t1, r_t1, r_one)
    a.br_if(r_t1, "reject")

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
    a.movi(r_phase, 0)
    a.label("phase_start")
    a.movi(r_t1, 2)
    a.add_carry(r_t1, r_t2, r_t1, r_phase, r_zero)
    a.load_in(r_t2, r_t1)
    a.movi(r_t1, 2)
    a.sub_borrow(r_j, r_t3, r_t2, r_t1, r_zero)

    a.movi(r_i, 0)
    a.store_mem(r_zero, r_maskn)

    a.label("dfs_loop")
    a.load_mem(r_row, r_i)
    a.eq(r_t1, r_row, r_zero)
    a.br_if(r_t1, "dfs_pop")

    a.clz64(r_t1, r_row)
    a.sub_borrow(r_t2, r_t3, r_63, r_t1, r_zero)
    a.shl(r_t3, r_one, r_t2)
    a.bit_xor(r_row, r_row, r_t3)
    a.store_mem(r_i, r_row)

    a.add_carry(r_t4, r_t5, r_t2, r_four, r_zero)
    a.load_in(r_t4, r_t4)
    a.bit_xor(r_t5, r_t4, r_maskn)
    a.cmov(r_t4, r_phase, r_t5, r_t4)
    a.bit_and(r_t1, r_row, r_t4)

    a.eq(r_t2, r_t1, r_zero)
    a.br_if(r_t2, "dfs_loop")

    a.eq(r_t2, r_i, r_j)
    a.br_if(r_t2, "reject")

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


_RAMSEY_PROG_CACHE: Optional[Tuple[int, ...]] = None


def _get_ramsey_prog() -> Tuple[int, ...]:
    global _RAMSEY_PROG_CACHE
    if _RAMSEY_PROG_CACHE is None:
        _RAMSEY_PROG_CACHE = assemble_ramsey_exact_checker()
    return _RAMSEY_PROG_CACHE


def _ramsey_name(tgt: Dict[str, Any]) -> str:
    return f"R({tgt['s']},{tgt['t']})>={int(tgt['n']) + 1}"


def _safe_slug(name: str) -> str:
    out: List[str] = [ch if ch.isalnum() else "_" for ch in name]
    s = "".join(out)
    while "__" in s:
        s = s.replace("__", "_")
    return s.strip("_")


def export_ramsey_txt(
    out_path: Path,
    tgt: Dict[str, Any],
    adj: Sequence[int],
    ks: int,
    kt: int,
    energy: int,
    prov_line: str,
    world_record_beaten: bool,
    source_tag: str = "GPU",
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
    status = (
        "WORLD_RECORD_BEATEN (E==0)"
        if world_record_beaten
        else ("CALIBRATION_E0_PROVED" if (energy == 0 and int(tgt["is_calibration"]) == 1) else "NEAR_MISS")
    )
    lines: List[str] = [
        f"# Round-5 Slot-0 Dedicated Ramsey Witness: {rname}",
        f"# Status: {status} (source={source_tag})",
        f"# Target: ridx={tgt['ridx']} n={n} s={s} t={t} survey_lb={tgt['survey_lb']} survey_ub={tgt['survey_ub']}",
        f"# Exact Counts: #K_{s}(G) = {ks}, #K_{t}(comp(G)) = {kt}, Energy E = {energy}",
        f"# Edges: {len(edges)} / {n * (n - 1) // 2}, Degree range: [{min(degs)}, {max(degs)}]",
        f"# Provenance: {prov_line}",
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

    st_py, steps_py = S.silvm_exec(
        prog_w,
        inp_words,
        S.make_initial_state(mem_words=(0,) * 16),
        S.MAX_SLAB_VM_STEPS,
    )
    if not (st_py.status == S.STATUS_HALT_OK and st_py.regs[0] == 1):
        raise RuntimeError(f"RAMSEYR3 SilVM ref failed on {rname}: {st_py}")
    gas = steps_py + 4096

    # Negative canary: lower s -> s - 1 -> MUST halt with reg[0] == 0!
    bad_inp = list(inp_words)
    bad_inp[2] = max(2, s - 1)
    st_bad, _ = S.silvm_exec(prog_w, bad_inp, S.make_initial_state(mem_words=(0,) * 16), gas)
    if not (st_bad.status == S.STATUS_HALT_OK and st_bad.regs[0] == 0):
        raise RuntimeError(f"RAMSEYR3 negative canary failed to reject s-1 on {rname}: {st_bad}")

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


# ---------------------------------------------------------------------------
# Stateful Round-5 Slot-0 Ramsey Certifier Engine + Hybrid CaDiCaL CEGAR
# ---------------------------------------------------------------------------

class RamseyWrCertifier:
    def __init__(
        self,
        const_data: Dict[str, Any],
        queue_dir: Path,
        cert_dir: Path,
        summary_out: Path,
        *,
        keep_processed: bool = False,
        run_id: str = "manual",
        cadical_bin: Path = DEFAULT_CADICAL_BIN,
        enable_sat_repair: bool = True,
        sat_live_budget_ms: int = 4000,
        sat_final_budget_ms: int = 10000,
        finalize_timeout_sec: int = 300,
        allow_cal_sat_repair: bool = False,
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
        self.keep_processed = bool(keep_processed)
        self.run_id = str(run_id)
        self.cadical_bin = cadical_bin
        self.enable_sat_repair = bool(enable_sat_repair)
        self.sat_live_budget_ms = int(sat_live_budget_ms)
        self.sat_final_budget_ms = int(sat_final_budget_ms)
        self.finalize_timeout_sec = int(finalize_timeout_sec)
        self.allow_cal_sat_repair = bool(allow_cal_sat_repair)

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
        self.sat_probed_sigs: Set[str] = set()
        self.sat_final_probed_sigs: Set[str] = set()

        self.sat_probes_run: int = 0
        self.sat_improved_count: int = 0
        self.sat_repaired_e0_count: int = 0
        self.sat_wall_ms_total: int = 0

        self.ramsey_best: Dict[str, Dict[str, Any]] = {}
        self._best_adj_by_ridx: Dict[int, List[int]] = {}
        self._ramsey_e0_champions: Dict[int, Dict[str, Any]] = {}
        self.world_records_beaten: List[Dict[str, Any]] = []
        self.certified_slabs: List[Dict[str, Any]] = []
        self.slabs: List[Dict[str, Any]] = self.certified_slabs
        self.rejections: List[str] = []

        for tgt in const_data["targets"]:
            self.ramsey_best[str(tgt["ridx"])] = {
                "ridx": int(tgt["ridx"]),
                "name": _ramsey_name(tgt),
                "n": int(tgt["n"]),
                "s": int(tgt["s"]),
                "t": int(tgt["t"]),
                "is_calibration": int(tgt["is_calibration"]),
                "survey_lb": int(tgt["survey_lb"]),
                "survey_ub": int(tgt["survey_ub"]),
                "min_seed_E": int(tgt["min_seed_E"]),
                "best_E": None,
                "best_ks": None,
                "best_kt": None,
                "e0_count": 0,
                "best_sig": "",
                "best_witness_txt": "",
                "best_slab": "",
                "sat_probes_run": 0,
                "sat_repaired_e0": False,
            }

        self._load_acked_batches()

    def _load_acked_batches(self) -> None:
        if not self.acked_path.is_file():
            return
        raw = _safe_read_text(self.acked_path)
        obj, viols = verify_v3.strict_json_loads(raw, self.acked_path.name)
        if viols or not isinstance(obj, dict) or obj.get("schema") != "r5_ramsey_wr_acked_batches_v1":
            raise ValueError(f"Malformed acked_batches.json: {self.acked_path}")
        saved_run_id = str(obj.get("run_id", ""))
        if saved_run_id != self.run_id:
            raise ValueError(
                f"acked_batches.json run_id mismatch: saved={saved_run_id!r} != current={self.run_id!r}"
            )
        self.hsaco_blake3 = str(obj.get("hsaco_blake3", ""))
        batches_obj = obj.get("batches", {})
        if not isinstance(batches_obj, dict):
            raise ValueError(f"Malformed batches map in {self.acked_path}")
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
                if isinstance(sobj.get("ramsey_best"), dict):
                    self.ramsey_best = dict(sobj["ramsey_best"])
                if isinstance(sobj.get("world_records_beaten"), list):
                    self.world_records_beaten = list(sobj["world_records_beaten"])
                saved_slabs = sobj.get("certified_slabs")
                if isinstance(saved_slabs, list):
                    self.certified_slabs = list(saved_slabs)
                    self.slabs = self.certified_slabs
                self.drain_wall_ns_total = int(sobj.get("drain_wall_ns_total", 0))
                self.slab_cert_wall_ns = int(sobj.get("slab_cert_wall_ns", 0))
                self.dominated_slabs_replaced = int(sobj.get("dominated_slabs_replaced", 0))

        if self.champions_state_path.is_file():
            craw = _safe_read_text(self.champions_state_path)
            cobj, cviols = verify_v3.strict_json_loads(craw, self.champions_state_path.name)
            if cviols or not isinstance(cobj, dict) or cobj.get("schema") != "r5_ramsey_wr_champions_v1":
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
            ba_map = cobj.get("best_adj_by_ridx", {})
            if isinstance(ba_map, dict):
                for rk, rv in ba_map.items():
                    if isinstance(rv, list):
                        self._best_adj_by_ridx[int(rk)] = [int(x) for x in rv]

    def _save_acked_batches(self) -> None:
        atomic_write_json(
            self.acked_path,
            {
                "schema": "r5_ramsey_wr_acked_batches_v1",
                "run_id": self.run_id,
                "hsaco_blake3": self.hsaco_blake3,
                "batches": self.acked_batches,
            },
        )

    def _save_champions_state(self) -> None:
        atomic_write_json(
            self.champions_state_path,
            {
                "schema": "r5_ramsey_wr_champions_v1",
                "run_id": self.run_id,
                "ramsey_e0_champions": {str(k): v for k, v in sorted(self._ramsey_e0_champions.items())},
                "best_adj_by_ridx": {str(k): v for k, v in sorted(self._best_adj_by_ridx.items())},
            },
        )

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

    def _certify_ramsey_target(self, ridx: int) -> int:
        cand = self._ramsey_e0_champions.get(ridx)
        if cand is None:
            return 0
        t_cert0 = time.perf_counter_ns()
        tgt = self.const_data["targets"][ridx]
        rname = _ramsey_name(tgt)
        sig8 = str(cand["sig8"])
        is_wr = bool(cand["is_wr"])
        slug = _safe_slug(rname)
        prefix = "RECORD_" if is_wr else "CAL_"
        slab_name = f"{prefix}ramsey_r{ridx}_{slug}_{sig8}.slab"
        slab_path = self.slab_dir.joinpath(slab_name)

        already: Optional[Dict[str, Any]] = None
        for m in self.certified_slabs:
            if m.get("kind") == "RAMSEY_MOD_A_SLAB" and m.get("target") == rname and m.get("slab_name") == slab_name and slab_path.is_file():
                already = m
                break

        newly_built = 0
        if already is not None:
            slab_info = already
            slab_info["champion_roles"] = ["ramsey_e0"]
        else:
            thm_name = f"r5_ramsey_r{ridx}_{slug}_{sig8}"
            slab_info = certify_ramsey_slab(slab_path, tgt, cand["adj"], thm_name)
            slab_info["champion_roles"] = ["ramsey_e0"]
            slab_info["source"] = str(cand.get("source", "GPU"))
            newly_built = 1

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
                        "source": str(cand.get("source", "GPU")),
                        "slab_name": slab_name,
                        "slab_blake3": slab_info["slab_blake3"],
                        "r_n": slab_info["r_n"],
                    }
                )
            if newly_built:
                print(
                    f"[WORLD_RECORD_BEATEN] RAMSEY {rname} (E==0, src={cand.get('source','GPU')}) certified in {slab_name} "
                    f"(r_n={slab_info['r_n']}, steps={slab_info['vm_steps']})",
                    flush=True,
                )

        self.slab_cert_wall_ns += time.perf_counter_ns() - t_cert0
        return newly_built

    def _register_verified_witness(
        self,
        ridx: int,
        adj: Sequence[int],
        ks: int,
        kt: int,
        energy: int,
        prov_line: str,
        source_tag: str,
        *,
        trigger_live_sat: bool,
    ) -> None:
        tgt = self.const_data["targets"][ridx]
        n = int(tgt["n"])
        rname = _ramsey_name(tgt)
        ut26 = pack_upper_tri26(adj, n)
        slo, shi = ramsey_hash_ut26(ridx, ut26)
        sig_hex = f"{slo:016x}{shi:016x}"
        sig8 = sig_hex[:8]
        entry = self.ramsey_best[str(ridx)]

        is_wr = (energy == 0) and (int(tgt["is_calibration"]) == 0)
        if energy == 0:
            entry["e0_count"] = int(entry["e0_count"]) + 1

        prev_e = entry["best_E"]
        improved = (prev_e is None) or (energy < int(prev_e))

        txt_name = str(entry.get("best_witness_txt", ""))
        if improved or is_wr or (energy == 0 and ridx not in self._ramsey_e0_champions):
            slug = _safe_slug(rname)
            txt_name = f"ramsey_r{ridx}_{slug}_E{energy}_{sig8}.txt"
            txt_path = self.witness_dir.joinpath(txt_name)
            export_ramsey_txt(txt_path, tgt, adj, ks, kt, energy, prov_line, is_wr, source_tag=source_tag)
            if improved or (energy == 0 and ridx not in self._ramsey_e0_champions):
                entry["best_E"] = energy
                entry["best_ks"] = ks
                entry["best_kt"] = kt
                entry["best_sig"] = sig_hex
                entry["best_witness_txt"] = txt_name
                self._best_adj_by_ridx[ridx] = [int(x) for x in adj]
                self._save_champions_state()

        if energy == 0:
            if is_wr or (ridx not in self._ramsey_e0_champions):
                self._ramsey_e0_champions[ridx] = {
                    "ridx": ridx,
                    "target": rname,
                    "n": n,
                    "s": int(tgt["s"]),
                    "t": int(tgt["t"]),
                    "is_wr": bool(is_wr),
                    "source": source_tag,
                    "adj": [int(x) for x in adj],
                    "sig8": sig8,
                    "txt_name": txt_name,
                    "slab_name": "",
                }
                self._save_champions_state()
                if is_wr:
                    self._certify_ramsey_target(ridx)
                    self._save_champions_state()
            return

        # Live bounded CaDiCaL CEGAR SAT repair trigger when a new global best reaches E <= 12!
        sat_eligible = (int(tgt["is_calibration"]) == 0) or self.allow_cal_sat_repair
        if (
            trigger_live_sat
            and self.enable_sat_repair
            and sat_eligible
            and improved
            and 0 < energy <= 12
            and sig_hex not in self.sat_probed_sigs
        ):
            self._run_sat_repair_on_champion(ridx, adj, energy, sig_hex, budget_ms=self.sat_live_budget_ms, is_final=False)

    def _run_sat_repair_on_champion(
        self,
        ridx: int,
        adj: Sequence[int],
        cur_E: int,
        sig_hex: str,
        *,
        budget_ms: int,
        is_final: bool,
    ) -> None:
        if budget_ms <= 0 or not self.cadical_bin.is_file():
            return
        if is_final:
            self.sat_final_probed_sigs.add(sig_hex)
        else:
            self.sat_probed_sigs.add(sig_hex)

        tgt = self.const_data["targets"][ridx]
        n = int(tgt["n"])
        s = int(tgt["s"])
        t = int(tgt["t"])
        w_s = int(tgt["w_s"])
        w_t = int(tgt["w_t"])

        res = repair_ramsey_cegar(
            adj,
            n,
            s,
            t,
            w_s=w_s,
            w_t=w_t,
            time_budget_ms=budget_ms,
            max_iters_per_stage=120,
            cadical_bin=self.cadical_bin,
        )
        self.sat_probes_run += 1
        self.sat_wall_ms_total += int(res.get("wall_ms", 0))
        entry = self.ramsey_best[str(ridx)]
        entry["sat_probes_run"] = int(entry.get("sat_probes_run", 0)) + 1

        if bool(res.get("repaired")) and res.get("adj") is not None:
            new_adj = [int(x) for x in res["adj"]]
            validate_graph(new_adj, n)
            v_ks = count_cliques_exact(new_adj, n, s)
            v_kt = count_cliques_exact(comp_adj(new_adj, n), n, t)
            if v_ks == 0 and v_kt == 0:
                self.sat_repaired_e0_count += 1
                self.sat_improved_count += 1
                entry["sat_repaired_e0"] = True
                self._register_verified_witness(
                    ridx,
                    new_adj,
                    0,
                    0,
                    0,
                    prov_line=f"CADICAL_CEGAR_REPAIR from_sig={sig_hex[:16]} init_E={cur_E} iters={res['total_cegar_iters']}",
                    source_tag="SAT_CEGAR_REPAIR",
                    trigger_live_sat=False,
                )
                return

        if bool(res.get("improved")) and res.get("adj") is not None:
            new_adj = [int(x) for x in res["adj"]]
            validate_graph(new_adj, n)
            v_ks = count_cliques_exact(new_adj, n, s)
            v_kt = count_cliques_exact(comp_adj(new_adj, n), n, t)
            v_e = w_s * v_ks + w_t * v_kt
            if v_e < cur_E:
                self.sat_improved_count += 1
                self._register_verified_witness(
                    ridx,
                    new_adj,
                    v_ks,
                    v_kt,
                    v_e,
                    prov_line=f"CADICAL_CEGAR_IMPROVED from_sig={sig_hex[:16]} init_E={cur_E} iters={res['total_cegar_iters']}",
                    source_tag="SAT_CEGAR_IMPROVED",
                    trigger_live_sat=False,
                )

    def certify_final_champions(self) -> int:
        """Run bounded final CaDiCaL CEGAR pass on low-E champions, then dual-CCX certify all E==0 `.slab`s."""
        if self.enable_sat_repair and self.sat_final_budget_ms > 0 and self.cadical_bin.is_file():
            # Respect overall finalize_timeout_sec (reserve at least half for dual-CCX `.slab` builds)
            sat_cap_ns = max(5, self.finalize_timeout_sec // 2) * 1_000_000_000
            t_sat_start = time.monotonic_ns()
            for ridx in range(N_TARGETS):
                if (time.monotonic_ns() - t_sat_start) >= sat_cap_ns:
                    break
                tgt = self.const_data["targets"][ridx]
                sat_eligible = (int(tgt["is_calibration"]) == 0) or self.allow_cal_sat_repair
                if not sat_eligible:
                    continue
                entry = self.ramsey_best[str(ridx)]
                be = entry.get("best_E")
                if be is None or int(be) <= 0:
                    continue
                thresh = 15 if int(tgt["s"]) == 3 else 25
                if int(be) > thresh:
                    continue
                adj = self._best_adj_by_ridx.get(ridx)
                sig_hex = str(entry.get("best_sig", ""))
                if adj is None or not sig_hex or sig_hex in self.sat_final_probed_sigs:
                    continue
                rem_ms = (sat_cap_ns - (time.monotonic_ns() - t_sat_start)) // 1_000_000
                budget_here = min(self.sat_final_budget_ms, max(0, rem_ms))
                if budget_here >= 500:
                    self._run_sat_repair_on_champion(
                        ridx, adj, int(be), sig_hex, budget_ms=budget_here, is_final=True
                    )

        newly_built = 0
        for ridx in sorted(self._ramsey_e0_champions.keys()):
            newly_built += self._certify_ramsey_target(ridx)
        if self._ramsey_e0_champions or self._best_adj_by_ridx:
            self._save_champions_state()
        return newly_built

    def process_r2q_file(self, qpath: Path) -> bool:
        if qpath.name in self.acked_batches or qpath.name in self.failed_batches:
            return False
        t0 = time.perf_counter_ns()
        try:
            hdr, stats, recs, _digest_hex = read_and_verify_r2q_file(qpath)
            if int(hdr["hunt_id"]) != R5_HUNT_ID_RAMSEY:
                raise ValueError(f"Wrong hunt_id {hdr['hunt_id']} != {R5_HUNT_ID_RAMSEY}")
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

        # Fail-closed verification of ALL 1-chunk & 2-chunk records in the batch
        verified_pairs, batch_errs = verify_batch_records(recs, self.const_data)
        if batch_errs:
            self.records_rejected += len(batch_errs)
            self.batches_rejected += 1
            self.failed_batches.add(qpath.name)
            for err in batch_errs[:8]:
                self.rejections.append(f"REC:{qpath.name}:{err}")
            return False

        for rec, info in verified_pairs:
            sig_key = f"{info['ridx']}:{rec['sig_lo']:016x}:{rec['sig_hi']:016x}:{info['energy']}"
            if sig_key in self.seen_sigs:
                continue
            self.seen_sigs.add(sig_key)
            prov = (
                f"seed_u64=0x{rec['seed_u64']:016x} batch_seq={rec['batch_seq']} "
                f"work_id={rec['work_id']} chunks={info['chunk_count']} "
                f"sig={rec['sig_lo']:016x}{rec['sig_hi']:016x}"
            )
            self._register_verified_witness(
                int(info["ridx"]),
                info["adj"],
                int(info["ks"]),
                int(info["kt"]),
                int(info["energy"]),
                prov_line=prov,
                source_tag="GPU",
                trigger_live_sat=True,
            )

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
            _safe_replace(qpath, self.processed_dir.joinpath(qpath.name))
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
            "schema": "r5_ramsey_wr_cert_summary_v1",
            "hunt_id": R5_HUNT_ID_RAMSEY,
            "hunt_name": "ramsey_wr",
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
            "sat_repair_stats": {
                "enabled": self.enable_sat_repair,
                "probes_run": self.sat_probes_run,
                "improved_count": self.sat_improved_count,
                "repaired_e0_count": self.sat_repaired_e0_count,
                "wall_ms_total": self.sat_wall_ms_total,
            },
            "ramsey_best": self.ramsey_best,
            "world_records_beaten": self.world_records_beaten,
            "certified_slabs_count": len(self.certified_slabs),
            "certified_slabs": self.certified_slabs,
            "slabs_certified_count": len(self.certified_slabs),
            "slabs": self.certified_slabs,
            "rejections": self.rejections[:32],
            "honest_scope": (
                "Finite Ramsey graphs with E==0 prove strictly R(s,t) >= n+1; "
                "near-miss low-E graphs are search checkpoints only. No claim is made "
                "toward RH, P!=NP, or any asymptotic conjecture."
            ),
        }

    def write_summary(self) -> Dict[str, Any]:
        rep = self.build_summary()
        atomic_write_json(self.summary_out, rep)
        return rep


# ---------------------------------------------------------------------------
# Comprehensive Offline Self-Test (`--self-test`, Dual-CCX + CEGAR + 2-Chunk)
# ---------------------------------------------------------------------------

def run_self_test(const_file: Path = DEFAULT_CONST_BIN) -> Dict[str, Any]:
    from replay_r5_ramsey import (
        _safe_read_bytes as replay_safe_read_bytes,
        cpu_r2_init_state,
        cpu_r2_step_batch,
        write_r2q_file,
    )

    raw_const = _safe_read_bytes(const_file)
    const_data = parse_r5_ramsey_const(raw_const)

    tmp_root = Path(r"E:\math-big-bang-v2\hunts_r5\tmp_selftest_ramsey_wr")
    if tmp_root.exists():
        shutil.rmtree(tmp_root, ignore_errors=True)
    tmp_root.mkdir(parents=True, exist_ok=True)

    try:
        hsaco_a = bytes.fromhex("aa" * 32)
        hsaco_b = bytes.fromhex("bb" * 32)

        # Test 1: `--keep-processed` double-poll idempotence + 2-chunk n=58 R(5,6)>=59 record!
        q1 = tmp_root.joinpath("q_keep")
        c1 = tmp_root.joinpath("c_keep")
        s1 = c1.joinpath("summary.json")
        q1.mkdir(parents=True, exist_ok=True)

        cfg_dummy = {"seed_u64": 0x5235544553543031, "batch_seq": 1}
        tgt58 = const_data["targets"][2]
        sd58 = const_data["seeds"][2][0]
        from build_const_r5_ramsey import unpack_upper_tri26
        adj58 = unpack_upper_tri26(sd58["upper_tri"], 58)
        recs58 = make_ramsey_records(
            cfg_dummy, 16, tgt58, sd58["init_ks"], sd58["init_kt"], sd58["init_E"], 0, 0, 0, 1, 2, adj58
        )
        assert len(recs58) == 2

        xlo1, xhi1 = 0x1122334455667788, 0x8877665544332211
        st1 = {
            "evals_completed": 12345,
            "hits_total": 1,
            "records_emitted": 2,
            "digest_xor_lo": xlo1,
            "digest_xor_hi": xhi1,
            "metric_a": 999391,
            "metric_b": 0,
            "error_code": 0,
        }
        f1 = q1.joinpath("batch_00000001_s0.r2q")
        write_r2q_file(
            f1,
            hunt_id=R5_HUNT_ID_RAMSEY,
            slot_id=0,
            stream_idx=0,
            seed_u64=0x5235544553543031,
            batch_seq=1,
            work_offset=0,
            kernel_wall_ns=1000,
            dispatch_start_ns=0,
            dispatch_end_ns=1000,
            hsaco_blake3=hsaco_a,
            stats=st1,
            records=recs58,
        )

        cert = RamseyWrCertifier(
            const_data, q1, c1, s1, keep_processed=True, run_id="st_r5_run_1", enable_sat_repair=False
        )
        n1 = cert.drain_once()
        n2 = cert.drain_once()
        rep1 = cert.build_summary()
        assert n1 == 1 and n2 == 0 and f1.is_file() and cert.pending_count() == 0
        assert rep1["verdict"] == "PASS"
        assert rep1["batches_verified"] == 1
        assert rep1["total_evals_verified"] == 12345
        assert rep1["total_records_verified"] == 2
        assert rep1["verified_digest_xor_lo"] == xlo1 and rep1["verified_digest_xor_hi"] == xhi1
        assert rep1["hsaco_blake3"] == ("aa" * 32)
        assert rep1["ramsey_best"]["2"]["best_E"] == int(sd58["init_E"])

        # Test 2: CLI daemon shutdown drain with `--const-bin` alias + `--hsaco` + `--finalize-timeout-sec` + `--stop-file`!
        stop_f = tmp_root.joinpath("stop.flag")
        atomic_write_text(stop_f, "stop\n")
        rc_daemon = main(
            [
                "--queue-dir", str(q1),
                "--const-bin", str(const_file),
                "--hsaco", str(DEFAULT_HSACO_PATH),
                "--cert-dir", str(c1),
                "--summary-out", str(s1),
                "--run-id", "st_r5_run_1",
                "--keep-processed",
                "--stop-file", str(stop_f),
                "--poll-ms", "10",
                "--finalize-timeout-sec", "60",
                "--no-sat-repair",
            ]
        )
        assert rc_daemon == 0, rc_daemon
        rep_d, vj_d = verify_v3.strict_json_loads(_safe_read_text(s1), s1.name)
        assert not vj_d and isinstance(rep_d, dict) and rep_d["verdict"] == "PASS"
        assert rep_d["batches_verified"] == 1 and rep_d["total_records_verified"] == 2

        # Test 3: Cross-run_id reuse MUST fail closed!
        cross_run_rejected = False
        try:
            RamseyWrCertifier(const_data, q1, c1, s1, keep_processed=True, run_id="st_r5_DIFFERENT")
        except ValueError:
            cross_run_rejected = True
        assert cross_run_rejected

        # Test 4: Multi-batch XOR accumulation + MIXED_HSACO_BLAKE3 fail-closed rejection!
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
            hunt_id=R5_HUNT_ID_RAMSEY, slot_id=0, stream_idx=1,
            seed_u64=0x5235544553543031, batch_seq=2, work_offset=100,
            kernel_wall_ns=1000, dispatch_start_ns=1000, dispatch_end_ns=2000,
            hsaco_blake3=hsaco_a, stats=st2, records=[],
        )
        assert cert.drain_once() == 1
        rep2 = cert.build_summary()
        assert rep2["verdict"] == "PASS" and rep2["batches_verified"] == 2
        assert rep2["verified_digest_xor_lo"] == (xlo1 ^ xlo2)
        assert rep2["verified_digest_xor_hi"] == (xhi1 ^ xhi2)

        write_r2q_file(
            q1.joinpath("batch_00000003_s0.r2q"),
            hunt_id=R5_HUNT_ID_RAMSEY, slot_id=0, stream_idx=0,
            seed_u64=0x5235544553543031, batch_seq=3, work_offset=200,
            kernel_wall_ns=1000, dispatch_start_ns=2000, dispatch_end_ns=3000,
            hsaco_blake3=hsaco_b, stats=st2, records=[],
        )
        assert cert.drain_once() == 0
        rep3 = cert.build_summary()
        assert rep3["verdict"] == "FAIL" and rep3["batches_rejected"] == 1
        assert any("MIXED_HSACO_BLAKE3" in r for r in rep3["rejections"])

        # Test 5: Default mode moves verified `.r2q` to `queue_dir/processed/` + transient PermissionError retry!
        q2 = tmp_root.joinpath("q_move")
        c2 = tmp_root.joinpath("c_move")
        s2 = c2.joinpath("summary.json")
        q2.mkdir(parents=True, exist_ok=True)
        fm = q2.joinpath("batch_00000001_s0.r2q")
        write_r2q_file(
            fm, hunt_id=R5_HUNT_ID_RAMSEY, slot_id=0, stream_idx=0,
            seed_u64=0x5235544553543031, batch_seq=1, work_offset=0,
            kernel_wall_ns=1000, dispatch_start_ns=0, dispatch_end_ns=1000,
            hsaco_blake3=hsaco_a, stats=st2, records=[],
        )
        cert_m = RamseyWrCertifier(const_data, q2, c2, s2, keep_processed=False, run_id="st_r5_move", enable_sat_repair=False)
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
                    raise PermissionError(13, "Simulated Defender transient lock", str(self._p))
                return self._p.read_bytes()

        p_ref = q2.joinpath("processed", fm.name)
        tp1 = _TransientPermPath(p_ref, 2)
        b1 = replay_safe_read_bytes(tp1)  # type: ignore[arg-type]
        tp2 = _TransientPermPath(p_ref, 2)
        b2 = _safe_read_bytes(tp2)  # type: ignore[arg-type]
        assert tp1.calls == 3 and tp2.calls == 3 and b1 == b2

        # Test 6: Orphan 2-chunk `.r2q` rejected fail-closed!
        q_orph = tmp_root.joinpath("q_orph")
        c_orph = tmp_root.joinpath("c_orph")
        s_orph = c_orph.joinpath("summary.json")
        q_orph.mkdir(parents=True, exist_ok=True)
        write_r2q_file(
            q_orph.joinpath("batch_00000001_s0.r2q"),
            hunt_id=R5_HUNT_ID_RAMSEY, slot_id=0, stream_idx=0,
            seed_u64=0x5235544553543031, batch_seq=1, work_offset=0,
            kernel_wall_ns=1000, dispatch_start_ns=0, dispatch_end_ns=1000,
            hsaco_blake3=hsaco_a,
            stats=dict(st1, records_emitted=1),
            records=[recs58[0]],  # Missing Chunk 1!
        )
        cert_o = RamseyWrCertifier(const_data, q_orph, c_orph, s_orph, run_id="st_r5_orph", enable_sat_repair=False)
        assert cert_o.drain_once() == 0
        rep_o = cert_o.build_summary()
        assert rep_o["verdict"] == "FAIL" and rep_o["batches_rejected"] == 1
        assert any("pair_orphan" in r for r in rep_o["rejections"])

        # Test 7: End-to-End 6/6 Target CPU Replay -> Certifier (ZERO seed regression + 2-chunk R(5,6)>=59!)
        grid_b = 6
        blk_t = 256
        cfg_r5: Dict[str, Any] = {
            "abi_magic": R2_ABI_MAGIC,
            "hunt_id": R5_HUNT_ID_RAMSEY,
            "slot_id": 0,
            "seed_u64": 0x5235434552545354,
            "batch_seq": 0,
            "work_offset": 0,
            "inner_iters": 1,
            "grid_blocks": grid_b,
            "block_threads": blk_t,
            "max_out_records": 128,
            "arena_bytes": ARENA_HEADER_BYTES + grid_b * 8 * ARENA_SLOT_BYTES,
            "const_bytes": len(raw_const),
            "aux_flags": 0,
        }
        r5_arena, _ = cpu_r2_init_state(const_data, cfg_r5)
        st_r5_1, recs_r5_1 = cpu_r2_step_batch(r5_arena, const_data, dict(cfg_r5, batch_seq=1, inner_iters=1))
        st_r5_2, recs_r5_2 = cpu_r2_step_batch(r5_arena, const_data, dict(cfg_r5, batch_seq=2, inner_iters=1))

        q_r5 = tmp_root.joinpath("q_r5_full")
        c_r5 = tmp_root.joinpath("c_r5_full")
        s_r5 = c_r5.joinpath("summary.json")
        q_r5.mkdir(parents=True, exist_ok=True)
        write_r2q_file(
            q_r5.joinpath("batch_00000001_s0.r2q"),
            hunt_id=R5_HUNT_ID_RAMSEY, slot_id=0, stream_idx=0,
            seed_u64=cfg_r5["seed_u64"], batch_seq=1, work_offset=0,
            kernel_wall_ns=5000, dispatch_start_ns=0, dispatch_end_ns=5000,
            hsaco_blake3=hsaco_a, stats=st_r5_1, records=recs_r5_1,
        )
        write_r2q_file(
            q_r5.joinpath("batch_00000002_s1.r2q"),
            hunt_id=R5_HUNT_ID_RAMSEY, slot_id=0, stream_idx=1,
            seed_u64=cfg_r5["seed_u64"], batch_seq=2, work_offset=1000,
            kernel_wall_ns=5000, dispatch_start_ns=5000, dispatch_end_ns=10000,
            hsaco_blake3=hsaco_a, stats=st_r5_2, records=recs_r5_2,
        )
        cert_r5 = RamseyWrCertifier(
            const_data, q_r5, c_r5, s_r5, run_id="st_r5_full", enable_sat_repair=False
        )
        assert cert_r5.drain_once() == 2
        cert_r5.certify_final_champions()
        rep_r5 = cert_r5.write_summary()
        assert rep_r5["verdict"] == "PASS" and rep_r5["batches_verified"] == 2 and rep_r5["records_rejected"] == 0
        for ridx in range(N_TARGETS):
            rb = rep_r5["ramsey_best"][str(ridx)]
            min_se = int(const_data["targets"][ridx]["min_seed_E"])
            assert rb["best_E"] is not None, f"Missing target ridx={ridx}"
            assert int(rb["best_E"]) <= min_se, f"Regression ridx={ridx}: {rb['best_E']} > {min_se}"
        assert int(rep_r5["ramsey_best"]["0"]["best_E"]) <= 9
        assert int(rep_r5["ramsey_best"]["1"]["best_E"]) <= 37
        assert int(rep_r5["ramsey_best"]["2"]["best_E"]) <= 609
        assert int(rep_r5["ramsey_best"]["3"]["best_E"]) <= 47
        assert int(rep_r5["ramsey_best"]["4"]["best_E"]) <= 38

        # Test 8: Hybrid CaDiCaL CEGAR SAT Repair (E>=3 -> E=0) -> Dual-CCX `RAMSEYR3` `.slab`!
        # Feed a synthetic perturbed E>=3 R(4,5)>=25 record into a certifier with live SAT repair enabled;
        # CaDiCaL MUST repair it to E=0 and `certify_final_champions()` MUST compile a dual-CCX `C99 == Rust`
        # zero-axiom `.slab` with negative canary + 1-bit Zone-A tamper rejection!
        q_sat = tmp_root.joinpath("q_sat_e0")
        c_sat = tmp_root.joinpath("c_sat_e0")
        s_sat = c_sat.joinpath("summary.json")
        q_sat.mkdir(parents=True, exist_ok=True)
        pert_adj, p_ks, p_kt, p_e = make_synthetic_perturbed_r45()
        tgt_cal = const_data["targets"][5]
        recs_pert = make_ramsey_records(
            {"seed_u64": 0x5235534154544553, "batch_seq": 1},
            42, tgt_cal, p_ks, p_kt, p_e, 10, 0, 0, 1, 2, pert_adj,
        )
        write_r2q_file(
            q_sat.joinpath("batch_00000001_s0.r2q"),
            hunt_id=R5_HUNT_ID_RAMSEY, slot_id=0, stream_idx=0,
            seed_u64=0x5235534154544553, batch_seq=1, work_offset=0,
            kernel_wall_ns=1000, dispatch_start_ns=0, dispatch_end_ns=1000,
            hsaco_blake3=hsaco_a,
            stats={
                "evals_completed": 512,
                "hits_total": 1,
                "records_emitted": len(recs_pert),
                "digest_xor_lo": 0xAAAA,
                "digest_xor_hi": 0xBBBB,
                "metric_a": 999996,
                "metric_b": 0,
                "error_code": 0,
            },
            records=recs_pert,
        )
        cert_sat = RamseyWrCertifier(
            const_data,
            q_sat,
            c_sat,
            s_sat,
            run_id="st_r5_sat_slab",
            enable_sat_repair=True,
            sat_live_budget_ms=8000,
            sat_final_budget_ms=4000,
            allow_cal_sat_repair=True,
        )
        assert cert_sat.drain_once() == 1
        assert cert_sat.certify_final_champions() == 1
        rep_sat = cert_sat.write_summary()
        assert rep_sat["verdict"] == "PASS"
        assert rep_sat["sat_repair_stats"]["repaired_e0_count"] == 1
        assert rep_sat["ramsey_best"]["5"]["best_E"] == 0
        assert rep_sat["ramsey_best"]["5"]["sat_repaired_e0"] is True
        assert rep_sat["certified_slabs_count"] == 1
        slab_m = rep_sat["certified_slabs"][0]
        assert slab_m["parity_ok"] is True and slab_m["tamper_rejected"] is True and slab_m["canary_rejected"] is True
        assert slab_m["target"] == "R(4,5)>=25"
        assert c_sat.joinpath("slabs", str(slab_m["slab_name"])).is_file()

        # Verify summary JSON is strictly zero-float!
        _, jv_sat = verify_v3.scan_json_file(s_sat, s_sat.name)
        assert not jv_sat, jv_sat

        return {
            "schema": "r5_ramsey_wr_cert_selftest_v1",
            "verdict": "PASS",
            "checks_passed": 9,
            "checks_total": 9,
            "keep_processed_double_poll_ok": True,
            "cli_const_bin_and_daemon_shutdown_ok": True,
            "cross_run_id_rejected": True,
            "multi_batch_xor_and_mixed_hsaco_ok": True,
            "move_to_processed_and_retry_ok": True,
            "two_chunk_orphan_rejected": True,
            "ramsey_6of6_non_regression_ok": True,
            "sat_cegar_r45_repair_to_e0_ok": True,
            "ramsey_mod_a_dual_ccx_slab_ok": True,
            "ramsey_6of6_best_E": {str(r): rep_r5["ramsey_best"][str(r)]["best_E"] for r in range(N_TARGETS)},
            "r45_sat_repaired_slab": {
                "slab_name": slab_m["slab_name"],
                "slab_bytes": slab_m["slab_bytes"],
                "vm_steps": slab_m["vm_steps"],
                "r_n": slab_m["r_n"],
                "ccx_a": slab_m["ccx_a"],
                "ccx_b": slab_m["ccx_b"],
            },
        }
    finally:
        if tmp_root.exists():
            shutil.rmtree(tmp_root, ignore_errors=True)


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description="Round-5 Slot-0 Dedicated Ramsey Async CPU Certifier.")
    ap.add_argument("--queue-dir", type=Path, default=DEFAULT_QUEUE_DIR)
    ap.add_argument("--cert-dir", type=Path, default=DEFAULT_CERT_DIR)
    ap.add_argument("--const-file", "--const-bin", dest="const_file", type=Path, default=DEFAULT_CONST_BIN)
    ap.add_argument("--hsaco", type=Path, default=DEFAULT_HSACO_PATH)
    ap.add_argument("--run-id", type=str, default="manual")
    ap.add_argument("--summary-out", type=Path, default=DEFAULT_SUMMARY_OUT)
    ap.add_argument("--keep-processed", action="store_true")
    ap.add_argument("--stop-file", type=Path, default=None)
    ap.add_argument("--poll-ms", type=int, default=250)
    ap.add_argument("--finalize-timeout-sec", type=int, default=300)
    ap.add_argument("--cadical", type=Path, default=DEFAULT_CADICAL_BIN)
    ap.add_argument("--sat-live-budget-ms", type=int, default=4000)
    ap.add_argument("--sat-final-budget-ms", type=int, default=10000)
    ap.add_argument("--no-sat-repair", action="store_true")
    ap.add_argument("--once", action="store_true")
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args(argv)

    if args.self_test:
        res = run_self_test(args.const_file)
        print(json.dumps(res, indent=2))
        return 0 if res["verdict"] == "PASS" else 1

    raw_const = _safe_read_bytes(args.const_file)
    const_data = parse_r5_ramsey_const(raw_const)
    cert = RamseyWrCertifier(
        const_data=const_data,
        queue_dir=args.queue_dir,
        cert_dir=args.cert_dir,
        summary_out=args.summary_out,
        keep_processed=bool(args.keep_processed),
        run_id=str(args.run_id),
        cadical_bin=args.cadical,
        enable_sat_repair=(not bool(args.no_sat_repair)),
        sat_live_budget_ms=int(args.sat_live_budget_ms),
        sat_final_budget_ms=int(args.sat_final_budget_ms),
        finalize_timeout_sec=int(args.finalize_timeout_sec),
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
