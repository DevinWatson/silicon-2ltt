"""100% Bit-Exact Pure-Integer CPU Reference Replay & Witness Verifier for Round-5 Slot 1 (`sbox_wr`).

Mirrors `hunts_r5/sbox_wr/r5_sbox_wr.hip` (`r2_init_state` and `r2_step_batch`, `hunt_id = 2`)
bit-for-bit in pure integer arithmetic (ZERO floats, ZERO `/` float division, ZERO `math`/`random`
float APIs).

Features:
  * Exact mirror of 65% Multi-Basis AES (50% 64-basis 8-mode BP/RNBP/A1/A2/Paar/XZLBZ linear
    minimizer + 15% 2-seed cross-boundary XOR-reassociation & polarity-push full-circuit rewrite)
    and 35% 4-bit & 6-bit cryptographic S-Boxes (dual-Pareto AND-first / gate-first warps!).
  * Independent witness verifier `verify_candidate_record(rec, const_data, aes_seeds)` checking
    100% of `256/256` (AES, literal FIPS-197 byte check!), `64/64` (`GF64-INV` + 6-bit symmetrics),
    or `16/16` (4-bit S-Boxes), plus multi-basis AES `(U_b, D_b, B_b)` auto-splicing for ANY
    `basis_id in 0..63` and self-contained `mode_tag = 4` diff decoding!
  * `--cpu-self-test`: pure CPU-only verification (NO GPU launches!) covering period-100 exact
    65%/35% scheduling, ALL 64/64 `GL(8,2)` AES bases, ALL 9/9 S-Box baselines, `mode_tag = 4`
    diff packing on both seeds, and multi-basis `U/D/B` splicing!
  * `--smoke-test`: live RX 7900 XTX bit-exact GPU == CPU replay test via `gpu_runtime.GpuSlotLease`.
"""

from __future__ import annotations

import argparse
import ctypes
import json
import os
import struct
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

THIS_DIR: Path = Path(__file__).resolve().parent
REPO_ROOT: Path = THIS_DIR.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
if str(THIS_DIR) not in sys.path:
    sys.path.insert(0, str(THIS_DIR))

import gpu_runtime as GR  # noqa: E402
import verify_v3  # noqa: E402
from build_const_r5_sbox import (  # noqa: E402
    CONST_TOTAL_BYTES,
    DEFAULT_AES_SEEDS_JSON,
    DEFAULT_CONST_BIN,
    MASK16,
    MASK32,
    MASK64,
    N_AES_BASES,
    OP_AND,
    OP_XNOR,
    OP_XOR,
    R5_HUNT_ID_SBOX,
    assemble_aes_from_linear_layers,
    eval_slp_256,
    eval_slp_64,
    pack_gate_u16,
    parse_r5_sbox_const,
    sm64_mix,
    unpack_gate_u16,
    verify_aes_byte_exact,
)

# Frozen R2_ABI_V1 constants (hunts_r2/native/r2_abi.h)
R2_ABI_MAGIC: int = 0x3156494241325200
R2_QUEUE_FILE_MAGIC: int = 0x3156513252424200
R5_KIND_AES_MULTI: int = 1
R5_KIND_SBOX4: int = 2
R5_KIND_SBOX6: int = 3
R2_PAYLOAD_U64_COUNT: int = 24
MAX_EMIT_PER_BATCH: int = 64
ARENA_SLOT_BYTES: int = 512

DEFAULT_HSACO_PATH: Path = Path(r"E:\math-big-bang-v2\hunts_r5\hsaco\r5_sbox_wr.hsaco")


# ---------------------------------------------------------------------------
# Struct Packing / Unpacking (`R2_ABI_V1`) & Resilient File I/O
# ---------------------------------------------------------------------------

def pack_dispatch_config(cfg: Dict[str, Any]) -> bytes:
    return struct.pack(
        "<QIIQQQIIIIQQQ4Q16x",
        int(cfg["abi_magic"]) & MASK64,
        int(cfg["hunt_id"]) & MASK32,
        int(cfg["slot_id"]) & MASK32,
        int(cfg["seed_u64"]) & MASK64,
        int(cfg["batch_seq"]) & MASK64,
        int(cfg["work_offset"]) & MASK64,
        int(cfg["inner_iters"]) & MASK32,
        int(cfg["grid_blocks"]) & MASK32,
        int(cfg["block_threads"]) & MASK32,
        int(cfg["max_out_records"]) & MASK32,
        int(cfg["arena_bytes"]) & MASK64,
        int(cfg["const_bytes"]) & MASK64,
        int(cfg["aux_flags"]) & MASK64,
        0, 0, 0, 0,
    )


def unpack_batch_stats(raw: bytes, offset: int = 0) -> Dict[str, int]:
    t = struct.unpack_from("<8Q", raw, offset)
    return {
        "evals_completed": t[0],
        "hits_total": t[1],
        "records_emitted": t[2],
        "digest_xor_lo": t[3],
        "digest_xor_hi": t[4],
        "metric_a": t[5],
        "metric_b": t[6],
        "error_code": t[7],
    }


def pack_batch_stats(st: Dict[str, int]) -> bytes:
    return struct.pack(
        "<8Q",
        int(st["evals_completed"]) & MASK64,
        int(st["hits_total"]) & MASK64,
        int(st["records_emitted"]) & MASK64,
        int(st["digest_xor_lo"]) & MASK64,
        int(st["digest_xor_hi"]) & MASK64,
        int(st["metric_a"]) & MASK64,
        int(st["metric_b"]) & MASK64,
        int(st["error_code"]) & MASK64,
    )


def unpack_candidate_record(raw: bytes, offset: int = 0) -> Dict[str, Any]:
    t = struct.unpack_from("<QQQIIqqQQ24Q", raw, offset)
    return {
        "seed_u64": t[0],
        "batch_seq": t[1],
        "work_id": t[2],
        "hunt_id": t[3],
        "kind_id": t[4],
        "score_q16": t[5],
        "secondary_metric": t[6],
        "sig_lo": t[7],
        "sig_hi": t[8],
        "payload_u64": list(t[9:33]),
    }


def pack_candidate_record(rec: Dict[str, Any]) -> bytes:
    pay = rec["payload_u64"]
    assert len(pay) == 24
    return struct.pack(
        "<QQQIIqqQQ24Q",
        int(rec["seed_u64"]) & MASK64,
        int(rec["batch_seq"]) & MASK64,
        int(rec["work_id"]) & MASK64,
        int(rec["hunt_id"]) & MASK32,
        int(rec["kind_id"]) & MASK32,
        int(rec["score_q16"]),
        int(rec["secondary_metric"]),
        int(rec["sig_lo"]) & MASK64,
        int(rec["sig_hi"]) & MASK64,
        *(int(x) & MASK64 for x in pay),
    )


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
                if os.name == "nt":
                    ctypes.windll.kernel32.Sleep(25)
                else:
                    end_ns = time.monotonic_ns() + 25_000_000
                    while time.monotonic_ns() < end_ns:
                        pass
    assert last_err is not None
    raise last_err


def read_and_verify_r2q_file(path: Path) -> Tuple[Dict[str, Any], Dict[str, int], List[Dict[str, Any]], str]:
    raw = _safe_read_bytes(path)
    if len(raw) < 128 + 64 + 32:
        raise ValueError(f"Truncated .r2q file {path}: {len(raw)} B")
    body = raw[:-32]
    digest_got = raw[-32:]
    digest_exp = verify_v3.blake3_hash(body)
    if digest_got != digest_exp:
        raise ValueError(f"BLAKE3 mismatch on {path.name}: expected {digest_exp.hex()}, got {digest_got.hex()}")
    ht = struct.unpack_from("<QIIIIQQQQQQ32s2Q8x", body, 0)
    if ht[0] != R2_QUEUE_FILE_MAGIC:
        raise ValueError(f"Bad R2_QUEUE_FILE_MAGIC on {path.name}: {hex(ht[0])}")
    rec_cnt = ht[4]
    exp_len = 128 + 64 + rec_cnt * 256
    if len(body) != exp_len:
        raise ValueError(f"Length mismatch on {path.name}: expected {exp_len}, got {len(body)}")
    hdr = {
        "file_magic": ht[0],
        "hunt_id": ht[1],
        "slot_id": ht[2],
        "stream_idx": ht[3],
        "record_count": rec_cnt,
        "seed_u64": ht[5],
        "batch_seq": ht[6],
        "work_offset": ht[7],
        "kernel_wall_ns": ht[8],
        "dispatch_start_ns": ht[9],
        "dispatch_end_ns": ht[10],
        "hsaco_blake3": ht[11].hex(),
        "reserved": [ht[12], ht[13]],
    }
    stats = unpack_batch_stats(body, 128)
    recs = [unpack_candidate_record(body, 192 + i * 256) for i in range(rec_cnt)]
    return hdr, stats, recs, digest_got.hex()


def write_r2q_file(
    out_path: Path,
    *,
    hunt_id: int,
    slot_id: int,
    stream_idx: int,
    seed_u64: int,
    batch_seq: int,
    work_offset: int,
    kernel_wall_ns: int,
    dispatch_start_ns: int,
    dispatch_end_ns: int,
    hsaco_blake3: bytes,
    stats: Dict[str, int],
    records: Sequence[Dict[str, Any]],
) -> str:
    hdr = struct.pack(
        "<QIIIIQQQQQQ32s2Q8x",
        R2_QUEUE_FILE_MAGIC,
        int(hunt_id) & MASK32,
        int(slot_id) & MASK32,
        int(stream_idx) & MASK32,
        len(records) & MASK32,
        int(seed_u64) & MASK64,
        int(batch_seq) & MASK64,
        int(work_offset) & MASK64,
        int(kernel_wall_ns) & MASK64,
        int(dispatch_start_ns) & MASK64,
        int(dispatch_end_ns) & MASK64,
        hsaco_blake3,
        0, 0,
    )
    body = hdr + pack_batch_stats(stats) + b"".join(pack_candidate_record(r) for r in records)
    b3 = verify_v3.blake3_hash(body)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_bytes(body + b3)
    return b3.hex()


# ---------------------------------------------------------------------------
# Bit-Exact CPU Mirror Helpers Matching `r5_sbox_wr.hip`
# ---------------------------------------------------------------------------

def _sm64_next(st: int) -> Tuple[int, int]:
    st = (st + 0x9E3779B97F4A7C15) & MASK64
    return st, sm64_mix(st)


def _mod_u32_small(x: int, m: int) -> int:
    if m <= 1:
        return 0
    return (x & 0xFFFF) % m


def _nth_set_bit64(mask: int, k: int) -> int:
    m = mask & MASK64
    for _ in range(k):
        m &= m - 1
    return (m & -m).bit_length() - 1


def _ctz64(mask: int) -> int:
    return (mask & -mask).bit_length() - 1


def _sched_r5_block(wgid: int) -> Tuple[int, int]:
    if wgid < 20:
        if wgid == 0:
            return (0, 0)
        if wgid == 1:
            return (0, 1)
        if wgid < 6:
            return (1, wgid - 2)
        if wgid < 11:
            return (2, wgid - 6)
        if wgid < 18:
            return (0, 0)
        return (0, 1)
    m = _mod_u32_small(wgid - 20, 100)
    if m < 50:
        return (0, 0)
    if m < 65:
        return (0, 1)
    if m < 85:
        return (1, (m - 65) & 3)
    return (2, _mod_u32_small(m - 85, 5))


def _input_slice64(var_idx: int, chunk_id: int) -> int:
    if var_idx == 0: return 0xAAAAAAAAAAAAAAAA
    if var_idx == 1: return 0xCCCCCCCCCCCCCCCC
    if var_idx == 2: return 0xF0F0F0F0F0F0F0F0
    if var_idx == 3: return 0xFF00FF00FF00FF00
    if var_idx == 4: return 0xFFFF0000FFFF0000
    if var_idx == 5: return 0xFFFFFFFF00000000
    if var_idx == 6: return MASK64 if (chunk_id & 1) else 0
    return MASK64 if (chunk_id & 2) else 0


def _eval_slp_chunk64(
    n_in: int,
    n_gates: int,
    n_out: int,
    chunk_id: int,
    gates: Sequence[int],
    out_w: Sequence[int],
    target_tt: Sequence[Any],
    stride4: int,
) -> int:
    wires = [0] * (n_in + n_gates)
    for i in range(n_in):
        wires[i] = _input_slice64(i, chunk_id)
    for g in range(n_gates):
        pk = gates[g] & 0xFFFF
        op = pk & 3
        u = (pk >> 2) & 127
        v = (pk >> 9) & 127
        a, b = wires[u], wires[v]
        wires[n_in + g] = (a & b) if op == OP_AND else (((a ^ b) ^ MASK64) if op == OP_XNOR else (a ^ b))
    err = 0
    for o in range(n_out):
        got = wires[out_w[o]]
        exp = target_tt[o][chunk_id] if stride4 else target_tt[o]
        err += (got ^ exp).bit_count()
    return err


def _extract_tt2_aes(tt_row4: Sequence[int], ps: int) -> int:
    if ps == 0: return ((tt_row4[0] >> 0) & 1) | (((tt_row4[1] >> 26) & 1) << 1)
    if ps == 1: return ((tt_row4[2] >> 37) & 1) | (((tt_row4[3] >> 63) & 1) << 1)
    if ps == 2: return ((tt_row4[0] >> 27) & 1) | (((tt_row4[1] >> 35) & 1) << 1)
    return ((tt_row4[2] >> 39) & 1) | (((tt_row4[3] >> 44) & 1) << 1)


def _extract_tt2_s6(tt64: int, ps: int) -> int:
    if ps == 0: return ((tt64 >> 0) & 1) | (((tt64 >> 21) & 1) << 1)
    if ps == 1: return ((tt64 >> 42) & 1) | (((tt64 >> 63) & 1) << 1)
    if ps == 2: return ((tt64 >> 7) & 1) | (((tt64 >> 26) & 1) << 1)
    return ((tt64 >> 37) & 1) | (((tt64 >> 56) & 1) << 1)


def _eval_slp_pair2(
    n_in: int,
    ng: int,
    n_out: int,
    gates: Sequence[int],
    out_w: Sequence[int],
    g1: int,
    pk1: int,
    g2: int,
    pk2: int,
    target_tt: Sequence[Any],
    is_aes: int,
    ps: int,
) -> int:
    pairs = ((0x00, 0x5A), (0xA5, 0xFF), (0x1B, 0x63), (0xA7, 0xEC)) if is_aes else (
        (0x00, 0x15), (0x2A, 0x3F), (0x07, 0x1A), (0x25, 0x38)
    )
    x0, x1 = pairs[ps]
    w = [0] * (n_in + ng)
    for i in range(n_in):
        w[i] = ((x0 >> i) & 1) | (((x1 >> i) & 1) << 1)
    for g in range(ng):
        pk = pk1 if g == g1 else (pk2 if g == g2 else gates[g])
        op = pk & 3
        u = (pk >> 2) & 127
        v = (pk >> 9) & 127
        a, b = w[u], w[v]
        w[n_in + g] = (a & b) if op == OP_AND else (((a ^ b) ^ 3) if op == OP_XNOR else (a ^ b))
    err = 0
    for o in range(n_out):
        got = w[out_w[o]]
        exp = _extract_tt2_aes(target_tt[o], ps) if is_aes else _extract_tt2_s6(target_tt[o], ps)
        if got != exp:
            err += 1
    return err


def _count_live_slp(
    n_in: int,
    n_gates: int,
    n_out: int,
    gates: Sequence[int],
    out_w: Sequence[int],
) -> Tuple[int, int]:
    live = 0
    for o in range(n_out):
        w = out_w[o]
        if w >= n_in:
            live |= 1 << (w - n_in)
    lg = 0
    la = 0
    for g in range(n_gates - 1, -1, -1):
        if (live >> g) & 1:
            lg += 1
            pk = gates[g] & 0xFFFF
            if (pk & 3) == OP_AND:
                la += 1
            u = (pk >> 2) & 127
            v = (pk >> 9) & 127
            if u >= n_in:
                live |= 1 << (u - n_in)
            if v >= n_in:
                live |= 1 << (v - n_in)
    return lg, la


def _make_sbox_record(
    cfg: Dict[str, Any],
    work_id: int,
    kind_id: int,
    cidx: int,
    sub_id: int,
    mode_tag: int,
    n_in: int,
    n_out: int,
    n_gates: int,
    live_gates: int,
    live_ands: int,
    err_cnt: int,
    traj_seed: int,
    step_idx: int,
    out_w: Sequence[int],
    gates_src: Sequence[int],
    pack_gates_cnt: int,
) -> Dict[str, Any]:
    pay = [0] * 24
    pay[0] = (
        (cidx & 0xFF)
        | ((sub_id & 0xFF) << 8)
        | ((mode_tag & 0xFF) << 16)
        | ((n_in & 0xFF) << 24)
        | ((n_out & 0xFF) << 32)
        | ((n_gates & 0xFF) << 40)
        | ((live_gates & 0xFF) << 48)
        | ((live_ands & 0xFF) << 56)
    )
    pay[1] = (err_cnt & MASK32) | ((step_idx & MASK32) << 32)
    pay[2] = traj_seed & MASK64
    owp = 0
    for o in range(8):
        val_o = out_w[o] if o < len(out_w) else 0
        owp |= (val_o & 0xFF) << (o << 3)
    pay[3] = owp
    capped = min(pack_gates_cnt, 80)
    for g in range(capped):
        pay[4 + (g >> 2)] |= (gates_src[g] & 0xFFFF) << ((g & 3) << 4)
    slo = sm64_mix(pay[0] ^ pay[2] ^ pay[3])
    shi = sm64_mix(pay[1] ^ 0x53424F5852353031)
    for k in range(4, 24):
        slo = sm64_mix(slo ^ pay[k])
        shi = sm64_mix((shi + pay[k] + 0x9E3779B97F4A7C15) & MASK64)
    sc_raw = (16777216 - (live_ands << 12) - live_gates) if err_cnt == 0 else max(0, 1024 - err_cnt)
    return {
        "seed_u64": cfg["seed_u64"] & MASK64,
        "batch_seq": cfg["batch_seq"] & MASK64,
        "work_id": work_id & MASK64,
        "hunt_id": R5_HUNT_ID_SBOX,
        "kind_id": kind_id,
        "score_q16": sc_raw << 8,
        "secondary_metric": (live_ands << 16) | live_gates,
        "sig_lo": slo,
        "sig_hi": shi,
        "payload_u64": pay,
    }


def _make_aes_full_record(
    cfg: Dict[str, Any],
    work_id: int,
    mode_tag: int,
    seed_idx: int,
    basis_id: int,
    ng: int,
    lg: int,
    la: int,
    traj_seed: int,
    out_w: Sequence[int],
    cur_gates: Sequence[int],
    seed_gates: Sequence[int],
) -> Dict[str, Any]:
    pay = [0] * 24
    diff_cnt = 0
    if mode_tag == 4:
        for g in range(ng):
            if (cur_gates[g] & 0xFFFF) != (seed_gates[g] & 0xFFFF) and diff_cnt < 40:
                ent = (g & 0xFF) | ((cur_gates[g] & 0xFFFF) << 8)
                pay[4 + (diff_cnt >> 1)] |= ent << ((diff_cnt & 1) << 5)
                diff_cnt += 1
    pay[0] = (
        0
        | (1 << 8)
        | ((mode_tag & 0xFF) << 16)
        | (8 << 24)
        | (8 << 32)
        | ((ng & 0xFF) << 40)
        | ((lg & 0xFF) << 48)
        | ((la & 0xFF) << 56)
    )
    pay[1] = ((basis_id & 0xFF) << 16) | ((seed_idx & 0xFF) << 24) | ((diff_cnt & MASK32) << 32)
    pay[2] = traj_seed & MASK64
    owp = 0
    for o in range(8):
        owp |= (out_w[o] & 0xFF) << (o << 3)
    pay[3] = owp
    slo = sm64_mix(pay[0] ^ pay[2] ^ pay[3])
    shi = sm64_mix(pay[1] ^ 0x53424F5852353031)
    for k in range(4, 24):
        slo = sm64_mix(slo ^ pay[k])
        shi = sm64_mix((shi + pay[k] + 0x9E3779B97F4A7C15) & MASK64)
    sc_raw = 16777216 - (la << 12) - lg
    return {
        "seed_u64": cfg["seed_u64"] & MASK64,
        "batch_seq": cfg["batch_seq"] & MASK64,
        "work_id": work_id & MASK64,
        "hunt_id": R5_HUNT_ID_SBOX,
        "kind_id": R5_KIND_AES_MULTI,
        "score_q16": sc_raw << 8,
        "secondary_metric": (la << 16) | lg,
        "sig_lo": slo,
        "sig_hi": shi,
        "payload_u64": pay,
    }


# ---------------------------------------------------------------------------
# Bit-Exact CPU Mirror of `r2_init_state` & `r2_step_batch`
# ---------------------------------------------------------------------------

def cpu_r2_init_state(const_data: Dict[str, Any], cfg: Dict[str, Any]) -> Tuple[bytearray, Dict[str, int]]:
    grid_blocks = int(cfg["grid_blocks"])
    block_threads = int(cfg["block_threads"])
    n_warps = block_threads >> 5
    arena = bytearray(int(cfg["arena_bytes"]))
    stats = {
        "evals_completed": 0,
        "hits_total": 0,
        "records_emitted": 0,
        "digest_xor_lo": 0,
        "digest_xor_hi": 0,
        "metric_a": 0,
        "metric_b": 0,
        "error_code": 0,
    }
    seed_u64 = int(cfg["seed_u64"]) & MASK64

    for wgid in range(grid_blocks):
        cidx, sub_id = _sched_r5_block(wgid)
        for wid in range(n_warps):
            warp_gid = wgid * n_warps + wid
            u = [0] * 64
            rng = sm64_mix(seed_u64 ^ 0x523553424F58494E ^ ((warp_gid * 0x9E3779B97F4A7C15) & MASK64))
            rng, d0 = _sm64_next(rng)
            temp_idx = (warp_gid ^ (d0 >> 16)) & 15
            is_base = 1 if (1 <= wgid <= 10 and wid == 0) else 0
            u[0] = rng
            u[1] = sm64_mix(rng ^ 0xA5A5A5A55A5A5A5A)
            u[2] = cidx | (sub_id << 32)

            if cidx == 0 and sub_id == 0:
                if warp_gid < 64:
                    basis_id = warp_gid & 63
                elif (wid & 1) == 0:
                    basis_id = (warp_gid >> 1) & 15
                else:
                    basis_id = (warp_gid >> 1) & 63
                ab = const_data["aes_bases"][basis_id]
                u[27] = (
                    ab["seed_u_gates"]
                    | (ab["seed_d_gates"] << 16)
                    | (ab["seed_b_gates"] << 32)
                    | (basis_id << 48)
                )
                u[5] = (temp_idx & 15) << 40
            elif cidx == 0 and sub_id == 1:
                seed_idx = 0 if (wgid == 1 and wid == 0) else (wid & 1)
                ag = const_data["aes_global"]
                ng = ag["seed_n_gates"][seed_idx]
                na = ag["seed_n_and"][seed_idx]
                best_m = (na << 8) | ng
                owp = 0
                for o in range(8):
                    owp |= (ag["seed_out_wires"][seed_idx][o] & 0xFF) << (o << 3)
                u[6] = owp
                sg = ag["seed_gates"][seed_idx]
                for g in range(ng):
                    u[7 + (g >> 2)] |= (sg[g] & 0xFFFF) << ((g & 3) << 4)
                u[3] = na << 32
                u[4] = ng | (best_m << 32)
                flags = (is_base & 1) | ((seed_idx & 1) << 4) | ((temp_idx & 15) << 8)
                u[5] = flags << 32
            elif cidx == 1:
                t4 = const_data["sbox4"][sub_id]
                ng = 24
                sng = t4["seed_n_gates"]
                sna = t4["seed_n_and"]
                for g in range(ng):
                    pk = t4["seed_gates"][g] if g < sng else pack_gate_u16(OP_XOR, 0, 1)
                    u[7 + (g >> 2)] |= (pk & 0xFFFF) << ((g & 3) << 4)
                    u[32 + (g >> 2)] |= (pk & 0xFFFF) << ((g & 3) << 4)
                owp = (
                    t4["seed_out_wires"][0]
                    | (t4["seed_out_wires"][1] << 8)
                    | (t4["seed_out_wires"][2] << 16)
                    | (t4["seed_out_wires"][3] << 24)
                )
                u[6] = owp
                u[38] = owp
                gate_first = wid & 1
                best_m = ((sng << 8) | sna) if gate_first else ((sna << 8) | sng)
                u[3] = sna << 32
                u[4] = sng | (best_m << 32)
                flags = (is_base & 1) | ((gate_first & 1) << 4) | ((temp_idx & 15) << 8)
                u[5] = flags << 32
            else:
                t6 = const_data["sbox6"][sub_id]
                sng = t6["seed_n_gates"]
                ng = sng if sub_id == 0 else 24
                sna = t6["seed_n_and"]
                for g in range(ng):
                    pk = t6["seed_gates"][g] if g < sng else pack_gate_u16(OP_XOR, 0, 1)
                    u[7 + (g >> 2)] |= (pk & 0xFFFF) << ((g & 3) << 4)
                owp = 0
                for o in range(6):
                    owp |= (t6["seed_out_wires"][o] & 0xFF) << (o << 3)
                u[6] = owp
                gate_first = 1 if sub_id == 2 else (0 if sub_id == 3 else (wid & 1))
                best_m = ((sna << 8) | sng) if sub_id == 0 else (
                    ((sng << 8) | sna) if gate_first else ((sna << 8) | sng)
                )
                u[3] = sna << 32
                u[4] = sng | (best_m << 32)
                flags = (is_base & 1) | ((gate_first & 1) << 4) | ((temp_idx & 15) << 8)
                u[5] = flags << 32

            struct.pack_into("<64Q", arena, warp_gid * ARENA_SLOT_BYTES, *(x & MASK64 for x in u))
            stats["evals_completed"] += 1
            stats["digest_xor_lo"] ^= u[0] & MASK64
            stats["digest_xor_hi"] ^= sm64_mix(u[2] ^ warp_gid) & MASK64

    return arena, stats


def _cpu_step_aes_linear_warp(
    u: List[int],
    const_data: Dict[str, Any],
    cfg: Dict[str, Any],
    warp_gid: int,
    wid: int,
    out_records: List[Dict[str, Any]],
    emit_cap: int,
) -> Tuple[int, int, int, int, int]:
    rng = u[0]
    step_cnt = u[5] & MASK32
    flags = (u[5] >> 32) & MASK32
    best_u = u[27] & 0xFFFF
    best_d = (u[27] >> 16) & 0xFFFF
    best_b = (u[27] >> 32) & 0xFFFF
    basis_id = (u[27] >> 48) & 63
    ab = const_data["aes_bases"][basis_id]

    evals = 0
    hits = 0
    n_trials = max(1, (int(cfg["inner_iters"]) + 15) >> 4)

    for _tr in range(n_trials):
        cyc = _mod_u32_small(step_cnt + wid, 5)
        layer = 0 if cyc < 2 else (2 if cyc < 4 else 1)
        n_in = 8 if layer == 0 else (13 if layer == 1 else 18)
        n_tgt = 22 if layer == 0 else (6 if layer == 1 else 8)
        tgts = ab["u_targets"] if layer == 0 else (ab["d_targets"] if layer == 1 else ab["b_targets"])
        cur_best = best_u if layer == 0 else (best_d if layer == 1 else best_b)
        max_g = min(cur_best, 44)
        algo_mode = (warp_gid + step_cnt) & 7

        base = [1 << i for i in range(n_in)]
        base_set = set(base)
        base_idx = {val: i for i, val in enumerate(base)}
        rep = [tgts[ti] for ti in range(n_tgt)]
        dist = [max(0, tgts[ti].bit_count() - 1) for ti in range(n_tgt)]
        lgates: List[int] = []
        nb = n_in
        ng = 0
        rng, tr_rng = _sm64_next(rng)
        solved = False

        for it in range(46):
            any_rem = False
            d1_mask = 0
            for ti in range(n_tgt):
                d = dist[ti]
                if d > 0:
                    any_rem = True
                if d == 1:
                    d1_mask |= 1 << ti
            if not any_rem:
                solved = True
                break
            if ng >= max_g or nb >= 63:
                break

            if d1_mask != 0:
                d1_cnt = d1_mask.bit_count()
                idx_sel = _mod_u32_small(sm64_mix(tr_rng ^ (it << 40)) & 0xFFFF, d1_cnt) if d1_cnt > 1 else 0
                d1_ti = _nth_set_bit64(d1_mask, idx_sel)
                rm = rep[d1_ti]
                pick_u = _ctz64(rm)
                pick_v = _ctz64(rm & (rm - 1))
            else:
                best_k = MASK64
                pairs_tested = 0
                for i in range(nb):
                    bi = base[i]
                    bit_i = 1 << i
                    for j in range(i + 1, nb):
                        pairs_tested += 1
                        w = bi ^ base[j]
                        if w != 0 and w not in base_set:
                            pm = bit_i | (1 << j)
                            s1 = 0
                            s2 = 0
                            n_d1 = 0
                            n_d2 = 0
                            sh_cnt = 0
                            for ti in range(n_tgt):
                                d0 = dist[ti]
                                if d0 == 0:
                                    continue
                                d1 = d0
                                if (rep[ti] & pm) == pm:
                                    d1 = d0 - 1
                                    sh_cnt += 1
                                rem = tgts[ti] ^ w
                                if rem == 0:
                                    d1 = 0
                                elif rem in base_set:
                                    d1 = 1
                                elif d1 >= 3 and nb <= 34:
                                    for ka in range(nb):
                                        need = rem ^ base[ka]
                                        if need in base_set and base_idx[need] > ka:
                                            d1 = 2
                                            break
                                if d1 >= 4:
                                    pc = rem.bit_count()
                                    if pc < d1:
                                        d1 = pc
                                if d1 == 1:
                                    n_d1 += 1
                                elif d1 == 2 and d0 > 2:
                                    n_d2 += 1
                                s1 += d1
                                s2 += d1 * d1
                            tie = sm64_mix(tr_rng ^ (it << 40) ^ (i << 16) ^ j) & 0x3FF
                            s2_cl = min(4095, s2)
                            if algo_mode == 0:
                                sc = (s1 << 22) | ((4095 - s2_cl) << 10) | tie
                            elif algo_mode == 1:
                                sc = (s1 << 22) | (tie << 12) | (4095 - s2_cl)
                            elif algo_mode == 2:
                                m2 = min(4095, s2 + (n_d1 << 3))
                                sc = (s1 << 22) | ((4095 - m2) << 10) | tie
                            elif algo_mode == 3:
                                m2 = min(4095, s2 + (n_d1 * 6) + (sh_cnt << 2))
                                sc = (s1 << 22) | ((4095 - m2) << 10) | tie
                            elif algo_mode == 4:
                                m2 = min(4095, (sh_cnt * 12) + (n_d1 * 10) + s2)
                                sc = (s1 << 22) | ((4095 - m2) << 10) | tie
                            elif algo_mode == 5:
                                m2 = min(4095, s2 + s1 + (n_d1 * 10) + (n_d2 * 6))
                                sc = (s1 << 22) | ((4095 - m2) << 10) | tie
                            elif algo_mode == 6:
                                m2 = min(4095, (n_d2 << 4) + (n_d1 * 12) + s2)
                                sc = (s1 << 22) | ((4095 - m2) << 10) | tie
                            else:
                                m2 = min(4095, s2 + (sh_cnt << 3))
                                sc = (s1 << 22) | ((tie & 0x1FF) << 13) | ((4095 - m2) << 1)
                            ck = ((sc & MASK32) << 32) | (i << 16) | j
                            if ck < best_k:
                                best_k = ck
                evals += pairs_tested
                if best_k == MASK64:
                    break
                pick_u = (best_k >> 16) & 0xFFFF
                pick_v = best_k & 0xFFFF

            new_w = base[pick_u] ^ base[pick_v]
            new_idx = nb
            pm = (1 << pick_u) | (1 << pick_v)
            base.append(new_w)
            base_set.add(new_w)
            base_idx[new_w] = new_idx
            lgates.append(pack_gate_u16(OP_XOR, pick_u, pick_v))
            nb += 1
            ng += 1

            for ti in range(n_tgt):
                d0 = dist[ti]
                if d0 > 0:
                    tv = tgts[ti]
                    if tv == new_w:
                        dist[ti] = 0
                        rep[ti] = 1 << new_idx
                    else:
                        cur_r = rep[ti]
                        if (cur_r & pm) == pm:
                            cur_r = (cur_r ^ pm) | (1 << new_idx)
                            d0 = cur_r.bit_count() - 1
                        rem = tv ^ new_w
                        k1 = base_idx.get(rem, 255)
                        if k1 < new_idx:
                            d0 = 1
                            cur_r = (1 << new_idx) | (1 << k1)
                        elif d0 > 2:
                            found2 = False
                            for ka in range(new_idx):
                                kb = base_idx.get(rem ^ base[ka], 255)
                                if kb < new_idx and kb > ka:
                                    d0 = 2
                                    cur_r = (1 << new_idx) | (1 << ka) | (1 << kb)
                                    found2 = True
                                    break
                            if (not found2) and d0 > 3:
                                pc = rem.bit_count()
                                if pc < d0:
                                    d0 = pc
                                    cur_r = (1 << new_idx) | rem
                        rep[ti] = cur_r
                        dist[ti] = d0

        step_cnt = (step_cnt + 1) & MASK32
        if solved and ng < cur_best:
            if layer == 0:
                best_u = ng
            elif layer == 1:
                best_d = ng
            else:
                best_b = ng
            hits += 1
            if len(out_records) < emit_cap:
                out_records.append(
                    _make_sbox_record(
                        cfg, warp_gid, R5_KIND_AES_MULTI, 0, basis_id, 10 + layer,
                        n_in, n_tgt, ng, ng, 0, 0, tr_rng, step_cnt, [0] * 8, lgates, ng
                    )
                )

    u[0] = rng
    u[5] = step_cnt | (flags << 32)
    u[27] = best_u | (best_d << 16) | (best_b << 32) | (basis_id << 48)
    est_tot = best_u + 9 + best_d + 18 + 18 + best_b
    xlo = sm64_mix(u[27] ^ step_cnt)
    xhi = sm64_mix(rng ^ warp_gid)
    ma = 256 - min(255, est_tot)
    return evals, hits, xlo, xhi, ma


def _cpu_step_aes_full_warp(
    u: List[int],
    const_data: Dict[str, Any],
    cfg: Dict[str, Any],
    warp_gid: int,
    out_records: List[Dict[str, Any]],
    emit_cap: int,
) -> Tuple[int, int, int, int, int]:
    ag = const_data["aes_global"]
    rng = u[0]
    cur_m = (((u[3] >> 32) & 0xFF) << 8) | (u[4] & 0xFF)
    best_m = (u[4] >> 32) & MASK32
    step_cnt = u[5] & MASK32
    flags = (u[5] >> 32) & MASK32
    need_base = flags & 1
    seed_idx = (flags >> 4) & 1
    basis_id = ag["seed_basis_id"][seed_idx]

    ng = ag["seed_n_gates"][seed_idx]
    seed_g = ag["seed_gates"][seed_idx]
    gates = [(u[7 + (g >> 2)] >> ((g & 3) << 4)) & 0xFFFF for g in range(ng)]
    out_w = [(u[6] >> (o << 3)) & 0xFF for o in range(8)]

    evals = 0
    hits = 0
    do_emit = False
    emit_mode = 0
    emit_lg = ng
    emit_la = ag["seed_n_and"][seed_idx]
    ep_steps = max(1, min(16, int(cfg["inner_iters"]) >> 2))

    if int(cfg["batch_seq"]) == 1 and need_base == 1:
        need_base = 0
        do_emit = True
        emit_mode = 0
        ep_steps = 0
        hits += 1

    for _es in range(ep_steps):
        rng, sd = _sm64_next(rng)
        cands: List[Tuple[int, int, int, int]] = []
        pmask = 0
        for ln in range(32):
            ld = sm64_mix(sd ^ ((ln * 0x9E3779B97F4A7C15) & MASK64) ^ 0x41455346554C4C35)
            g1 = _mod_u32_small(ld & 0xFFFF, ng)
            g2 = 255
            old1 = gates[g1]
            op = old1 & 3
            u1 = (old1 >> 2) & 127
            v1 = (old1 >> 9) & 127
            avail = 8 + g1
            pk1 = old1
            pk2 = 0

            if ln < 12 and op != OP_AND:
                ch = u1 if (u1 >= 8 and (gates[u1 - 8] & 3) != OP_AND) else (
                    v1 if (v1 >= 8 and (gates[v1 - 8] & 3) != OP_AND) else 0
                )
                other = v1 if ch == u1 else u1
                if ch >= 8 and other < ch:
                    cg = ch - 8
                    oldc = gates[cg]
                    cop = oldc & 3
                    cu = (oldc >> 2) & 127
                    cv = (oldc >> 9) & 127
                    a1 = cu if ((ld >> 24) & 1) else cv
                    c1 = cv if ((ld >> 24) & 1) else cu
                    if a1 != other and c1 != ch:
                        na, nb = (a1, other) if a1 < other else (other, a1)
                        ru, rv = (ch, c1) if ch < c1 else (c1, ch)
                        g2 = cg
                        pk2 = pack_gate_u16(cop, na, nb)
                        pk1 = pack_gate_u16(op, ru, rv)
            elif ln < 20 and op != OP_AND:
                ch = u1 if (u1 >= 8 and (gates[u1 - 8] & 3) != OP_AND) else (
                    v1 if (v1 >= 8 and (gates[v1 - 8] & 3) != OP_AND) else 0
                )
                if ch >= 8:
                    cg = ch - 8
                    oldc = gates[cg]
                    cop = oldc & 3
                    new_op = OP_XNOR if op == OP_XOR else OP_XOR
                    new_cop = OP_XNOR if cop == OP_XOR else OP_XOR
                    g2 = cg
                    pk2 = pack_gate_u16(new_cop, (oldc >> 2) & 127, (oldc >> 9) & 127)
                    pk1 = pack_gate_u16(new_op, u1, v1)
            if pk1 == old1:
                nu, nv, nop = u1, v1, op
                mk = (ld >> 16) & 3
                if mk == 1:
                    nop = (OP_XNOR if ((ld >> 24) & 1) else OP_XOR) if op == OP_AND else _mod_u32_small((ld >> 24) & 0xFF, 3)
                elif mk == 2:
                    nu = _mod_u32_small((ld >> 24) & 0xFFFF, avail)
                    if nu == nv:
                        nu = (nu + 1) if (nu + 1 < avail) else 0
                else:
                    if u1 >= 8 and ((ld >> 20) & 1):
                        pu = gates[u1 - 8]
                        nu = ((pu >> 2) & 127) if ((ld >> 24) & 1) else ((pu >> 9) & 127)
                        if nu == nv:
                            nu = (nu + 1) if (nu + 1 < avail) else 0
                    else:
                        nv = _mod_u32_small((ld >> 24) & 0xFFFF, avail)
                        if nv == nu:
                            nv = (nv + 1) if (nv + 1 < avail) else 0
                if nu > nv:
                    nu, nv = nv, nu
                pk1 = pack_gate_u16(nop, nu, nv)

            pass2 = False
            if pk1 != old1 or g2 != 255:
                pass2 = True
                for ps in range(4):
                    if _eval_slp_pair2(8, ng, 8, gates, out_w, g1, pk1, g2, pk2, ag["target_tt"], 1, ps) != 0:
                        pass2 = False
                        break
            if pass2:
                pmask |= 1 << ln
            cands.append((g1, pk1, g2, pk2))
        evals += 32

        accepted_any = False
        tries = 0
        while pmask != 0 and (not accepted_any) and tries < 4:
            wl = _ctz64(pmask)
            pmask &= pmask - 1
            tries += 1
            wg1, wpk1, wg2, wpk2 = cands[wl]
            sv1 = gates[wg1]
            sv2 = gates[wg2] if wg2 < ng else 0
            gates[wg1] = wpk1
            if wg2 < ng:
                gates[wg2] = wpk2

            err256 = 0
            for ch in range(4):
                err256 += _eval_slp_chunk64(8, ng, 8, ch, gates, out_w, ag["target_tt"], 1)
            evals += 4

            keep = False
            if err256 == 0:
                dcnt = sum(1 for gi in range(ng) if gates[gi] != seed_g[gi])
                lg, la = _count_live_slp(8, ng, 8, gates, out_w)
                met = (la << 8) | lg
                if dcnt <= 40 and met <= cur_m:
                    keep = True
                    cur_m = met
                    accepted_any = True
                    if met < best_m:
                        best_m = met
                        hits += 1
                        do_emit = True
                        emit_mode = 4
                        emit_lg = lg
                        emit_la = la
            if not keep:
                gates[wg1] = sv1
                if wg2 < ng:
                    gates[wg2] = sv2
        step_cnt = (step_cnt + 1) & MASK32
        if do_emit:
            break

    if do_emit and len(out_records) < emit_cap:
        out_records.append(
            _make_aes_full_record(
                cfg, warp_gid, emit_mode, seed_idx, basis_id, ng, emit_lg, emit_la, rng, out_w, gates, seed_g
            )
        )

    u[0] = rng
    u[3] = ((cur_m >> 8) & 0xFF) << 32
    u[4] = (cur_m & 0xFF) | (best_m << 32)
    nflags = (need_base & 1) | (flags & ~1)
    u[5] = step_cnt | (nflags << 32)
    nq = (ng + 3) >> 2
    for q in range(nq):
        gw = 0
        for k in range(4):
            gi = q * 4 + k
            if gi < ng:
                gw |= (gates[gi] & 0xFFFF) << (k << 4)
        u[7 + q] = gw
    xlo = sm64_mix(u[7] ^ best_m)
    xhi = sm64_mix(rng ^ warp_gid)
    ma = 65535 - (best_m & 0xFFFF)
    return evals, hits, xlo, xhi, ma


def _cpu_step_sbox4_warp(
    u: List[int],
    const_data: Dict[str, Any],
    cfg: Dict[str, Any],
    warp_gid: int,
    out_records: List[Dict[str, Any]],
    emit_cap: int,
) -> Tuple[int, int, int, int, int]:
    sub_id = (u[2] >> 32) & MASK32
    t4 = const_data["sbox4"][sub_id]
    ng = 24
    gates = [(u[7 + (g >> 2)] >> ((g & 3) << 4)) & 0xFFFF for g in range(ng)]
    out_w = [(u[6] >> (o << 3)) & 0xFF for o in range(8)]
    rng = u[0]
    cur_err = u[3] & MASK32
    best_m = (u[4] >> 32) & MASK32
    step_cnt = u[5] & MASK32
    flags = (u[5] >> 32) & MASK32
    need_base = flags & 1
    gate_first = (flags >> 4) & 1
    temp_idx = (flags >> 8) & 15
    no_imp = (flags >> 20) & 0xFFF
    cur_E = (cur_err << 12) + (((best_m >> 8) & 0xFF) << 6) + (best_m & 0xFF)

    evals = 0
    hits = 0
    do_emit = False
    emit_lg = t4["seed_n_gates"]
    emit_la = t4["seed_n_and"]
    emit_step = step_cnt
    n_steps = int(cfg["inner_iters"]) * 4

    if int(cfg["batch_seq"]) == 1 and need_base == 1:
        need_base = 0
        do_emit = True
        n_steps = 0
        hits += 1

    for _st in range(n_steps):
        rng, sd = _sm64_next(rng)
        best_key = MASK64
        win_lane = 0
        win_tuple = (255, 0, 255, 0, 0, 0, 0)
        for ln in range(32):
            ld = sm64_mix(sd ^ ((ln * 0x9E3779B97F4A7C15) & MASK64) ^ 0x5342344C414E4535)
            w1, v1, w2, v2 = 255, 0, 255, 0
            if ln < 16:
                w1 = _mod_u32_small(ld & 0xFFFF, ng + 4)
                if w1 < ng:
                    avail = 4 + w1
                    u1 = _mod_u32_small((ld >> 16) & 0xFFFF, avail)
                    vr = _mod_u32_small((ld >> 32) & 0xFFFF, avail - 1)
                    v_1 = (vr + 1) if vr >= u1 else vr
                    if u1 > v_1:
                        u1, v_1 = v_1, u1
                    op = _mod_u32_small((ld >> 48) & 0xFF, 3)
                    v1 = pack_gate_u16(op, u1, v_1)
                else:
                    v1 = _mod_u32_small((ld >> 16) & 0xFFFF, 4 + ng)
            else:
                g1 = _mod_u32_small(ld & 0xFFFF, ng)
                old1 = gates[g1]
                op1 = old1 & 3
                u1 = (old1 >> 2) & 127
                vv1 = (old1 >> 9) & 127
                did_reassoc = False
                if op1 != OP_AND and ((ld >> 16) & 1):
                    ch = u1 if (u1 >= 4 and (gates[u1 - 4] & 3) != OP_AND) else (
                        vv1 if (vv1 >= 4 and (gates[vv1 - 4] & 3) != OP_AND) else 0
                    )
                    other = vv1 if ch == u1 else u1
                    if ch >= 4 and other < ch:
                        cg = ch - 4
                        oc = gates[cg]
                        cu = (oc >> 2) & 127
                        cv = (oc >> 9) & 127
                        a = cu if ((ld >> 20) & 1) else cv
                        c = cv if ((ld >> 20) & 1) else cu
                        if a != other and c != ch:
                            na, nb = (a, other) if a < other else (other, a)
                            ru, rv = (ch, c) if ch < c else (c, ch)
                            w1, v1 = cg, pack_gate_u16(oc & 3, na, nb)
                            w2, v2 = g1, pack_gate_u16(op1, ru, rv)
                            did_reassoc = True
                if not did_reassoc:
                    ld2 = sm64_mix(ld ^ 0x50454550484F4C45)
                    w1 = g1
                    av1 = 4 + w1
                    a1 = _mod_u32_small((ld >> 24) & 0xFFFF, av1)
                    b1r = _mod_u32_small((ld >> 40) & 0xFFFF, av1 - 1)
                    b1 = (b1r + 1) if b1r >= a1 else b1r
                    if a1 > b1:
                        a1, b1 = b1, a1
                    v1 = pack_gate_u16(_mod_u32_small((ld >> 56) & 0xFF, 3), a1, b1)
                    rem_g = ng - w1
                    w2 = w1 + _mod_u32_small(ld2 & 0xFFFF, rem_g + 4)
                    if w2 == w1:
                        w2 = ng + ((ld2 >> 16) & 3)
                    if w2 < ng:
                        av2 = 4 + w2
                        a2 = _mod_u32_small((ld2 >> 16) & 0xFFFF, av2)
                        b2r = _mod_u32_small((ld2 >> 32) & 0xFFFF, av2 - 1)
                        b2 = (b2r + 1) if b2r >= a2 else b2r
                        if a2 > b2:
                            a2, b2 = b2, a2
                        v2 = pack_gate_u16(_mod_u32_small((ld2 >> 48) & 0xFF, 3), a2, b2)
                    else:
                        v2 = _mod_u32_small((ld2 >> 24) & 0xFFFF, 4 + ng)

            wv = [0xAAAA, 0xCCCC, 0xF0F0, 0xFF00] + [0] * ng
            and_mask = 0
            for g in range(ng):
                pk = v1 if g == w1 else (v2 if g == w2 else gates[g])
                op = pk & 3
                a_i, b_i = wv[(pk >> 2) & 127], wv[(pk >> 9) & 127]
                wv[4 + g] = (a_i & b_i) if op == OP_AND else (((a_i ^ b_i) ^ 0xFFFF) if op == OP_XNOR else (a_i ^ b_i))
                if op == OP_AND:
                    and_mask |= 1 << g
            e = 0
            live = 0
            for o in range(4):
                ow = v1 if w1 == ng + o else (v2 if w2 == ng + o else out_w[o])
                e += ((wv[ow] ^ t4["target_tt"][o]) & 0xFFFF).bit_count()
                if ow >= 4:
                    live |= 1 << (ow - 4)
            for g in range(ng - 1, -1, -1):
                if (live >> g) & 1:
                    pk = v1 if g == w1 else (v2 if g == w2 else gates[g])
                    ug = (pk >> 2) & 127
                    vg = (pk >> 9) & 127
                    if ug >= 4:
                        live |= 1 << (ug - 4)
                    if vg >= 4:
                        live |= 1 << (vg - 4)
            lg = live.bit_count()
            la = (live & and_mask).bit_count()
            cand_E = (e << 12) + (((lg << 6) + la) if gate_first else ((la << 6) + lg))
            key = (cand_E << 32) | ((ld >> 32) & MASK32)
            if key < best_key or (key == best_key and ln < win_lane):
                best_key = key
                win_lane = ln
                win_tuple = (w1, v1, w2, v2, e, la, lg)
        evals += 32

        win_E = (best_key >> 32) & MASK32
        ww1, wv1, ww2, wv2, win_err, win_la, win_lg = win_tuple
        accept = False
        if win_E <= cur_E:
            accept = True
        else:
            dE = max(1, min(63, (win_E - cur_E) >> 8))
            thr = const_data["exp_lut"][temp_idx][dE]
            if ((sd >> 48) & 0xFFFF) < thr:
                accept = True
        step_cnt = (step_cnt + 1) & MASK32

        if accept:
            if ww1 < ng:
                gates[ww1] = wv1
            elif ww1 < ng + 4:
                out_w[ww1 - ng] = wv1
            if ww2 < ng:
                gates[ww2] = wv2
            elif ww2 < ng + 4:
                out_w[ww2 - ng] = wv2
            cur_E = win_E
            cur_err = win_err
            met = (win_err << 16) | (((win_lg << 8) | win_la) if gate_first else ((win_la << 8) | win_lg))
            if met < best_m:
                best_m = met
                no_imp = 0
                if win_err == 0:
                    hits += 1
                    do_emit = True
                    emit_lg = win_lg
                    emit_la = win_la
                    emit_step = step_cnt
                    for q in range(6):
                        u[32 + q] = (
                            gates[q * 4]
                            | (gates[q * 4 + 1] << 16)
                            | (gates[q * 4 + 2] << 32)
                            | (gates[q * 4 + 3] << 48)
                        )
                    u[38] = out_w[0] | (out_w[1] << 8) | (out_w[2] << 16) | (out_w[3] << 24)
                    break
            else:
                no_imp += 1
        else:
            no_imp += 1

        if no_imp >= 1024:
            no_imp = 0
            temp_idx = (temp_idx + 1) & 15
            gates = [(u[32 + (g >> 2)] >> ((g & 3) << 4)) & 0xFFFF for g in range(ng)]
            for o in range(4):
                out_w[o] = (u[38] >> (o << 3)) & 0xFF
            cur_err = 0
            cur_E = (((best_m >> 8) & 0xFF) << 6) + (best_m & 0xFF)

    if do_emit and len(out_records) < emit_cap:
        out_records.append(
            _make_sbox_record(
                cfg, warp_gid, R5_KIND_SBOX4, 1, sub_id, 2, 4, 4, ng,
                emit_lg, emit_la, 0, rng, emit_step, out_w, gates, ng
            )
        )

    u[0] = rng
    sv_a = (best_m & 0xFF) if gate_first else ((best_m >> 8) & 0xFF)
    sv_g = ((best_m >> 8) & 0xFF) if gate_first else (best_m & 0xFF)
    u[3] = cur_err | (sv_a << 32)
    u[4] = sv_g | (best_m << 32)
    nflags = (need_base & 1) | ((gate_first & 1) << 4) | ((temp_idx & 15) << 8) | ((no_imp & 0xFFF) << 20)
    u[5] = step_cnt | (nflags << 32)
    u[6] = out_w[0] | (out_w[1] << 8) | (out_w[2] << 16) | (out_w[3] << 24)
    for q in range(6):
        u[7 + q] = (
            gates[q * 4]
            | (gates[q * 4 + 1] << 16)
            | (gates[q * 4 + 2] << 32)
            | (gates[q * 4 + 3] << 48)
        )
    xlo = sm64_mix(best_m ^ u[6] ^ u[7])
    xhi = sm64_mix(rng ^ warp_gid)
    ma = 65535 - (65535 if (best_m >> 16) > 63 else ((best_m >> 16) << 8))
    return evals, hits, xlo, xhi, ma


def _cpu_step_sbox6_warp(
    u: List[int],
    const_data: Dict[str, Any],
    cfg: Dict[str, Any],
    warp_gid: int,
    out_records: List[Dict[str, Any]],
    emit_cap: int,
) -> Tuple[int, int, int, int, int]:
    sub_id = (u[2] >> 32) & MASK32
    t6 = const_data["sbox6"][sub_id]
    n_in = 6
    n_out = t6["n_out"]
    is_gf64 = (sub_id == 0)
    ng = t6["seed_n_gates"] if is_gf64 else 24

    gates = [(u[7 + (g >> 2)] >> ((g & 3) << 4)) & 0xFFFF for g in range(ng)]
    out_w = [(u[6] >> (o << 3)) & 0xFF for o in range(8)]
    rng = u[0]
    cur_err = u[3] & MASK32
    cur_m = (((u[3] >> 32) & 0xFF) << 8) | (u[4] & 0xFF)
    best_m = (u[4] >> 32) & MASK32
    step_cnt = u[5] & MASK32
    flags = (u[5] >> 32) & MASK32
    need_base = flags & 1
    gate_first = (flags >> 4) & 1
    temp_idx = (flags >> 8) & 15
    no_imp = (flags >> 20) & 0xFFF
    cur_E = (cur_err << 12) + (((best_m >> 8) & 0xFF) << 6) + (best_m & 0xFF)

    evals = 0
    hits = 0
    do_emit = False
    emit_lg = t6["seed_n_gates"]
    emit_la = t6["seed_n_and"]
    gf64_steps = max(1, min(16, int(cfg["inner_iters"]) >> 2))
    n_steps = gf64_steps if is_gf64 else (int(cfg["inner_iters"]) * 2)

    if int(cfg["batch_seq"]) == 1 and need_base == 1:
        need_base = 0
        do_emit = True
        n_steps = 0
        hits += 1

    if is_gf64:
        for _st in range(n_steps):
            rng, sd = _sm64_next(rng)
            cands: List[Tuple[int, int, int, int]] = []
            pmask = 0
            for ln in range(32):
                ld = sm64_mix(sd ^ ((ln * 0x9E3779B97F4A7C15) & MASK64) ^ 0x474636344C414E46)
                g1 = _mod_u32_small(ld & 0xFFFF, ng)
                g2 = 255
                old1 = gates[g1]
                op = old1 & 3
                u1 = (old1 >> 2) & 127
                v1 = (old1 >> 9) & 127
                avail = n_in + g1
                mk = (ld >> 16) & 3
                pk1 = old1
                pk2 = 0
                if mk == 0 and op != OP_AND:
                    ch = u1 if (u1 >= n_in and (gates[u1 - n_in] & 3) != OP_AND) else (
                        v1 if (v1 >= n_in and (gates[v1 - n_in] & 3) != OP_AND) else 0
                    )
                    other = v1 if ch == u1 else u1
                    if ch >= n_in and other < ch:
                        cg = ch - n_in
                        oc = gates[cg]
                        cu = (oc >> 2) & 127
                        cv = (oc >> 9) & 127
                        a1 = cu if ((ld >> 24) & 1) else cv
                        c1 = cv if ((ld >> 24) & 1) else cu
                        if a1 != other and c1 != ch:
                            na, nb = (a1, other) if a1 < other else (other, a1)
                            ru, rv = (ch, c1) if ch < c1 else (c1, ch)
                            g2 = cg
                            pk2 = pack_gate_u16(oc & 3, na, nb)
                            pk1 = pack_gate_u16(op, ru, rv)
                if pk1 == old1:
                    nu, nv, nop = u1, v1, op
                    if mk == 1:
                        nop = (OP_XNOR if ((ld >> 24) & 1) else OP_XOR) if op == OP_AND else _mod_u32_small((ld >> 24) & 0xFF, 3)
                    elif mk == 2:
                        nu = _mod_u32_small((ld >> 24) & 0xFFFF, avail)
                        if nu == nv:
                            nu = (nu + 1) if (nu + 1 < avail) else 0
                    else:
                        nv = _mod_u32_small((ld >> 24) & 0xFFFF, avail)
                        if nv == nu:
                            nv = (nv + 1) if (nv + 1 < avail) else 0
                    if nu > nv:
                        nu, nv = nv, nu
                    pk1 = pack_gate_u16(nop, nu, nv)

                pass2 = False
                if pk1 != old1 or g2 != 255:
                    pass2 = True
                    for ps in range(4):
                        if _eval_slp_pair2(n_in, ng, n_out, gates, out_w, g1, pk1, g2, pk2, t6["target_tt"], 0, ps) != 0:
                            pass2 = False
                            break
                if pass2:
                    pmask |= 1 << ln
                cands.append((g1, pk1, g2, pk2))
            evals += 32

            accepted_any = False
            tries = 0
            while pmask != 0 and (not accepted_any) and tries < 4:
                wl = _ctz64(pmask)
                pmask &= pmask - 1
                tries += 1
                wg1, wpk1, wg2, wpk2 = cands[wl]
                sv1 = gates[wg1]
                sv2 = gates[wg2] if wg2 < ng else 0
                gates[wg1] = wpk1
                if wg2 < ng:
                    gates[wg2] = wpk2
                err64 = _eval_slp_chunk64(n_in, ng, n_out, 0, gates, out_w, t6["target_tt"], 0)
                evals += 1
                keep = False
                if err64 == 0:
                    lg, la = _count_live_slp(n_in, ng, n_out, gates, out_w)
                    met = (la << 8) | lg
                    if met <= cur_m:
                        keep = True
                        cur_m = met
                        accepted_any = True
                        if met < best_m:
                            best_m = met
                            hits += 1
                            do_emit = True
                            emit_lg = lg
                            emit_la = la
                if not keep:
                    gates[wg1] = sv1
                    if wg2 < ng:
                        gates[wg2] = sv2
            step_cnt = (step_cnt + 1) & MASK32
            if do_emit:
                break
    else:
        tgt64 = t6["target_tt"][0]
        for _st in range(n_steps):
            rng, sd = _sm64_next(rng)
            best_key = MASK64
            win_lane = 0
            win_tuple = (255, 0, 0, 0, 0)
            for ln in range(32):
                ld = sm64_mix(sd ^ ((ln * 0x9E3779B97F4A7C15) & MASK64) ^ 0x53594D364C414E46)
                w1 = _mod_u32_small(ld & 0xFFFF, ng + 1)
                if w1 < ng:
                    avail = n_in + w1
                    u1 = _mod_u32_small((ld >> 16) & 0xFFFF, avail)
                    vr = _mod_u32_small((ld >> 32) & 0xFFFF, avail - 1)
                    v_1 = (vr + 1) if vr >= u1 else vr
                    if u1 > v_1:
                        u1, v_1 = v_1, u1
                    v1 = pack_gate_u16(_mod_u32_small((ld >> 48) & 0xFF, 3), u1, v_1)
                else:
                    v1 = _mod_u32_small((ld >> 16) & 0xFFFF, n_in + ng)
                ow = v1 if w1 == ng else out_w[0]
                e = 0
                and_mask = 0
                for p in range(4):
                    wv = [0xAAAA, 0xCCCC, 0xF0F0, 0xFF00, 0xFFFF if (p & 1) else 0, 0xFFFF if (p & 2) else 0] + [0] * ng
                    for g in range(ng):
                        pk = v1 if g == w1 else gates[g]
                        op = pk & 3
                        a_i, b_i = wv[(pk >> 2) & 127], wv[(pk >> 9) & 127]
                        wv[n_in + g] = (a_i & b_i) if op == OP_AND else (((a_i ^ b_i) ^ 0xFFFF) if op == OP_XNOR else (a_i ^ b_i))
                        if p == 0 and op == OP_AND:
                            and_mask |= 1 << g
                    exp16 = (tgt64 >> (p << 4)) & 0xFFFF
                    e += ((wv[ow] ^ exp16) & 0xFFFF).bit_count()
                live = (1 << (ow - n_in)) if ow >= n_in else 0
                for g in range(ng - 1, -1, -1):
                    if (live >> g) & 1:
                        pk = v1 if g == w1 else gates[g]
                        ug = (pk >> 2) & 127
                        vg = (pk >> 9) & 127
                        if ug >= n_in:
                            live |= 1 << (ug - n_in)
                        if vg >= n_in:
                            live |= 1 << (vg - n_in)
                lg = live.bit_count()
                la = (live & and_mask).bit_count()
                cand_E = (e << 12) + (((lg << 6) + la) if gate_first else ((la << 6) + lg))
                key = (cand_E << 32) | ((ld >> 32) & MASK32)
                if key < best_key or (key == best_key and ln < win_lane):
                    best_key = key
                    win_lane = ln
                    win_tuple = (w1, v1, e, la, lg)
            evals += 32

            win_E = (best_key >> 32) & MASK32
            ww1, wv1, win_err, win_la, win_lg = win_tuple
            accept = False
            if win_E <= cur_E:
                accept = True
            else:
                dE = max(1, min(63, (win_E - cur_E) >> 8))
                thr = const_data["exp_lut"][temp_idx][dE]
                if ((sd >> 48) & 0xFFFF) < thr:
                    accept = True
            step_cnt = (step_cnt + 1) & MASK32

            if accept:
                if ww1 < ng:
                    gates[ww1] = wv1
                else:
                    out_w[0] = wv1
                cur_E = win_E
                cur_err = win_err
                met = (win_err << 16) | (((win_lg << 8) | win_la) if gate_first else ((win_la << 8) | win_lg))
                if met < best_m:
                    best_m = met
                    no_imp = 0
                    if win_err == 0:
                        hits += 1
                        do_emit = True
                        emit_lg = win_lg
                        emit_la = win_la
                        break
                else:
                    no_imp += 1
            else:
                no_imp += 1

            if no_imp >= 1024:
                no_imp = 0
                temp_idx = (temp_idx + 1) & 15
                gates = [t6["seed_gates"][g] if g < t6["seed_n_gates"] else pack_gate_u16(OP_XOR, 0, 1) for g in range(ng)]
                out_w[0] = t6["seed_out_wires"][0]
                cur_err = 0
                cur_E = ((t6["seed_n_gates"] << 6) + t6["seed_n_and"]) if gate_first else (
                    (t6["seed_n_and"] << 6) + t6["seed_n_gates"]
                )

    if do_emit and len(out_records) < emit_cap:
        out_records.append(
            _make_sbox_record(
                cfg, warp_gid, R5_KIND_SBOX6, 2, sub_id, 3, n_in, n_out, ng,
                emit_lg, emit_la, 0, rng, step_cnt, out_w, gates, ng
            )
        )

    u[0] = rng
    save_la = ((cur_m >> 8) & 0xFF) if is_gf64 else ((best_m & 0xFF) if gate_first else ((best_m >> 8) & 0xFF))
    save_lg = (cur_m & 0xFF) if is_gf64 else (((best_m >> 8) & 0xFF) if gate_first else (best_m & 0xFF))
    u[3] = cur_err | (save_la << 32)
    u[4] = save_lg | (best_m << 32)
    nflags = (need_base & 1) | ((gate_first & 1) << 4) | ((temp_idx & 15) << 8) | ((no_imp & 0xFFF) << 20)
    u[5] = step_cnt | (nflags << 32)
    owp = 0
    for o in range(8):
        owp |= (out_w[o] & 0xFF) << (o << 3)
    u[6] = owp
    nq = (ng + 3) >> 2
    for q in range(nq):
        gw = 0
        for k in range(4):
            gi = q * 4 + k
            if gi < ng:
                gw |= (gates[gi] & 0xFFFF) << (k << 4)
        u[7 + q] = gw
    xlo = sm64_mix(best_m ^ owp ^ u[7])
    xhi = sm64_mix(rng ^ warp_gid)
    ma = 65535 - (best_m & 0xFFFF)
    return evals, hits, xlo, xhi, ma


def cpu_r2_step_batch(
    arena: bytearray,
    const_data: Dict[str, Any],
    cfg: Dict[str, Any],
) -> Tuple[Dict[str, int], List[Dict[str, Any]]]:
    stats = {
        "evals_completed": 0,
        "hits_total": 0,
        "records_emitted": 0,
        "digest_xor_lo": 0,
        "digest_xor_hi": 0,
        "metric_a": 0,
        "metric_b": 0,
        "error_code": 0,
    }
    out_records: List[Dict[str, Any]] = []
    emit_cap = min(int(cfg["max_out_records"]), MAX_EMIT_PER_BATCH)
    n_warps = int(cfg["block_threads"]) >> 5
    grid_blocks = int(cfg["grid_blocks"])

    for wgid in range(grid_blocks):
        for wid in range(n_warps):
            warp_gid = wgid * n_warps + wid
            u = list(struct.unpack_from("<64Q", arena, warp_gid * ARENA_SLOT_BYTES))
            cidx = u[2] & MASK32
            sub_id = (u[2] >> 32) & MASK32
            if cidx == 0 and sub_id == 0:
                ev, ht, xlo, xhi, ma = _cpu_step_aes_linear_warp(u, const_data, cfg, warp_gid, wid, out_records, emit_cap)
            elif cidx == 0 and sub_id == 1:
                ev, ht, xlo, xhi, ma = _cpu_step_aes_full_warp(u, const_data, cfg, warp_gid, out_records, emit_cap)
            elif cidx == 1:
                ev, ht, xlo, xhi, ma = _cpu_step_sbox4_warp(u, const_data, cfg, warp_gid, out_records, emit_cap)
            else:
                ev, ht, xlo, xhi, ma = _cpu_step_sbox6_warp(u, const_data, cfg, warp_gid, out_records, emit_cap)
            struct.pack_into("<64Q", arena, warp_gid * ARENA_SLOT_BYTES, *(x & MASK64 for x in u))
            stats["evals_completed"] += ev
            stats["hits_total"] += ht
            stats["digest_xor_lo"] ^= xlo & MASK64
            stats["digest_xor_hi"] ^= xhi & MASK64
            if ma > stats["metric_a"]:
                stats["metric_a"] = ma

    stats["records_emitted"] = len(out_records)
    return stats, out_records


# ---------------------------------------------------------------------------
# Independent Multi-Basis Witness Verifier (Used by `cert_r5_sbox.py`)
# ---------------------------------------------------------------------------

def load_aes_seeds_sidecar(path: Path = DEFAULT_AES_SEEDS_JSON) -> Dict[int, Dict[str, Any]]:
    raw = _safe_read_bytes(path).decode("utf-8")
    obj, viols = verify_v3.strict_json_loads(raw, path.name)
    if viols or not isinstance(obj, dict) or not isinstance(obj.get("bases"), list):
        raise ValueError(f"Invalid AES seeds sidecar: {path}")
    out: Dict[int, Dict[str, Any]] = {}
    for ent in obj["bases"]:
        bid = int(ent["basis_id"])
        out[bid] = {
            "basis_id": bid,
            "u_gates": [(int(p[0]), int(p[1])) for p in ent["u_gates"]],
            "u_outs": [int(x) for x in ent["u_outs"]],
            "d_gates": [(int(p[0]), int(p[1])) for p in ent["d_gates"]],
            "d_outs": [int(x) for x in ent["d_outs"]],
            "b_gates": [(int(p[0]), int(p[1])) for p in ent["b_gates"]],
            "b_outs": [int(x) for x in ent["b_outs"]],
        }
    return out


def verify_candidate_record(
    rec: Dict[str, Any],
    const_data: Dict[str, Any],
    aes_seeds: Optional[Dict[int, Dict[str, Any]]] = None,
) -> Tuple[bool, Dict[str, Any]]:
    """Independently verify any emitted Round-5 `R2CandidateRecord` on CPU from scratch!"""
    if rec["hunt_id"] != R5_HUNT_ID_SBOX:
        return False, {"reason": "bad_hunt_id"}
    kind = rec["kind_id"]
    if kind not in (R5_KIND_AES_MULTI, R5_KIND_SBOX4, R5_KIND_SBOX6):
        return False, {"reason": "bad_kind_id"}

    pay = rec["payload_u64"]
    p0 = pay[0]
    cidx = p0 & 0xFF
    sub_id = (p0 >> 8) & 0xFF
    mode_tag = (p0 >> 16) & 0xFF
    n_in = (p0 >> 24) & 0xFF
    n_out = (p0 >> 32) & 0xFF
    n_gates = (p0 >> 40) & 0xFF
    lg_claim = (p0 >> 48) & 0xFF
    la_claim = (p0 >> 56) & 0xFF
    err_claim = pay[1] & 0xFFFF
    step_idx = (pay[1] >> 32) & MASK32
    out_w = [(pay[3] >> (o << 3)) & 0xFF for o in range(8)]

    slo = sm64_mix(pay[0] ^ pay[2] ^ pay[3])
    shi = sm64_mix(pay[1] ^ 0x53424F5852353031)
    for k in range(4, 24):
        slo = sm64_mix(slo ^ pay[k])
        shi = sm64_mix((shi + pay[k] + 0x9E3779B97F4A7C15) & MASK64)
    if slo != rec["sig_lo"] or shi != rec["sig_hi"]:
        return False, {"reason": "sbox_sig_mismatch"}

    # 1. Multi-Basis AES Linear Layer (`cidx=0, mode_tag=10/11/12, sub_id=basis_id in 0..63`)
    if kind == R5_KIND_AES_MULTI and cidx == 0 and mode_tag in (10, 11, 12):
        basis_id = sub_id
        if basis_id >= N_AES_BASES:
            return False, {"reason": "bad_aes_basis_id"}
        layer = mode_tag - 10
        ab = const_data["aes_bases"][basis_id]
        tgts = ab["u_targets"] if layer == 0 else (ab["d_targets"] if layer == 1 else ab["b_targets"])
        gates_packed = [(pay[4 + (g >> 2)] >> ((g & 3) << 4)) & 0xFFFF for g in range(n_gates)]
        base = [1 << i for i in range(n_in)]
        pairs: List[Tuple[int, int]] = []
        for pk in gates_packed:
            op, gu, gv = unpack_gate_u16(pk)
            if op != OP_XOR or gu >= len(base) or gv >= len(base):
                return False, {"reason": "bad_linear_gate"}
            pairs.append((gu, gv))
            base.append(base[gu] ^ base[gv])
        wire_of = {val: idx for idx, val in enumerate(base)}
        if not all(t in wire_of for t in tgts):
            return False, {"reason": "linear_layer_incomplete"}
        l_outs = [wire_of[t] for t in tgts]

        if aes_seeds is None:
            aes_seeds = load_aes_seeds_sidecar()
        bl = aes_seeds[basis_id]
        ug, uo = (pairs, l_outs) if layer == 0 else (bl["u_gates"], bl["u_outs"])
        dg, do = (pairs, l_outs) if layer == 1 else (bl["d_gates"], bl["d_outs"])
        bg, bo = (pairs, l_outs) if layer == 2 else (bl["b_gates"], bl["b_outs"])
        full_gates, full_outs = assemble_aes_from_linear_layers(ug, uo, dg, do, bg, bo)
        if eval_slp_256(8, full_gates, full_outs) != const_data["aes_global"]["target_tt"]:
            return False, {"reason": "spliced_aes_256_mismatch"}
        if not verify_aes_byte_exact(full_gates, full_outs):
            return False, {"reason": "spliced_aes_fips197_mismatch"}
        lg, la = _count_live_slp(8, len(full_gates), 8, full_gates, full_outs)
        return True, {
            "kind": "AES_LINEAR_SPLICE",
            "cidx": 0,
            "basis_id": basis_id,
            "layer": ("U", "D", "B")[layer],
            "layer_gates": n_gates,
            "layer_pairs": pairs,
            "layer_outs": l_outs,
            "n_in": 8,
            "n_out": 8,
            "total_gates": len(full_gates),
            "live_gates": lg,
            "live_ands": la,
            "verified_inputs": 256,
            "gates_u16": full_gates,
            "out_wires": full_outs,
        }

    # 2. Multi-Seed AES Full Circuit (`cidx=0, sub_id=1, mode_tag=0 or 4`)
    if kind == R5_KIND_AES_MULTI and cidx == 0 and sub_id == 1:
        ag = const_data["aes_global"]
        basis_id = (pay[1] >> 16) & 0xFF
        seed_idx = (pay[1] >> 24) & 0xFF
        if seed_idx >= 2:
            return False, {"reason": "bad_aes_seed_idx"}
        ng_seed = ag["seed_n_gates"][seed_idx]
        if mode_tag == 0:
            gates = list(ag["seed_gates"][seed_idx])
            ow = list(ag["seed_out_wires"][seed_idx])
        elif mode_tag == 4:
            diff_cnt = step_idx
            if diff_cnt > 40:
                return False, {"reason": "aes_diff_cnt_overflow"}
            gates = list(ag["seed_gates"][seed_idx])
            ow = list(out_w[:8])
            for dk in range(diff_cnt):
                ent = (pay[4 + (dk >> 1)] >> ((dk & 1) << 5)) & MASK32
                g_idx = ent & 0xFF
                pk = (ent >> 8) & 0xFFFF
                op, gu, gv = unpack_gate_u16(pk)
                if g_idx >= ng_seed or op > 2 or gu >= 8 + g_idx or gv >= 8 + g_idx:
                    return False, {"reason": "bad_aes_diff_gate"}
                gates[g_idx] = pk
        else:
            return False, {"reason": "unsupported_aes_mode_tag"}
        if eval_slp_256(8, gates, ow) != ag["target_tt"] or (not verify_aes_byte_exact(gates, ow)):
            return False, {"reason": "aes_256_mismatch"}
        lg, la = _count_live_slp(8, len(gates), 8, gates, ow)
        if lg != lg_claim or la != la_claim or err_claim != 0:
            return False, {"reason": "aes_metric_mismatch", "got": (lg, la), "claim": (lg_claim, la_claim)}
        return True, {
            "kind": "AES_FULL_SLP",
            "cidx": 0,
            "sub_id": 1,
            "seed_idx": seed_idx,
            "basis_id": basis_id,
            "mode_tag": mode_tag,
            "n_in": 8,
            "n_out": 8,
            "total_gates": len(gates),
            "live_gates": lg,
            "live_ands": la,
            "verified_inputs": 256,
            "gates_u16": gates,
            "out_wires": ow,
        }

    # 3. 4-Bit Cryptographic S-Boxes (`kind=2, cidx=1, sub_id=0..3`)
    if kind == R5_KIND_SBOX4 and cidx == 1 and sub_id < 4:
        t4 = const_data["sbox4"][sub_id]
        gates = [(pay[4 + (g >> 2)] >> ((g & 3) << 4)) & 0xFFFF for g in range(n_gates)]
        ow = out_w[:4]
        wv = [0xAAAA, 0xCCCC, 0xF0F0, 0xFF00] + [0] * n_gates
        for g, pk in enumerate(gates):
            op, gu, gv = unpack_gate_u16(pk)
            if gu >= 4 + g or gv >= 4 + g or op > 2:
                return False, {"reason": "bad_sbox4_gate"}
            a, b = wv[gu], wv[gv]
            wv[4 + g] = (a & b) if op == OP_AND else (((a ^ b) ^ 0xFFFF) if op == OP_XNOR else (a ^ b))
        err = sum(((wv[ow[o]] ^ t4["target_tt"][o]) & 0xFFFF).bit_count() for o in range(4))
        lg, la = _count_live_slp(4, n_gates, 4, gates, ow)
        if err != 0 or err != err_claim or lg != lg_claim or la != la_claim:
            return False, {"reason": "sbox4_verify_fail", "got": (err, lg, la), "claim": (err_claim, lg_claim, la_claim)}
        return True, {
            "kind": "SBOX4_SLP",
            "cidx": 1,
            "sub_id": sub_id,
            "name": t4["name"],
            "n_in": 4,
            "n_out": 4,
            "total_gates": n_gates,
            "live_gates": lg,
            "live_ands": la,
            "verified_inputs": 16,
            "gates_u16": gates,
            "out_wires": ow,
        }

    # 4. 6-Bit GF64-INV & Hard Symmetrics (`kind=3, cidx=2, sub_id=0..4`)
    if kind == R5_KIND_SBOX6 and cidx == 2 and sub_id < 5:
        t6 = const_data["sbox6"][sub_id]
        gates = [(pay[4 + (g >> 2)] >> ((g & 3) << 4)) & 0xFFFF for g in range(n_gates)]
        ow = out_w[: t6["n_out"]]
        got = eval_slp_64(6, gates, ow)
        exp = t6["target_tt"][: t6["n_out"]]
        err = sum((got[o] ^ exp[o]).bit_count() for o in range(t6["n_out"]))
        lg, la = _count_live_slp(6, n_gates, t6["n_out"], gates, ow)
        if err != 0 or err != err_claim or lg != lg_claim or la != la_claim:
            return False, {"reason": "sbox6_verify_fail", "got": (err, lg, la), "claim": (err_claim, lg_claim, la_claim)}
        return True, {
            "kind": "SBOX6_SLP",
            "cidx": 2,
            "sub_id": sub_id,
            "name": t6["name"],
            "n_in": 6,
            "n_out": t6["n_out"],
            "total_gates": n_gates,
            "live_gates": lg,
            "live_ands": la,
            "verified_inputs": 64,
            "gates_u16": gates,
            "out_wires": ow,
        }

    return False, {"reason": "unknown_kind"}


# ---------------------------------------------------------------------------
# Pure CPU-Only Self-Test (NO GPU Launches!)
# ---------------------------------------------------------------------------

def run_cpu_self_test(
    const_path: Path = DEFAULT_CONST_BIN,
    aes_seeds_path: Path = DEFAULT_AES_SEEDS_JSON,
) -> Dict[str, Any]:
    raw_const = _safe_read_bytes(const_path)
    const_data = parse_r5_sbox_const(raw_const)
    aes_seeds = load_aes_seeds_sidecar(aes_seeds_path)
    assert len(raw_const) == CONST_TOTAL_BYTES
    assert len(const_data["aes_bases"]) == N_AES_BASES
    assert len(aes_seeds) == N_AES_BASES

    # 1. Verify exact 65% AES / 35% non-AES period-100 block schedule!
    aes_lin_cnt = 0
    aes_full_cnt = 0
    s4_cnt = [0, 0, 0, 0]
    s6_cnt = [0, 0, 0, 0, 0]
    for wgid in range(20, 120):
        cidx, sub = _sched_r5_block(wgid)
        if cidx == 0 and sub == 0:
            aes_lin_cnt += 1
        elif cidx == 0 and sub == 1:
            aes_full_cnt += 1
        elif cidx == 1:
            s4_cnt[sub] += 1
        else:
            s6_cnt[sub] += 1
    assert aes_lin_cnt == 50 and aes_full_cnt == 15, (aes_lin_cnt, aes_full_cnt)
    assert s4_cnt == [5, 5, 5, 5] and s6_cnt == [3, 3, 3, 3, 3], (s4_cnt, s6_cnt)

    # 2. Verify ALL 64/64 distinct GL(8,2) AES bases assemble & pass 256/256 FIPS-197!
    distinct_keys = set()
    best_basis_tot = 999
    for bid in range(N_AES_BASES):
        ab = const_data["aes_bases"][bid]
        sc = aes_seeds[bid]
        distinct_keys.add((frozenset(ab["u_targets"]), tuple(sorted(ab["b_targets"]))))
        fg, fo = assemble_aes_from_linear_layers(
            sc["u_gates"], sc["u_outs"], sc["d_gates"], sc["d_outs"], sc["b_gates"], sc["b_outs"]
        )
        assert len(fg) == ab["seed_tot_gates"]
        assert eval_slp_256(8, fg, fo) == const_data["aes_global"]["target_tt"]
        assert verify_aes_byte_exact(fg, fo)
        if len(fg) < best_basis_tot:
            best_basis_tot = len(fg)
    assert len(distinct_keys) == N_AES_BASES, f"Expected {N_AES_BASES} distinct bases, got {len(distinct_keys)}"

    # 3. Run 12-block (96-warp) CPU-only replay across 2 batches (covering ALL 11 modes & ALL 9/9 S-Boxes!)
    grid_blocks = 12
    block_threads = 256
    arena_bytes = grid_blocks * 8 * ARENA_SLOT_BYTES
    cfg_init = {
        "abi_magic": R2_ABI_MAGIC,
        "hunt_id": R5_HUNT_ID_SBOX,
        "slot_id": 1,
        "seed_u64": 0x5235435055544553,
        "batch_seq": 0,
        "work_offset": 0,
        "inner_iters": 1,
        "grid_blocks": grid_blocks,
        "block_threads": block_threads,
        "max_out_records": 128,
        "arena_bytes": arena_bytes,
        "const_bytes": len(raw_const),
        "aux_flags": 0,
    }
    arena, st0 = cpu_r2_init_state(const_data, cfg_init)
    cfg_b1 = dict(cfg_init, batch_seq=1, inner_iters=1)
    st1, recs1 = cpu_r2_step_batch(arena, const_data, cfg_b1)
    cfg_b2 = dict(cfg_init, batch_seq=2, inner_iters=1)
    st2, recs2 = cpu_r2_step_batch(arena, const_data, cfg_b2)

    sbox_seen: Dict[str, Tuple[int, int]] = {}
    verified_ok = 0
    for rec in recs1 + recs2:
        ok, info = verify_candidate_record(rec, const_data, aes_seeds)
        assert ok, f"Record verify failed: {info}"
        verified_ok += 1
        if info["kind"] in ("AES_FULL_SLP", "AES_LINEAR_SPLICE"):
            prev = sbox_seen.get("AES_8x8_FIPS197")
            cur = (info["live_gates"], info["live_ands"])
            if prev is None or cur < prev:
                sbox_seen["AES_8x8_FIPS197"] = cur
        elif info["kind"] in ("SBOX4_SLP", "SBOX6_SLP"):
            prev = sbox_seen.get(info["name"])
            cur = (info["live_gates"], info["live_ands"])
            if prev is None or cur < prev:
                sbox_seen[info["name"]] = cur

    exp_9 = {
        "AES_8x8_FIPS197", "SKINNY-4", "PRESENT", "PRINCE", "GF16-INV",
        "GF64-INV", "EXACT_3_6", "TH_3_6", "MOD3_0_6",
    }
    assert set(sbox_seen.keys()) == exp_9, f"Missing S-Box targets: {exp_9 - set(sbox_seen.keys())}"

    # 4. Test `mode_tag = 4` diff record packing on BOTH AES seeds (seed 0 & seed 1)
    ag = const_data["aes_global"]
    diff_checks = 0
    for sidx in range(2):
        dg = list(ag["seed_gates"][sidx])
        for gi, pk in enumerate(dg):
            op, gu, gv = unpack_gate_u16(pk)
            if op == OP_XOR and gu != gv:
                dg[gi] = pack_gate_u16(OP_XOR, gv, gu)
                break
        rec_d = _make_aes_full_record(
            cfg_b1, 900 + sidx, 4, sidx, ag["seed_basis_id"][sidx],
            ag["seed_n_gates"][sidx], ag["seed_n_gates"][sidx], ag["seed_n_and"][sidx],
            0x12345678, ag["seed_out_wires"][sidx], dg, ag["seed_gates"][sidx]
        )
        ok_d, info_d = verify_candidate_record(rec_d, const_data, aes_seeds)
        assert ok_d and info_d["mode_tag"] == 4 and info_d["verified_inputs"] == 256
        diff_checks += 1

    # 5. Test `mode_tag = 10/11/12` multi-basis AES linear splice across b=0, b=1, b=63!
    lin_checks = 0
    for bid in (0, 1, 63):
        sc = aes_seeds[bid]
        for layer_idx, (g_key, n_in, n_tgt) in enumerate((("u_gates", 8, 22), ("d_gates", 13, 6), ("b_gates", 18, 8))):
            gp = [pack_gate_u16(OP_XOR, u_v, v_v) for (u_v, v_v) in sc[g_key]]
            rec_l = _make_sbox_record(
                cfg_b1, 1000 + bid * 4 + layer_idx, R5_KIND_AES_MULTI, 0, bid, 10 + layer_idx,
                n_in, n_tgt, len(gp), len(gp), 0, 0, 0xABCD, 1, [0] * 8, gp, len(gp)
            )
            ok_l, info_l = verify_candidate_record(rec_l, const_data, aes_seeds)
            assert ok_l and info_l["kind"] == "AES_LINEAR_SPLICE" and info_l["basis_id"] == bid
            lin_checks += 1

    return {
        "schema": "r5_sbox_wr_cpu_self_test_v1",
        "verdict": "PASS",
        "const_bytes": len(raw_const),
        "n_distinct_gl82_bases_verified_256": len(distinct_keys),
        "best_aes_basis_gates": best_basis_tot,
        "schedule_period100_aes_pct": aes_lin_cnt + aes_full_cnt,
        "schedule_period100_non_aes_pct": sum(s4_cnt) + sum(s6_cnt),
        "init_evals": st0["evals_completed"],
        "batch1_records": len(recs1),
        "batch2_records": len(recs2),
        "records_verified_ok": verified_ok,
        "sbox_baselines_seen": {k: list(v) for k, v in sorted(sbox_seen.items())},
        "aes_diff_mode4_checks": diff_checks,
        "aes_multi_basis_splice_checks": lin_checks,
    }


# ---------------------------------------------------------------------------
# Live RX 7900 XTX Bit-Exact GPU == CPU Smoke Test (NOT run during offline build!)
# ---------------------------------------------------------------------------

def _rec_sort_key(r: Dict[str, Any]) -> Tuple[int, int, int, int, int]:
    return (r["work_id"], r["kind_id"], r["score_q16"], r["sig_lo"], r["sig_hi"])


def run_gpu_cpu_smoke_test(
    hsaco_path: Path = DEFAULT_HSACO_PATH,
    const_path: Path = DEFAULT_CONST_BIN,
    aes_seeds_path: Path = DEFAULT_AES_SEEDS_JSON,
    slot_id: int = 1,
) -> Dict[str, Any]:
    raw_const = _safe_read_bytes(const_path)
    const_data = parse_r5_sbox_const(raw_const)
    aes_seeds = load_aes_seeds_sidecar(aes_seeds_path)
    hsaco_b3 = verify_v3.blake3_hash(_safe_read_bytes(hsaco_path))

    smoke_blocks = 16
    smoke_threads = 256
    smoke_arena_bytes = smoke_blocks * 8 * ARENA_SLOT_BYTES
    seed = 0x523553424F58534D
    max_out = 256

    cfg_init = {
        "abi_magic": R2_ABI_MAGIC,
        "hunt_id": R5_HUNT_ID_SBOX,
        "slot_id": slot_id,
        "seed_u64": seed,
        "batch_seq": 0,
        "work_offset": 0,
        "inner_iters": 2,
        "grid_blocks": smoke_blocks,
        "block_threads": smoke_threads,
        "max_out_records": max_out,
        "arena_bytes": smoke_arena_bytes,
        "const_bytes": len(raw_const),
        "aux_flags": 0,
    }
    with GR.GpuSlotLease(
        who="r5-sbox-wr-smoke",
        what="r5_sbox_wr bit-exact GPU==CPU replay smoke (<5s)",
        evidence=str(hsaco_path),
    ) as lease:
        actual_slot = int(lease.slot_idx or 0)
        cfg_init["slot_id"] = actual_slot
        cfg_b1 = dict(cfg_init, batch_seq=1, work_offset=0, inner_iters=2)
        cfg_b2 = dict(cfg_init, batch_seq=2, work_offset=smoke_blocks * smoke_threads * 2, inner_iters=2)

        runner = GR.HipModuleRunner(hsaco_path=hsaco_path)
        try:
            d_const = runner.upload_bytes(raw_const)
            d_arena = runner.zeros(smoke_arena_bytes)
            d_cfg = runner.zeros(128)
            d_stats = runner.zeros(64)
            d_out = runner.zeros(max_out * 256)

            def _upload_into(dst_ptr: ctypes.c_void_p, payload: bytes) -> None:
                buf = (ctypes.c_uint8 * len(payload)).from_buffer_copy(payload)
                runner._check(
                    runner.dll.hipMemcpyAsync(
                        dst_ptr, ctypes.byref(buf), len(payload), GR.HIP_MEMCPY_HOST_TO_DEVICE, runner.stream
                    ),
                    "hipMemcpyAsync H2D",
                )
                runner.sync_stream()

            runner.memset_async(d_arena, 0, smoke_arena_bytes)
            runner.memset_async(d_stats, 0, 64)
            _upload_into(d_cfg, pack_dispatch_config(cfg_init))
            runner.launch("r2_init_state", smoke_blocks * smoke_threads, [d_arena, d_const, d_cfg, d_stats], block_x=smoke_threads)
            gpu_init_st = unpack_batch_stats(runner.download_bytes(d_stats, 64))
            gpu_arena0 = runner.download_bytes(d_arena, smoke_arena_bytes)

            runner.memset_async(d_stats, 0, 64)
            _upload_into(d_cfg, pack_dispatch_config(cfg_b1))
            t1_0 = time.perf_counter_ns()
            runner.launch("r2_step_batch", smoke_blocks * smoke_threads, [d_arena, d_const, d_cfg, d_stats, d_out], block_x=smoke_threads)
            t1_ns = time.perf_counter_ns() - t1_0
            gpu_st1 = unpack_batch_stats(runner.download_bytes(d_stats, 64))
            gpu_recs1_raw = runner.download_bytes(d_out, gpu_st1["records_emitted"] * 256)
            gpu_recs1 = [unpack_candidate_record(gpu_recs1_raw, i * 256) for i in range(gpu_st1["records_emitted"])]

            runner.memset_async(d_stats, 0, 64)
            _upload_into(d_cfg, pack_dispatch_config(cfg_b2))
            t2_0 = time.perf_counter_ns()
            runner.launch("r2_step_batch", smoke_blocks * smoke_threads, [d_arena, d_const, d_cfg, d_stats, d_out], block_x=smoke_threads)
            t2_ns = time.perf_counter_ns() - t2_0
            gpu_st2 = unpack_batch_stats(runner.download_bytes(d_stats, 64))
            gpu_recs2_raw = runner.download_bytes(d_out, gpu_st2["records_emitted"] * 256)
            gpu_recs2 = [unpack_candidate_record(gpu_recs2_raw, i * 256) for i in range(gpu_st2["records_emitted"])]
            gpu_arena2 = runner.download_bytes(d_arena, smoke_arena_bytes)
            lease.set_outcome("completed", f"replay_smoke b1_ms={t1_ns // 1000000}")
        finally:
            runner.close()

    cpu_arena, cpu_init_st = cpu_r2_init_state(const_data, cfg_init)
    cpu_arena0 = bytes(cpu_arena)
    cpu_st1, cpu_recs1 = cpu_r2_step_batch(cpu_arena, const_data, cfg_b1)
    cpu_st2, cpu_recs2 = cpu_r2_step_batch(cpu_arena, const_data, cfg_b2)
    cpu_arena2 = bytes(cpu_arena)

    verified_ok = 0
    verified_fail = 0
    for rec in gpu_recs1 + gpu_recs2:
        ok, _ = verify_candidate_record(rec, const_data, aes_seeds)
        if ok:
            verified_ok += 1
        else:
            verified_fail += 1

    replay_ok = (
        gpu_init_st == cpu_init_st
        and gpu_arena0 == cpu_arena0
        and gpu_st1 == cpu_st1
        and gpu_st2 == cpu_st2
        and gpu_arena2 == cpu_arena2
        and sorted(gpu_recs1, key=_rec_sort_key) == sorted(cpu_recs1, key=_rec_sort_key)
        and sorted(gpu_recs2, key=_rec_sort_key) == sorted(cpu_recs2, key=_rec_sort_key)
        and verified_fail == 0
        and gpu_init_st["error_code"] == 0
        and gpu_st1["error_code"] == 0
        and gpu_st2["error_code"] == 0
    )
    return {
        "schema": "r5_sbox_wr_replay_smoke_v1",
        "verdict": "PASS" if replay_ok else "FAIL",
        "hsaco_blake3": hsaco_b3.hex(),
        "init_stats_match": gpu_init_st == cpu_init_st,
        "arena0_bit_exact": gpu_arena0 == cpu_arena0,
        "batch1_stats_match": gpu_st1 == cpu_st1,
        "batch2_stats_match": gpu_st2 == cpu_st2,
        "arena2_bit_exact": gpu_arena2 == cpu_arena2,
        "batch1_wall_ns": t1_ns,
        "batch2_wall_ns": t2_ns,
        "records_verified_ok": verified_ok,
        "records_verified_fail": verified_fail,
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description="Bit-exact CPU replay & smoke test for r5_sbox_wr (Round 5 Slot 1)")
    ap.add_argument("--cpu-self-test", action="store_true")
    ap.add_argument("--smoke-test", action="store_true")
    ap.add_argument("--hsaco", type=Path, default=DEFAULT_HSACO_PATH)
    ap.add_argument("--const-file", "--const-bin", dest="const_file", type=Path, default=DEFAULT_CONST_BIN)
    ap.add_argument("--aes-seeds", type=Path, default=DEFAULT_AES_SEEDS_JSON)
    ap.add_argument("--slot-id", type=int, default=1)
    args = ap.parse_args(argv)
    if args.cpu_self_test:
        res = run_cpu_self_test(args.const_file, args.aes_seeds)
        print(json.dumps(res, indent=2))
        return 0 if res["verdict"] == "PASS" else 1
    if args.smoke_test:
        res = run_gpu_cpu_smoke_test(args.hsaco, args.const_file, args.aes_seeds, args.slot_id)
        print(json.dumps(res, indent=2))
        return 0 if res["verdict"] == "PASS" else 1
    ap.print_help()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
