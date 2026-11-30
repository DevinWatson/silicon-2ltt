"""100% Bit-Exact Pure-Integer CPU Reference Replay & Witness Verifier (`hunts_r3/silicon_native`).

Mirrors `hunts_r3/silicon_native/r3_silicon_native.hip` (`r2_init_state` and `r2_step_batch`)
bit-for-bit in pure integer arithmetic across ALL 3 Round-4 pure-silicon sub-tracks:
  * `kind_id = 1`: Open ETP-Style Magma Laws & Sharp n >= 5..8 Separating Model Engine
                   (order-2 exhaustive 16, order3_bank[128], order4_bank[128], etp_law_pool[64],
                   and 32-lane HC across n=3..8!)
  * `kind_id = 2`: Dual Boolean-Hypercube Exact Pareto Frontier (`bool6` n=6 s<=14 AND
                   open `bool7` n=7 128-bit s<=16 Multiplicative Complexity frontier!)
  * `kind_id = 3`: 8 Hard Crypto/ISA Target Bit-Vector Minimization (s=2..12 ops,
                   W in {8, 16, 32, 64}, in_width in {4, 8, 64})

Strictly ZERO floats, ZERO `/` true division, ZERO `math`/`random` float APIs.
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
from build_const_r3_native import (  # noqa: E402
    BOOL_OP_IS_NL,
    BV_OP_ADD,
    BV_OP_AND,
    BV_OP_CLMUL,
    BV_OP_MUL,
    BV_OP_NOT,
    BV_OP_OR,
    BV_OP_SHL,
    BV_OP_SHR,
    BV_OP_SUB,
    BV_OP_XOR,
    BV_TARGET_SPECS,
    DEFAULT_CONST_BIN,
    MASK32,
    MASK64,
    MAX_BOOL6_GATES,
    MAX_BOOL7_GATES,
    MAX_BV_INSTS,
    N_BV_TARGETS,
    ast_to_term,
    canon_eq,
    check_magma_eq,
    clmul_lo_w,
    eq_num_vars,
    eq_total_ops,
    eval_bool6_circuit,
    eval_bool7_circuit,
    eval_bv12_expr,
    eval_bv_target_exact,
    eval_term_m3,
    eval_term_m4,
    eval_term_magma,
    format_bv12_expr,
    format_eq,
    fwht_and_ac64,
    fwht_and_ac128,
    is_magma_nondegenerate,
    is_var_specialization,
    magma4_sat_eq,
    mirror_eq,
    mobius_anf64,
    mobius_anf128,
    pack_bool_gate,
    pack_bv_inst,
    parse_r3_native_const,
    prune_and_canon_bv12_expr,
    prune_bool6_circuit,
    prune_bool7_circuit,
    sm64_mix,
    sm64_next,
    term_to_ast,
    unpack_bool_gate,
    unpack_bv12_expr,
    unpack_bv_inst,
    unpack_order3_m18_to_tbl8,
    unpack_order4_m32_to_tbl8,
)

# Frozen R2_ABI_V1 constants (hunts_r2/native/r2_abi.h)
R2_ABI_MAGIC: int = 0x3156494241325200
R2_QUEUE_FILE_MAGIC: int = 0x3156513252424200
R3_HUNT_ID_NATIVE: int = 3
R3_KIND_EQ_THEORY: int = 1
R3_KIND_BOOL6_PARETO: int = 2
R3_KIND_BV_SUPEROPT: int = 3
R2_PAYLOAD_U64_COUNT: int = 24
R3_ARENA_INIT_MAGIC_HI: int = 0x52334E4100000000
MAX_EMIT_PER_BATCH: int = 40
WARP_SLOT_BYTES: int = 4096

DEFAULT_HSACO_PATH: Path = Path(r"E:\math-big-bang-v2\hunts_r3\hsaco\r3_silicon_native.hsaco")


# ---------------------------------------------------------------------------
# Struct Pack / Unpack & `.r2q` Framing (`R2_ABI_V1`)
# ---------------------------------------------------------------------------

def pack_dispatch_config(cfg: Dict[str, Any]) -> bytes:
    res = cfg.get("reserved", (0, 0, 0, 0))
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
        int(res[0]) & MASK64,
        int(res[1]) & MASK64,
        int(res[2]) & MASK64,
        int(res[3]) & MASK64,
    )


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


def pack_candidate_record(rec: Dict[str, Any]) -> bytes:
    pl = list(rec["payload_u64"])
    assert len(pl) == R2_PAYLOAD_U64_COUNT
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
        *(int(x) & MASK64 for x in pl),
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


SAFE_READ_RETRIES: int = 40
SAFE_READ_SLEEP_MS: int = 25


def _sleep_ms(ms: int) -> None:
    if ms <= 0:
        return
    if os.name == "nt":
        ctypes.windll.kernel32.Sleep(ctypes.c_uint32(int(ms)))
    else:
        sec = (int(ms) + 999) // 1000
        if sec > 0:
            time.sleep(sec)


def _safe_read_bytes(path: Path) -> bytes:
    """Read file bytes with 40 x 25 ms pure-integer Win32 retry on transient NTFS/Defender locks."""
    last_exc: Optional[OSError] = None
    for attempt in range(SAFE_READ_RETRIES):
        try:
            return path.read_bytes()
        except FileNotFoundError:
            raise
        except (PermissionError, OSError) as exc:
            last_exc = exc
            if attempt + 1 < SAFE_READ_RETRIES:
                _sleep_ms(SAFE_READ_SLEEP_MS)
    assert last_exc is not None
    raise last_exc


def _safe_read_text(path: Path, encoding: str = "utf-8") -> str:
    return _safe_read_bytes(path).decode(encoding)


def read_and_verify_r2q_file(path: Path) -> Tuple[Dict[str, Any], Dict[str, int], List[Dict[str, Any]], str]:
    raw = _safe_read_bytes(path)
    if len(raw) < 128 + 64 + 32:
        raise ValueError(f"Truncated .r2q file ({len(raw)} B): {path}")
    body = raw[:-32]
    digest_got = raw[-32:]
    digest_exp = verify_v3.blake3_hash(body)
    if digest_got != digest_exp:
        raise ValueError(f"BLAKE3 mismatch on {path.name}: got={digest_got.hex()} exp={digest_exp.hex()}")
    ht = struct.unpack_from("<QIIIIQQQQQQ32s2Q8x", body, 0)
    if ht[0] != R2_QUEUE_FILE_MAGIC:
        raise ValueError(f"Bad R2_QUEUE_FILE_MAGIC 0x{ht[0]:016x} in {path.name}")
    rec_cnt = ht[4]
    exp_len = 128 + 64 + rec_cnt * 256
    if len(body) != exp_len:
        raise ValueError(f"Framing length mismatch in {path.name}: body={len(body)} exp={exp_len}")
    hdr: Dict[str, Any] = {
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
        0,
        0,
    )
    body = hdr + pack_batch_stats(stats) + b"".join(pack_candidate_record(r) for r in records)
    b3 = verify_v3.blake3_hash(body)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_bytes(body + b3)
    return b3.hex()


# ---------------------------------------------------------------------------
# Bit-Exact Mirror Helpers Matching `r3_silicon_native.hip`
# ---------------------------------------------------------------------------

def _mod_u32_small(x: int, m: int) -> int:
    if m <= 1:
        return 0
    return (x & 0xFFFF) % m


def _wgid_to_kind(wgid: int) -> int:
    m20 = _mod_u32_small(wgid, 20)
    if m20 < 7:
        return R3_KIND_EQ_THEORY
    if m20 < 14:
        return R3_KIND_BOOL6_PARETO
    return R3_KIND_BV_SUPEROPT


def _wgid_is_bool7(wgid: int) -> bool:
    m20 = _mod_u32_small(wgid, 20)
    return 9 <= m20 < 14


def _archive_slot_order(idx: int) -> int:
    if idx < 16:
        return 4
    if idx < 32:
        return 5
    if idx < 52:
        return 6
    if idx < 72:
        return 7
    return 8


def _order_archive_base(n: int) -> int:
    if n == 4:
        return 0
    if n == 5:
        return 16
    if n == 6:
        return 32
    if n == 7:
        return 52
    return 72


def _order_archive_len(n: int) -> int:
    if n == 4:
        return 16
    if n == 5:
        return 16
    if n == 6:
        return 20
    if n == 7:
        return 20
    return 24


def _read_slot_hdr(arena: bytearray, base: int) -> List[int]:
    return list(struct.unpack_from("<8Q", arena, base))


def _write_slot_hdr(arena: bytearray, base: int, hdr: Sequence[int]) -> None:
    struct.pack_into("<8Q", arena, base, *(int(x) & MASK64 for x in hdr))


def _check_and_mark_seen(arena: bytearray, base: int, hdr: List[int], sig: int) -> bool:
    sig &= MASK64
    seen = struct.unpack_from("<64Q", arena, base + 64)
    for v in seen:
        if v == sig:
            return False
    idx = hdr[6] & 63
    struct.pack_into("<Q", arena, base + 64 + idx * 8, sig)
    hdr[6] = (hdr[6] + 1) & MASK64
    return True


# --- Track 1 Mirror ---

def _gen_random_term_cpu(rng: int, k_ops: int, cb: Dict[str, Any]) -> Tuple[int, int]:
    off = cb["shape_off"][k_ops]
    cnt = cb["shape_cnt"][k_ops]
    rng, r = sm64_next(rng)
    sh = cb["tree_shapes"][off + _mod_u32_small(r & 0xFFFF, cnt)]
    length = (sh >> 22) & 15
    out = sh & 0x1FC00000
    vm = 0
    rng, rv = sm64_next(rng)
    for i in range(length):
        tok = (sh >> (i << 1)) & 3
        if tok == 3:
            out |= 3 << (i << 1)
        else:
            v = _mod_u32_small(rv & 0x1F, 3)
            rv >>= 5
            out |= v << (i << 1)
            vm |= 1 << v
    out |= (vm & 7) << 29
    return rng, out & MASK32


def _gen_random_eq_cpu(rng: int, cb: Dict[str, Any]) -> Tuple[int, int]:
    rng, r = sm64_next(rng)
    b3 = r & 7
    k_tot = 2 if b3 == 0 else (3 if b3 <= 2 else (4 if b3 <= 5 else 5))
    k_l = _mod_u32_small((r >> 8) & 0xFF, k_tot + 1)
    k_r = k_tot - k_l
    rng, lhs = _gen_random_term_cpu(rng, k_l, cb)
    rng, rhs = _gen_random_term_cpu(rng, k_r, cb)
    return rng, canon_eq(lhs, rhs)


def _gen_init_magma_cpu(n: int, mode: int, rng: int) -> Tuple[int, List[int]]:
    dst = [0] * 8
    if mode == 3:
        rng, r = sm64_next(rng)
        c0 = _mod_u32_small(r & 0xFF, n)
        c1 = _mod_u32_small((r >> 8) & 0xFF, n)
        c2 = _mod_u32_small((r >> 16) & 0xFF, n)
        c3 = _mod_u32_small((r >> 24) & 0xFF, n)
        for a in range(n):
            row = 0
            for b in range(n):
                val = _mod_u32_small(c0 + c1 * a + c2 * b + c3 * a * b, n)
                row |= val << (b << 2)
            dst[a] = row & MASK32
    elif mode == 1:
        for a in range(n):
            for b in range(a, n):
                rng, r = sm64_next(rng)
                v = _mod_u32_small(r & 0xFF, n)
                dst[a] = (dst[a] | (v << (b << 2))) & MASK32
                if b != a:
                    dst[b] = (dst[b] | (v << (a << 2))) & MASK32
    elif mode == 2:
        rng, rd = sm64_next(rng)
        diag_id = rd & 1
        for a in range(n):
            row = 0
            for b in range(n):
                if a == b and diag_id != 0:
                    v = a
                else:
                    rng, r = sm64_next(rng)
                    v = _mod_u32_small(r & 0xFF, n)
                row |= v << (b << 2)
            dst[a] = row & MASK32
    else:
        for a in range(n):
            row = 0
            for b in range(n):
                rng, r = sm64_next(rng)
                v = _mod_u32_small(r & 0xFF, n)
                row |= v << (b << 2)
            dst[a] = row & MASK32
    if not is_magma_nondegenerate(dst, n):
        v0 = dst[0] & 7
        nv = _mod_u32_small(v0 + 1, n)
        dst[0] = ((dst[0] & ~15) | nv) & MASK32
        v1 = (dst[0] >> 4) & 7
        nv1 = _mod_u32_small(v1 + 2, n)
        dst[0] = ((dst[0] & ~(15 << 4)) | (nv1 << 4)) & MASK32
    return rng, dst


def _eval_term_m2(term: int, m4: int, x: int, y: int, z: int) -> int:
    length = (term >> 22) & 15
    stk = 0
    for i in range(length):
        tok = (term >> (i << 1)) & 3
        if tok < 3:
            v = x if tok == 0 else (y if tok == 1 else z)
            stk = (stk << 1) | v
        else:
            b = stk & 1
            a = (stk >> 1) & 1
            c = (m4 >> ((a << 1) | b)) & 1
            stk = ((stk >> 1) & ~1) | c
    return stk & 1


def _sep_exists_order2(l1: int, l2: int) -> bool:
    l1l = l1 & MASK32
    l1r = (l1 >> 32) & MASK32
    l2l = l2 & MASK32
    l2r = (l2 >> 32) & MASK32
    for m4 in range(16):
        s1 = True
        for xyz in range(8):
            x = xyz & 1
            y = (xyz >> 1) & 1
            z = (xyz >> 2) & 1
            if _eval_term_m2(l1l, m4, x, y, z) != _eval_term_m2(l1r, m4, x, y, z):
                s1 = False
                break
        if not s1:
            continue
        for xyz in range(8):
            x = xyz & 1
            y = (xyz >> 1) & 1
            z = (xyz >> 2) & 1
            if _eval_term_m2(l2l, m4, x, y, z) != _eval_term_m2(l2r, m4, x, y, z):
                return True
    return False


def _magma3_sat_eq(m18: int, eq_u64: int) -> bool:
    lhs = eq_u64 & MASK32
    rhs = (eq_u64 >> 32) & MASK32
    nv = eq_num_vars(eq_u64)
    ny = 3 if nv >= 2 else 1
    nz = 3 if nv >= 3 else 1
    for x in range(3):
        for y in range(ny):
            for z in range(nz):
                if eval_term_m3(lhs, m18, x, y, z) != eval_term_m3(rhs, m18, x, y, z):
                    return False
    return True


def _sep_exists_order3_fast(l1: int, l2: int, cb: Dict[str, Any]) -> bool:
    for m18 in cb["order3_bank"]:
        if _magma3_sat_eq(m18, l1) and not _magma3_sat_eq(m18, l2):
            return True
    return False


def _sep_exists_order4_fast(l1: int, l2: int, cb: Dict[str, Any]) -> bool:
    for m32 in cb["order4_bank"]:
        if magma4_sat_eq(m32, l1) and not magma4_sat_eq(m32, l2):
            return True
    return False


def _count_eq_viol_capped(tbl: Sequence[int], n: int, eq_u64: int, cap: int) -> int:
    lhs = eq_u64 & MASK32
    rhs = (eq_u64 >> 32) & MASK32
    nv = eq_num_vars(eq_u64)
    ny = n if nv >= 2 else 1
    nz = n if nv >= 3 else 1
    err = 0
    for x in range(n):
        for y in range(ny):
            for z in range(nz):
                if eval_term_magma(lhs, tbl, x, y, z) != eval_term_magma(rhs, tbl, x, y, z):
                    err += 1
                    if err >= cap:
                        return err
    return err


def _init_track1_warp_cpu(arena: bytearray, base: int, cb: Dict[str, Any], seed_u64: int, warp_gid: int) -> None:
    wrng = sm64_mix(seed_u64 ^ ((warp_gid * 0x9E3779B97F4A7C15) & MASK64) ^ 0x52344E4154310001)
    hdr = [wrng, R3_ARENA_INIT_MAGIC_HI | R3_KIND_EQ_THEORY, 0, 0, 0, 0, 0, 0]
    _write_slot_hdr(arena, base, hdr)
    arena[base + 64 : base + WARP_SLOT_BYTES] = b"\x00" * (WARP_SLOT_BYTES - 64)
    etp_pool = cb["etp_law_pool"]
    for lane in range(32):
        lrng = sm64_mix(wrng ^ (((lane + 1) * 0xBF58476D1CE4E5B9) & MASK64))
        for s in range(3):
            idx = lane + s * 32
            n = _archive_slot_order(idx)
            lrng, tbl = _gen_init_magma_cpu(n, idx & 3, lrng)
            struct.pack_into("<8I", arena, base + 576 + idx * 32, *tbl)
        if lane < 16:
            eq = etp_pool[(warp_gid * 7 + lane) & 63]
        else:
            lrng, eq = _gen_random_eq_cpu(lrng, cb)
            if (eq & MASK32) == (eq >> 32):
                lrng, eq = _gen_random_eq_cpu(lrng, cb)
        struct.pack_into("<Q", arena, base + 3680 + lane * 8, eq & MASK64)


def _step_track1_warp_cpu(
    arena: bytearray,
    base: int,
    cb: Dict[str, Any],
    cfg: Dict[str, Any],
    warp_gid: int,
    emitted_recs: List[Dict[str, Any]],
    emit_cap: int,
) -> Tuple[int, int, int, int, int, int]:
    hdr = _read_slot_hdr(arena, base)
    rng = hdr[0]
    evals = 0
    hits = 0
    emitted_here = 0
    max_sc = hdr[7]

    arch_tbls: List[List[int]] = [
        list(struct.unpack_from("<8I", arena, base + 576 + i * 32)) for i in range(96)
    ]
    arch_cur = list(struct.unpack_from("<8I", arena, base + 3648))
    eq_pool = list(struct.unpack_from("<32Q", arena, base + 3680))

    shape_u32s = cb["tree_shapes"]
    mirror_idx = cb["mirror_idx"]
    order3_bank = cb["order3_bank"]
    order4_bank = cb["order4_bank"]
    etp_pool = cb["etp_law_pool"]

    for it in range(int(cfg["inner_iters"])):
        rng, r0 = sm64_next(rng)
        m1 = r0 & 3
        m2 = (r0 >> 2) & 3
        if m1 == 0:
            l1 = etp_pool[(r0 >> 8) & 63]
        elif m1 <= 2:
            l1 = eq_pool[(r0 >> 8) & 31]
        else:
            rng, l1 = _gen_random_eq_cpu(rng, cb)
        if m2 == 0:
            l2 = etp_pool[(r0 >> 16) & 63]
        elif m2 <= 2:
            l2 = eq_pool[(r0 >> 16) & 31]
        else:
            rng, l2 = _gen_random_eq_cpu(rng, cb)
        l1_l = l1 & MASK32
        l1_r = (l1 >> 32) & MASK32
        l2_l = l2 & MASK32
        l2_r = (l2 >> 32) & MASK32
        valid_pair = False
        if l1 != 0 and l2 != 0 and l1 != l2 and l1_l != l1_r and l2_l != l2_r and eq_total_ops(l1) >= 2:
            if l1 != mirror_eq(l2, shape_u32s, mirror_idx) and not is_var_specialization(l1, l2):
                valid_pair = True
        evals += 1
        if not valid_pair:
            continue

        # Phase 1: 96-Model Archive Sweep
        tot_sat1_nd = 0
        tot_fail2 = 0
        win_nd_key = 0xFFFFFFFFFFFFFFFF
        win_arch_key = 0xFFFFFFFFFFFFFFFF
        arch_fxyz = 0

        for lane in range(32):
            my_nd_idx = 0xFF
            my_arch_idx = 0xFF
            my_arch_fxyz = 0
            for s in range(3):
                idx = lane + s * 32
                n = _archive_slot_order(idx)
                tbl = arch_tbls[idx]
                s1, _ = check_magma_eq(l1, tbl, n)
                s2, (fx2, fy2, fz2) = check_magma_eq(l2, tbl, n)
                if not s2:
                    tot_fail2 += 1
                if s1:
                    if is_magma_nondegenerate(tbl, n):
                        tot_sat1_nd += 1
                        if my_nd_idx == 0xFF:
                            my_nd_idx = idx
                    if not s2 and my_arch_idx == 0xFF:
                        my_arch_idx = idx
                        my_arch_fxyz = fx2 | (fy2 << 8) | (fz2 << 16)
            if my_nd_idx != 0xFF:
                k = (my_nd_idx << 32) | lane
                if k < win_nd_key:
                    win_nd_key = k
            if my_arch_idx != 0xFF:
                k = (_archive_slot_order(my_arch_idx) << 40) | (my_arch_idx << 8) | lane
                if k < win_arch_key:
                    win_arch_key = k
                    arch_fxyz = my_arch_fxyz
        evals += 96

        if tot_sat1_nd >= 2:
            pslot = hdr[4] & 31
            eq_pool[pslot] = l1
            hdr[4] = (hdr[4] + 1) & MASK64
        if tot_sat1_nd == 0 or tot_fail2 == 0:
            continue

        # Phase 1.5: Exhaustive order-2 (16) + order3_bank (128) + order4_bank (128)!
        evals += 16
        if _sep_exists_order2(l1, l2):
            continue
        evals += 128
        if _sep_exists_order3_fast(l1, l2, cb):
            continue
        evals += 128
        if _sep_exists_order4_fast(l1, l2, cb):
            continue

        # Phase 2: 32-Lane Lakatos Adversarial Falsifier Attack across n in {3, 4, 5, 6, 7, 8}
        atk_seed = rng
        win_key = 0xFFFFFFFFFFFFFFFF
        win_lane = 0
        win_tbl: List[int] = [0] * 8
        win_fxyz = 0

        for lane in range(32):
            n_atk = 3 if lane < 6 else (4 if lane < 16 else (5 if lane < 22 else (6 if lane < 26 else (7 if lane < 29 else 8))))
            lrng = sm64_mix(
                atk_seed
                ^ (((it + 1) * 0x517CC1B727220A95) & MASK64)
                ^ ((lane * 0x94D049BB133111EB) & MASK64)
            )
            if n_atk == 3:
                lrng, rm = sm64_next(lrng)
                if (rm & 1) == 0:
                    lrng, rb = sm64_next(lrng)
                    ct = unpack_order3_m18_to_tbl8(order3_bank[rb & 127])
                    lrng, rp = sm64_next(lrng)
                    pa = _mod_u32_small(rp & 0xFF, 3)
                    pb = _mod_u32_small((rp >> 8) & 0xFF, 3)
                    pv = _mod_u32_small((rp >> 16) & 0xFF, 3)
                    ct[pa] = ((ct[pa] & ~(15 << (pb << 2))) | (pv << (pb << 2))) & MASK32
                else:
                    lrng, rmd = sm64_next(lrng)
                    lrng, ct = _gen_init_magma_cpu(3, rmd & 3, lrng)
            elif n_atk == 4 and (lane & 1) == 0:
                lrng, rb = sm64_next(lrng)
                ct = unpack_order4_m32_to_tbl8(order4_bank[rb & 127])
                lrng, rp = sm64_next(lrng)
                pa = rp & 3
                pb = (rp >> 2) & 3
                pv = (rp >> 4) & 3
                ct[pa] = ((ct[pa] & ~(15 << (pb << 2))) | (pv << (pb << 2))) & MASK32
            else:
                abase = _order_archive_base(n_atk)
                alen = _order_archive_len(n_atk)
                lrng, rm = sm64_next(lrng)
                if (rm & 1) == 0:
                    lrng, rs = sm64_next(lrng)
                    src_i = abase + _mod_u32_small(rs & 0xFF, alen)
                    ct = list(arch_tbls[src_i])
                    for _p in range(2):
                        lrng, rp = sm64_next(lrng)
                        pa = _mod_u32_small(rp & 0xFF, n_atk)
                        pb = _mod_u32_small((rp >> 8) & 0xFF, n_atk)
                        pv = _mod_u32_small((rp >> 16) & 0xFF, n_atk)
                        ct[pa] = ((ct[pa] & ~(15 << (pb << 2))) | (pv << (pb << 2))) & MASK32
                else:
                    lrng, rmd = sm64_next(lrng)
                    lrng, ct = _gen_init_magma_cpu(n_atk, rmd & 3, lrng)

            cur_err = _count_eq_viol_capped(ct, n_atk, l1, 48)
            found_sep = False
            sep_fx = 0
            sep_fy = 0
            sep_fz = 0
            if cur_err == 0:
                s2, (sep_fx, sep_fy, sep_fz) = check_magma_eq(l2, ct, n_atk)
                if not s2:
                    found_sep = True
            n_hc = 32 if n_atk == 3 else (28 if n_atk == 4 else (24 if n_atk == 5 else (20 if n_atk == 6 else 16)))
            for _hs in range(n_hc):
                if found_sep:
                    break
                lrng, rh = sm64_next(lrng)
                pa = _mod_u32_small(rh & 0xFF, n_atk)
                pb = _mod_u32_small((rh >> 8) & 0xFF, n_atk)
                old_row = ct[pa]
                old_v = (old_row >> (pb << 2)) & 7
                dv = 1 + _mod_u32_small((rh >> 16) & 0xFF, n_atk - 1)
                nv = _mod_u32_small(old_v + dv, n_atk)
                ct[pa] = ((old_row & ~(15 << (pb << 2))) | (nv << (pb << 2))) & MASK32
                ne = _count_eq_viol_capped(ct, n_atk, l1, cur_err + 1)
                if ne <= cur_err:
                    cur_err = ne
                    if cur_err == 0:
                        s2, (sep_fx, sep_fy, sep_fz) = check_magma_eq(l2, ct, n_atk)
                        if not s2:
                            found_sep = True
                else:
                    ct[pa] = old_row

            if found_sep:
                k = (n_atk << 32) | lane
                if k < win_key or (k == win_key and lane < win_lane):
                    win_key = k
                    win_lane = lane
                    win_tbl = ct
                    win_fxyz = sep_fx | (sep_fy << 8) | (sep_fz << 16)
        evals += 32

        phase2_n = (win_key >> 32) if win_key != 0xFFFFFFFFFFFFFFFF else 99
        arch_n = (win_arch_key >> 40) if win_arch_key != 0xFFFFFFFFFFFFFFFF else 99
        b_idx = ((win_arch_key >> 8) & 0xFF) if win_arch_key != 0xFFFFFFFFFFFFFFFF else 0xFF
        nd_idx = (win_nd_key >> 32) if win_nd_key != 0xFFFFFFFFFFFFFFFF else 0xFF

        if phase2_n == 3:
            hdr[5] = (hdr[5] + 1) & MASK64
        else:
            if 4 <= phase2_n <= 8:
                wn = phase2_n
                b_off = _order_archive_base(wn)
                b_len = _order_archive_len(wn)
                ci = (wn - 4) if (4 <= wn <= 8) else 0
                dst_i = b_off + _mod_u32_small(arch_cur[ci], b_len)
                arch_cur[ci] = (arch_cur[ci] + 1) & MASK32
                arch_tbls[dst_i] = list(win_tbl)
                hdr[5] = (hdr[5] + 1) & MASK64

            best_sep_n = phase2_n if phase2_n <= arch_n else arch_n
            if 4 <= best_sep_n <= 8:
                allow_emit = (best_sep_n >= 5) or ((hdr[5] & 3) == 0)
                if allow_emit:
                    use_phase2 = phase2_n <= arch_n
                    emit_fxyz = win_fxyz if use_phase2 else arch_fxyz
                    hits += 1
                    sig_lo = sm64_mix(0x5345503142000000 ^ l1 ^ sm64_mix(l2))
                    sig_hi = sm64_mix(((l1 + 0x9E3779B97F4A7C15) & MASK64) ^ ((l2 * 0xBF58476D1CE4E5B9) & MASK64) ^ best_sep_n)
                    sc = (best_sep_n * 200 + eq_total_ops(l1) + eq_total_ops(l2)) << 16
                    if sc > max_sc:
                        max_sc = sc
                    if emitted_here == 0 and _check_and_mark_seen(arena, base, hdr, sig_lo):
                        if len(emitted_recs) < emit_cap:
                            bt = win_tbl if use_phase2 else arch_tbls[b_idx]
                            pl = [0] * 24
                            pl[0] = 2
                            pl[1] = l1
                            pl[2] = l2
                            pl[3] = best_sep_n | (128 << 8) | (tot_sat1_nd << 24) | (tot_fail2 << 40) | (3 << 56)
                            for k in range(4):
                                pl[4 + k] = (bt[k * 2] & MASK32) | ((bt[k * 2 + 1] & MASK32) << 32)
                            pl[8] = emit_fxyz
                            emitted_recs.append({
                                "seed_u64": int(cfg["seed_u64"]) & MASK64,
                                "batch_seq": int(cfg["batch_seq"]) & MASK64,
                                "work_id": (warp_gid << 20) | it,
                                "hunt_id": R3_HUNT_ID_NATIVE,
                                "kind_id": R3_KIND_EQ_THEORY,
                                "score_q16": sc,
                                "secondary_metric": (2 << 32) | (best_sep_n << 16) | tot_sat1_nd,
                                "sig_lo": sig_lo,
                                "sig_hi": sig_hi,
                                "payload_u64": pl,
                            })
                            emitted_here = 1
                            hdr[3] = (hdr[3] + 1) & MASK64
            elif tot_sat1_nd >= 3 and tot_fail2 >= 4 and nd_idx != 0xFF:
                wn = _archive_slot_order(nd_idx)
                hits += 1
                sig_lo = sm64_mix(0x434F4E4A31410000 ^ l1 ^ sm64_mix(l2))
                sig_hi = sm64_mix(((l1 * 0x94D049BB133111EB) & MASK64) ^ ((l2 + 0x517CC1B727220A95) & MASK64))
                sc = ((eq_total_ops(l1) + eq_total_ops(l2)) << 16) + (tot_sat1_nd << 8) + 128
                if sc > max_sc:
                    max_sc = sc
                if emitted_here == 0 and _check_and_mark_seen(arena, base, hdr, sig_lo):
                    if len(emitted_recs) < emit_cap:
                        nt = arch_tbls[nd_idx]
                        pl = [0] * 24
                        pl[0] = 1
                        pl[1] = l1
                        pl[2] = l2
                        pl[3] = wn | (128 << 8) | (tot_sat1_nd << 24) | (tot_fail2 << 40) | (3 << 56)
                        for k in range(4):
                            pl[4 + k] = (nt[k * 2] & MASK32) | ((nt[k * 2 + 1] & MASK32) << 32)
                        emitted_recs.append({
                            "seed_u64": int(cfg["seed_u64"]) & MASK64,
                            "batch_seq": int(cfg["batch_seq"]) & MASK64,
                            "work_id": (warp_gid << 20) | it,
                            "hunt_id": R3_HUNT_ID_NATIVE,
                            "kind_id": R3_KIND_EQ_THEORY,
                            "score_q16": sc,
                            "secondary_metric": (1 << 32) | (wn << 16) | tot_sat1_nd,
                            "sig_lo": sig_lo,
                            "sig_hi": sig_hi,
                            "payload_u64": pl,
                        })
                        emitted_here = 1
                        hdr[3] = (hdr[3] + 1) & MASK64

    for i in range(96):
        struct.pack_into("<8I", arena, base + 576 + i * 32, *arch_tbls[i])
    struct.pack_into("<8I", arena, base + 3648, *arch_cur)
    struct.pack_into("<32Q", arena, base + 3680, *eq_pool)

    hdr[0] = rng & MASK64
    hdr[2] = (hdr[2] + int(cfg["inner_iters"])) & MASK64
    hdr[7] = max_sc & MASK64
    _write_slot_hdr(arena, base, hdr)

    xlo = sm64_mix(hdr[0] ^ hdr[4] ^ eq_pool[0])
    xhi = sm64_mix(max_sc ^ hdr[5] ^ warp_gid)
    return evals, hits, xlo, xhi, max_sc, emitted_here


# --- Track 2 Mirror (`bool6` + `bool7`) ---

def _get_b_gate(g: Sequence[int], idx: int) -> int:
    return (g[idx >> 2] >> ((idx & 3) << 4)) & 0xFFFF


def _set_b_gate(g: List[int], idx: int, val: int) -> None:
    sh = (idx & 3) << 4
    w = idx >> 2
    g[w] = ((g[w] & ~(0xFFFF << sh)) | ((val & 0xFFFF) << sh)) & MASK64


def _make_b_gate_cpu(op: int, u: int, v: int) -> int:
    if u > v:
        u, v = v, u
    return pack_bool_gate(op, u, v)


def _gen_random_bool_cpu(rng: int, n_in_vars: int, min_g: int, span_g: int) -> Tuple[int, List[int], int]:
    g = [0, 0, 0, 0]
    rng, rn = sm64_next(rng)
    ng = min_g + _mod_u32_small(rn & 0xFF, span_g)
    for i in range(ng):
        rng, r = sm64_next(rng)
        nw = n_in_vars + i
        op = _mod_u32_small(r & 0xFF, 5)
        u = _mod_u32_small((r >> 8) & 0xFF, nw)
        v = _mod_u32_small((r >> 16) & 0xFF, nw - 1)
        if v >= u:
            v += 1
        _set_b_gate(g, i, _make_b_gate_cpu(op, u, v))
    return rng, g, ng


def _eval_b6_packed_cpu(g: Sequence[int], ng: int) -> int:
    gates = [_get_b_gate(g, i) for i in range(ng)]
    return eval_bool6_circuit(gates)


def _eval_b7_packed_cpu(g: Sequence[int], ng: int) -> Tuple[int, int]:
    gates = [_get_b_gate(g, i) for i in range(ng)]
    return eval_bool7_circuit(gates)


def _pack_b_meta(ng: int, mc: int, deg: int, nl: int, bal: int) -> int:
    return (
        ((ng & 0xFF) << 56)
        | ((nl & 0xFF) << 48)
        | ((deg & 0xFF) << 40)
        | ((mc & 0x7F) << 33)
        | ((bal & 1) << 32)
    )


def _init_track2_warp_cpu(arena: bytearray, base: int, cb: Dict[str, Any], seed_u64: int, warp_gid: int) -> None:
    wrng = sm64_mix(seed_u64 ^ ((warp_gid * 0x9E3779B97F4A7C15) & MASK64) ^ 0x52334E4154320002)
    hdr = [wrng, R3_ARENA_INIT_MAGIC_HI | R3_KIND_BOOL6_PARETO, 0, 0, 0, 0, 0, 0]
    _write_slot_hdr(arena, base, hdr)
    arena[base + 64 : base + WARP_SLOT_BYTES] = b"\x00" * (WARP_SLOT_BYTES - 64)
    struct.pack_into("<260H", arena, base + 576, *([0xFFFF] * 260))

    for lane in range(32):
        lrng = sm64_mix(wrng ^ (((lane + 1) * 0xBF58476D1CE4E5B9) & MASK64))
        for p in range(2):
            idx = lane + p * 32
            lrng, g, ng = _gen_random_bool_cpu(lrng, 6, 6, 9)
            tt = _eval_b6_packed_cpu(g, ng)
            _, deg = mobius_anf64(tt)
            wt = tt.bit_count()
            bal = 1 if wt == 32 else 0
            g3 = (g[3] & 0xFFFFFFFF) | _pack_b_meta(ng, 0, deg, 0, bal)
            struct.pack_into("<4Q", arena, base + 1104 + idx * 32, g[0], g[1], g[2], g3 & MASK64)
            struct.pack_into("<Q", arena, base + 3152 + idx * 8, tt & MASK64)


def _step_track2_warp_cpu(
    arena: bytearray,
    base: int,
    cb: Dict[str, Any],
    cfg: Dict[str, Any],
    warp_gid: int,
    emitted_recs: List[Dict[str, Any]],
    emit_cap: int,
) -> Tuple[int, int, int, int, int, int]:
    hdr = _read_slot_hdr(arena, base)
    rng = hdr[0]
    evals = 0
    hits = 0
    emitted_here = 0
    max_sc = hdr[7]

    pareto_s = list(struct.unpack_from("<130H", arena, base + 576))
    pareto_mc = list(struct.unpack_from("<130H", arena, base + 836))
    pop_gates = [list(struct.unpack_from("<4Q", arena, base + 1104 + i * 32)) for i in range(64)]
    pop_tt = list(struct.unpack_from("<64Q", arena, base + 3152))

    for it in range(int(cfg["inner_iters"])):
        rng, step_seed = sm64_next(rng)
        lane_g: List[List[int]] = []
        lane_ng: List[int] = []
        lane_tt: List[int] = []
        wk0 = 0xFFFFFFFFFFFFFFFF
        wl0 = 0
        wk1 = 0xFFFFFFFFFFFFFFFF
        wl1 = 0

        for lane in range(32):
            lrng = sm64_mix(step_seed ^ (((lane + 1) * 0x517CC1B727220A95) & MASK64))
            lrng, rp = sm64_next(lrng)
            p_idx = rp & 63
            g = list(pop_gates[p_idx])
            ng = (g[3] >> 56) & 0xFF
            g[3] &= 0xFFFFFFFF
            if ng < 4 or ng > MAX_BOOL6_GATES:
                lrng, g, ng = _gen_random_bool_cpu(lrng, 6, 6, 9)
            else:
                mm = lane & 7
                if mm == 7:
                    lrng, g, ng = _gen_random_bool_cpu(lrng, 6, 6, 9)
                elif mm == 5 and ng > 5:
                    ng -= 1
                    _set_b_gate(g, ng, 0)
                elif mm == 6 and ng < MAX_BOOL6_GATES:
                    lrng, r = sm64_next(lrng)
                    nw = 6 + ng
                    op = _mod_u32_small(r & 0xFF, 5)
                    u = nw - 1
                    v = _mod_u32_small((r >> 8) & 0xFF, nw - 1)
                    _set_b_gate(g, ng, _make_b_gate_cpu(op, u, v))
                    ng += 1
                elif mm == 4:
                    lrng, rgi = sm64_next(lrng)
                    gi = _mod_u32_small(rgi & 0xFF, ng)
                    pk = _get_b_gate(g, gi)
                    u = (pk >> 5) & 31
                    v = pk & 31
                    lrng, rop = sm64_next(lrng)
                    nop = 1 if (rop & 1) == 0 else 4
                    _set_b_gate(g, gi, _make_b_gate_cpu(nop, u, v))
                else:
                    nmut = 2 if mm == 3 else 1
                    for _m in range(nmut):
                        lrng, r = sm64_next(lrng)
                        gi = _mod_u32_small(r & 0xFF, ng)
                        nw = 6 + gi
                        op = _mod_u32_small((r >> 8) & 0xFF, 5)
                        u = _mod_u32_small((r >> 16) & 0xFF, nw)
                        v = _mod_u32_small((r >> 24) & 0xFF, nw - 1)
                        if v >= u:
                            v += 1
                        _set_b_gate(g, gi, _make_b_gate_cpu(op, u, v))

            tt = _eval_b6_packed_cpu(g, ng)
            anf, deg = mobius_anf64(tt)
            wt = tt.bit_count()
            d_bal = wt - 32 if wt >= 32 else 32 - wt
            d_bent = d_bal - 4 if d_bal >= 4 else 4 - d_bal
            anf_pop = anf.bit_count()

            sc_bal = ((6 - deg) * 20 if deg >= 2 else 200) + d_bal * 12 + ng + (40 if anf_pop < 6 else 0)
            sc_bnt = ((6 - deg) * 16 if deg >= 2 else 200) + d_bent * 14 + ng + (40 if anf_pop < 4 else 0)
            lrng, rk0 = sm64_next(lrng)
            lrng, rk1 = sm64_next(lrng)
            k_bal = (sc_bal << 32) | (rk0 & MASK32)
            k_bnt = (sc_bnt << 32) | (rk1 & MASK32)
            if k_bal < wk0 or (k_bal == wk0 and lane < wl0):
                wk0 = k_bal
                wl0 = lane
            if k_bnt < wk1 or (k_bnt == wk1 and lane < wl1):
                wk1 = k_bnt
                wl1 = lane

            lane_g.append(g)
            lane_ng.append(ng)
            lane_tt.append(tt)

        evals += 32

        for pr in range(2):
            wl = wl0 if pr == 0 else wl1
            if pr == 1 and wl1 == wl0:
                continue
            w_tt = lane_tt[wl]
            w_max, nl, ac_max, p_wt, p_bal = fwht_and_ac64(w_tt)
            evals += 1

            raw_gates = [_get_b_gate(lane_g[wl], i) for i in range(lane_ng[wl])]
            pruned, ps, pmc = prune_bool6_circuit(raw_gates)
            pg = [0, 0, 0, 0]
            for i, pk in enumerate(pruned):
                _set_b_gate(pg, i, pk)
            p_anf, p_deg = mobius_anf64(w_tt)

            if 1 <= ps <= MAX_BOOL6_GATES and 2 <= p_deg <= 6:
                rng, rta = sm64_next(rng)
                t_a = rta & 63
                old_w3 = pop_gates[t_a][3]
                old_nl = (old_w3 >> 48) & 0xFF
                old_deg = (old_w3 >> 40) & 0xFF
                old_bal = (old_w3 >> 32) & 1
                old_s = (old_w3 >> 56) & 0xFF
                new_fit = (nl * 24 + p_deg * 10 + p_bal * 16) - (ps * 2 + pmc * 3 + (ac_max >> 2))
                old_fit = (old_nl * 24 + old_deg * 10 + old_bal * 16) - (old_s * 2)
                if new_fit >= old_fit or old_nl == 0:
                    pop_gates[t_a][0] = pg[0]
                    pop_gates[t_a][1] = pg[1]
                    pop_gates[t_a][2] = pg[2]
                    pop_gates[t_a][3] = (pg[3] & 0xFFFFFFFF) | _pack_b_meta(ps, pmc, p_deg, nl, p_bal)
                    pop_tt[t_a] = w_tt
                if nl > hdr[5]:
                    hdr[5] = nl

                if 16 <= nl <= 28:
                    pidx = (p_bal * 5 + (p_deg - 2)) * 13 + (nl - 16)
                    ac_q = min(15, ac_max >> 2)
                    s_key = (ps << 8) | (pmc << 4) | ac_q
                    mc_key = (pmc << 8) | (ps << 4) | ac_q
                    beat_s = 1 if s_key < pareto_s[pidx] else 0
                    beat_mc = 1 if mc_key < pareto_mc[pidx] else 0
                    if beat_s:
                        pareto_s[pidx] = s_key
                    if beat_mc:
                        pareto_mc[pidx] = mc_key
                    if beat_s or beat_mc:
                        hdr[4] = (hdr[4] + 1) & MASK64
                        elite = (
                            (nl == 28 and p_deg >= 3)
                            or (p_bal == 1 and p_deg >= 3 and nl >= 24)
                            or (p_bal == 1 and p_deg >= 4 and nl >= 22)
                            or (nl >= 26 and p_deg >= 3)
                        )
                        if elite:
                            hits += 1
                            sig_lo = sm64_mix(0x424F4F4C36000000 ^ w_tt ^ (ps << 8) ^ (pmc << 16))
                            sig_hi = sm64_mix(p_anf ^ (nl << 24) ^ (p_deg << 32) ^ (ac_max << 40))
                            sc = ((nl * 100 + p_deg * 20 + p_bal * 40) - (ps * 8 + pmc * 12)) * 65536 - (ac_max * 256)
                            if sc > 0 and sc > max_sc:
                                max_sc = sc
                            if emitted_here == 0 and _check_and_mark_seen(arena, base, hdr, sig_lo):
                                if len(emitted_recs) < emit_cap:
                                    pl = [0] * 24
                                    pl[0] = (
                                        ps
                                        | (pmc << 8)
                                        | (p_deg << 16)
                                        | (nl << 24)
                                        | (w_max << 32)
                                        | (ac_max << 40)
                                        | (p_wt << 48)
                                        | (p_bal << 56)
                                    )
                                    pl[1] = w_tt
                                    pl[2] = p_anf
                                    pl[3] = (
                                        beat_s
                                        | (beat_mc << 1)
                                        | (4 if nl == 28 else 0)
                                        | (8 if (p_bal == 1 and p_deg >= 4 and nl >= 24) else 0)
                                        | (6 << 16)
                                    )
                                    pl[4] = pg[0]
                                    pl[5] = pg[1]
                                    pl[6] = pg[2]
                                    pl[7] = pg[3] & 0xFFFFFFFF
                                    emitted_recs.append({
                                        "seed_u64": int(cfg["seed_u64"]) & MASK64,
                                        "batch_seq": int(cfg["batch_seq"]) & MASK64,
                                        "work_id": (warp_gid << 20) | (it << 1) | pr,
                                        "hunt_id": R3_HUNT_ID_NATIVE,
                                        "kind_id": R3_KIND_BOOL6_PARETO,
                                        "score_q16": sc,
                                        "secondary_metric": (nl << 40) | (p_deg << 32) | (p_bal << 24) | (ps << 16) | (pmc << 8) | ac_max,
                                        "sig_lo": sig_lo,
                                        "sig_hi": sig_hi,
                                        "payload_u64": pl,
                                    })
                                    emitted_here = 1
                                    hdr[3] = (hdr[3] + 1) & MASK64

    struct.pack_into("<130H", arena, base + 576, *pareto_s)
    struct.pack_into("<130H", arena, base + 836, *pareto_mc)
    for i in range(64):
        struct.pack_into("<4Q", arena, base + 1104 + i * 32, *pop_gates[i])
    struct.pack_into("<64Q", arena, base + 3152, *pop_tt)

    hdr[0] = rng & MASK64
    hdr[2] = (hdr[2] + int(cfg["inner_iters"])) & MASK64
    hdr[7] = max_sc & MASK64
    _write_slot_hdr(arena, base, hdr)

    xlo = sm64_mix(hdr[0] ^ hdr[4] ^ pop_tt[0])
    xhi = sm64_mix(max_sc ^ hdr[5] ^ warp_gid)
    return evals, hits, xlo, xhi, max_sc, emitted_here


def _init_track2_b7_warp_cpu(arena: bytearray, base: int, cb: Dict[str, Any], seed_u64: int, warp_gid: int) -> None:
    wrng = sm64_mix(seed_u64 ^ ((warp_gid * 0x9E3779B97F4A7C15) & MASK64) ^ 0x52344E4154323707)
    hdr = [wrng, R3_ARENA_INIT_MAGIC_HI | R3_KIND_BOOL6_PARETO | (7 << 16), 0, 0, 0, 0, 0, 0]
    _write_slot_hdr(arena, base, hdr)
    arena[base + 64 : base + WARP_SLOT_BYTES] = b"\x00" * (WARP_SLOT_BYTES - 64)
    struct.pack_into("<340H", arena, base + 576, *([0xFFFF] * 340))

    for lane in range(32):
        lrng = sm64_mix(wrng ^ (((lane + 1) * 0xBF58476D1CE4E5B9) & MASK64))
        for p in range(2):
            idx = lane + p * 32
            if idx >= 48:
                continue
            lrng, g, ng = _gen_random_bool_cpu(lrng, 7, 7, 10)
            tt_lo, tt_hi = _eval_b7_packed_cpu(g, ng)
            _, _, deg = mobius_anf128(tt_lo, tt_hi)
            wt = tt_lo.bit_count() + tt_hi.bit_count()
            bal = 1 if wt == 64 else 0
            meta = _pack_b_meta(ng, 0, deg, 0, bal) | wt
            struct.pack_into("<4Q", arena, base + 1256 + idx * 32, g[0], g[1], g[2], g[3])
            struct.pack_into("<Q", arena, base + 2792 + idx * 8, meta & MASK64)
            struct.pack_into("<2Q", arena, base + 3176 + idx * 16, tt_lo & MASK64, tt_hi & MASK64)


def _step_track2_b7_warp_cpu(
    arena: bytearray,
    base: int,
    cb: Dict[str, Any],
    cfg: Dict[str, Any],
    warp_gid: int,
    emitted_recs: List[Dict[str, Any]],
    emit_cap: int,
) -> Tuple[int, int, int, int, int, int]:
    hdr = _read_slot_hdr(arena, base)
    rng = hdr[0]
    evals = 0
    hits = 0
    emitted_here = 0
    max_sc = hdr[7]

    pareto_s = list(struct.unpack_from("<170H", arena, base + 576))
    pareto_mc = list(struct.unpack_from("<170H", arena, base + 916))
    pop_gates = [list(struct.unpack_from("<4Q", arena, base + 1256 + i * 32)) for i in range(48)]
    pop_meta = list(struct.unpack_from("<48Q", arena, base + 2792))
    pop_tt = [list(struct.unpack_from("<2Q", arena, base + 3176 + i * 16)) for i in range(48)]

    for it in range(int(cfg["inner_iters"])):
        rng, step_seed = sm64_next(rng)
        lane_g: List[List[int]] = []
        lane_ng: List[int] = []
        lane_tt: List[Tuple[int, int]] = []
        wk0 = 0xFFFFFFFFFFFFFFFF
        wl0 = 0
        wk1 = 0xFFFFFFFFFFFFFFFF
        wl1 = 0

        for lane in range(32):
            lrng = sm64_mix(step_seed ^ (((lane + 1) * 0x517CC1B727220A95) & MASK64))
            lrng, rp = sm64_next(lrng)
            p_idx = _mod_u32_small(rp & 0xFF, 48)
            g = list(pop_gates[p_idx])
            ng = (pop_meta[p_idx] >> 56) & 0xFF
            if ng < 5 or ng > MAX_BOOL7_GATES:
                lrng, g, ng = _gen_random_bool_cpu(lrng, 7, 7, 10)
            else:
                mm = lane & 7
                if mm == 7:
                    lrng, g, ng = _gen_random_bool_cpu(lrng, 7, 7, 10)
                elif mm == 5 and ng > 6:
                    ng -= 1
                    _set_b_gate(g, ng, 0)
                elif mm == 6 and ng < MAX_BOOL7_GATES:
                    lrng, r = sm64_next(lrng)
                    nw = 7 + ng
                    op = _mod_u32_small(r & 0xFF, 5)
                    u = nw - 1
                    v = _mod_u32_small((r >> 8) & 0xFF, nw - 1)
                    _set_b_gate(g, ng, _make_b_gate_cpu(op, u, v))
                    ng += 1
                elif mm == 4:
                    lrng, rgi = sm64_next(lrng)
                    gi = _mod_u32_small(rgi & 0xFF, ng)
                    pk = _get_b_gate(g, gi)
                    u = (pk >> 5) & 31
                    v = pk & 31
                    lrng, rop = sm64_next(lrng)
                    nop = 1 if (rop & 1) == 0 else 4
                    _set_b_gate(g, gi, _make_b_gate_cpu(nop, u, v))
                else:
                    nmut = 2 if mm == 3 else 1
                    for _m in range(nmut):
                        lrng, r = sm64_next(lrng)
                        gi = _mod_u32_small(r & 0xFF, ng)
                        nw = 7 + gi
                        op = _mod_u32_small((r >> 8) & 0xFF, 5)
                        u = _mod_u32_small((r >> 16) & 0xFF, nw)
                        v = _mod_u32_small((r >> 24) & 0xFF, nw - 1)
                        if v >= u:
                            v += 1
                        _set_b_gate(g, gi, _make_b_gate_cpu(op, u, v))

            tt_lo, tt_hi = _eval_b7_packed_cpu(g, ng)
            raw_mc = 0
            for gi_i in range(ng):
                op_i = (_get_b_gate(g, gi_i) >> 13) & 7
                if op_i in (0, 2, 3):
                    raw_mc += 1

            al, ah, deg = mobius_anf128(tt_lo, tt_hi)
            wt = tt_lo.bit_count() + tt_hi.bit_count()
            d_bal = wt - 64 if wt >= 64 else 64 - wt
            d_near = d_bal - 6 if d_bal >= 6 else 6 - d_bal
            anf_pop = al.bit_count() + ah.bit_count()

            sc_bal = ((7 - deg) * 20 if deg >= 3 else 220) + d_bal * 8 + raw_mc * 4 + ng + (40 if anf_pop < 10 else 0)
            sc_mc = ((7 - deg) * 16 if deg >= 3 else 220) + d_near * 8 + raw_mc * 8 + ng + (40 if anf_pop < 8 else 0)
            lrng, rk0 = sm64_next(lrng)
            lrng, rk1 = sm64_next(lrng)
            k0 = (sc_bal << 32) | (rk0 & MASK32)
            k1 = (sc_mc << 32) | (rk1 & MASK32)
            if k0 < wk0 or (k0 == wk0 and lane < wl0):
                wk0 = k0
                wl0 = lane
            if k1 < wk1 or (k1 == wk1 and lane < wl1):
                wk1 = k1
                wl1 = lane

            lane_g.append(g)
            lane_ng.append(ng)
            lane_tt.append((tt_lo, tt_hi))

        evals += 32

        for pr in range(2):
            wl = wl0 if pr == 0 else wl1
            if pr == 1 and wl1 == wl0:
                continue
            w_lo, w_hi = lane_tt[wl]
            w_max, nl, ac_max, p_wt, p_bal = fwht_and_ac128(w_lo, w_hi)
            evals += 1

            raw_gates = [_get_b_gate(lane_g[wl], i) for i in range(lane_ng[wl])]
            pruned, ps, pmc = prune_bool7_circuit(raw_gates)
            pg = [0, 0, 0, 0]
            for i, pk in enumerate(pruned):
                _set_b_gate(pg, i, pk)
            pal, pah, p_deg = mobius_anf128(w_lo, w_hi)

            if 1 <= ps <= MAX_BOOL7_GATES and 3 <= p_deg <= 7:
                rng, rta = sm64_next(rng)
                t_a = _mod_u32_small(rta & 0xFF, 48)
                old_m = pop_meta[t_a]
                old_nl = (old_m >> 48) & 0xFF
                old_deg = (old_m >> 40) & 0xFF
                old_mc = (old_m >> 33) & 0x7F
                old_bal = (old_m >> 32) & 1
                old_s = (old_m >> 56) & 0xFF
                new_fit = (nl * 20 + p_deg * 16 + p_bal * 24) - (pmc * 10 + ps * 2 + (ac_max >> 3))
                old_fit = (old_nl * 20 + old_deg * 16 + old_bal * 24) - (old_mc * 10 + old_s * 2)
                if new_fit >= old_fit or old_nl == 0:
                    pop_gates[t_a][0] = pg[0]
                    pop_gates[t_a][1] = pg[1]
                    pop_gates[t_a][2] = pg[2]
                    pop_gates[t_a][3] = pg[3]
                    pop_meta[t_a] = (_pack_b_meta(ps, pmc, p_deg, nl, p_bal) | p_wt) & MASK64
                    pop_tt[t_a][0] = w_lo
                    pop_tt[t_a][1] = w_hi
                if nl > hdr[5]:
                    hdr[5] = nl

                if 40 <= nl <= 56:
                    pidx = (p_bal * 5 + (p_deg - 3)) * 17 + (nl - 40)
                    ac_q = min(15, ac_max >> 3)
                    ps_q = min(15, ps)
                    pmc_q = min(15, pmc)
                    s_key = (ps << 8) | (pmc_q << 4) | ac_q
                    mc_key = (pmc << 8) | (ps_q << 4) | ac_q
                    beat_s = 1 if s_key < pareto_s[pidx] else 0
                    beat_mc = 1 if mc_key < pareto_mc[pidx] else 0
                    if beat_s:
                        pareto_s[pidx] = s_key
                    if beat_mc:
                        pareto_mc[pidx] = mc_key
                    if beat_s or beat_mc:
                        hdr[4] = (hdr[4] + 1) & MASK64
                        elite = (
                            (nl >= 52 and p_deg >= 4)
                            or (p_bal == 1 and p_deg >= 5 and nl >= 48)
                            or (p_deg >= 6 and nl >= 48)
                        )
                        if elite:
                            hits += 1
                            sig_lo = sm64_mix(0x424F4F4C37000000 ^ w_lo ^ sm64_mix(w_hi) ^ (ps << 8) ^ (pmc << 16))
                            sig_hi = sm64_mix(pal ^ sm64_mix(pah) ^ (nl << 24) ^ (p_deg << 32) ^ (ac_max << 40))
                            sc = ((nl * 100 + p_deg * 30 + p_bal * 60) - (pmc * 20 + ps * 6)) * 65536 - (ac_max * 128)
                            if sc > 0 and sc > max_sc:
                                max_sc = sc
                            if emitted_here == 0 and _check_and_mark_seen(arena, base, hdr, sig_lo):
                                if len(emitted_recs) < emit_cap:
                                    pl = [0] * 24
                                    pl[0] = (
                                        ps
                                        | (pmc << 8)
                                        | (p_deg << 16)
                                        | (nl << 24)
                                        | (w_max << 32)
                                        | (ac_max << 40)
                                        | (p_wt << 48)
                                        | (p_bal << 56)
                                    )
                                    pl[1] = w_lo
                                    pl[2] = pal
                                    pl[3] = (
                                        beat_s
                                        | (beat_mc << 1)
                                        | (4 if nl >= 56 else 0)
                                        | (8 if (p_bal == 1 and p_deg >= 5 and nl >= 52) else 0)
                                        | (7 << 16)
                                    )
                                    pl[4] = pg[0]
                                    pl[5] = pg[1]
                                    pl[6] = pg[2]
                                    pl[7] = pg[3]
                                    pl[8] = w_hi
                                    pl[9] = pah
                                    emitted_recs.append({
                                        "seed_u64": int(cfg["seed_u64"]) & MASK64,
                                        "batch_seq": int(cfg["batch_seq"]) & MASK64,
                                        "work_id": (warp_gid << 20) | (it << 1) | pr,
                                        "hunt_id": R3_HUNT_ID_NATIVE,
                                        "kind_id": R3_KIND_BOOL6_PARETO,
                                        "score_q16": sc,
                                        "secondary_metric": (nl << 40) | (p_deg << 32) | (p_bal << 24) | (ps << 16) | (pmc << 8) | ac_max,
                                        "sig_lo": sig_lo,
                                        "sig_hi": sig_hi,
                                        "payload_u64": pl,
                                    })
                                    emitted_here = 1
                                    hdr[3] = (hdr[3] + 1) & MASK64

    struct.pack_into("<170H", arena, base + 576, *pareto_s)
    struct.pack_into("<170H", arena, base + 916, *pareto_mc)
    for i in range(48):
        struct.pack_into("<4Q", arena, base + 1256 + i * 32, *pop_gates[i])
    struct.pack_into("<48Q", arena, base + 2792, *pop_meta)
    for i in range(48):
        struct.pack_into("<2Q", arena, base + 3176 + i * 16, pop_tt[i][0], pop_tt[i][1])

    hdr[0] = rng & MASK64
    hdr[2] = (hdr[2] + int(cfg["inner_iters"])) & MASK64
    hdr[7] = max_sc & MASK64
    _write_slot_hdr(arena, base, hdr)

    xlo = sm64_mix(hdr[0] ^ hdr[4] ^ pop_tt[0][0] ^ pop_tt[0][1])
    xhi = sm64_mix(max_sc ^ hdr[5] ^ warp_gid)
    return evals, hits, xlo, xhi, max_sc, emitted_here


# --- Track 3 Mirror (8 Hard Crypto/ISA Target Bit-Vector Minimization) ---

def _get_bv12_inst_cpu(w0: int, w1: int, w2: int, idx: int) -> int:
    if idx < 5:
        return (w0 >> (idx * 12)) & 0xFFF
    if idx < 10:
        return (w1 >> ((idx - 5) * 12)) & 0xFFF
    return (w2 >> ((idx - 10) * 12)) & 0xFFF


def _set_bv12_inst_cpu(w0: int, w1: int, w2: int, idx: int, c12: int) -> Tuple[int, int, int]:
    v = c12 & 0xFFF
    if idx < 5:
        sh = idx * 12
        w0 = ((w0 & ~(0xFFF << sh)) | (v << sh)) & MASK64
    elif idx < 10:
        sh = (idx - 5) * 12
        w1 = ((w1 & ~(0xFFF << sh)) | (v << sh)) & MASK64
    else:
        sh = (idx - 10) * 12
        w2 = ((w2 & ~(0xFFF << sh)) | (v << sh)) & MASK64
    return w0, w1, w2


def _bv_is_unary_or_shift(op: int) -> bool:
    return op in (BV_OP_NOT, BV_OP_SHL, BV_OP_SHR)


def _pick_bv12_wire_cpu(raw: int, nw: int, n_vars: int) -> int:
    if n_vars == 1:
        k = _mod_u32_small(raw, nw - 1)
        return 0 if k == 0 else (k + 1)
    return _mod_u32_small(raw, nw)


def _gen_bv12_inst_cpu(rng: int, idx: int, n_vars: int, width: int) -> Tuple[int, int]:
    rng, r = sm64_next(rng)
    nw = 4 + idx
    op = _mod_u32_small(r & 0xFF, 10)
    if idx > 0 and ((r >> 8) & 3) == 0:
        u = nw - 1
    else:
        u = _pick_bv12_wire_cpu((r >> 12) & 0xFF, nw, n_vars)
    if op == BV_OP_NOT:
        v = 0
    elif op in (BV_OP_SHL, BV_OP_SHR):
        max_sh = (width - 1) if width <= 16 else 16
        v = _mod_u32_small((r >> 24) & 0xFF, max_sh)
    else:
        v = _pick_bv12_wire_cpu((r >> 24) & 0xFF, nw, n_vars)
        if op in (BV_OP_SUB, BV_OP_XOR, BV_OP_AND, BV_OP_OR) and v == u:
            v = (1 if n_vars >= 2 else 2) if u == 0 else 0
    return rng, pack_bv_inst(op, u, v)


def _gen_random_bv12_cpu(
    rng: int, min_l: int, max_l: int, tgt_id: int, n_vars: int, width: int
) -> Tuple[int, int, int, int, int]:
    w0 = 0
    w1 = 0
    w2 = 0
    span = (max_l - min_l + 1) if max_l >= min_l else 1
    rng, rn = sm64_next(rng)
    n = min(MAX_BV_INSTS, min_l + _mod_u32_small(rn & 0xFF, span))
    for i in range(n):
        rng, inst = _gen_bv12_inst_cpu(rng, i, n_vars, width)
        w0, w1, w2 = _set_bv12_inst_cpu(w0, w1, w2, i, inst)
    w0 = (w0 | (n << 60)) & MASK64
    w1 = (w1 | ((tgt_id & 15) << 60)) & MASK64
    return rng, w0, w1, w2, n


def _eval_bv12_wires_cpu(
    w0: int, w1: int, w2: int, length: int, vx: int, vy: int, width: int, out_mask: int
) -> List[int]:
    wires: List[int] = [vx, vy, 0, 1]
    out: List[int] = []
    for i in range(length):
        c12 = _get_bv12_inst_cpu(w0, w1, w2, i)
        op, u, v = unpack_bv_inst(c12)
        a = wires[u]
        if op == BV_OP_ADD:
            res = (a + wires[v]) & out_mask
        elif op == BV_OP_SUB:
            res = (a - wires[v]) & out_mask
        elif op == BV_OP_MUL:
            res = (a * wires[v]) & out_mask
        elif op == BV_OP_XOR:
            res = (a ^ wires[v]) & out_mask
        elif op == BV_OP_AND:
            res = (a & wires[v]) & out_mask
        elif op == BV_OP_OR:
            res = (a | wires[v]) & out_mask
        elif op == BV_OP_NOT:
            res = (~a) & out_mask
        elif op == BV_OP_SHL:
            sh = (v & 15) + 1
            res = ((a << sh) & out_mask) if sh < width else 0
        elif op == BV_OP_SHR:
            sh = (v & 15) + 1
            res = (a >> sh) if sh < width else 0
        else:
            res = clmul_lo_w(a, wires[v], width) & out_mask
        wires.append(res)
        out.append(res)
    return out


def _eval_bv12_fit16_cpu(
    w0: int, w1: int, w2: int, length: int, tgt_id: int, cb: Dict[str, Any]
) -> Tuple[int, int, int]:
    width, out_mask, in_mask, _nv = cb["bv_target_meta"][tgt_id]
    bv_vecs = cb["bv_vecs"]
    tgt_outs = cb["bv_target_out"][tgt_id]
    exact_mask = (1 << length) - 1
    err_last = 0
    exact_last = 0
    for t in range(16):
        vx = bv_vecs[t][0] & in_mask & out_mask
        vy = bv_vecs[t][1] & in_mask & out_mask
        tgt = tgt_outs[t] & out_mask
        w_out = _eval_bv12_wires_cpu(w0, w1, w2, length, vx, vy, width, out_mask)
        diff = (w_out[-1] ^ tgt) & out_mask
        if diff == 0:
            exact_last += 1
        else:
            err_last += diff.bit_count()
        if exact_mask != 0:
            for i in range(length):
                if ((exact_mask >> i) & 1) and w_out[i] != tgt:
                    exact_mask &= ~(1 << i)
    if exact_mask != 0:
        lsb = exact_mask & -exact_mask
        return 0, 16, lsb.bit_length()
    return err_last, exact_last, length


def _prune_canon_bv12_packed_cpu(
    in_w0: int, in_w1: int, in_w2: int, n_in: int, tgt_id: int
) -> Tuple[int, int, int, int, int, int]:
    if n_in == 0 or n_in > MAX_BV_INSTS:
        return 0, 0, 0, 0, 0, 0
    insts = [_get_bv12_inst_cpu(in_w0, in_w1, in_w2, i) for i in range(n_in)]
    pruned, hc, vm = prune_and_canon_bv12_expr(insts)
    nw0 = 0
    nw1 = 0
    nw2 = 0
    for i, c12 in enumerate(pruned):
        nw0, nw1, nw2 = _set_bv12_inst_cpu(nw0, nw1, nw2, i, c12)
    ol = len(pruned)
    nw0 = (nw0 | (ol << 60)) & MASK64
    nw1 = (nw1 | ((tgt_id & 15) << 60)) & MASK64
    nw2 = (nw2 | (hc << 24) | (vm << 25)) & MASK64
    return nw0, nw1, nw2, ol, hc, vm


def _verify_bv12_target_64_cpu(
    w0: int, w1: int, w2: int, length: int, tgt_id: int, cb: Dict[str, Any]
) -> Tuple[bool, int]:
    width, out_mask, in_mask, _nv = cb["bv_target_meta"][tgt_id]
    bv_vecs = cb["bv_vecs"]
    tgt_outs = cb["bv_target_out"][tgt_id]
    h = (0x5233425654475435 ^ ((tgt_id & 0xFF) << 48)) & MASK64
    for t in range(64):
        vx = bv_vecs[t][0] & in_mask & out_mask
        vy = bv_vecs[t][1] & in_mask & out_mask
        tgt = tgt_outs[t] & out_mask
        w_out = _eval_bv12_wires_cpu(w0, w1, w2, length, vx, vy, width, out_mask)
        val = w_out[-1]
        if val != tgt:
            return False, 0
        h = sm64_mix(h ^ val ^ (t << 56))
    return True, h


def _init_track3_warp_cpu(arena: bytearray, base: int, cb: Dict[str, Any], seed_u64: int, warp_gid: int) -> None:
    wrng = sm64_mix(seed_u64 ^ ((warp_gid * 0x9E3779B97F4A7C15) & MASK64) ^ 0x52344E4154330005)
    tgt_id = warp_gid & 7
    width, _om, _im, n_vars = cb["bv_target_meta"][tgt_id]

    hdr = [wrng, R3_ARENA_INIT_MAGIC_HI | R3_KIND_BV_SUPEROPT, 0, 0, 0, 0, 0, 0]
    _write_slot_hdr(arena, base, hdr)
    arena[base + 64 : base + WARP_SLOT_BYTES] = b"\x00" * (WARP_SLOT_BYTES - 64)
    struct.pack_into("<4I", arena, base + 3648, 0xFFFFFFFF, 0xFFFFFFFF, tgt_id, 0)
    struct.pack_into("<3Q", arena, base + 3664, 0, 0, 0)

    for lane in range(32):
        lrng = sm64_mix(wrng ^ (((lane + 1) * 0xBF58476D1CE4E5B9) & MASK64))
        for p in range(4):
            idx = lane + p * 32
            lrng, rw0, rw1, rw2, n = _gen_random_bv12_cpu(lrng, 2, 7, tgt_id, n_vars, width)
            err16, ex16, plen = _eval_bv12_fit16_cpu(rw0, rw1, rw2, n, tgt_id, cb)
            fkey = err16 * 32 + (16 - ex16) * 8 + plen
            pw0 = (rw0 & 0x0FFFFFFFFFFFFFFF) | (plen << 60)
            pw2 = (rw2 & 0x07FFFFFF) | ((fkey & MASK32) << 32)
            struct.pack_into("<3Q", arena, base + 576 + idx * 24, pw0 & MASK64, rw1 & MASK64, pw2 & MASK64)


def _step_track3_warp_cpu(
    arena: bytearray,
    base: int,
    cb: Dict[str, Any],
    cfg: Dict[str, Any],
    warp_gid: int,
    emitted_recs: List[Dict[str, Any]],
    emit_cap: int,
) -> Tuple[int, int, int, int, int, int]:
    hdr = _read_slot_hdr(arena, base)
    rng = hdr[0]
    evals = 0
    hits = 0
    emitted_here = 0
    max_sc = hdr[7]

    pop = [list(struct.unpack_from("<3Q", arena, base + 576 + i * 24)) for i in range(128)]
    best_exact_s, best_err_bits, tgt_id_stored, _pad_u32 = struct.unpack_from("<4I", arena, base + 3648)
    best_w0, best_w1, best_w2 = struct.unpack_from("<3Q", arena, base + 3664)
    tgt_id = warp_gid & 7
    width, _om, in_mask, n_vars = cb["bv_target_meta"][tgt_id]
    in_width = 4 if in_mask == 0x0F else (8 if in_mask == 0xFF else 64)

    for it in range(int(cfg["inner_iters"])):
        rng, step_seed = sm64_next(rng)
        lane_staged: List[Tuple[int, int, int, int, int, int]] = []
        win_fit_key = 0xFFFFFFFFFFFFFFFF
        win_fit_lane = 0
        win_ex_key = 0xFFFFFFFFFFFFFFFF
        win_ex_lane = 0
        sum_v64 = 0

        for lane in range(32):
            lrng = sm64_mix(step_seed ^ (((lane + 1) * 0x94D049BB133111EB) & MASK64))
            if lane < 6:
                lrng, rw0, rw1, rw2, rlen = _gen_random_bv12_cpu(lrng, 2, 8, tgt_id, n_vars, width)
            else:
                pool_base = 64 if ((lane & 1) != 0 and lane < 22) else 0
                lrng, rpi = sm64_next(lrng)
                best_pi = pool_base + (rpi & 63)
                best_pf = (pop[best_pi][2] >> 32) & MASK32
                for _tc in range(2):
                    lrng, rpi2 = sm64_next(lrng)
                    pi = pool_base + (rpi2 & 63)
                    pf = (pop[pi][2] >> 32) & MASK32
                    if pf < best_pf:
                        best_pf = pf
                        best_pi = pi
                rw0 = pop[best_pi][0]
                rw1 = pop[best_pi][1]
                rw2 = pop[best_pi][2] & 0xFFFFFF
                rlen = (rw0 >> 60) & 15
                if rlen < 2 or rlen > MAX_BV_INSTS:
                    lrng, rw0, rw1, rw2, rlen = _gen_random_bv12_cpu(lrng, 2, 6, tgt_id, n_vars, width)
                elif lane < 22:
                    nmut = 1 if lane < 16 else 2
                    for _m in range(nmut):
                        lrng, rgi = sm64_next(lrng)
                        gi = _mod_u32_small(rgi & 0xFF, rlen)
                        lrng, ni = _gen_bv12_inst_cpu(lrng, gi, n_vars, width)
                        rw0, rw1, rw2 = _set_bv12_inst_cpu(rw0, rw1, rw2, gi, ni)
                elif lane < 27:
                    lrng, rak = sm64_next(lrng)
                    add_k = 1 + (rak & 1)
                    if rlen + add_k > MAX_BV_INSTS:
                        add_k = MAX_BV_INSTS - rlen
                    if add_k == 0:
                        lrng, rgi = sm64_next(lrng)
                        gi = _mod_u32_small(rgi & 0xFF, rlen)
                        lrng, ni = _gen_bv12_inst_cpu(lrng, gi, n_vars, width)
                        rw0, rw1, rw2 = _set_bv12_inst_cpu(rw0, rw1, rw2, gi, ni)
                    else:
                        for a in range(add_k):
                            idx = rlen + a
                            lrng, inst = _gen_bv12_inst_cpu(lrng, idx, n_vars, width)
                            lrng, rb = sm64_next(lrng)
                            if (rb & 1) == 0:
                                op = (inst >> 8) & 15
                                v = inst & 15
                                u_prev = 4 + idx - 1
                                if op in (BV_OP_SUB, BV_OP_XOR, BV_OP_AND, BV_OP_OR) and v == u_prev:
                                    v = 0
                                inst = pack_bv_inst(op, u_prev, v)
                            rw0, rw1, rw2 = _set_bv12_inst_cpu(rw0, rw1, rw2, idx, inst)
                        rlen += add_k
                else:
                    if rlen > 2:
                        lrng, rdi = sm64_next(lrng)
                        drop_i = _mod_u32_small(rdi & 0xFF, rlen)
                        drop_inst = _get_bv12_inst_cpu(rw0, rw1, rw2, drop_i)
                        repl_w = (drop_inst >> 4) & 15
                        drop_w = 4 + drop_i
                        sw0 = 0
                        sw1 = 0
                        sw2 = 0
                        out_i = 0
                        for i in range(rlen):
                            if i == drop_i:
                                continue
                            c12 = _get_bv12_inst_cpu(rw0, rw1, rw2, i)
                            op, u, v = unpack_bv_inst(c12)
                            if u == drop_w:
                                u = repl_w
                            elif u > drop_w:
                                u -= 1
                            if not _bv_is_unary_or_shift(op):
                                if v == drop_w:
                                    v = repl_w
                                elif v > drop_w:
                                    v -= 1
                            sw0, sw1, sw2 = _set_bv12_inst_cpu(sw0, sw1, sw2, out_i, pack_bv_inst(op, u, v))
                            out_i += 1
                        rw0, rw1, rw2 = sw0, sw1, sw2
                        rlen = out_i
                        lrng, rsm = sm64_next(lrng)
                        if (rsm & 1) == 0:
                            lrng, rgi = sm64_next(lrng)
                            gi = _mod_u32_small(rgi & 0xFF, rlen)
                            lrng, ni = _gen_bv12_inst_cpu(lrng, gi, n_vars, width)
                            rw0, rw1, rw2 = _set_bv12_inst_cpu(rw0, rw1, rw2, gi, ni)
                    else:
                        lrng, rw0, rw1, rw2, rlen = _gen_random_bv12_cpu(lrng, 2, 5, tgt_id, n_vars, width)
                rw0 = ((rw0 & 0x0FFFFFFFFFFFFFFF) | (rlen << 60)) & MASK64
                rw1 = ((rw1 & 0x0FFFFFFFFFFFFFFF) | ((tgt_id & 15) << 60)) & MASK64

            err16, ex16, plen = _eval_bv12_fit16_cpu(rw0, rw1, rw2, rlen, tgt_id, cb)
            rw0 = ((rw0 & 0x0FFFFFFFFFFFFFFF) | (plen << 60)) & MASK64
            rw2 = rw2 & 0xFFFFFF
            rlen = plen
            exact64_ok = False
            fp64 = 0

            if err16 == 0:
                pw0, pw1, pw2, pl, _pc, _pvm = _prune_canon_bv12_packed_cpu(rw0, rw1, rw2, plen, tgt_id)
                if 2 <= pl <= MAX_BV_INSTS:
                    rw0, rw1, rw2, rlen = pw0, pw1, pw2, pl
                    sum_v64 += 64
                    ok64, fp64_got = _verify_bv12_target_64_cpu(rw0, rw1, rw2, rlen, tgt_id, cb)
                    if ok64:
                        exact64_ok = True
                        fp64 = fp64_got

            fkey = err16 * 32 + (16 - ex16) * 8 + rlen
            lane_staged.append((rw0, rw1, rw2, fp64, err16, fkey))
            fk64 = (fkey << 32) | lane
            if fk64 < win_fit_key or (fk64 == win_fit_key and lane < win_fit_lane):
                win_fit_key = fk64
                win_fit_lane = lane
            if exact64_ok:
                ek64 = (rlen << 32) | lane
                if ek64 < win_ex_key or (ek64 == win_ex_key and lane < win_ex_lane):
                    win_ex_key = ek64
                    win_ex_lane = lane

        evals += 512 + sum_v64

        div_lane = (it * 7 + 3) & 31
        fw0, fw1, fw2, _ffp, ferr, _ffk = lane_staged[win_fit_lane]
        dw0, dw1, dw2, _dfp, _derr, dfkey = lane_staged[div_lane]

        fkey_win = (win_fit_key >> 32) & MASK32
        rng, rr1 = sm64_next(rng)
        rng, rr2 = sm64_next(rng)
        r1 = rr1 & 63
        r2 = rr2 & 63
        f1 = (pop[r1][2] >> 32) & MASK32
        f2 = (pop[r2][2] >> 32) & MASK32
        rep = r1 if f1 >= f2 else r2
        rep_f = f1 if f1 >= f2 else f2
        if fkey_win <= rep_f:
            pop[rep][0] = fw0
            pop[rep][1] = fw1
            pop[rep][2] = ((fw2 & 0x07FFFFFF) | (fkey_win << 32)) & MASK64
            hdr[4] = (hdr[4] + 1) & MASK64
        if ferr < best_err_bits:
            best_err_bits = ferr

        rng, rds = sm64_next(rng)
        dslot = 64 + (rds & 63)
        pop[dslot][0] = dw0
        pop[dslot][1] = dw1
        pop[dslot][2] = ((dw2 & 0x07FFFFFF) | ((dfkey & MASK32) << 32)) & MASK64

        if win_ex_key != 0xFFFFFFFFFFFFFFFF:
            ex_w0, ex_w1, ex_w2, ex_fp64, _eerr, _efk = lane_staged[win_ex_lane]
            win_s = (win_ex_key >> 32) & MASK32
            win_carry = (ex_w2 >> 24) & 1
            win_vm = (ex_w2 >> 25) & 3
            hits += 1
            hdr[5] = (hdr[5] + 1) & MASK64

            es = hdr[5] & 3
            pop[es][0] = ex_w0
            pop[es][1] = ex_w1
            pop[es][2] = ((ex_w2 & 0x07FFFFFF) | (win_s << 32)) & MASK64

            sc = ((20 - win_s) * 1000 + width * 10) << 16
            if sc > max_sc:
                max_sc = sc

            if win_s < best_exact_s:
                best_exact_s = win_s
                best_w0 = ex_w0
                best_w1 = ex_w1
                best_w2 = ex_w2

                sig_lo = sm64_mix(0x4256544754333500 ^ (tgt_id << 40) ^ (win_s << 32) ^ ex_w0 ^ sm64_mix(ex_w1))
                sig_hi = sm64_mix(ex_fp64 ^ ex_w2 ^ (tgt_id << 24))
                if emitted_here == 0 and _check_and_mark_seen(arena, base, hdr, sig_lo):
                    if len(emitted_recs) < emit_cap:
                        pl = [0] * 24
                        pl[0] = tgt_id | (win_s << 8) | (width << 16) | (in_width << 24) | (win_carry << 32) | (win_vm << 40)
                        pl[1] = ex_w0
                        pl[2] = ex_w1
                        pl[3] = ex_w2 & 0x07FFFFFF
                        pl[4] = ex_fp64
                        emitted_recs.append({
                            "seed_u64": int(cfg["seed_u64"]) & MASK64,
                            "batch_seq": int(cfg["batch_seq"]) & MASK64,
                            "work_id": (warp_gid << 20) | it,
                            "hunt_id": R3_HUNT_ID_NATIVE,
                            "kind_id": R3_KIND_BV_SUPEROPT,
                            "score_q16": sc,
                            "secondary_metric": (tgt_id << 32) | (win_s << 16) | (width << 8) | win_carry,
                            "sig_lo": sig_lo,
                            "sig_hi": sig_hi,
                            "payload_u64": pl,
                        })
                        emitted_here = 1
                        hdr[3] = (hdr[3] + 1) & MASK64

    for i in range(128):
        struct.pack_into("<3Q", arena, base + 576 + i * 24, *pop[i])
    struct.pack_into("<4I", arena, base + 3648, best_exact_s & MASK32, best_err_bits & MASK32, tgt_id_stored & MASK32, 0)
    struct.pack_into("<3Q", arena, base + 3664, best_w0 & MASK64, best_w1 & MASK64, best_w2 & MASK64)

    hdr[0] = rng & MASK64
    hdr[2] = (hdr[2] + int(cfg["inner_iters"])) & MASK64
    hdr[7] = max_sc & MASK64
    _write_slot_hdr(arena, base, hdr)

    xlo = sm64_mix(hdr[0] ^ hdr[4] ^ pop[0][0])
    xhi = sm64_mix(max_sc ^ hdr[5] ^ warp_gid ^ (best_exact_s & MASK32))
    return evals, hits, xlo, xhi, max_sc, emitted_here


# ---------------------------------------------------------------------------
# Full Grid CPU Reference Runners (`cpu_r2_init_state`, `cpu_r2_step_batch`)
# ---------------------------------------------------------------------------

def cpu_r2_init_state(const_data: Dict[str, Any], cfg: Dict[str, Any]) -> Tuple[bytearray, Dict[str, int]]:
    arena_bytes = int(cfg["arena_bytes"])
    grid_blocks = int(cfg["grid_blocks"])
    block_threads = int(cfg["block_threads"])
    n_warps = block_threads >> 5
    arena = bytearray(arena_bytes)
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
        kind = _wgid_to_kind(wgid)
        is_b7 = _wgid_is_bool7(wgid)
        for wid in range(n_warps):
            warp_gid = wgid * n_warps + wid
            base = warp_gid * WARP_SLOT_BYTES
            if kind == R3_KIND_EQ_THEORY:
                _init_track1_warp_cpu(arena, base, const_data, seed_u64, warp_gid)
            elif kind == R3_KIND_BOOL6_PARETO:
                if is_b7:
                    _init_track2_b7_warp_cpu(arena, base, const_data, seed_u64, warp_gid)
                else:
                    _init_track2_warp_cpu(arena, base, const_data, seed_u64, warp_gid)
            else:
                _init_track3_warp_cpu(arena, base, const_data, seed_u64, warp_gid)
            hdr = _read_slot_hdr(arena, base)
            stats["evals_completed"] += 1
            stats["digest_xor_lo"] ^= hdr[0]
            stats["digest_xor_hi"] ^= sm64_mix(hdr[1] ^ warp_gid)
    return arena, stats


def _track_soft_cap(cfg: Dict[str, Any], kind: int) -> int:
    total_warps = int(cfg["grid_blocks"]) * (int(cfg["block_threads"]) >> 5)
    cap = int(cfg["max_out_records"])
    if cap >= total_warps:
        return min(cap, MAX_EMIT_PER_BATCH)
    if cap > 16:
        cap = 16
    if kind == R3_KIND_BOOL6_PARETO:
        c2 = cap >> 1
        return c2 if c2 > 0 else 1
    if kind == R3_KIND_EQ_THEORY:
        c1 = (cap * 3) >> 2
        return c1 if c1 > 0 else 1
    return cap


def cpu_r2_step_batch(
    arena: bytearray,
    const_data: Dict[str, Any],
    cfg: Dict[str, Any],
) -> Tuple[Dict[str, int], List[Dict[str, Any]]]:
    grid_blocks = int(cfg["grid_blocks"])
    block_threads = int(cfg["block_threads"])
    n_warps = block_threads >> 5
    recs: List[Dict[str, Any]] = []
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
    for wgid in range(grid_blocks):
        kind = _wgid_to_kind(wgid)
        is_b7 = _wgid_is_bool7(wgid)
        cap_k = _track_soft_cap(cfg, kind)
        for wid in range(n_warps):
            warp_gid = wgid * n_warps + wid
            base = warp_gid * WARP_SLOT_BYTES
            if kind == R3_KIND_EQ_THEORY:
                ev, ht, xlo, xhi, ma, mb = _step_track1_warp_cpu(arena, base, const_data, cfg, warp_gid, recs, cap_k)
            elif kind == R3_KIND_BOOL6_PARETO:
                if is_b7:
                    ev, ht, xlo, xhi, ma, mb = _step_track2_b7_warp_cpu(arena, base, const_data, cfg, warp_gid, recs, cap_k)
                else:
                    ev, ht, xlo, xhi, ma, mb = _step_track2_warp_cpu(arena, base, const_data, cfg, warp_gid, recs, cap_k)
            else:
                ev, ht, xlo, xhi, ma, mb = _step_track3_warp_cpu(arena, base, const_data, cfg, warp_gid, recs, cap_k)
            stats["evals_completed"] += ev
            stats["hits_total"] += ht
            stats["digest_xor_lo"] ^= xlo
            stats["digest_xor_hi"] ^= xhi
            if ma > stats["metric_a"]:
                stats["metric_a"] = ma
            stats["metric_b"] += mb
    stats["records_emitted"] = len(recs)
    return stats, recs


# ---------------------------------------------------------------------------
# Independent From-Scratch Candidate Record Verifier (All 3 Sub-Tracks + bool7!)
# ---------------------------------------------------------------------------

def verify_candidate_record(rec: Dict[str, Any], const_data: Dict[str, Any]) -> Tuple[bool, Dict[str, Any]]:
    if int(rec["hunt_id"]) != R3_HUNT_ID_NATIVE:
        return False, {"error": f"bad_hunt_id:{rec['hunt_id']}"}
    kind_id = int(rec["kind_id"])
    pl = rec["payload_u64"]

    if kind_id == R3_KIND_EQ_THEORY:
        sub_kind = int(pl[0])
        l1 = int(pl[1]) & MASK64
        l2 = int(pl[2]) & MASK64
        meta3 = int(pl[3])
        n_wit = meta3 & 0xFF
        if sub_kind not in (1, 2) or n_wit < 4 or n_wit > 8:
            return False, {"error": f"bad_eq_meta:sub={sub_kind},n={n_wit}"}
        if l1 == 0 or l2 == 0 or l1 == l2:
            return False, {"error": "trivial_eq_identical", "filter_class": "trivial"}
        for eq_u64 in (l1, l2):
            tl = eq_u64 & MASK32
            tr = (eq_u64 >> 32) & MASK32
            try:
                al = term_to_ast(tl)
                ar = term_to_ast(tr)
            except ValueError:
                return False, {"error": f"malformed_eq_term:0x{eq_u64:016x}", "filter_class": "malformed"}
            if ast_to_term(al) != tl or ast_to_term(ar) != tr or canon_eq(tl, tr) != eq_u64:
                return False, {"error": f"noncanonical_eq_term:0x{eq_u64:016x}", "filter_class": "malformed"}
        if (l1 & MASK32) == (l1 >> 32) or (l2 & MASK32) == (l2 >> 32):
            return False, {"error": "trivial_eq_refl", "filter_class": "trivial"}
        if l1 == mirror_eq(l2, const_data["tree_shapes"], const_data["mirror_idx"]):
            return False, {"error": "trivial_eq_mirror", "filter_class": "trivial"}
        if is_var_specialization(l1, l2):
            return False, {"error": "trivial_eq_varsub", "filter_class": "trivial"}
        tbl: List[int] = []
        for k in range(4):
            w = int(pl[4 + k]) & MASK64
            tbl.append(w & MASK32)
            tbl.append((w >> 32) & MASK32)
        for a in range(n_wit):
            for b in range(n_wit):
                if ((tbl[a] >> (b << 2)) & 7) >= n_wit:
                    return False, {"error": "magma_entry_oob"}
        sat1, fail1 = check_magma_eq(l1, tbl, n_wit)
        if not sat1:
            return False, {"error": f"witness_fails_L1:{fail1}"}
        if sub_kind == 1:
            if not is_magma_nondegenerate(tbl, n_wit):
                return False, {"error": "conjecture_witness_degenerate"}
            return True, {
                "kind": "EQ_SURVIVING_CONJECTURE",
                "sub_kind": 1,
                "l1": l1,
                "l2": l2,
                "l1_str": format_eq(l1),
                "l2_str": format_eq(l2),
                "n_wit": n_wit,
                "tbl": tbl,
                "ops_l1": eq_total_ops(l1),
                "ops_l2": eq_total_ops(l2),
            }
        if n_wit < 4 or n_wit > 8:
            return False, {"error": f"sharp_sep_n_oob:{n_wit}"}
        sat2, _fail2 = check_magma_eq(l2, tbl, n_wit)
        if sat2:
            return False, {"error": "sep_witness_satisfies_L2"}
        fxyz = int(pl[8])
        fx, fy, fz = fxyz & 0xFF, (fxyz >> 8) & 0xFF, (fxyz >> 16) & 0xFF
        if fx >= n_wit or fy >= n_wit or fz >= n_wit:
            return False, {"error": "falsifying_triple_oob"}
        if eval_term_magma(l2 & MASK32, tbl, fx, fy, fz) == eval_term_magma((l2 >> 32) & MASK32, tbl, fx, fy, fz):
            return False, {"error": "reported_falsifying_triple_wrong"}
        return True, {
            "kind": "EQ_SHARP_SEPARATION",
            "sub_kind": 2,
            "l1": l1,
            "l2": l2,
            "l1_str": format_eq(l1),
            "l2_str": format_eq(l2),
            "n_sep": n_wit,
            "tbl": tbl,
            "fail_triple": (fx, fy, fz),
            "ops_l1": eq_total_ops(l1),
            "ops_l2": eq_total_ops(l2),
        }

    if kind_id == R3_KIND_BOOL6_PARETO:
        m0 = int(pl[0])
        s_live = m0 & 0xFF
        mc_live = (m0 >> 8) & 0xFF
        deg = (m0 >> 16) & 0xFF
        nl = (m0 >> 24) & 0xFF
        w_max = (m0 >> 32) & 0xFF
        ac_max = (m0 >> 40) & 0xFF
        wt = (m0 >> 48) & 0xFF
        bal = (m0 >> 56) & 0xFF
        n_vars = (int(pl[3]) >> 16) & 0xFF
        if n_vars == 0:
            n_vars = 6

        g = [int(pl[4]), int(pl[5]), int(pl[6]), int(pl[7])]
        if n_vars == 6:
            tt_exp = int(pl[1]) & MASK64
            anf_exp = int(pl[2]) & MASK64
            if s_live < 1 or s_live > MAX_BOOL6_GATES:
                return False, {"error": f"bad_s_live:{s_live}"}
            gates = [_get_b_gate(g, i) for i in range(s_live)]
            for i, pk in enumerate(gates):
                op, u, v = unpack_bool_gate(pk)
                if op > 4 or u >= 6 + i or v >= 6 + i:
                    return False, {"error": f"bad_bool6_gate:{i}:{op}:{u}:{v}"}
            tt_got = eval_bool6_circuit(gates)
            if tt_got != tt_exp:
                return False, {"error": f"tt_mismatch:got=0x{tt_got:016x},exp=0x{tt_exp:016x}"}
            anf_got, deg_got = mobius_anf64(tt_got)
            if anf_got != anf_exp or deg_got != deg:
                return False, {"error": f"anf_deg_mismatch:deg={deg_got}!={deg}"}
            wm_got, nl_got, ac_got, wt_got, bal_got = fwht_and_ac64(tt_got)
            if (wm_got, nl_got, ac_got, wt_got, bal_got) != (w_max, nl, ac_max, wt, bal):
                return False, {"error": f"fwht_mismatch:{(wm_got, nl_got, ac_got, wt_got, bal_got)}"}
            mc_got = sum(BOOL_OP_IS_NL[unpack_bool_gate(pk)[0]] for pk in gates)
            if mc_got != mc_live:
                return False, {"error": f"mc_mismatch:{mc_got}!={mc_live}"}
            return True, {
                "kind": "BOOL6_PARETO",
                "n_vars": 6,
                "s_live": s_live,
                "mc_live": mc_live,
                "deg": deg,
                "nl": nl,
                "w_max": w_max,
                "ac_max": ac_max,
                "wt": wt,
                "bal": bal,
                "tt": tt_got,
                "anf": anf_got,
                "gates": gates,
            }

        if n_vars == 7:
            tt_lo_exp = int(pl[1]) & MASK64
            anf_lo_exp = int(pl[2]) & MASK64
            tt_hi_exp = int(pl[8]) & MASK64
            anf_hi_exp = int(pl[9]) & MASK64
            if s_live < 1 or s_live > MAX_BOOL7_GATES:
                return False, {"error": f"bad_bool7_s_live:{s_live}"}
            gates = [_get_b_gate(g, i) for i in range(s_live)]
            for i, pk in enumerate(gates):
                op, u, v = unpack_bool_gate(pk)
                if op > 4 or u >= 7 + i or v >= 7 + i:
                    return False, {"error": f"bad_bool7_gate:{i}:{op}:{u}:{v}"}
            tt_lo_got, tt_hi_got = eval_bool7_circuit(gates)
            if tt_lo_got != tt_lo_exp or tt_hi_got != tt_hi_exp:
                return False, {"error": f"bool7_tt_mismatch"}
            al_got, ah_got, deg_got = mobius_anf128(tt_lo_got, tt_hi_got)
            if al_got != anf_lo_exp or ah_got != anf_hi_exp or deg_got != deg:
                return False, {"error": f"bool7_anf_deg_mismatch:deg={deg_got}!={deg}"}
            wm_got, nl_got, ac_got, wt_got, bal_got = fwht_and_ac128(tt_lo_got, tt_hi_got)
            if (wm_got, nl_got, ac_got, wt_got, bal_got) != (w_max, nl, ac_max, wt, bal):
                return False, {"error": f"bool7_fwht_mismatch:{(wm_got, nl_got, ac_got, wt_got, bal_got)}"}
            mc_got = sum(BOOL_OP_IS_NL[unpack_bool_gate(pk)[0]] for pk in gates)
            if mc_got != mc_live:
                return False, {"error": f"bool7_mc_mismatch:{mc_got}!={mc_live}"}
            return True, {
                "kind": "BOOL7_PARETO",
                "n_vars": 7,
                "s_live": s_live,
                "mc_live": mc_live,
                "deg": deg,
                "nl": nl,
                "w_max": w_max,
                "ac_max": ac_max,
                "wt": wt,
                "bal": bal,
                "tt_lo": tt_lo_got,
                "tt_hi": tt_hi_got,
                "anf_lo": al_got,
                "anf_hi": ah_got,
                "gates": gates,
            }

        return False, {"error": f"bad_bool_n_vars:{n_vars}"}

    if kind_id == R3_KIND_BV_SUPEROPT:
        m0 = int(pl[0])
        tgt_id = m0 & 0xFF
        s_live = (m0 >> 8) & 0xFF
        width = (m0 >> 16) & 0xFF
        in_width = (m0 >> 24) & 0xFF
        has_carry = (m0 >> 32) & 0xFF
        var_mask = (m0 >> 40) & 0xFF
        w0 = int(pl[1]) & MASK64
        w1 = int(pl[2]) & MASK64
        w2 = int(pl[3]) & MASK64
        fp64_exp = int(pl[4]) & MASK64
        if tgt_id >= N_BV_TARGETS:
            return False, {"error": f"bad_bv_tgt_id:{tgt_id}"}
        sp = BV_TARGET_SPECS[tgt_id]
        if width != int(sp["width"]) or in_width != int(sp["in_width"]):
            return False, {"error": f"bad_bv_width:{width},{in_width}"}
        if s_live < 2 or s_live > MAX_BV_INSTS:
            return False, {"error": f"bad_bv_len:{s_live}"}
        insts, tid_u, hc_u, vm_u = unpack_bv12_expr(w0, w1, w2)
        if len(insts) != s_live or tid_u != tgt_id or hc_u != has_carry or vm_u != var_mask:
            return False, {"error": "bv_header_mismatch"}
        for idx, c12 in enumerate(insts):
            op, u, v = unpack_bv_inst(c12)
            if op >= 10 or u >= 4 + idx:
                return False, {"error": f"bad_bv_inst:{idx}:{op}:{u}:{v}"}
            if not _bv_is_unary_or_shift(op) and v >= 4 + idx:
                return False, {"error": f"bad_bv_inst_v:{idx}:{op}:{u}:{v}"}
        in_mask = int(sp["in_mask"])
        out_mask = int(sp["out_mask"])
        h = (0x5233425654475435 ^ ((tgt_id & 0xFF) << 48)) & MASK64
        for t, (vx, vy, _vz) in enumerate(const_data["bv_vecs"]):
            got = eval_bv12_expr(insts, vx, vy, width=width, in_mask=in_mask)
            exp = eval_bv_target_exact(tgt_id, vx, vy) & out_mask
            if got != exp:
                return False, {"error": f"bv_64vec_mismatch:t={t}:got=0x{got:x},exp=0x{exp:x}"}
            h = sm64_mix(h ^ val_mask(got, out_mask) ^ (t << 56))
        if h != fp64_exp:
            return False, {"error": f"bv_fp64_mismatch:got=0x{h:016x},exp=0x{fp64_exp:016x}"}
        return True, {
            "kind": "BV_FIXED_TARGET_MIN",
            "tgt_id": tgt_id,
            "target_name": str(sp["name"]),
            "s_live": s_live,
            "width": width,
            "in_width": in_width,
            "in_mask": in_mask,
            "out_mask": out_mask,
            "has_carry": has_carry,
            "var_mask": var_mask,
            "w0": w0,
            "w1": w1,
            "w2": w2,
            "insts": insts,
            "expr_str": format_bv12_expr(insts),
            "fp64": h,
        }

    return False, {"error": f"unknown_kind_id:{kind_id}"}


def val_mask(val: int, out_mask: int) -> int:
    return val & out_mask


# ---------------------------------------------------------------------------
# Offline CPU-Only Replay Determinism & Self-Consistency Test (`--cpu-replay-test`)
# ---------------------------------------------------------------------------

def run_cpu_only_replay_test(const_path: Path, inner_iters: int = 16) -> Dict[str, Any]:
    """Pure CPU-only replay determinism + full record verification across all 4 sub-tracks."""
    const_raw = _safe_read_bytes(const_path)
    const_data = parse_r3_native_const(const_raw)

    grid_blocks = 20
    block_threads = 64
    total_warps = grid_blocks * (block_threads >> 5)
    arena_bytes = total_warps * WARP_SLOT_BYTES
    cfg_base: Dict[str, Any] = {
        "abi_magic": R2_ABI_MAGIC,
        "hunt_id": R3_HUNT_ID_NATIVE,
        "slot_id": 2,
        "seed_u64": 0x52344E4154534D4B,
        "batch_seq": 0,
        "work_offset": 0,
        "inner_iters": int(inner_iters),
        "grid_blocks": grid_blocks,
        "block_threads": block_threads,
        "max_out_records": MAX_EMIT_PER_BATCH,
        "arena_bytes": arena_bytes,
        "const_bytes": len(const_raw),
        "aux_flags": 0,
    }
    cfg_b1 = dict(cfg_base, batch_seq=1, work_offset=0)
    cfg_b2 = dict(cfg_base, batch_seq=2, work_offset=int(inner_iters))

    a_arena, a_init = cpu_r2_init_state(const_data, cfg_base)
    a_ar0 = bytes(a_arena)
    a_st1, a_r1 = cpu_r2_step_batch(a_arena, const_data, cfg_b1)
    a_st2, a_r2 = cpu_r2_step_batch(a_arena, const_data, cfg_b2)
    a_ar2 = bytes(a_arena)

    b_arena, b_init = cpu_r2_init_state(const_data, cfg_base)
    b_ar0 = bytes(b_arena)
    b_st1, b_r1 = cpu_r2_step_batch(b_arena, const_data, cfg_b1)
    b_st2, b_r2 = cpu_r2_step_batch(b_arena, const_data, cfg_b2)
    b_ar2 = bytes(b_arena)

    verified_ok = 0
    verified_fail = 0
    by_subtrack: Dict[str, int] = {"eq_1a": 0, "eq_1b": 0, "bool6": 0, "bool7": 0, "bv": 0}
    errors: List[str] = []
    for rec in a_r1 + a_r2:
        ok, info = verify_candidate_record(rec, const_data)
        if ok:
            verified_ok += 1
            k = str(info.get("kind", ""))
            if k == "EQ_SURVIVING_CONJECTURE":
                by_subtrack["eq_1a"] += 1
            elif k == "EQ_SHARP_SEPARATION":
                by_subtrack["eq_1b"] += 1
            elif k == "BOOL6_PARETO":
                by_subtrack["bool6"] += 1
            elif k == "BOOL7_PARETO":
                by_subtrack["bool7"] += 1
            elif k == "BV_FIXED_TARGET_MIN":
                by_subtrack["bv"] += 1
        else:
            verified_fail += 1
            errors.append(str(info.get("error")))

    det_ok = (
        a_init == b_init
        and a_ar0 == b_ar0
        and a_st1 == b_st1
        and a_st2 == b_st2
        and a_ar2 == b_ar2
        and a_r1 == b_r1
        and a_r2 == b_r2
    )
    all_ok = det_ok and verified_fail == 0 and a_init["error_code"] == 0 and a_st1["error_code"] == 0 and a_st2["error_code"] == 0
    return {
        "schema": "r3_silicon_native_cpu_replay_test_v3",
        "round": "r4",
        "verdict": "PASS" if all_ok else "FAIL",
        "const_blake3": const_data["blake3"],
        "deterministic_replay": det_ok,
        "evals_batch1": a_st1["evals_completed"],
        "evals_batch2": a_st2["evals_completed"],
        "records_verified_ok": verified_ok,
        "records_verified_fail": verified_fail,
        "verified_by_subtrack": by_subtrack,
        "errors": errors[:16],
    }


# ---------------------------------------------------------------------------
# Live RX 7900 XTX Bit-Exact GPU == CPU Smoke Replay
# ---------------------------------------------------------------------------

def _rec_sort_key(rec: Dict[str, Any]) -> Tuple[int, int, int, int]:
    return (int(rec["kind_id"]), int(rec["work_id"]), int(rec["sig_lo"]), int(rec["sig_hi"]))


def run_gpu_cpu_smoke_test(hsaco_path: Path, const_path: Path, slot_id: int) -> Dict[str, Any]:
    const_raw = _safe_read_bytes(const_path)
    const_data = parse_r3_native_const(const_raw)
    hsaco_b3 = verify_v3.blake3_hash(_safe_read_bytes(hsaco_path))

    grid_blocks = 20
    block_threads = 64
    total_warps = grid_blocks * (block_threads >> 5)
    arena_bytes = total_warps * WARP_SLOT_BYTES
    max_out = MAX_EMIT_PER_BATCH
    seed = 0x52344E4154534D4B

    cfg_base: Dict[str, Any] = {
        "abi_magic": R2_ABI_MAGIC,
        "hunt_id": R3_HUNT_ID_NATIVE,
        "slot_id": slot_id,
        "seed_u64": seed,
        "batch_seq": 0,
        "work_offset": 0,
        "inner_iters": 16,
        "grid_blocks": grid_blocks,
        "block_threads": block_threads,
        "max_out_records": max_out,
        "arena_bytes": arena_bytes,
        "const_bytes": len(const_raw),
        "aux_flags": 0,
    }
    cfg_b1 = dict(cfg_base, batch_seq=1, work_offset=0, inner_iters=16)
    cfg_b2 = dict(cfg_base, batch_seq=2, work_offset=16, inner_iters=16)

    with GR.GpuSlotLease(
        who="r4-silicon-native-smoke",
        what="Round-4 Slot-2 silicon_native GPU==CPU bit-exact replay smoke",
        evidence=str(hsaco_path),
    ) as lease:
        actual_slot = int(lease.slot_idx or 0)
        cfg_init = dict(cfg_base, slot_id=actual_slot)
        cfg_b1["slot_id"] = actual_slot
        cfg_b2["slot_id"] = actual_slot

        runner = GR.HipModuleRunner(hsaco_path=hsaco_path)
        try:
            d_arena = runner.zeros(arena_bytes)
            d_const = runner.upload_bytes(const_raw)
            d_cfg = runner.zeros(128)
            d_stats = runner.zeros(64)
            d_out = runner.zeros(max_out * 256)

            def _upload_into(dst_ptr: ctypes.c_void_p, payload: bytes) -> None:
                buf = (ctypes.c_uint8 * len(payload)).from_buffer_copy(payload)
                runner._check(
                    runner.dll.hipMemcpyAsync(
                        dst_ptr,
                        ctypes.byref(buf),
                        len(payload),
                        GR.HIP_MEMCPY_HOST_TO_DEVICE,
                        runner.stream,
                    ),
                    "hipMemcpyAsync H2D",
                )
                runner.sync_stream()

            runner.memset_async(d_arena, 0, arena_bytes)
            runner.memset_async(d_stats, 0, 64)
            _upload_into(d_cfg, pack_dispatch_config(cfg_init))
            runner.launch("r2_init_state", grid_blocks * block_threads, [d_arena, d_const, d_cfg, d_stats], block_x=block_threads)
            gpu_init_st = unpack_batch_stats(runner.download_bytes(d_stats, 64))
            gpu_arena0 = runner.download_bytes(d_arena, arena_bytes)

            runner.memset_async(d_stats, 0, 64)
            _upload_into(d_cfg, pack_dispatch_config(cfg_b1))
            t0 = time.perf_counter_ns()
            runner.launch("r2_step_batch", grid_blocks * block_threads, [d_arena, d_const, d_cfg, d_stats, d_out], block_x=block_threads)
            t1_ns = time.perf_counter_ns() - t0
            gpu_st1 = unpack_batch_stats(runner.download_bytes(d_stats, 64))
            raw1 = runner.download_bytes(d_out, gpu_st1["records_emitted"] * 256)
            gpu_recs1 = [unpack_candidate_record(raw1, i * 256) for i in range(gpu_st1["records_emitted"])]

            runner.memset_async(d_stats, 0, 64)
            _upload_into(d_cfg, pack_dispatch_config(cfg_b2))
            t0 = time.perf_counter_ns()
            runner.launch("r2_step_batch", grid_blocks * block_threads, [d_arena, d_const, d_cfg, d_stats, d_out], block_x=block_threads)
            t2_ns = time.perf_counter_ns() - t0
            gpu_st2 = unpack_batch_stats(runner.download_bytes(d_stats, 64))
            raw2 = runner.download_bytes(d_out, gpu_st2["records_emitted"] * 256)
            gpu_recs2 = [unpack_candidate_record(raw2, i * 256) for i in range(gpu_st2["records_emitted"])]
            gpu_arena2 = runner.download_bytes(d_arena, arena_bytes)

            lease.set_outcome("completed", f"r4_replay_smoke b1_ns={t1_ns} b2_ns={t2_ns}")
        finally:
            runner.close()

    cpu_arena, cpu_init_st = cpu_r2_init_state(const_data, cfg_init)
    cpu_arena0 = bytes(cpu_arena)
    cpu_st1, cpu_recs1 = cpu_r2_step_batch(cpu_arena, const_data, cfg_b1)
    cpu_st2, cpu_recs2 = cpu_r2_step_batch(cpu_arena, const_data, cfg_b2)
    cpu_arena2 = bytes(cpu_arena)

    init_ok = gpu_init_st == cpu_init_st
    arena0_ok = gpu_arena0 == cpu_arena0
    st1_ok = gpu_st1 == cpu_st1
    st2_ok = gpu_st2 == cpu_st2
    arena2_ok = gpu_arena2 == cpu_arena2
    recs1_ok = sorted(gpu_recs1, key=_rec_sort_key) == sorted(cpu_recs1, key=_rec_sort_key)
    recs2_ok = sorted(gpu_recs2, key=_rec_sort_key) == sorted(cpu_recs2, key=_rec_sort_key)

    verified_ok = 0
    verified_fail = 0
    by_kind = {1: 0, 2: 0, 3: 0}
    for r in gpu_recs1 + gpu_recs2:
        ok, _info = verify_candidate_record(r, const_data)
        if ok:
            verified_ok += 1
            by_kind[int(r["kind_id"])] = by_kind.get(int(r["kind_id"]), 0) + 1
        else:
            verified_fail += 1

    all_ok = (
        init_ok
        and arena0_ok
        and st1_ok
        and st2_ok
        and arena2_ok
        and recs1_ok
        and recs2_ok
        and verified_fail == 0
        and gpu_init_st["error_code"] == 0
        and gpu_st1["error_code"] == 0
        and gpu_st2["error_code"] == 0
    )

    return {
        "schema": "r3_silicon_native_replay_smoke_v3",
        "round": "r4",
        "verdict": "PASS" if all_ok else "FAIL",
        "hsaco_blake3": hsaco_b3.hex(),
        "init_stats_match": init_ok,
        "arena0_bit_exact": arena0_ok,
        "batch1_stats_match": st1_ok,
        "batch2_stats_match": st2_ok,
        "arena2_bit_exact": arena2_ok,
        "batch1_recs_match": recs1_ok,
        "batch2_recs_match": recs2_ok,
        "gpu_st1": gpu_st1,
        "cpu_st1": cpu_st1,
        "gpu_st2": gpu_st2,
        "cpu_st2": cpu_st2,
        "batch1_wall_ns": t1_ns,
        "batch2_wall_ns": t2_ns,
        "records_verified_ok": verified_ok,
        "records_verified_fail": verified_fail,
        "verified_by_kind": {"eq_theory": by_kind[1], "bool_pareto": by_kind[2], "bv_superopt": by_kind[3]},
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Bit-exact CPU replay & GPU smoke test for r3_silicon_native (Round-4)")
    ap.add_argument("--smoke-test", action="store_true")
    ap.add_argument("--cpu-replay-test", action="store_true")
    ap.add_argument("--inner-iters", type=int, default=16)
    ap.add_argument("--hsaco", type=Path, default=DEFAULT_HSACO_PATH)
    ap.add_argument("--const-file", type=Path, default=DEFAULT_CONST_BIN)
    ap.add_argument("--slot-id", type=int, default=2)
    args = ap.parse_args()
    if args.cpu_replay_test:
        res = run_cpu_only_replay_test(args.const_file, inner_iters=args.inner_iters)
        print(json.dumps(res, indent=2))
        return 0 if res["verdict"] == "PASS" else 1
    if args.smoke_test:
        res = run_gpu_cpu_smoke_test(args.hsaco, args.const_file, args.slot_id)
        print(json.dumps(res, indent=2))
        return 0 if res["verdict"] == "PASS" else 1
    ap.print_help()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
