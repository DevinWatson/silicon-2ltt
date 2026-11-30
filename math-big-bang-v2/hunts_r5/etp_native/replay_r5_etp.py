"""100% Bit-Exact Pure-Integer CPU Reference Replay & Witness Verifier (`hunts_r5/etp_native`).

Mirrors `hunts_r5/etp_native/r5_etp_native.hip` (`r2_init_state` and `r2_step_batch`)
bit-for-bit in pure integer arithmetic across ALL 3 Round-5 Slot-2 tracks:
  * `kind_id = 1` (60% GPU): ETP Sharp `n = 8..16` Magma Hunter + Deep Universal
    Magma Theorem Engine (256-law ETP corpus, 29 tree shapes, `order2..7` on-device
    screening banks, 24-model `n = 8..16` archive, 20 structured `n = 8..16` lanes
    [affine mod-n, GF(8), GF(9), GF(16), Frobenius, dihedral D_m, quadratic, central
    groupoid / 2-block], and 12 general `n = 8..12` stochastic tabu/SA lanes!).
  * `kind_id = 2` (25% GPU): Open `bool7` Multiplicative Complexity Frontier (`s <= 18`
    gates, seeded from 16 Campaign 4B dual-CCX winners, 3 Wave32 FWHT128/AC probes!).
  * `kind_id = 3` (15% GPU): 4 Ultra-Hard Cryptographic / ISA BV Targets (`0: popcount8`
    W=32/in=8, `1: bitrev8` W=8/in=8, `2: sbox4_present_bit1` W=8/in=4,
    `3: aes_xtime8` W=8/in=8) over 14-bit ops (`s <= 14`, 7 SWAR input wires).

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

import verify_v3  # noqa: E402
from build_const_r5_etp import (  # noqa: E402
    BOOL_OP_IS_NL,
    BV_CONST_WIRE_VALS,
    BV_N_INPUT_WIRES,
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
    MASK16,
    MASK32,
    MASK64,
    MAX_BOOL7_GATES,
    MAX_BV_INSTS,
    N_BOOL7_SEEDS,
    N_BV_TARGETS,
    N_TREE_SHAPES,
    ast_to_term,
    canon_eq,
    check_magma_eq16,
    clmul_lo_w,
    eq_num_vars,
    eq_total_ops,
    eval_bool7_circuit,
    eval_bv14_expr,
    eval_bv_target_exact,
    eval_term_m3,
    eval_term_m4,
    eval_term_tbl16,
    format_bv14_expr,
    format_eq,
    fwht_and_ac128,
    is_magma_nondegenerate16,
    is_var_specialization,
    mirror_eq,
    mobius_anf128,
    pack_bool_gate,
    pack_bv14_expr,
    pack_bv_inst,
    parse_r5_etp_const,
    prune_and_canon_bv14_expr,
    prune_bool7_circuit,
    sm64_mix,
    sm64_next,
    term_to_ast,
    unpack_bool_gate,
    unpack_bv14_expr,
    unpack_bv_inst,
)

# Frozen R2_ABI_V1 constants (hunts_r2/native/r2_abi.h)
R2_ABI_MAGIC: int = 0x3156494241325200
R2_QUEUE_FILE_MAGIC: int = 0x3156513252424200
R5_HUNT_ID_ETP: int = 3
R5_KIND_EQ_THEORY: int = 1
R5_KIND_BOOL7_PARETO: int = 2
R5_KIND_BV_SUPEROPT: int = 3
R2_PAYLOAD_U64_COUNT: int = 24
R5_ARENA_INIT_MAGIC_HI: int = 0x5235455400000000
MAX_EMIT_PER_BATCH: int = 14
WARP_SLOT_BYTES: int = 4096

DEFAULT_HSACO_PATH: Path = Path(r"E:\math-big-bang-v2\hunts_r5\hsaco\r5_etp_native.hsaco")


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
# Bit-Exact Mirror Helpers Matching `r5_etp_native.hip`
# ---------------------------------------------------------------------------

def _mod_u32_small(x: int, m: int) -> int:
    if m <= 1:
        return 0
    return (x & 0xFFFF) % m


def _mod_u32_tiny(x: int, m: int) -> int:
    return (x & 0xFFF) % m


def _wgid_to_kind(wgid: int) -> int:
    m20 = _mod_u32_small(wgid, 20)
    if m20 < 12:
        return R5_KIND_EQ_THEORY
    if m20 < 17:
        return R5_KIND_BOOL7_PARETO
    return R5_KIND_BV_SUPEROPT


def _claim_bucket_slot(
    arena: bytearray,
    cfg: Dict[str, Any],
    emitted_recs: List[Dict[str, Any]],
    bucket: int,
) -> bool:
    max_out = int(cfg["max_out_records"])
    if max_out <= 0:
        return False
    cap = max_out if max_out < MAX_EMIT_PER_BATCH else MAX_EMIT_PER_BATCH
    if len(emitted_recs) >= cap:
        return False
    bcap = (0x23522 >> (bucket << 2)) & 0xF
    seq_tag = (((int(cfg["batch_seq"]) & 0xFFFF) + 1) << 15) & MASK32
    shift = bucket + bucket + bucket
    qcur = struct.unpack_from("<I", arena, 4088)[0]
    base_q = qcur if ((qcur & 0xFFFF8000) == seq_tag) else seq_tag
    if ((base_q >> shift) & 7) >= bcap:
        return False
    desired = (base_q + (1 << shift)) & MASK32
    struct.pack_into("<I", arena, 4088, desired)
    return True


def _read_slot_hdr(arena: bytearray, base: int) -> List[int]:
    return list(struct.unpack_from("<8Q", arena, base))


def _write_slot_hdr(arena: bytearray, base: int, hdr: Sequence[int]) -> None:
    struct.pack_into("<8Q", arena, base, *(int(x) & MASK64 for x in hdr))


def _check_and_mark_seen(arena: bytearray, base: int, hdr: List[int], sig: int) -> bool:
    sigs = struct.unpack_from("<64Q", arena, base + 64)
    if sig in sigs:
        return False
    idx = hdr[6] & 63
    struct.pack_into("<Q", arena, base + 64 + idx * 8, sig & MASK64)
    hdr[6] = (hdr[6] + 1) & MASK64
    return True


# --- Track 1 Mirror (ETP Sharp `n = 8..16` Magma Hunter) ---

def _archive_default_order(idx: int) -> int:
    if idx < 4:
        return 8
    if idx < 8:
        return 9
    if idx < 11:
        return 10
    if idx < 14:
        return 11
    if idx < 17:
        return 12
    if idx < 19:
        return 13
    if idx < 21:
        return 14
    if idx < 22:
        return 15
    return 16


def _order_archive_range(n: int) -> Tuple[int, int]:
    if n == 8:
        return 0, 4
    if n == 9:
        return 4, 4
    if n == 10:
        return 8, 3
    if n == 11:
        return 11, 3
    if n == 12:
        return 14, 3
    if n == 13:
        return 17, 2
    if n == 14:
        return 19, 2
    if n == 15:
        return 21, 1
    return 22, 2


def _gen_term_by_ops_cpu(rng: int, cb: Dict[str, Any], ops: int, n_vars: int) -> Tuple[int, int]:
    off = cb["shape_off"][ops]
    cnt = cb["shape_cnt"][ops]
    rng, r1 = sm64_next(rng)
    idx = off + _mod_u32_small(r1 & 0xFF, cnt)
    sh = cb["tree_shapes"][idx]
    length = (sh >> 22) & 15
    out = sh & 0x1FC00000
    vm = 0
    rng, rv = sm64_next(rng)
    for i in range(length):
        tok = (sh >> (i << 1)) & 3
        if tok == 3:
            out |= 3 << (i << 1)
        else:
            v = _mod_u32_small(rv & 15, n_vars)
            rv >>= 4
            out |= v << (i << 1)
            vm |= 1 << v
    return rng, (out | (vm << 29)) & MASK32


def _gen_random_eq_cpu(rng: int, cb: Dict[str, Any]) -> Tuple[int, int]:
    rng, r = sm64_next(rng)
    sel = r & 15
    if sel < 4:
        ol, orr = 0, 4
    elif sel < 7:
        ol, orr = 1, 3
    elif sel < 9:
        ol, orr = 2, 2
    elif sel < 11:
        ol, orr = 0, 3
    elif sel < 13:
        ol, orr = 0, 5
    elif sel < 14:
        ol, orr = 1, 4
    elif sel < 15:
        ol, orr = 2, 3
    else:
        ol, orr = 1, 2
    nv = 3 if ((r >> 8) & 3) == 0 else 2
    rng, lhs = _gen_term_by_ops_cpu(rng, cb, ol, nv)
    rng, rhs = _gen_term_by_ops_cpu(rng, cb, orr, nv)
    return rng, canon_eq(lhs, rhs)


def _eval_term_m2_cpu(term: int, m4: int, x: int, y: int, z: int) -> int:
    length = (term >> 22) & 15
    stk = 0
    for i in range(length):
        tok = (term >> (i << 1)) & 3
        if tok < 3:
            v = x if tok == 0 else (y if tok == 1 else z)
            stk = ((stk << 1) | v) & MASK32
        else:
            b = stk & 1
            a = (stk >> 1) & 1
            c = (m4 >> ((a << 1) | b)) & 1
            stk = (((stk >> 1) & ~1) | c) & MASK32
    return stk & 1


def _magma2_sat_eq_cpu(m4: int, eq: int) -> bool:
    lhs = eq & MASK32
    rhs = (eq >> 32) & MASK32
    nv = eq_num_vars(eq)
    ny = 2 if nv >= 2 else 1
    nz = 2 if nv >= 3 else 1
    for x in range(2):
        for y in range(ny):
            for z in range(nz):
                if _eval_term_m2_cpu(lhs, m4, x, y, z) != _eval_term_m2_cpu(rhs, m4, x, y, z):
                    return False
    return True


def _sep_exists_order2_cpu(l1: int, l2: int) -> bool:
    for m4 in range(16):
        if _magma2_sat_eq_cpu(m4, l1) and not _magma2_sat_eq_cpu(m4, l2):
            return True
    return False


def _magma3_sat_eq_cpu(m18: int, eq: int) -> bool:
    lhs = eq & MASK32
    rhs = (eq >> 32) & MASK32
    nv = eq_num_vars(eq)
    ny = 3 if nv >= 2 else 1
    nz = 3 if nv >= 3 else 1
    for x in range(3):
        for y in range(ny):
            for z in range(nz):
                if eval_term_m3(lhs, m18, x, y, z) != eval_term_m3(rhs, m18, x, y, z):
                    return False
    return True


def _sep_exists_order3_cpu(l1: int, l2: int, cb: Dict[str, Any]) -> bool:
    for m18 in cb["order3_bank"]:
        if _magma3_sat_eq_cpu(m18, l1) and not _magma3_sat_eq_cpu(m18, l2):
            return True
    return False


def _magma4_sat_eq_cpu(m32: int, eq: int) -> bool:
    lhs = eq & MASK32
    rhs = (eq >> 32) & MASK32
    nv = eq_num_vars(eq)
    ny = 4 if nv >= 2 else 1
    nz = 4 if nv >= 3 else 1
    for x in range(4):
        for y in range(ny):
            for z in range(nz):
                if eval_term_m4(lhs, m32, x, y, z) != eval_term_m4(rhs, m32, x, y, z):
                    return False
    return True


def _sep_exists_order4_cpu(l1: int, l2: int, cb: Dict[str, Any]) -> bool:
    for m32 in cb["order4_bank"]:
        if _magma4_sat_eq_cpu(m32, l1) and not _magma4_sat_eq_cpu(m32, l2):
            return True
    return False


def _eval_term_tbl8_cpu(term: int, tbl: Sequence[int], x: int, y: int, z: int) -> int:
    length = (term >> 22) & 15
    stk = 0
    for i in range(length):
        tok = (term >> (i << 1)) & 3
        if tok < 3:
            v = x if tok == 0 else (y if tok == 1 else z)
            stk = ((stk << 4) | v) & MASK32
        else:
            b = stk & 15
            a = (stk >> 4) & 15
            c = (tbl[a] >> (b << 2)) & 15
            stk = (((stk >> 4) & ~15) | c) & MASK32
    return stk & 15


def _magma8_sat_eq_cpu(tbl: Sequence[int], n: int, eq: int) -> bool:
    lhs = eq & MASK32
    rhs = (eq >> 32) & MASK32
    nv = eq_num_vars(eq)
    ny = n if nv >= 2 else 1
    nz = n if nv >= 3 else 1
    for x in range(n):
        for y in range(ny):
            for z in range(nz):
                if _eval_term_tbl8_cpu(lhs, tbl, x, y, z) != _eval_term_tbl8_cpu(rhs, tbl, x, y, z):
                    return False
    return True


def _sep_exists_bank567_cpu(l1: int, l2: int, bank: Sequence[Sequence[int]], n: int) -> bool:
    for tbl in bank:
        if _magma8_sat_eq_cpu(tbl, n, l1) and not _magma8_sat_eq_cpu(tbl, n, l2):
            return True
    return False


def _count_eq_viol_fast64_cpu(tbl: Sequence[int], n: int, eq: int, cap: int, s_off: int) -> int:
    lhs = eq & MASK32
    rhs = (eq >> 32) & MASK32
    nv = eq_num_vars(eq)
    err = 0
    for k in range(64):
        t = k + s_off
        x = _mod_u32_tiny(t * 7 + 1, n)
        y = _mod_u32_tiny(t * 11 + (k >> 3) * 5, n) if nv >= 2 else 0
        z = _mod_u32_tiny(t * 13 + (k >> 2) * 3, n) if nv >= 3 else 0
        if eval_term_tbl16(lhs, tbl, x, y, z) != eval_term_tbl16(rhs, tbl, x, y, z):
            err += 1
            if err >= cap:
                return err
    return err


def _gf9_frob_cpu(x: int) -> int:
    a1 = 2 if x >= 6 else (1 if x >= 3 else 0)
    a0 = x - a1 * 3
    na1 = 0 if a1 == 0 else (3 - a1)
    return na1 * 3 + a0


def _affine_magma_op_cpu(
    fam: int, n: int, p0: int, p1: int, p2: int, a: int, b: int, cb: Dict[str, Any]
) -> int:
    if fam == 1:
        return _mod_u32_tiny(p0 * a + p1 * b + p2, n)
    if fam == 2:
        return cb["gf8_mul"][p0 & 7][a & 7] ^ cb["gf8_mul"][p1 & 7][b & 7] ^ (p2 & 7)
    if fam == 3:
        ta = cb["gf9_mul"][p0][a]
        tb = cb["gf9_mul"][p1][b]
        return cb["gf9_add"][cb["gf9_add"][ta][tb]][p2]
    return cb["gf16_mul"][p0 & 15][a & 15] ^ cb["gf16_mul"][p1 & 15][b & 15] ^ (p2 & 15)


def _nonaffine_magma_op_cpu(
    fam: int, n: int, ppack: int, a: int, b: int, cb: Dict[str, Any]
) -> int:
    p0 = ppack & 0xFF
    p1 = (ppack >> 8) & 0xFF
    p2 = (ppack >> 16) & 0xFF
    p3 = (ppack >> 24) & 0xFF
    if fam <= 5:
        afam = fam
        if fam == 5:
            afam = 2 if n == 8 else (3 if n == 9 else 4)
            if (p3 & 1) != 0:
                if n == 8:
                    a = cb["gf8_mul"][a & 7][a & 7]
                elif n == 9:
                    a = _gf9_frob_cpu(a)
                else:
                    a = cb["gf16_mul"][a & 15][a & 15]
            if (p3 & 2) != 0:
                if n == 8:
                    b = cb["gf8_mul"][b & 7][b & 7]
                elif n == 9:
                    b = _gf9_frob_cpu(b)
                else:
                    b = cb["gf16_mul"][b & 15][b & 15]
        return _affine_magma_op_cpu(afam, n, p0, p1, p2, a, b, cb)
    if fam == 6:
        m = n >> 1
        ar = (a - m) if a >= m else a
        as_ = 1 if a >= m else 0
        br = (b - m) if b >= m else b
        bs = 1 if b >= m else 0
        xr = _mod_u32_tiny(p0 * ar + p1, m)
        xs = as_ ^ (p3 & 1)
        yr = _mod_u32_tiny(p2 * br + ((p3 >> 4) & 7), m)
        ys = bs ^ ((p3 >> 1) & 1)
        os_ = xs ^ ys
        if xs == 0:
            orr = (xr + yr - m) if (xr + yr >= m) else (xr + yr)
        else:
            orr = (xr - yr) if (xr >= yr) else (xr + m - yr)
        return orr + (m if os_ != 0 else 0)
    if (p3 & 1) == 0:
        d = 1 + ((p3 >> 1) & 7)
        return _mod_u32_tiny(p0 * a + p1 * b + p2 + d * a * b, n)
    if n == 9:
        a1 = 2 if a >= 6 else (1 if a >= 3 else 0)
        a0 = a - a1 * 3
        b1 = 2 if b >= 6 else (1 if b >= 3 else 0)
        c1 = _mod_u32_tiny(a0 + p0, 3)
        c0 = _mod_u32_tiny(b1 + p1, 3)
        return c1 * 3 + c0
    if n == 16:
        c1 = ((a & 3) + p0) & 3
        c0 = (((b >> 2) & 3) + p1) & 3
        return (c1 << 2) | c0
    return _mod_u32_tiny(a + (p0 if (b & 1) != 0 else p1) + p2, n)


def _eval_term_struct_cpu(
    term: int, fam: int, n: int, ppack: int, x: int, y: int, z: int, cb: Dict[str, Any]
) -> int:
    length = (term >> 22) & 15
    stk = 0
    for i in range(length):
        tok = (term >> (i << 1)) & 3
        if tok < 3:
            v = x if tok == 0 else (y if tok == 1 else z)
            stk = ((stk << 4) | (v & 15)) & MASK32
        else:
            b = stk & 15
            a = (stk >> 4) & 15
            c = _nonaffine_magma_op_cpu(fam, n, ppack, a, b, cb)
            stk = (((stk >> 4) & ~15) | (c & 15)) & MASK32
    return stk & 15


def _affine4_sep_exact_cpu(fam: int, n: int, ppack: int, l1: int, l2: int, cb: Dict[str, Any]) -> bool:
    l1_l, l1_r = l1 & MASK32, (l1 >> 32) & MASK32
    pts1 = eq_num_vars(l1) + 1
    for k in range(pts1):
        x = 1 if k == 1 else 0
        y = 1 if k == 2 else 0
        z = 1 if k == 3 else 0
        if _eval_term_struct_cpu(l1_l, fam, n, ppack, x, y, z, cb) != _eval_term_struct_cpu(l1_r, fam, n, ppack, x, y, z, cb):
            return False
    l2_l, l2_r = l2 & MASK32, (l2 >> 32) & MASK32
    pts2 = eq_num_vars(l2) + 1
    for k in range(pts2):
        x = 1 if k == 1 else 0
        y = 1 if k == 2 else 0
        z = 1 if k == 3 else 0
        if _eval_term_struct_cpu(l2_l, fam, n, ppack, x, y, z, cb) != _eval_term_struct_cpu(l2_r, fam, n, ppack, x, y, z, cb):
            return True
    return False


def _struct_sep_check_cpu(fam: int, n: int, ppack: int, l1: int, l2: int, cb: Dict[str, Any]) -> bool:
    for ph in range(3):
        eq = l2 if ph == 1 else l1
        lhs, rhs = eq & MASK32, (eq >> 32) & MASK32
        nv = eq_num_vars(eq)
        nx = 32 if ph == 0 else n
        ny = 1 if ph == 0 else (n if nv >= 2 else 1)
        nz = 1 if ph == 0 else (n if nv >= 3 else 1)
        any_fail = False
        for ix in range(nx):
            if any_fail:
                break
            for iy in range(ny):
                if any_fail:
                    break
                for iz in range(nz):
                    x = _mod_u32_tiny(ix * 5 + 1, n) if ph == 0 else ix
                    y = (_mod_u32_tiny(ix * 7 + (ix >> 2), n) if nv >= 2 else 0) if ph == 0 else iy
                    z = (_mod_u32_tiny(ix * 11 + (ix >> 1), n) if nv >= 3 else 0) if ph == 0 else iz
                    if _eval_term_struct_cpu(lhs, fam, n, ppack, x, y, z, cb) != _eval_term_struct_cpu(rhs, fam, n, ppack, x, y, z, cb):
                        any_fail = True
                        break
        if ph == 1:
            if not any_fail:
                return False
        else:
            if any_fail:
                return False
    return True


def _materialize_struct_tbl16_cpu(fam: int, n: int, ppack: int, cb: Dict[str, Any]) -> List[int]:
    dst = [0] * 16
    for a in range(n):
        row = 0
        for b in range(n):
            v = _nonaffine_magma_op_cpu(fam, n, ppack, a, b, cb) & 15
            row |= v << (b << 2)
        dst[a] = row & MASK64
    return dst


def _gen_init_magma16_cpu(n: int, mode: int, rng: int, cb: Dict[str, Any]) -> Tuple[int, List[int]]:
    m = mode & 3
    if m == 0:
        rng, r = sm64_next(rng)
        fam = 1
        if n == 8 and ((r >> 32) & 1) != 0:
            fam = 2
        elif n == 9 and ((r >> 32) & 1) != 0:
            fam = 3
        elif n == 16 and ((r >> 32) & 1) != 0:
            fam = 4
        p0 = 1 + _mod_u32_small(r & 0xFF, n - 1)
        p1 = 1 + _mod_u32_small((r >> 8) & 0xFF, n - 1)
        p2 = _mod_u32_small((r >> 16) & 0xFF, n)
        dst = _materialize_struct_tbl16_cpu(fam, n, p0 | (p1 << 8) | (p2 << 16), cb)
    elif m == 1:
        rng, r = sm64_next(rng)
        fam = 6 if ((n & 1) == 0 and ((r >> 40) & 1) != 0) else 7
        p0 = 1 + _mod_u32_small(r & 0xFF, n - 1)
        p1 = 1 + _mod_u32_small((r >> 8) & 0xFF, n - 1)
        p2 = _mod_u32_small((r >> 16) & 0xFF, n)
        p3 = (r >> 24) & 0x7F
        dst = _materialize_struct_tbl16_cpu(fam, n, p0 | (p1 << 8) | (p2 << 16) | (p3 << 24), cb)
    elif m == 2:
        dst = [0] * 16
        rng, rid = sm64_next(rng)
        idemp = rid & 1
        for a in range(n):
            for b in range(a, n):
                if a == b and idemp != 0:
                    v = a
                else:
                    rng, rv = sm64_next(rng)
                    v = _mod_u32_small(rv & 0xFF, n)
                dst[a] = (dst[a] | (v << (b << 2))) & MASK64
                if b != a:
                    dst[b] = (dst[b] | (v << (a << 2))) & MASK64
    else:
        dst = [0] * 16
        for a in range(n):
            row = 0
            for b in range(n):
                rng, rv = sm64_next(rng)
                v = _mod_u32_small(rv & 0xFF, n)
                row |= v << (b << 2)
            dst[a] = row & MASK64
    if not is_magma_nondegenerate16(dst, n):
        v0 = dst[0] & 15
        nv0 = _mod_u32_tiny(v0 + 1, n)
        dst[0] = ((dst[0] & ~15) | nv0) & MASK64
        v1 = (dst[0] >> 4) & 15
        nv1 = _mod_u32_tiny(v1 + 2, n)
        dst[0] = ((dst[0] & ~(15 << 4)) | (nv1 << 4)) & MASK64
    return rng, dst


def _init_track1_warp_cpu(arena: bytearray, base: int, cb: Dict[str, Any], seed_u64: int, warp_gid: int) -> None:
    wrng = sm64_mix(seed_u64 ^ ((warp_gid * 0x9E3779B97F4A7C15) & MASK64) ^ 0x5235455450310001)
    hdr = [wrng, R5_ARENA_INIT_MAGIC_HI | R5_KIND_EQ_THEORY, 0, 0, 0, 0, 0, 0]
    _write_slot_hdr(arena, base, hdr)
    arena[base + 64 : base + WARP_SLOT_BYTES] = b"\x00" * (WARP_SLOT_BYTES - 64)

    for lane in range(32):
        lrng = sm64_mix(wrng ^ (((lane + 1) * 0xBF58476D1CE4E5B9) & MASK64))
        if lane < 24:
            n = _archive_default_order(lane)
            arena[base + 3648 + lane] = n
            lrng, tbl = _gen_init_magma16_cpu(n, lane & 3, lrng, cb)
            struct.pack_into("<16Q", arena, base + 576 + lane * 128, *tbl)
        if lane < 24:
            eq = cb["etp_law_pool"][(warp_gid * 13 + lane * 3) & 255]
        else:
            lrng, eq = _gen_random_eq_cpu(lrng, cb)
            if (eq & MASK32) == (eq >> 32):
                lrng, eq = _gen_random_eq_cpu(lrng, cb)
        struct.pack_into("<Q", arena, base + 3744 + lane * 8, eq & MASK64)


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

    arch_tbls = [list(struct.unpack_from("<16Q", arena, base + 576 + i * 128)) for i in range(24)]
    arch_ord = list(arena[base + 3648 : base + 3680])
    arch_cur = list(struct.unpack_from("<16I", arena, base + 3680))
    eq_pool = list(struct.unpack_from("<32Q", arena, base + 3744))

    for it in range(int(cfg["inner_iters"])):
        rng, r0 = sm64_next(rng)
        m1 = r0 & 7
        m2 = (r0 >> 3) & 7
        if m1 < 4:
            l1 = cb["etp_law_pool"][(r0 >> 8) & 255]
        elif m1 < 6:
            l1 = eq_pool[(r0 >> 8) & 31]
        else:
            rng, l1 = _gen_random_eq_cpu(rng, cb)
        if m2 < 5:
            l2 = cb["etp_law_pool"][(r0 >> 16) & 255]
        elif m2 < 7:
            l2 = eq_pool[(r0 >> 16) & 31]
        else:
            rng, l2 = _gen_random_eq_cpu(rng, cb)

        evals += 1
        l1_l, l1_r = l1 & MASK32, (l1 >> 32) & MASK32
        l2_l, l2_r = l2 & MASK32, (l2 >> 32) & MASK32
        if l1 == 0 or l2 == 0 or l1 == l2 or l1_l == l1_r or l2_l == l2_r or eq_total_ops(l1) < 2:
            continue
        if l1 == mirror_eq(l2, cb["tree_shapes"], cb["mirror_idx"]) or is_var_specialization(l1, l2):
            continue
        has_3var = (eq_num_vars(l1) == 3) or (eq_num_vars(l2) == 3)

        # Phase 0: orders 2..7 screening gate FIRST
        evals += 16
        if _sep_exists_order2_cpu(l1, l2):
            continue
        evals += 128
        if _sep_exists_order3_cpu(l1, l2, cb):
            continue
        evals += 128
        if _sep_exists_order4_cpu(l1, l2, cb):
            continue
        killed567 = False
        for ord_k, bname in ((5, "order5_bank"), (6, "order6_bank"), (7, "order7_bank")):
            evals += 64
            if _sep_exists_bank567_cpu(l1, l2, cb[bname], ord_k):
                killed567 = True
                break
        if killed567:
            continue

        # Phase 1: 24-model n=8..16 archive sweep (capped at n <= 10 for 3-var laws!)
        tot_sat1_nd = 0
        tot_fail2 = 0
        win_nd_key = 0xFFFFFFFFFFFFFFFF
        win_arch_key = 0xFFFFFFFFFFFFFFFF
        arch_fxyz = 0
        for lane in range(24):
            n = arch_ord[lane]
            if has_3var and n > 10:
                continue
            tbl = arch_tbls[lane]
            s1, _f1 = check_magma_eq16(l1, tbl, n)
            s2, (fx2, fy2, fz2) = check_magma_eq16(l2, tbl, n)
            if not s2:
                tot_fail2 += 1
            if s1:
                if is_magma_nondegenerate16(tbl, n):
                    tot_sat1_nd += 1
                    nk = (lane << 32) | lane
                    if nk < win_nd_key:
                        win_nd_key = nk
                if not s2:
                    ak = (n << 40) | (lane << 8) | lane
                    if ak < win_arch_key:
                        win_arch_key = ak
                        arch_fxyz = fx2 | (fy2 << 8) | (fz2 << 16)
        evals += 24

        if tot_sat1_nd >= 1:
            eq_pool[hdr[4] & 31] = l1
            hdr[4] = (hdr[4] + 1) & MASK64
        if tot_fail2 == 0:
            continue

        nd_idx = (win_nd_key >> 32) if win_nd_key != 0xFFFFFFFFFFFFFFFF else 0xFF
        arch_n = (win_arch_key >> 40) if win_arch_key != 0xFFFFFFFFFFFFFFFF else 99
        b_idx = ((win_arch_key >> 8) & 0xFF) if win_arch_key != 0xFFFFFFFFFFFFFFFF else 0xFF

        # Phase 2: 32-lane hybrid generator
        atk_seed = rng
        win_key = 0xFFFFFFFFFFFFFFFF
        win_lane = 0
        win_sep_pack = 0
        win_cand_tbl: Optional[List[int]] = None

        for lane in range(32):
            lrng = sm64_mix(
                atk_seed
                ^ (((it + 1) * 0x517CC1B727220A95) & MASK64)
                ^ ((lane * 0x94D049BB133111EB) & MASK64)
            )
            sep_pack = 0
            cand_tbl_loc: Optional[List[int]] = None
            if lane < 20:
                if lane < 16 and lane != 10 and lane != 13:
                    fam = 1 if lane < 8 else (2 if lane < 10 else (3 if lane < 13 else 4))
                    if lane < 7:
                        n = 8 + lane
                    elif lane == 7:
                        n = 15 if (it & 1) == 0 else 16
                    elif lane < 10:
                        n = 8
                    elif lane < 13:
                        n = 9
                    else:
                        n = 16
                    if (not has_3var) or (n <= 10):
                        for _tr in range(16):
                            lrng, r = sm64_next(lrng)
                            a = 1 + _mod_u32_tiny(r & 0xFF, n - 1)
                            b = 1 + _mod_u32_tiny((r >> 8) & 0xFF, n - 1)
                            c = _mod_u32_tiny((r >> 16) & 0xFF, n)
                            ppack = a | (b << 8) | (c << 16)
                            if _affine4_sep_exact_cpu(fam, n, ppack, l1, l2, cb):
                                sep_pack = ppack | (fam << 32) | (n << 40) | (1 << 48)
                                break
                else:
                    n_tries = 1 if has_3var else (3 if lane == 16 else 4)
                    for _tr in range(n_tries):
                        lrng, r = sm64_next(lrng)
                        if lane in (10, 13, 16):
                            fam = 5
                            n = 8 if lane == 10 else (9 if lane == 13 else 16)
                            p0 = 1 + _mod_u32_tiny(r & 0xFF, n - 1)
                            p1 = 1 + _mod_u32_tiny((r >> 8) & 0xFF, n - 1)
                            p2 = _mod_u32_tiny((r >> 16) & 0xFF, n)
                            p3 = 1 + _mod_u32_tiny((r >> 24) & 0xFF, 3)
                        elif lane == 17:
                            fam = 6
                            m = 4 + _mod_u32_tiny(r & 0xFF, 5)
                            n = m << 1
                            p0 = 1 + _mod_u32_tiny((r >> 8) & 0xFF, m - 1)
                            p1 = _mod_u32_tiny((r >> 16) & 0xFF, m)
                            p2 = 1 + _mod_u32_tiny((r >> 24) & 0xFF, m - 1)
                            p3 = (r >> 32) & 0x7F
                        else:
                            fam = 7
                            sub = 1 if lane == 18 else 0
                            if sub == 1 and (r & 3) < 2:
                                n = 9 if (r & 1) == 0 else 16
                            else:
                                n = 8 + _mod_u32_tiny((r >> 4) & 0xFF, 9)
                            p0 = 1 + _mod_u32_tiny((r >> 12) & 0xFF, n - 1)
                            p1 = 1 + _mod_u32_tiny((r >> 20) & 0xFF, n - 1)
                            p2 = _mod_u32_tiny((r >> 28) & 0xFF, n)
                            p3 = sub | (((r >> 36) & 7) << 1)
                        ppack = p0 | (p1 << 8) | (p2 << 16) | (p3 << 24)
                        if (not has_3var) or (n <= 10):
                            if _struct_sep_check_cpu(fam, n, ppack, l1, l2, cb):
                                sep_pack = ppack | (fam << 32) | (n << 40) | (1 << 48)
                                break
            else:
                sl = lane - 20
                n_atk = 8 if sl < 3 else (9 if sl < 6 else (10 if sl < 8 else (11 if sl < 10 else 12)))
                if (not has_3var) or (n_atk <= 10):
                    abase, acnt = _order_archive_range(n_atk)
                    lrng, rsel = sm64_next(lrng)
                    ct = [0] * 16
                    if (rsel & 1) == 0:
                        lrng, rsrc = sm64_next(lrng)
                        src_i = abase + _mod_u32_tiny(rsrc & 0xFF, acnt)
                        for a in range(n_atk):
                            ct[a] = arch_tbls[src_i][a]
                        for _p in range(2):
                            lrng, rp = sm64_next(lrng)
                            pa = _mod_u32_tiny(rp & 0xFF, n_atk)
                            pb = _mod_u32_tiny((rp >> 8) & 0xFF, n_atk)
                            pv = _mod_u32_tiny((rp >> 16) & 0xFF, n_atk)
                            ct[pa] = ((ct[pa] & ~(15 << (pb << 2))) | (pv << (pb << 2))) & MASK64
                    else:
                        lrng, rmd = sm64_next(lrng)
                        mode = rmd & 3
                        if mode == 0:
                            lrng, r = sm64_next(lrng)
                            c0 = 1 + _mod_u32_tiny(r & 0xFF, n_atk - 1)
                            c1 = 1 + _mod_u32_tiny((r >> 8) & 0xFF, n_atk - 1)
                            c2 = _mod_u32_tiny((r >> 16) & 0xFF, n_atk)
                            for a in range(n_atk):
                                row = 0
                                for b in range(n_atk):
                                    v = _mod_u32_tiny(c0 * a + c1 * b + c2, n_atk)
                                    row |= v << (b << 2)
                                ct[a] = row & MASK64
                        else:
                            for a in range(n_atk):
                                row = 0
                                for b in range(n_atk):
                                    if mode == 1 and a == b:
                                        v = a
                                    else:
                                        lrng, rv = sm64_next(lrng)
                                        v = _mod_u32_tiny(rv & 0xFF, n_atk)
                                    row |= v << (b << 2)
                                ct[a] = row & MASK64

                    lrng, rso = sm64_next(lrng)
                    s_off = rso & 63
                    cur_err = _count_eq_viol_fast64_cpu(ct, n_atk, l1, 48, s_off)
                    if cur_err == 0:
                        s1_ok, _ = check_magma_eq16(l1, ct, n_atk)
                        s2_ok, _ = check_magma_eq16(l2, ct, n_atk)
                        if s1_ok and not s2_ok:
                            sep_pack = (8 << 32) | (n_atk << 40) | (1 << 48)
                    n_hc = 12 if n_atk <= 9 else 8
                    tabu_ring = MASK64
                    for hs in range(n_hc):
                        if (sep_pack >> 48) != 0:
                            break
                        lrng, rh = sm64_next(lrng)
                        pa = _mod_u32_tiny(rh & 0xFF, n_atk)
                        pb = _mod_u32_tiny((rh >> 8) & 0xFF, n_atk)
                        cell_id = (pa << 4) | pb
                        if (tabu_ring & 0xFFFF) == cell_id or ((tabu_ring >> 16) & 0xFFFF) == cell_id:
                            pa = _mod_u32_tiny(pa + 1, n_atk)
                            cell_id = (pa << 4) | pb
                        old_row = ct[pa]
                        old_v = (old_row >> (pb << 2)) & 15
                        dv = 1 + _mod_u32_tiny((rh >> 16) & 0xFF, n_atk - 1)
                        nv = _mod_u32_tiny(old_v + dv, n_atk)
                        ct[pa] = ((old_row & ~(15 << (pb << 2))) | (nv << (pb << 2))) & MASK64
                        sa_tol = 1 if (hs < (n_hc >> 1) and ((rh >> 32) & 7) == 0) else 0
                        ne = _count_eq_viol_fast64_cpu(ct, n_atk, l1, cur_err + sa_tol + 1, s_off)
                        if ne <= cur_err + sa_tol:
                            cur_err = ne
                            tabu_ring = ((tabu_ring << 16) | cell_id) & MASK64
                            if cur_err == 0:
                                s1_ok, _ = check_magma_eq16(l1, ct, n_atk)
                                s2_ok, _ = check_magma_eq16(l2, ct, n_atk)
                                if s1_ok and not s2_ok:
                                    sep_pack = (8 << 32) | (n_atk << 40) | (1 << 48)
                        else:
                            ct[pa] = old_row
                    cand_tbl_loc = ct

            if (sep_pack >> 48) & 1:
                sep_n = (sep_pack >> 40) & 0xFF
                sk = (sep_n << 32) | lane
                if sk < win_key or (sk == win_key and lane < win_lane):
                    win_key = sk
                    win_lane = lane
                    win_sep_pack = sep_pack
                    win_cand_tbl = cand_tbl_loc

        evals += 256

        win_verified = 0
        win_fam = 0
        win_fxyz = 0
        win_tbl = [0] * 16
        if win_key != 0xFFFFFFFFFFFFFFFF:
            sep_n = (win_sep_pack >> 40) & 0xFF
            fam = (win_sep_pack >> 32) & 0xFF
            if win_lane < 20:
                win_tbl = _materialize_struct_tbl16_cpu(fam, sep_n, win_sep_pack & MASK32, cb)
            else:
                assert win_cand_tbl is not None
                win_tbl = [win_cand_tbl[a] if a < sep_n else 0 for a in range(16)]
            if is_magma_nondegenerate16(win_tbl, sep_n):
                s1_ok, _ = check_magma_eq16(l1, win_tbl, sep_n)
                s2_ok, (fx2, fy2, fz2) = check_magma_eq16(l2, win_tbl, sep_n)
                if s1_ok and not s2_ok:
                    win_verified = 1
                    win_fam = fam & 15
                    win_fxyz = fx2 | (fy2 << 8) | (fz2 << 16)

        phase2_n = (win_key >> 32) if (win_key != 0xFFFFFFFFFFFFFFFF and win_verified != 0) else 99
        if 8 <= phase2_n <= 16:
            abase, acnt = _order_archive_range(phase2_n)
            ci = phase2_n - 8
            dst_i = abase + _mod_u32_small(arch_cur[ci], acnt)
            arch_cur[ci] = (arch_cur[ci] + 1) & MASK32
            arch_ord[dst_i] = phase2_n
            arch_tbls[dst_i] = list(win_tbl)
            eq_pool[hdr[4] & 31] = l1
            hdr[4] = (hdr[4] + 1) & MASK64
            hdr[5] = (hdr[5] + 1) & MASK64

        best_sep_n = phase2_n if phase2_n <= arch_n else arch_n
        if 8 <= best_sep_n <= 16:
            use_phase2 = phase2_n <= arch_n
            emit_fxyz = win_fxyz if use_phase2 else arch_fxyz
            emit_fam = win_fam if use_phase2 else 0
            hits += 1
            sig_lo = sm64_mix(0x5345503542000000 ^ l1 ^ sm64_mix(l2))
            sig_hi = sm64_mix(((l1 + 0x9E3779B97F4A7C15) & MASK64) ^ ((l2 * 0xBF58476D1CE4E5B9) & MASK64) ^ best_sep_n)
            sc = (best_sep_n * 300 + eq_total_ops(l1) + eq_total_ops(l2)) << 16
            if sc > max_sc:
                max_sc = sc
            if emitted_here == 0 and _check_and_mark_seen(arena, base, hdr, sig_lo):
                beyond_4op = (eq_total_ops(l1) >= 5) or (eq_total_ops(l2) >= 5)
                tier1b = 2 if (best_sep_n >= 9 or beyond_4op) else 0
                if _claim_bucket_slot(arena, cfg, emitted_recs, tier1b):
                    bt = win_tbl if use_phase2 else arch_tbls[b_idx]
                    pl = [0] * 24
                    pl[0] = 2
                    pl[1] = l1
                    pl[2] = l2
                    pl[3] = best_sep_n | (128 << 8) | (tot_sat1_nd << 24) | (tot_fail2 << 40) | (5 << 56)
                    for k in range(16):
                        pl[4 + k] = bt[k] & MASK64
                    pl[20] = emit_fxyz
                    pl[21] = emit_fam
                    emitted_recs.append({
                        "seed_u64": int(cfg["seed_u64"]) & MASK64,
                        "batch_seq": int(cfg["batch_seq"]) & MASK64,
                        "work_id": (warp_gid << 20) | it,
                        "hunt_id": R5_HUNT_ID_ETP,
                        "kind_id": R5_KIND_EQ_THEORY,
                        "score_q16": sc,
                        "secondary_metric": (2 << 32) | (best_sep_n << 16) | tot_sat1_nd,
                        "sig_lo": sig_lo,
                        "sig_hi": sig_hi,
                        "payload_u64": pl,
                    })
                    emitted_here = 1
                    hdr[3] = (hdr[3] + 1) & MASK64
        elif tot_sat1_nd >= 3 and tot_fail2 >= 4 and nd_idx != 0xFF:
            wn = arch_ord[nd_idx]
            hits += 1
            sig_lo = sm64_mix(0x434F4E4A35410000 ^ l1 ^ sm64_mix(l2))
            sig_hi = sm64_mix(((l1 * 0x94D049BB133111EB) & MASK64) ^ ((l2 + 0x517CC1B727220A95) & MASK64))
            sc = ((eq_total_ops(l1) + eq_total_ops(l2)) << 16) + (tot_sat1_nd << 8) + 256
            if sc > max_sc:
                max_sc = sc
            beyond_4op_1a = (eq_total_ops(l1) >= 5) or (eq_total_ops(l2) >= 5)
            allow_1a = beyond_4op_1a or (((warp_gid + int(cfg["batch_seq"])) & 3) == 0)
            if allow_1a and emitted_here == 0 and _check_and_mark_seen(arena, base, hdr, sig_lo):
                if _claim_bucket_slot(arena, cfg, emitted_recs, 1):
                    nt = arch_tbls[nd_idx]
                    pl = [0] * 24
                    pl[0] = 1
                    pl[1] = l1
                    pl[2] = l2
                    pl[3] = wn | (128 << 8) | (tot_sat1_nd << 24) | (tot_fail2 << 40) | (5 << 56)
                    for k in range(16):
                        pl[4 + k] = nt[k] & MASK64
                    emitted_recs.append({
                        "seed_u64": int(cfg["seed_u64"]) & MASK64,
                        "batch_seq": int(cfg["batch_seq"]) & MASK64,
                        "work_id": (warp_gid << 20) | it,
                        "hunt_id": R5_HUNT_ID_ETP,
                        "kind_id": R5_KIND_EQ_THEORY,
                        "score_q16": sc,
                        "secondary_metric": (1 << 32) | (wn << 16) | tot_sat1_nd,
                        "sig_lo": sig_lo,
                        "sig_hi": sig_hi,
                        "payload_u64": pl,
                    })
                    emitted_here = 1
                    hdr[3] = (hdr[3] + 1) & MASK64

    for i in range(24):
        struct.pack_into("<16Q", arena, base + 576 + i * 128, *arch_tbls[i])
    arena[base + 3648 : base + 3680] = bytes(arch_ord)
    struct.pack_into("<16I", arena, base + 3680, *arch_cur)
    struct.pack_into("<32Q", arena, base + 3744, *eq_pool)

    hdr[0] = rng & MASK64
    hdr[2] = (hdr[2] + int(cfg["inner_iters"])) & MASK64
    hdr[7] = max_sc & MASK64
    _write_slot_hdr(arena, base, hdr)

    xlo = sm64_mix(hdr[0] ^ hdr[4] ^ eq_pool[0])
    xhi = sm64_mix(max_sc ^ hdr[5] ^ warp_gid)
    return evals, hits, xlo, xhi, max_sc, emitted_here


# --- Track 2 Mirror (Open `bool7` MC Frontier, `s <= 18` Gates) ---

def _get_b7_gate(g: Sequence[int], idx: int) -> int:
    return (g[idx >> 2] >> ((idx & 3) << 4)) & 0xFFFF


def _set_b7_gate(g: List[int], idx: int, val: int) -> None:
    sh = (idx & 3) << 4
    w = idx >> 2
    g[w] = ((g[w] & ~(0xFFFF << sh)) | ((val & 0xFFFF) << sh)) & MASK64


def _make_b_gate_cpu(op: int, u: int, v: int) -> int:
    if u > v:
        u, v = v, u
    return pack_bool_gate(op, u, v)


def _pick_low_mc_op_cpu(raw: int) -> int:
    k = raw & 7
    if k < 2:
        return 1
    if k < 4:
        return 4
    if k == 4:
        return 0
    if k == 5:
        return 2
    if k == 6:
        return 3
    return 0


def _gen_random_bool7_cpu(rng: int, min_g: int, span_g: int) -> Tuple[int, List[int], int]:
    g = [0, 0, 0, 0, 0]
    rng, rn = sm64_next(rng)
    ng = min_g + _mod_u32_small(rn & 0xFF, span_g)
    if ng > MAX_BOOL7_GATES:
        ng = MAX_BOOL7_GATES
    for i in range(ng):
        rng, r = sm64_next(rng)
        nw = 7 + i
        op = _pick_low_mc_op_cpu(r & 7)
        u = _mod_u32_small((r >> 8) & 0xFF, nw)
        v = _mod_u32_small((r >> 16) & 0xFF, nw - 1)
        if v >= u:
            v += 1
        _set_b7_gate(g, i, _make_b_gate_cpu(op, u, v))
    return rng, g, ng


def _permute_bool7_vars_cpu(g: List[int], ng: int, warp_gid: int) -> None:
    if warp_gid == 0:
        return
    a = 1 + _mod_u32_small(warp_gid & 0xFFFF, 6)
    b = _mod_u32_small((warp_gid >> 3) & 0xFFFF, 7)
    for i in range(ng):
        pk = _get_b7_gate(g, i)
        op = (pk >> 13) & 7
        u = (pk >> 5) & 31
        v = pk & 31
        if u < 7:
            u = _mod_u32_tiny(a * u + b, 7)
        if v < 7:
            v = _mod_u32_tiny(a * v + b, 7)
        _set_b7_gate(g, i, _make_b_gate_cpu(op, u, v))


def _pack_b_meta(ng: int, mc: int, deg: int, nl: int, bal: int) -> int:
    return (
        ((ng & 0xFF) << 56)
        | ((nl & 0xFF) << 48)
        | ((deg & 0xFF) << 40)
        | ((mc & 0x7F) << 33)
        | ((bal & 1) << 32)
    )


def _eval_b7_packed_cpu(g: Sequence[int], ng: int) -> Tuple[int, int]:
    gates = [_get_b7_gate(g, i) for i in range(ng)]
    return eval_bool7_circuit(gates)


def _init_track2_b7_warp_cpu(arena: bytearray, base: int, cb: Dict[str, Any], seed_u64: int, warp_gid: int) -> None:
    wrng = sm64_mix(seed_u64 ^ ((warp_gid * 0x9E3779B97F4A7C15) & MASK64) ^ 0x5235455450323707)
    hdr = [wrng, R5_ARENA_INIT_MAGIC_HI | R5_KIND_BOOL7_PARETO | (7 << 16), 0, 0, 0, 0, 0, 0]
    _write_slot_hdr(arena, base, hdr)
    arena[base + 64 : base + WARP_SLOT_BYTES] = b"\x00" * (WARP_SLOT_BYTES - 64)
    struct.pack_into("<340H", arena, base + 576, *([0xFFFF] * 340))

    for lane in range(32):
        lrng = sm64_mix(wrng ^ (((lane + 1) * 0xBF58476D1CE4E5B9) & MASK64))
        for p in range(2):
            idx = lane + p * 32
            if idx >= 40:
                continue
            init_nl = 0
            if idx < N_BOOL7_SEEDS:
                g = list(cb["bool7_seed_gates"][idx])
                ng = int(cb["bool7_seed_len"][idx])
                _permute_bool7_vars_cpu(g, ng, warp_gid)
                init_nl = 52
            else:
                lrng, g, ng = _gen_random_bool7_cpu(lrng, 7, 8)
            tt_lo, tt_hi = _eval_b7_packed_cpu(g, ng)
            _, _, deg = mobius_anf128(tt_lo, tt_hi)
            wt = tt_lo.bit_count() + tt_hi.bit_count()
            bal = 1 if wt == 64 else 0
            rmc = sum(1 for i in range(ng) if ((_get_b7_gate(g, i) >> 13) & 7) in (0, 2, 3))
            meta = (_pack_b_meta(ng, rmc, deg, init_nl, bal) | wt) & MASK64
            struct.pack_into("<5Q", arena, base + 1264 + idx * 40, *g)
            struct.pack_into("<Q", arena, base + 2864 + idx * 8, meta)
            struct.pack_into("<2Q", arena, base + 3184 + idx * 16, tt_lo & MASK64, tt_hi & MASK64)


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
    pop_gates = [list(struct.unpack_from("<5Q", arena, base + 1264 + i * 40)) for i in range(40)]
    pop_meta = list(struct.unpack_from("<40Q", arena, base + 2864))
    pop_tt = [list(struct.unpack_from("<2Q", arena, base + 3184 + i * 16)) for i in range(40)]

    for it in range(int(cfg["inner_iters"])):
        rng, step_seed = sm64_next(rng)
        lane_g: List[List[int]] = []
        lane_ng: List[int] = []
        lane_tt: List[Tuple[int, int]] = []
        wk0 = wk1 = wk2 = 0xFFFFFFFFFFFFFFFF
        wl0 = wl1 = wl2 = 0

        for lane in range(32):
            lrng = sm64_mix(step_seed ^ (((lane + 1) * 0x517CC1B727220A95) & MASK64))
            lrng, rp = sm64_next(lrng)
            p_idx = _mod_u32_small(rp & 0xFF, 40)
            g = list(pop_gates[p_idx])
            ng = (pop_meta[p_idx] >> 56) & 0xFF
            if ng < 5 or ng > MAX_BOOL7_GATES:
                lrng, g, ng = _gen_random_bool7_cpu(lrng, 7, 8)
            else:
                mm = lane & 7
                if mm == 7:
                    lrng, g, ng = _gen_random_bool7_cpu(lrng, 7, 8)
                elif mm == 5 and ng > 5:
                    ng -= 1
                    _set_b7_gate(g, ng, 0)
                elif mm == 3 and ng < MAX_BOOL7_GATES:
                    lrng, r = sm64_next(lrng)
                    nw = 7 + ng
                    op = 1 if (r & 1) == 0 else 4
                    u = nw - 1
                    if ((r >> 1) & 1) == 0:
                        v = _mod_u32_tiny((r >> 8) & 0xFF, 7)
                    else:
                        v = _mod_u32_small((r >> 8) & 0xFF, nw - 1)
                    _set_b7_gate(g, ng, _make_b_gate_cpu(op, u, v))
                    ng += 1
                elif mm == 6 and ng < MAX_BOOL7_GATES:
                    lrng, r = sm64_next(lrng)
                    nw = 7 + ng
                    op = _pick_low_mc_op_cpu(r & 7)
                    u = nw - 1
                    v = _mod_u32_small((r >> 8) & 0xFF, nw - 1)
                    _set_b7_gate(g, ng, _make_b_gate_cpu(op, u, v))
                    ng += 1
                elif mm == 4:
                    lrng, rgi = sm64_next(lrng)
                    gi = _mod_u32_small(rgi & 0xFF, ng)
                    pk = _get_b7_gate(g, gi)
                    u = (pk >> 5) & 31
                    v = pk & 31
                    lrng, rop = sm64_next(lrng)
                    nop = 1 if (rop & 1) == 0 else 4
                    _set_b7_gate(g, gi, _make_b_gate_cpu(nop, u, v))
                else:
                    nmut = 2 if mm == 2 else 1
                    for _m in range(nmut):
                        lrng, r = sm64_next(lrng)
                        gi = _mod_u32_small(r & 0xFF, ng)
                        nw = 7 + gi
                        op = _pick_low_mc_op_cpu((r >> 8) & 7)
                        u = _mod_u32_small((r >> 16) & 0xFF, nw)
                        v = _mod_u32_small((r >> 24) & 0xFF, nw - 1)
                        if v >= u:
                            v += 1
                        _set_b7_gate(g, gi, _make_b_gate_cpu(op, u, v))

            tt_lo, tt_hi = _eval_b7_packed_cpu(g, ng)
            raw_mc = sum(1 for gi_i in range(ng) if ((_get_b7_gate(g, gi_i) >> 13) & 7) in (0, 2, 3))
            al, ah, deg = mobius_anf128(tt_lo, tt_hi)
            wt = tt_lo.bit_count() + tt_hi.bit_count()
            d_bal = wt - 64 if wt >= 64 else 64 - wt
            d_near = d_bal - 8 if d_bal >= 8 else 8 - d_bal
            anf_pop = al.bit_count() + ah.bit_count()

            sc_bal = ((7 - deg) * 24 if deg >= 4 else 260) + d_bal * 14 + raw_mc * 6 + ng + (40 if anf_pop < 12 else 0)
            sc_mc = ((7 - deg) * 14 if deg >= 4 else 260) + d_near * 8 + raw_mc * 14 + ng + (40 if anf_pop < 10 else 0)
            sc_hi = ((7 - deg) * 40 if deg >= 5 else 300) + d_bal * 8 + raw_mc * 8 + ng

            lrng, rk0 = sm64_next(lrng)
            lrng, rk1 = sm64_next(lrng)
            lrng, rk2 = sm64_next(lrng)
            k0 = (sc_bal << 32) | (rk0 & MASK32)
            k1 = (sc_mc << 32) | (rk1 & MASK32)
            k2 = (sc_hi << 32) | (rk2 & MASK32)
            if k0 < wk0 or (k0 == wk0 and lane < wl0):
                wk0, wl0 = k0, lane
            if k1 < wk1 or (k1 == wk1 and lane < wl1):
                wk1, wl1 = k1, lane
            if k2 < wk2 or (k2 == wk2 and lane < wl2):
                wk2, wl2 = k2, lane

            lane_g.append(g)
            lane_ng.append(ng)
            lane_tt.append((tt_lo, tt_hi))

        evals += 32

        for pr, wl in enumerate((wl0, wl1, wl2)):
            if pr == 1 and wl1 == wl0:
                continue
            if pr == 2 and (wl2 == wl0 or wl2 == wl1):
                continue
            w_lo, w_hi = lane_tt[wl]
            w_max, nl, ac_max, p_wt, p_bal = fwht_and_ac128(w_lo, w_hi)
            evals += 1

            raw_gates = [_get_b7_gate(lane_g[wl], i) for i in range(lane_ng[wl])]
            pruned, ps, pmc = prune_bool7_circuit(raw_gates)
            pg = [0, 0, 0, 0, 0]
            for i, pk in enumerate(pruned):
                _set_b7_gate(pg, i, pk)
            pal, pah, p_deg = mobius_anf128(w_lo, w_hi)

            if 1 <= ps <= MAX_BOOL7_GATES and 3 <= p_deg <= 7:
                rng, rta = sm64_next(rng)
                t_a = _mod_u32_small(rta & 0xFF, 40)
                old_m = pop_meta[t_a]
                old_nl = (old_m >> 48) & 0xFF
                old_deg = (old_m >> 40) & 0xFF
                old_mc = (old_m >> 33) & 0x7F
                old_bal = (old_m >> 32) & 1
                old_s = (old_m >> 56) & 0xFF
                new_fit = (nl * 24 + p_deg * 18 + p_bal * 32) - (pmc * 14 + ps * 2 + (ac_max >> 3))
                old_fit = (old_nl * 24 + old_deg * 18 + old_bal * 32) - (old_mc * 14 + old_s * 2)
                if new_fit >= old_fit or old_nl == 0:
                    pop_gates[t_a] = list(pg)
                    pop_meta[t_a] = (_pack_b_meta(ps, pmc, p_deg, nl, p_bal) | p_wt) & MASK64
                    pop_tt[t_a] = [w_lo, w_hi]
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
                            (nl >= 54 and p_deg >= 4)
                            or (p_bal == 1 and p_deg >= 5 and nl >= 50)
                            or (p_deg >= 6 and nl >= 50)
                            or (nl >= 52 and pmc <= 4 and p_deg >= 4)
                        )
                        if elite:
                            hits += 1
                            sig_lo = sm64_mix(0x424F4F4C37350000 ^ w_lo ^ sm64_mix(w_hi) ^ (ps << 8) ^ (pmc << 16))
                            sig_hi = sm64_mix(pal ^ sm64_mix(pah) ^ (nl << 24) ^ (p_deg << 32) ^ (ac_max << 40))
                            sc = ((nl * 120 + p_deg * 36 + p_bal * 80) - (pmc * 28 + ps * 6)) * 65536 - (ac_max * 128)
                            if sc > 0 and sc > max_sc:
                                max_sc = sc
                            if emitted_here == 0 and _check_and_mark_seen(arena, base, hdr, sig_lo):
                                if _claim_bucket_slot(arena, cfg, emitted_recs, 3):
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
                                        | (5 << 24)
                                    )
                                    pl[4] = pg[0]
                                    pl[5] = pg[1]
                                    pl[6] = pg[2]
                                    pl[7] = pg[3]
                                    pl[8] = w_hi
                                    pl[9] = pah
                                    pl[10] = pg[4] & 0xFFFFFFFF
                                    emitted_recs.append({
                                        "seed_u64": int(cfg["seed_u64"]) & MASK64,
                                        "batch_seq": int(cfg["batch_seq"]) & MASK64,
                                        "work_id": (warp_gid << 20) | (it << 2) | pr,
                                        "hunt_id": R5_HUNT_ID_ETP,
                                        "kind_id": R5_KIND_BOOL7_PARETO,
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
    for i in range(40):
        struct.pack_into("<5Q", arena, base + 1264 + i * 40, *pop_gates[i])
    struct.pack_into("<40Q", arena, base + 2864, *pop_meta)
    for i in range(40):
        struct.pack_into("<2Q", arena, base + 3184 + i * 16, pop_tt[i][0], pop_tt[i][1])

    hdr[0] = rng & MASK64
    hdr[2] = (hdr[2] + int(cfg["inner_iters"])) & MASK64
    hdr[7] = max_sc & MASK64
    _write_slot_hdr(arena, base, hdr)

    xlo = sm64_mix(hdr[0] ^ hdr[4] ^ pop_tt[0][0] ^ pop_tt[0][1])
    xhi = sm64_mix(max_sc ^ hdr[5] ^ warp_gid)
    return evals, hits, xlo, xhi, max_sc, emitted_here


# --- Track 3 Mirror (4 Hard Crypto/ISA BV Targets, `s <= 14`, 14-Bit) ---

def _get_bv14_inst_cpu(w: Sequence[int], idx: int) -> int:
    return (w[idx >> 2] >> ((idx & 3) * 14)) & 0x3FFF


def _set_bv14_inst_cpu(w: List[int], idx: int, c14: int) -> None:
    sh = (idx & 3) * 14
    wi = idx >> 2
    w[wi] = ((w[wi] & ~(0x3FFF << sh)) | ((c14 & 0x3FFF) << sh)) & MASK64


def _bv_is_unary_or_shift(op: int) -> bool:
    return op in (BV_OP_NOT, BV_OP_SHL, BV_OP_SHR)


def _pick_bv14_wire_cpu(raw: int, idx: int, width: int) -> int:
    if width <= 8:
        k = _mod_u32_small(raw, 6 + idx)
        return k if k < 6 else (k + 1)
    return _mod_u32_small(raw, BV_N_INPUT_WIRES + idx)


def _gen_bv14_inst_cpu(rng: int, idx: int, width: int) -> Tuple[int, int]:
    rng, r = sm64_next(rng)
    op = _mod_u32_small(r & 0xFF, 10)
    if idx > 0 and ((r >> 8) & 3) == 0:
        u = BV_N_INPUT_WIRES + idx - 1
    else:
        u = _pick_bv14_wire_cpu((r >> 12) & 0xFF, idx, width)
    if op == BV_OP_NOT:
        v = 0
    elif op in (BV_OP_SHL, BV_OP_SHR):
        if width <= 8:
            v = _mod_u32_tiny((r >> 24) & 0xFF, 7)
        else:
            if ((r >> 23) & 1) == 0:
                sw = _mod_u32_tiny((r >> 24) & 0xFF, 7)
                v = (0, 1, 3, 7, 15, 23, 27)[sw]
            else:
                v = _mod_u32_small((r >> 24) & 0xFF, 31)
    else:
        v = _pick_bv14_wire_cpu((r >> 24) & 0xFF, idx, width)
        if op in (BV_OP_SUB, BV_OP_XOR, BV_OP_AND, BV_OP_OR) and v == u:
            v = 2 if u == 0 else 0
    return rng, pack_bv_inst(op, u, v)


def _gen_random_bv14_cpu(rng: int, min_l: int, max_l: int, tgt_id: int, width: int) -> Tuple[int, List[int], int]:
    w = [0, 0, 0, 0]
    span = (max_l - min_l + 1) if max_l >= min_l else 1
    rng, rn = sm64_next(rng)
    n = min_l + _mod_u32_small(rn & 0xFF, span)
    if n > MAX_BV_INSTS:
        n = MAX_BV_INSTS
    for i in range(n):
        rng, inst = _gen_bv14_inst_cpu(rng, i, width)
        _set_bv14_inst_cpu(w, i, inst)
    w[0] |= (n & 0xFF) << 56
    w[1] |= (tgt_id & 0xFF) << 56
    return rng, w, n


def _eval_bv14_wires_cpu(w: Sequence[int], length: int, vx: int, width: int, out_mask: int) -> List[int]:
    in_vals = [vx & out_mask] + [c & out_mask for c in BV_CONST_WIRE_VALS]
    wires: List[int] = [0] * length
    for i in range(length):
        c14 = _get_bv14_inst_cpu(w, i)
        op, u, v = unpack_bv_inst(c14)
        a = in_vals[u] if u < BV_N_INPUT_WIRES else wires[u - BV_N_INPUT_WIRES]
        b = 0 if _bv_is_unary_or_shift(op) else (in_vals[v] if v < BV_N_INPUT_WIRES else wires[v - BV_N_INPUT_WIRES])
        if op == BV_OP_ADD:
            res = (a + b) & out_mask
        elif op == BV_OP_SUB:
            res = (a - b) & out_mask
        elif op == BV_OP_MUL:
            res = (a * b) & out_mask
        elif op == BV_OP_XOR:
            res = (a ^ b) & out_mask
        elif op == BV_OP_AND:
            res = (a & b) & out_mask
        elif op == BV_OP_OR:
            res = (a | b) & out_mask
        elif op == BV_OP_NOT:
            res = (~a) & out_mask
        elif op == BV_OP_SHL:
            sh = (v & 31) + 1
            res = ((a << sh) & out_mask) if sh < width else 0
        elif op == BV_OP_SHR:
            sh = (v & 31) + 1
            res = (a >> sh) if sh < width else 0
        else:
            res = clmul_lo_w(a, b, width) & out_mask
        wires[i] = res
    return wires


def _eval_bv14_fit16_cpu(w: Sequence[int], length: int, tgt_id: int, cb: Dict[str, Any]) -> Tuple[int, int, int]:
    width, out_mask, in_mask, _nv = cb["bv_target_meta"][tgt_id]
    exact_mask = (1 << length) - 1
    err_last = 0
    exact_last = 0
    for t in range(16):
        vx = cb["bv_vecs"][t][0] & in_mask & out_mask
        tgt = cb["bv_target_out"][tgt_id][t] & out_mask
        wires = _eval_bv14_wires_cpu(w, length, vx, width, out_mask)
        val = wires[length - 1] if length > 0 else 0
        diff = (val ^ tgt) & out_mask
        if diff == 0:
            exact_last += 1
        else:
            err_last += diff.bit_count()
        if exact_mask != 0:
            for i in range(length):
                if ((exact_mask >> i) & 1) and wires[i] != tgt:
                    exact_mask &= ~(1 << i)
    if exact_mask != 0:
        tz = (exact_mask & -exact_mask).bit_length() - 1
        return 0, 16, tz + 1
    return err_last, exact_last, length


def _verify_bv14_64_cpu(w: Sequence[int], length: int, tgt_id: int, cb: Dict[str, Any]) -> Tuple[bool, int]:
    width, out_mask, in_mask, _nv = cb["bv_target_meta"][tgt_id]
    h = (0x5235425654475435 ^ (tgt_id << 48)) & MASK64
    for t in range(64):
        vx = cb["bv_vecs"][t][0] & in_mask & out_mask
        tgt = cb["bv_target_out"][tgt_id][t] & out_mask
        wires = _eval_bv14_wires_cpu(w, length, vx, width, out_mask)
        val = wires[length - 1] if length > 0 else 0
        if val != tgt:
            return False, 0
        h = sm64_mix(h ^ val ^ (t << 56))
    return True, h


def _init_track3_warp_cpu(arena: bytearray, base: int, cb: Dict[str, Any], seed_u64: int, warp_gid: int) -> None:
    wrng = sm64_mix(seed_u64 ^ ((warp_gid * 0x9E3779B97F4A7C15) & MASK64) ^ 0x5235455450330005)
    tgt_id = warp_gid & 3
    width = int(cb["bv_target_meta"][tgt_id][0])
    init_max = 10 if tgt_id <= 1 else 7

    hdr = [wrng, R5_ARENA_INIT_MAGIC_HI | R5_KIND_BV_SUPEROPT, 0, 0, 0, 0, 0, 0]
    _write_slot_hdr(arena, base, hdr)
    arena[base + 64 : base + WARP_SLOT_BYTES] = b"\x00" * (WARP_SLOT_BYTES - 64)
    struct.pack_into("<4I", arena, base + 3648, 0xFFFFFFFF, 0xFFFFFFFF, tgt_id, 0)

    for lane in range(32):
        lrng = sm64_mix(wrng ^ (((lane + 1) * 0xBF58476D1CE4E5B9) & MASK64))
        for p in range(3):
            idx = lane + p * 32
            lrng, rw, n = _gen_random_bv14_cpu(lrng, 2, init_max, tgt_id, width)
            err16, ex16, plen = _eval_bv14_fit16_cpu(rw, n, tgt_id, cb)
            fkey = err16 * 32 + (16 - ex16) * 8 + plen
            w0 = (rw[0] & 0x00FFFFFFFFFFFFFF) | ((plen & 0xFF) << 56)
            w3 = (rw[3] & 0x0FFFFFFF) | ((fkey & MASK32) << 32)
            struct.pack_into("<4Q", arena, base + 576 + idx * 32, w0, rw[1], rw[2], w3)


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
    tgt_id = warp_gid & 3
    width, _out_mask, in_mask, _nv = cb["bv_target_meta"][tgt_id]
    in_width = 4 if in_mask == 0x0F else 8
    fresh_max = 11 if tgt_id <= 1 else 8

    evals = 0
    hits = 0
    emitted_here = 0
    max_sc = hdr[7]

    pop = [list(struct.unpack_from("<4Q", arena, base + 576 + i * 32)) for i in range(96)]
    best_exact_s, best_err_bits, _tid_s, _pad_u32 = struct.unpack_from("<4I", arena, base + 3648)
    best_w = list(struct.unpack_from("<4Q", arena, base + 3664))

    for it in range(int(cfg["inner_iters"])):
        rng, step_seed = sm64_next(rng)
        lane_state: List[Tuple[List[int], int, int, int]] = []
        win_fit_key = 0xFFFFFFFFFFFFFFFF
        win_fit_lane = 0
        win_ex_key = 0xFFFFFFFFFFFFFFFF
        win_ex_lane = 0
        v64_sum = 0

        for lane in range(32):
            lrng = sm64_mix(step_seed ^ (((lane + 1) * 0x94D049BB133111EB) & MASK64))
            if lane < 6:
                lrng, rw, rlen = _gen_random_bv14_cpu(lrng, 2, fresh_max, tgt_id, width)
            else:
                pool_base = 48 if ((lane & 1) != 0 and lane < 22) else 0
                lrng, r0 = sm64_next(lrng)
                best_pi = pool_base + _mod_u32_small(r0 & 0xFF, 48)
                best_pf = (pop[best_pi][3] >> 32) & MASK32
                for _tc in range(2):
                    lrng, rt = sm64_next(lrng)
                    pi = pool_base + _mod_u32_small(rt & 0xFF, 48)
                    pf = (pop[pi][3] >> 32) & MASK32
                    if pf < best_pf:
                        best_pf, best_pi = pf, pi
                rw = [
                    pop[best_pi][0],
                    pop[best_pi][1],
                    pop[best_pi][2] & 0x00FFFFFFFFFFFFFF,
                    pop[best_pi][3] & 0x0FFFFFFF,
                ]
                rlen = (rw[0] >> 56) & 0xFF
                if rlen < 2 or rlen > MAX_BV_INSTS:
                    lrng, rw, rlen = _gen_random_bv14_cpu(lrng, 2, fresh_max, tgt_id, width)
                elif lane < 22:
                    nmut = 1 if lane < 16 else 2
                    for _m in range(nmut):
                        lrng, rgi = sm64_next(lrng)
                        gi = _mod_u32_small(rgi & 0xFF, rlen)
                        lrng, ni = _gen_bv14_inst_cpu(lrng, gi, width)
                        _set_bv14_inst_cpu(rw, gi, ni)
                elif lane < 27:
                    lrng, ra = sm64_next(lrng)
                    add_k = 1 + (ra & 1)
                    if rlen + add_k > MAX_BV_INSTS:
                        add_k = MAX_BV_INSTS - rlen
                    if add_k == 0:
                        lrng, rgi = sm64_next(lrng)
                        gi = _mod_u32_small(rgi & 0xFF, rlen)
                        lrng, ni = _gen_bv14_inst_cpu(lrng, gi, width)
                        _set_bv14_inst_cpu(rw, gi, ni)
                    else:
                        for a in range(add_k):
                            idx = rlen + a
                            lrng, inst = _gen_bv14_inst_cpu(lrng, idx, width)
                            lrng, rc = sm64_next(lrng)
                            if (rc & 1) == 0:
                                op, _u, v = unpack_bv_inst(inst)
                                u_prev = BV_N_INPUT_WIRES + idx - 1
                                if op in (BV_OP_SUB, BV_OP_XOR, BV_OP_AND, BV_OP_OR) and v == u_prev:
                                    v = 0
                                inst = pack_bv_inst(op, u_prev, v)
                            _set_bv14_inst_cpu(rw, idx, inst)
                        rlen += add_k
                else:
                    if rlen > 2:
                        lrng, rd = sm64_next(lrng)
                        drop_i = _mod_u32_small(rd & 0xFF, rlen)
                        drop_inst = _get_bv14_inst_cpu(rw, drop_i)
                        repl_w = (drop_inst >> 5) & 31
                        drop_w = BV_N_INPUT_WIRES + drop_i
                        sw = [0, 0, 0, 0]
                        out_i = 0
                        for i in range(rlen):
                            if i == drop_i:
                                continue
                            op, u, v = unpack_bv_inst(_get_bv14_inst_cpu(rw, i))
                            if u == drop_w:
                                u = repl_w
                            elif u > drop_w:
                                u -= 1
                            if not _bv_is_unary_or_shift(op):
                                if v == drop_w:
                                    v = repl_w
                                elif v > drop_w:
                                    v -= 1
                            _set_bv14_inst_cpu(sw, out_i, pack_bv_inst(op, u, v))
                            out_i += 1
                        rw = sw
                        rlen = out_i
                        lrng, rm = sm64_next(lrng)
                        if (rm & 1) == 0:
                            lrng, rgi = sm64_next(lrng)
                            gi = _mod_u32_small(rgi & 0xFF, rlen)
                            lrng, ni = _gen_bv14_inst_cpu(lrng, gi, width)
                            _set_bv14_inst_cpu(rw, gi, ni)
                    else:
                        lrng, rw, rlen = _gen_random_bv14_cpu(lrng, 2, 6, tgt_id, width)
                rw[0] = (rw[0] & 0x00FFFFFFFFFFFFFF) | ((rlen & 0xFF) << 56)
                rw[1] = (rw[1] & 0x00FFFFFFFFFFFFFF) | ((tgt_id & 0xFF) << 56)

            err16, ex16, plen = _eval_bv14_fit16_cpu(rw, rlen, tgt_id, cb)
            rw[0] = (rw[0] & 0x00FFFFFFFFFFFFFF) | ((plen & 0xFF) << 56)
            rw[2] &= 0x00FFFFFFFFFFFFFF
            rw[3] &= 0x0FFFFFFF
            rlen = plen
            exact64_ok = 0
            dig64 = 0
            if err16 == 0:
                raw_insts = [_get_bv14_inst_cpu(rw, i) for i in range(plen)]
                pruned_insts, _hc, _vm = prune_and_canon_bv14_expr(raw_insts)
                if 1 <= len(pruned_insts) <= MAX_BV_INSTS:
                    pw0, pw1, pw2, pw3 = pack_bv14_expr(pruned_insts, tgt_id)
                    rw = [pw0, pw1, pw2, pw3]
                    rlen = len(pruned_insts)
                    v64_sum += 64
                    ok64, dig64 = _verify_bv14_64_cpu(rw, rlen, tgt_id, cb)
                    if ok64:
                        exact64_ok = 1

            fkey = err16 * 32 + (16 - ex16) * 8 + rlen
            lane_state.append((rw, dig64, fkey, err16))
            fk64 = (fkey << 32) | lane
            if fk64 < win_fit_key or (fk64 == win_fit_key and lane < win_fit_lane):
                win_fit_key, win_fit_lane = fk64, lane
            if exact64_ok:
                ek64 = (rlen << 32) | lane
                if ek64 < win_ex_key or (ek64 == win_ex_key and lane < win_ex_lane):
                    win_ex_key, win_ex_lane = ek64, lane

        evals += 512 + v64_sum

        div_lane = (it * 7 + 3) & 31
        f_rw, _f_dig, fkey_win, ferr = lane_state[win_fit_lane]
        d_rw, _d_dig, dfkey, _derr = lane_state[div_lane]

        rng, rr1 = sm64_next(rng)
        rng, rr2 = sm64_next(rng)
        r1 = _mod_u32_small(rr1 & 0xFF, 48)
        r2 = _mod_u32_small(rr2 & 0xFF, 48)
        f1 = (pop[r1][3] >> 32) & MASK32
        f2 = (pop[r2][3] >> 32) & MASK32
        rep, rep_f = (r1, f1) if f1 >= f2 else (r2, f2)
        if fkey_win <= rep_f:
            pop[rep] = [f_rw[0], f_rw[1], f_rw[2], (f_rw[3] & 0x0FFFFFFF) | ((fkey_win & MASK32) << 32)]
            hdr[4] = (hdr[4] + 1) & MASK64
        if ferr < best_err_bits:
            best_err_bits = ferr

        rng, rds = sm64_next(rng)
        dslot = 48 + _mod_u32_small(rds & 0xFF, 48)
        pop[dslot] = [d_rw[0], d_rw[1], d_rw[2], (d_rw[3] & 0x0FFFFFFF) | ((dfkey & MASK32) << 32)]

        if win_ex_key != 0xFFFFFFFFFFFFFFFF:
            ex_rw, ex_dig, _ex_fk, _ex_err = lane_state[win_ex_lane]
            win_s = win_ex_key >> 32
            win_carry = (ex_rw[2] >> 56) & 1
            win_vm = (ex_rw[2] >> 57) & 3
            hits += 1
            hdr[5] = (hdr[5] + 1) & MASK64
            es = hdr[5] & 3
            pop[es] = [ex_rw[0], ex_rw[1], ex_rw[2], (ex_rw[3] & 0x0FFFFFFF) | ((win_s & MASK32) << 32)]

            sc = ((24 - win_s) * 1000 + width * 10) << 16
            if sc > max_sc:
                max_sc = sc
            if win_s < best_exact_s:
                best_exact_s = win_s
                best_w = [ex_rw[0], ex_rw[1], ex_rw[2], ex_rw[3] & 0x0FFFFFFF]
                sig_lo = sm64_mix(0x4256544754353500 ^ (tgt_id << 40) ^ (win_s << 32) ^ ex_rw[0] ^ sm64_mix(ex_rw[1]))
                sig_hi = sm64_mix(ex_dig ^ ex_rw[2] ^ (ex_rw[3] & 0x0FFFFFFF) ^ (tgt_id << 24))
                if emitted_here == 0 and _check_and_mark_seen(arena, base, hdr, sig_lo):
                    if _claim_bucket_slot(arena, cfg, emitted_recs, 4):
                        pl = [0] * 24
                        pl[0] = tgt_id | (win_s << 8) | (width << 16) | (in_width << 24) | (win_carry << 32) | (win_vm << 40) | (5 << 56)
                        pl[1] = ex_rw[0]
                        pl[2] = ex_rw[1]
                        pl[3] = ex_rw[2]
                        pl[4] = ex_rw[3] & 0x0FFFFFFF
                        pl[5] = ex_dig
                        emitted_recs.append({
                            "seed_u64": int(cfg["seed_u64"]) & MASK64,
                            "batch_seq": int(cfg["batch_seq"]) & MASK64,
                            "work_id": (warp_gid << 20) | it,
                            "hunt_id": R5_HUNT_ID_ETP,
                            "kind_id": R5_KIND_BV_SUPEROPT,
                            "score_q16": sc,
                            "secondary_metric": (tgt_id << 32) | (win_s << 16) | (width << 8) | win_carry,
                            "sig_lo": sig_lo,
                            "sig_hi": sig_hi,
                            "payload_u64": pl,
                        })
                        emitted_here = 1
                        hdr[3] = (hdr[3] + 1) & MASK64

    for i in range(96):
        struct.pack_into("<4Q", arena, base + 576 + i * 32, *pop[i])
    struct.pack_into("<4I", arena, base + 3648, best_exact_s & MASK32, best_err_bits & MASK32, tgt_id & MASK32, 0)
    struct.pack_into("<4Q", arena, base + 3664, *best_w)

    hdr[0] = rng & MASK64
    hdr[2] = (hdr[2] + int(cfg["inner_iters"])) & MASK64
    hdr[7] = max_sc & MASK64
    _write_slot_hdr(arena, base, hdr)

    xlo = sm64_mix(hdr[0] ^ hdr[4] ^ pop[0][0])
    xhi = sm64_mix(max_sc ^ hdr[5] ^ warp_gid ^ (best_exact_s & MASK32))
    return evals, hits, xlo, xhi, max_sc, emitted_here


# ---------------------------------------------------------------------------
# Full Grid CPU Replay (`r2_init_state` & `r2_step_batch`)
# ---------------------------------------------------------------------------

def cpu_r2_init_state(
    const_data: Dict[str, Any],
    cfg: Dict[str, Any],
) -> Tuple[bytearray, Dict[str, int]]:
    grid_blocks = int(cfg["grid_blocks"])
    block_threads = int(cfg["block_threads"])
    n_warps = block_threads >> 5
    total_warps = grid_blocks * n_warps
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
        kind = _wgid_to_kind(wgid)
        for wid in range(n_warps):
            warp_gid = wgid * n_warps + wid
            base = warp_gid * WARP_SLOT_BYTES
            if kind == R5_KIND_EQ_THEORY:
                _init_track1_warp_cpu(arena, base, const_data, seed_u64, warp_gid)
            elif kind == R5_KIND_BOOL7_PARETO:
                _init_track2_b7_warp_cpu(arena, base, const_data, seed_u64, warp_gid)
            else:
                _init_track3_warp_cpu(arena, base, const_data, seed_u64, warp_gid)
            hdr = _read_slot_hdr(arena, base)
            stats["evals_completed"] += 1
            stats["digest_xor_lo"] ^= hdr[0]
            stats["digest_xor_hi"] ^= sm64_mix(hdr[1] ^ warp_gid)
    assert stats["evals_completed"] == total_warps
    return arena, stats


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
        cap_k = MAX_EMIT_PER_BATCH
        for wid in range(n_warps):
            warp_gid = wgid * n_warps + wid
            base = warp_gid * WARP_SLOT_BYTES
            if kind == R5_KIND_EQ_THEORY:
                ev, ht, xlo, xhi, ma, mb = _step_track1_warp_cpu(arena, base, const_data, cfg, warp_gid, recs, cap_k)
            elif kind == R5_KIND_BOOL7_PARETO:
                ev, ht, xlo, xhi, ma, mb = _step_track2_b7_warp_cpu(arena, base, const_data, cfg, warp_gid, recs, cap_k)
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
# Independent From-Scratch Candidate Record Verifier (All 3 Round-5 Tracks!)
# ---------------------------------------------------------------------------

def verify_candidate_record(rec: Dict[str, Any], const_data: Dict[str, Any]) -> Tuple[bool, Dict[str, Any]]:
    if int(rec["hunt_id"]) != R5_HUNT_ID_ETP:
        return False, {"error": f"bad_hunt_id:{rec['hunt_id']}"}
    kind_id = int(rec["kind_id"])
    pl = rec["payload_u64"]

    if kind_id == R5_KIND_EQ_THEORY:
        sub_kind = int(pl[0])
        l1 = int(pl[1]) & MASK64
        l2 = int(pl[2]) & MASK64
        meta3 = int(pl[3])
        n_wit = meta3 & 0xFF
        if sub_kind not in (1, 2) or n_wit < 4 or n_wit > 16:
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

        tbl16 = [int(pl[4 + k]) & MASK64 for k in range(16)]
        for a in range(n_wit):
            row = tbl16[a]
            for b in range(n_wit):
                if ((row >> (b << 2)) & 15) >= n_wit:
                    return False, {"error": "magma_entry_oob"}
        sat1, fail1 = check_magma_eq16(l1, tbl16, n_wit)
        if not sat1:
            return False, {"error": f"witness_fails_L1:{fail1}"}
        if sub_kind == 1:
            if not is_magma_nondegenerate16(tbl16, n_wit):
                return False, {"error": "conjecture_witness_degenerate"}
            return True, {
                "kind": "EQ_SURVIVING_CONJECTURE",
                "sub_kind": 1,
                "l1": l1,
                "l2": l2,
                "l1_str": format_eq(l1),
                "l2_str": format_eq(l2),
                "n_wit": n_wit,
                "tbl": tbl16,
                "ops_l1": eq_total_ops(l1),
                "ops_l2": eq_total_ops(l2),
            }
        sat2, _fail2 = check_magma_eq16(l2, tbl16, n_wit)
        if sat2:
            return False, {"error": "sep_witness_satisfies_L2"}
        fxyz = int(pl[20])
        fx, fy, fz = fxyz & 0xFF, (fxyz >> 8) & 0xFF, (fxyz >> 16) & 0xFF
        if fx >= n_wit or fy >= n_wit or fz >= n_wit:
            return False, {"error": "falsifying_triple_oob"}
        if eval_term_tbl16(l2 & MASK32, tbl16, fx, fy, fz) == eval_term_tbl16((l2 >> 32) & MASK32, tbl16, fx, fy, fz):
            return False, {"error": "reported_falsifying_triple_wrong"}
        return True, {
            "kind": "EQ_SHARP_SEPARATION",
            "sub_kind": 2,
            "l1": l1,
            "l2": l2,
            "l1_str": format_eq(l1),
            "l2_str": format_eq(l2),
            "n_sep": n_wit,
            "tbl": tbl16,
            "fail_triple": (fx, fy, fz),
            "witness_family": int(pl[21]) & 0xFF,
            "ops_l1": eq_total_ops(l1),
            "ops_l2": eq_total_ops(l2),
        }

    if kind_id == R5_KIND_BOOL7_PARETO:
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
        if n_vars != 7:
            return False, {"error": f"bad_bool_n_vars:{n_vars}"}
        if s_live < 1 or s_live > MAX_BOOL7_GATES:
            return False, {"error": f"bad_bool7_s_live:{s_live}"}
        tt_lo_exp = int(pl[1]) & MASK64
        anf_lo_exp = int(pl[2]) & MASK64
        tt_hi_exp = int(pl[8]) & MASK64
        anf_hi_exp = int(pl[9]) & MASK64
        g = [int(pl[4]), int(pl[5]), int(pl[6]), int(pl[7]), int(pl[10]) & 0xFFFFFFFF]
        gates = [_get_b7_gate(g, i) for i in range(s_live)]
        for i, pk in enumerate(gates):
            op, u, v = unpack_bool_gate(pk)
            if op > 4 or u >= 7 + i or v >= 7 + i:
                return False, {"error": f"bad_bool7_gate:{i}:{op}:{u}:{v}"}
        tt_lo_got, tt_hi_got = eval_bool7_circuit(gates)
        if tt_lo_got != tt_lo_exp or tt_hi_got != tt_hi_exp:
            return False, {"error": "bool7_tt_mismatch"}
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

    if kind_id == R5_KIND_BV_SUPEROPT:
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
        w3 = int(pl[4]) & 0x0FFFFFFF
        dig_exp = int(pl[5]) & MASK64
        if tgt_id >= N_BV_TARGETS:
            return False, {"error": f"bad_bv_tgt_id:{tgt_id}"}
        sp = BV_TARGET_SPECS[tgt_id]
        if width != int(sp["width"]) or in_width != int(sp["in_width"]):
            return False, {"error": f"bad_bv_width:{width},{in_width}"}
        if s_live < 1 or s_live > MAX_BV_INSTS:
            return False, {"error": f"bad_bv_len:{s_live}"}
        insts, tid_u, hc_u, vm_u = unpack_bv14_expr(w0, w1, w2, w3)
        if len(insts) != s_live or tid_u != tgt_id or hc_u != has_carry or vm_u != var_mask:
            return False, {"error": "bv_header_mismatch"}
        for idx, c14 in enumerate(insts):
            op, u, v = unpack_bv_inst(c14)
            if op >= 10 or u >= BV_N_INPUT_WIRES + idx:
                return False, {"error": f"bad_bv_inst:{idx}:{op}:{u}:{v}"}
            if not _bv_is_unary_or_shift(op) and v >= BV_N_INPUT_WIRES + idx:
                return False, {"error": f"bad_bv_inst_v:{idx}:{op}:{u}:{v}"}
        in_mask = int(sp["in_mask"])
        out_mask = int(sp["out_mask"])
        h = (0x5235425654475435 ^ ((tgt_id & 0xFF) << 48)) & MASK64
        for t, (vx, vy, _vz) in enumerate(const_data["bv_vecs"]):
            got = eval_bv14_expr(insts, vx, width=width, in_mask=in_mask)
            exp = eval_bv_target_exact(tgt_id, vx, vy) & out_mask
            if got != exp:
                return False, {"error": f"bv_64vec_mismatch:t={t}:got=0x{got:x},exp=0x{exp:x}"}
            h = sm64_mix(h ^ (got & out_mask) ^ (t << 56))
        if h != dig_exp:
            return False, {"error": f"bv_dig_mismatch:got=0x{h:016x},exp=0x{dig_exp:016x}"}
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
            "w3": w3,
            "insts": insts,
            "expr_str": format_bv14_expr(insts),
            "dig64": h,
        }

    return False, {"error": f"unknown_kind_id:{kind_id}"}


# ---------------------------------------------------------------------------
# Offline CPU-Only Replay Determinism & Self-Consistency Test (`--cpu-self-test`)
# ---------------------------------------------------------------------------

def run_cpu_only_replay_test(const_path: Path, inner_iters: int = 8) -> Dict[str, Any]:
    """Pure CPU-only replay determinism + full record verification across all 3 Round-5 tracks."""
    const_raw = _safe_read_bytes(const_path)
    const_data = parse_r5_etp_const(const_raw)

    grid_blocks = 20
    block_threads = 32
    total_warps = grid_blocks * (block_threads >> 5)
    arena_bytes = total_warps * WARP_SLOT_BYTES
    cfg_base: Dict[str, Any] = {
        "abi_magic": R2_ABI_MAGIC,
        "hunt_id": R5_HUNT_ID_ETP,
        "slot_id": 2,
        "seed_u64": 0x5235455450534D4B,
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
    by_subtrack: Dict[str, int] = {"eq_1a": 0, "eq_1b": 0, "bool7": 0, "bv": 0}
    max_n_sep_seen = 0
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
                ns = int(info.get("n_sep", 0))
                if ns > max_n_sep_seen:
                    max_n_sep_seen = ns
            elif k == "BOOL7_PARETO":
                by_subtrack["bool7"] += 1
            elif k == "BV_FIXED_TARGET_MIN":
                by_subtrack["bv"] += 1
        else:
            verified_fail += 1
            errors.append(str(info.get("error")))

    # Also test `.r2q` binary round-trip pack + BLAKE3 verify!
    import tempfile

    r2q_ok = False
    with tempfile.TemporaryDirectory() as td:
        qp = Path(td).joinpath("r5_selftest.r2q")
        dummy_hb3 = verify_v3.blake3_hash(b"r5_etp_selftest_hsaco")
        write_r2q_file(
            qp,
            hunt_id=R5_HUNT_ID_ETP,
            slot_id=2,
            stream_idx=0,
            seed_u64=cfg_b1["seed_u64"],
            batch_seq=1,
            work_offset=0,
            kernel_wall_ns=123456,
            dispatch_start_ns=1000,
            dispatch_end_ns=124456,
            hsaco_blake3=dummy_hb3,
            stats=a_st1,
            records=a_r1,
        )
        qh, qst, qrecs, _qb3 = read_and_verify_r2q_file(qp)
        r2q_ok = (qh["hunt_id"] == R5_HUNT_ID_ETP and qst == a_st1 and qrecs == a_r1)

    det_ok = (
        a_init == b_init
        and a_ar0 == b_ar0
        and a_st1 == b_st1
        and a_st2 == b_st2
        and a_ar2 == b_ar2
        and a_r1 == b_r1
        and a_r2 == b_r2
    )
    all_ok = (
        det_ok
        and r2q_ok
        and verified_ok > 0
        and verified_fail == 0
        and a_init["error_code"] == 0
        and a_st1["error_code"] == 0
        and a_st2["error_code"] == 0
    )
    return {
        "schema": "r5_etp_native_cpu_replay_test_v5",
        "round": "r5",
        "verdict": "PASS" if all_ok else "FAIL",
        "const_blake3": const_data["blake3"],
        "deterministic_replay": det_ok,
        "r2q_roundtrip_ok": r2q_ok,
        "evals_batch1": a_st1["evals_completed"],
        "evals_batch2": a_st2["evals_completed"],
        "records_verified_ok": verified_ok,
        "records_verified_fail": verified_fail,
        "max_n_sep_seen": max_n_sep_seen,
        "verified_by_subtrack": by_subtrack,
        "errors": errors[:16],
    }


def _rec_sort_key(rec: Dict[str, Any]) -> Tuple[int, int, int, int]:
    return (int(rec["kind_id"]), int(rec["work_id"]), int(rec["sig_lo"]), int(rec["sig_hi"]))


def run_gpu_cpu_smoke_test(hsaco_path: Path, const_path: Path, slot_id: int) -> Dict[str, Any]:
    """Live RX 7900 XTX bit-exact GPU == CPU smoke replay (invoke ONLY when live GPU run is authorized)."""
    import gpu_runtime as GR  # lazy import so CPU-only self-tests never touch HIP!

    const_raw = _safe_read_bytes(const_path)
    const_data = parse_r5_etp_const(const_raw)
    hsaco_b3 = verify_v3.blake3_hash(_safe_read_bytes(hsaco_path))

    grid_blocks = 20
    block_threads = 64
    total_warps = grid_blocks * (block_threads >> 5)
    arena_bytes = total_warps * WARP_SLOT_BYTES
    max_out = MAX_EMIT_PER_BATCH
    seed = 0x5235455450534D4B

    cfg_base: Dict[str, Any] = {
        "abi_magic": R2_ABI_MAGIC,
        "hunt_id": R5_HUNT_ID_ETP,
        "slot_id": slot_id,
        "seed_u64": seed,
        "batch_seq": 0,
        "work_offset": 0,
        "inner_iters": 8,
        "grid_blocks": grid_blocks,
        "block_threads": block_threads,
        "max_out_records": max_out,
        "arena_bytes": arena_bytes,
        "const_bytes": len(const_raw),
        "aux_flags": 0,
    }
    cfg_b1 = dict(cfg_base, batch_seq=1, work_offset=0, inner_iters=8)
    cfg_b2 = dict(cfg_base, batch_seq=2, work_offset=8, inner_iters=8)

    with GR.GpuSlotLease(
        who="r5-etp-native-smoke",
        what="Round-5 Slot-2 etp_native GPU==CPU bit-exact replay smoke",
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

            lease.set_outcome("completed", f"r5_replay_smoke b1_ns={t1_ns} b2_ns={t2_ns}")
        finally:
            runner.close()

    cpu_arena, cpu_init_st = cpu_r2_init_state(const_data, cfg_init)
    cpu_arena0 = bytes(cpu_arena)
    cpu_st1, cpu_recs1 = cpu_r2_step_batch(cpu_arena, const_data, cfg_b1)
    cpu_st2, cpu_recs2 = cpu_r2_step_batch(cpu_arena, const_data, cfg_b2)
    cpu_arena2 = bytes(cpu_arena)

    all_ok = (
        gpu_init_st == cpu_init_st
        and gpu_arena0 == cpu_arena0
        and gpu_st1 == cpu_st1
        and gpu_st2 == cpu_st2
        and gpu_arena2 == cpu_arena2
        and sorted(gpu_recs1, key=_rec_sort_key) == sorted(cpu_recs1, key=_rec_sort_key)
        and sorted(gpu_recs2, key=_rec_sort_key) == sorted(cpu_recs2, key=_rec_sort_key)
        and gpu_init_st["error_code"] == 0
        and gpu_st1["error_code"] == 0
        and gpu_st2["error_code"] == 0
    )
    return {
        "schema": "r5_etp_native_replay_smoke_v5",
        "round": "r5",
        "verdict": "PASS" if all_ok else "FAIL",
        "hsaco_blake3": hsaco_b3.hex(),
        "batch1_wall_ns": t1_ns,
        "batch2_wall_ns": t2_ns,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Bit-exact CPU replay & witness verifier for r5_etp_native (Round-5)")
    ap.add_argument("--cpu-self-test", "--cpu-replay-test", dest="cpu_self_test", action="store_true")
    ap.add_argument("--smoke-test", action="store_true")
    ap.add_argument("--inner-iters", type=int, default=8)
    ap.add_argument("--hsaco", type=Path, default=DEFAULT_HSACO_PATH)
    ap.add_argument("--const-file", "--const-bin", dest="const_file", type=Path, default=DEFAULT_CONST_BIN)
    ap.add_argument("--slot-id", type=int, default=2)
    args = ap.parse_args()
    if args.cpu_self_test:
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
