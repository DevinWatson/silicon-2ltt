"""100% Bit-Exact Pure-Integer CPU Reference Replay & Witness Verifier (`hunts_r5/ramsey_wr`).

Mirrors `hunts_r5/ramsey_wr/r5_ramsey_wr.hip` (`r2_init_state` and `r2_step_batch`) bit-for-bit
in pure integer arithmetic (ZERO floats, ZERO `/` true division, ZERO `time.monotonic()`).

Covers:
  * Frozen `R2_ABI_V1` (`hunt_id = 1`, Slot 0) `.r2q` framing & official BLAKE3-256 verification.
  * 1-chunk (`n <= 49`, `kind_id = 1`) and atomic 2-chunk (`n > 49`, `kind_id = 2, 3`)
    `R2CandidateRecord` packing, pairing, reassembly, and fail-closed orphan/tamper rejection!
  * 100% bit-exact mirror of 1024-byte warp slots, 4-bank race-free elite beam ring (`8,192 B`),
    70% defect-targeted sampling (`defect_mask`), Kempe triangle-eliminating 2-edge swaps for
    `R(3,10)` & `R(3,11)`, degree-preserving 2-edge swaps, capped orbit flips (`t <= 7`), and
    exact-delta elite clone + 3..6 edge kicks!
  * `--cpu-self-test`: pure CPU-only verification of all 6/6 targets (incl. 2-chunk `n=58`
    `R(5,6)>=59`), move delta invariants, 4-bank elite cloning, and orphan/tamper gates.
"""

from __future__ import annotations

import argparse
import ctypes
import json
import os
import struct
import sys
import tempfile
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
from build_const_r5_ramsey import (  # noqa: E402
    CONST_TOTAL_BYTES,
    DEFAULT_CONST_BIN,
    MASK16,
    MASK32,
    MASK64,
    N_TARGETS,
    UT_U64_WORDS,
    comp_adj,
    count_cliques_exact,
    pack_upper_tri26,
    parse_r5_ramsey_const,
    sm64_mix,
    unpack_upper_tri26,
    validate_graph,
)

# Frozen R2_ABI_V1 + Round-5 Slot-0 constants
R2_ABI_MAGIC: int = 0x3156494241325200
R2_QUEUE_FILE_MAGIC: int = 0x3156513252424200
R5_HUNT_ID_RAMSEY: int = 1
R5_KIND_RAMSEY_1CHUNK: int = 1
R5_KIND_RAMSEY_CHUNK0: int = 2
R5_KIND_RAMSEY_CHUNK1: int = 3
R2_PAYLOAD_U64_COUNT: int = 24
MAX_EMIT_PER_BATCH: int = 64
ARENA_HEADER_BYTES: int = 8192
ARENA_SLOT_BYTES: int = 1024

DEFAULT_HSACO_PATH: Path = Path(r"E:\math-big-bang-v2\hunts_r5\hsaco\r5_ramsey_wr.hsaco")


# ---------------------------------------------------------------------------
# Struct Packing / Unpacking (`R2_ABI_V1`) & Safe NTFS Retry Reads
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
        0,
        0,
        0,
        0,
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
                if os.name == "nt":
                    ctypes.windll.kernel32.Sleep(25)
                else:
                    end_ns = time.monotonic_ns() + 25_000_000
                    while time.monotonic_ns() < end_ns:
                        pass
    assert last_err is not None
    raise last_err


def read_and_verify_r2q_file(path: Path) -> Tuple[Dict[str, Any], Dict[str, int], List[Dict[str, Any]], str]:
    """Read an atomic `.r2q` queue file, verifying magic, length, and official BLAKE3-256."""
    raw = _safe_read_bytes(path)
    if len(raw) < 128 + 64 + 32:
        raise ValueError(f"Truncated .r2q file {path}: {len(raw)} B")
    body = raw[:-32]
    digest_got = raw[-32:]
    digest_exp = verify_v3.blake3_hash(body)
    if digest_got != digest_exp:
        raise ValueError(
            f"BLAKE3 mismatch on {path.name}: expected {digest_exp.hex()}, got {digest_got.hex()}"
        )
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
        0,
        0,
    )
    body = hdr + pack_batch_stats(stats) + b"".join(pack_candidate_record(r) for r in records)
    b3 = verify_v3.blake3_hash(body)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_bytes(body + b3)
    return b3.hex()


# ---------------------------------------------------------------------------
# Pure-Integer Bit-Exact Mirror Helpers Matching `r5_ramsey_wr.hip`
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


def _sched_ramsey_ridx(wgid: int) -> int:
    m = _mod_u32_small(wgid, 20)
    if m < 6:
        return m
    if m < 12:
        return 0
    if m < 16:
        return 1
    if m < 19:
        return 2
    return 3


def ramsey_hash_ut26(ridx: int, ut26: Sequence[int]) -> Tuple[int, int]:
    h0 = (0x523552414D534559 ^ ((ridx & MASK64) << 48)) & MASK64
    h1 = (0x9E3779B97F4A7C15 ^ (((ridx & MASK64) * 0xBF58476D1CE4E5B9) & MASK64)) & MASK64
    for k in range(UT_U64_WORDS):
        uk = ut26[k] & MASK64
        h0 = sm64_mix(h0 ^ uk ^ (k << 56))
        h1 = sm64_mix((h1 + uk + 0x517CC1B727220A95) & MASK64)
    return h0, h1


def _get_nbr_mask(adj: Sequence[int], v: int, mask_n: int, is_comp: int) -> int:
    a = adj[v]
    return ((~a) & mask_n & ~(1 << v)) if is_comp else a


def _count_k_mask(adj: Sequence[int], mask: int, rem: int, mask_n: int, is_comp: int) -> int:
    if rem == 1:
        return mask.bit_count()
    if rem == 2:
        c = 0
        m = mask
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            c += (_get_nbr_mask(adj, v, mask_n, is_comp) & m).bit_count()
        return c
    if mask.bit_count() < rem:
        return 0
    c = 0
    m = mask
    while m.bit_count() >= rem:
        lsb = m & -m
        v = lsb.bit_length() - 1
        m ^= lsb
        nxt = m & _get_nbr_mask(adj, v, mask_n, is_comp)
        if nxt.bit_count() >= rem - 1:
            c += _count_k_mask(adj, nxt, rem - 1, mask_n, is_comp)
    return c


def _count_k_lds_capped(
    adj: Sequence[int],
    mask: int,
    rem: int,
    mask_n: int,
    is_comp: int,
    iters_box: List[int],
    max_c: int,
) -> Tuple[int, int]:
    if rem == 2:
        c = 0
        m = mask
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            c += (_get_nbr_mask(adj, v, mask_n, is_comp) & m).bit_count()
            if c > max_c:
                return c, 1
        return c, 0
    if mask.bit_count() < rem:
        return 0, 0
    c = 0
    stk: List[int] = [mask]
    while stk:
        if iters_box[0] == 0 or c > max_c:
            return c, 1
        iters_box[0] -= 1
        cur_rem = rem - (len(stk) - 1)
        cur_m = stk[-1]
        if cur_rem == 3:
            while cur_m.bit_count() >= 3:
                if iters_box[0] == 0 or c > max_c:
                    return c, 1
                iters_box[0] -= 1
                lsb = cur_m & -cur_m
                v1 = lsb.bit_length() - 1
                cur_m ^= lsb
                m2 = cur_m & _get_nbr_mask(adj, v1, mask_n, is_comp)
                while m2:
                    l2 = m2 & -m2
                    v2 = l2.bit_length() - 1
                    m2 ^= l2
                    c += (_get_nbr_mask(adj, v2, mask_n, is_comp) & m2).bit_count()
                    if c > max_c:
                        return c, 1
            stk.pop()
        elif cur_m.bit_count() < cur_rem:
            stk.pop()
        else:
            lsb = cur_m & -cur_m
            v = lsb.bit_length() - 1
            cur_m ^= lsb
            stk[-1] = cur_m
            nxt = cur_m & _get_nbr_mask(adj, v, mask_n, is_comp)
            if nxt.bit_count() >= cur_rem - 1:
                stk.append(nxt)
    return c, 0


def _count_full_w32_capped(
    adj: Sequence[int],
    n: int,
    k: int,
    mask_n: int,
    is_comp: int,
    max_cnt: int,
) -> int:
    total = 0
    any_ab = 0
    for ln in range(32):
        local_cnt = 0
        iters_box = [8192]
        aborted = 0
        v0 = ln
        while v0 + k <= n and not aborted:
            hi_mask = mask_n & ~((1 << (v0 + 1)) - 1)
            sub0 = _get_nbr_mask(adj, v0, mask_n, is_comp) & hi_mask
            if sub0.bit_count() >= k - 1:
                rem_c = (max_cnt - local_cnt) if max_cnt >= local_cnt else 0
                dc, ab = _count_k_lds_capped(adj, sub0, k - 1, mask_n, is_comp, iters_box, rem_c)
                local_cnt += dc
                if ab or local_cnt > max_cnt:
                    aborted = 1
            v0 += 32
        any_ab += aborted
        total = (total + local_cnt) & MASK32
    return 0xFFFFFFFF if any_ab != 0 else total


def _compute_defect_mask_s3(adj: Sequence[int], n: int) -> int:
    dm = 0
    for u in range(n):
        au = adj[u]
        m = au & ~((1 << (u + 1)) - 1)
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            tri = au & adj[v]
            if tri != 0:
                dm |= (1 << u) | (1 << v) | tri
    return dm


def _compute_defect_mask_ge4(
    adj: Sequence[int],
    n: int,
    s: int,
    t: int,
    mask_n: int,
    cur_ks: int,
    cur_kt: int,
) -> int:
    dm = 0
    if cur_ks > 0:
        for u in range(n):
            iters_box = [512]
            c, _ = _count_k_lds_capped(adj, adj[u], s - 1, mask_n, 0, iters_box, 0)
            if c > 0:
                dm |= 1 << u
    elif cur_kt > 0 and t <= 7:
        for u in range(n):
            iters_box = [512]
            ca = (~adj[u]) & mask_n & ~(1 << u)
            c, _ = _count_k_lds_capped(adj, ca, t - 1, mask_n, 1, iters_box, 0)
            if c > 0:
                dm |= 1 << u
    return dm


def _toggle_ramsey_orbit(adj: List[int], n: int, orb_type: int, d: int) -> None:
    if orb_type == 0:
        lim = d if (2 * d == n) else n
        for i in range(lim):
            j = i + d
            if j >= n:
                j -= n
            adj[i] ^= 1 << j
            adj[j] ^= 1 << i
    else:
        m = n >> 1
        if orb_type == 1:
            lim = d if (2 * d == m) else m
            for i in range(lim):
                j = i + d
                if j >= m:
                    j -= m
                adj[i] ^= 1 << j
                adj[j] ^= 1 << i
        elif orb_type == 2:
            lim = d if (2 * d == m) else m
            for i in range(lim):
                j = i + d
                if j >= m:
                    j -= m
                u_v = m + i
                v_v = m + j
                adj[u_v] ^= 1 << v_v
                adj[v_v] ^= 1 << u_v
        else:
            for i in range(m):
                j = i + d
                if j >= m:
                    j -= m
                v_v = m + j
                adj[i] ^= 1 << v_v
                adj[v_v] ^= 1 << i


# ---------------------------------------------------------------------------
# 1-Chunk (n <= 49) & 2-Chunk (n > 49) Record Builders
# ---------------------------------------------------------------------------

def make_ramsey_records(
    cfg: Dict[str, Any],
    work_id: int,
    tgt: Dict[str, Any],
    cur_ks: int,
    cur_kt: int,
    cur_E: int,
    step_cnt: int,
    seed_idx: int,
    temp_idx: int,
    init_rng: int,
    cur_rng: int,
    adj: Sequence[int],
) -> List[Dict[str, Any]]:
    """Build 1 record (`kind_id=1`) for `n <= 49` or 2-chunk pair (`kind_id=2, 3`) for `n > 49`."""
    n = int(tgt["n"])
    ut26 = pack_upper_tri26(adj, n)
    degs = [row.bit_count() for row in adj]
    edge_cnt = sum(degs) // 2
    min_deg = min(degs)
    max_deg = max(degs)
    slo, shi = ramsey_hash_ut26(int(tgt["ridx"]), ut26)
    clamped_E = min(int(cur_E), 1000000)
    score_q16 = (1000000 - clamped_E) << 16

    p0 = (
        int(tgt["ridx"])
        | (n << 8)
        | (int(tgt["s"]) << 16)
        | (int(tgt["t"]) << 24)
        | ((int(cur_ks) & 0xFFFF) << 32)
        | ((int(cur_kt) & 0xFFFF) << 48)
    )
    p1 = (
        (int(step_cnt) & MASK32)
        | ((int(seed_idx) & 0xFFFF) << 32)
        | ((int(temp_idx) & 0xFF) << 48)
        | ((int(tgt["w_s"]) & 0xF) << 56)
        | ((int(tgt["w_t"]) & 0xF) << 60)
    )
    p23 = (
        (int(cur_E) & MASK32)
        | ((edge_cnt & 0xFFFF) << 32)
        | ((min_deg & 0xFF) << 48)
        | ((max_deg & 0xFF) << 56)
    )

    need_chunks = 2 if n > 49 else 1
    pay0 = [0] * 24
    pay0[0] = p0
    pay0[1] = p1
    pay0[2] = int(init_rng) & MASK64
    pay0[3] = int(cur_rng) & MASK64
    for k in range(19):
        pay0[4 + k] = ut26[k] & MASK64
    pay0[23] = p23

    r0 = {
        "seed_u64": int(cfg["seed_u64"]) & MASK64,
        "batch_seq": int(cfg["batch_seq"]) & MASK64,
        "work_id": int(work_id) & MASK64,
        "hunt_id": R5_HUNT_ID_RAMSEY,
        "kind_id": R5_KIND_RAMSEY_1CHUNK if need_chunks == 1 else R5_KIND_RAMSEY_CHUNK0,
        "score_q16": score_q16,
        "secondary_metric": int(cur_E),
        "sig_lo": slo,
        "sig_hi": shi,
        "payload_u64": pay0,
    }
    if need_chunks == 1:
        return [r0]

    pay1 = [0] * 24
    pay1[0] = p0
    pay1[1] = p1
    pay1[2] = int(init_rng) & MASK64
    pay1[3] = int(cur_rng) & MASK64
    for k in range(7):
        pay1[4 + k] = ut26[19 + k] & MASK64
    pay1[23] = p23

    r1 = {
        "seed_u64": int(cfg["seed_u64"]) & MASK64,
        "batch_seq": int(cfg["batch_seq"]) & MASK64,
        "work_id": int(work_id) & MASK64,
        "hunt_id": R5_HUNT_ID_RAMSEY,
        "kind_id": R5_KIND_RAMSEY_CHUNK1,
        "score_q16": score_q16,
        "secondary_metric": int(cur_E),
        "sig_lo": slo,
        "sig_hi": shi,
        "payload_u64": pay1,
    }
    return [r0, r1]


# ---------------------------------------------------------------------------
# 4-Bank Arena Header Helpers
# ---------------------------------------------------------------------------

def _read_win_key(arena: bytearray, bank: int, ridx: int) -> int:
    off = (bank * N_TARGETS + ridx) * 8
    return int(struct.unpack_from("<Q", arena, off)[0])


def _write_win_key(arena: bytearray, bank: int, ridx: int, val: int) -> None:
    off = (bank * N_TARGETS + ridx) * 8
    struct.pack_into("<Q", arena, off, int(val) & MASK64)


def _read_elite_snap(arena: bytearray, bank: int, ridx: int) -> Dict[str, Any]:
    off = 256 + (bank * N_TARGETS + ridx) * 256
    t = struct.unpack_from("<26QIIII4Q", arena, off)
    return {
        "ut": list(t[:26]),
        "ks": t[26],
        "kt": t[27],
        "E": t[28],
        "valid": t[29],
    }


def _write_elite_snap(arena: bytearray, bank: int, ridx: int, ut26: Sequence[int], ks: int, kt: int, energy: int, valid: int) -> None:
    off = 256 + (bank * N_TARGETS + ridx) * 256
    struct.pack_into(
        "<26QIIII4Q",
        arena,
        off,
        *(int(w) & MASK64 for w in ut26[:26]),
        int(ks) & MASK32,
        int(kt) & MASK32,
        int(energy) & MASK32,
        int(valid) & MASK32,
        0,
        0,
        0,
        0,
    )


# ---------------------------------------------------------------------------
# Bit-Exact CPU Mirrors of `r2_init_state` and `r2_step_batch`
# ---------------------------------------------------------------------------

def cpu_r2_init_state(
    const_data: Dict[str, Any],
    cfg: Dict[str, Any],
) -> Tuple[bytearray, Dict[str, int]]:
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
    n_warps = int(cfg["block_threads"]) >> 5
    grid_blocks = int(cfg["grid_blocks"])
    seed_u64 = int(cfg["seed_u64"]) & MASK64

    # Initialize 4-bank elite ring header from seed_idx=0 of each target
    for b in range(4):
        for r in range(N_TARGETS):
            _write_win_key(arena, b, r, MASK64)
            sd0 = const_data["seeds"][r][0]
            _write_elite_snap(arena, b, r, sd0["upper_tri"], sd0["init_ks"], sd0["init_kt"], sd0["init_E"], 1)

    for wgid in range(grid_blocks):
        ridx = _sched_ramsey_ridx(wgid)
        for wid in range(n_warps):
            warp_gid = wgid * n_warps + wid
            u = [0] * 128
            rng = sm64_mix(seed_u64 ^ 0x523552414D494E49 ^ ((warp_gid * 0x9E3779B97F4A7C15) & MASK64))
            rng, d0 = _sm64_next(rng)
            rng, d1 = _sm64_next(rng)
            is_base = 1 if (wgid < N_TARGETS and wid == 0) else 0
            if is_base:
                seed_idx = 0
            elif (d0 >> 3) & 1:
                seed_idx = 0
            else:
                seed_idx = 1 + _mod_u32_small((d0 >> 8) & 0xFFFF, 7)
            temp_idx = (warp_gid ^ (d1 >> 16)) & 15
            walker_mode = 1 if wid >= 6 else 0
            sd = const_data["seeds"][ridx][seed_idx]

            u[0] = rng
            u[1] = rng
            u[2] = ridx | (sd["init_ks"] << 32)
            u[3] = sd["init_kt"] | (sd["init_E"] << 32)
            u[4] = sd["init_E"]
            flags = (
                (seed_idx & 0xFF)
                | ((temp_idx & 0xF) << 8)
                | ((walker_mode & 0x3) << 12)
                | ((is_base & 1) << 16)
            )
            u[5] = flags << 32
            for k in range(UT_U64_WORDS):
                uk = sd["upper_tri"][k] & MASK64
                u[6 + k] = uk
                u[40 + k] = uk
            u[36] = 0xFFFF << 16
            slo, _ = ramsey_hash_ut26(ridx, u[6 : 6 + UT_U64_WORDS])
            u[37] = slo
            u[38] = sd["init_ks"] | (sd["init_kt"] << 32)
            u[39] = (seed_idx << 32) | (temp_idx << 48)
            u[66] = sd["defect_mask"] & MASK64

            slot_off = ARENA_HEADER_BYTES + warp_gid * ARENA_SLOT_BYTES
            struct.pack_into("<128Q", arena, slot_off, *(x & MASK64 for x in u))
            stats["evals_completed"] += 1
            stats["digest_xor_lo"] ^= u[0] & MASK64
            stats["digest_xor_hi"] ^= sm64_mix((u[2] & MASK64) ^ warp_gid)

    return arena, stats


def _cpu_clone_elite_with_kick(
    snap: Dict[str, Any],
    tgt: Dict[str, Any],
    adj: List[int],
    tabu: List[int],
    rng: int,
) -> Tuple[int, int, int, int]:
    n = int(tgt["n"])
    s_k = int(tgt["s"])
    t_k = int(tgt["t"])
    w_s = int(tgt["w_s"])
    w_t = int(tgt["w_t"])
    d_min = int(tgt["d_min"])
    d_max = int(tgt["d_max"])
    mask_n = int(tgt["mask_n"])

    unpacked = unpack_upper_tri26(snap["ut"], n)
    for i in range(n):
        adj[i] = unpacked[i]
    for k in range(16):
        tabu[k] = 0

    cur_ks = int(snap["ks"])
    cur_kt = int(snap["kt"])
    cur_E = int(snap["E"])

    rng, kd0 = _sm64_next(rng)
    k_flips = 3 + (kd0 & 3)
    for _ in range(k_flips):
        rng, kd = _sm64_next(rng)
        ok = 0
        ku, kv, khe = 0, 1, 0
        for _ in range(8):
            cu = _mod_u32_small(kd & 0xFFFF, n)
            cvr = _mod_u32_small((kd >> 16) & 0xFFFF, n - 1)
            cv = (cvr + 1) if cvr >= cu else cvr
            if cu > cv:
                cu, cv = cv, cu
            au, av = adj[cu], adj[cv]
            he = (au >> cv) & 1
            du, dv = au.bit_count(), av.bit_count()
            valid = (du > d_min and dv > d_min) if he else (du < d_max and dv < d_max)
            if valid:
                ok, ku, kv, khe = 1, cu, cv, he
                break
            kd = sm64_mix(kd ^ 0x9E3779B97F4A7C15)
        if ok:
            if cur_ks == 0 and khe:
                dks = 0
            elif s_k == 3:
                dks = (adj[ku] & adj[kv]).bit_count()
            else:
                dks = _count_k_mask(adj, adj[ku] & adj[kv], s_k - 2, mask_n, 0)
            if cur_kt == 0 and not khe:
                dkt = 0
            else:
                cm = (~(adj[ku] | adj[kv])) & mask_n & ~(1 << ku) & ~(1 << kv)
                dkt = _count_k_mask(adj, cm, t_k - 2, mask_n, 1)
            adj[ku] ^= 1 << kv
            adj[kv] ^= 1 << ku
            if khe:
                cur_ks -= dks
                cur_kt += dkt
            else:
                cur_ks += dks
                cur_kt -= dkt
            cur_E = w_s * cur_ks + w_t * cur_kt

    return rng, cur_ks, cur_kt, cur_E


def _cpu_step_ramsey_warp(
    arena: bytearray,
    u: List[int],
    const_data: Dict[str, Any],
    cfg: Dict[str, Any],
    warp_gid: int,
    wid: int,
    ridx: int,
    out_records: List[Dict[str, Any]],
) -> Tuple[int, int, int, int, int]:
    tgt = const_data["targets"][ridx]
    n = int(tgt["n"])
    s_k = int(tgt["s"])
    t_k = int(tgt["t"])
    w_s = int(tgt["w_s"])
    w_t = int(tgt["w_t"])
    d_min = int(tgt["d_min"])
    d_max = int(tgt["d_max"])
    mask_n = int(tgt["mask_n"])
    exp_lut = const_data["exp_lut"]

    b_use = int(cfg["batch_seq"]) & 3
    b_vote = (b_use + 2) & 3

    adj = unpack_upper_tri26(u[6 : 6 + UT_U64_WORDS], n)
    tabu = [0] * 16
    for ln in range(16):
        tabu[ln] = (u[32 + (ln >> 2)] >> ((ln & 3) << 4)) & 0xFFFF

    rng = u[0]
    cur_ks = (u[2] >> 32) & MASK32
    cur_kt = u[3] & MASK32
    cur_E = (u[3] >> 32) & MASK32
    best_E = u[4] & MASK32
    step_cnt = (u[4] >> 32) & MASK32
    no_imp = u[5] & MASK32
    flags = (u[5] >> 32) & MASK32
    meta36 = u[36] & MASK32
    clone_cnt = (u[36] >> 32) & MASK32
    defect_mask = u[66] & MASK64

    evals = 0
    hits = 0
    emit_bits = 0

    n_steps = int(cfg["inner_iters"]) * int(tgt["steps_per_iter"])
    if int(cfg["batch_seq"]) == 1 and ((flags >> 16) & 1) == 1:
        flags &= ~(1 << 16)
        emit_bits = 1
        n_steps = 0

    periodic_clone = 0
    if (
        n_steps > 0
        and int(cfg["batch_seq"]) >= 64
        and (int(cfg["batch_seq"]) & 63) == 0
        and wid >= 2
        and (warp_gid & 3) != 0
    ):
        es0 = _read_elite_snap(arena, b_use, ridx)
        if es0["valid"] != 0 and es0["E"] > 0 and cur_E > es0["E"] + 4:
            periodic_clone = 1

    for _st in range(n_steps):
        do_refresh_def = 0
        if periodic_clone or no_imp >= 1024:
            es = _read_elite_snap(arena, b_use, ridx)
            use_clone = periodic_clone
            if not periodic_clone:
                n_rs = (((flags >> 20) & 0xFFF) + 1) & 0xFFF
                n_tp = (((flags >> 8) & 15) + 1) & 15
                if (n_rs & 3) != 3 and es["valid"] != 0 and es["E"] > 0:
                    flags = (flags & 0x000FF0FF) | (n_tp << 8) | (n_rs << 20)
                    u[1] = rng
                    use_clone = 1
                else:
                    rng, rd = _sm64_next(rng)
                    n_sd = ((flags & 0xFF) + 1 + (rd & 7)) & 7
                    flags = (flags & 0x000FF000) | n_sd | (n_tp << 8) | (n_rs << 20)
                    u[1] = rng
                    sd = const_data["seeds"][ridx][n_sd]
                    cur_ks = sd["init_ks"]
                    cur_kt = sd["init_kt"]
                    cur_E = sd["init_E"]
                    defect_mask = sd["defect_mask"] & MASK64
                    adj = unpack_upper_tri26(sd["upper_tri"], n)
                    tabu = [0] * 16
            if use_clone:
                rng, cur_ks, cur_kt, cur_E = _cpu_clone_elite_with_kick(es, tgt, adj, tabu, rng)
                clone_cnt += 1
                do_refresh_def = 1
            periodic_clone = 0
            no_imp = 0

        if do_refresh_def:
            defect_mask = (
                (_compute_defect_mask_s3(adj, n) if cur_ks > 0 else 0)
                if s_k == 3
                else _compute_defect_mask_ge4(adj, n, s_k, t_k, mask_n, cur_ks, cur_kt)
            )

        rng, step_draw = _sm64_next(rng)
        accept = 0
        temp_idx = (flags >> 8) & 15
        walker_mode = (flags >> 12) & 3
        move_mode = 0

        if (
            s_k == 3
            and cur_ks > 0
            and defect_mask != 0
            and ((cur_kt == 0 and (step_cnt & 1) == 1) or (cur_kt > 0 and (step_cnt & 3) == 3))
        ):
            move_mode = 3
        elif t_k <= 7 and walker_mode == 1 and (step_cnt & 31) == 15:
            move_mode = 2
        elif t_k <= 7 and (step_cnt & 3) == 3:
            move_mode = 1

        if move_mode == 3:
            min_k = MASK64
            win_l = 0
            win_data: Tuple[int, int, int, int, int, int] = (0, 0, 0, 0, 0, 0)
            def_cnt = defect_mask.bit_count()
            for ln in range(32):
                ld = sm64_mix(step_draw ^ ((ln * 0x9E3779B97F4A7C15) & MASK64) ^ 0x4B454D5045533333)
                u_v = _nth_set_bit64(defect_mask, _mod_u32_small(ld & 0xFFFF, def_cnt))
                au = adj[u_v]
                tri_nbrs = 0
                tm = au
                while tm:
                    lsb = tm & -tm
                    cv = lsb.bit_length() - 1
                    tm ^= lsb
                    if (au & adj[cv]) != 0:
                        tri_nbrs |= 1 << cv
                tn_cnt = tri_nbrs.bit_count()
                ck = MASK64
                if tn_cnt > 0:
                    v_v = _nth_set_bit64(tri_nbrs, _mod_u32_small((ld >> 16) & 0xFFFF, tn_cnt))
                    if adj[v_v].bit_count() > d_min:
                        au2 = au ^ (1 << v_v)
                        dks1 = (au & adj[v_v]).bit_count()
                        two_hop = 0
                        xm = au2
                        while xm:
                            lsb = xm & -xm
                            x = lsb.bit_length() - 1
                            xm ^= lsb
                            two_hop |= adj[x]
                        non_u = (~au) & mask_n & ~(1 << u_v)
                        tf_cand = non_u & ~two_hop
                        pool = tf_cand if tf_cand != 0 else non_u
                        p_cnt = pool.bit_count()
                        if p_cnt > 0:
                            w_v = 0
                            w_ok = 0
                            wd = ld >> 32
                            for _tr in range(3):
                                cw = _nth_set_bit64(pool, _mod_u32_small(wd & 0xFFFF, p_cnt))
                                if adj[cw].bit_count() < d_max:
                                    w_v, w_ok = cw, 1
                                    break
                                wd = sm64_mix(wd ^ 0x517CC1B727220A95)
                            if w_ok:
                                dks2 = (au2 & adj[w_v]).bit_count()
                                d_ks = dks2 - dks1
                                if cur_kt == 0:
                                    cm = (~(au | adj[v_v])) & mask_n & ~(1 << u_v) & ~(1 << v_v) & ~(1 << w_v)
                                    d_kt = _count_k_mask(adj, cm, t_k - 2, mask_n, 1)
                                else:
                                    cm1 = (~(au | adj[v_v])) & mask_n & ~(1 << u_v) & ~(1 << v_v)
                                    cm2 = (~(au2 | adj[w_v])) & mask_n & ~(1 << u_v) & ~(1 << w_v)
                                    d_kt = _count_k_mask(adj, cm1, t_k - 2, mask_n, 1) - _count_k_mask(adj, cm2, t_k - 2, mask_n, 1)
                                dE = w_s * d_ks + w_t * d_kt
                                biased = (dE + 1048576) & MASK32
                                ck = (biased << 32) | ((sm64_mix(ld) >> 32) & MASK32)
                                if ck < min_k or (ck == min_k and ln < win_l):
                                    min_k = ck
                                    win_l = ln
                                    win_data = (u_v, v_v, w_v, d_ks, d_kt, dE)
            evals += 32
            if min_k != MASK64:
                wu, wv, ww, wdks, wdkt, wdE = win_data
                if wdE <= 0:
                    accept = 1
                else:
                    d_cl = 63 if wdE > 63 else wdE
                    if ((step_draw >> 48) & 0xFFFF) < exp_lut[temp_idx][d_cl]:
                        accept = 1
                if accept:
                    th = meta36 & 0xFFFF
                    adj[wu] ^= (1 << wv) | (1 << ww)
                    adj[wv] ^= 1 << wu
                    adj[ww] ^= 1 << wu
                    a1, b1 = (wu, wv) if wu < wv else (wv, wu)
                    tabu[th & 15] = (a1 & 0xFF) | ((b1 & 0xFF) << 8)
                    meta36 = (meta36 & 0xFFFF0000) | ((th + 1) & 0xFFFF)
                    cur_ks += wdks
                    cur_kt += wdkt
                    cur_E = w_s * cur_ks + w_t * cur_kt

        elif move_mode == 2:
            orb_type = step_draw & 3
            half_n = n >> 1
            hb = half_n >> 1
            d1 = 1
            d2 = 0
            is_two = (step_draw >> 4) & 1
            if orb_type == 0:
                d1 = 1 + _mod_u32_small((step_draw >> 8) & 0xFFFF, half_n)
                if is_two and half_n > 1:
                    dr = 1 + _mod_u32_small((step_draw >> 24) & 0xFFFF, half_n - 1)
                    d2 = (dr + 1) if dr >= d1 else dr
            elif orb_type <= 2 and hb >= 1:
                d1 = 1 + _mod_u32_small((step_draw >> 8) & 0xFFFF, hb)
                if is_two and hb > 1:
                    dr = 1 + _mod_u32_small((step_draw >> 24) & 0xFFFF, hb - 1)
                    d2 = (dr + 1) if dr >= d1 else dr
            else:
                orb_type = 3
                d1 = _mod_u32_small((step_draw >> 8) & 0xFFFF, half_n)
                if is_two and half_n > 1:
                    dr = _mod_u32_small((step_draw >> 24) & 0xFFFF, half_n - 1)
                    d2 = (dr + 1) if dr >= d1 else dr
            has_d2 = 1 if (d2 != 0 or (orb_type == 3 and is_two and half_n > 1)) else 0
            _toggle_ramsey_orbit(adj, n, orb_type, d1)
            if has_d2:
                _toggle_ramsey_orbit(adj, n, orb_type, d2)
            bad_deg = sum(1 for vi in range(n) if (adj[vi].bit_count() < d_min or adj[vi].bit_count() > d_max))
            evals += 1
            orb_accept = 0
            new_ks, new_kt = cur_ks, cur_kt
            if bad_deg == 0:
                skip_t = 0
                for ph in range(2):
                    if ph == 1 and skip_t:
                        break
                    cap_c = (cur_kt if ph else cur_ks) + 128
                    cnt = _count_full_w32_capped(adj, n, t_k if ph else s_k, mask_n, ph, cap_c)
                    if cnt == 0xFFFFFFFF:
                        skip_t = 1
                    elif ph == 0:
                        new_ks = cnt
                    else:
                        new_kt = cnt
                if not skip_t:
                    new_E = w_s * new_ks + w_t * new_kt
                    dE = new_E - cur_E
                    if dE <= 0:
                        orb_accept = 1
                    else:
                        d_cl = 63 if dE > 63 else dE
                        if ((step_draw >> 48) & 0xFFFF) < exp_lut[temp_idx][d_cl]:
                            orb_accept = 1
            if orb_accept:
                accept = 1
                cur_ks, cur_kt = new_ks, new_kt
                cur_E = w_s * cur_ks + w_t * cur_kt
            else:
                if has_d2:
                    _toggle_ramsey_orbit(adj, n, orb_type, d2)
                _toggle_ramsey_orbit(adj, n, orb_type, d1)

        elif move_mode == 1:
            min_k = MASK64
            win_l = 0
            win_data = (0, 0, 0, 0, 0, 0)
            def_cnt = defect_mask.bit_count()
            for ln in range(32):
                ld = sm64_mix(step_draw ^ ((ln * 0x9E3779B97F4A7C15) & MASK64) ^ 0x52414D5357415035)
                if def_cnt > 0 and ((ld >> 48) & 0xFFFF) < 45875:
                    u_v = _nth_set_bit64(defect_mask, _mod_u32_small(ld & 0xFFFF, def_cnt))
                else:
                    u_v = _mod_u32_small(ld & 0xFFFF, n)
                au = adj[u_v]
                non_u = (~au) & mask_n & ~(1 << u_v)
                du = au.bit_count()
                nu_cnt = non_u.bit_count()
                if du > 0 and nu_cnt > 0:
                    v_v = _nth_set_bit64(au, _mod_u32_small((ld >> 16) & 0xFFFF, du))
                    w_v = _nth_set_bit64(non_u, _mod_u32_small((ld >> 32) & 0xFFFF, nu_cnt))
                    if adj[v_v].bit_count() > d_min and adj[w_v].bit_count() < d_max:
                        au2 = au ^ (1 << v_v)
                        dks1 = 0 if cur_ks == 0 else _count_k_mask(adj, au & adj[v_v], s_k - 2, mask_n, 0)
                        dks2 = _count_k_mask(adj, au2 & adj[w_v], s_k - 2, mask_n, 0)
                        d_ks = dks2 - dks1
                        if cur_kt == 0:
                            cm = (~(au | adj[v_v])) & mask_n & ~(1 << u_v) & ~(1 << v_v) & ~(1 << w_v)
                            d_kt = _count_k_mask(adj, cm, t_k - 2, mask_n, 1)
                        else:
                            cm1 = (~(au | adj[v_v])) & mask_n & ~(1 << u_v) & ~(1 << v_v)
                            cm2 = (~(au2 | adj[w_v])) & mask_n & ~(1 << u_v) & ~(1 << w_v)
                            d_kt = _count_k_mask(adj, cm1, t_k - 2, mask_n, 1) - _count_k_mask(adj, cm2, t_k - 2, mask_n, 1)
                        dE = w_s * d_ks + w_t * d_kt
                        biased = (dE + 1048576) & MASK32
                        ck = (biased << 32) | ((sm64_mix(ld) >> 32) & MASK32)
                        if ck < min_k or (ck == min_k and ln < win_l):
                            min_k = ck
                            win_l = ln
                            win_data = (u_v, v_v, w_v, d_ks, d_kt, dE)
            evals += 32
            if min_k != MASK64:
                wu, wv, ww, wdks, wdkt, wdE = win_data
                if wdE <= 0:
                    accept = 1
                else:
                    d_cl = 63 if wdE > 63 else wdE
                    if ((step_draw >> 48) & 0xFFFF) < exp_lut[temp_idx][d_cl]:
                        accept = 1
                if accept:
                    th = meta36 & 0xFFFF
                    adj[wu] ^= (1 << wv) | (1 << ww)
                    adj[wv] ^= 1 << wu
                    adj[ww] ^= 1 << wu
                    a1, b1 = (wu, wv) if wu < wv else (wv, wu)
                    tabu[th & 15] = (a1 & 0xFF) | ((b1 & 0xFF) << 8)
                    meta36 = (meta36 & 0xFFFF0000) | ((th + 1) & 0xFFFF)
                    cur_ks += wdks
                    cur_kt += wdkt
                    cur_E = w_s * cur_ks + w_t * cur_kt

        else:
            min_k = MASK64
            win_l = 0
            win_s = (0, 1, 0, 0, 0, 0)
            def_cnt = defect_mask.bit_count()
            max_draw = 3 if (s_k == 3 and cur_ks == 0) else 1
            for ln in range(32):
                ld = sm64_mix(step_draw ^ ((ln * 0x9E3779B97F4A7C15) & MASK64) ^ 0x52414D4C414E4535)
                u_v, v_v, has_e, deg_ok, dks = 0, 1, 0, 0, 0
                pd = ld
                for _tr in range(max_draw):
                    use_def = 1 if (def_cnt > 0 and ((pd >> 48) & 0xFFFF) < 45875) else 0
                    cu = (
                        _nth_set_bit64(defect_mask, _mod_u32_small(pd & 0xFFFF, def_cnt))
                        if use_def
                        else _mod_u32_small(pd & 0xFFFF, n)
                    )
                    cvr = _mod_u32_small((pd >> 16) & 0xFFFF, n - 1)
                    cv = (cvr + 1) if cvr >= cu else cvr
                    if cu > cv:
                        cu, cv = cv, cu
                    au, av = adj[cu], adj[cv]
                    he = (au >> cv) & 1
                    du, dv = au.bit_count(), av.bit_count()
                    ok = (1 if (du > d_min and dv > d_min) else 0) if he else (1 if (du < d_max and dv < d_max) else 0)
                    u_v, v_v, has_e, deg_ok = cu, cv, he, ok
                    if ok and s_k == 3:
                        dks = (au & av).bit_count()
                        if he or dks == 0:
                            break
                    elif ok:
                        break
                    pd = sm64_mix(pd ^ 0x9E3779B97F4A7C15)

                if deg_ok:
                    tri_forbid = 1 if (s_k == 3 and cur_ks == 0 and not has_e and dks > 0 and (step_cnt & 15) != 15) else 0
                    if not tri_forbid:
                        ecode = (u_v & 0xFF) | ((v_v & 0xFF) << 8)
                        is_tabu = 1 if ecode in tabu else 0
                        if s_k > 3:
                            dks = 0 if (cur_ks == 0 and has_e) else _count_k_mask(adj, adj[u_v] & adj[v_v], s_k - 2, mask_n, 0)
                        if cur_kt == 0 and not has_e:
                            dkt = 0
                        else:
                            cm = (~(adj[u_v] | adj[v_v])) & mask_n & ~(1 << u_v) & ~(1 << v_v)
                            dkt = _count_k_mask(adj, cm, t_k - 2, mask_n, 1)
                        dE = (w_t * dkt - w_s * dks) if has_e else (w_s * dks - w_t * dkt)
                        new_E = cur_E + dE
                        pen = 64 if (is_tabu and new_E >= best_E) else 0
                        if s_k == 3 and cur_ks <= 12 and not has_e and dks > 0:
                            pen += 32 * dks
                        biased = ((dE + 1048576) + pen) & MASK32
                        ck = (biased << 32) | ((ld >> 32) & MASK32)
                        if ck < min_k or (ck == min_k and ln < win_l):
                            min_k = ck
                            win_l = ln
                            win_s = (u_v, v_v, has_e, dks, dkt, dE)
            evals += 32
            if min_k != MASK64:
                wu, wv, whe, wdks, wdkt, wdE = win_s
                if wdE <= 0:
                    accept = 1
                else:
                    d_cl = 63 if wdE > 63 else wdE
                    if ((step_draw >> 48) & 0xFFFF) < exp_lut[temp_idx][d_cl]:
                        accept = 1
                if accept:
                    th = meta36 & 0xFFFF
                    adj[wu] ^= 1 << wv
                    adj[wv] ^= 1 << wu
                    tabu[th & 15] = (wu & 0xFF) | ((wv & 0xFF) << 8)
                    meta36 = (meta36 & 0xFFFF0000) | ((th + 1) & 0xFFFF)
                    if whe:
                        cur_ks -= wdks
                        cur_kt += wdkt
                    else:
                        cur_ks += wdks
                        cur_kt -= wdkt
                    cur_E = w_s * cur_ks + w_t * cur_kt

        step_cnt = (step_cnt + 1) & MASK32
        if accept:
            if s_k == 3:
                defect_mask = _compute_defect_mask_s3(adj, n) if cur_ks > 0 else 0
            elif (step_cnt & 15) == 0:
                defect_mask = _compute_defect_mask_ge4(adj, n, s_k, t_k, mask_n, cur_ks, cur_kt)

            if cur_E < best_E or cur_E == 0:
                strictly_new = 1 if cur_E < best_E else 0
                if strictly_new:
                    best_E = cur_E
                    no_imp = 0
                ut_b = pack_upper_tri26(adj, n)
                for k in range(UT_U64_WORDS):
                    u[40 + k] = ut_b[k]
                u[38] = cur_ks | (cur_kt << 32)
                u[39] = step_cnt | ((flags & 0xFF) << 32) | (((flags >> 8) & 15) << 48)
                last_e = (meta36 >> 16) & 0xFFFF
                cadence_ok = 1 if (last_e == 0xFFFF or cur_E <= 32 or cur_E + 8 <= last_e) else 0
                if cur_E == 0 or (strictly_new and cur_E <= int(tgt["emit_thresh_E"]) and cadence_ok):
                    hits += 1
                    emit_bits |= 1
                    meta36 = (meta36 & 0xFFFF) | ((cur_E & 0xFFFF) << 16)
                    if cur_E == 0:
                        emit_bits |= 2
                        break
            else:
                no_imp += 1
        else:
            no_imp += 1

    # Save working graph FIRST
    ut_cur = pack_upper_tri26(adj, n)
    for k in range(UT_U64_WORDS):
        u[6 + k] = ut_cur[k]

    # Emit from persistent `best_ut` (`u[40..65]`)
    if emit_bits & 1:
        need_chunks = 2 if n > 49 else 1
        is_prio = 1 if (best_E == 0 or int(cfg["batch_seq"]) == 1) else 0
        soft = MAX_EMIT_PER_BATCH if is_prio else 24
        cap = min(int(cfg["max_out_records"]), soft)
        if len(out_records) + need_chunks <= cap:
            b_adj = unpack_upper_tri26(u[40 : 40 + UT_U64_WORDS], n)
            bks = u[38] & MASK32
            bkt = (u[38] >> 32) & MASK32
            bstep = u[39] & MASK32
            bseed = (u[39] >> 32) & 0xFFFF
            btemp = (u[39] >> 48) & 0xFFFF
            out_records.extend(
                make_ramsey_records(cfg, warp_gid, tgt, bks, bkt, best_E, bstep, bseed, btemp, u[1], rng, b_adj)
            )

    if emit_bits & 2:
        n_rs = (((flags >> 20) & 0xFFF) + 1) & 0xFFF
        rng, rd = _sm64_next(rng)
        n_sd = ((flags & 0xFF) + 1 + (rd & 3)) & 7
        n_tp = (((flags >> 8) & 15) + 3) & 15
        flags = (flags & 0x000FF000) | n_sd | (n_tp << 8) | (n_rs << 20)
        sd = const_data["seeds"][ridx][n_sd]
        cur_ks, cur_kt, cur_E = sd["init_ks"], sd["init_kt"], sd["init_E"]
        best_E = sd["init_E"]
        defect_mask = sd["defect_mask"] & MASK64
        meta36 = (meta36 & 0xFFFF) | (0xFFFF << 16)
        no_imp = 0
        u[1] = rng
        for k in range(UT_U64_WORDS):
            uk = sd["upper_tri"][k] & MASK64
            u[6 + k] = uk
            u[40 + k] = uk
        u[38] = cur_ks | (cur_kt << 32)
        u[39] = step_cnt | (n_sd << 32) | (n_tp << 48)
        tabu = [0] * 16

    u[0] = rng
    u[2] = ridx | (cur_ks << 32)
    u[3] = cur_kt | (cur_E << 32)
    u[4] = best_E | (step_cnt << 32)
    u[5] = no_imp | (flags << 32)
    for q in range(4):
        u[32 + q] = (
            tabu[q * 4 + 0]
            | (tabu[q * 4 + 1] << 16)
            | (tabu[q * 4 + 2] << 32)
            | (tabu[q * 4 + 3] << 48)
        )
    u[36] = meta36 | (clone_cnt << 32)
    slo, shi = ramsey_hash_ut26(ridx, u[6 : 6 + UT_U64_WORDS])
    u[37] = slo
    u[66] = defect_mask & MASK64

    # Deterministic associative atomicMin vote into 4-bank elite ring
    vote_key = (best_E << 32) | (warp_gid & MASK32)
    cur_wk = _read_win_key(arena, b_vote, ridx)
    if vote_key < cur_wk:
        _write_win_key(arena, b_vote, ridx, vote_key)

    xlo = slo ^ (best_E << 32)
    xhi = sm64_mix(rng ^ warp_gid ^ shi)
    ma = 1000000 - min(best_E, 1000000)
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
    n_warps = int(cfg["block_threads"]) >> 5
    grid_blocks = int(cfg["grid_blocks"])

    b_use = int(cfg["batch_seq"]) & 3
    b_pub = (b_use + 1) & 3
    b_clr = (b_use + 3) & 3

    # 1. Clear idle bank `b_clr`
    for r in range(N_TARGETS):
        _write_win_key(arena, b_clr, r, MASK64)

    # 2. Publish phase (before any warp mutates its `best_ut` in this batch!)
    for wgid in range(grid_blocks):
        ridx = _sched_ramsey_ridx(wgid)
        pwk = _read_win_key(arena, b_pub, ridx)
        if pwk == MASK64:
            continue
        win_wgid = pwk & MASK32
        for wid in range(n_warps):
            warp_gid = wgid * n_warps + wid
            if (warp_gid & MASK32) == win_wgid:
                slot_off = ARENA_HEADER_BYTES + warp_gid * ARENA_SLOT_BYTES
                u = list(struct.unpack_from("<128Q", arena, slot_off))
                b_ks = u[38] & MASK32
                b_kt = (u[38] >> 32) & MASK32
                b_E = u[4] & MASK32
                _write_elite_snap(arena, b_pub, ridx, u[40 : 40 + UT_U64_WORDS], b_ks, b_kt, b_E, 1)

    # 3. Step all warps reading quiescent `snap[b_use]` and voting into `win_key[b_vote]`
    for wgid in range(grid_blocks):
        ridx = _sched_ramsey_ridx(wgid)
        for wid in range(n_warps):
            warp_gid = wgid * n_warps + wid
            slot_off = ARENA_HEADER_BYTES + warp_gid * ARENA_SLOT_BYTES
            u = list(struct.unpack_from("<128Q", arena, slot_off))
            ev, ht, xlo, xhi, ma = _cpu_step_ramsey_warp(arena, u, const_data, cfg, warp_gid, wid, ridx, out_records)
            struct.pack_into("<128Q", arena, slot_off, *(x & MASK64 for x in u))
            stats["evals_completed"] += ev
            stats["hits_total"] += ht
            stats["digest_xor_lo"] ^= xlo & MASK64
            stats["digest_xor_hi"] ^= xhi & MASK64
            if ma > stats["metric_a"]:
                stats["metric_a"] = ma

    stats["records_emitted"] = len(out_records)
    return stats, out_records


# ---------------------------------------------------------------------------
# Fail-Closed 1-Chunk & 2-Chunk Batch Candidate Verifier (Used by `cert_r5_ramsey.py`)
# ---------------------------------------------------------------------------

def _verify_assembled_ramsey(
    rec0: Dict[str, Any],
    ut26: Sequence[int],
    const_data: Dict[str, Any],
    chunk_count: int,
) -> Tuple[bool, Dict[str, Any]]:
    pay = rec0["payload_u64"]
    p0 = pay[0]
    ridx = p0 & 0xFF
    n = (p0 >> 8) & 0xFF
    s_k = (p0 >> 16) & 0xFF
    t_k = (p0 >> 24) & 0xFF
    ks_claim = (p0 >> 32) & 0xFFFF
    kt_claim = (p0 >> 48) & 0xFFFF
    if ridx >= N_TARGETS:
        return False, {"reason": "bad_ridx"}
    tgt = const_data["targets"][ridx]
    if n != tgt["n"] or s_k != tgt["s"] or t_k != tgt["t"]:
        return False, {"reason": "target_param_mismatch"}
    expected_chunks = 2 if n > 49 else 1
    if chunk_count != expected_chunks:
        return False, {"reason": f"chunk_count_mismatch:{chunk_count}!={expected_chunks}"}
    if n <= 49 and any(ut26[k] != 0 for k in range(19, UT_U64_WORDS)):
        return False, {"reason": "nonzero_upper_ut_words_for_1chunk"}

    slo, shi = ramsey_hash_ut26(ridx, ut26)
    if slo != rec0["sig_lo"] or shi != rec0["sig_hi"]:
        return False, {"reason": "ramsey_sig_mismatch"}

    adj = unpack_upper_tri26(ut26, n)
    try:
        validate_graph(adj, n)
    except ValueError as exc:
        return False, {"reason": f"invalid_graph:{exc}"}

    ks = count_cliques_exact(adj, n, s_k)
    kt = count_cliques_exact(comp_adj(adj, n), n, t_k)
    e = int(tgt["w_s"]) * ks + int(tgt["w_t"]) * kt
    if ks != ks_claim or kt != kt_claim or e != int(rec0["secondary_metric"]):
        return False, {
            "reason": "clique_count_mismatch",
            "got": (ks, kt, e),
            "claim": (ks_claim, kt_claim, int(rec0["secondary_metric"])),
        }

    degs = [row.bit_count() for row in adj]
    return True, {
        "kind": "RAMSEY",
        "ridx": ridx,
        "n": n,
        "s": s_k,
        "t": t_k,
        "ks": ks,
        "kt": kt,
        "energy": e,
        "chunk_count": chunk_count,
        "min_seed_E": int(tgt["min_seed_E"]),
        "edges": sum(degs) // 2,
        "min_deg": min(degs),
        "max_deg": max(degs),
        "is_calibration": bool(tgt["is_calibration"]),
        "is_exact_witness": (e == 0),
        "world_record_beaten": (e == 0 and int(tgt["is_calibration"]) == 0),
        "adj": adj,
        "upper_tri26": [int(w) & MASK64 for w in ut26],
    }


def verify_batch_records(
    recs: Sequence[Dict[str, Any]],
    const_data: Dict[str, Any],
) -> Tuple[List[Tuple[Dict[str, Any], Dict[str, Any]]], List[str]]:
    """Fail-closed verifier over a batch's `R2CandidateRecord` list (1-chunk + paired 2-chunk).

    Returns `(verified_witnesses, errors)`. Every `kind_id == 2` Chunk 0 MUST match a unique
    `kind_id == 3` Chunk 1 with identical `(work_id, batch_seq, sig_lo, sig_hi, payload[0..3,23])`,
    zero trailing pad in `chunk1.payload[11..22]`, and valid full 26-word BLAKE/SplitMix hash!
    """
    verified: List[Tuple[Dict[str, Any], Dict[str, Any]]] = []
    errors: List[str] = []

    pending_c0: Dict[Tuple[int, int, int, int], List[Dict[str, Any]]] = {}
    pending_c1: Dict[Tuple[int, int, int, int], List[Dict[str, Any]]] = {}

    for idx, rec in enumerate(recs):
        if int(rec["hunt_id"]) != R5_HUNT_ID_RAMSEY:
            errors.append(f"rec[{idx}]:bad_hunt_id:{rec['hunt_id']}")
            continue
        kind = int(rec["kind_id"])
        if kind == R5_KIND_RAMSEY_1CHUNK:
            ut26 = list(rec["payload_u64"][4:23]) + [0] * 7
            ok, info = _verify_assembled_ramsey(rec, ut26, const_data, chunk_count=1)
            if ok:
                verified.append((rec, info))
            else:
                errors.append(f"rec[{idx}]:wid={rec['work_id']}:{info.get('reason', 'fail')}")
        elif kind == R5_KIND_RAMSEY_CHUNK0:
            pk = (int(rec["work_id"]), int(rec["batch_seq"]), int(rec["sig_lo"]), int(rec["sig_hi"]))
            pending_c0.setdefault(pk, []).append(rec)
        elif kind == R5_KIND_RAMSEY_CHUNK1:
            pk = (int(rec["work_id"]), int(rec["batch_seq"]), int(rec["sig_lo"]), int(rec["sig_hi"]))
            pending_c1.setdefault(pk, []).append(rec)
        else:
            errors.append(f"rec[{idx}]:unknown_kind_id:{kind}")

    all_pair_keys = sorted(set(pending_c0.keys()) | set(pending_c1.keys()))
    for pk in all_pair_keys:
        c0_list = pending_c0.get(pk, [])
        c1_list = pending_c1.get(pk, [])
        if len(c0_list) != len(c1_list):
            errors.append(
                f"pair_orphan:wid={pk[0]}:c0={len(c0_list)}!=c1={len(c1_list)}"
            )
            continue
        for r0, r1 in zip(c0_list, c1_list):
            p0, p1 = r0["payload_u64"], r1["payload_u64"]
            if (
                r0["seed_u64"] != r1["seed_u64"]
                or r0["score_q16"] != r1["score_q16"]
                or r0["secondary_metric"] != r1["secondary_metric"]
                or p0[0] != p1[0]
                or p0[1] != p1[1]
                or p0[2] != p1[2]
                or p0[3] != p1[3]
                or p0[23] != p1[23]
            ):
                errors.append(f"pair_header_mismatch:wid={pk[0]}")
                continue
            if any(p1[k] != 0 for k in range(11, 23)):
                errors.append(f"pair_chunk1_nonzero_pad:wid={pk[0]}")
                continue
            ut26 = list(p0[4:23]) + list(p1[4:11])
            ok, info = _verify_assembled_ramsey(r0, ut26, const_data, chunk_count=2)
            if ok:
                verified.append((r0, info))
            else:
                errors.append(f"pair_verify_fail:wid={pk[0]}:{info.get('reason', 'fail')}")

    return verified, errors


# ---------------------------------------------------------------------------
# Pure CPU-Only Self-Test (`--cpu-self-test`, ZERO GPU Launches!)
# ---------------------------------------------------------------------------

def run_cpu_self_test(const_bin: Path = DEFAULT_CONST_BIN) -> Dict[str, Any]:
    raw_const = _safe_read_bytes(const_bin)
    const_data = parse_r5_ramsey_const(raw_const)

    # 1. Multi-batch CPU replay across 20 blocks (exact period-20 schedule, 160 warps!)
    #    Covers ALL 6/6 targets including 2-chunk n=58 R(5,6)>=59!
    grid_blocks = 20
    block_threads = 256
    n_warps = block_threads >> 5
    arena_bytes = ARENA_HEADER_BYTES + grid_blocks * n_warps * ARENA_SLOT_BYTES
    cfg0: Dict[str, Any] = {
        "abi_magic": R2_ABI_MAGIC,
        "hunt_id": R5_HUNT_ID_RAMSEY,
        "slot_id": 0,
        "seed_u64": 0x523552414D535431,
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
    arena, init_st = cpu_r2_init_state(const_data, cfg0)
    assert init_st["evals_completed"] == grid_blocks * n_warps

    all_best_E: Dict[int, int] = {}
    two_chunk_verified = 0
    total_batch_recs = 0

    for bseq in (1, 2, 3, 4):
        cfg_b = dict(cfg0, batch_seq=bseq, inner_iters=1)
        st_b, recs_b = cpu_r2_step_batch(arena, const_data, cfg_b)
        assert st_b["error_code"] == 0
        assert st_b["records_emitted"] == len(recs_b)
        verified_b, errs_b = verify_batch_records(recs_b, const_data)
        assert not errs_b, f"Batch {bseq} verify errors: {errs_b}"
        total_batch_recs += len(recs_b)
        for _r, info in verified_b:
            ridx = int(info["ridx"])
            e = int(info["energy"])
            if ridx not in all_best_E or e < all_best_E[ridx]:
                all_best_E[ridx] = e
            if int(info["chunk_count"]) == 2:
                two_chunk_verified += 1

    # Confirm ALL 6/6 targets emitted with ZERO seed regression!
    assert len(all_best_E) == N_TARGETS, f"Missing targets: {all_best_E}"
    for ridx in range(N_TARGETS):
        min_se = int(const_data["targets"][ridx]["min_seed_E"])
        assert all_best_E[ridx] <= min_se, f"Regression ridx={ridx}: {all_best_E[ridx]} > {min_se}"
    assert two_chunk_verified >= 1, "Expected at least one 2-chunk R(5,6)>=59 baseline record!"

    # 2. Verify exact cur_kt==0 Kempe & 2-edge swap algebraic delta identity + exact-delta elite kick!
    #    Check every warp's stored (cur_ks, cur_kt, cur_E) after 4 batches + forced batch-64 periodic clone!
    cfg_b64 = dict(cfg0, batch_seq=64, inner_iters=1)
    st_64, recs_64 = cpu_r2_step_batch(arena, const_data, cfg_b64)
    ver_64, errs_64 = verify_batch_records(recs_64, const_data)
    assert not errs_64, errs_64

    # Audit EVERY SINGLE ONE of the 160 warps' stored working graph & best graph against brute-force count_cliques_exact!
    warps_audited = 0
    clones_observed = 0
    for wgid in range(grid_blocks):
        ridx = _sched_ramsey_ridx(wgid)
        tgt = const_data["targets"][ridx]
        n, s_k, t_k, w_s, w_t = tgt["n"], tgt["s"], tgt["t"], tgt["w_s"], tgt["w_t"]
        for wid in range(n_warps):
            warp_gid = wgid * n_warps + wid
            slot_off = ARENA_HEADER_BYTES + warp_gid * ARENA_SLOT_BYTES
            u = list(struct.unpack_from("<128Q", arena, slot_off))
            cur_ks = (u[2] >> 32) & MASK32
            cur_kt = u[3] & MASK32
            cur_E = (u[3] >> 32) & MASK32
            cur_adj = unpack_upper_tri26(u[6 : 6 + UT_U64_WORDS], n)
            validate_graph(cur_adj, n)
            ex_ks = count_cliques_exact(cur_adj, n, s_k)
            ex_kt = count_cliques_exact(comp_adj(cur_adj, n), n, t_k)
            assert (ex_ks, ex_kt, w_s * ex_ks + w_t * ex_kt) == (cur_ks, cur_kt, cur_E), (
                f"Delta drift on warp {warp_gid} ridx={ridx}: got {(ex_ks, ex_kt)} != {(cur_ks, cur_kt)}"
            )
            clones_observed += (u[36] >> 32) & MASK32
            warps_audited += 1

    # 3. 2-chunk R(5,6)>=59 orphan & tamper rejection checks!
    tgt58 = const_data["targets"][2]
    adj58 = unpack_upper_tri26(const_data["seeds"][2][0]["upper_tri"], 58)
    sd58 = const_data["seeds"][2][0]
    pair58 = make_ramsey_records(cfg0, 999, tgt58, sd58["init_ks"], sd58["init_kt"], sd58["init_E"], 0, 0, 0, 1, 2, adj58)
    assert len(pair58) == 2 and pair58[0]["kind_id"] == R5_KIND_RAMSEY_CHUNK0 and pair58[1]["kind_id"] == R5_KIND_RAMSEY_CHUNK1
    v_ok, e_ok = verify_batch_records(pair58, const_data)
    assert len(v_ok) == 1 and not e_ok

    # Orphan chunk 0 -> MUST fail closed
    _, e_o0 = verify_batch_records([pair58[0]], const_data)
    assert len(e_o0) == 1 and "pair_orphan" in e_o0[0]

    # Orphan chunk 1 -> MUST fail closed
    _, e_o1 = verify_batch_records([pair58[1]], const_data)
    assert len(e_o1) == 1 and "pair_orphan" in e_o1[0]

    # 1-bit tamper in Chunk 1 (`ut[19]`) -> MUST fail sig verification
    tampered_c1 = dict(pair58[1], payload_u64=list(pair58[1]["payload_u64"]))
    tampered_c1["payload_u64"][4] ^= 1
    _, e_t1 = verify_batch_records([pair58[0], tampered_c1], const_data)
    assert len(e_t1) == 1 and "ramsey_sig_mismatch" in e_t1[0]

    # Nonzero trailing padding in Chunk 1 (`payload_u64[15]`) -> MUST fail
    pad_c1 = dict(pair58[1], payload_u64=list(pair58[1]["payload_u64"]))
    pad_c1["payload_u64"][15] = 1
    _, e_p1 = verify_batch_records([pair58[0], pad_c1], const_data)
    assert len(e_p1) == 1 and "pair_chunk1_nonzero_pad" in e_p1[0]

    # 4. `.r2q` round-trip write & BLAKE3 verify
    with tempfile.TemporaryDirectory() as td:
        qpath = Path(td).joinpath("batch_test_0001.r2q")
        write_r2q_file(
            qpath,
            hunt_id=R5_HUNT_ID_RAMSEY,
            slot_id=0,
            stream_idx=0,
            seed_u64=cfg0["seed_u64"],
            batch_seq=1,
            work_offset=0,
            kernel_wall_ns=123456,
            dispatch_start_ns=0,
            dispatch_end_ns=123456,
            hsaco_blake3=bytes.fromhex("55" * 32),
            stats={
                "evals_completed": 100,
                "hits_total": 1,
                "records_emitted": 2,
                "digest_xor_lo": 0x1111,
                "digest_xor_hi": 0x2222,
                "metric_a": 50,
                "metric_b": 0,
                "error_code": 0,
            },
            records=pair58,
        )
        hdr_r, st_r, recs_r, _ = read_and_verify_r2q_file(qpath)
        assert hdr_r["hunt_id"] == R5_HUNT_ID_RAMSEY and len(recs_r) == 2 and st_r["records_emitted"] == 2
        v_r, e_r = verify_batch_records(recs_r, const_data)
        assert len(v_r) == 1 and not e_r and v_r[0][1]["n"] == 58

    return {
        "schema": "r5_ramsey_wr_replay_selftest_v1",
        "verdict": "PASS",
        "targets_verified": N_TARGETS,
        "warps_audited_zero_delta_drift": warps_audited,
        "elite_clones_observed": clones_observed,
        "two_chunk_r56_verified": two_chunk_verified,
        "two_chunk_orphan_and_tamper_rejected": True,
        "r2q_roundtrip_blake3_ok": True,
        "best_E_by_ridx": {str(k): int(v) for k, v in sorted(all_best_E.items())},
        "total_batch_records_checked": total_batch_recs,
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description="Round-5 Slot-0 Bit-Exact CPU Replay (`hunts_r5/ramsey_wr`).")
    ap.add_argument("--const-file", "--const-bin", dest="const_file", type=Path, default=DEFAULT_CONST_BIN)
    ap.add_argument("--cpu-self-test", action="store_true")
    args = ap.parse_args(argv)

    if args.cpu_self_test:
        res = run_cpu_self_test(args.const_file)
        print(json.dumps(res, indent=2))
        return 0 if res["verdict"] == "PASS" else 1

    ap.print_help()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
