"""100% Bit-Exact Pure-Integer CPU Reference Replay & Witness Verifier for Round-4 Slot 2 (`comb_ckt`).

Mirrors `hunts_r3/comb_ckt/r3_comb_ckt.hip` (`r2_init_state` and `r2_step_batch`) bit-for-bit
in pure integer arithmetic (ZERO floats, ZERO `/` float division, ZERO `math`/`random` float APIs).

Round-4 Upgrades:
  * 512-byte persistent warp slots (`ARENA_SLOT_BYTES = 512`, `64 x u64`) with persistent
    Ramsey `best_ut[19]` + untouched batch-1 baseline emission BEFORE hot SA (ZERO regression!).
  * Period-40 wide-gap Ramsey schedule (90% open wide-gap targets: `R(4,7)` 40%, `R(4,6)` 25%,
    `R(3,10)` 12.5%, `R(3,11)` 12.5%, `R(4,5)` cal 5%, `R(5,5)` 5%) with unified 32-lane
    steepest-32 flips, O(1) triangle-preserving filtering/penalties for `s=3`, exact 32-lane
    vertex-shared 2-edge swaps, and circulant / 2-block-circulant orbit flips.
  * ALL 9/9 S-Box targets seeded with verified 0-error SLPs + untouched batch-1 baselines,
    ALL 32 lanes active across every S-Box track (ZERO idle lanes!), real expanded-basis
    BP / RNBP / A1 / A2 linear cancellation (`U`, `D`, `B`), persistent multi-batch AES full
    rewrite with self-contained `mode_tag = 4` diff packing, and 2-gate peephole rewrites.
  * `--cpu-self-test`: pure CPU-only verification of all 6/6 Ramsey + 9/9 S-Box targets,
    Ramsey non-regression & move delta invariants, and AES linear-layer splice + diff packing.
  * `--smoke-test`: live RX 7900 XTX bit-exact GPU==CPU replay test via `gpu_runtime.GpuSlotLease`.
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
from build_const_r3_comb import (  # noqa: E402
    CONST_MAGIC,
    CONST_TOTAL_BYTES,
    CONST_VERSION,
    DEFAULT_CONST_BIN,
    MASK16,
    MASK32,
    MASK64,
    OP_AND,
    OP_XNOR,
    OP_XOR,
    assemble_aes_from_linear_layers,
    build_aes_113_const,
    comp_adj,
    count_cliques_exact,
    eval_slp_256,
    eval_slp_64,
    pack_gate_u16,
    pack_upper_tri,
    parse_r3_comb_const,
    sm64_mix,
    unpack_gate_u16,
    unpack_upper_tri,
)

# Frozen R2_ABI_V1 constants (hunts_r2/native/r2_abi.h)
R2_ABI_MAGIC: int = 0x3156494241325200
R2_QUEUE_FILE_MAGIC: int = 0x3156513252424200
R3_HUNT_ID_COMB: int = 3
R3_KIND_RAMSEY: int = 1
R3_KIND_SBOX: int = 2
R2_PAYLOAD_U64_COUNT: int = 24
MAX_EMIT_PER_BATCH: int = 64
ARENA_SLOT_BYTES: int = 512

DEFAULT_HSACO_PATH: Path = Path(r"E:\math-big-bang-v2\hunts_r3\hsaco\r3_comb_ckt.hsaco")

# ---------------------------------------------------------------------------
# Struct Packing / Unpacking (`R2_ABI_V1`)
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
# Pure-Integer Bit-Exact Mirror Helpers Matching Round-4 `r3_comb_ckt.hip`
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


def _sched_ramsey_ridx(wg_a: int) -> int:
    m = _mod_u32_small(wg_a, 40)
    if m < 6:
        return m
    if m == 38:
        return 0
    if m == 39:
        return 2
    k = m - 6
    if k < 15:
        return 4
    if k < 24:
        return 1
    if k < 28:
        return 3
    return 5


def _sched_sbox_target(wg_b: int) -> Tuple[int, int]:
    if wg_b < 10:
        if wg_b == 0:
            return (0, 0)
        if wg_b == 1:
            return (0, 1)
        if wg_b < 6:
            return (1, wg_b - 2)
        return (2, wg_b - 6)
    m = (wg_b - 10) & 15
    if m < 5:
        return (0, 0)
    if m < 8:
        return (0, 1)
    if m < 12:
        return (1, m - 8)
    return (2, m - 12)


def _ramsey_hash_ut(ridx: int, ut19: Sequence[int]) -> Tuple[int, int]:
    h0 = (0x52414D5345593031 ^ ((ridx & MASK64) << 48)) & MASK64
    h1 = (0x9E3779B97F4A7C15 ^ (((ridx & MASK64) * 0xBF58476D1CE4E5B9) & MASK64)) & MASK64
    for k in range(19):
        uk = ut19[k] & MASK64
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
    """Bit-exact mirror of GPU `count_k_lds_capped` (`iters_box[0]` = remaining DFS budget)."""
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
    """Bit-exact 32-lane mirror of GPU `count_full_w32` (`k <= 7`, 8192 iters/lane cap)."""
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


def _count_full_exact(adj: Sequence[int], n: int, k: int, mask_n: int, is_comp: int) -> int:
    total = 0
    for v0 in range(0, n - k + 1):
        hi_mask = mask_n & ~((1 << (v0 + 1)) - 1)
        sub0 = _get_nbr_mask(adj, v0, mask_n, is_comp) & hi_mask
        if sub0.bit_count() >= k - 1:
            total += _count_k_mask(adj, sub0, k - 1, mask_n, is_comp)
    return total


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
        a = wires[u]
        b = wires[v]
        if op == OP_AND:
            wires[n_in + g] = a & b
        elif op == OP_XNOR:
            wires[n_in + g] = (a ^ b) ^ MASK64
        else:
            wires[n_in + g] = a ^ b
    err = 0
    for o in range(n_out):
        got = wires[out_w[o]]
        exp = target_tt[o][chunk_id] if stride4 else target_tt[o]
        err += (got ^ exp).bit_count()
    return err


def _extract_tt2_aes(tt_row4: Sequence[int], ps: int) -> int:
    if ps == 0:
        return ((tt_row4[0] >> 0) & 1) | (((tt_row4[1] >> 26) & 1) << 1)
    if ps == 1:
        return ((tt_row4[2] >> 37) & 1) | (((tt_row4[3] >> 63) & 1) << 1)
    if ps == 2:
        return ((tt_row4[0] >> 27) & 1) | (((tt_row4[1] >> 35) & 1) << 1)
    return ((tt_row4[2] >> 39) & 1) | (((tt_row4[3] >> 44) & 1) << 1)


def _extract_tt2_s6(tt64: int, ps: int) -> int:
    if ps == 0:
        return ((tt64 >> 0) & 1) | (((tt64 >> 21) & 1) << 1)
    if ps == 1:
        return ((tt64 >> 42) & 1) | (((tt64 >> 63) & 1) << 1)
    if ps == 2:
        return ((tt64 >> 7) & 1) | (((tt64 >> 26) & 1) << 1)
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
    if is_aes:
        pairs = ((0x00, 0x5A), (0xA5, 0xFF), (0x1B, 0x63), (0xA7, 0xEC))
    else:
        pairs = ((0x00, 0x15), (0x2A, 0x3F), (0x07, 0x1A), (0x25, 0x38))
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
        if op == OP_AND:
            w[n_in + g] = a & b
        elif op == OP_XNOR:
            w[n_in + g] = (a ^ b) ^ 3
        else:
            w[n_in + g] = a ^ b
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


def _make_ramsey_record(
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
) -> Dict[str, Any]:
    n = tgt["n"]
    ut = pack_upper_tri(adj, n)
    degs = [row.bit_count() for row in adj]
    edge_cnt = sum(degs) // 2
    min_deg = min(degs)
    max_deg = max(degs)
    slo, shi = _ramsey_hash_ut(tgt["ridx"], ut)
    clamped_E = min(cur_E, 1000000)
    pay = [0] * 24
    pay[0] = (
        tgt["ridx"]
        | (n << 8)
        | (tgt["s"] << 16)
        | (tgt["t"] << 24)
        | ((cur_ks & 0xFFFF) << 32)
        | ((cur_kt & 0xFFFF) << 48)
    )
    pay[1] = (
        (step_cnt & MASK32)
        | ((seed_idx & 0xFFFF) << 32)
        | ((temp_idx & 0xFF) << 48)
        | ((tgt["w_s"] & 0xF) << 56)
        | ((tgt["w_t"] & 0xF) << 60)
    )
    pay[2] = init_rng & MASK64
    pay[3] = cur_rng & MASK64
    for k in range(19):
        pay[4 + k] = ut[k] & MASK64
    pay[23] = (
        (cur_E & MASK32)
        | ((edge_cnt & 0xFFFF) << 32)
        | ((min_deg & 0xFF) << 48)
        | ((max_deg & 0xFF) << 56)
    )
    return {
        "seed_u64": cfg["seed_u64"] & MASK64,
        "batch_seq": cfg["batch_seq"] & MASK64,
        "work_id": work_id & MASK64,
        "hunt_id": R3_HUNT_ID_COMB,
        "kind_id": R3_KIND_RAMSEY,
        "score_q16": (1000000 - clamped_E) << 16,
        "secondary_metric": cur_E,
        "sig_lo": slo,
        "sig_hi": shi,
        "payload_u64": pay,
    }


def _make_sbox_record(
    cfg: Dict[str, Any],
    work_id: int,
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
        cidx
        | (sub_id << 8)
        | (mode_tag << 16)
        | (n_in << 24)
        | (n_out << 32)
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
    shi = sm64_mix(pay[1] ^ 0x53424F5852333031)
    for k in range(4, 24):
        slo = sm64_mix(slo ^ pay[k])
        shi = sm64_mix((shi + pay[k] + 0x9E3779B97F4A7C15) & MASK64)
    sc_raw = (16777216 - (live_ands << 12) - live_gates) if err_cnt == 0 else max(0, 1024 - err_cnt)
    return {
        "seed_u64": cfg["seed_u64"] & MASK64,
        "batch_seq": cfg["batch_seq"] & MASK64,
        "work_id": work_id & MASK64,
        "hunt_id": R3_HUNT_ID_COMB,
        "kind_id": R3_KIND_SBOX,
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
        | (mode_tag << 16)
        | (8 << 24)
        | (8 << 32)
        | ((ng & 0xFF) << 40)
        | ((lg & 0xFF) << 48)
        | ((la & 0xFF) << 56)
    )
    pay[1] = (diff_cnt & MASK32) << 32
    pay[2] = traj_seed & MASK64
    owp = 0
    for o in range(8):
        owp |= (out_w[o] & 0xFF) << (o << 3)
    pay[3] = owp
    slo = sm64_mix(pay[0] ^ pay[2] ^ pay[3])
    shi = sm64_mix(pay[1] ^ 0x53424F5852333031)
    for k in range(4, 24):
        slo = sm64_mix(slo ^ pay[k])
        shi = sm64_mix((shi + pay[k] + 0x9E3779B97F4A7C15) & MASK64)
    sc_raw = 16777216 - (la << 12) - lg
    return {
        "seed_u64": cfg["seed_u64"] & MASK64,
        "batch_seq": cfg["batch_seq"] & MASK64,
        "work_id": work_id & MASK64,
        "hunt_id": R3_HUNT_ID_COMB,
        "kind_id": R3_KIND_SBOX,
        "score_q16": sc_raw << 8,
        "secondary_metric": (la << 16) | lg,
        "sig_lo": slo,
        "sig_hi": shi,
        "payload_u64": pay,
    }


# ---------------------------------------------------------------------------
# Bit-Exact CPU Mirrors of Round-4 `r2_init_state` and `r2_step_batch`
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

    for wgid in range(grid_blocks):
        for wid in range(n_warps):
            warp_gid = wgid * n_warps + wid
            u = [0] * 64
            if (wgid & 1) == 0:
                wg_a = wgid >> 1
                ridx = _sched_ramsey_ridx(wg_a)
                rng = sm64_mix(seed_u64 ^ 0x52414D335F494E49 ^ ((warp_gid * 0x9E3779B97F4A7C15) & MASK64))
                rng, d0 = _sm64_next(rng)
                rng, d1 = _sm64_next(rng)
                is_base = 1 if (wg_a < 6 and wid == 0) else 0
                seed_idx = 0 if is_base else (d0 & 7)
                temp_idx = (warp_gid ^ (d1 >> 16)) & 15
                walker_mode = 1 if wid >= 6 else 0
                sd = const_data["ramsey_seeds"][ridx][seed_idx]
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
                for k in range(19):
                    ut_k = sd["upper_tri"][k] & MASK64
                    u[6 + k] = ut_k
                    u[32 + k] = ut_k
                u[29] = 0xFFFF << 16
                slo, _ = _ramsey_hash_ut(ridx, u[6:25])
                u[30] = slo
                u[31] = sd["init_ks"] | (sd["init_kt"] << 32)
                u[51] = (seed_idx << 32) | (temp_idx << 48)
            else:
                wg_b = wgid >> 1
                cidx, sub_id = _sched_sbox_target(wg_b)
                rng = sm64_mix(seed_u64 ^ 0x53424F585F494E49 ^ ((warp_gid * 0x9E3779B97F4A7C15) & MASK64))
                rng, d0 = _sm64_next(rng)
                temp_idx = (warp_gid ^ (d0 >> 16)) & 15
                is_base = 1 if (1 <= wg_b <= 9 and wid == 0) else 0
                u[0] = rng
                u[1] = sm64_mix(rng ^ 0xA5A5A5A55A5A5A5A)
                u[2] = cidx | (sub_id << 32)
                if cidx == 0 and sub_id == 0:
                    aes = const_data["aes"]
                    u[27] = aes["u_n_gates"] | (aes["d_n_gates"] << 16) | (aes["b_n_gates"] << 32)
                    u[5] = (temp_idx & 15) << 40
                elif cidx == 0 and sub_id == 1:
                    aes = const_data["aes"]
                    ng = aes["seed_n_gates"]
                    na = aes["seed_n_and"]
                    bm = (na << 8) | ng
                    owp = 0
                    for o in range(8):
                        owp |= (aes["seed_out_wires"][o] & 0xFF) << (o << 3)
                    u[6] = owp
                    for g in range(ng):
                        u[7 + (g >> 2)] |= (aes["seed_gates"][g] & 0xFFFF) << ((g & 3) << 4)
                    u[3] = na << 32
                    u[4] = ng | (bm << 32)
                    flags = (is_base & 1) | ((temp_idx & 15) << 8)
                    u[5] = flags << 32
                elif cidx == 1:
                    t4 = const_data["sbox4"][sub_id]
                    ng = 24
                    sng = t4["seed_n_gates"]
                    sna = t4["seed_n_and"]
                    pad_pk = pack_gate_u16(OP_XOR, 0, 1)
                    for g in range(ng):
                        pk = (t4["seed_gates"][g] & 0xFFFF) if g < sng else pad_pk
                        u[7 + (g >> 2)] |= pk << ((g & 3) << 4)
                        u[32 + (g >> 2)] |= pk << ((g & 3) << 4)
                    owp = (
                        t4["seed_out_wires"][0]
                        | (t4["seed_out_wires"][1] << 8)
                        | (t4["seed_out_wires"][2] << 16)
                        | (t4["seed_out_wires"][3] << 24)
                    )
                    u[6] = owp
                    u[38] = owp
                    bm = (sna << 8) | sng
                    u[3] = sna << 32
                    u[4] = sng | (bm << 32)
                    flags = (is_base & 1) | ((temp_idx & 15) << 8)
                    u[5] = flags << 32
                    u[0] = rng
                else:
                    t6 = const_data["sbox6"][sub_id]
                    sng = t6["seed_n_gates"]
                    ng = sng if sub_id == 0 else 24
                    sna = t6["seed_n_and"]
                    pad_pk = pack_gate_u16(OP_XOR, 0, 1)
                    for g in range(ng):
                        pk = (t6["seed_gates"][g] & 0xFFFF) if g < sng else pad_pk
                        u[7 + (g >> 2)] |= pk << ((g & 3) << 4)
                    owp = 0
                    for o in range(6):
                        owp |= (t6["seed_out_wires"][o] & 0xFF) << (o << 3)
                    u[6] = owp
                    bm = (sna << 8) | sng
                    u[3] = sna << 32
                    u[4] = sng | (bm << 32)
                    flags = (is_base & 1) | ((temp_idx & 15) << 8)
                    u[5] = flags << 32
                    u[0] = rng
            struct.pack_into("<64Q", arena, warp_gid * ARENA_SLOT_BYTES, *(x & MASK64 for x in u))
            stats["evals_completed"] += 1
            stats["digest_xor_lo"] ^= u[0] & MASK64
            stats["digest_xor_hi"] ^= sm64_mix((u[2] & MASK64) ^ warp_gid)
    return arena, stats


def _cpu_step_ramsey_warp(
    u: List[int],
    const_data: Dict[str, Any],
    cfg: Dict[str, Any],
    warp_gid: int,
    out_records: List[Dict[str, Any]],
    emit_cap: int,
) -> Tuple[int, int, int, int, int]:
    ridx = u[2] & MASK32
    tgt = const_data["ramsey_targets"][ridx]
    n = tgt["n"]
    s_k = tgt["s"]
    t_k = tgt["t"]
    w_s = tgt["w_s"]
    w_t = tgt["w_t"]
    d_min = tgt["d_min"]
    d_max = tgt["d_max"]
    mask_n = tgt["mask_n"]
    exp_lut = const_data["exp_lut"]

    adj = unpack_upper_tri(u[6:25], n)
    tabu = [0] * 16
    for ln in range(16):
        tabu[ln] = (u[25 + (ln >> 2)] >> ((ln & 3) << 4)) & 0xFFFF

    rng = u[0]
    cur_ks = (u[2] >> 32) & MASK32
    cur_kt = u[3] & MASK32
    cur_E = (u[3] >> 32) & MASK32
    best_E = u[4] & MASK32
    step_cnt = (u[4] >> 32) & MASK32
    no_imp = u[5] & MASK32
    flags = (u[5] >> 32) & MASK32
    meta29 = u[29] & MASK32

    evals = 0
    hits = 0
    emit_bits = 0

    n_steps = int(cfg["inner_iters"]) * tgt["steps_per_iter"]
    if cfg["batch_seq"] == 1 and ((flags >> 16) & 1) == 1:
        flags &= ~(1 << 16)
        emit_bits = 1
        n_steps = 0

    for _ in range(n_steps):
        rng, step_draw = _sm64_next(rng)
        accept = 0
        temp_idx = (flags >> 8) & 15
        walker_mode = (flags >> 12) & 3
        move_mode = 0
        if t_k <= 7 and walker_mode == 1 and (step_cnt & 31) == 15:
            move_mode = 2
        elif t_k <= 7 and (step_cnt & 3) == 3:
            move_mode = 1

        if move_mode == 2:
            orb_type = step_draw & 3
            half_n = n >> 1
            hb = half_n >> 1
            d1 = 1
            d2 = 0
            is_two_orb = (step_draw >> 4) & 1
            if orb_type == 0:
                d1 = 1 + _mod_u32_small((step_draw >> 8) & 0xFFFF, half_n)
                if is_two_orb and half_n > 1:
                    dr = 1 + _mod_u32_small((step_draw >> 24) & 0xFFFF, half_n - 1)
                    d2 = (dr + 1) if dr >= d1 else dr
            elif orb_type <= 2 and hb >= 1:
                d1 = 1 + _mod_u32_small((step_draw >> 8) & 0xFFFF, hb)
                if is_two_orb and hb > 1:
                    dr = 1 + _mod_u32_small((step_draw >> 24) & 0xFFFF, hb - 1)
                    d2 = (dr + 1) if dr >= d1 else dr
            else:
                orb_type = 3
                d1 = _mod_u32_small((step_draw >> 8) & 0xFFFF, half_n)
                if is_two_orb and half_n > 1:
                    dr = _mod_u32_small((step_draw >> 24) & 0xFFFF, half_n - 1)
                    d2 = (dr + 1) if dr >= d1 else dr
            has_d2 = 1 if (d2 != 0 or (orb_type == 3 and is_two_orb and half_n > 1)) else 0
            _toggle_ramsey_orbit(adj, n, orb_type, d1)
            if has_d2:
                _toggle_ramsey_orbit(adj, n, orb_type, d2)

            bad_deg = 0
            for vi in range(n):
                dv = adj[vi].bit_count()
                if dv < d_min or dv > d_max:
                    bad_deg += 1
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
                    new_E = (w_s * new_ks + w_t * new_kt) & MASK32
                    dE = new_E - cur_E
                    if dE <= 0:
                        orb_accept = 1
                    else:
                        d_cl = 63 if dE > 63 else dE
                        if ((step_draw >> 48) & 0xFFFF) < exp_lut[temp_idx][d_cl]:
                            orb_accept = 1
            if orb_accept:
                accept = 1
                cur_ks = new_ks
                cur_kt = new_kt
                cur_E = (w_s * cur_ks + w_t * cur_kt) & MASK32
            else:
                if has_d2:
                    _toggle_ramsey_orbit(adj, n, orb_type, d2)
                _toggle_ramsey_orbit(adj, n, orb_type, d1)

        elif move_mode == 1:
            best_k = MASK64
            best_l = 0
            win_swap: Optional[Tuple[int, int, int, int, int, int]] = None
            for ln in range(32):
                ld = sm64_mix(step_draw ^ ((ln * 0x9E3779B97F4A7C15) & MASK64) ^ 0x52414D5357415032)
                cu = _mod_u32_small(ld & 0xFFFF, n)
                au = adj[cu]
                non_u = (~au) & mask_n & ~(1 << cu)
                du = au.bit_count()
                nu_cnt = non_u.bit_count()
                if du > 0 and nu_cnt > 0:
                    cv = _nth_set_bit64(au, _mod_u32_small((ld >> 16) & 0xFFFF, du))
                    cw = _nth_set_bit64(non_u, _mod_u32_small((ld >> 32) & 0xFFFF, nu_cnt))
                    dv = adj[cv].bit_count()
                    dw = adj[cw].bit_count()
                    if dv > d_min and dw < d_max:
                        au2 = au ^ (1 << cv)
                        if s_k == 3:
                            dks1 = (au & adj[cv]).bit_count()
                            dks2 = (au2 & adj[cw]).bit_count()
                        else:
                            dks1 = _count_k_mask(adj, au & adj[cv], s_k - 2, mask_n, 0)
                            dks2 = _count_k_mask(adj, au2 & adj[cw], s_k - 2, mask_n, 0)
                        delta_ks = dks2 - dks1
                        tri_forbid = 1 if (s_k == 3 and cur_ks == 0 and delta_ks > 0 and (step_cnt & 15) != 15) else 0
                        if not tri_forbid:
                            m1 = (~(au | adj[cv])) & mask_n & ~(1 << cu) & ~(1 << cv)
                            m2 = (~(au2 | adj[cw])) & mask_n & ~(1 << cu) & ~(1 << cw)
                            dkt1 = _count_k_mask(adj, m1, t_k - 2, mask_n, 1)
                            dkt2 = _count_k_mask(adj, m2, t_k - 2, mask_n, 1)
                            delta_kt = dkt1 - dkt2
                            dE = w_s * delta_ks + w_t * delta_kt
                            pen = (32 * delta_ks) if (s_k == 3 and cur_ks <= 8 and delta_ks > 0) else 0
                            biased = ((dE + 1048576) & MASK32) + pen
                            ck = ((biased & MASK32) << 32) | ((sm64_mix(ld) >> 32) & MASK32)
                            if ck < best_k or (ck == best_k and ln < best_l):
                                best_k = ck
                                best_l = ln
                                win_swap = (cu, cv, cw, delta_ks, delta_kt, dE)
            evals += 32
            if win_swap is not None:
                wu, wv, ww, wdks, wdkt, wdE = win_swap
                if wdE <= 0:
                    accept = 1
                else:
                    d_cl = 63 if wdE > 63 else wdE
                    if ((step_draw >> 48) & 0xFFFF) < exp_lut[temp_idx][d_cl]:
                        accept = 1
                if accept:
                    th = meta29 & 0xFFFF
                    adj[wu] ^= (1 << wv) | (1 << ww)
                    adj[wv] ^= 1 << wu
                    adj[ww] ^= 1 << wu
                    a1, b1 = (wu, wv) if wu < wv else (wv, wu)
                    tabu[th & 15] = (a1 & 0xFF) | ((b1 & 0xFF) << 8)
                    meta29 = (meta29 & 0xFFFF0000) | ((th + 1) & 0xFFFF)
                    cur_ks = (cur_ks + wdks) & MASK32
                    cur_kt = (cur_kt + wdkt) & MASK32
                    cur_E = (w_s * cur_ks + w_t * cur_kt) & MASK32

        else:
            best_k = MASK64
            best_l = 0
            win_flip: Optional[Tuple[int, int, int, int, int, int]] = None
            max_draw = 3 if (s_k == 3 and cur_ks == 0) else 1
            for ln in range(32):
                ld = sm64_mix(step_draw ^ ((ln * 0x9E3779B97F4A7C15) & MASK64) ^ 0x52414D4C414E4531)
                cu_f, cv_f, he_f, ok_f, dks_f = 0, 1, 0, 0, 0
                pd = ld
                for _tr in range(max_draw):
                    cu = _mod_u32_small(pd & 0xFFFF, n)
                    cvr = _mod_u32_small((pd >> 16) & 0xFFFF, n - 1)
                    cv = (cvr + 1) if cvr >= cu else cvr
                    if cu > cv:
                        cu, cv = cv, cu
                    au = adj[cu]
                    av = adj[cv]
                    he = (au >> cv) & 1
                    du = au.bit_count()
                    dv = av.bit_count()
                    ok = 1 if ((du > d_min and dv > d_min) if he else (du < d_max and dv < d_max)) else 0
                    cu_f, cv_f, he_f, ok_f = cu, cv, he, ok
                    if ok and s_k == 3:
                        dks_f = (au & av).bit_count()
                        if he or dks_f == 0:
                            break
                    elif ok:
                        break
                    pd = sm64_mix(pd ^ 0x9E3779B97F4A7C15)

                if ok_f:
                    tri_forbid = 1 if (s_k == 3 and cur_ks == 0 and (not he_f) and dks_f > 0 and (step_cnt & 15) != 15) else 0
                    if not tri_forbid:
                        ec = (cu_f & 0xFF) | ((cv_f & 0xFF) << 8)
                        is_tb = 1 if (ec in tabu) else 0
                        if s_k > 3:
                            dks_f = _count_k_mask(adj, adj[cu_f] & adj[cv_f], s_k - 2, mask_n, 0)
                        dkt_f = _count_k_mask(adj, (~(adj[cu_f] | adj[cv_f])) & mask_n & ~(1 << cu_f) & ~(1 << cv_f), t_k - 2, mask_n, 1)
                        dE = (w_t * dkt_f - w_s * dks_f) if he_f else (w_s * dks_f - w_t * dkt_f)
                        new_E = (cur_E + dE) & MASK32
                        pen = 64 if (is_tb and new_E >= best_E) else 0
                        if s_k == 3 and cur_ks <= 8 and (not he_f) and dks_f > 0:
                            pen += 32 * dks_f
                        biased = ((dE + 1048576) & MASK32) + pen
                        ck = ((biased & MASK32) << 32) | ((ld >> 32) & MASK32)
                        if ck < best_k or (ck == best_k and ln < best_l):
                            best_k = ck
                            best_l = ln
                            win_flip = (cu_f, cv_f, he_f, dks_f, dkt_f, dE)
            evals += 32
            if win_flip is not None:
                wu, wv, whe, wdks, wdkt, wdE = win_flip
                if wdE <= 0:
                    accept = 1
                else:
                    d_cl = 63 if wdE > 63 else wdE
                    if ((step_draw >> 48) & 0xFFFF) < exp_lut[temp_idx][d_cl]:
                        accept = 1
                if accept:
                    th = meta29 & 0xFFFF
                    adj[wu] ^= 1 << wv
                    adj[wv] ^= 1 << wu
                    tabu[th & 15] = (wu & 0xFF) | ((wv & 0xFF) << 8)
                    meta29 = (meta29 & 0xFFFF0000) | ((th + 1) & 0xFFFF)
                    if whe:
                        cur_ks = (cur_ks - wdks) & MASK32
                        cur_kt = (cur_kt + wdkt) & MASK32
                    else:
                        cur_ks = (cur_ks + wdks) & MASK32
                        cur_kt = (cur_kt - wdkt) & MASK32
                    cur_E = (w_s * cur_ks + w_t * cur_kt) & MASK32

        step_cnt = (step_cnt + 1) & MASK32
        if accept:
            if cur_E < best_E or cur_E == 0:
                strictly_new = 1 if cur_E < best_E else 0
                if strictly_new:
                    best_E = cur_E
                    no_imp = 0
                but = pack_upper_tri(adj, n)
                for k in range(19):
                    u[32 + k] = but[k]
                u[31] = cur_ks | (cur_kt << 32)
                u[51] = step_cnt | ((flags & 0xFF) << 32) | (((flags >> 8) & 15) << 48)
                last_e = (meta29 >> 16) & 0xFFFF
                cadence_ok = 1 if (last_e == 0xFFFF or cur_E <= 32 or cur_E + 8 <= last_e) else 0
                if cur_E == 0 or (strictly_new and cur_E <= tgt["emit_thresh_E"] and cadence_ok):
                    hits += 1
                    emit_bits |= 1
                    meta29 = (meta29 & 0xFFFF) | ((cur_E & 0xFFFF) << 16)
                    if cur_E == 0:
                        emit_bits |= 2
                        break
            else:
                no_imp += 1
        else:
            no_imp += 1

        if no_imp >= 2048:
            n_rs = (((flags >> 20) & 0xFFF) + 1) & 0xFFF
            rng, dr = _sm64_next(rng)
            n_sd = ((flags & 0xFF) + 1 + (dr & 7)) & 7
            n_tp = (((flags >> 8) & 15) + 1) & 15
            flags = (flags & 0x000FF000) | n_sd | (n_tp << 8) | (n_rs << 20)
            u[1] = rng
            sd = const_data["ramsey_seeds"][ridx][n_sd]
            cur_ks = sd["init_ks"]
            cur_kt = sd["init_kt"]
            cur_E = sd["init_E"]
            no_imp = 0
            adj = unpack_upper_tri(sd["upper_tri"], n)
            tabu = [0] * 16

    ut_cur = pack_upper_tri(adj, n)
    for k in range(19):
        u[6 + k] = ut_cur[k]

    if emit_bits & 1:
        cap_lim = emit_cap if (best_E == 0 or cfg["batch_seq"] == 1) else min(emit_cap, 16)
        if len(out_records) < cap_lim:
            best_adj = unpack_upper_tri(u[32:51], n)
            bks = u[31] & MASK32
            bkt = (u[31] >> 32) & MASK32
            bstep = u[51] & MASK32
            bseed = (u[51] >> 32) & 0xFFFF
            btemp = (u[51] >> 48) & 0xFFFF
            out_records.append(
                _make_ramsey_record(cfg, warp_gid, tgt, bks, bkt, best_E, bstep, bseed, btemp, u[1], rng, best_adj)
            )

    if emit_bits & 2:
        n_rs = (((flags >> 20) & 0xFFF) + 1) & 0xFFF
        rng, dr = _sm64_next(rng)
        n_sd = ((flags & 0xFF) + 1 + (dr & 3)) & 7
        n_tp = (((flags >> 8) & 15) + 3) & 15
        flags = (flags & 0x000FF000) | n_sd | (n_tp << 8) | (n_rs << 20)
        sd = const_data["ramsey_seeds"][ridx][n_sd]
        cur_ks = sd["init_ks"]
        cur_kt = sd["init_kt"]
        cur_E = sd["init_E"]
        best_E = sd["init_E"]
        meta29 = (meta29 & 0xFFFF) | (0xFFFF << 16)
        no_imp = 0
        u[1] = rng
        for k in range(19):
            u[6 + k] = sd["upper_tri"][k] & MASK64
            u[32 + k] = sd["upper_tri"][k] & MASK64
        u[31] = sd["init_ks"] | (sd["init_kt"] << 32)
        u[51] = step_cnt | (n_sd << 32) | (n_tp << 48)
        tabu = [0] * 16

    u[0] = rng
    u[2] = ridx | (cur_ks << 32)
    u[3] = cur_kt | (cur_E << 32)
    u[4] = best_E | (step_cnt << 32)
    u[5] = no_imp | (flags << 32)
    for q in range(4):
        u[25 + q] = (
            tabu[q * 4 + 0]
            | (tabu[q * 4 + 1] << 16)
            | (tabu[q * 4 + 2] << 32)
            | (tabu[q * 4 + 3] << 48)
        )
    u[29] = meta29 & MASK32
    slo, shi = _ramsey_hash_ut(ridx, u[6:25])
    u[30] = slo
    xlo = (slo ^ (best_E << 32)) & MASK64
    xhi = sm64_mix(rng ^ warp_gid ^ shi)
    ma = 1000000 - min(best_E, 1000000)
    return evals, hits, xlo, xhi, ma


def _lin_bloom_hash(val: int) -> int:
    return (val ^ (val >> 9)) & 511


def _lin_in_base(base_set: set, val: int) -> bool:
    return val in base_set


def _lin_in_base_xor2(base: Sequence[int], base_set: set, nb: int, val: int) -> bool:
    for k in range(nb):
        need = val ^ base[k]
        if need in base_set:
            for m in range(k + 1, nb):
                if base[m] == need:
                    return True
    return False


def _cpu_step_aes_linear_warp(
    u: List[int],
    const_data: Dict[str, Any],
    cfg: Dict[str, Any],
    warp_gid: int,
    warp_id: int,
    out_records: List[Dict[str, Any]],
    emit_cap: int,
) -> Tuple[int, int, int, int, int]:
    rng = u[0]
    step_cnt = u[5] & MASK32
    flags = (u[5] >> 32) & MASK32
    best_u = u[27] & 0xFFFF
    best_d = (u[27] >> 16) & 0xFFFF
    best_b = (u[27] >> 32) & 0xFFFF
    aes = const_data["aes"]

    evals = 0
    hits = 0
    n_trials = (int(cfg["inner_iters"]) + 15) >> 4
    if n_trials == 0:
        n_trials = 1

    for _ in range(n_trials):
        layer = _mod_u32_small(step_cnt + warp_id, 3)
        n_in = 8 if layer == 0 else (13 if layer == 1 else 18)
        n_tgt = 22 if layer == 0 else (6 if layer == 1 else 8)
        tgts = aes["u_targets"] if layer == 0 else (aes["d_targets"] if layer == 1 else aes["b_targets"])
        cur_best = best_u if layer == 0 else (best_d if layer == 1 else best_b)
        max_g = cur_best if cur_best < 44 else 44
        algo_mode = (warp_gid + step_cnt) & 3

        base = [1 << i for i in range(n_in)]
        base_set = set(base)
        base_idx = {val: idx for idx, val in enumerate(base)}
        rep = [tgts[ti] for ti in range(n_tgt)]
        dist = [max(0, tgts[ti].bit_count() - 1) for ti in range(n_tgt)]
        lgates: List[int] = []
        nb = n_in
        ng = 0
        rng, tr_rng = _sm64_next(rng)
        solved = 0

        for it in range(46):
            any_rem = 0
            d1_mask = 0
            for ti in range(n_tgt):
                d = dist[ti]
                if d > 0:
                    any_rem = 1
                if d == 1:
                    d1_mask |= 1 << ti
            if not any_rem:
                solved = 1
                break
            if ng >= max_g or nb >= 63:
                break

            pick_u, pick_v = 0, 1
            if d1_mask != 0:
                d1_cnt = d1_mask.bit_count()
                idx_sel = _mod_u32_small(sm64_mix(tr_rng ^ (it << 40)) & 0xFFFF, d1_cnt) if d1_cnt > 1 else 0
                d1_ti = _nth_set_bit64(d1_mask, idx_sel)
                rm = rep[d1_ti]
                pick_u = _ctz64(rm)
                pick_v = _ctz64(rm & (rm - 1))
            else:
                lane_best_k = [MASK64] * 32
                pair_idx = 0
                for i in range(nb):
                    bi = base[i]
                    bit_i = 1 << i
                    for j in range(i + 1, nb):
                        ln = pair_idx & 31
                        pair_idx += 1
                        w = bi ^ base[j]
                        if w != 0 and (w not in base_set):
                            pm = bit_i | (1 << j)
                            s1 = 0
                            s2 = 0
                            n_d1 = 0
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
                                elif d1 >= 3 and nb <= 34 and _lin_in_base_xor2(base, base_set, nb, rem):
                                    d1 = 2
                                if d1 >= 4:
                                    pc = rem.bit_count()
                                    if pc < d1:
                                        d1 = pc
                                if d1 == 1:
                                    n_d1 += 1
                                s1 += d1
                                s2 += d1 * d1
                            tie = sm64_mix(tr_rng ^ (it << 40) ^ (i << 16) ^ j) & 0x3FF
                            s2_cl = 4095 if s2 > 4095 else s2
                            if algo_mode == 0:
                                score = (s1 << 22) | ((4095 - s2_cl) << 10) | tie
                            elif algo_mode == 1:
                                score = (s1 << 22) | (tie << 12) | (4095 - s2_cl)
                            elif algo_mode == 2:
                                m2 = min(4095, s2 + (n_d1 << 3))
                                score = (s1 << 22) | ((4095 - m2) << 10) | tie
                            else:
                                m2 = min(4095, s2 + (n_d1 * 6) + (sh_cnt << 2))
                                score = (s1 << 22) | ((4095 - m2) << 10) | tie
                            ck = ((score & MASK32) << 32) | (i << 16) | j
                            if ck < lane_best_k[ln]:
                                lane_best_k[ln] = ck
                evals += pair_idx
                mk = MASK64
                for ln in range(32):
                    if lane_best_k[ln] < mk:
                        mk = lane_best_k[ln]
                if mk == MASK64:
                    break
                pick_u = (mk >> 16) & 0xFFFF
                pick_v = mk & 0xFFFF

            new_w = base[pick_u] ^ base[pick_v]
            new_idx = nb
            pm = (1 << pick_u) | (1 << pick_v)
            base.append(new_w)
            base_set.add(new_w)
            if new_w not in base_idx:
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
                        if k1 >= new_idx:
                            k1 = 255
                        if k1 != 255:
                            d0 = 1
                            cur_r = (1 << new_idx) | (1 << k1)
                        elif d0 > 2:
                            found2 = 0
                            for ka in range(new_idx):
                                kb = base_idx.get(rem ^ base[ka], 255)
                                if kb != 255 and ka < kb < new_idx:
                                    d0 = 2
                                    cur_r = (1 << new_idx) | (1 << ka) | (1 << kb)
                                    found2 = 1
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
                        cfg, warp_gid, 0, 0, 10 + layer, n_in, n_tgt, ng, ng, 0, 0,
                        tr_rng, step_cnt, [0] * 8, lgates, ng
                    )
                )

    u[0] = rng
    u[5] = step_cnt | (flags << 32)
    u[27] = best_u | (best_d << 16) | (best_b << 32)
    xlo = sm64_mix(u[27] ^ step_cnt)
    xhi = sm64_mix(rng ^ warp_gid)
    est_tot = best_u + 9 + best_d + 18 + 18 + best_b
    ma = 256 - min(est_tot, 255)
    return evals, hits, xlo, xhi, ma


def replay_aes_full_episode(
    const_data: Dict[str, Any],
    traj_seed: int,
    n_steps: int,
) -> Tuple[List[int], List[int], int, int]:
    """Legacy Round-3.5 fallback: reconstruct single-lane AES full-circuit episode."""
    aes = const_data["aes"]
    ng = aes["seed_n_gates"]
    gates = list(aes["seed_gates"])
    out_w = list(aes["seed_out_wires"])
    ep_rng = traj_seed & MASK64
    for _ in range(n_steps):
        ep_rng, d = _sm64_next(ep_rng)
        g = _mod_u32_small(d & 0xFFFF, ng)
        old_g = gates[g]
        op = old_g & 3
        gu = (old_g >> 2) & 127
        gv = (old_g >> 9) & 127
        avail = 8 + g
        mk = (d >> 16) & 3
        nu, nv, nop = gu, gv, op
        if mk == 0:
            nop = (OP_XNOR if ((d >> 24) & 1) else OP_XOR) if op == OP_AND else _mod_u32_small((d >> 24) & 0xFF, 3)
        elif mk == 1:
            nu = _mod_u32_small((d >> 24) & 0xFFFF, avail)
            if nu == nv:
                nu = (nu + 1) if (nu + 1 < avail) else 0
        elif mk == 2:
            nv = _mod_u32_small((d >> 24) & 0xFFFF, avail)
            if nv == nu:
                nv = (nv + 1) if (nv + 1 < avail) else 0
        else:
            if gu >= 8:
                pu = gates[gu - 8]
                nu = ((pu >> 2) & 127) if ((d >> 24) & 1) else ((pu >> 9) & 127)
                if nu == nv:
                    nu = (nu + 1) if (nu + 1 < avail) else 0
        if nu > nv:
            nu, nv = nv, nu
        gates[g] = pack_gate_u16(nop, nu, nv)
        err0 = _eval_slp_chunk64(8, ng, 8, 0, gates, out_w, aes["target_tt"], 1)
        if err0 == 0:
            err_rest = sum(_eval_slp_chunk64(8, ng, 8, ch, gates, out_w, aes["target_tt"], 1) for ch in range(1, 4))
            if err_rest != 0:
                gates[g] = old_g
        else:
            gates[g] = old_g
    lg, la = _count_live_slp(8, ng, 8, gates, out_w)
    return gates, out_w, lg, la


def _cpu_step_aes_full_warp(
    u: List[int],
    const_data: Dict[str, Any],
    cfg: Dict[str, Any],
    warp_gid: int,
    out_records: List[Dict[str, Any]],
    emit_cap: int,
) -> Tuple[int, int, int, int, int]:
    rng = u[0]
    cur_m = (((u[3] >> 32) & MASK32) << 8) | (u[4] & 0xFF)
    best_m = (u[4] >> 32) & MASK32
    step_cnt = u[5] & MASK32
    flags = (u[5] >> 32) & MASK32
    need_base = flags & 1
    aes = const_data["aes"]
    ng = aes["seed_n_gates"]
    gates = [(u[7 + (g >> 2)] >> ((g & 3) << 4)) & 0xFFFF for g in range(ng)]
    out_w = [(u[6] >> (o << 3)) & 0xFF for o in range(8)]

    evals = 0
    hits = 0
    do_emit = 0
    emit_mode = 0
    emit_lg = aes["seed_n_gates"]
    emit_la = aes["seed_n_and"]
    ep_steps = int(cfg["inner_iters"]) >> 2
    if ep_steps == 0:
        ep_steps = 1
    if ep_steps > 16:
        ep_steps = 16

    if cfg["batch_seq"] == 1 and need_base == 1:
        need_base = 0
        do_emit = 1
        emit_mode = 0
        ep_steps = 0
        hits += 1

    for _ in range(ep_steps):
        rng, sd = _sm64_next(rng)
        pass_lanes: List[Tuple[int, int, int, int, int]] = []
        for ln in range(32):
            ld = sm64_mix(sd ^ ((ln * 0x9E3779B97F4A7C15) & MASK64) ^ 0x41455346554C4C34)
            g1 = _mod_u32_small(ld & 0xFFFF, ng)
            g2 = 255
            old1 = gates[g1]
            op = old1 & 3
            gu = (old1 >> 2) & 127
            gv = (old1 >> 9) & 127
            avail = 8 + g1
            mk = (ld >> 16) & 3
            pk1 = old1
            pk2 = 0
            if mk == 0 and op != OP_AND:
                ch = gu if (gu >= 8 and (gates[gu - 8] & 3) != OP_AND) else (gv if (gv >= 8 and (gates[gv - 8] & 3) != OP_AND) else 0)
                other = gv if ch == gu else gu
                if ch >= 8 and other < ch:
                    cg = ch - 8
                    oldc = gates[cg]
                    cop = oldc & 3
                    cu = (oldc >> 2) & 127
                    cv = (oldc >> 9) & 127
                    a1 = cu if ((ld >> 24) & 1) else cv
                    b1 = other
                    c1 = cv if ((ld >> 24) & 1) else cu
                    if a1 != b1 and c1 != ch:
                        if a1 > b1:
                            a1, b1 = b1, a1
                        r_u, r_v = (ch, c1) if ch < c1 else (c1, ch)
                        g2 = cg
                        pk2 = pack_gate_u16(cop, a1, b1)
                        pk1 = pack_gate_u16(op, r_u, r_v)
            if pk1 == old1:
                nu, nv, nop = gu, gv, op
                if mk == 1:
                    nop = (OP_XNOR if ((ld >> 24) & 1) else OP_XOR) if op == OP_AND else _mod_u32_small((ld >> 24) & 0xFF, 3)
                elif mk == 2:
                    nu = _mod_u32_small((ld >> 24) & 0xFFFF, avail)
                    if nu == nv:
                        nu = (nu + 1) if (nu + 1 < avail) else 0
                else:
                    if gu >= 8 and ((ld >> 20) & 1):
                        pu = gates[gu - 8]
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

            if pk1 != old1 or g2 != 255:
                ok_p = True
                for ps in range(4):
                    if _eval_slp_pair2(8, ng, 8, gates, out_w, g1, pk1, g2, pk2, aes["target_tt"], 1, ps) != 0:
                        ok_p = False
                        break
                if ok_p:
                    pass_lanes.append((ln, g1, pk1, g2, pk2))
        evals += 32

        accepted_any = False
        for tries, (_wl, wg1, wpk1, wg2, wpk2) in enumerate(pass_lanes):
            if tries >= 4 or accepted_any:
                break
            sv1 = gates[wg1]
            sv2 = gates[wg2] if wg2 < ng else 0
            gates[wg1] = wpk1
            if wg2 < ng:
                gates[wg2] = wpk2
            err256 = sum(_eval_slp_chunk64(8, ng, 8, ch, gates, out_w, aes["target_tt"], 1) for ch in range(4))
            evals += 4
            keep = False
            if err256 == 0:
                dcnt = sum(1 for gi in range(ng) if gates[gi] != aes["seed_gates"][gi])
                lg, la = _count_live_slp(8, ng, 8, gates, out_w)
                met = (la << 8) | lg
                if dcnt <= 40 and met <= cur_m:
                    keep = True
                    cur_m = met
                    accepted_any = True
                    if met < best_m:
                        best_m = met
                        hits += 1
                        do_emit = 1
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
            _make_aes_full_record(cfg, warp_gid, emit_mode, ng, emit_lg, emit_la, rng, out_w, gates, aes["seed_gates"])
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
    exp_lut = const_data["exp_lut"]
    ng = 24
    gates = [(u[7 + (g >> 2)] >> ((g & 3) << 4)) & 0xFFFF for g in range(ng)]
    out_w = [(u[6] >> (o << 3)) & 0xFF for o in range(8)]

    rng = u[0]
    cur_err = u[3] & MASK32
    best_m = (u[4] >> 32) & MASK32
    step_cnt = u[5] & MASK32
    flags = (u[5] >> 32) & MASK32
    need_base = flags & 1
    temp_idx = (flags >> 8) & 15
    no_imp = (flags >> 20) & 0xFFF
    cur_E = (cur_err << 10) + (((best_m >> 8) & 0xFF) << 6) + (best_m & 0xFF)

    evals = 0
    hits = 0
    do_emit = 0
    emit_lg = t4["seed_n_gates"]
    emit_la = t4["seed_n_and"]
    emit_step = step_cnt
    n_steps = int(cfg["inner_iters"]) * 4

    if cfg["batch_seq"] == 1 and need_base == 1:
        need_base = 0
        do_emit = 1
        n_steps = 0
        hits += 1

    for _ in range(n_steps):
        rng, sd = _sm64_next(rng)
        best_k = MASK64
        best_l = 0
        win_info = (255, 0, 255, 0, 0, 0, 0)
        for ln in range(32):
            ld = sm64_mix(sd ^ ((ln * 0x9E3779B97F4A7C15) & MASK64) ^ 0x5342344C414E4531)
            w1, v1, w2, v2 = 255, 0, 255, 0
            if ln < 16:
                w1 = _mod_u32_small(ld & 0xFFFF, ng + 4)
                if w1 < ng:
                    avail = 4 + w1
                    gu = _mod_u32_small((ld >> 16) & 0xFFFF, avail)
                    vr = _mod_u32_small((ld >> 32) & 0xFFFF, avail - 1)
                    gv = (vr + 1) if vr >= gu else vr
                    if gu > gv:
                        gu, gv = gv, gu
                    op = _mod_u32_small((ld >> 48) & 0xFF, 3)
                    v1 = pack_gate_u16(op, gu, gv)
                else:
                    v1 = _mod_u32_small((ld >> 16) & 0xFFFF, 4 + ng)
            else:
                g1 = _mod_u32_small(ld & 0xFFFF, ng)
                old1 = gates[g1]
                op1 = old1 & 3
                u1 = (old1 >> 2) & 127
                vv1 = (old1 >> 9) & 127
                did_reassoc = 0
                if op1 != OP_AND and ((ld >> 16) & 1):
                    ch = u1 if (u1 >= 4 and (gates[u1 - 4] & 3) != OP_AND) else (vv1 if (vv1 >= 4 and (gates[vv1 - 4] & 3) != OP_AND) else 0)
                    other = vv1 if ch == u1 else u1
                    if ch >= 4 and other < ch:
                        cg = ch - 4
                        oc = gates[cg]
                        cu = (oc >> 2) & 127
                        cv = (oc >> 9) & 127
                        a = cu if ((ld >> 20) & 1) else cv
                        c = cv if ((ld >> 20) & 1) else cu
                        if a != other and c != ch:
                            na, nb_v = (a, other) if a < other else (other, a)
                            ru, rv = (ch, c) if ch < c else (c, ch)
                            w1, v1 = cg, pack_gate_u16(oc & 3, na, nb_v)
                            w2, v2 = g1, pack_gate_u16(op1, ru, rv)
                            did_reassoc = 1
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

            w = [0xAAAA, 0xCCCC, 0xF0F0, 0xFF00] + [0] * ng
            and_mask = 0
            for g in range(ng):
                pk = v1 if g == w1 else (v2 if g == w2 else gates[g])
                op = pk & 3
                gu = (pk >> 2) & 127
                gv = (pk >> 9) & 127
                a, b = w[gu], w[gv]
                if op == OP_AND:
                    r = a & b
                    and_mask |= 1 << g
                elif op == OP_XNOR:
                    r = (a ^ b) ^ 0xFFFF
                else:
                    r = a ^ b
                w[4 + g] = r
            e = 0
            live = 0
            for o in range(4):
                ow = v1 if w1 == ng + o else (v2 if w2 == ng + o else out_w[o])
                e += ((w[ow] ^ t4["target_tt"][o]) & 0xFFFF).bit_count()
                if ow >= 4:
                    live |= 1 << (ow - 4)
            for g in range(ng - 1, -1, -1):
                if (live >> g) & 1:
                    pk = v1 if g == w1 else (v2 if g == w2 else gates[g])
                    gu = (pk >> 2) & 127
                    gv = (pk >> 9) & 127
                    if gu >= 4:
                        live |= 1 << (gu - 4)
                    if gv >= 4:
                        live |= 1 << (gv - 4)
            lg = live.bit_count()
            la = (live & and_mask).bit_count()
            cand_E = (e << 10) + (la << 6) + lg
            key = (cand_E << 32) | ((ld >> 32) & MASK32)
            if key < best_k or (key == best_k and ln < best_l):
                best_k = key
                best_l = ln
                win_info = (w1, v1, w2, v2, e, la, lg)

        evals += 32
        win_E = best_k >> 32
        ww1, wv1, ww2, wv2, win_err, win_la, win_lg = win_info
        accept = 0
        if win_E <= cur_E:
            accept = 1
        else:
            dE = (win_E - cur_E) >> 8
            if dE == 0:
                dE = 1
            if dE > 63:
                dE = 63
            if ((sd >> 48) & 0xFFFF) < exp_lut[temp_idx][dE]:
                accept = 1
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
            met = (win_err << 16) | (win_la << 8) | win_lg
            if met < best_m:
                best_m = met
                no_imp = 0
                if win_err == 0:
                    hits += 1
                    do_emit = 1
                    emit_lg = win_lg
                    emit_la = win_la
                    emit_step = step_cnt
                    for q in range(6):
                        u[32 + q] = (
                            gates[q * 4 + 0]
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
            for g in range(ng):
                gates[g] = (u[32 + (g >> 2)] >> ((g & 3) << 4)) & 0xFFFF
            for o in range(4):
                out_w[o] = (u[38] >> (o << 3)) & 0xFF
            cur_err = 0
            cur_E = (((best_m >> 8) & 0xFF) << 6) + (best_m & 0xFF)

    if do_emit and len(out_records) < emit_cap:
        out_records.append(
            _make_sbox_record(
                cfg, warp_gid, 1, sub_id, 2, 4, 4, ng, emit_lg, emit_la, 0,
                rng, emit_step, out_w, gates, ng
            )
        )

    u[0] = rng
    u[3] = cur_err | (((best_m >> 8) & 0xFF) << 32)
    u[4] = (best_m & 0xFF) | (best_m << 32)
    nflags = (need_base & 1) | ((temp_idx & 15) << 8) | ((no_imp & 0xFFF) << 20)
    u[5] = step_cnt | (nflags << 32)
    u[6] = out_w[0] | (out_w[1] << 8) | (out_w[2] << 16) | (out_w[3] << 24)
    for q in range(6):
        u[7 + q] = (
            gates[q * 4 + 0]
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
    exp_lut = const_data["exp_lut"]
    n_in = 6
    n_out = t6["n_out"]
    is_gf64 = 1 if sub_id == 0 else 0
    ng = t6["seed_n_gates"] if is_gf64 else 24

    gates = [(u[7 + (g >> 2)] >> ((g & 3) << 4)) & 0xFFFF for g in range(ng)]
    out_w = [(u[6] >> (o << 3)) & 0xFF for o in range(8)]

    rng = u[0]
    cur_err = u[3] & MASK32
    cur_m = (((u[3] >> 32) & MASK32) << 8) | (u[4] & 0xFF)
    best_m = (u[4] >> 32) & MASK32
    step_cnt = u[5] & MASK32
    flags = (u[5] >> 32) & MASK32
    need_base = flags & 1
    temp_idx = (flags >> 8) & 15
    no_imp = (flags >> 20) & 0xFFF
    cur_E = (cur_err << 10) + (((best_m >> 8) & 0xFF) << 6) + (best_m & 0xFF)

    evals = 0
    hits = 0
    do_emit = 0
    emit_lg = t6["seed_n_gates"]
    emit_la = t6["seed_n_and"]
    gf64_steps = int(cfg["inner_iters"]) >> 2
    if gf64_steps == 0:
        gf64_steps = 1
    if gf64_steps > 16:
        gf64_steps = 16
    n_steps = gf64_steps if is_gf64 else (int(cfg["inner_iters"]) * 2)

    if cfg["batch_seq"] == 1 and need_base == 1:
        need_base = 0
        do_emit = 1
        n_steps = 0
        hits += 1

    if is_gf64:
        for _ in range(n_steps):
            rng, sd = _sm64_next(rng)
            pass_lanes: List[Tuple[int, int, int, int, int]] = []
            for ln in range(32):
                ld = sm64_mix(sd ^ ((ln * 0x9E3779B97F4A7C15) & MASK64) ^ 0x474636344C414E45)
                g1 = _mod_u32_small(ld & 0xFFFF, ng)
                g2 = 255
                old1 = gates[g1]
                op = old1 & 3
                gu = (old1 >> 2) & 127
                gv = (old1 >> 9) & 127
                avail = n_in + g1
                mk = (ld >> 16) & 3
                pk1 = old1
                pk2 = 0
                if mk == 0 and op != OP_AND:
                    ch = gu if (gu >= n_in and (gates[gu - n_in] & 3) != OP_AND) else (gv if (gv >= n_in and (gates[gv - n_in] & 3) != OP_AND) else 0)
                    other = gv if ch == gu else gu
                    if ch >= n_in and other < ch:
                        cg = ch - n_in
                        oc = gates[cg]
                        cu = (oc >> 2) & 127
                        cv = (oc >> 9) & 127
                        a1 = cu if ((ld >> 24) & 1) else cv
                        c1 = cv if ((ld >> 24) & 1) else cu
                        if a1 != other and c1 != ch:
                            na, nb_v = (a1, other) if a1 < other else (other, a1)
                            ru, rv = (ch, c1) if ch < c1 else (c1, ch)
                            g2 = cg
                            pk2 = pack_gate_u16(oc & 3, na, nb_v)
                            pk1 = pack_gate_u16(op, ru, rv)
                if pk1 == old1:
                    nu, nv, nop = gu, gv, op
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

                if pk1 != old1 or g2 != 255:
                    ok_p = True
                    for ps in range(4):
                        if _eval_slp_pair2(n_in, ng, n_out, gates, out_w, g1, pk1, g2, pk2, t6["target_tt"], 0, ps) != 0:
                            ok_p = False
                            break
                    if ok_p:
                        pass_lanes.append((ln, g1, pk1, g2, pk2))
            evals += 32

            accepted_any = False
            for tries, (_wl, wg1, wpk1, wg2, wpk2) in enumerate(pass_lanes):
                if tries >= 4 or accepted_any:
                    break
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
                            do_emit = 1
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
        pad_pk = pack_gate_u16(OP_XOR, 0, 1)
        for _ in range(n_steps):
            rng, sd = _sm64_next(rng)
            best_k = MASK64
            best_l = 0
            win_info = (0, 0, 0, 0, 0)
            for ln in range(32):
                ld = sm64_mix(sd ^ ((ln * 0x9E3779B97F4A7C15) & MASK64) ^ 0x53594D364C414E45)
                w1 = _mod_u32_small(ld & 0xFFFF, ng + 1)
                if w1 < ng:
                    avail = n_in + w1
                    gu = _mod_u32_small((ld >> 16) & 0xFFFF, avail)
                    vr = _mod_u32_small((ld >> 32) & 0xFFFF, avail - 1)
                    gv = (vr + 1) if vr >= gu else vr
                    if gu > gv:
                        gu, gv = gv, gu
                    op = _mod_u32_small((ld >> 48) & 0xFF, 3)
                    v1 = pack_gate_u16(op, gu, gv)
                else:
                    v1 = _mod_u32_small((ld >> 16) & 0xFFFF, n_in + ng)

                ow = v1 if w1 == ng else out_w[0]
                e = 0
                and_mask = 0
                for p in range(4):
                    w = [
                        0xAAAA,
                        0xCCCC,
                        0xF0F0,
                        0xFF00,
                        0xFFFF if (p & 1) else 0,
                        0xFFFF if (p & 2) else 0,
                    ] + [0] * ng
                    for g in range(ng):
                        pk = v1 if g == w1 else gates[g]
                        op = pk & 3
                        gu = (pk >> 2) & 127
                        gv = (pk >> 9) & 127
                        a, b = w[gu], w[gv]
                        if op == OP_AND:
                            r = a & b
                            if p == 0:
                                and_mask |= 1 << g
                        elif op == OP_XNOR:
                            r = (a ^ b) ^ 0xFFFF
                        else:
                            r = a ^ b
                        w[n_in + g] = r
                    exp16 = (tgt64 >> (p << 4)) & 0xFFFF
                    e += ((w[ow] ^ exp16) & 0xFFFF).bit_count()

                live = (1 << (ow - n_in)) if ow >= n_in else 0
                for g in range(ng - 1, -1, -1):
                    if (live >> g) & 1:
                        pk = v1 if g == w1 else gates[g]
                        gu = (pk >> 2) & 127
                        gv = (pk >> 9) & 127
                        if gu >= n_in:
                            live |= 1 << (gu - n_in)
                        if gv >= n_in:
                            live |= 1 << (gv - n_in)
                lg = live.bit_count()
                la = (live & and_mask).bit_count()
                cand_E = (e << 10) + (la << 6) + lg
                key = (cand_E << 32) | ((ld >> 32) & MASK32)
                if key < best_k or (key == best_k and ln < best_l):
                    best_k = key
                    best_l = ln
                    win_info = (w1, v1, e, la, lg)

            evals += 32
            win_E = best_k >> 32
            ww1, wv1, win_err, win_la, win_lg = win_info
            accept = 0
            if win_E <= cur_E:
                accept = 1
            else:
                dE = (win_E - cur_E) >> 8
                if dE == 0:
                    dE = 1
                if dE > 63:
                    dE = 63
                if ((sd >> 48) & 0xFFFF) < exp_lut[temp_idx][dE]:
                    accept = 1
            step_cnt = (step_cnt + 1) & MASK32

            if accept:
                if ww1 < ng:
                    gates[ww1] = wv1
                else:
                    out_w[0] = wv1
                cur_E = win_E
                cur_err = win_err
                met = (win_err << 16) | (win_la << 8) | win_lg
                if met < best_m:
                    best_m = met
                    no_imp = 0
                    if win_err == 0:
                        hits += 1
                        do_emit = 1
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
                sng = t6["seed_n_gates"]
                for g in range(ng):
                    gates[g] = (t6["seed_gates"][g] & 0xFFFF) if g < sng else pad_pk
                out_w[0] = t6["seed_out_wires"][0]
                cur_err = 0
                cur_E = (t6["seed_n_and"] << 6) + t6["seed_n_gates"]

    if do_emit and len(out_records) < emit_cap:
        out_records.append(
            _make_sbox_record(
                cfg, warp_gid, 2, sub_id, 3, n_in, n_out, ng, emit_lg, emit_la, 0,
                rng, step_cnt, out_w, gates, ng
            )
        )

    u[0] = rng
    save_la = ((cur_m >> 8) & 0xFF) if is_gf64 else ((best_m >> 8) & 0xFF)
    save_lg = (cur_m & 0xFF) if is_gf64 else (best_m & 0xFF)
    u[3] = cur_err | (save_la << 32)
    u[4] = save_lg | (best_m << 32)
    nflags = (need_base & 1) | ((temp_idx & 15) << 8) | ((no_imp & 0xFFF) << 20)
    u[5] = step_cnt | (nflags << 32)
    owp = 0
    for o in range(8):
        owp |= (out_w[o] & 0xFF) << (o << 3)
    u[6] = owp
    n_q = (ng + 3) >> 2
    for q in range(n_q):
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
            if (wgid & 1) == 0:
                ev, ht, xlo, xhi, ma = _cpu_step_ramsey_warp(u, const_data, cfg, warp_gid, out_records, emit_cap)
            else:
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
# Independent Candidate Witness Verifier (Used by `cert_r3_comb.py`)
# ---------------------------------------------------------------------------

_AES_BASE_LAYERS_CACHE: Optional[Dict[str, Any]] = None


def _get_aes_base_layers() -> Dict[str, Any]:
    global _AES_BASE_LAYERS_CACHE
    if _AES_BASE_LAYERS_CACHE is None:
        _AES_BASE_LAYERS_CACHE = build_aes_113_const()
    return _AES_BASE_LAYERS_CACHE


def verify_candidate_record(rec: Dict[str, Any], const_data: Dict[str, Any]) -> Tuple[bool, Dict[str, Any]]:
    """Independently verify any emitted `R2CandidateRecord` on CPU from scratch!"""
    if rec["hunt_id"] != R3_HUNT_ID_COMB:
        return False, {"reason": "bad_hunt_id"}
    kind = rec["kind_id"]
    pay = rec["payload_u64"]

    if kind == R3_KIND_RAMSEY:
        p0 = pay[0]
        ridx = p0 & 0xFF
        n = (p0 >> 8) & 0xFF
        s_k = (p0 >> 16) & 0xFF
        t_k = (p0 >> 24) & 0xFF
        ks_claim = (p0 >> 32) & 0xFFFF
        kt_claim = (p0 >> 48) & 0xFFFF
        if ridx >= 6:
            return False, {"reason": "bad_ridx"}
        tgt = const_data["ramsey_targets"][ridx]
        if n != tgt["n"] or s_k != tgt["s"] or t_k != tgt["t"]:
            return False, {"reason": "target_param_mismatch"}
        ut19 = pay[4:23]
        slo, shi = _ramsey_hash_ut(ridx, ut19)
        if slo != rec["sig_lo"] or shi != rec["sig_hi"]:
            return False, {"reason": "ramsey_sig_mismatch"}
        adj = unpack_upper_tri(ut19, n)
        for i in range(n):
            if (adj[i] >> i) & 1:
                return False, {"reason": "nonzero_diagonal"}
            for j in range(i + 1, n):
                if ((adj[i] >> j) & 1) != ((adj[j] >> i) & 1):
                    return False, {"reason": "asymmetric_adj"}
        ks = count_cliques_exact(adj, n, s_k)
        kt = count_cliques_exact(comp_adj(adj, n), n, t_k)
        e = tgt["w_s"] * ks + tgt["w_t"] * kt
        if ks != ks_claim or kt != kt_claim or e != rec["secondary_metric"]:
            return False, {"reason": "clique_count_mismatch", "got": (ks, kt, e), "claim": (ks_claim, kt_claim, rec["secondary_metric"])}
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
            "min_seed_E": tgt.get("min_seed_E", e),
            "edges": sum(degs) // 2,
            "min_deg": min(degs),
            "max_deg": max(degs),
            "is_calibration": bool(tgt["is_calibration"]),
            "is_exact_witness": (e == 0),
            "world_record_beaten": (e == 0 and tgt["is_calibration"] == 0),
            "adj": adj,
            "upper_tri": list(ut19),
        }

    if kind == R3_KIND_SBOX:
        p0 = pay[0]
        cidx = p0 & 0xFF
        sub_id = (p0 >> 8) & 0xFF
        mode_tag = (p0 >> 16) & 0xFF
        n_in = (p0 >> 24) & 0xFF
        n_out = (p0 >> 32) & 0xFF
        n_gates = (p0 >> 40) & 0xFF
        lg_claim = (p0 >> 48) & 0xFF
        la_claim = (p0 >> 56) & 0xFF
        err_claim = pay[1] & MASK32
        step_idx = (pay[1] >> 32) & MASK32
        traj_seed = pay[2]
        out_w = [(pay[3] >> (o << 3)) & 0xFF for o in range(8)]

        slo = sm64_mix(pay[0] ^ pay[2] ^ pay[3])
        shi = sm64_mix(pay[1] ^ 0x53424F5852333031)
        for k in range(4, 24):
            slo = sm64_mix(slo ^ pay[k])
            shi = sm64_mix((shi + pay[k] + 0x9E3779B97F4A7C15) & MASK64)
        if slo != rec["sig_lo"] or shi != rec["sig_hi"]:
            return False, {"reason": "sbox_sig_mismatch"}

        if cidx == 0 and sub_id == 0 and mode_tag in (10, 11, 12):
            layer = mode_tag - 10
            aes = const_data["aes"]
            tgts = aes["u_targets"] if layer == 0 else (aes["d_targets"] if layer == 1 else aes["b_targets"])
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
            bl = _get_aes_base_layers()
            ug, uo = (pairs, l_outs) if layer == 0 else (bl["u_gates"], bl["u_outs"])
            dg, do = (pairs, l_outs) if layer == 1 else (bl["d_gates"], bl["d_outs"])
            bg, bo = (pairs, l_outs) if layer == 2 else (bl["b_gates"], bl["b_outs"])
            full_gates, full_outs = assemble_aes_from_linear_layers(ug, uo, dg, do, bg, bo)
            got_tt = eval_slp_256(8, full_gates, full_outs)
            if got_tt != aes["target_tt"]:
                return False, {"reason": "spliced_aes_256_mismatch"}
            lg, la = _count_live_slp(8, len(full_gates), 8, full_gates, full_outs)
            return True, {
                "kind": "AES_LINEAR_SPLICE",
                "cidx": 0,
                "sub_id": 0,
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
                "beats_113": (lg < 113),
                "beats_32_and": (la < 32),
                "gates_u16": full_gates,
                "out_wires": full_outs,
            }

        if cidx == 0 and sub_id == 1:
            aes = const_data["aes"]
            ng_seed = aes["seed_n_gates"]
            if mode_tag == 0:
                gates = list(aes["seed_gates"])
                ow = list(aes["seed_out_wires"])
            elif mode_tag == 4:
                diff_cnt = step_idx
                if diff_cnt > 40:
                    return False, {"reason": "aes_diff_cnt_overflow"}
                gates = list(aes["seed_gates"])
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
                gates, ow, _, _ = replay_aes_full_episode(const_data, traj_seed, step_idx)
            got_tt = eval_slp_256(8, gates, ow)
            if got_tt != aes["target_tt"]:
                return False, {"reason": "aes_256_mismatch"}
            lg, la = _count_live_slp(8, len(gates), 8, gates, ow)
            if lg != lg_claim or la != la_claim or err_claim != 0:
                return False, {"reason": "aes_metric_mismatch", "got": (lg, la), "claim": (lg_claim, la_claim)}
            return True, {
                "kind": "AES_FULL_SLP",
                "cidx": 0,
                "sub_id": 1,
                "mode_tag": mode_tag,
                "n_in": 8,
                "n_out": 8,
                "total_gates": len(gates),
                "live_gates": lg,
                "live_ands": la,
                "verified_inputs": 256,
                "beats_113": (lg < 113),
                "beats_32_and": (la < 32),
                "gates_u16": gates,
                "out_wires": ow,
            }

        if cidx == 1 and sub_id < 4:
            t4 = const_data["sbox4"][sub_id]
            gates = [(pay[4 + (g >> 2)] >> ((g & 3) << 4)) & 0xFFFF for g in range(n_gates)]
            ow = out_w[:4]
            w = [0xAAAA, 0xCCCC, 0xF0F0, 0xFF00] + [0] * n_gates
            for g, pk in enumerate(gates):
                op, gu, gv = unpack_gate_u16(pk)
                if gu >= 4 + g or gv >= 4 + g or op > 2:
                    return False, {"reason": "bad_sbox4_gate"}
                a, b = w[gu], w[gv]
                w[4 + g] = (a & b) if op == OP_AND else (((a ^ b) ^ 0xFFFF) if op == OP_XNOR else (a ^ b))
            err = sum(((w[ow[o]] ^ t4["target_tt"][o]) & 0xFFFF).bit_count() for o in range(4))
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

        if cidx == 2 and sub_id < 4:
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

def run_cpu_self_test(const_path: Path = DEFAULT_CONST_BIN) -> Dict[str, Any]:
    """Verify Round-4 CPU replay, 6/6 Ramsey non-regression, 9/9 S-Box baselines, and AES records."""
    raw_const = _safe_read_bytes(const_path)
    const_data = parse_r3_comb_const(raw_const)
    assert len(raw_const) == CONST_TOTAL_BYTES

    # 1. Verify period-40 Ramsey schedule proportions (90% wide-gap open targets!)
    r_counts = [0] * 6
    for wg_a in range(40):
        r_counts[_sched_ramsey_ridx(wg_a)] += 1
    assert r_counts == [2, 10, 2, 5, 16, 5], f"Unexpected Ramsey period-40 counts: {r_counts}"
    assert [_sched_ramsey_ridx(i) for i in range(6)] == [0, 1, 2, 3, 4, 5]

    # 2. Verify S-Box schedule hits ALL 10 modes in wg_b=0..9
    s_first10 = [_sched_sbox_target(i) for i in range(10)]
    exp10 = [(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3)]
    assert s_first10 == exp10, f"Bad S-Box first-10 schedule: {s_first10}"

    # 3. Verify Ramsey exact 2-edge swap & orbit involution invariants across all 6 targets
    swap_checks = 0
    orbit_checks = 0
    for ridx in range(6):
        tgt = const_data["ramsey_targets"][ridx]
        n, s_k, t_k, mask_n = tgt["n"], tgt["s"], tgt["t"], tgt["mask_n"]
        sd = const_data["ramsey_seeds"][ridx][0]
        adj = unpack_upper_tri(sd["upper_tri"], n)
        ks0 = count_cliques_exact(adj, n, s_k)
        kt0 = count_cliques_exact(comp_adj(adj, n), n, t_k)
        assert ks0 == sd["init_ks"] and kt0 == sd["init_kt"]
        assert _count_full_exact(adj, n, s_k, mask_n, 0) == ks0
        assert _count_full_exact(adj, n, t_k, mask_n, 1) == kt0
        if t_k <= 7:
            assert _count_full_w32_capped(adj, n, s_k, mask_n, 0, ks0 + 128) == ks0
            assert _count_full_w32_capped(adj, n, t_k, mask_n, 1, kt0 + 128) == kt0
            if kt0 > 0:
                assert _count_full_w32_capped(adj, n, t_k, mask_n, 1, 0) == 0xFFFFFFFF
        # Test exact vertex-shared 2-edge swap delta formula
        u_v = 0
        au = adj[u_v]
        non_u = (~au) & mask_n & ~(1 << u_v)
        v_v = _nth_set_bit64(au, 0)
        w_v = _nth_set_bit64(non_u, 0)
        au2 = au ^ (1 << v_v)
        dks1 = (au & adj[v_v]).bit_count() if s_k == 3 else _count_k_mask(adj, au & adj[v_v], s_k - 2, mask_n, 0)
        dks2 = (au2 & adj[w_v]).bit_count() if s_k == 3 else _count_k_mask(adj, au2 & adj[w_v], s_k - 2, mask_n, 0)
        dkt1 = _count_k_mask(adj, (~(au | adj[v_v])) & mask_n & ~(1 << u_v) & ~(1 << v_v), t_k - 2, mask_n, 1)
        dkt2 = _count_k_mask(adj, (~(au2 | adj[w_v])) & mask_n & ~(1 << u_v) & ~(1 << w_v), t_k - 2, mask_n, 1)
        adj_sw = list(adj)
        adj_sw[u_v] ^= (1 << v_v) | (1 << w_v)
        adj_sw[v_v] ^= 1 << u_v
        adj_sw[w_v] ^= 1 << u_v
        assert count_cliques_exact(adj_sw, n, s_k) == ks0 + dks2 - dks1
        assert count_cliques_exact(comp_adj(adj_sw, n), n, t_k) == kt0 + dkt1 - dkt2
        swap_checks += 1
        # Test orbit flip involution for all 4 orbit types
        for ot in range(4):
            adj_o = list(adj)
            d_val = 1 if ot < 3 else 0
            _toggle_ramsey_orbit(adj_o, n, ot, d_val)
            _toggle_ramsey_orbit(adj_o, n, ot, d_val)
            assert adj_o == adj, f"Orbit involution failed on ridx={ridx} ot={ot}"
            orbit_checks += 1

    # 4. Run 20-block (160-warp) CPU-only replay across 2 batches (10 even Ramsey + 10 odd S-Box)
    grid_blocks = 20
    block_threads = 256
    arena_bytes = grid_blocks * 8 * ARENA_SLOT_BYTES
    cfg_init = {
        "abi_magic": R2_ABI_MAGIC,
        "hunt_id": R3_HUNT_ID_COMB,
        "slot_id": 2,
        "seed_u64": 0x5234435055544553,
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

    ramsey_seen: Dict[int, int] = {}
    sbox_seen: Dict[str, Tuple[int, int]] = {}
    verified_ok = 0
    for rec in recs1 + recs2:
        ok, info = verify_candidate_record(rec, const_data)
        assert ok, f"Record verification failed: {info}"
        verified_ok += 1
        if info["kind"] == "RAMSEY":
            ridx = info["ridx"]
            min_se = const_data["ramsey_targets"][ridx]["min_seed_E"]
            assert info["energy"] <= min_se, f"Ramsey regression on ridx={ridx}: E={info['energy']} > min_seed_E={min_se}"
            if ridx not in ramsey_seen or info["energy"] < ramsey_seen[ridx]:
                ramsey_seen[ridx] = info["energy"]
        elif info["kind"] in ("AES_FULL_SLP", "AES_LINEAR_SPLICE"):
            sbox_seen["AES_8x8_FIPS197"] = (info["live_gates"], info["live_ands"])
        elif info["kind"] in ("SBOX4_SLP", "SBOX6_SLP"):
            sbox_seen[info["name"]] = (info["live_gates"], info["live_ands"])

    assert len(ramsey_seen) == 6, f"Missing Ramsey targets: got {sorted(ramsey_seen.keys())}"
    assert ramsey_seen[1] <= 72 and ramsey_seen[3] <= 40 and ramsey_seen[5] <= 47
    exp_sboxes = {
        "AES_8x8_FIPS197", "SKINNY-4", "PRESENT", "PRINCE", "GF16-INV",
        "GF64-INV", "EXACT_3_6", "TH_3_6", "MOD3_0_6",
    }
    assert set(sbox_seen.keys()) == exp_sboxes, f"Missing S-Box targets: {exp_sboxes - set(sbox_seen.keys())}"

    # 5. Test `mode_tag = 4` AES diff record packing & verification (swap two operands of an XOR gate)
    aes = const_data["aes"]
    diff_gates = list(aes["seed_gates"])
    for gi, pk in enumerate(diff_gates):
        op, gu, gv = unpack_gate_u16(pk)
        if op == OP_XOR and gu != gv:
            diff_gates[gi] = pack_gate_u16(OP_XOR, gv, gu)
            break
    rec_diff = _make_aes_full_record(
        cfg_b1, 999, 4, aes["seed_n_gates"], aes["seed_n_gates"], aes["seed_n_and"],
        0x12345678, aes["seed_out_wires"], diff_gates, aes["seed_gates"]
    )
    ok_diff, info_diff = verify_candidate_record(rec_diff, const_data)
    assert ok_diff and info_diff["mode_tag"] == 4 and info_diff["live_gates"] == 113 and info_diff["verified_inputs"] == 256

    # 6. Test `mode_tag = 10/11/12` AES linear splice verification for U, D, B
    bl = _get_aes_base_layers()
    lin_checks = 0
    for layer_idx, (g_key, n_in, n_tgt) in enumerate((("u_gates", 8, 22), ("d_gates", 13, 6), ("b_gates", 18, 8))):
        gp = [pack_gate_u16(OP_XOR, u_v, v_v) for (u_v, v_v) in bl[g_key]]
        rec_lin = _make_sbox_record(
            cfg_b1, 1000 + layer_idx, 0, 0, 10 + layer_idx, n_in, n_tgt, len(gp), len(gp), 0, 0,
            0xABCD, 1, [0] * 8, gp, len(gp)
        )
        ok_l, info_l = verify_candidate_record(rec_lin, const_data)
        assert ok_l and info_l["kind"] == "AES_LINEAR_SPLICE" and info_l["verified_inputs"] == 256
        lin_checks += 1

    return {
        "schema": "r4_comb_ckt_cpu_self_test_v1",
        "verdict": "PASS",
        "const_bytes": len(raw_const),
        "ramsey_schedule_period40": r_counts,
        "swap_delta_checks": swap_checks,
        "orbit_involution_checks": orbit_checks,
        "init_evals": st0["evals_completed"],
        "batch1_records": len(recs1),
        "batch2_records": len(recs2),
        "records_verified_ok": verified_ok,
        "ramsey_best_seen": {str(k): v for k, v in sorted(ramsey_seen.items())},
        "sbox_baselines_seen": {k: list(v) for k, v in sorted(sbox_seen.items())},
        "aes_diff_mode4_ok": ok_diff,
        "aes_linear_splice_checks": lin_checks,
    }


# ---------------------------------------------------------------------------
# Brief Live RX 7900 XTX Bit-Exact GPU == CPU Smoke Test (`< 5 s`)
# ---------------------------------------------------------------------------

def _rec_sort_key(r: Dict[str, Any]) -> Tuple[int, int, int, int, int]:
    return (r["work_id"], r["kind_id"], r["score_q16"], r["sig_lo"], r["sig_hi"])


def run_gpu_cpu_smoke_test(
    hsaco_path: Path = DEFAULT_HSACO_PATH,
    const_path: Path = DEFAULT_CONST_BIN,
    slot_id: int = 2,
) -> Dict[str, Any]:
    raw_const = _safe_read_bytes(const_path)
    const_data = parse_r3_comb_const(raw_const)
    hsaco_b3 = verify_v3.blake3_hash(_safe_read_bytes(hsaco_path))

    smoke_blocks = 20   # 10 even blocks (ALL ridx=0..5) + 10 odd blocks (ALL 10 S-Box modes!)
    smoke_threads = 256 # 8 Wave32 warps/block -> 160 warps total
    smoke_arena_bytes = smoke_blocks * 8 * ARENA_SLOT_BYTES
    seed = 0x5234434F4D42534D
    max_out = 256

    cfg_init = {
        "abi_magic": R2_ABI_MAGIC,
        "hunt_id": R3_HUNT_ID_COMB,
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
        who="r4-comb-ckt-smoke",
        what="r3_comb_ckt Round-4 bit-exact GPU==CPU replay + calibration smoke (<5s)",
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
                        dst_ptr,
                        ctypes.byref(buf),
                        len(payload),
                        GR.HIP_MEMCPY_HOST_TO_DEVICE,
                        runner.stream,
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

            cal_blocks = 512
            cal_arena_bytes = cal_blocks * 8 * ARENA_SLOT_BYTES
            d_cal = runner.zeros(cal_arena_bytes)
            cfg_cal = dict(
                cfg_init,
                seed_u64=seed ^ 0xCA11B8A7,
                batch_seq=1,
                inner_iters=32,
                grid_blocks=cal_blocks,
                arena_bytes=cal_arena_bytes,
            )
            runner.memset_async(d_stats, 0, 64)
            _upload_into(d_cfg, pack_dispatch_config(cfg_cal))
            runner.launch("r2_init_state", cal_blocks * smoke_threads, [d_cal, d_const, d_cfg, d_stats], block_x=smoke_threads)
            runner.memset_async(d_stats, 0, 64)
            tc0 = time.perf_counter_ns()
            runner.launch("r2_step_batch", cal_blocks * smoke_threads, [d_cal, d_const, d_cfg, d_stats, d_out], block_x=smoke_threads)
            cal_ns = time.perf_counter_ns() - tc0
            cal_st = unpack_batch_stats(runner.download_bytes(d_stats, 64))
            cal_recs_raw = runner.download_bytes(d_out, cal_st["records_emitted"] * 256)
            cal_recs = [unpack_candidate_record(cal_recs_raw, i * 256) for i in range(cal_st["records_emitted"])]

            lease.set_outcome("completed", f"replay_smoke cal_ms={cal_ns // 1000000}")
        finally:
            runner.close()

    cpu_arena, cpu_init_st = cpu_r2_init_state(const_data, cfg_init)
    cpu_arena0 = bytes(cpu_arena)
    cpu_st1, cpu_recs1 = cpu_r2_step_batch(cpu_arena, const_data, cfg_b1)
    cpu_st2, cpu_recs2 = cpu_r2_step_batch(cpu_arena, const_data, cfg_b2)
    cpu_arena2 = bytes(cpu_arena)

    init_st_ok = (gpu_init_st == cpu_init_st)
    arena0_ok = (gpu_arena0 == cpu_arena0)
    st1_ok = (gpu_st1 == cpu_st1)
    st2_ok = (gpu_st2 == cpu_st2)
    arena2_ok = (gpu_arena2 == cpu_arena2)
    recs1_ok = (sorted(gpu_recs1, key=_rec_sort_key) == sorted(cpu_recs1, key=_rec_sort_key))
    recs2_ok = (sorted(gpu_recs2, key=_rec_sort_key) == sorted(cpu_recs2, key=_rec_sort_key))

    all_recs = gpu_recs1 + gpu_recs2 + cal_recs
    verified_ok = 0
    verified_fail = 0
    r45_e0_hits = 0
    aes_113_hits = 0
    aes_sub113_hits = 0
    sbox4_e0_hits = 0
    sbox6_e0_hits = 0
    for rec in all_recs:
        ok, info = verify_candidate_record(rec, const_data)
        if ok:
            verified_ok += 1
            if info["kind"] == "RAMSEY" and info["ridx"] == 0 and info["energy"] == 0:
                r45_e0_hits += 1
            elif info["kind"] in ("AES_FULL_SLP", "AES_LINEAR_SPLICE"):
                if info["live_gates"] == 113:
                    aes_113_hits += 1
                elif info["live_gates"] < 113:
                    aes_sub113_hits += 1
            elif info["kind"] == "SBOX4_SLP":
                sbox4_e0_hits += 1
            elif info["kind"] == "SBOX6_SLP":
                sbox6_e0_hits += 1
        else:
            verified_fail += 1

    replay_ok = (
        init_st_ok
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
        and cal_st["error_code"] == 0
    )

    return {
        "schema": "r4_comb_ckt_replay_smoke_v1",
        "verdict": "PASS" if replay_ok else "FAIL",
        "hsaco_blake3": hsaco_b3.hex(),
        "init_stats_match": init_st_ok,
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
        "cal512_wall_ns": cal_ns,
        "cal512_stats": cal_st,
        "records_verified_ok": verified_ok,
        "records_verified_fail": verified_fail,
        "r45_e0_hits": r45_e0_hits,
        "aes_113_hits": aes_113_hits,
        "aes_sub113_hits": aes_sub113_hits,
        "sbox4_e0_hits": sbox4_e0_hits,
        "sbox6_e0_hits": sbox6_e0_hits,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Bit-exact CPU replay & smoke test for r3_comb_ckt (Round 4)")
    ap.add_argument("--cpu-self-test", action="store_true")
    ap.add_argument("--smoke-test", action="store_true")
    ap.add_argument("--hsaco", type=Path, default=DEFAULT_HSACO_PATH)
    ap.add_argument("--const-file", type=Path, default=DEFAULT_CONST_BIN)
    ap.add_argument("--slot-id", type=int, default=2)
    args = ap.parse_args()
    if args.cpu_self_test:
        res = run_cpu_self_test(args.const_file)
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
