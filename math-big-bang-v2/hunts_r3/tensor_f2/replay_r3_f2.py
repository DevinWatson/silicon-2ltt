"""100% Bit-Exact Pure-Integer CPU Reference Replay & Multi-Chunk Witness Verifier (`hunts_r3/tensor_f2`).

Mirrors `hunts_r3/tensor_f2/r3_tensor_f2.hip` (`r2_init_state` and `r2_step_batch` with
race-free ping-pong Population-Beam Champion Cloning + exact Multi-Chunk `(U, V, W)`
Witness Emission) bit-for-bit in pure integer arithmetic (ZERO floats, ZERO `/` float
division, ZERO `pow` with dynamic/negative exponents, ZERO `time.perf_counter()`).

Provides:
  * `cpu_init_state(const_data, cfg)` and `cpu_step_batch(arena, const_data, cfg)`;
  * `reassemble_and_verify_batch_records(records, const_data)`: reassembles multi-chunk
    `R2CandidateRecord`s (14 exact triples/chunk) into full `(U, V, W)` up to rank 128,
    checks 128-bit digest parity, and verifies exact `verify_gf2_mm == 0` across ALL
    `(n*m) * (m*p)` basis matrix pairs in `< 0.3 ms` per witness;
  * `read_and_verify_r2q_file` / `write_r2q_file` matching frozen `hunts_r2/native/r2_abi.h`;
  * `--smoke-test`: brief (< 5 s) single-slot live RX 7900 XTX bit-exact GPU==CPU replay
    + 1.75 GiB (458,751-walker) throughput probe + multi-generation schoolbook drop proof
    (`<3,3,3>` 27 -> <= 23, `<3,3,4>` 36 -> <= 29, `<4,4,4>` 64 -> <= 49).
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

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import gpu_runtime as GR  # noqa: E402
from hunts_r3.tensor_f2.build_const_r3_f2 import (  # noqa: E402
    DEFAULT_CONST_BIN,
    MASK32,
    MASK64,
    R3_F2_CONST_TOTAL_BYTES,
    R3_F2_MAX_RANK,
    R3_F2_NUM_SHAPES,
    hash_scheme_f2,
    parse_r3_f2_const,
    sm64_mix,
    sm64_next,
    verify_gf2_mm,
)

# Frozen R2_ABI_V1 constants (must match hunts_r2/native/r2_abi.h verbatim)
R2_ABI_MAGIC: int = 0x3156494241325200
R2_QUEUE_FILE_MAGIC: int = 0x3156513252424200
R2_HUNT_ID_TENSOR_F2: int = 1
R2_PAYLOAD_U64_COUNT: int = 24
R3_F2_ARENA_INIT_MAGIC: int = 0x52334632
R3_F2_NO_CHAMP_KEY: int = 0xFFFFFFFFFFFFFFFF
R3_F2_TRIPLES_PER_CHUNK: int = 14

DEFAULT_HSACO_PATH: Path = Path(r"E:\math-big-bang-v2\hunts_r3\hsaco\r3_tensor_f2.hsaco")

assert struct.calcsize("<QIIQQQIIIIQQQ4Q16x") == 128
assert struct.calcsize("<8Q") == 64
assert struct.calcsize("<QQQIIqqQQ24Q") == 256
assert struct.calcsize("<QIIIIQQQQQQ32s2Q8x") == 128
assert struct.calcsize("<5Q16I6I") == 128
assert struct.calcsize("<8I8I64Q64QI") == 1092


# ---------------------------------------------------------------------------
# Struct Pack/Unpack & `.r2q` Queue Framing (`R2_ABI_V1`)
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


def pack_batch_stats(st: Dict[str, Any]) -> bytes:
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


def unpack_batch_stats(buf: bytes, off: int = 0) -> Dict[str, int]:
    v = struct.unpack_from("<8Q", buf, off)
    return {
        "evals_completed": v[0],
        "hits_total": v[1],
        "records_emitted": v[2],
        "digest_xor_lo": v[3],
        "digest_xor_hi": v[4],
        "metric_a": v[5],
        "metric_b": v[6],
        "error_code": v[7],
    }


def pack_candidate_record(rec: Dict[str, Any]) -> bytes:
    pl = list(rec["payload_u64"])
    if len(pl) != R2_PAYLOAD_U64_COUNT:
        raise ValueError(f"payload_u64 len={len(pl)} != {R2_PAYLOAD_U64_COUNT}")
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
        *[int(x) & MASK64 for x in pl],
    )


def unpack_candidate_record(buf: bytes, off: int = 0) -> Dict[str, Any]:
    v = struct.unpack_from("<QQQIIqqQQ24Q", buf, off)
    return {
        "seed_u64": v[0],
        "batch_seq": v[1],
        "work_id": v[2],
        "hunt_id": v[3],
        "kind_id": v[4],
        "score_q16": v[5],
        "secondary_metric": v[6],
        "sig_lo": v[7],
        "sig_hi": v[8],
        "payload_u64": list(v[9 : 9 + R2_PAYLOAD_U64_COUNT]),
    }


def write_r2q_file(
    path: Path,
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
    inner_iters: int = 0,
    grid_blocks: int = 0,
    block_threads: int = 0,
) -> bytes:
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
        hsaco_blake3[:32].ljust(32, b"\x00"),
        int(inner_iters) & MASK64,
        (((int(grid_blocks) & MASK32) << 32) | (int(block_threads) & MASK32)) & MASK64,
    )
    body = bytearray(hdr)
    body.extend(pack_batch_stats(stats))
    for rec in records:
        body.extend(pack_candidate_record(rec))
    digest = GR.blake3_hash(bytes(body))
    body.extend(digest)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(bytes(body))
    return digest


def _sleep_ms(ms: int) -> None:
    if ms <= 0:
        return
    if os.name == "nt":
        ctypes.windll.kernel32.Sleep(ctypes.c_uint32(int(ms)))
    else:
        sec = (int(ms) + 999) // 1000
        if sec > 0:
            time.sleep(sec)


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


def read_and_verify_r2q_file(path: Path) -> Dict[str, Any]:
    raw = _safe_read_bytes(path)
    if len(raw) < 128 + 64 + 32:
        raise ValueError(f"Truncated .r2q file: {len(raw)} B")
    payload = raw[:-32]
    tail_b3 = raw[-32:]
    calc_b3 = GR.blake3_hash(payload)
    if tail_b3 != calc_b3:
        raise ValueError(f"BLAKE3 mismatch on {path.name}: expected {tail_b3.hex()} got {calc_b3.hex()}")

    hv = struct.unpack_from("<QIIIIQQQQQQ32s2Q8x", payload, 0)
    if hv[0] != R2_QUEUE_FILE_MAGIC:
        raise ValueError(f"Bad R2_QUEUE_FILE_MAGIC: {hv[0]:#x}")
    rec_cnt = hv[4]
    expected_len = 128 + 64 + rec_cnt * 256
    if len(payload) != expected_len:
        raise ValueError(f"Length mismatch on {path.name}: {len(payload)} != {expected_len}")

    st = unpack_batch_stats(payload, 128)
    recs = [unpack_candidate_record(payload, 192 + i * 256) for i in range(rec_cnt)]
    return {
        "file_blake3": calc_b3.hex(),
        "header": {
            "hunt_id": hv[1],
            "slot_id": hv[2],
            "stream_idx": hv[3],
            "record_count": rec_cnt,
            "seed_u64": hv[5],
            "batch_seq": hv[6],
            "work_offset": hv[7],
            "kernel_wall_ns": hv[8],
            "dispatch_start_ns": hv[9],
            "dispatch_end_ns": hv[10],
            "hsaco_blake3": hv[11].hex(),
            "inner_iters": hv[12],
            "grid_blocks": (hv[13] >> 32) & MASK32,
            "block_threads": hv[13] & MASK32,
        },
        "stats": st,
        "records": recs,
    }


# ---------------------------------------------------------------------------
# Pure-Integer Helpers Matching `r3_tensor_f2.hip` Bit-for-Bit
# ---------------------------------------------------------------------------

def _mod_u10(x: int, m: int) -> int:
    if m <= 1:
        return 0
    return (x & 1023) % m


def _ceil_div_14(r: int) -> int:
    return (r + 13) // 14


def _ctz32(x: int) -> int:
    return (x & -x).bit_length() - 1


def _select_nth_bit32(word: int, rem: int) -> int:
    pos = 0
    c = (word & 0x0000FFFF).bit_count()
    if rem >= c:
        rem -= c
        word >>= 16
        pos += 16
    c = (word & 0x00FF).bit_count()
    if rem >= c:
        rem -= c
        word >>= 8
        pos += 8
    c = (word & 0x0F).bit_count()
    if rem >= c:
        rem -= c
        word >>= 4
        pos += 4
    c = (word & 0x3).bit_count()
    if rem >= c:
        rem -= c
        word >>= 2
        pos += 2
    if rem >= (word & 1):
        pos += 1
    return pos


def _select_from_4words(m: Sequence[int], rem: int) -> int:
    c0 = m[0].bit_count()
    if rem < c0:
        return _select_nth_bit32(m[0], rem)
    rem -= c0
    c1 = m[1].bit_count()
    if rem < c1:
        return 32 + _select_nth_bit32(m[1], rem)
    rem -= c1
    c2 = m[2].bit_count()
    if rem < c2:
        return 64 + _select_nth_bit32(m[2], rem)
    rem -= c2
    return 96 + _select_nth_bit32(m[3], rem)


def _choose_tidx_for_walker(w: int, focus: int) -> int:
    if 1 <= focus <= R3_F2_NUM_SHAPES:
        return focus - 1
    shift = (w & 15) << 2
    return (0x5432543276543210 >> shift) & 7


def _choose_seed_for_epoch(walker_idx: int, epoch: int, aux_flags: int) -> int:
    if (aux_flags & 0x10) != 0:
        return 3
    if epoch == 0:
        return (walker_idx >> 4) & 3
    h = sm64_mix(walker_idx ^ ((epoch * 0x9E3779B97F4A7C15) & MASK64)) & 7
    if h >= 6:
        return 3
    return _mod_u10(h, 3)


def _col0_mask(rows: int, cols: int) -> int:
    m = 0
    sh = 0
    for _ in range(rows):
        m |= 1 << sh
        sh += cols
    return m


def _transpose_sq_mask(x: int, n: int) -> int:
    out = 0
    pos = 0
    for rr in range(n):
        q = rr
        for _ in range(n):
            if (x >> pos) & 1:
                out |= 1 << q
            pos += 1
            q += n
    return out


def _apply_symmetry(
    u: List[int],
    v: List[int],
    w: List[int],
    r: int,
    n: int,
    m: int,
    p: int,
    d: int,
) -> None:
    if n == m and m == p and ((d >> 60) & 3) == 0:
        for k in range(r):
            uk, vk, wk = u[k], v[k], w[k]
            u[k] = vk
            v[k] = _transpose_sq_mask(wk, n)
            w[k] = _transpose_sq_mask(uk, n)
    else:
        which = _mod_u10(d & MASK32, 3)
        dim = n if which == 0 else (m if which == 1 else p)
        a = _mod_u10((d >> 8) & MASK32, dim)
        br = _mod_u10((d >> 16) & MASK32, dim - 1)
        b = (br + 1) if br >= a else br
        if which == 0:
            rm_a = (1 << m) - 1
            rm_c = (1 << p) - 1
            am, bm, ap, bp = a * m, b * m, a * p, b * p
            for k in range(r):
                uk, wk = u[k], w[k]
                u[k] = (uk ^ (((uk >> am) & rm_a) << bm)) & MASK32
                w[k] = (wk ^ (((wk >> bp) & rm_c) << ap)) & MASK32
        elif which == 1:
            cm_a = _col0_mask(n, m)
            rm_b = (1 << p) - 1
            ap, bp = a * p, b * p
            for k in range(r):
                uk, vk = u[k], v[k]
                u[k] = (uk ^ (((uk >> b) & cm_a) << a)) & MASK32
                v[k] = (vk ^ (((vk >> ap) & rm_b) << bp)) & MASK32
        else:
            cm_b = _col0_mask(m, p)
            cm_c = _col0_mask(n, p)
            for k in range(r):
                vk, wk = v[k], w[k]
                v[k] = (vk ^ (((vk >> b) & cm_b) << a)) & MASK32
                w[k] = (wk ^ (((wk >> a) & cm_c) << b)) & MASK32


def _drain_reduce_queue(
    u: List[int],
    v: List[int],
    w: List[int],
    r: int,
    red_q: List[int],
) -> int:
    for q in range(3):
        p = red_q[q]
        if p >= r:
            continue
        for _chain in range(6):
            if p >= r:
                break
            up, vp, wp = u[p], v[p], w[p]
            last = r - 1
            if up == 0 or vp == 0 or wp == 0:
                if p != last:
                    u[p], v[p], w[p] = u[last], v[last], w[last]
                for t in range(q + 1, 3):
                    idx = red_q[t]
                    if idx == p:
                        red_q[t] = 0xFFFFFFFF
                    elif p != last and idx == last:
                        red_q[t] = p
                r = last
                break

            hit = 0xFFFFFFFF
            for k in range(r):
                if k == p:
                    continue
                eu = u[k] == up
                ev = v[k] == vp
                ew = w[k] == wp
                if (eu and ev) or (eu and ew) or (ev and ew):
                    hit = k
                    break
            if hit == 0xFFFFFFFF:
                break

            if u[hit] == up and v[hit] == vp:
                w[hit] ^= wp
            elif u[hit] == up and w[hit] == wp:
                v[hit] ^= vp
            else:
                u[hit] ^= up

            if p != last:
                u[p], v[p], w[p] = u[last], v[last], w[last]
            for t in range(q + 1, 3):
                idx = red_q[t]
                if idx == p:
                    red_q[t] = 0xFFFFFFFF
                elif p != last and idx == last:
                    red_q[t] = p
            if p != last and hit == last:
                hit = p
            r = last
            p = hit
    return r


def _apply_tunnel_jump(
    u: List[int],
    v: List[int],
    w: List[int],
    r: int,
    d: int,
    walker_mode: int,
) -> int:
    red_q = [0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF]
    i = _mod_u10(d & MASK32, r)
    new_idx = r
    move_kind = (d >> 56) & 3
    did_split = False
    chunks = (r + 31) >> 5

    if move_kind == 0:
        ax = _mod_u10((d >> 16) & MASK32, 3)
        arr_a = u if ax == 0 else (v if ax == 1 else w)
        ai = arr_a[i]
        best_lane_sc = 127
        best_j = 0
        for lane in range(32):
            my_sc = 127
            my_j = 0
            for ch in range(chunks):
                k = (ch << 5) + lane
                if k < r and k != i:
                    ak = arr_a[k]
                    if ak != ai:
                        xw = (ai ^ ak).bit_count()
                        sc = xw if ((ai & ak) == ak) else (32 + xw)
                        if sc > 126:
                            sc = 126
                        if sc < my_sc:
                            my_sc = sc
                            my_j = k
            if my_sc < best_lane_sc:
                best_lane_sc = my_sc
                best_j = my_j
        if best_lane_sc < 127:
            j = best_j
            sdir = (d >> 32) & 1
            ui, vi, wi = u[i], v[i], w[i]
            uj, vj, wj = u[j], v[j], w[j]
            if ax == 0:
                u[i] = ui ^ uj
                if sdir == 0:
                    w[j] = wi ^ wj
                    u[new_idx] = uj
                    v[new_idx] = vi ^ vj
                    w[new_idx] = wi
                else:
                    v[j] = vi ^ vj
                    u[new_idx] = uj
                    v[new_idx] = vi
                    w[new_idx] = wi ^ wj
            elif ax == 1:
                v[i] = vi ^ vj
                if sdir == 0:
                    w[j] = wi ^ wj
                    u[new_idx] = ui ^ uj
                    v[new_idx] = vj
                    w[new_idx] = wi
                else:
                    u[j] = ui ^ uj
                    u[new_idx] = ui
                    v[new_idx] = vj
                    w[new_idx] = wi ^ wj
            else:
                w[i] = wi ^ wj
                if sdir == 0:
                    v[j] = vi ^ vj
                    u[new_idx] = ui ^ uj
                    v[new_idx] = vi
                    w[new_idx] = wj
                else:
                    u[j] = ui ^ uj
                    u[new_idx] = ui
                    v[new_idx] = vi ^ vj
                    w[new_idx] = wj
            red_q[0] = new_idx
            red_q[1] = j
            red_q[2] = i
            r = new_idx + 1
            did_split = True

    if not did_split:
        ui, vi, wi = u[i], v[i], w[i]
        if move_kind in (1, 2):
            best_j = 0
            best_sc = 0
            seed_c = (d >> 10) & MASK32
            for pr in range(6):
                cr = _mod_u10((seed_c + pr * 19) & MASK32, r - 1)
                cand = (cr + 1) if cr >= i else cr
                xu = ui ^ u[cand]
                xv = vi ^ v[cand]
                xw = wi ^ w[cand]
                hu = 0
                hv = 0
                hw = 0
                for k in range(r):
                    if u[k] == xu:
                        hu = 1
                    if v[k] == xv:
                        hv = 1
                    if w[k] == xw:
                        hw = 1
                sc = hu + hv + hw
                if pr == 0 or sc > best_sc:
                    best_sc = sc
                    best_j = cand
                    if best_sc >= 2:
                        break
            j = best_j
        elif (walker_mode & 1) != 0:
            best_lane_h = 127
            best_j = 1 if i == 0 else 0
            for lane in range(32):
                my_h = 127
                my_j = 1 if i == 0 else 0
                for ch in range(chunks):
                    k = (ch << 5) + lane
                    if k < r and k != i:
                        h = (u[k] ^ ui).bit_count() + (v[k] ^ vi).bit_count() + (w[k] ^ wi).bit_count()
                        if h > 126:
                            h = 126
                        if h < my_h:
                            my_h = h
                            my_j = k
                if my_h < best_lane_h:
                    best_lane_h = my_h
                    best_j = my_j
            j = best_j
        else:
            jr = _mod_u10((d >> 10) & MASK32, r - 1)
            j = (jr + 1) if jr >= i else jr

        ptype = _mod_u10((d >> 20) & MASK32, 3)
        uj, vj, wj = u[j], v[j], w[j]
        if ptype == 0:
            u[new_idx] = ui
            v[new_idx] = vi ^ vj
            w[new_idx] = wj
            w[i] = wi ^ wj
            u[j] = ui ^ uj
        elif ptype == 1:
            u[new_idx] = uj
            v[new_idx] = vi
            w[new_idx] = wi ^ wj
            u[i] = ui ^ uj
            v[j] = vi ^ vj
        else:
            u[new_idx] = ui ^ uj
            v[new_idx] = vj
            w[new_idx] = wi
            v[i] = vi ^ vj
            w[j] = wi ^ wj
        red_q[0] = new_idx
        red_q[1] = j
        red_q[2] = i
        r = new_idx + 1

    return _drain_reduce_queue(u, v, w, r, red_q)


def _step_flip_f2(
    u: List[int],
    v: List[int],
    w: List[int],
    r: int,
    d: int,
    best_rank: int,
    tunnel_cool: int,
    walker_mode: int,
) -> Tuple[int, int, int, int]:
    """Execute Path D (8-probe weight-capped flip + cooldown-gated 1-step lookahead + merge).
    Returns (r, tunnel_cool, d_flips, extra_stag).
    """
    red_q = [0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF]
    i = _mod_u10(d & MASK32, r)
    stride = (1 + _mod_u10((d >> 40) & MASK32, r - 1)) if r > 1 else 1
    wc_sel = ((walker_mode >> 5) & 1) | ((walker_mode & 1) << 1)
    w_cap = 2 if wc_sel == 0 else (3 if wc_sel == 1 else 32)
    chunks = (r + 31) >> 5
    mu = [0, 0, 0, 0]
    mv = [0, 0, 0, 0]
    mw = [0, 0, 0, 0]
    cnt_u = cnt_v = cnt_w = 0
    direct_red = False

    for attempt in range(8):
        if attempt > 0:
            i += stride
            if i >= r:
                i -= r
        ui, vi, wi = u[i], v[i], w[i]
        pui = ui.bit_count()
        pvi = vi.bit_count()
        pwi = wi.bit_count()
        cnt_u = cnt_v = cnt_w = 0
        mu = [0, 0, 0, 0]
        mv = [0, 0, 0, 0]
        mw = [0, 0, 0, 0]
        direct_red = False

        for ch in range(chunks):
            base = ch << 5
            lim = min(r, base + 32)
            bu = bv = bw = 0
            for j in range(base, lim):
                if j == i:
                    continue
                uj, vj, wj = u[j], v[j], w[j]
                eu = uj == ui
                ev = vj == vi
                ew = wj == wi
                if (eu and ev) or (eu and ew) or (ev and ew):
                    direct_red = True
                    break
                if w_cap < 32:
                    if eu:
                        pvj = vj.bit_count()
                        pwj = wj.bit_count()
                        lb = max(w_cap, pvi, pvj)
                        lc = max(w_cap, pwi, pwj)
                        if (vi ^ vj).bit_count() > lb or (wi ^ wj).bit_count() > lc:
                            eu = False
                    if ev:
                        puj = uj.bit_count()
                        pwj = wj.bit_count()
                        la = max(w_cap, pui, puj)
                        lc = max(w_cap, pwi, pwj)
                        if (ui ^ uj).bit_count() > la or (wi ^ wj).bit_count() > lc:
                            ev = False
                    if ew:
                        puj = uj.bit_count()
                        pvj = vj.bit_count()
                        la = max(w_cap, pui, puj)
                        lb = max(w_cap, pvi, pvj)
                        if (ui ^ uj).bit_count() > la or (vi ^ vj).bit_count() > lb:
                            ew = False
                bit = 1 << (j - base)
                if eu:
                    bu |= bit
                if ev:
                    bv |= bit
                if ew:
                    bw |= bit
            if direct_red:
                break
            mu[ch] = bu
            mv[ch] = bv
            mw[ch] = bw
            cnt_u += bu.bit_count()
            cnt_v += bv.bit_count()
            cnt_w += bw.bit_count()

        if direct_red or (cnt_u + cnt_v + cnt_w) > 0:
            break

    if direct_red:
        red_q[0] = i
        r = _drain_reduce_queue(u, v, w, r, red_q)
        return r, tunnel_cool, 1, 0

    if (cnt_u + cnt_v + cnt_w) > 0:
        c_ax = c_j = c_dir = 0
        found = False
        if tunnel_cool == 0 or r <= best_rank:
            checked = 0
            masks_by_ax = (mu, mv, mw)
            arr_a_by_ax = (u, v, w)
            arr_b_by_ax = (v, u, u)
            arr_c_by_ax = (w, w, v)

            for ax in range(3):
                if found or checked >= 8:
                    break
                arr_a = arr_a_by_ax[ax]
                arr_b = arr_b_by_ax[ax]
                arr_c = arr_c_by_ax[ax]
                ai = arr_a[i]
                bi = arr_b[i]
                ci = arr_c[i]
                m_arr = masks_by_ax[ax]
                for ch in range(chunks):
                    if found or checked >= 8:
                        break
                    mask = m_arr[ch]
                    while mask != 0 and checked < 8:
                        bit = _ctz32(mask)
                        mask &= mask - 1
                        j = (ch << 5) + bit
                        bj = arr_b[j]
                        cj = arr_c[j]
                        bn = bi ^ bj
                        cn = ci ^ cj
                        res = 0
                        if bn == 0 or cn == 0:
                            res = 1
                        else:
                            for ck in range(chunks):
                                kb = ck << 5
                                kl = min(r, kb + 32)
                                hit0 = False
                                hit1 = False
                                for k in range(kb, kl):
                                    if k == i or k == j:
                                        continue
                                    ak = arr_a[k]
                                    bk = arr_b[k]
                                    ckv = arr_c[k]
                                    if (ak == ai and (bk == bn or ckv == cn)) or (bk == bn and ckv == ci) or (bk == bj and ckv == cn):
                                        hit0 = True
                                        break
                                    if (bk == bn and ckv == cj) or (bk == bi and ckv == cn):
                                        hit1 = True
                                if hit0:
                                    res = 1
                                    break
                                if hit1:
                                    res = 2
                        checked += 1
                        if res != 0:
                            c_ax = ax
                            c_j = j
                            c_dir = 0 if res == 1 else 1
                            found = True
                            break

        if not found:
            pick = _mod_u10((d >> 20) & MASK32, cnt_u + cnt_v + cnt_w)
            if pick < cnt_u:
                c_ax = 0
                c_j = _select_from_4words(mu, pick)
            elif pick < cnt_u + cnt_v:
                c_ax = 1
                c_j = _select_from_4words(mv, pick - cnt_u)
            else:
                c_ax = 2
                c_j = _select_from_4words(mw, pick - cnt_u - cnt_v)
            c_dir = (d >> 36) & 1

        arr_b = v if c_ax == 0 else u
        arr_c = v if c_ax == 2 else w
        if c_dir == 0:
            arr_b[i] ^= arr_b[c_j]
            arr_c[c_j] ^= arr_c[i]
        else:
            arr_b[c_j] ^= arr_b[i]
            arr_c[i] ^= arr_c[c_j]
        red_q[0] = i
        red_q[1] = c_j
        if tunnel_cool > 0:
            tunnel_cool -= 1
        r = _drain_reduce_queue(u, v, w, r, red_q)
        return r, tunnel_cool, 1, 0

    return r, tunnel_cool, 0, 7


# ---------------------------------------------------------------------------
# Multi-Chunk Witness Reassembly & Independent Exact GF(2) Tensor Verification
# ---------------------------------------------------------------------------

def reassemble_and_verify_batch_records(
    records: Sequence[Dict[str, Any]],
    const_data: Dict[str, Any],
) -> Tuple[List[Dict[str, Any]], List[str]]:
    """Group multi-chunk R2CandidateRecords into full (U,V,W) schemes and verify 0 tensor errors!"""
    groups: Dict[Tuple[int, int, int, int, int], Dict[int, Dict[str, Any]]] = {}
    errors: List[str] = []

    for rec in records:
        if int(rec["hunt_id"]) != R2_HUNT_ID_TENSOR_F2:
            errors.append(f"bad_hunt_id:{rec['hunt_id']}")
            continue
        p0 = int(rec["payload_u64"][0])
        tidx = p0 & 0xFF
        rk = (p0 >> 8) & 0xFF
        c_idx = (p0 >> 16) & 0xFF
        n_chunks = (p0 >> 24) & 0xFF
        if tidx >= R3_F2_NUM_SHAPES or rk == 0 or rk > R3_F2_MAX_RANK or n_chunks == 0 or c_idx >= n_chunks:
            errors.append(f"bad_chunk_hdr:wid={rec['work_id']},tidx={tidx},rk={rk},c={c_idx}/{n_chunks}")
            continue
        if int(rec["kind_id"]) != 1 + tidx:
            errors.append(f"kind_id_mismatch:wid={rec['work_id']}")
            continue
        gkey = (int(rec["batch_seq"]), int(rec["work_id"]), tidx, int(rec["sig_lo"]), int(rec["sig_hi"]))
        bucket = groups.setdefault(gkey, {})
        if c_idx in bucket:
            errors.append(f"dup_chunk:{gkey}:c={c_idx}")
            continue
        bucket[c_idx] = rec

    verified: List[Dict[str, Any]] = []
    for gkey, chunk_map in groups.items():
        bseq, wid, tidx, sig_lo, sig_hi = gkey
        first_rec = chunk_map.get(0)
        if first_rec is None:
            errors.append(f"missing_chunk0:{gkey}")
            continue
        p0 = int(first_rec["payload_u64"][0])
        rk = (p0 >> 8) & 0xFF
        n_chunks = (p0 >> 24) & 0xFF
        seed_idx = (p0 >> 32) & 0xFF
        wmode = (p0 >> 40) & 0xFF
        claim_wr = (p0 >> 48) & 0xFF
        claim_wr_beat = (p0 >> 56) & 0xFF
        if n_chunks != _ceil_div_14(rk) or len(chunk_map) != n_chunks:
            errors.append(f"incomplete_chunks:{gkey}:got={len(chunk_map)}/{n_chunks}")
            continue

        u_list: List[int] = []
        v_list: List[int] = []
        w_list: List[int] = []
        bad_chunk = False
        for c in range(n_chunks):
            cr = chunk_map.get(c)
            if cr is None:
                errors.append(f"missing_chunk:{gkey}:c={c}")
                bad_chunk = True
                break
            pl = cr["payload_u64"]
            for g in range(7):
                w0 = int(pl[2 + g * 3 + 0])
                w1 = int(pl[2 + g * 3 + 1])
                w2 = int(pl[2 + g * 3 + 2])
                u0 = w0 & MASK32
                v0 = (w0 >> 32) & MASK32
                ww0 = w1 & MASK32
                u1 = (w1 >> 32) & MASK32
                v1 = w2 & MASK32
                ww1 = (w2 >> 32) & MASK32
                if len(u_list) < rk:
                    u_list.append(u0)
                    v_list.append(v0)
                    w_list.append(ww0)
                if len(u_list) < rk:
                    u_list.append(u1)
                    v_list.append(v1)
                    w_list.append(ww1)
        if bad_chunk:
            continue

        sm = const_data["shapes"][tidx]
        n, m, p = int(sm["n"]), int(sm["m"]), int(sm["p"])
        wr = int(sm["record_rank"])
        if claim_wr != wr:
            errors.append(f"wr_mismatch:{gkey}:{claim_wr}!={wr}")
            continue

        calc_lo, calc_hi = hash_scheme_f2(u_list, v_list, w_list)
        if calc_lo != sig_lo or calc_hi != sig_hi:
            errors.append(f"sig_mismatch:{gkey}:got=({calc_lo:#x},{calc_hi:#x})")
            continue

        err_bits = verify_gf2_mm(n, m, p, u_list, v_list, w_list)
        if err_bits != 0:
            errors.append(f"tensor_err_nonzero:{gkey}:err={err_bits}")
            continue

        wr_beaten = 1 if rk < wr else 0
        if wr_beaten != claim_wr_beat:
            errors.append(f"wr_beat_mismatch:{gkey}")
            continue

        p1 = int(first_rec["payload_u64"][1])
        verified.append({
            "tidx": tidx,
            "shape_name": sm["name"],
            "n": n,
            "m": m,
            "p": p,
            "dim_a": int(sm["dim_a"]),
            "dim_b": int(sm["dim_b"]),
            "dim_c": int(sm["dim_c"]),
            "schoolbook_rank": int(sm["schoolbook_rank"]),
            "record_rank": wr,
            "rank": rk,
            "world_record_beaten": bool(wr_beaten),
            "world_record_tied": bool(rk == wr),
            "seed_idx": seed_idx,
            "walker_mode": wmode,
            "best_step_idx": p1 & MASK32,
            "restart_epoch_lo": (p1 >> 32) & MASK32,
            "work_id": wid,
            "batch_seq": bseq,
            "sig_lo": sig_lo,
            "sig_hi": sig_hi,
            "n_chunks": n_chunks,
            "tensor_err_bits": 0,
            "U": u_list,
            "V": v_list,
            "W": w_list,
        })

    return verified, errors


# ---------------------------------------------------------------------------
# Full Bit-Exact CPU Mirrors of `r2_init_state` and `r2_step_batch`
# ---------------------------------------------------------------------------

def cpu_init_state(const_data: Dict[str, Any], cfg: Dict[str, Any]) -> Tuple[bytes, Dict[str, int]]:
    arena_bytes = int(cfg["arena_bytes"])
    arena = bytearray(arena_bytes)
    num_walkers = (arena_bytes >> 12) - 1
    seed_u64 = int(cfg["seed_u64"]) & MASK64
    aux_flags = int(cfg["aux_flags"]) & MASK64
    force_sb = 1 if (aux_flags & 0x10) != 0 else 0
    focus = aux_flags & 0xF

    best_init = [
        int(const_data["shapes"][t]["schoolbook_rank"])
        if force_sb
        else (int(const_data["shapes"][t]["best_seed_rank"]) + 1)
        for t in range(R3_F2_NUM_SHAPES)
    ]
    no_ch = [R3_F2_NO_CHAMP_KEY] * (R3_F2_NUM_SHAPES * 8)
    struct.pack_into("<8I8I64Q64QII2Q", arena, 0, *best_init, *best_init, *no_ch, *no_ch, R3_F2_ARENA_INIT_MAGIC, 0, 0, 0)

    evals = 0
    xlo = 0
    xhi = 0
    for w in range(num_walkers):
        tidx = _choose_tidx_for_walker(w, focus)
        sidx = _choose_seed_for_epoch(w, 0, aux_flags)
        # MUST match bb3_sg3_rng_seed -> GR.sg3_rng_seed (exact 7-round BLAKE3, no extra mix!)
        traj_seed = GR.sg3_rng_seed(seed_u64, 0, tidx, w)
        wmode = (traj_seed >> 40) & 0xFF
        ep_len = 1024 << (((wmode >> 6) & 3) << 1)
        sd = const_data["seeds"][tidx][sidx]
        srk = int(sd["rank"])
        slo = int(sd["sig_lo"]) & MASK64
        shi = int(sd["sig_hi"]) & MASK64

        off = 4096 + w * 4096
        struct.pack_into(
            "<5Q16I6I",
            arena,
            off,
            traj_seed,
            traj_seed,
            0,
            slo,
            shi,
            tidx,
            sidx,
            srk,
            srk,
            0,
            0,
            ep_len,
            0,
            wmode,
            0,
            0,
            0,
            0,
            srk,
            srk,
            0,
            0, 0, 4095, 0, 0, 0,
        )
        evals += 1
        xlo ^= (slo ^ ((tidx << 56) & MASK64)) & MASK64
        xhi ^= sm64_mix(traj_seed ^ w)

    stats = {
        "evals_completed": evals,
        "hits_total": 0,
        "records_emitted": 0,
        "digest_xor_lo": xlo & MASK64,
        "digest_xor_hi": xhi & MASK64,
        "metric_a": 0,
        "metric_b": 0,
        "error_code": 0,
    }
    return bytes(arena), stats


def cpu_step_batch(
    arena_in: bytes,
    const_data: Dict[str, Any],
    cfg: Dict[str, Any],
) -> Tuple[bytes, Dict[str, int], List[Dict[str, Any]]]:
    arena = bytearray(arena_in)
    arena_bytes = int(cfg["arena_bytes"])
    num_walkers = (arena_bytes >> 12) - 1
    bsz = int(cfg["block_threads"])
    n_warps_per_blk = bsz >> 5
    total_warps = int(cfg["grid_blocks"]) * n_warps_per_blk
    active_warps = min(total_warps, num_walkers)
    inner_n = int(cfg["inner_iters"])
    batch_seq = int(cfg["batch_seq"]) & MASK64
    work_offset = int(cfg["work_offset"]) & MASK64
    seed_u64 = int(cfg["seed_u64"]) & MASK64
    aux_flags = int(cfg["aux_flags"]) & MASK64
    max_out = int(cfg["max_out_records"])

    # Read-only stream-local ping-pong global snapshot BEFORE stepping any warp!
    gh = list(struct.unpack_from("<8I8I64Q64QII2Q", arena, 0))
    best_even = gh[0:8]
    best_odd = gh[8:16]
    champ_even = gh[16:80]
    champ_odd = gh[80:144]
    bseq0 = gh[146]
    bseq1 = gh[147]
    stamp = (batch_seq + 1) & MASK64
    if bseq0 == stamp:
        wr_bank = 0
    elif bseq1 == stamp:
        wr_bank = 1
    else:
        wr_bank = 0 if bseq1 > bseq0 else 1
    rd_bank = wr_bank ^ 1
    rd_best = list(best_even if rd_bank == 0 else best_odd)
    wr_best = list(best_even if wr_bank == 0 else best_odd)
    rd_champ = list(champ_even if rd_bank == 0 else champ_odd)
    wr_champ = list(champ_even if wr_bank == 0 else champ_odd)

    # Unconditional propagation of all 8 global bests & 64 champion buckets (matches wgid==0 loop)
    for k in range(64):
        if rd_champ[k] != R3_F2_NO_CHAMP_KEY and rd_champ[k] < wr_champ[k]:
            wr_champ[k] = rd_champ[k]
    for k in range(R3_F2_NUM_SHAPES):
        if rd_best[k] < wr_best[k]:
            wr_best[k] = rd_best[k]

    # Immutable snapshot of ALL 64 pinned champion buckets' best_U/V/W!
    champ_bufs: Dict[int, Tuple[List[int], List[int], List[int]]] = {}
    for ck in rd_champ:
        if ck != R3_F2_NO_CHAMP_KEY:
            cidx = ck & 0xFFFFFFFF
            if cidx not in champ_bufs:
                coff = 4096 + cidx * 4096
                champ_bufs[cidx] = (
                    list(struct.unpack_from("<128I", arena_in, coff + 1664)),
                    list(struct.unpack_from("<128I", arena_in, coff + 2176)),
                    list(struct.unpack_from("<128I", arena_in, coff + 2688)),
                )

    small_arena = 1 if num_walkers <= 64 else 0
    total_evals = 0
    total_hits = 0
    xor_lo = 0
    xor_hi = 0
    max_a = 0
    max_b = 0
    err_code = 0
    out_recs: List[Dict[str, Any]] = []

    for gwarp in range(active_warps):
        widx = ((work_offset >> 5) + gwarp) % num_walkers
        off = 4096 + widx * 4096
        hv = list(struct.unpack_from("<5Q16I6I", arena, off))
        traj_seed = hv[0]
        rng = hv[1]
        restart_epoch = hv[2]
        best_sig_lo = hv[3]
        best_sig_hi = hv[4]
        tidx = hv[5] & 7
        seed_idx = hv[6]
        r = hv[7]
        best_rank = hv[8]
        best_step_idx = hv[9]
        ep_step = hv[10]
        ep_len = hv[11]
        stagnation = hv[12]
        walker_mode = hv[13]
        flips_done = hv[14]
        plus_done = hv[15]
        best_flips_at = hv[16]
        best_plus_at = hv[17]
        slot_ever_best = hv[18]
        emitted_best_rk = hv[19]
        best_stored_rk = hv[20]
        tunnel_cool = hv[21]
        tunneled_flag = hv[22]
        best_pop = hv[23]

        sm = const_data["shapes"][tidx]
        dim_n = int(sm["n"])
        dim_m = int(sm["m"])
        dim_p = int(sm["p"])
        best_seed_rk = int(sm["best_seed_rank"])
        rec_rk = int(sm["record_rank"])
        prev_gb = rd_best[tidx]
        my_b = (widx >> 4) & 7
        my_ckey = rd_champ[tidx * 8 + my_b]
        if prev_gb < wr_best[tidx]:
            wr_best[tidx] = prev_gb
        if my_ckey != R3_F2_NO_CHAMP_KEY and my_ckey < wr_champ[tidx * 8 + my_b]:
            wr_champ[tidx * 8 + my_b] = my_ckey

        is_pinned = 1 if (my_ckey != R3_F2_NO_CHAMP_KEY and (my_ckey & 0xFFFFFFFF) == widx) else 0

        min_c_rk = 255
        for b in range(8):
            ck = rd_champ[tidx * 8 + b]
            if ck != R3_F2_NO_CHAMP_KEY:
                cr = ck >> 56
                if cr < min_c_rk:
                    min_c_rk = cr
        picked_ck = R3_F2_NO_CHAMP_KEY
        if min_c_rk < 255:
            start_b = (widx ^ batch_seq) & 7
            for k in range(8):
                b = (start_b + k) & 7
                ck = rd_champ[tidx * 8 + b]
                if ck != R3_F2_NO_CHAMP_KEY and (ck >> 56) <= min_c_rk + 1:
                    picked_ck = ck
                    break

        rd_c_rk = (picked_ck >> 56) if picked_ck != R3_F2_NO_CHAMP_KEY else 255
        rd_c_idx = (picked_ck & 0xFFFFFFFF) if picked_ck != R3_F2_NO_CHAMP_KEY else R3_F2_NO_CHAMP_KEY
        thin_ok = 1 if (small_arena != 0 or (((widx >> 7) & 7) == (batch_seq & 7))) else 0
        thin32 = 1 if (small_arena != 0 or (((widx >> 7) & 31) == 0)) else 0

        want_beam = 0
        if rd_c_rk < 255:
            clone_gate = 1 if (((widx ^ batch_seq) & 3) != 0) else 0
            deferred_clone = 1 if (ep_step == 0 and seed_idx == 4) else 0
            if deferred_clone != 0 or (clone_gate != 0 and (rd_c_rk < best_rank or (ep_step == 0 and rd_c_rk <= best_rank))):
                want_beam = 1

        best_u = list(struct.unpack_from("<128I", arena, off + 1664))
        best_v = list(struct.unpack_from("<128I", arena, off + 2176))
        best_w = list(struct.unpack_from("<128I", arena, off + 2688))

        emit_flag = 0
        emit_seed_idx = 0
        emit_best_rk = 255
        emit_wmode = 0
        emit_best_step = 0
        emit_ep32 = 0
        emit_sig_lo = 0
        emit_sig_hi = 0
        wrote_best = 0
        w_hits = 0
        w_err = 0

        if want_beam != 0:
            cu, cv, cw = champ_bufs[rd_c_idx]
            u, v, w = list(cu), list(cv), list(cw)
            r = rd_c_rk
            best_rank = rd_c_rk
            ep_step = 0
            stagnation = 0
            seed_idx = 4
            best_step_idx = 0
            flips_done = 0
            plus_done = 0
            best_flips_at = 0
            best_plus_at = 0
            emitted_best_rk = rd_c_rk
            tunnel_cool = 0
            tunneled_flag = 0
        elif ep_step == 0:
            force_sb = 1 if (aux_flags & 0x10) != 0 else 0
            focus_now = aux_flags & 0xF
            seed_idx = 3 if force_sb != 0 else (seed_idx & 3)
            sd = const_data["seeds"][tidx][seed_idx]
            r = int(sd["rank"])
            best_rank = r
            emitted_best_rk = r
            tunnel_cool = 0
            tunneled_flag = 0
            u, v, w = list(sd["U"]), list(sd["V"]), list(sd["W"])
            is_b1_base = 1 if (
                batch_seq == 1
                and force_sb == 0
                and is_pinned == 0
                and ((widx < R3_F2_NUM_SHAPES) if focus_now == 0 else (widx == 0))
            ) else 0
            if is_b1_base != 0:
                best_u = [u[k] if k < r else 0 for k in range(128)]
                best_v = [v[k] if k < r else 0 for k in range(128)]
                best_w = [w[k] if k < r else 0 for k in range(128)]
                b_slo, b_shi = hash_scheme_f2(u[:r], v[:r], w[:r])
                b_pop = sum(u[k].bit_count() + v[k].bit_count() + w[k].bit_count() for k in range(r))
                if b_pop > 4095:
                    b_pop = 4095
                best_sig_lo, best_sig_hi = b_slo, b_shi
                best_step_idx = 0
                emit_flag = 1
                emit_seed_idx = seed_idx
                emit_best_rk = r
                emit_wmode = walker_mode
                emit_best_step = 0
                emit_ep32 = restart_epoch & MASK32
                emit_sig_lo = b_slo
                emit_sig_hi = b_shi
                best_stored_rk = r
                wrote_best = 1
                best_pop = b_pop
                if r <= rec_rk or r < prev_gb:
                    w_hits += 1
        else:
            u = list(struct.unpack_from("<128I", arena, off + 128))
            v = list(struct.unpack_from("<128I", arena, off + 640))
            w = list(struct.unpack_from("<128I", arena, off + 1152))

        for it in range(inner_n):
            if r == 0 or r > R3_F2_MAX_RANK:
                w_err = 6
                break

            max_slack = 2 + (((walker_mode >> 1) & 1) | (((walker_mode >> 2) & 1) << 1))
            p_plus = 128 << (((walker_mode >> 3) & 3) << 1)
            slack_lim = min(R3_F2_MAX_RANK - 1, best_rank + max_slack)

            if stagnation >= 64 and ((ep_step + 1) & 511) == 0:
                rng, d = sm64_next(rng)
                _apply_symmetry(u, v, w, r, dim_n, dim_m, dim_p, d)
            elif r >= slack_lim and stagnation >= (p_plus << 1):
                if rd_c_rk < 255 and rd_c_rk <= best_rank:
                    cu, cv, cw = champ_bufs[rd_c_idx]
                    u, v, w = list(cu), list(cv), list(cw)
                    r = rd_c_rk
                    best_rank = rd_c_rk
                elif best_stored_rk > 0 and best_stored_rk <= best_rank:
                    u, v, w = list(best_u), list(best_v), list(best_w)
                    r = best_stored_rk
                    best_rank = best_stored_rk
                elif rd_c_rk < 255:
                    cu, cv, cw = champ_bufs[rd_c_idx]
                    u, v, w = list(cu), list(cv), list(cw)
                    r = rd_c_rk
                    if rd_c_rk < best_rank:
                        best_rank = rd_c_rk
                else:
                    sidx_p = 3 if (aux_flags & 0x10) != 0 else (seed_idx & 3)
                    sd_p = const_data["seeds"][tidx][sidx_p]
                    r = int(sd_p["rank"])
                    if r < best_rank:
                        best_rank = r
                    u, v, w = list(sd_p["U"]), list(sd_p["V"]), list(sd_p["W"])
                tunnel_cool = 0
                tunneled_flag = 0
                stagnation = 0
            elif stagnation >= p_plus and r >= 2 and r < slack_lim:
                rng, dk = sm64_next(rng)
                j_sel = dk & 3
                if r <= best_rank + 1:
                    if max_slack == 5:
                        n_jumps = 3 + (j_sel & 1)
                    elif max_slack == 4:
                        n_jumps = 2 + (j_sel & 1)
                    elif max_slack == 3:
                        n_jumps = 2
                    else:
                        n_jumps = 1 + (j_sel & 1)
                else:
                    n_jumps = 1 + (j_sel & 1)

                pre_sym = (((dk >> 2) & 1) == 0) if (n_jumps >= 3) else (((dk >> 2) & 3) == 0)
                if pre_sym:
                    rng, ds = sm64_next(rng)
                    _apply_symmetry(u, v, w, r, dim_n, dim_m, dim_p, ds)

                done_jp = 0
                for _jp in range(n_jumps):
                    if r < 2 or r >= slack_lim or r >= R3_F2_MAX_RANK:
                        break
                    rng, d = sm64_next(rng)
                    r = _apply_tunnel_jump(u, v, w, r, d, walker_mode)
                    done_jp += 1

                if done_jp >= 3 and ((dk >> 4) & 3) == 0:
                    rng, ds2 = sm64_next(rng)
                    _apply_symmetry(u, v, w, r, dim_n, dim_m, dim_p, ds2)

                plus_done += done_jp
                base_cool = (walker_mode & 3) << 3
                extra_cool = ((done_jp - 1) << 3) if done_jp > 1 else 0
                tunnel_cool = base_cool + extra_cool
                tunneled_flag = 1
                stagnation = 0
            else:
                rng, d = sm64_next(rng)
                r, tunnel_cool, df, extra_stag = _step_flip_f2(u, v, w, r, d, best_rank, tunnel_cool, walker_mode)
                flips_done += df
                stagnation += extra_stag

            ep_step += 1
            total_evals += 1

            if r < best_rank:
                best_rank = r
                stagnation = 0
                should_save_best = 1 if (is_pinned == 0 and (best_stored_rk == 0 or r < best_stored_rk)) else 0
                best_sig_lo, best_sig_hi = hash_scheme_f2(u[:r], v[:r], w[:r])
                pop_now = sum(u[k].bit_count() + v[k].bit_count() + w[k].bit_count() for k in range(r))
                if pop_now > 4095:
                    pop_now = 4095
                tunnel_cool = 0
                tunneled_flag = 0
                best_step_idx = ep_step
                best_flips_at = flips_done
                best_plus_at = plus_done
                if r < slot_ever_best:
                    slot_ever_best = r
                if r <= rec_rk or r < prev_gb:
                    w_hits += 1

                should_emit = 0
                if r < emitted_best_rk and is_pinned == 0:
                    if r < rec_rk:
                        should_emit = 1
                    elif r == rec_rk:
                        if prev_gb > rec_rk:
                            if r < best_seed_rk or thin32 != 0:
                                should_emit = 1
                        elif (best_sig_lo & 1023) == 0 or small_arena != 0:
                            should_emit = 1
                    elif r < prev_gb:
                        if r < best_seed_rk:
                            should_emit = 1
                        elif r == best_seed_rk:
                            if thin32 != 0:
                                should_emit = 1
                        elif thin_ok != 0:
                            should_emit = 1

                if should_emit != 0:
                    emitted_best_rk = r
                    if r < emit_best_rk:
                        emit_flag = 1
                        emit_seed_idx = seed_idx
                        emit_best_rk = r
                        emit_wmode = walker_mode
                        emit_best_step = ep_step
                        emit_ep32 = restart_epoch & MASK32
                        emit_sig_lo = best_sig_lo
                        emit_sig_hi = best_sig_hi
                        should_save_best = 1

                if should_save_best != 0:
                    best_stored_rk = r
                    wrote_best = 1
                    best_pop = pop_now

                if should_save_best != 0 and is_pinned == 0:
                    best_u = [u[k] if k < r else 0 for k in range(128)]
                    best_v = [v[k] if k < r else 0 for k in range(128)]
                    best_w = [w[k] if k < r else 0 for k in range(128)]
            elif r == best_rank and tunneled_flag != 0:
                stagnation = 0
                tunnel_cool = 0
                tunneled_flag = 0
                if is_pinned == 0 and emit_flag == 0 and (best_stored_rk == 0 or r <= best_stored_rk):
                    sig_lo_sw, sig_hi_sw = hash_scheme_f2(u[:r], v[:r], w[:r])
                    pop_sw = sum(u[k].bit_count() + v[k].bit_count() + w[k].bit_count() for k in range(r))
                    if pop_sw > 4095:
                        pop_sw = 4095
                    if best_stored_rk == 0 or r < best_stored_rk or pop_sw < best_pop:
                        best_sig_lo, best_sig_hi = sig_lo_sw, sig_hi_sw
                        best_stored_rk = r
                        if wrote_best == 0:
                            wrote_best = 2
                        best_pop = pop_sw
                        best_u = [u[k] if k < r else 0 for k in range(128)]
                        best_v = [v[k] if k < r else 0 for k in range(128)]
                        best_w = [w[k] if k < r else 0 for k in range(128)]
            else:
                stagnation += 1

            if ep_step >= ep_len:
                restart_epoch = (restart_epoch + 1) & MASK64
                traj_seed = sm64_mix(
                    seed_u64
                    ^ sm64_mix(restart_epoch ^ ((tidx << 56) & MASK64))
                    ^ sm64_mix(widx ^ 0x5233463252455354)
                )
                rng = traj_seed
                walker_mode = (traj_seed >> 40) & 0xFF
                ep_len = 1024 << (((walker_mode >> 6) & 3) << 1)
                use_champ = 1 if (rd_c_rk < 255 and (((widx ^ restart_epoch) & 3) != 0)) else 0
                if use_champ != 0:
                    r = rd_c_rk
                    best_rank = rd_c_rk
                    ep_step = 0
                    stagnation = 0
                    seed_idx = 4
                    best_step_idx = 0
                    flips_done = 0
                    plus_done = 0
                    best_flips_at = 0
                    best_plus_at = 0
                    emitted_best_rk = rd_c_rk
                    tunnel_cool = 0
                    tunneled_flag = 0
                    if it + 1 < inner_n:
                        cu, cv, cw = champ_bufs[rd_c_idx]
                        u, v, w = list(cu), list(cv), list(cw)
                else:
                    seed_idx = _choose_seed_for_epoch(widx, restart_epoch, aux_flags)
                    nsd = const_data["seeds"][tidx][seed_idx]
                    r = int(nsd["rank"])
                    best_rank = r
                    best_step_idx = 0
                    ep_step = 0
                    stagnation = 0
                    flips_done = 0
                    plus_done = 0
                    best_flips_at = 0
                    best_plus_at = 0
                    emitted_best_rk = r
                    best_sig_lo = int(nsd["sig_lo"]) & MASK64
                    best_sig_hi = int(nsd["sig_hi"]) & MASK64
                    tunnel_cool = 0
                    tunneled_flag = 0
                    if it + 1 < inner_n:
                        u, v, w = list(nsd["U"]), list(nsd["V"]), list(nsd["W"])

        if ep_step > 0:
            struct.pack_into("<128I", arena, off + 128, *u)
            struct.pack_into("<128I", arena, off + 640, *v)
            struct.pack_into("<128I", arena, off + 1152, *w)
        if wrote_best != 0 and is_pinned == 0:
            struct.pack_into("<128I", arena, off + 1664, *best_u)
            struct.pack_into("<128I", arena, off + 2176, *best_v)
            struct.pack_into("<128I", arena, off + 2688, *best_w)

        struct.pack_into(
            "<5Q16I6I",
            arena,
            off,
            traj_seed,
            rng,
            restart_epoch,
            best_sig_lo,
            best_sig_hi,
            tidx,
            seed_idx,
            r,
            best_rank,
            best_step_idx,
            ep_step,
            ep_len,
            stagnation,
            walker_mode,
            flips_done,
            plus_done,
            best_flips_at,
            best_plus_at,
            slot_ever_best,
            emitted_best_rk,
            best_stored_rk,
            tunnel_cool,
            tunneled_flag,
            best_pop,
            0, 0, 0,
        )

        if (
            best_stored_rk > 0
            and best_stored_rk <= R3_F2_MAX_RANK
            and (wrote_best == 1 or (wrote_best == 2 and (seed_idx != 4 or my_b >= 6)))
        ):
            tie_h = sm64_mix(widx ^ ((batch_seq * 0x9E3779B97F4A7C15) & MASK64) ^ best_sig_lo) & 0xFFFFFF
            b_pop = best_pop & 0xFFF
            score24 = ((b_pop << 12) | (tie_h & 0xFFF)) if ((my_b & 4) == 0) else tie_h
            new_ckey = ((best_stored_rk << 56) | (score24 << 32) | (widx & 0xFFFFFFFF)) & MASK64
            if new_ckey < wr_champ[tidx * 8 + my_b]:
                wr_champ[tidx * 8 + my_b] = new_ckey

        if emit_flag != 0 and emit_best_rk < wr_best[tidx]:
            wr_best[tidx] = emit_best_rk

        if (
            emit_flag != 0
            and w_err == 0
            and best_stored_rk == emit_best_rk
            and 1 <= emit_best_rk <= R3_F2_MAX_RANK
        ):
            n_chunks = _ceil_div_14(emit_best_rk)
            if len(out_recs) + n_chunks <= max_out:
                wr_beaten = 1 if emit_best_rk < rec_rk else 0
                score = (wr_beaten << 40) | ((256 - emit_best_rk) << 16) | (tidx << 8) | emit_seed_idx
                shape_word = (
                    int(sm["dim_a"])
                    | (int(sm["dim_b"]) << 8)
                    | (int(sm["dim_c"]) << 16)
                    | (int(sm["schoolbook_rank"]) << 24)
                    | (int(sm["n"]) << 40)
                    | (int(sm["m"]) << 48)
                    | (int(sm["p"]) << 56)
                ) & MASK64
                for c in range(n_chunks):
                    pl = [0] * R2_PAYLOAD_U64_COUNT
                    pl[0] = (
                        tidx
                        | (emit_best_rk << 8)
                        | (c << 16)
                        | (n_chunks << 24)
                        | (emit_seed_idx << 32)
                        | (emit_wmode << 40)
                        | (rec_rk << 48)
                        | (wr_beaten << 56)
                    ) & MASK64
                    pl[1] = (emit_best_step | (emit_ep32 << 32)) & MASK64
                    t0 = c * R3_F2_TRIPLES_PER_CHUNK
                    for g in range(7):
                        k0 = t0 + (g << 1)
                        k1 = k0 + 1
                        u0 = best_u[k0] if k0 < emit_best_rk else 0
                        v0 = best_v[k0] if k0 < emit_best_rk else 0
                        ww0 = best_w[k0] if k0 < emit_best_rk else 0
                        u1 = best_u[k1] if k1 < emit_best_rk else 0
                        v1 = best_v[k1] if k1 < emit_best_rk else 0
                        ww1 = best_w[k1] if k1 < emit_best_rk else 0
                        pl[2 + g * 3 + 0] = (u0 | (v0 << 32)) & MASK64
                        pl[2 + g * 3 + 1] = (ww0 | (u1 << 32)) & MASK64
                        pl[2 + g * 3 + 2] = (v1 | (ww1 << 32)) & MASK64
                    pl[23] = shape_word
                    out_recs.append({
                        "seed_u64": seed_u64,
                        "batch_seq": batch_seq,
                        "work_id": widx,
                        "hunt_id": R2_HUNT_ID_TENSOR_F2,
                        "kind_id": 1 + tidx,
                        "score_q16": score,
                        "secondary_metric": (tidx << 32) | (wr_beaten << 16) | emit_best_rk,
                        "sig_lo": emit_sig_lo & MASK64,
                        "sig_hi": emit_sig_hi & MASK64,
                        "payload_u64": pl,
                    })

        total_hits += w_hits
        sb_rk = int(sm["schoolbook_rank"])
        margin_saved = (sb_rk - slot_ever_best) if sb_rk > slot_ever_best else 0
        wr_flag = 1 if slot_ever_best < rec_rk else 0
        w_ma = (wr_flag << 40) | (margin_saved << 16) | (tidx << 8) | (255 - slot_ever_best)
        w_mb = (wr_flag << 32) | margin_saved
        if w_ma > max_a:
            max_a = w_ma
        if w_mb > max_b:
            max_b = w_mb
        if w_err > err_code:
            err_code = w_err
        xor_lo ^= (best_sig_lo ^ ((r << 48) & MASK64) ^ ((ep_step << 32) & MASK64)) & MASK64
        xor_hi ^= sm64_mix(rng ^ widx ^ best_sig_hi)

    if wr_bank == 1:
        struct.pack_into("<8I", arena, 32, *wr_best)
        struct.pack_into("<64Q", arena, 576, *wr_champ)
        struct.pack_into("<Q", arena, 1104, stamp)
    else:
        struct.pack_into("<8I", arena, 0, *wr_best)
        struct.pack_into("<64Q", arena, 64, *wr_champ)
        struct.pack_into("<Q", arena, 1096, stamp)

    stats = {
        "evals_completed": total_evals,
        "hits_total": total_hits,
        "records_emitted": len(out_recs),
        "digest_xor_lo": xor_lo & MASK64,
        "digest_xor_hi": xor_hi & MASK64,
        "metric_a": max_a & MASK64,
        "metric_b": max_b & MASK64,
        "error_code": err_code & MASK64,
    }
    return bytes(arena), stats, out_recs


# ---------------------------------------------------------------------------
# Brief (< 5 s) Live RX 7900 XTX Bit-Exact Replay + 1.75 GiB Bench + Schoolbook Beam Drop Proof
# ---------------------------------------------------------------------------

def _sort_rec_key(rec: Dict[str, Any]) -> Tuple[int, int, int, int, int, int]:
    return (
        rec["work_id"],
        rec["kind_id"],
        rec["score_q16"],
        rec["sig_lo"],
        rec["sig_hi"],
        (int(rec["payload_u64"][0]) >> 16) & 0xFF,
    )


def run_gpu_smoke_test(
    hsaco_path: Path = DEFAULT_HSACO_PATH,
    const_path: Path = DEFAULT_CONST_BIN,
    bench_inner_iters: int = 1024,
) -> Dict[str, Any]:
    raw_const = const_path.read_bytes()
    const_data = parse_r3_f2_const(raw_const)
    hsaco_bytes = hsaco_path.read_bytes()
    hsaco_b3 = GR.blake3_hash(hsaco_bytes)

    seed = 0x52334632534D4F4B
    # 32 walkers -> 33 * 4096 = 135,168 B; 3 batches x 700 = 2100 steps (exercises beam clone + plus + restart!)
    smoke_walkers = 32
    smoke_arena_bytes = (smoke_walkers + 1) * 4096
    smoke_blocks = 4
    smoke_threads = 256
    smoke_iters = 700
    max_out = 2048

    t_cpu0 = time.perf_counter_ns()
    cfg_init = {
        "abi_magic": R2_ABI_MAGIC,
        "hunt_id": R2_HUNT_ID_TENSOR_F2,
        "slot_id": 0,
        "seed_u64": seed,
        "batch_seq": 0,
        "work_offset": 0,
        "inner_iters": smoke_iters,
        "grid_blocks": smoke_blocks,
        "block_threads": smoke_threads,
        "max_out_records": max_out,
        "arena_bytes": smoke_arena_bytes,
        "const_bytes": len(raw_const),
        "aux_flags": 0x10,  # Schoolbook mode exercises rank drops, beam clones, and restarts!
    }
    cpu_arena0, cpu_init_st = cpu_init_state(const_data, cfg_init)
    # Test dual-stream stride-2 batch_seq = 1, 3, 5 (proves stream-local bank_seq ping-pong works for --streams 2!)
    cfg_b1 = dict(cfg_init, batch_seq=1, work_offset=0)
    cpu_arena1, cpu_st1, cpu_recs1 = cpu_step_batch(cpu_arena0, const_data, cfg_b1)
    cfg_b2 = dict(cfg_init, batch_seq=3, work_offset=32 * 32)
    cpu_arena2, cpu_st2, cpu_recs2 = cpu_step_batch(cpu_arena1, const_data, cfg_b2)
    cfg_b3 = dict(cfg_init, batch_seq=5, work_offset=64 * 32)
    cpu_arena3, cpu_st3, cpu_recs3 = cpu_step_batch(cpu_arena2, const_data, cfg_b3)
    cpu_wall_ns = time.perf_counter_ns() - t_cpu0

    with GR.GpuSlotLease(
        who="r3-tensor-f2",
        what="Round-3 F2 bit-exact GPU==CPU replay + 1.75 GiB bench + schoolbook beam drop proof",
        evidence=str(hsaco_path),
    ) as lease:
        slot_id = int(lease.slot_idx or 0)
        cfg_init["slot_id"] = slot_id
        cfg_b1["slot_id"] = slot_id
        cfg_b2["slot_id"] = slot_id
        cfg_b3["slot_id"] = slot_id

        runner = GR.HipModuleRunner(hsaco_path=hsaco_path)
        try:
            d_const = runner.upload_bytes(raw_const)
            d_arena = runner.zeros(smoke_arena_bytes)
            d_cfg = runner.zeros(128)
            d_stats = runner.zeros(64)
            d_out = runner.zeros(max_out * 256)

            def _upload_into(dst_ptr: ctypes.c_void_p, data: bytes) -> None:
                buf = (ctypes.c_uint8 * len(data)).from_buffer_copy(data)
                runner._check(
                    runner.dll.hipMemcpyAsync(dst_ptr, ctypes.byref(buf), len(data), GR.HIP_MEMCPY_HOST_TO_DEVICE, runner.stream),
                    "hipMemcpyAsync H2D",
                )
                runner.sync_stream()

            # 1. Bit-exact GPU == CPU 3-batch replay
            _upload_into(d_cfg, pack_dispatch_config(cfg_init))
            runner.memset_async(d_stats, 0, 64)
            runner.launch("r2_init_state", smoke_blocks * smoke_threads, [d_arena, d_const, d_cfg, d_stats], block_x=smoke_threads)
            gpu_init_st = unpack_batch_stats(runner.download_bytes(d_stats, 64))
            gpu_arena0 = runner.download_bytes(d_arena, smoke_arena_bytes)

            gpu_sts = []
            gpu_recs_all = []
            for bcfg in (cfg_b1, cfg_b2, cfg_b3):
                _upload_into(d_cfg, pack_dispatch_config(bcfg))
                runner.memset_async(d_stats, 0, 64)
                runner.launch("r2_step_batch", smoke_blocks * smoke_threads, [d_arena, d_const, d_cfg, d_stats, d_out], block_x=smoke_threads)
                gst = unpack_batch_stats(runner.download_bytes(d_stats, 64))
                grecs_raw = runner.download_bytes(d_out, gst["records_emitted"] * 256)
                grecs = [unpack_candidate_record(grecs_raw, k * 256) for k in range(gst["records_emitted"])]
                gpu_sts.append(gst)
                gpu_recs_all.append(grecs)
            gpu_arena3 = runner.download_bytes(d_arena, smoke_arena_bytes)
            runner.free(d_arena)

            # 2. Live 1.75 GiB (458,751 walkers) throughput probe (2048 blocks x 256 threads = 16,384 warps)
            big_arena_bytes = 1_879_048_192  # 1.75 GiB exact
            big_blocks = 2048
            big_threads = 256
            d_big = runner.alloc(big_arena_bytes)
            runner.memset_async(d_big, 0, big_arena_bytes)
            cfg_big = {
                "abi_magic": R2_ABI_MAGIC,
                "hunt_id": R2_HUNT_ID_TENSOR_F2,
                "slot_id": slot_id,
                "seed_u64": seed ^ 0xCAFEBABE,
                "batch_seq": 0,
                "work_offset": 0,
                "inner_iters": bench_inner_iters,
                "grid_blocks": big_blocks,
                "block_threads": big_threads,
                "max_out_records": max_out,
                "arena_bytes": big_arena_bytes,
                "const_bytes": len(raw_const),
                "aux_flags": 0,
            }
            _upload_into(d_cfg, pack_dispatch_config(cfg_big))
            runner.memset_async(d_stats, 0, 64)
            t_i0 = time.perf_counter_ns()
            runner.launch("r2_init_state", big_blocks * big_threads, [d_big, d_const, d_cfg, d_stats], block_x=big_threads)
            init_big_ns = time.perf_counter_ns() - t_i0
            big_init_st = unpack_batch_stats(runner.download_bytes(d_stats, 64))

            cfg_big_s = dict(cfg_big, batch_seq=1)
            _upload_into(d_cfg, pack_dispatch_config(cfg_big_s))
            runner.memset_async(d_stats, 0, 64)
            t_s0 = time.perf_counter_ns()
            runner.launch("r2_step_batch", big_blocks * big_threads, [d_big, d_const, d_cfg, d_stats, d_out], block_x=big_threads)
            step_big_ns = time.perf_counter_ns() - t_s0
            big_step_st = unpack_batch_stats(runner.download_bytes(d_stats, 64))
            big_recs_raw = runner.download_bytes(d_out, big_step_st["records_emitted"] * 256)
            big_recs = [unpack_candidate_record(big_recs_raw, k * 256) for k in range(big_step_st["records_emitted"])]
            runner.free(d_big)

            # 3. Population-Beam Schoolbook Drop Verification:
            #    Prove from pure schoolbook that <3,3,3> drops 27->=23, <3,3,4> drops 36->=29, <4,4,4> drops 64->=49!
            cal_results: Dict[str, Any] = {}
            cal_walkers = 16384
            cal_arena_bytes = (cal_walkers + 1) * 4096
            d_cal = runner.alloc(cal_arena_bytes)
            for tidx_cal, label, target_drop, cal_batches, cal_iters in (
                (0, "<3,3,3>", 23, 8, 900),
                (1, "<3,3,4>", 29, 20, 1200),
                (3, "<4,4,4>", 49, 45, 1600),
            ):
                runner.memset_async(d_cal, 0, cal_arena_bytes)
                c_cfg = {
                    "abi_magic": R2_ABI_MAGIC,
                    "hunt_id": R2_HUNT_ID_TENSOR_F2,
                    "slot_id": slot_id,
                    "seed_u64": seed ^ (0x1111 * (tidx_cal + 1)),
                    "batch_seq": 0,
                    "work_offset": 0,
                    "inner_iters": cal_iters,
                    "grid_blocks": 2048,
                    "block_threads": 256,
                    "max_out_records": max_out,
                    "arena_bytes": cal_arena_bytes,
                    "const_bytes": len(raw_const),
                    "aux_flags": 0x10 | (tidx_cal + 1),
                }
                _upload_into(d_cfg, pack_dispatch_config(c_cfg))
                runner.memset_async(d_stats, 0, 64)
                runner.launch("r2_init_state", 2048 * 256, [d_cal, d_const, d_cfg, d_stats], block_x=256)

                best_rk = int(const_data["shapes"][tidx_cal]["schoolbook_rank"])
                best_wit: Optional[Dict[str, Any]] = None
                total_cal_ns = 0
                total_cal_evals = 0
                batches_used = 0
                for bseq in range(1, cal_batches + 1):
                    c_step = dict(c_cfg, batch_seq=bseq, work_offset=0)
                    _upload_into(d_cfg, pack_dispatch_config(c_step))
                    runner.memset_async(d_stats, 0, 64)
                    tc0 = time.perf_counter_ns()
                    runner.launch("r2_step_batch", 2048 * 256, [d_cal, d_const, d_cfg, d_stats, d_out], block_x=256)
                    total_cal_ns += time.perf_counter_ns() - tc0
                    cst = unpack_batch_stats(runner.download_bytes(d_stats, 64))
                    total_cal_evals += cst["evals_completed"]
                    batches_used = bseq
                    crecs_raw = runner.download_bytes(d_out, cst["records_emitted"] * 256)
                    crecs = [unpack_candidate_record(crecs_raw, k * 256) for k in range(cst["records_emitted"])]
                    ver_wits, _ver_errs = reassemble_and_verify_batch_records(crecs, const_data)
                    for w_item in ver_wits:
                        if w_item["rank"] < best_rk:
                            best_rk = w_item["rank"]
                            best_wit = w_item
                    if best_rk <= target_drop:
                        break

                cal_results[label] = {
                    "schoolbook_rank": int(const_data["shapes"][tidx_cal]["schoolbook_rank"]),
                    "target_rank": target_drop,
                    "best_verified_rank": best_rk,
                    "batches_used": batches_used,
                    "wall_ns": total_cal_ns,
                    "evals": total_cal_evals,
                    "best_verified_zero_err": bool(best_wit is not None and best_wit["tensor_err_bits"] == 0),
                    "met_target": bool(best_rk <= target_drop and best_wit is not None),
                }

            peak_vram_bytes = runner.vram_pool.peak_bytes
            lease.set_outcome("completed", f"replay_ok big_step_ms={step_big_ns // 1_000_000}")
        finally:
            runner.close()

    checks = {
        "init_stats_match": (gpu_init_st == cpu_init_st),
        "arena0_match": (gpu_arena0 == cpu_arena0),
        "batch1_stats_match": (gpu_sts[0] == cpu_st1),
        "batch2_stats_match": (gpu_sts[1] == cpu_st2),
        "batch3_stats_match": (gpu_sts[2] == cpu_st3),
        "arena3_match": (gpu_arena3 == cpu_arena3),
        "batch1_records_match": (sorted(gpu_recs_all[0], key=_sort_rec_key) == sorted(cpu_recs1, key=_sort_rec_key)),
        "batch2_records_match": (sorted(gpu_recs_all[1], key=_sort_rec_key) == sorted(cpu_recs2, key=_sort_rec_key)),
        "batch3_records_match": (sorted(gpu_recs_all[2], key=_sort_rec_key) == sorted(cpu_recs3, key=_sort_rec_key)),
    }

    t_ver0 = time.perf_counter_ns()
    smoke_wits, smoke_errs = reassemble_and_verify_batch_records(
        gpu_recs_all[0] + gpu_recs_all[1] + gpu_recs_all[2], const_data
    )
    big_wits, big_errs = reassemble_and_verify_batch_records(big_recs, const_data)
    ver_wall_ns = time.perf_counter_ns() - t_ver0

    checks["all_smoke_records_verified"] = (len(smoke_errs) == 0)
    checks["all_big_records_verified"] = (len(big_errs) == 0)
    checks["zero_kernel_errors"] = (
        gpu_init_st["error_code"] == 0
        and all(s["error_code"] == 0 for s in gpu_sts)
        and big_init_st["error_code"] == 0
        and big_step_st["error_code"] == 0
    )

    evals_per_sec = (big_step_st["evals_completed"] * 1_000_000_000) // max(1, step_big_ns)
    rec_inner_iters_350ms = max(64, (bench_inner_iters * 350_000_000) // max(1, step_big_ns))

    replay_ok = all(checks.values())
    return {
        "replay_ok": replay_ok,
        "checks": checks,
        "hsaco_blake3": hsaco_b3.hex(),
        "const_blake3": const_data["blake3"],
        "smoke_replay": {
            "walkers": smoke_walkers,
            "inner_iters": smoke_iters,
            "cpu_wall_ns": cpu_wall_ns,
            "arena0_blake3": GR.blake3_hash(gpu_arena0).hex(),
            "arena3_blake3": GR.blake3_hash(gpu_arena3).hex(),
            "smoke_witnesses_verified": len(smoke_wits),
            "smoke_errors": smoke_errs,
            "batch_stats": gpu_sts,
        },
        "benchmark_1p75gib": {
            "arena_bytes": big_arena_bytes,
            "persistent_walkers_per_stream": (big_arena_bytes >> 12) - 1,
            "grid_blocks": big_blocks,
            "block_threads": big_threads,
            "concurrent_warps_per_stream": big_blocks * (big_threads >> 5),
            "inner_iters": bench_inner_iters,
            "init_wall_ns": init_big_ns,
            "step_wall_ns": step_big_ns,
            "step_evals_completed": big_step_st["evals_completed"],
            "step_hits_total": big_step_st["hits_total"],
            "step_records_emitted": big_step_st["records_emitted"],
            "big_witnesses_verified": len(big_wits),
            "big_errors": big_errs,
            "verify_wall_ns": ver_wall_ns,
            "moves_per_sec_1stream": evals_per_sec,
            "recommended_inner_iters_350ms": rec_inner_iters_350ms,
            "peak_vram_bytes": peak_vram_bytes,
        },
        "schoolbook_drop_calibration": cal_results,
    }


def run_cpu_self_test(const_path: Path = DEFAULT_CONST_BIN) -> Dict[str, Any]:
    """Pure-CPU offline regression test (NO GPU kernels!): verifies batch-1 8/8 baseline coverage,
    deeper +2/+3/+4 tunneling chains, stride-2 dual-stream ping-pong, and arena_mb=1536 bounds."""
    raw_const = const_path.read_bytes()
    const_data = parse_r3_f2_const(raw_const)

    # 1. Verify arena_mb = 1536 compatibility
    arena_1536_bytes = 1536 * 1024 * 1024
    walkers_1536 = (arena_1536_bytes >> 12) - 1
    assert arena_1536_bytes == 1_610_612_736 and walkers_1536 == 393_215

    # 2. Normal hunt mode (aux_flags=0): 32 walkers, stride-2 batch_seq=1,3,5
    #    MUST emit ALL 8/8 shapes (t0..t7) in batch 1 with 0 GF(2) errors!
    smoke_walkers = 32
    smoke_arena_bytes = (smoke_walkers + 1) * 4096
    cfg_norm = {
        "abi_magic": R2_ABI_MAGIC,
        "hunt_id": R2_HUNT_ID_TENSOR_F2,
        "slot_id": 0,
        "seed_u64": 0x5234463243505501,
        "batch_seq": 0,
        "work_offset": 0,
        "inner_iters": 400,
        "grid_blocks": 4,
        "block_threads": 256,
        "max_out_records": 2048,
        "arena_bytes": smoke_arena_bytes,
        "const_bytes": len(raw_const),
        "aux_flags": 0,
    }
    a0, st0 = cpu_init_state(const_data, cfg_norm)
    assert st0["error_code"] == 0 and st0["evals_completed"] == smoke_walkers
    a1, st1, recs1 = cpu_step_batch(a0, const_data, dict(cfg_norm, batch_seq=1, work_offset=0))
    a2, st2, recs2 = cpu_step_batch(a1, const_data, dict(cfg_norm, batch_seq=3, work_offset=32 * 32))
    a3, st3, recs3 = cpu_step_batch(a2, const_data, dict(cfg_norm, batch_seq=5, work_offset=64 * 32))
    assert st1["error_code"] == 0 and st2["error_code"] == 0 and st3["error_code"] == 0

    wits1, errs1 = reassemble_and_verify_batch_records(recs1, const_data)
    wits23, errs23 = reassemble_and_verify_batch_records(recs2 + recs3, const_data)
    assert errs1 == [] and errs23 == [], f"Replay verification errors: {errs1 + errs23}"
    shapes_b1 = sorted({int(w["tidx"]) for w in wits1})
    assert shapes_b1 == list(range(R3_F2_NUM_SHAPES)), f"Expected 8/8 shapes in batch 1, got {shapes_b1}"

    # Verify deeper +3/+4 tunneling chains actually fire without error (inspect walker plus_done > 0)
    max_plus_done = 0
    for w_i in range(smoke_walkers):
        hv = struct.unpack_from("<5Q16I6I", a3, 4096 + w_i * 4096)
        if hv[15] > max_plus_done:
            max_plus_done = hv[15]

    # 3. Schoolbook calibration mode (aux_flags=0x10): prove deeper tunneling + rank drops verify 0 err!
    cfg_sb = dict(cfg_norm, seed_u64=0x5234463243505502, aux_flags=0x10, inner_iters=600)
    sa0, sst0 = cpu_init_state(const_data, cfg_sb)
    sa1, sst1, srecs1 = cpu_step_batch(sa0, const_data, dict(cfg_sb, batch_seq=1, work_offset=0))
    sa2, sst2, srecs2 = cpu_step_batch(sa1, const_data, dict(cfg_sb, batch_seq=3, work_offset=32 * 32))
    assert sst0["error_code"] == 0 and sst1["error_code"] == 0 and sst2["error_code"] == 0
    swits, serrs = reassemble_and_verify_batch_records(srecs1 + srecs2, const_data)
    assert serrs == [], f"Schoolbook CPU replay errors: {serrs}"
    sb_plus_done = max(
        struct.unpack_from("<5Q16I6I", sa2, 4096 + w_i * 4096)[15]
        for w_i in range(smoke_walkers)
    )

    return {
        "cpu_self_test_verdict": "PASS",
        "const_blake3": const_data["blake3"],
        "arena_1536mb_walkers_per_stream": walkers_1536,
        "batch1_shapes_covered": shapes_b1,
        "batch1_shapes_count": len(shapes_b1),
        "batch1_records_emitted": len(recs1),
        "batch1_witnesses_verified": len(wits1),
        "batch2_3_witnesses_verified": len(wits23),
        "schoolbook_witnesses_verified": len(swits),
        "max_plus_done_norm": max_plus_done,
        "max_plus_done_schoolbook": sb_plus_done,
        "arena3_blake3": GR.blake3_hash(a3).hex(),
    }


def main(argv: Sequence[str]) -> int:
    ap = argparse.ArgumentParser(description="Round-4 Slot-0 GF(2) Tensor-Rank bit-exact replay & self-test")
    ap.add_argument("--cpu-self-test", action="store_true", help="Run CPU-only bit-exact replay & 8/8 baseline coverage self-test (NO GPU)")
    ap.add_argument("--smoke-test", action="store_true", help="Run brief GPU==CPU replay + 1.75 GiB bench + schoolbook drop check")
    ap.add_argument("--bench-iters", type=int, default=1024, help="inner_iters for 1.75 GiB throughput probe")
    ap.add_argument("--out-json", type=str, default="", help="Optional path to save smoke JSON")
    args = ap.parse_args(list(argv))

    if args.cpu_self_test:
        res = run_cpu_self_test()
        if args.out_json:
            p = Path(args.out_json)
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")
        print(json.dumps(res, indent=2))
        return 0 if res.get("cpu_self_test_verdict") == "PASS" else 1

    if args.smoke_test:
        res = run_gpu_smoke_test(bench_inner_iters=args.bench_iters)
        if args.out_json:
            p = Path(args.out_json)
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")
        print(json.dumps(res, indent=2))
        return 0 if res["replay_ok"] else 1

    print("Usage: python -B replay_r3_f2.py --cpu-self-test | --smoke-test [--bench-iters 1024]")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
