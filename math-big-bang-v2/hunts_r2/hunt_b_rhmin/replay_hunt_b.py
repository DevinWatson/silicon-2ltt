r"""100% Bit-Exact Pure-Integer CPU Reference Replay & GPU Smoke Tester for Round-2 Hunt B (`RH-Min`).

Mirrors `hunts_r2/hunt_b_rhmin/r2_hunt_b_rhmin.hip` bit-for-bit across:
  - `r2_init_state` (canonical `SplitMix64(BLAKE3_u64("SG3:RNG", seed||0||2||idx))` full arena)
  - `r2_step_batch` (`kind_id = 1` u128 carry/quadric, `kind_id = 2` 16-Beurling k=64 falsifier,
    `kind_id = 3` N=512..1024 Weil Rayleigh descent + exact fixed-point Levinson-Durbin)
  - Standalone O(1) mathematical verification of any individual `R2CandidateRecord`

Strictly ZERO floats (`verify_v3` Tier-1 clean: no `float`, no `/`, no dynamic `**`/`pow`).
Scope Disclaimer (`AGENTS.md`):
  NO route to proving or disproving RH is claimed and none is known.
  Finite-width Weil positivity, 16-Beurling falsification, and carry-dictionary scans say NOTHING
  about the location of Riemann zeta zeros.
"""

from __future__ import annotations

import argparse
import ctypes
import json
import struct
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, NamedTuple, Sequence, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import gpu_runtime as GR  # noqa: E402
from hunts_r2.hunt_b_rhmin import build_const_b as BCB  # noqa: E402

# ---------------------------------------------------------------------------
# Frozen `R2_ABI_V1` Structs (Mirror `hunts_r2/native/r2_abi.h` Verbatim!)
# ---------------------------------------------------------------------------

R2_ABI_MAGIC: int = 0x3156494241325200
R2_QUEUE_FILE_MAGIC: int = 0x3156513252424200
R2_HUNT_ID_RHMIN: int = 2
R2_PAYLOAD_U64_COUNT: int = 24

ST_CFG = struct.Struct("<QIIQQQIIIIQQQ4Q16x")
ST_STATS = struct.Struct("<8Q")
ST_REC = struct.Struct("<QQQIIqqQQ24Q")
ST_QHDR = struct.Struct("<QIIIIQQQQQQ32s2Q8x")
ST_SLOT = struct.Struct("<8Q")

assert ST_CFG.size == 128
assert ST_STATS.size == 64
assert ST_REC.size == 256
assert ST_QHDR.size == 128
assert ST_SLOT.size == 64

MASK32: int = 0xFFFFFFFF
MASK64: int = 0xFFFFFFFFFFFFFFFF
MASK128: int = (1 << 128) - 1

DEFAULT_HSACO: Path = Path(r"E:\math-big-bang-v2\hunts_r2\hsaco\r2_hunt_b_rhmin.hsaco")
DEFAULT_CONST: Path = BCB.DEFAULT_CONST_OUT


class DispatchCfg(NamedTuple):
    abi_magic: int
    hunt_id: int
    slot_id: int
    seed_u64: int
    batch_seq: int
    work_offset: int
    inner_iters: int
    grid_blocks: int
    block_threads: int
    max_out_records: int
    arena_bytes: int
    const_bytes: int
    aux_flags: int


class BatchStats(NamedTuple):
    evals_completed: int
    hits_total: int
    records_emitted: int
    digest_xor_lo: int
    digest_xor_hi: int
    metric_a: int
    metric_b: int
    error_code: int


class CandidateRec(NamedTuple):
    seed_u64: int
    batch_seq: int
    work_id: int
    hunt_id: int
    kind_id: int
    score_q16: int
    secondary_metric: int
    sig_lo: int
    sig_hi: int
    payload_u64: Tuple[int, ...]


def pack_cfg(c: DispatchCfg) -> bytes:
    return ST_CFG.pack(
        c.abi_magic,
        c.hunt_id,
        c.slot_id,
        c.seed_u64 & MASK64,
        c.batch_seq & MASK64,
        c.work_offset & MASK64,
        c.inner_iters & MASK32,
        c.grid_blocks & MASK32,
        c.block_threads & MASK32,
        c.max_out_records & MASK32,
        c.arena_bytes & MASK64,
        c.const_bytes & MASK64,
        c.aux_flags & MASK64,
        0,
        0,
        0,
        0,
    )


def unpack_stats(raw: bytes) -> BatchStats:
    return BatchStats(*ST_STATS.unpack_from(raw, 0))


def unpack_rec(raw: bytes, offset: int = 0) -> CandidateRec:
    vals = ST_REC.unpack_from(raw, offset)
    return CandidateRec(
        seed_u64=vals[0],
        batch_seq=vals[1],
        work_id=vals[2],
        hunt_id=vals[3],
        kind_id=vals[4],
        score_q16=vals[5],
        secondary_metric=vals[6],
        sig_lo=vals[7],
        sig_hi=vals[8],
        payload_u64=tuple(vals[9:33]),
    )


def canonical_rec_key(r: CandidateRec) -> Tuple[int, int, int, int, int]:
    return (r.work_id, r.kind_id, r.score_q16, r.sig_lo, r.sig_hi)


# ---------------------------------------------------------------------------
# Bit-Exact Pure-Integer Primitives Mirroring `r2_hunt_b_rhmin.hip`
# ---------------------------------------------------------------------------

def _s32(x: int) -> int:
    u = x & MASK32
    return u - (1 << 32) if (u & 0x80000000) else u


def _s64(x: int) -> int:
    u = x & MASK64
    return u - (1 << 64) if (u & (1 << 63)) else u


def sm64_mix(z: int) -> int:
    z &= MASK64
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
    return (z ^ (z >> 31)) & MASK64


def sm64_next(st: int) -> Tuple[int, int]:
    st = (st + 0x9E3779B97F4A7C15) & MASK64
    return (st, sm64_mix(st))


def sg3_rng_seed(seed: int, epoch: int, kernel_id: int, work_id: int) -> int:
    return GR.sg3_rng_seed(seed, epoch, kernel_id, work_id)


def clmul64_wide(a: int, b: int) -> Tuple[int, int]:
    a &= MASK64
    b &= MASK64
    rlo = 0
    rhi = 0
    for i in range(64):
        if (b >> i) & 1:
            if i == 0:
                rlo ^= a
            else:
                rlo ^= (a << i) & MASK64
                rhi ^= (a >> (64 - i)) & MASK64
    return (rlo, rhi)


def clmul64_lo(a: int, b: int) -> int:
    a &= MASK64
    b &= MASK64
    rlo = 0
    for i in range(64):
        if (b >> i) & 1:
            rlo ^= (a << i) & MASK64
    return rlo


def clmul_pow_128(base: int, k: int) -> int:
    rlo = 1
    rhi = 0
    plo = base & MASK64
    phi = 0
    e = k
    while e > 0:
        if e & 1:
            t00_lo, t00_hi = clmul64_wide(rlo, plo)
            t01 = clmul64_lo(rlo, phi)
            t10 = clmul64_lo(rhi, plo)
            rlo = t00_lo
            rhi = (t00_hi ^ t01 ^ t10) & MASK64
        e >>= 1
        if e > 0:
            s00_lo, s00_hi = clmul64_wide(plo, plo)
            plo = s00_lo
            phi = s00_hi
    return ((rhi << 64) | rlo) & MASK128


def ipow128(m: int, k: int) -> int:
    res = 1
    base = m & MASK64
    e = k
    while e > 0:
        if e & 1:
            res = (res * base) & MASK128
        e >>= 1
        if e > 0:
            base = (base * base) & MASK128
    return res


def iroot128_k(x: int, k: int) -> int:
    if k == 3:
        max_bits = 38
    elif k == 4:
        max_bits = 30
    elif k == 5:
        max_bits = 24
    elif k == 6:
        max_bits = 20
    elif k == 7:
        max_bits = 17
    elif k == 8:
        max_bits = 15
    else:
        max_bits = 60
    lo = 0
    hi = 1 << max_bits
    for _ in range(max_bits):
        mid = (lo + hi) >> 1
        if ipow128(mid, k) <= x:
            lo = mid
        else:
            hi = mid
    return lo


def udiv_frac_q(num: int, den: int, shift: int) -> int:
    rem = num & MASK64
    quo = 0
    for _ in range(shift):
        rem = (rem << 1) & MASK64
        quo = (quo << 1) & MASK64
        if rem >= den:
            rem = (rem - den) & MASK64
            quo |= 1
    return quo


def udiv128_cap30(num: int, den: int) -> int:
    if num >= (den << 30):
        return 0x3FFFFFFF
    q = 0
    rem = num
    for b in range(29, -1, -1):
        sh = den << b
        if rem >= sh:
            rem -= sh
            q |= 1 << b
    return q


def pop64(x: int) -> int:
    return (x & MASK64).bit_count()


# ---------------------------------------------------------------------------
# Sub-Track Evaluators Mirroring GPU Kernel Bit-for-Bit
# ---------------------------------------------------------------------------

def eval_weil32_8tap(w32_row: Sequence[int], p0: int, p1: int) -> int:
    acc = 0
    for a in range(8):
        ta = ((p0 >> (a * 16)) if a < 4 else (p1 >> ((a - 4) * 16))) & 0xFFFF
        pa = ta & 31
        ca = ((ta >> 5) & 31) - 15
        if ca == 0:
            continue
        acc += (ca * ca) * w32_row[0]
        for b in range(a + 1, 8):
            tb = ((p0 >> (b * 16)) if b < 4 else (p1 >> ((b - 4) * 16))) & 0xFFFF
            pb = tb & 31
            cb = ((tb >> 5) & 31) - 15
            if cb == 0:
                continue
            d = pa - pb if pa >= pb else pb - pa
            acc += (2 * ca * cb) * w32_row[d]
    return acc


def eval_beurling_inv_single(
    fam: int,
    sys_idx: int,
    const_tbl: BCB.HuntBConstTable,
    p0: int,
    p1: int,
) -> int:
    if fam == 0:
        li_s = const_tbl.li_table[sys_idx]
        acc = 0
        for t in range(8):
            lane = ((p0 >> (t * 16)) if t < 4 else (p1 >> ((t - 4) * 16))) & 0xFFFF
            idx = lane & 63
            coef = ((lane >> 6) & 31) - 15
            acc += coef * li_s[idx]
        return acc
    if fam == 1:
        li_s = const_tbl.li_table[sys_idx]
        acc = 0
        for r in range(3):
            ia = (p0 >> (r * 12)) & 63
            ib = (p0 >> (r * 12 + 6)) & 63
            if r == 2:
                ia = (ia & 31) | 32
                ib = (ib & 31) | 32
            cr = ((p1 >> (r * 4)) & 15) - 7
            if r == 1:
                cr = -cr
            acc += (cr * (li_s[ia] >> 12)) * (li_s[ib] >> 12)
        return acc
    if fam == 2:
        return eval_weil32_8tap(const_tbl.w32_table[sys_idx], p0, p1)
    sc_s = const_tbl.schur32_table[sys_idx]
    acc = 0
    for t in range(6):
        lane = ((p0 >> (t * 16)) if t < 3 else (p1 >> ((t - 3) * 16))) & 0xFFFF
        idx = 8 + (lane & 23)
        if idx >= 32:
            idx = 31
        coef = ((lane >> 5) & 15) - 3
        acc += coef * sc_s[idx]
    return acc


def eval_weil_16tap(w_row: Sequence[int], n_mask: int, v0: int, v1: int, v2: int, v3: int) -> Tuple[int, int]:
    acc = 0
    den = 0
    vs = (v0, v1, v2, v3)
    for a in range(16):
        ta = (vs[a >> 2] >> ((a & 3) * 16)) & 0xFFFF
        pa = ta & n_mask
        ca = ((ta >> 10) & 63) - 31
        if ca == 0:
            continue
        ca2 = ca * ca
        den += ca2
        acc += ca2 * w_row[0]
        for b in range(a + 1, 16):
            tb = (vs[b >> 2] >> ((b & 3) * 16)) & 0xFFFF
            pb = tb & n_mask
            cb = ((tb >> 10) & 63) - 31
            if cb == 0:
                continue
            d = pa - pb if pa >= pb else pb - pa
            cross = 2 * ca * cb
            if d == 0:
                den += cross
            acc += cross * w_row[d]
    return (acc, den if den > 0 else 0)


def run_levinson16_cpu(w_row: Sequence[int], stride: int) -> Tuple[int, int, int, int]:
    q28 = 1 << 28
    a_arr = [0] * 16
    a_arr[0] = q28
    d0 = w_row[0]
    d_cur = d0
    all_pos = 1 if d0 > 0 else 0
    max_k2 = 0
    max_k_idx = 0

    for k in range(1, 16):
        if all_pos == 0:
            break
        e_q28 = 0
        for j in range(k):
            e_q28 += a_arr[j] * w_row[(k - j) * stride]
        e_val = e_q28 >> 28
        neg = 0 if e_val < 0 else 1
        abs_e = -e_val if e_val < 0 else e_val
        if abs_e >= d_cur:
            all_pos = 0
            d_cur = 0
            break
        abs_kap = udiv_frac_q(abs_e, d_cur, 28)
        kap = -abs_kap if neg != 0 else abs_kap

        j = 1
        while (j << 1) < k:
            aj = a_arr[j]
            akj = a_arr[k - j]
            nj = aj + ((kap * akj) >> 28)
            nkj = akj + ((kap * aj) >> 28)
            a_arr[j] = _s32(nj)
            a_arr[k - j] = _s32(nkj)
            j += 1
        if (k & 1) == 0:
            mid = k >> 1
            am = a_arr[mid]
            a_arr[mid] = _s32(am + ((kap * am) >> 28))
        a_arr[k] = _s32(kap)

        k2_q28 = (abs_kap * abs_kap) >> 28
        if k2_q28 >= q28:
            all_pos = 0
            d_cur = 0
            break
        if k >= 2 and k2_q28 > max_k2:
            max_k2 = k2_q28
            max_k_idx = k
        d_cur = (d_cur * (q28 - k2_q28)) >> 28
        if d_cur <= 0:
            all_pos = 0
            break

    if all_pos != 0 and 0 < d_cur < d0:
        min_d = udiv_frac_q(d_cur, d0, 28)
    elif all_pos != 0:
        min_d = q28
    else:
        min_d = 0
    return (all_pos, min_d, max_k2, max_k_idx)


# ---------------------------------------------------------------------------
# Full Bit-Exact CPU Replay of `r2_init_state` & `r2_step_batch`
# ---------------------------------------------------------------------------

def cpu_r2_init_state(
    const_tbl: BCB.HuntBConstTable,
    cfg: DispatchCfg,
) -> Tuple[List[List[int]], BatchStats]:
    err = 0
    if cfg.abi_magic != R2_ABI_MAGIC:
        err |= 0x100
    if cfg.hunt_id != R2_HUNT_ID_RHMIN:
        err |= 0x200
    if cfg.block_threads != 256:
        err |= 0x400
    if cfg.arena_bytes < 65536:
        err |= 0x800
    if cfg.const_bytes != BCB.HB_CONST_TOTAL_BYTES:
        err |= 0x2000
    if err != 0:
        return ([], BatchStats(0, 0, 0, 0, 0, 0, 0, err))

    num_slots = cfg.arena_bytes >> 6
    slots: List[List[int]] = []
    xlo = 0
    xhi = 0
    for idx in range(num_slots):
        st = sg3_rng_seed(cfg.seed_u64, 0, R2_HUNT_ID_RHMIN, idx)
        st, s1 = sm64_next(st)
        st, s2 = sm64_next(st)
        st, s3 = sm64_next(st)
        st, s4 = sm64_next(st)
        st, s5 = sm64_next(st)
        slots.append([st, 0xFFFFFFFF, s2, s3, s4, s5, 0x3FFFFFFF, s1 & 0xFFFF])
        xlo ^= (st ^ s2 ^ s4) & MASK64
        xhi ^= (s1 ^ s3 ^ s5) & MASK64
    return (slots, BatchStats(num_slots, 0, 0, xlo, xhi, 0, 0, 0))


def serialize_arena(slots: Sequence[Sequence[int]]) -> bytes:
    return b"".join(ST_SLOT.pack(*sl) for sl in slots)


def _expand_compact_win_cpu(
    win: Dict[str, int],
    const_tbl: BCB.HuntBConstTable,
    seed_u64: int,
    batch_seq: int,
    kind_id: int,
) -> CandidateRec:
    pay = [0] * R2_PAYLOAD_U64_COUNT
    sec = 0
    sig_lo = win["a0"]
    sig_hi = win["a1"]
    tag = win["tag"]
    a0, a1, a2, a3 = win["a0"], win["a1"], win["a2"], win["a3"]

    if kind_id == 1:
        submode = tag & 0xFF
        pay[0] = submode
        if submode == 2:
            m_carry = (tag >> 8) & 0xFF
            a_carry = (tag >> 16) & 0xFF
            pop_a = (tag >> 24) & 0xFF
            sec = m_carry
            sig_lo = (a0 ^ a1) & MASK64
            sig_hi = (a2 ^ (m_carry << 48)) & MASK64
            pay[13] = a0
            pay[14] = a1
            pay[15] = a2
            pay[16] = m_carry
            pay[17] = a_carry
            pay[18] = pop_a
            pay[19] = a3
        else:
            k = (tag >> 8) & 0xFF
            q = (tag >> 16) & 0xFF
            r_sign = (tag >> 24) & 3
            j_idx = (tag >> 26) & 0x3F
            n_v = ((a1 << 64) | a0) & MASK128
            qn = (q * n_v) & MASK128
            cl_lo, cl_hi = clmul64_wide(q, a0)
            cl_hi2 = clmul64_lo(q, a1)
            cl_qn = (((cl_hi ^ cl_hi2) << 64) | cl_lo) & MASK128
            cl_mk = clmul_pow_128(a2, k)
            rem_f2 = (cl_qn ^ cl_mk) & MASK128
            f2_pop = pop64(rem_f2) + pop64(rem_f2 >> 64)
            sec = _s64(a3)
            sig_lo = ((qn & MASK64) ^ (rem_f2 & MASK64)) & MASK64
            sig_hi = (((qn >> 64) & MASK64) ^ ((rem_f2 >> 64) & MASK64)) & MASK64
            pay[1] = k
            pay[2] = q
            pay[3] = a0
            pay[4] = a1
            pay[5] = a2
            pay[6] = a3
            pay[7] = 0
            pay[8] = r_sign
            pay[9] = qn & MASK64
            pay[10] = (qn >> 64) & MASK64
            pay[11] = rem_f2 & MASK64
            pay[12] = (rem_f2 >> 64) & MASK64
            pay[16] = f2_pop
            pay[20] = j_idx
    elif kind_id == 2:
        fam = tag
        sec = _s64(a3)
        sig_lo = (a0 ^ (fam << 60)) & MASK64
        sig_hi = (a1 ^ a2) & MASK64
        pay[0] = fam
        pay[1] = a0
        pay[2] = a1
        pay[3] = a2
        pay[7] = a3
        pay[9] = 16
        pay[10] = 0
    else:
        submode = tag & 0xFF
        use_1024 = (tag >> 8) & 1
        n_w = 1024 if use_1024 else 512
        pay[0] = submode
        pay[1] = n_w
        if submode == 1:
            w_cur = const_tbl.w1024 if use_1024 else const_tbl.w512
            n_mask = 1023 if use_1024 else 511
            num, den = eval_weil_16tap(w_cur, n_mask, a0, a1, a2, a3)
            rq_q30 = udiv128_cap30(num << 30, den * w_cur[0]) if (den > 0 and num > 0) else 0x3FFFFFFF
            sec = _s64(rq_q30)
            sig_lo = (a0 ^ a1) & MASK64
            sig_hi = (a2 ^ a3 ^ (n_w << 48)) & MASK64
            pay[2] = a0
            pay[3] = a1
            pay[4] = a2
            pay[5] = a3
            pay[6] = num & MASK64
            pay[7] = (num >> 64) & MASK64
            pay[8] = den & MASK64
            pay[9] = rq_q30 & MASK64
            pay[10] = w_cur[0] & MASK64
        else:
            stride = (tag >> 16) & 0xFF
            k_idx = (tag >> 24) & 0xFF
            sec = _s64(a1)
            sig_lo = ((n_w << 32) | (stride << 16) | k_idx) & MASK64
            sig_hi = (a0 ^ a1) & MASK64
            pay[2] = stride
            pay[3] = k_idx
            pay[4] = a2
            pay[5] = a0
            pay[6] = a1

    return CandidateRec(
        seed_u64=seed_u64 & MASK64,
        batch_seq=batch_seq & MASK64,
        work_id=win["work_id"] & MASK64,
        hunt_id=R2_HUNT_ID_RHMIN,
        kind_id=kind_id,
        score_q16=_s64(win["score_q16"]),
        secondary_metric=sec,
        sig_lo=sig_lo & MASK64,
        sig_hi=sig_hi & MASK64,
        payload_u64=tuple(p & MASK64 for p in pay),
    )


def cpu_r2_step_batch(
    slots: List[List[int]],
    const_tbl: BCB.HuntBConstTable,
    cfg: DispatchCfg,
) -> Tuple[BatchStats, List[CandidateRec]]:
    num_slots = cfg.arena_bytes >> 6
    top_bit = num_slots.bit_length() - 1
    pow2 = 1 << top_bit
    mask = pow2 - 1
    batch_off = (cfg.batch_seq * 524288) & mask
    bank_shift = (num_slots - pow2) if (cfg.batch_seq & 1) else 0
    inner_iters = cfg.inner_iters if cfg.inner_iters > 0 else 1
    force_kind = cfg.aux_flags & 3

    tot_evals = 0
    tot_hits = 0
    tot_xlo = 0
    tot_xhi = 0
    tot_err = 0
    tot_ma = 0
    tot_mb = 0
    emitted: List[CandidateRec] = []

    for wg in range(cfg.grid_blocks):
        kind_id = force_kind if force_kind != 0 else (1 if (wg & 3) < 2 else (2 if (wg & 3) == 2 else 3))
        wg_best_key = 0
        wg_best_win: Dict[str, int] = {}

        for ltid in range(256):
            gid = wg * 256 + ltid
            gid_wrapped = gid & mask
            slot_idx = batch_off + gid_wrapped + bank_shift
            if slot_idx >= num_slots:
                slot_idx -= num_slots
            if slot_idx >= num_slots:
                slot_idx -= num_slots
            sl = slots[slot_idx]
            work_base = (cfg.work_offset + gid * inner_iters) & MASK64

            win: Dict[str, int] = {"found": 0, "tag": 0, "score_q16": 0, "work_id": 0, "a0": 0, "a1": 0, "a2": 0, "a3": 0}
            loc_evals = 0
            loc_hits = 0
            loc_xlo = 0
            loc_xhi = 0
            loc_err = 0
            loc_ma = 0
            loc_mb = 0

            if kind_id == 1:
                st = (sl[0] ^ sm64_mix((cfg.batch_seq + 0xA5A5A5A55A5A5A5A) & MASK64)) & MASK64
                best_carry_seen = sl[1] & 0xFFFFFFFF
                best_k1_sc = (sl[7] >> 32) & 0xFFFFFFFF
                for it in range(inner_iters):
                    wid = (work_base + it) & MASK64
                    st, a_lo = sm64_next(st)
                    st, b_lo = sm64_next(st)
                    st, c_lo = sm64_next(st)
                    st, raw_hi = sm64_next(st)

                    ka = a_lo & 0x7FFFFFFFFFFFFFFF
                    kb = b_lo & 0x7FFFFFFFFFFFFFFF
                    ksum = (ka + kb) & MASK64
                    add_carries = pop64(ksum ^ ka ^ kb)
                    if (pop64(ka) + pop64(kb)) != (pop64(ksum) + add_carries):
                        loc_err |= 1

                    prod_z = a_lo * b_lo
                    m_lo = prod_z & MASK64
                    m_hi = (prod_z >> 64) & MASK64
                    cl_lo, cl_hi = clmul64_wide(a_lo, b_lo)
                    mul_carry_bits = pop64(m_lo ^ cl_lo) + pop64(m_hi ^ cl_hi)
                    pop_a = pop64(a_lo)
                    pop_b = pop64(b_lo)

                    fs_lo, fs_hi = clmul64_wide(a_lo ^ b_lo, a_lo ^ b_lo)
                    fa_lo, fa_hi = clmul64_wide(a_lo, a_lo)
                    fb_lo, fb_hi = clmul64_wide(b_lo, b_lo)
                    if ((fs_lo ^ fa_lo ^ fb_lo) | (fs_hi ^ fa_hi ^ fb_hi)) != 0:
                        loc_err |= 2

                    d_lhs = clmul64_lo(a_lo, b_lo ^ c_lo)
                    d_ac = clmul64_lo(a_lo, c_lo)
                    if (d_lhs ^ cl_lo ^ d_ac) != 0:
                        loc_err |= 4
                    loc_evals += 2
                    loc_xlo ^= (m_lo ^ cl_lo ^ d_lhs) & MASK64
                    loc_xhi ^= (m_hi ^ cl_hi ^ mul_carry_bits) & MASK64

                    if pop_a >= 28 and pop_b >= 28 and mul_carry_bits <= 32:
                        loc_hits += 1
                        sc = (1 << 25) + ((128 - mul_carry_bits) << 16) + ((pop_a + pop_b) << 8)
                        if mul_carry_bits < best_carry_seen:
                            best_carry_seen = mul_carry_bits
                        if sc > best_k1_sc:
                            best_k1_sc = sc & 0xFFFFFFFF
                            if win["found"] == 0 or sc > win["score_q16"]:
                                win["found"] = 1
                                win["tag"] = (2 | (mul_carry_bits << 8) | (add_carries << 16) | (pop_a << 24)) & MASK32
                                win["score_q16"] = sc
                                win["work_id"] = wid
                                win["a0"] = a_lo
                                win["a1"] = b_lo
                                win["a2"] = c_lo
                                win["a3"] = pop_b

                    for j in range(6):
                        k = 2 + ((it + j) & 7)
                        if k > 8:
                            k = 3
                        q = 1 + (((raw_hi >> (j * 4)) & 7) << 1)
                        st, rn = sm64_next(st)
                        st, rh = sm64_next(st)

                        if j < 4:
                            n_hi_bits = 44 if k == 3 else 50
                            n_hi_mask = (1 << n_hi_bits) - 1
                            n_val = ((rh & n_hi_mask) << 64) | (rn | 1)
                            if n_val < 3:
                                n_val = 3
                        else:
                            mb_tbl = {2: 46, 3: 32, 4: 24, 5: 20, 6: 16, 7: 14, 8: 12}
                            mb = mb_tbl[k]
                            m_seed = (rn & ((1 << mb) - 1)) | (1 << (mb - 2)) | 1
                            mk = ipow128(m_seed, k)
                            delta = (rh & 0x3FF) - 512
                            if delta >= 0:
                                qn_t = (mk + delta) & MASK128
                            else:
                                ad = -delta
                                qn_t = (mk - ad) if mk > ad else mk
                            q = 1
                            n_val = qn_t | 1

                        qn = (q * n_val) & MASK128
                        m0 = iroot128_k(qn, k)
                        m1 = m0 + 1
                        p0_k = ipow128(m0, k)
                        p1_k = ipow128(m1, k)
                        if qn < p0_k or qn >= p1_k:
                            loc_err |= 8
                        d0 = qn - p0_k
                        d1 = p1_k - qn
                        r_sign = 0 if d0 <= d1 else 1
                        m_near = m0 if r_sign == 0 else m1
                        abs_r = d0 if r_sign == 0 else d1
                        gap = p1_k - p0_k
                        if (abs_r << 1) > gap:
                            loc_err |= 16
                        loc_evals += 1

                        abs_r_lo = abs_r & MASK64
                        abs_r_hi = (abs_r >> 64) & MASK64
                        loc_xlo ^= ((qn & MASK64) ^ abs_r_lo ^ m_near) & MASK64
                        loc_xhi ^= (((qn >> 64) & MASK64) ^ abs_r_hi ^ (k << 56)) & MASK64

                        is_exact_zero = abs_r_hi == 0 and abs_r_lo == 0 and k >= 3
                        is_ultra_near = abs_r_hi == 0 and abs_r_lo <= 8 and k >= 4 and m_near >= 1024
                        if is_exact_zero or is_ultra_near:
                            loc_hits += 1
                            qn_pop = pop64(qn) + pop64(qn >> 64)
                            emit_ok = (
                                (j < 4)
                                or (is_exact_zero and 3 <= k <= 6 and qn_pop <= 28)
                                or (cfg.batch_seq == 0 and wg < 4 and is_exact_zero)
                            )
                            if emit_ok:
                                sp = (128 - qn_pop) if qn_pop < 128 else 0
                                sc = ((1 << 26) if j < 4 else 0) + (sp << 16) + (k << 12) + (m_near & 0xFFF)
                                if sc > best_k1_sc:
                                    best_k1_sc = sc & 0xFFFFFFFF
                                    if win["found"] == 0 or sc > win["score_q16"]:
                                        win["found"] = 1
                                        win["tag"] = (
                                            (1 if is_exact_zero else 3)
                                            | (k << 8)
                                            | (q << 16)
                                            | (r_sign << 24)
                                            | (j << 26)
                                        ) & MASK32
                                        win["score_q16"] = sc
                                        win["work_id"] = wid
                                        win["a0"] = n_val & MASK64
                                        win["a1"] = (n_val >> 64) & MASK64
                                        win["a2"] = m_near
                                        win["a3"] = abs_r_lo

                sl[0] = st
                sl[1] = (sl[1] & 0xFFFFFFFF00000000) | (best_carry_seen & 0xFFFFFFFF)
                sl[7] = ((best_k1_sc & 0xFFFFFFFF) << 32) | ((sl[7] + inner_iters) & 0xFFFFFFFF)
                loc_ma = loc_hits

            elif kind_id == 2:
                st = (sl[0] ^ sm64_mix((cfg.batch_seq + 0x3C3C3C3CC3C3C3C3) & MASK64)) & MASK64
                best_k2_sc = (sl[1] >> 32) & 0xFFFFFFFF
                for it in range(inner_iters):
                    for fam in range(4):
                        wid = (work_base + (it << 2) + fam) & MASK64
                        st, p0 = sm64_next(st)
                        st, p1 = sm64_next(st)
                        if fam == 0:
                            p1 |= 1 << 5

                        val_z = 0
                        val_f2 = 0
                        worst_beur = 0
                        leaks = 0
                        killed = 0
                        for step_s in range(18):
                            s = 1 if step_s == 0 else (0 if step_s == 1 else step_s)
                            acc = eval_beurling_inv_single(fam, s, const_tbl, p0, p1)
                            loc_evals += 1
                            if step_s == 0:
                                val_z = acc
                                if val_z <= 0:
                                    leaks = 16
                                    break
                            elif step_s == 1:
                                val_f2 = acc
                                if val_f2 <= 0:
                                    leaks = 16
                                    break
                            else:
                                if acc >= 0:
                                    leaks += 1
                                    break
                                killed += 1
                                if killed == 1 or acc > worst_beur:
                                    worst_beur = acc

                        loc_xlo ^= ((val_z & MASK64) ^ p0 ^ (killed << 40)) & MASK64
                        loc_xhi ^= ((val_f2 & MASK64) ^ p1 ^ (leaks << 48)) & MASK64

                        if leaks == 0 and killed == 16 and val_z > 0 and val_f2 > 0:
                            loc_hits += 1
                            mm = val_z if val_z < val_f2 else val_f2
                            neg_wb = -worst_beur
                            if neg_wb < mm:
                                mm = neg_wb
                            emit_ok = (
                                (fam in (0, 2))
                                or (fam == 1 and (mm >= 110_000_000_000_000 or (cfg.batch_seq == 0 and wg < 8)))
                                or (fam == 3 and (mm >= 705_000_000 or (cfg.batch_seq == 0 and wg < 8 and mm >= 400_000_000)))
                            )
                            if emit_ok:
                                if fam == 2:
                                    ms = mm >> 8
                                    mv = 0xFFFFFF if ms > 0xFFFFFF else ms
                                    sc = (1 << 27) + mv
                                elif fam == 0:
                                    ms = mm >> 36
                                    mv = 0xFFFFFF if ms > 0xFFFFFF else ms
                                    sc = (1 << 26) + mv
                                elif fam == 1:
                                    ms = mm >> 28
                                    mv = 0x7FFFFF if ms > 0x7FFFFF else ms
                                    sc = (1 << 24) + mv
                                else:
                                    ms = mm >> 10
                                    mv = 0x3FFFFF if ms > 0x3FFFFF else ms
                                    sc = (1 << 20) + mv
                                if sc > best_k2_sc:
                                    best_k2_sc = sc & 0xFFFFFFFF
                                    if win["found"] == 0 or sc > win["score_q16"]:
                                        win["found"] = 1
                                        win["tag"] = fam
                                        win["score_q16"] = sc
                                        win["work_id"] = wid
                                        win["a0"] = p0
                                        win["a1"] = p1
                                        win["a2"] = val_z & MASK64
                                        win["a3"] = worst_beur & MASK64

                sl[0] = st
                sl[1] = ((best_k2_sc & 0xFFFFFFFF) << 32) | (sl[1] & 0xFFFFFFFF)
                sl[7] = (sl[7] & 0xFFFFFFFF00000000) | ((sl[7] + inner_iters) & 0xFFFFFFFF)
                loc_ma = loc_hits

            else:
                st = (sl[0] ^ sm64_mix((cfg.batch_seq + 0x55AA55AAAA55AA55) & MASK64)) & MASK64
                s6_raw = sl[6]
                best_rq = s6_raw & 0xFFFFFFFF
                if best_rq == 0:
                    best_rq = 0x3FFFFFFF
                emit_rq_ceil = (s6_raw >> 32) & 0xFFFFFFFF
                eff_ceil = emit_rq_ceil if emit_rq_ceil != 0 else 8388608
                for it in range(inner_iters):
                    wid = (work_base + it) & MASK64
                    use_1024 = it & 1
                    w_cur = const_tbl.w1024 if use_1024 else const_tbl.w512
                    n_mask = 1023 if use_1024 else 511

                    for _m in range(4):
                        st, r = sm64_next(st)
                        if (r & 7) == 0:
                            base_p = (r >> 8) & n_mask
                            step_p = 1 + ((r >> 20) & 7)
                            cs = [0, 0, 0, 0]
                            for t in range(16):
                                pt = (base_p + t * step_p) & n_mask
                                mag = (t + 1) if t < 8 else (16 - t)
                                amp = -mag if (t & 1) else mag
                                enc = pt | ((amp + 31) << 10)
                                cs[t >> 2] |= enc << ((t & 3) * 16)
                            c0, c1, c2, c3 = cs
                        else:
                            cs = [sl[2], sl[3], sl[4], sl[5]]
                            tap = (r >> 4) & 15
                            sh = (tap & 3) * 16
                            new_lane = (r >> 16) & 0xFFFF
                            clr = MASK64 ^ (0xFFFF << sh)
                            cs[tap >> 2] = (cs[tap >> 2] & clr) | (new_lane << sh)
                            c0, c1, c2, c3 = cs

                        num, den = eval_weil_16tap(w_cur, n_mask, c0, c1, c2, c3)
                        loc_evals += 1
                        if den > 0:
                            if num <= 0:
                                loc_err |= 32
                            else:
                                rq_q30 = udiv128_cap30(num << 30, den * w_cur[0])
                                loc_xlo ^= ((num & MASK64) ^ rq_q30) & MASK64
                                loc_xhi ^= (den ^ c0 ^ c2) & MASK64
                                if rq_q30 < best_rq:
                                    best_rq = rq_q30
                                    sl[2], sl[3], sl[4], sl[5] = c0, c1, c2, c3
                                    if rq_q30 < eff_ceil:
                                        next_ceil = rq_q30 - (rq_q30 >> 3)
                                        if next_ceil == 0:
                                            next_ceil = 1
                                        emit_rq_ceil = next_ceil
                                        eff_ceil = next_ceil
                                        sc = ((16777216 - rq_q30) << 2) + ((1 << 27) if use_1024 else (1 << 26))
                                        if win["found"] == 0 or sc > win["score_q16"]:
                                            win["found"] = 1
                                            win["tag"] = 1 | (use_1024 << 8)
                                            win["score_q16"] = sc
                                            win["work_id"] = wid
                                            win["a0"], win["a1"], win["a2"], win["a3"] = c0, c1, c2, c3
                                if rq_q30 < 16777216:
                                    loc_hits += 1

                    stride = 1 + (((wid ^ (st >> 16)) & (63 if use_1024 else 31)))
                    all_pos, min_d_q28, max_k2_q28, max_k_idx = run_levinson16_cpu(w_cur, stride)
                    loc_evals += 16
                    if all_pos == 0:
                        loc_err |= 64
                    loc_xlo ^= (min_d_q28 ^ (stride << 32)) & MASK64
                    loc_xhi ^= (max_k2_q28 ^ (max_k_idx << 40)) & MASK64
                    if all_pos != 0 and max_k2_q28 >= 1048576:
                        loc_hits += 1
                        if cfg.batch_seq <= 1 and wg < 8:
                            sc = (max_k2_q28 >> 4) + ((1 << 22) if use_1024 else 0)
                            if win["found"] == 0 or sc > win["score_q16"]:
                                win["found"] = 1
                                win["tag"] = (2 | (use_1024 << 8) | (stride << 16) | (max_k_idx << 24)) & MASK32
                                win["score_q16"] = sc
                                win["work_id"] = wid
                                win["a0"] = max_k2_q28
                                win["a1"] = min_d_q28
                                win["a2"] = max_k_idx * stride
                                win["a3"] = 0

                sl[0] = st
                sl[6] = ((emit_rq_ceil & 0xFFFFFFFF) << 32) | (best_rq & 0xFFFFFFFF)
                sl[7] = (sl[7] & 0xFFFFFFFF00000000) | ((sl[7] + inner_iters) & 0xFFFFFFFF)
                loc_mb = (0x3FFFFFFF - best_rq) if best_rq < 0x3FFFFFFF else 0

            tot_evals += loc_evals
            tot_hits += loc_hits
            tot_xlo ^= loc_xlo
            tot_xhi ^= loc_xhi
            tot_err |= loc_err
            tot_ma += loc_ma
            if loc_mb > tot_mb:
                tot_mb = loc_mb

            if win["found"] != 0:
                sc_c = win["score_q16"] if win["score_q16"] > 0 else 0
                if sc_c > 0x0000FFFFFFFFFFFF:
                    sc_c = 0x0000FFFFFFFFFFFF
                key = (1 << 63) | (sc_c << 12) | (255 - ltid)
                if key > wg_best_key:
                    wg_best_key = key
                    wg_best_win = dict(win)

        if (wg_best_key & (1 << 63)) != 0 and len(emitted) < cfg.max_out_records:
            emitted.append(_expand_compact_win_cpu(wg_best_win, const_tbl, cfg.seed_u64, cfg.batch_seq, kind_id))

    stats = BatchStats(
        evals_completed=tot_evals & MASK64,
        hits_total=tot_hits & MASK64,
        records_emitted=len(emitted),
        digest_xor_lo=tot_xlo & MASK64,
        digest_xor_hi=tot_xhi & MASK64,
        metric_a=tot_ma & MASK64,
        metric_b=tot_mb & MASK64,
        error_code=tot_err & MASK64,
    )
    return (stats, emitted)


# ---------------------------------------------------------------------------
# Fast Standalone Mathematical Verifier for Any Emitted `R2CandidateRecord`
# ---------------------------------------------------------------------------

def verify_candidate_record(rec: CandidateRec, const_tbl: BCB.HuntBConstTable) -> Tuple[bool, str]:
    """O(1) pure-integer mathematical replay verification of any single emitted record."""
    if rec.hunt_id != R2_HUNT_ID_RHMIN:
        return (False, f"bad_hunt_id:{rec.hunt_id}")
    p = rec.payload_u64

    if rec.kind_id == 1:
        submode = p[0]
        if submode == 2:
            a_lo, b_lo, c_lo = p[13], p[14], p[15]
            prod_z = a_lo * b_lo
            m_lo, m_hi = prod_z & MASK64, (prod_z >> 64) & MASK64
            cl_lo, cl_hi = clmul64_wide(a_lo, b_lo)
            mc = pop64(m_lo ^ cl_lo) + pop64(m_hi ^ cl_hi)
            ka, kb = a_lo & 0x7FFFFFFFFFFFFFFF, b_lo & 0x7FFFFFFFFFFFFFFF
            ks = (ka + kb) & MASK64
            ac = pop64(ks ^ ka ^ kb)
            if (pop64(ka) + pop64(kb)) != (pop64(ks) + ac):
                return (False, "kummer_violation")
            if mc != p[16] or ac != p[17] or pop64(a_lo) != p[18] or pop64(b_lo) != p[19]:
                return (False, "mul_carry_mismatch")
            if pop64(a_lo) < 28 or pop64(b_lo) < 28 or mc > 32:
                return (False, "mul_carry_threshold_fail")
            if clmul64_lo(a_lo, b_lo ^ c_lo) != (cl_lo ^ clmul64_lo(a_lo, c_lo)):
                return (False, "f2_dist_fail")
            return (True, "kind1_low_carry_ok")
        if submode in (1, 3):
            k, q = p[1], p[2]
            n_val = (p[4] << 64) | p[3]
            m_near = p[5]
            abs_r = (p[7] << 64) | p[6]
            r_sign = p[8]
            qn = (q * n_val) & MASK128
            if (qn & MASK64) != p[9] or ((qn >> 64) & MASK64) != p[10]:
                return (False, "qn_mismatch")
            mk = ipow128(m_near, k)
            expected_qn = (mk + abs_r) if r_sign == 0 else (mk - abs_r)
            if expected_qn != qn:
                return (False, "quadric_identity_fail")
            m0 = m_near if r_sign == 0 else (m_near - 1)
            gap = ipow128(m0 + 1, k) - ipow128(m0, k)
            if (abs_r << 1) > gap:
                return (False, "quadric_envelope_fail")
            cl_lo, cl_hi = clmul64_wide(q, p[3])
            cl_hi2 = clmul64_lo(q, p[4])
            cl_qn = (((cl_hi ^ cl_hi2) << 64) | cl_lo) & MASK128
            rem_f2 = (cl_qn ^ clmul_pow_128(m_near, k)) & MASK128
            if (rem_f2 & MASK64) != p[11] or ((rem_f2 >> 64) & MASK64) != p[12]:
                return (False, "rem_f2_mismatch")
            return (True, "kind1_quadric_exact_zero_ok" if submode == 1 else "kind1_quadric_ultra_near_ok")
        return (False, f"kind1_bad_submode:{submode}")

    if rec.kind_id == 2:
        fam, p0, p1 = p[0], p[1], p[2]
        if fam > 3:
            return (False, f"kind2_bad_fam:{fam}")
        val_z = eval_beurling_inv_single(fam, 1, const_tbl, p0, p1)
        val_f2 = eval_beurling_inv_single(fam, 0, const_tbl, p0, p1)
        if val_z <= 0 or val_f2 <= 0:
            return (False, "kind2_nonpos_true_or_f2")
        worst_b = None
        for b_sys in range(2, 18):
            vb = eval_beurling_inv_single(fam, b_sys, const_tbl, p0, p1)
            if vb >= 0:
                return (False, f"kind2_beurling_leak:sys={b_sys}")
            if worst_b is None or vb > worst_b:
                worst_b = vb
        if (val_z & MASK64) != p[3] or ((worst_b or 0) & MASK64) != p[7]:
            return (False, "kind2_val_mismatch")
        return (True, f"kind2_zero_leak_16of16_fam{fam}_ok")

    if rec.kind_id == 3:
        submode, n_w = p[0], p[1]
        if n_w not in (512, 1024):
            return (False, f"kind3_bad_nw:{n_w}")
        w_cur = const_tbl.w1024 if n_w == 1024 else const_tbl.w512
        if submode == 1:
            num, den = eval_weil_16tap(w_cur, n_w - 1, p[2], p[3], p[4], p[5])
            if den != p[8] or num <= 0 or (num & MASK64) != p[6] or ((num >> 64) & MASK64) != p[7]:
                return (False, "kind3_rayleigh_mismatch")
            rq = udiv128_cap30(num << 30, den * w_cur[0])
            if rq != p[9] or rq >= 16777216:
                return (False, "kind3_rq_mismatch")
            return (True, f"kind3_rayleigh_n{n_w}_ok")
        if submode == 2:
            stride, k_idx = p[2], p[3]
            all_pos, min_d, max_k2, max_ki = run_levinson16_cpu(w_cur, stride)
            if all_pos != 1 or max_ki != k_idx or max_k2 != p[5] or min_d != p[6] or (k_idx * stride) != p[4]:
                return (False, "kind3_levinson_mismatch")
            return (True, f"kind3_verblunsky_n{n_w}_ok")
        return (False, f"kind3_bad_submode:{submode}")

    return (False, f"bad_kind_id:{rec.kind_id}")


# ---------------------------------------------------------------------------
# Brief (< 5 s) GPU==CPU Bit-Exact Smoke Test & 1.75 GiB Throughput Probe
# ---------------------------------------------------------------------------

def verify_self_cancel_16tap_unit(const_tbl: BCB.HuntBConstTable) -> Tuple[bool, Tuple[int, int, int, int]]:
    """Unit test proving exact Euclidean norm `||v||^2` handles self-canceling taps (`pa == pb, ca == -cb`)."""
    def _pack_taps(pairs: Sequence[Tuple[int, int]]) -> Tuple[int, int, int, int]:
        ws = [0, 0, 0, 0]
        for t, (pt, amp) in enumerate(pairs):
            enc = (pt & 0x3FF) | (((amp + 31) & 63) << 10)
            ws[t >> 2] |= enc << ((t & 3) * 16)
        return (ws[0] & MASK64, ws[1] & MASK64, ws[2] & MASK64, ws[3] & MASK64)

    # 1. Full 16-tap pairwise self-cancellation (all 16 taps nonzero, merged vector v == 0)
    zero_pairs: List[Tuple[int, int]] = []
    for k in range(8):
        pt = (k * 37) & 511
        amp = 5 + k
        zero_pairs.append((pt, amp))
        zero_pairs.append((pt, -amp))
    z0, z1, z2, z3 = _pack_taps(zero_pairs)
    for w_row, n_mask in ((const_tbl.w512, 511), (const_tbl.w1024, 1023)):
        num, den = eval_weil_16tap(w_row, n_mask, z0, z1, z2, z3)
        if num != 0 or den != 0:
            return (False, (z0, z1, z2, z3))

    # 2. Partial cancellation on same index: +10 and -7 at pt=42 -> merged amp=+3 -> den=9, num=9*w[0]
    part_pairs: List[Tuple[int, int]] = [(42, 10), (42, -7)] + [(0, 0)] * 14
    p0, p1, p2, p3 = _pack_taps(part_pairs)
    for w_row, n_mask in ((const_tbl.w512, 511), (const_tbl.w1024, 1023)):
        num, den = eval_weil_16tap(w_row, n_mask, p0, p1, p2, p3)
        if den != 9 or num != 9 * w_row[0]:
            return (False, (z0, z1, z2, z3))

    # 3. 7 canceling pairs + 2 zero taps (for live GPU mutation test where a ca==0 mutation hits exact v==0!)
    seed_pairs: List[Tuple[int, int]] = []
    for k in range(7):
        pt = (k * 37) & 511
        amp = 5 + k
        seed_pairs.append((pt, amp))
        seed_pairs.append((pt, -amp))
    seed_pairs.extend([(0, 0), (0, 0)])
    return (True, _pack_taps(seed_pairs))


def run_gpu_smoke_and_bench(
    hsaco_path: Path = DEFAULT_HSACO,
    const_path: Path = DEFAULT_CONST,
    skip_175gb_bench: bool = False,
) -> Dict[str, Any]:
    const_tbl = BCB.load_and_verify_const_b(const_path)
    hsaco_bytes = hsaco_path.read_bytes()
    hsaco_b3 = GR.blake3_hash(hsaco_bytes).hex()
    cpu_self_cancel_ok, cancel_vec = verify_self_cancel_16tap_unit(const_tbl)

    # 1. Exact bit-for-bit GPU == CPU replay on small grid covering ALL 3 kinds (8 blocks x 256 threads)
    smoke_arena_bytes = 262_144  # 4,096 slots (64 B each)
    smoke_grid = 8
    smoke_iters = 4
    smoke_max_rec = 64
    smoke_seed = 0x523248554E544232

    cfg_init = DispatchCfg(
        R2_ABI_MAGIC, R2_HUNT_ID_RHMIN, 0, smoke_seed, 0, 0, smoke_iters,
        smoke_grid, 256, smoke_max_rec, smoke_arena_bytes, BCB.HB_CONST_TOTAL_BYTES, 0
    )
    cfg_b0 = DispatchCfg(
        R2_ABI_MAGIC, R2_HUNT_ID_RHMIN, 0, smoke_seed, 0, 0, smoke_iters,
        smoke_grid, 256, smoke_max_rec, smoke_arena_bytes, BCB.HB_CONST_TOTAL_BYTES, 0
    )
    cfg_b1 = DispatchCfg(
        R2_ABI_MAGIC, R2_HUNT_ID_RHMIN, 0, smoke_seed, 1, smoke_grid * 256 * smoke_iters, smoke_iters,
        smoke_grid, 256, smoke_max_rec, smoke_arena_bytes, BCB.HB_CONST_TOTAL_BYTES, 0
    )

    cpu_slots, cpu_init_st = cpu_r2_init_state(const_tbl, cfg_init)
    cpu_arena0_b3 = GR.blake3_hash(serialize_arena(cpu_slots)).hex()
    cpu_b0_st, cpu_b0_recs = cpu_r2_step_batch(cpu_slots, const_tbl, cfg_b0)
    cpu_b1_st, cpu_b1_recs = cpu_r2_step_batch(cpu_slots, const_tbl, cfg_b1)
    cpu_arena2_b3 = GR.blake3_hash(serialize_arena(cpu_slots)).hex()

    with GR.GpuSlotLease(
        who="r2-hunt-b-smoke",
        what="Round-2 Hunt B bit-exact replay + 1.75GiB throughput probe (<5s)",
        evidence="hunts_r2/hunt_b_rhmin/replay_hunt_b.py",
    ):
        runner = GR.HipModuleRunner(hsaco_path=hsaco_path)
        try:
            d_const = runner.upload_bytes(const_tbl.raw_bytes)
            d_stats = runner.zeros(64)
            d_out = runner.zeros(smoke_max_rec * 256)
            d_arena = runner.zeros(smoke_arena_bytes)

            def _upload_cfg(c: DispatchCfg) -> ctypes.c_void_p:
                return runner.upload_bytes(pack_cfg(c))

            # GPU init
            d_cfg = _upload_cfg(cfg_init)
            runner.memset_async(d_stats, 0, 64)
            runner.enqueue_kernel(
                "r2_init_state",
                smoke_grid * 256,
                [
                    ctypes.c_void_p(d_arena.value),
                    ctypes.c_void_p(d_const.value),
                    ctypes.c_void_p(d_cfg.value),
                    ctypes.c_void_p(d_stats.value),
                ],
                block_x=256,
            )
            runner.sync_stream()
            gpu_init_st = unpack_stats(runner.download_bytes(d_stats, 64))
            gpu_arena0_b3 = GR.blake3_hash(runner.download_bytes(d_arena, smoke_arena_bytes)).hex()
            runner.free(d_cfg)

            # GPU batch 0
            d_cfg = _upload_cfg(cfg_b0)
            runner.memset_async(d_stats, 0, 64)
            runner.enqueue_kernel(
                "r2_step_batch",
                smoke_grid * 256,
                [
                    ctypes.c_void_p(d_arena.value),
                    ctypes.c_void_p(d_const.value),
                    ctypes.c_void_p(d_cfg.value),
                    ctypes.c_void_p(d_stats.value),
                    ctypes.c_void_p(d_out.value),
                ],
                block_x=256,
            )
            runner.sync_stream()
            gpu_b0_st = unpack_stats(runner.download_bytes(d_stats, 64))
            raw_b0 = runner.download_bytes(d_out, gpu_b0_st.records_emitted * 256) if gpu_b0_st.records_emitted else b""
            gpu_b0_recs = [unpack_rec(raw_b0, i * 256) for i in range(gpu_b0_st.records_emitted)]
            runner.free(d_cfg)

            # GPU batch 1
            d_cfg = _upload_cfg(cfg_b1)
            runner.memset_async(d_stats, 0, 64)
            runner.enqueue_kernel(
                "r2_step_batch",
                smoke_grid * 256,
                [
                    ctypes.c_void_p(d_arena.value),
                    ctypes.c_void_p(d_const.value),
                    ctypes.c_void_p(d_cfg.value),
                    ctypes.c_void_p(d_stats.value),
                    ctypes.c_void_p(d_out.value),
                ],
                block_x=256,
            )
            runner.sync_stream()
            gpu_b1_st = unpack_stats(runner.download_bytes(d_stats, 64))
            raw_b1 = runner.download_bytes(d_out, gpu_b1_st.records_emitted * 256) if gpu_b1_st.records_emitted else b""
            gpu_b1_recs = [unpack_rec(raw_b1, i * 256) for i in range(gpu_b1_st.records_emitted)]
            gpu_arena2_b3 = GR.blake3_hash(runner.download_bytes(d_arena, smoke_arena_bytes)).hex()
            runner.free(d_cfg)

            runner.free(d_arena)
            runner.free(d_out)

            # 1b. Live GPU+CPU self-canceling 16-tap zero-vector stress test (`aux_flags = 3`, kind 3)
            cancel_arena_bytes = 65_536  # 1,024 slots
            cfg_cancel = DispatchCfg(
                R2_ABI_MAGIC, R2_HUNT_ID_RHMIN, 0, smoke_seed, 2, 0, 8,
                1, 256, 16, cancel_arena_bytes, BCB.HB_CONST_TOTAL_BYTES, 3
            )
            cancel_slots: List[List[int]] = []
            for idx in range(cancel_arena_bytes >> 6):
                st0 = sg3_rng_seed(smoke_seed, 7, R2_HUNT_ID_RHMIN, idx)
                cancel_slots.append([st0, 0xFFFFFFFF, cancel_vec[0], cancel_vec[1], cancel_vec[2], cancel_vec[3], 0x3FFFFFFF, 0])
            d_cancel_arena = runner.upload_bytes(serialize_arena(cancel_slots))
            d_cancel_out = runner.zeros(16 * 256)
            d_cfg = _upload_cfg(cfg_cancel)
            runner.memset_async(d_stats, 0, 64)
            runner.enqueue_kernel(
                "r2_step_batch",
                256,
                [
                    ctypes.c_void_p(d_cancel_arena.value),
                    ctypes.c_void_p(d_const.value),
                    ctypes.c_void_p(d_cfg.value),
                    ctypes.c_void_p(d_stats.value),
                    ctypes.c_void_p(d_cancel_out.value),
                ],
                block_x=256,
            )
            runner.sync_stream()
            gpu_cancel_st = unpack_stats(runner.download_bytes(d_stats, 64))
            runner.free(d_cfg)
            runner.free(d_cancel_arena)
            runner.free(d_cancel_out)
            cpu_cancel_st, _ = cpu_r2_step_batch(cancel_slots, const_tbl, cfg_cancel)

            bench_res: Dict[str, Any] = {}
            if not skip_175gb_bench:
                big_arena_bytes = 1792 * 1024 * 1024  # 1.75 GiB (29,360,128 slots!)
                big_grid = 2048
                big_iters = 64
                big_max_rec = 2048
                d_big_arena = runner.alloc(big_arena_bytes)
                d_big_out = runner.zeros(big_max_rec * 256)

                cfg_big = DispatchCfg(
                    R2_ABI_MAGIC, R2_HUNT_ID_RHMIN, 0, smoke_seed, 0, 0, big_iters,
                    big_grid, 256, big_max_rec, big_arena_bytes, BCB.HB_CONST_TOTAL_BYTES, 0
                )
                d_cfg = _upload_cfg(cfg_big)
                runner.memset_async(d_stats, 0, 64)
                runner.sync_stream()
                t_i0 = time.perf_counter_ns()
                runner.enqueue_kernel(
                    "r2_init_state",
                    big_grid * 256,
                    [
                        ctypes.c_void_p(d_big_arena.value),
                        ctypes.c_void_p(d_const.value),
                        ctypes.c_void_p(d_cfg.value),
                        ctypes.c_void_p(d_stats.value),
                    ],
                    block_x=256,
                )
                runner.sync_stream()
                init_ns = time.perf_counter_ns() - t_i0
                big_init_st = unpack_stats(runner.download_bytes(d_stats, 64))

                runner.memset_async(d_stats, 0, 64)
                runner.sync_stream()
                t_s0 = time.perf_counter_ns()
                runner.enqueue_kernel(
                    "r2_step_batch",
                    big_grid * 256,
                    [
                        ctypes.c_void_p(d_big_arena.value),
                        ctypes.c_void_p(d_const.value),
                        ctypes.c_void_p(d_cfg.value),
                        ctypes.c_void_p(d_stats.value),
                        ctypes.c_void_p(d_big_out.value),
                    ],
                    block_x=256,
                )
                runner.sync_stream()
                step_ns = time.perf_counter_ns() - t_s0
                big_step_st = unpack_stats(runner.download_bytes(d_stats, 64))
                evals_per_s = (big_step_st.evals_completed * 1_000_000_000) // max(1, step_ns)
                bench_res = {
                    "arena_bytes": big_arena_bytes,
                    "persistent_slots": big_arena_bytes >> 6,
                    "grid_blocks": big_grid,
                    "inner_iters": big_iters,
                    "init_wall_ns": init_ns,
                    "init_evals": big_init_st.evals_completed,
                    "init_error_code": big_init_st.error_code,
                    "step_wall_ns": step_ns,
                    "step_evals": big_step_st.evals_completed,
                    "step_hits": big_step_st.hits_total,
                    "step_records_emitted": big_step_st.records_emitted,
                    "step_digest_xor_lo": hex(big_step_st.digest_xor_lo),
                    "step_digest_xor_hi": hex(big_step_st.digest_xor_hi),
                    "step_metric_a": big_step_st.metric_a,
                    "step_metric_b": big_step_st.metric_b,
                    "step_error_code": big_step_st.error_code,
                    "evals_per_sec": evals_per_s,
                    "evals_per_min": evals_per_s * 60,
                }
                runner.free(d_cfg)
                runner.free(d_big_arena)
                runner.free(d_big_out)

            runner.free(d_const)
            runner.free(d_stats)
        finally:
            runner.close()

    # Exact bit-for-bit replay assertions
    sorted_cpu_b0 = sorted(cpu_b0_recs, key=canonical_rec_key)
    sorted_gpu_b0 = sorted(gpu_b0_recs, key=canonical_rec_key)
    sorted_cpu_b1 = sorted(cpu_b1_recs, key=canonical_rec_key)
    sorted_gpu_b1 = sorted(gpu_b1_recs, key=canonical_rec_key)

    checks = {
        "init_stats_match": gpu_init_st == cpu_init_st,
        "arena0_blake3_match": gpu_arena0_b3 == cpu_arena0_b3,
        "batch0_stats_match": gpu_b0_st == cpu_b0_st,
        "batch0_records_match": sorted_gpu_b0 == sorted_cpu_b0,
        "batch1_stats_match": gpu_b1_st == cpu_b1_st,
        "batch1_records_match": sorted_gpu_b1 == sorted_cpu_b1,
        "arena2_blake3_match": gpu_arena2_b3 == cpu_arena2_b3,
        "zero_error_codes": (
            gpu_init_st.error_code == 0
            and gpu_b0_st.error_code == 0
            and gpu_b1_st.error_code == 0
            and gpu_cancel_st.error_code == 0
        ),
        "self_cancel_16tap_cpu_unit_ok": cpu_self_cancel_ok,
        "self_cancel_16tap_gpu_match_and_zero_err": (gpu_cancel_st == cpu_cancel_st and gpu_cancel_st.error_code == 0),
    }

    verified_recs = 0
    rec_failures: List[str] = []
    for r in sorted_gpu_b0 + sorted_gpu_b1:
        ok, msg = verify_candidate_record(r, const_tbl)
        if ok:
            verified_recs += 1
        else:
            rec_failures.append(f"wid={r.work_id},kind={r.kind_id}:{msg}")
    checks["all_emitted_records_verified"] = len(rec_failures) == 0

    replay_ok = all(checks.values())
    return {
        "replay_ok": replay_ok,
        "hsaco_blake3": hsaco_b3,
        "const_blake3": const_tbl.file_blake3_hex,
        "checks": checks,
        "gpu_init_stats": gpu_init_st._asdict(),
        "cpu_init_stats": cpu_init_st._asdict(),
        "arena0_blake3": gpu_arena0_b3,
        "gpu_b0_stats": gpu_b0_st._asdict(),
        "cpu_b0_stats": cpu_b0_st._asdict(),
        "gpu_b1_stats": gpu_b1_st._asdict(),
        "cpu_b1_stats": cpu_b1_st._asdict(),
        "arena2_blake3": gpu_arena2_b3,
        "b0_records_count": len(sorted_gpu_b0),
        "b1_records_count": len(sorted_gpu_b1),
        "verified_records": verified_recs,
        "record_failures": rec_failures,
        "bench_175gb": bench_res,
    }


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Bit-exact CPU replay & GPU smoke test for Round-2 Hunt B")
    ap.add_argument("--smoke-test", action="store_true")
    ap.add_argument("--skip-175gb-bench", action="store_true")
    ap.add_argument("--hsaco", type=str, default=str(DEFAULT_HSACO))
    ap.add_argument("--const-file", type=str, default=str(DEFAULT_CONST))
    args = ap.parse_args(argv)

    if args.smoke_test:
        res = run_gpu_smoke_and_bench(
            Path(args.hsaco), Path(args.const_file), skip_175gb_bench=args.skip_175gb_bench
        )
        print(json.dumps(res, indent=2))
        return 0 if res["replay_ok"] else 1
    ap.print_help()
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
