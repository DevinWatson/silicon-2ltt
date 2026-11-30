"""100% Bit-Exact Pure-Integer CPU Reference Replay & Multi-Chunk Witness Verifier for `r3-tensor-z`.

Mirrors Round-3.5 `hunts_r3/tensor_z/r3_tensor_z.hip` (`r2_init_state`, `r2_step_batch`,
unified 3-bit two's-complement `{-3..+3}` Z & F_3 arithmetic, 1-step flip-to-reduce lookahead,
`+1/+2` Kauers-Moosbauer `plus` + targeted `split`, GL shear & cyclic symmetry moves,
32-bucket per-(shape, mode) ping-pong elite beam, and 7-triple-per-chunk direct witness
emission) bit-for-bit in pure integer arithmetic.

Provides:
  * `cpu_init_state(const_data, cfg)` -> exact `(arena_bytes, R2BatchStats)`
  * `cpu_step_batch(arena_bytes, const_data, cfg)` -> exact `(arena_bytes, R2BatchStats, records)`
  * `reassemble_and_verify_batch_records(records, const_data)` -> `(witnesses, errors)` (< 1 ms/wit!)
  * `read_and_verify_r2q_file(path)` / `write_r2q_file(...)` obeying frozen `R2_ABI_V1`
  * `--smoke-test`: brief (< 5 s) GPU==CPU bit-exact replay + schoolbook & block-Strassen
    live reduction proof + 1.75 GiB throughput probe!

Strictly ZERO floats, ZERO `/` float division, ZERO `pow` with dynamic/negative exponents.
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
import verify_v3 as V3  # noqa: E402
from hunts_r3.tensor_z.build_const_r3_z import (  # noqa: E402
    DEFAULT_CONST_BIN,
    MASK20,
    MASK32,
    MASK64,
    PackedTriple,
    R3Z_MAX_RANK,
    R3Z_NUM_SHAPES,
    R3Z_SEEDS_PER_SHAPE,
    b3_to_vec,
    canonicalize_b3_triple,
    pack_vec60,
    parse_r3z_const,
    scheme_signature,
    unpack_vec60,
    vec3_add_f3,
    vec3_add_z,
    vec3_neg,
    verify_mm_tensor_exact,
)

# Frozen R2_ABI_V1 constants (matches hunts_r2/native/r2_abi.h verbatim)
R2_ABI_MAGIC: int = 0x3156494241325200
R2_QUEUE_FILE_MAGIC: int = 0x3156513252424200
R2_PAYLOAD_U64_COUNT: int = 24
R3Z_HUNT_ID: int = 2  # Slot 1

R3Z_MODE_Z: int = 0
R3Z_MODE_F3: int = 1
R3Z_NUM_SM: int = 12
R3Z_WARPS_PER_WG: int = 8
R3Z_BEAM_BUCKETS: int = 32
R3Z_TRIPLES_PER_CHUNK: int = 7
R3Z_STEPS_PER_ITER: int = 2
R3Z_NON_WR_REC_CAP: int = 512
R3Z_LDS_SLOTS: int = 86
R3Z_HEADER_BYTES: int = 8192
R3Z_SLOT_BYTES: int = 4096
R3Z_ARENA_INIT_MAGIC: int = 0x52335A32
R3Z_NO_CHAMP_KEY: int = 0xFFFFFFFFFFFFFFFF

SM64_INC: int = 0x9E3779B97F4A7C15

DEFAULT_HSACO_PATH: Path = Path(r"E:\math-big-bang-v2\hunts_r3\hsaco\r3_tensor_z.hsaco")
DEFAULT_SMOKE_DIR: Path = Path(r"E:\math-big-bang-v2\hunts_r3\cert\tensor_z\smoke_queue")


# ---------------------------------------------------------------------------
# Pure-Integer PRNG & Bitwise Helpers Matching `r3_tensor_z.hip` Bit-for-Bit
# ---------------------------------------------------------------------------

def _rotr32(x: int, n: int) -> int:
    x &= MASK32
    return ((x >> n) | ((x << (32 - n)) & MASK32)) & MASK32


def _b3_g(v: List[int], a: int, b: int, c: int, d: int, mx: int, my: int) -> None:
    v[a] = (v[a] + v[b] + mx) & MASK32
    v[d] = _rotr32(v[d] ^ v[a], 16)
    v[c] = (v[c] + v[d]) & MASK32
    v[b] = _rotr32(v[b] ^ v[c], 12)
    v[a] = (v[a] + v[b] + my) & MASK32
    v[d] = _rotr32(v[d] ^ v[a], 8)
    v[c] = (v[c] + v[d]) & MASK32
    v[b] = _rotr32(v[b] ^ v[c], 7)


def _b3_round(v: List[int], m: Sequence[int]) -> None:
    _b3_g(v, 0, 4, 8, 12, m[0], m[1])
    _b3_g(v, 1, 5, 9, 13, m[2], m[3])
    _b3_g(v, 2, 6, 10, 14, m[4], m[5])
    _b3_g(v, 3, 7, 11, 15, m[6], m[7])
    _b3_g(v, 0, 5, 10, 15, m[8], m[9])
    _b3_g(v, 1, 6, 11, 12, m[10], m[11])
    _b3_g(v, 2, 7, 8, 13, m[12], m[13])
    _b3_g(v, 3, 4, 9, 14, m[14], m[15])


def sg3_rng_seed(seed: int, epoch: int, kid: int, wid: int) -> int:
    v = [
        0xB0BB084D, 0x18FF7D38, 0x2CD78624, 0x0B2C4D4D,
        0xDB3CB07D, 0x3BE5B9A6, 0xED9143B9, 0xB6E75813,
        0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
        0, 0, 32, 75,
    ]
    w0 = seed & MASK32
    w1 = (seed >> 32) & MASK32
    w2 = epoch & MASK32
    w3 = (epoch >> 32) & MASK32
    w4 = kid & MASK32
    w5 = (kid >> 32) & MASK32
    w6 = wid & MASK32
    w7 = (wid >> 32) & MASK32
    z = 0
    _b3_round(v, (w0, w1, w2, w3, w4, w5, w6, w7, z, z, z, z, z, z, z, z))
    _b3_round(v, (w2, w6, w3, z, w7, w0, w4, z, w1, z, z, w5, z, z, z, z))
    _b3_round(v, (w3, w4, z, z, z, w2, w7, z, w6, w5, z, w0, z, z, z, w1))
    _b3_round(v, (z, w7, z, z, z, w3, z, z, w4, w0, z, w2, w5, z, w1, w6))
    _b3_round(v, (z, z, z, z, z, z, z, z, w7, w2, w5, w3, w0, w1, w6, w4))
    _b3_round(v, (z, z, z, w5, z, z, z, w1, z, w3, w0, z, w2, w6, w4, w7))
    _b3_round(v, (z, z, w5, w0, w1, z, z, w6, z, z, w2, z, w3, w4, w7, z))
    out0 = (v[0] ^ v[8]) & MASK32
    out1 = (v[1] ^ v[9]) & MASK32
    return ((out1 << 32) | out0) & MASK64


def sm64_mix(z: int) -> int:
    z &= MASK64
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
    return (z ^ (z >> 31)) & MASK64


def sm64_next(st: int) -> Tuple[int, int]:
    st = (st + SM64_INC) & MASK64
    return st, sm64_mix(st)


def _mod_u10(x: int, m: int) -> int:
    if m <= 1:
        return 0
    return (x & 1023) % m


def _ctz32(x: int) -> int:
    x &= MASK32
    return (x & -x).bit_length() - 1


def _pick_from_mask32(mask: int, rot: int) -> int:
    mask &= MASK32
    r = rot & 31
    shifted = mask if r == 0 else (((mask >> r) | ((mask << (32 - r)) & MASK32)) & MASK32)
    return (_ctz32(shifted) + r) & 31


def _select_nth_bit32(word: int, rem: int) -> int:
    pos = 0
    word &= MASK32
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
    c = (word & 0x03).bit_count()
    if rem >= c:
        rem -= c
        word >>= 2
        pos += 2
    if rem >= (word & 1):
        pos += 1
    return pos


def _select_from_3words(words: Sequence[int], rem: int) -> int:
    c0 = (words[0] & MASK32).bit_count()
    if rem < c0:
        return _select_nth_bit32(words[0], rem)
    rem -= c0
    c1 = (words[1] & MASK32).bit_count()
    if rem < c1:
        return 32 + _select_nth_bit32(words[1], rem)
    rem -= c1
    return 64 + _select_nth_bit32(words[2], rem)


def _vec3_add(mode: int, a0: int, a1: int, a2: int, b0: int, b1: int, b2: int) -> Tuple[bool, int, int, int]:
    if mode == R3Z_MODE_F3:
        return vec3_add_f3(a0, a1, a2, b0, b1, b2)
    return vec3_add_z(a0, a1, a2, b0, b1, b2)


def _vec3_big_count(a0: int, a1: int, a2: int) -> int:
    return (((a1 ^ a2) | (a2 & (~a0))) & MASK20).bit_count()


def _ceil_div_7(r: int) -> int:
    return (r + R3Z_TRIPLES_PER_CHUNK - 1) // R3Z_TRIPLES_PER_CHUNK


# ---------------------------------------------------------------------------
# In-Memory Tensor Workspace Mirroring Flat LDS `[0..85]` Bit-for-Bit
# ---------------------------------------------------------------------------

class TensorWork3:
    __slots__ = ("ax",)

    def __init__(self) -> None:
        # ax[a][b][k]: a in {0=u, 1=v, 2=w}, b in {0, 1, 2}, k in 0..85
        self.ax: List[List[List[int]]] = [
            [[0] * R3Z_LDS_SLOTS for _ in range(3)] for _ in range(3)
        ]

    def load_packed(self, us: Sequence[int], vs: Sequence[int], ws: Sequence[int], rank: int) -> None:
        for k in range(R3Z_MAX_RANK):
            if k < rank:
                u0, u1, u2 = unpack_vec60(us[k])
                v0, v1, v2 = unpack_vec60(vs[k])
                w0, w1, w2 = unpack_vec60(ws[k])
                self.ax[0][0][k], self.ax[0][1][k], self.ax[0][2][k] = u0, u1, u2
                self.ax[1][0][k], self.ax[1][1][k], self.ax[1][2][k] = v0, v1, v2
                self.ax[2][0][k], self.ax[2][1][k], self.ax[2][2][k] = w0, w1, w2
            else:
                self.zero_triple(k)

    def store_packed(self, rank: int) -> Tuple[List[int], List[int], List[int]]:
        us = [0] * R3Z_MAX_RANK
        vs = [0] * R3Z_MAX_RANK
        ws = [0] * R3Z_MAX_RANK
        for k in range(rank):
            us[k] = pack_vec60(self.ax[0][0][k], self.ax[0][1][k], self.ax[0][2][k])
            vs[k] = pack_vec60(self.ax[1][0][k], self.ax[1][1][k], self.ax[1][2][k])
            ws[k] = pack_vec60(self.ax[2][0][k], self.ax[2][1][k], self.ax[2][2][k])
        return us, vs, ws

    def get(self, a: int, idx: int) -> Tuple[int, int, int]:
        arr = self.ax[a]
        return arr[0][idx], arr[1][idx], arr[2][idx]

    def set(self, a: int, idx: int, b0: int, b1: int, b2: int) -> None:
        arr = self.ax[a]
        arr[0][idx] = b0 & MASK20
        arr[1][idx] = b1 & MASK20
        arr[2][idx] = b2 & MASK20

    def eq(self, a: int, i: int, j: int) -> bool:
        arr = self.ax[a]
        return arr[0][i] == arr[0][j] and arr[1][i] == arr[1][j] and arr[2][i] == arr[2][j]

    def supp(self, a: int, idx: int) -> int:
        arr = self.ax[a]
        return (arr[0][idx] | arr[1][idx] | arr[2][idx]) & MASK20

    def copy_triple(self, dst: int, src: int) -> None:
        for a in range(3):
            arr = self.ax[a]
            arr[0][dst] = arr[0][src]
            arr[1][dst] = arr[1][src]
            arr[2][dst] = arr[2][src]

    def zero_triple(self, idx: int) -> None:
        for a in range(3):
            arr = self.ax[a]
            arr[0][idx] = 0
            arr[1][idx] = 0
            arr[2][idx] = 0

    def canonicalize(self, idx: int, mode: int) -> None:
        u0, u1, u2 = self.get(0, idx)
        v0, v1, v2 = self.get(1, idx)
        w0, w1, w2 = self.get(2, idx)
        u0, u1, u2, v0, v1, v2, w0, w1, w2 = canonicalize_b3_triple(
            u0, u1, u2, v0, v1, v2, w0, w1, w2, mode=mode
        )
        self.set(0, idx, u0, u1, u2)
        self.set(1, idx, v0, v1, v2)
        self.set(2, idx, w0, w1, w2)

    def compute_digest(self, rank: int, mode: int) -> Tuple[int, int, int]:
        h_lo = (0x52335A54454E5302 ^ ((rank * SM64_INC) & MASK64)) & MASK64
        h_hi = (SM64_INC ^ (((rank << 32) | rank) & MASK64)) & MASK64
        pop = 0
        for t in range(rank):
            self.canonicalize(t, mode)
            u0, u1, u2 = self.get(0, t)
            v0, v1, v2 = self.get(1, t)
            w0, w1, w2 = self.get(2, t)
            pop += (u0 | u1 | u2).bit_count() + (v0 | v1 | v2).bit_count() + (w0 | w1 | w2).bit_count()
            k0 = pack_vec60(u0, u1, u2)
            k1 = pack_vec60(v0, v1, v2)
            k2 = pack_vec60(w0, w1, w2)
            t_lo = sm64_mix(k0 ^ sm64_mix(k1 ^ 0xA0761D6478BD642F) ^ sm64_mix(k2 ^ 0xE7037ED1A0B428DB))
            t_hi = sm64_mix(k2 ^ sm64_mix(k0 ^ 0x8EBC6AF09C88C6E3) ^ sm64_mix(k1 ^ 0x589965CC75374CC3))
            h_lo = (h_lo ^ t_lo) & MASK64
            h_hi = (h_hi + t_hi) & MASK64
        return sm64_mix(h_lo ^ rank), sm64_mix(h_hi ^ (rank << 16)), pop


# ---------------------------------------------------------------------------
# Bit-Exact CPU Mirrors of Device Primitives
# ---------------------------------------------------------------------------

def _can_merge_lds(wt: TensorWork3, mode: int, idx_a: int, idx_k: int) -> bool:
    u_eq = wt.eq(0, idx_a, idx_k)
    v_eq = wt.eq(1, idx_a, idx_k)
    if u_eq and v_eq:
        if mode == R3Z_MODE_F3:
            return True
        a0, a1, a2 = wt.get(2, idx_a)
        b0, b1, b2 = wt.get(2, idx_k)
        ok, *_ = _vec3_add(mode, a0, a1, a2, b0, b1, b2)
        return ok
    if (not u_eq) and (not v_eq):
        return False

    wa0, wa1, wa2 = wt.get(2, idx_a)
    wk0, wk1, wk2 = wt.get(2, idx_k)
    w_pos = (wa0 == wk0 and wa1 == wk1 and wa2 == wk2)
    nw0, nw1, nw2 = vec3_neg(wk0, wk1, wk2)
    w_neg = (wa0 == nw0 and wa1 == nw1 and wa2 == nw2)
    if (not w_pos) and (not w_neg):
        return False
    if mode == R3Z_MODE_F3:
        return True

    ax_add = 1 if u_eq else 0
    a0, a1, a2 = wt.get(ax_add, idx_a)
    b0, b1, b2 = wt.get(ax_add, idx_k)
    if w_neg:
        b0, b1, b2 = vec3_neg(b0, b1, b2)
    ok, *_ = _vec3_add(mode, a0, a1, a2, b0, b1, b2)
    return ok


def _cpu_drain_reduce_queue(wt: TensorWork3, rq: List[int], mode: int, rank: int) -> int:
    for q in range(3):
        p = rq[q]
        if p >= rank or rank <= 1:
            continue
        for _chain in range(6):
            if p >= rank or rank <= 1:
                break
            last = rank - 1
            if wt.supp(0, p) == 0 or wt.supp(1, p) == 0 or wt.supp(2, p) == 0:
                if p != last:
                    wt.copy_triple(p, last)
                wt.zero_triple(last)
                for t in range(q + 1, 3):
                    if rq[t] == p:
                        rq[t] = 0xFFFFFFFF
                    elif p != last and rq[t] == last:
                        rq[t] = p
                rank = last
                break

            hit = -1
            chunks = (rank + 31) >> 5
            for ch in range(chunks):
                bm = 0
                for lane in range(32):
                    k = (ch << 5) + lane
                    if k < rank and k != p and _can_merge_lds(wt, mode, p, k):
                        bm |= 1 << lane
                if bm != 0:
                    hit = (ch << 5) + _ctz32(bm)
                    break
            if hit < 0:
                break

            u_eq = wt.eq(0, p, hit)
            v_eq = wt.eq(1, p, hit)
            w_pos = wt.eq(2, p, hit)
            ax_add = 2 if (u_eq and v_eq) else (1 if u_eq else 0)
            a0, a1, a2 = wt.get(ax_add, hit)
            b0, b1, b2 = wt.get(ax_add, p)
            if ax_add < 2 and (not w_pos):
                b0, b1, b2 = vec3_neg(b0, b1, b2)
            _ok, r0, r1, r2 = _vec3_add(mode, a0, a1, a2, b0, b1, b2)
            wt.set(ax_add, hit, r0, r1, r2)
            if (r0 | r1 | r2) != 0:
                wt.canonicalize(hit, mode)
            if p != last:
                wt.copy_triple(p, last)
            wt.zero_triple(last)
            for t in range(q + 1, 3):
                if rq[t] == p:
                    rq[t] = 0xFFFFFFFF
                elif p != last and rq[t] == last:
                    rq[t] = p
            if p != last and hit == last:
                hit = p
            rank = last
            p = hit
    return rank


def _eval_flip_lds(
    wt: TensorWork3, mode: int, ax: int, eps_neg: int, w_neg: int, i: int, j: int
) -> Tuple[int, int]:
    ax1 = 1 if ax == 0 else 0
    ax2 = 1 if ax == 2 else 2
    neg1 = (eps_neg ^ w_neg) if ax == 2 else eps_neg
    neg2 = eps_neg ^ 1

    a0, a1, a2 = wt.get(ax1, i)
    b0, b1, b2 = wt.get(ax1, j)
    if neg1:
        b0, b1, b2 = vec3_neg(b0, b1, b2)
    ok1, r0, r1, r2 = _vec3_add(mode, a0, a1, a2, b0, b1, b2)
    if not ok1:
        return 0, 0
    z1 = (r0 | r1 | r2) == 0
    bc = _vec3_big_count(r0, r1, r2) if mode == R3Z_MODE_Z else 0

    a0, a1, a2 = wt.get(ax2, j)
    b0, b1, b2 = wt.get(ax2, i)
    if neg2:
        b0, b1, b2 = vec3_neg(b0, b1, b2)
    ok2, r0, r1, r2 = _vec3_add(mode, a0, a1, a2, b0, b1, b2)
    if not ok2:
        return 0, 0
    z2 = (r0 | r1 | r2) == 0
    bc += _vec3_big_count(r0, r1, r2) if mode == R3Z_MODE_Z else 0
    return (2 if (z1 or z2) else 1), bc


def _write_flip_lds(
    wt: TensorWork3, mode: int, ax: int, dr: int, eps_neg: int, w_neg: int,
    src_i: int, src_j: int, dst_i: int, dst_j: int
) -> None:
    ax1 = 1 if ax == 0 else 0
    ax2 = 1 if ax == 2 else 2
    neg1 = (eps_neg ^ w_neg) if ax == 2 else eps_neg
    neg2 = eps_neg ^ 1

    s_a, s_b = (src_i, src_j) if dr == 0 else (src_j, src_i)
    d_a, d_b = (dst_i, dst_j) if dr == 0 else (dst_j, dst_i)

    a0, a1, a2 = wt.get(ax1, s_a)
    b0, b1, b2 = wt.get(ax1, s_b)
    if neg1:
        b0, b1, b2 = vec3_neg(b0, b1, b2)
    _, r10, r11, r12 = _vec3_add(mode, a0, a1, a2, b0, b1, b2)

    a0, a1, a2 = wt.get(ax2, s_b)
    b0, b1, b2 = wt.get(ax2, s_a)
    if neg2:
        b0, b1, b2 = vec3_neg(b0, b1, b2)
    _, r20, r21, r22 = _vec3_add(mode, a0, a1, a2, b0, b1, b2)

    if dst_i != src_i:
        wt.copy_triple(dst_i, src_i)
    if dst_j != src_j:
        wt.copy_triple(dst_j, src_j)
    wt.set(ax1, d_a, r10, r11, r12)
    wt.set(ax2, d_b, r20, r21, r22)
    wt.canonicalize(dst_i, mode)
    wt.canonicalize(dst_j, mode)


def _lds_eq_ax_signed(wt: TensorWork3, ax: int, i: int, j: int) -> bool:
    if wt.eq(ax, i, j):
        return True
    if ax < 2:
        return False
    wj0, wj1, wj2 = wt.get(2, j)
    nw0, nw1, nw2 = vec3_neg(wj0, wj1, wj2)
    return wt.get(2, i) == (nw0, nw1, nw2)


def _cpu_check_1step_fast(
    wt: TensorWork3, mode: int, rank: int, chunks: int,
    ax: int, eps_n: int, w_neg: int, i: int, j: int,
) -> Tuple[bool, int]:
    ax1 = 1 if ax == 0 else 0
    ax2 = 1 if ax == 2 else 2
    neg1 = (eps_n ^ w_neg) if ax == 2 else eps_n
    neg2 = eps_n ^ 1

    a0, a1, a2 = wt.get(ax1, i)
    b0, b1, b2 = wt.get(ax1, j)
    if neg1:
        b0, b1, b2 = vec3_neg(b0, b1, b2)
    ok1, r10, r11, r12 = _vec3_add(mode, a0, a1, a2, b0, b1, b2)
    if not ok1:
        return False, 0
    m1_s = r10 | r11 | r12
    if m1_s == 0:
        return True, 0
    if ((r12 >> _ctz32(m1_s)) & 1) != 0:
        r10, r11, r12 = vec3_neg(r10, r11, r12)

    a0, a1, a2 = wt.get(ax2, j)
    b0, b1, b2 = wt.get(ax2, i)
    if neg2:
        b0, b1, b2 = vec3_neg(b0, b1, b2)
    ok2, r20, r21, r22 = _vec3_add(mode, a0, a1, a2, b0, b1, b2)
    if not ok2:
        return False, 0
    m2_s = r20 | r21 | r22
    if m2_s == 0:
        return True, 0
    if ax2 < 2 and ((r22 >> _ctz32(m2_s)) & 1) != 0:
        r20, r21, r22 = vec3_neg(r20, r21, r22)

    nr20, nr21, nr22 = vec3_neg(r20, r21, r22) if ax2 == 2 else (r20, r21, r22)

    hit0 = False
    hit1 = False
    for ck in range(chunks):
        bm0 = 0
        bm1 = 0
        for lane in range(32):
            k = (ck << 5) + lane
            if k < rank and k != i and k != j:
                m1 = (wt.get(ax1, k) == (r10, r11, r12))
                k2 = wt.get(ax2, k)
                m2 = (k2 == (r20, r21, r22)) or (ax2 == 2 and k2 == (nr20, nr21, nr22))
                if m1 or m2:
                    eq_ax = _lds_eq_ax_signed(wt, ax, k, i)
                    h0 = False
                    h1 = False
                    if m1:
                        if eq_ax:
                            h0 = True
                            h1 = True
                        else:
                            if _lds_eq_ax_signed(wt, ax2, k, i):
                                h0 = True
                            if _lds_eq_ax_signed(wt, ax2, k, j):
                                h1 = True
                    if m2:
                        if eq_ax:
                            h0 = True
                            h1 = True
                        else:
                            if wt.eq(ax1, k, j):
                                h0 = True
                            if wt.eq(ax1, k, i):
                                h1 = True
                    if h0:
                        bm0 |= 1 << lane
                    if h1:
                        bm1 |= 1 << lane
        if bm0 != 0:
            hit0 = True
            if mode == R3Z_MODE_F3:
                break
        if bm1 != 0:
            hit1 = True
            if mode == R3Z_MODE_F3 and hit0:
                break

    if (not hit0) and (not hit1):
        return False, 0
    if mode == R3Z_MODE_F3:
        return True, (0 if hit0 else 1)

    for dr_try in range(2):
        if (dr_try == 0 and not hit0) or (dr_try == 1 and not hit1):
            continue
        _write_flip_lds(wt, mode, ax, dr_try, eps_n, w_neg, i, j, 84, 85)
        for ck in range(chunks):
            for lane in range(32):
                k = (ck << 5) + lane
                if k < rank and k != i and k != j:
                    if _can_merge_lds(wt, mode, 84, k) or _can_merge_lds(wt, mode, 85, k):
                        return True, dr_try
    return False, 0


def _cpu_flip_step(
    wt: TensorWork3, rq: List[int], mode: int, walker_mode: int, rank: int, best_rank: int, cool_now: int, d0: int, d1: int
) -> Tuple[int, int, int]:
    """Returns (moved, flips_delta, new_cool)."""
    if rank <= 1:
        return 0, 0, cool_now
    chunks = (rank + 31) >> 5
    i_base = (rank - 1) if (cool_now > 0 and (cool_now & 1) == 0) else _mod_u10(d0, rank)
    i_stride = 1 + _mod_u10(d0 >> 40, rank - 1)
    ax_pref = _mod_u10(d0 >> 16, 3)
    eps_pref = d1 & 1
    dr_pref = (d1 >> 1) & 1

    chosen_i = i_base
    mu = [0, 0, 0]
    mv = [0, 0, 0]
    mw = [0, 0, 0]
    cnt_u = cnt_v = cnt_w = 0
    direct_red = 0

    for attempt in range(8):
        if attempt > 0:
            chosen_i += i_stride
            if chosen_i >= rank:
                chosen_i -= rank
        mu = [0, 0, 0]
        mv = [0, 0, 0]
        mw = [0, 0, 0]
        cnt_u = cnt_v = cnt_w = 0
        direct_red = 0

        for ch in range(chunks):
            b_red = 0
            bu = bv = bw = 0
            for lane in range(32):
                j = (ch << 5) + lane
                if j >= rank or j == chosen_i:
                    continue
                if _can_merge_lds(wt, mode, chosen_i, j):
                    b_red |= 1 << lane
                else:
                    u_eq = wt.eq(0, chosen_i, j)
                    v_eq = wt.eq(1, chosen_i, j)
                    w_pos = wt.eq(2, chosen_i, j)
                    wj0, wj1, wj2 = wt.get(2, j)
                    nw0, nw1, nw2 = vec3_neg(wj0, wj1, wj2)
                    wi0, wi1, wi2 = wt.get(2, chosen_i)
                    w_neg = 1 if (wi0 == nw0 and wi1 == nw1 and wi2 == nw2) else 0
                    if u_eq:
                        if (mode == R3Z_MODE_F3
                            or _eval_flip_lds(wt, mode, 0, 0, 0, chosen_i, j)[0] != 0
                            or _eval_flip_lds(wt, mode, 0, 1, 0, chosen_i, j)[0] != 0):
                            bu |= 1 << lane
                    if v_eq:
                        if (mode == R3Z_MODE_F3
                            or _eval_flip_lds(wt, mode, 1, 0, 0, chosen_i, j)[0] != 0
                            or _eval_flip_lds(wt, mode, 1, 1, 0, chosen_i, j)[0] != 0):
                            bv |= 1 << lane
                    if w_pos or w_neg:
                        if (mode == R3Z_MODE_F3
                            or _eval_flip_lds(wt, mode, 2, 0, w_neg, chosen_i, j)[0] != 0
                            or _eval_flip_lds(wt, mode, 2, 1, w_neg, chosen_i, j)[0] != 0):
                            bw |= 1 << lane
            if b_red != 0:
                direct_red = 1
                break
            mu[ch], mv[ch], mw[ch] = bu, bv, bw
            cnt_u += bu.bit_count()
            cnt_v += bv.bit_count()
            cnt_w += bw.bit_count()
        if direct_red != 0 or (cnt_u + cnt_v + cnt_w) > 0:
            break

    if direct_red != 0:
        rq[0] = chosen_i
        return 1, 1, cool_now

    total_p = cnt_u + cnt_v + cnt_w
    if total_p == 0:
        return 0, 0, cool_now

    ax_masks = (mu, mv, mw)
    c_ax = c_j = c_dr = c_eps = 0
    found = 0

    if cool_now == 0 or rank <= best_rank:
        checked = 0
        for ak in range(3):
            if found or checked >= 6:
                break
            ax = ax_pref + ak
            if ax >= 3:
                ax -= 3
            for ch in range(chunks):
                if found or checked >= 6:
                    break
                mask = ax_masks[ax][ch]
                while mask != 0 and checked < 6:
                    j = (ch << 5) + _ctz32(mask)
                    mask &= (mask - 1)
                    w_neg = 1 if (ax == 2 and not wt.eq(2, chosen_i, j)) else 0
                    for ek in range(2):
                        eps_n = eps_pref ^ ek
                        ok_hit, hit_dr = _cpu_check_1step_fast(wt, mode, rank, chunks, ax, eps_n, w_neg, chosen_i, j)
                        if ok_hit:
                            c_ax, c_j, c_dr, c_eps, found = ax, j, hit_dr, eps_n, 1
                            break
                    checked += 1
                    if found:
                        break

    if not found:
        pick = _mod_u10(d0 >> 24, total_p)
        if pick < cnt_u:
            c_ax, c_j = 0, _select_from_3words(mu, pick)
        elif pick < cnt_u + cnt_v:
            c_ax, c_j = 1, _select_from_3words(mv, pick - cnt_u)
        else:
            c_ax, c_j = 2, _select_from_3words(mw, pick - cnt_u - cnt_v)
        c_dr = dr_pref
        c_eps = eps_pref

    w_neg = 1 if (c_ax == 2 and not wt.eq(2, chosen_i, c_j)) else 0
    pick_eps = c_eps
    if not found:
        s0, b0 = _eval_flip_lds(wt, mode, c_ax, eps_pref, w_neg, chosen_i, c_j)
        s1, b1 = _eval_flip_lds(wt, mode, c_ax, eps_pref ^ 1, w_neg, chosen_i, c_j)
        if s0 == 0:
            pick_eps = eps_pref ^ 1
        elif s1 != 0 and mode == R3Z_MODE_Z:
            if (((walker_mode & 4) != 0) and b1 < b0) or (b0 > 2 and b1 < b0):
                pick_eps = eps_pref ^ 1
    _write_flip_lds(wt, mode, c_ax, c_dr, pick_eps, w_neg, chosen_i, c_j, chosen_i, c_j)
    rq[0] = chosen_i
    rq[1] = c_j
    new_cool = (cool_now - 1) if cool_now > 0 else 0
    return 1, 1, new_cool


def _check_plus_lds(wt: TensorWork3, mode: int, ax: int, a_neg: int, b_neg: int, i: int, j: int) -> bool:
    ax1 = 1 if ax == 0 else 0
    ax2 = 1 if ax == 2 else 2

    a0, a1, a2 = wt.get(ax1, i)
    b0, b1, b2 = wt.get(ax1, j)
    if a_neg:
        b0, b1, b2 = vec3_neg(b0, b1, b2)
    ok, r0, r1, r2 = _vec3_add(mode, a0, a1, a2, b0, b1, b2)
    if (not ok) or (r0 | r1 | r2) == 0:
        return False

    a0, a1, a2 = wt.get(ax2, j)
    b0, b1, b2 = wt.get(ax2, i)
    if b_neg:
        b0, b1, b2 = vec3_neg(b0, b1, b2)
    ok, r0, r1, r2 = _vec3_add(mode, a0, a1, a2, b0, b1, b2)
    if (not ok) or (r0 | r1 | r2) == 0:
        return False

    a0, a1, a2 = wt.get(ax, i)
    b0, b1, b2 = wt.get(ax, j)
    if not a_neg:
        a0, a1, a2 = vec3_neg(a0, a1, a2)
    if not b_neg:
        b0, b1, b2 = vec3_neg(b0, b1, b2)
    ok, r0, r1, r2 = _vec3_add(mode, a0, a1, a2, b0, b1, b2)
    if (not ok) or (r0 | r1 | r2) == 0:
        return False
    return True


def _commit_plus_lds(
    wt: TensorWork3, mode: int, ax: int, a_neg: int, b_neg: int, i: int, j: int, new_slot: int
) -> None:
    ax1 = 1 if ax == 0 else 0
    ax2 = 1 if ax == 2 else 2

    wt.set(ax1, new_slot, *wt.get(ax1, j))
    wt.set(ax2, new_slot, *wt.get(ax2, i))

    a0, a1, a2 = wt.get(ax, i)
    b0, b1, b2 = wt.get(ax, j)
    if not a_neg:
        a0, a1, a2 = vec3_neg(a0, a1, a2)
    if not b_neg:
        b0, b1, b2 = vec3_neg(b0, b1, b2)
    _, r0, r1, r2 = _vec3_add(mode, a0, a1, a2, b0, b1, b2)
    wt.set(ax, new_slot, r0, r1, r2)

    a0, a1, a2 = wt.get(ax1, i)
    b0, b1, b2 = wt.get(ax1, j)
    if a_neg:
        b0, b1, b2 = vec3_neg(b0, b1, b2)
    _, r0, r1, r2 = _vec3_add(mode, a0, a1, a2, b0, b1, b2)
    wt.set(ax1, i, r0, r1, r2)

    a0, a1, a2 = wt.get(ax2, j)
    b0, b1, b2 = wt.get(ax2, i)
    if b_neg:
        b0, b1, b2 = vec3_neg(b0, b1, b2)
    _, r0, r1, r2 = _vec3_add(mode, a0, a1, a2, b0, b1, b2)
    wt.set(ax2, j, r0, r1, r2)

    wt.canonicalize(i, mode)
    wt.canonicalize(j, mode)
    wt.canonicalize(new_slot, mode)


def _stage_plus_vecs_slot84(
    wt: TensorWork3, mode: int, ax: int, a_neg: int, b_neg: int, i: int, j: int
) -> None:
    ax1 = 1 if ax == 0 else 0
    ax2 = 1 if ax == 2 else 2

    a0, a1, a2 = wt.get(ax, i)
    b0, b1, b2 = wt.get(ax, j)
    if not a_neg:
        a0, a1, a2 = vec3_neg(a0, a1, a2)
    if not b_neg:
        b0, b1, b2 = vec3_neg(b0, b1, b2)
    _, r0, r1, r2 = _vec3_add(mode, a0, a1, a2, b0, b1, b2)
    ms = r0 | r1 | r2
    if ax < 2 and ms != 0 and ((r2 >> _ctz32(ms)) & 1) != 0:
        r0, r1, r2 = vec3_neg(r0, r1, r2)
    wt.set(ax, 84, r0, r1, r2)

    a0, a1, a2 = wt.get(ax1, i)
    b0, b1, b2 = wt.get(ax1, j)
    if a_neg:
        b0, b1, b2 = vec3_neg(b0, b1, b2)
    _, r0, r1, r2 = _vec3_add(mode, a0, a1, a2, b0, b1, b2)
    ms = r0 | r1 | r2
    if ax1 < 2 and ms != 0 and ((r2 >> _ctz32(ms)) & 1) != 0:
        r0, r1, r2 = vec3_neg(r0, r1, r2)
    wt.set(ax1, 84, r0, r1, r2)

    a0, a1, a2 = wt.get(ax2, j)
    b0, b1, b2 = wt.get(ax2, i)
    if b_neg:
        b0, b1, b2 = vec3_neg(b0, b1, b2)
    _, r0, r1, r2 = _vec3_add(mode, a0, a1, a2, b0, b1, b2)
    ms = r0 | r1 | r2
    if ax2 < 2 and ms != 0 and ((r2 >> _ctz32(ms)) & 1) != 0:
        r0, r1, r2 = vec3_neg(r0, r1, r2)
    wt.set(ax2, 84, r0, r1, r2)


def _check_split_flip_lds(
    wt: TensorWork3, mode: int, ax: int, s_neg: int, e_neg: int, i: int, j: int
) -> Tuple[bool, int]:
    ax1 = 1 if ax == 0 else 0
    ax2 = 1 if ax == 2 else 2

    a0, a1, a2 = wt.get(ax, i)
    b0, b1, b2 = wt.get(ax, j)
    if not s_neg:
        b0, b1, b2 = vec3_neg(b0, b1, b2)
    ok, r0, r1, r2 = _vec3_add(mode, a0, a1, a2, b0, b1, b2)
    if (not ok) or (r0 | r1 | r2) == 0:
        return False, 20
    da_pop = (r0 | r1 | r2).bit_count()

    a0, a1, a2 = wt.get(ax1, i)
    b0, b1, b2 = wt.get(ax1, j)
    if s_neg:
        a0, a1, a2 = vec3_neg(a0, a1, a2)
    if e_neg:
        b0, b1, b2 = vec3_neg(b0, b1, b2)
    ok, r0, r1, r2 = _vec3_add(mode, a0, a1, a2, b0, b1, b2)
    if (not ok) or (r0 | r1 | r2) == 0:
        return False, 20

    a0, a1, a2 = wt.get(ax2, j)
    b0, b1, b2 = wt.get(ax2, i)
    if not e_neg:
        b0, b1, b2 = vec3_neg(b0, b1, b2)
    ok, r0, r1, r2 = _vec3_add(mode, a0, a1, a2, b0, b1, b2)
    if (not ok) or (r0 | r1 | r2) == 0:
        return False, 20
    return True, da_pop


def _commit_split_flip_lds(
    wt: TensorWork3, mode: int, ax: int, s_neg: int, e_neg: int, i: int, j: int, new_slot: int
) -> None:
    ax1 = 1 if ax == 0 else 0
    ax2 = 1 if ax == 2 else 2

    wt.set(ax, new_slot, *wt.get(ax, j))
    wt.set(ax2, new_slot, *wt.get(ax2, i))

    a0, a1, a2 = wt.get(ax1, i)
    b0, b1, b2 = wt.get(ax1, j)
    if s_neg:
        a0, a1, a2 = vec3_neg(a0, a1, a2)
    if e_neg:
        b0, b1, b2 = vec3_neg(b0, b1, b2)
    _, r0, r1, r2 = _vec3_add(mode, a0, a1, a2, b0, b1, b2)
    wt.set(ax1, new_slot, r0, r1, r2)

    a0, a1, a2 = wt.get(ax, i)
    b0, b1, b2 = wt.get(ax, j)
    if not s_neg:
        b0, b1, b2 = vec3_neg(b0, b1, b2)
    _, r0, r1, r2 = _vec3_add(mode, a0, a1, a2, b0, b1, b2)
    wt.set(ax, i, r0, r1, r2)

    a0, a1, a2 = wt.get(ax2, j)
    b0, b1, b2 = wt.get(ax2, i)
    if not e_neg:
        b0, b1, b2 = vec3_neg(b0, b1, b2)
    _, r0, r1, r2 = _vec3_add(mode, a0, a1, a2, b0, b1, b2)
    wt.set(ax2, j, r0, r1, r2)

    wt.canonicalize(i, mode)
    wt.canonicalize(j, mode)
    wt.canonicalize(new_slot, mode)


def _cpu_plus_or_split_step(
    wt: TensorWork3, rq: List[int], mode: int, walker_mode: int, rank: int, slack_lim: int, d0: int, d1: int
) -> Tuple[int, int, int]:
    """Returns (moved, new_rank, plus_delta)."""
    if rank >= slack_lim or rank >= R3Z_MAX_RANK or rank <= 1:
        return 0, rank, 0

    idx_i = _mod_u10(d0, rank)
    ax_p = _mod_u10(d0 >> 16, 3)
    j_rot = (d0 >> 24) & 31
    ab_start = d1 & 3
    chunks = (rank + 31) >> 5
    new_slot = rank
    move_kind = (d0 >> 56) & 3

    if move_kind == 0:
        am_i = wt.supp(ax_p, idx_i)
        lane_sc = [127] * 32
        lane_j = [-1] * 32
        lane_se = [ab_start] * 32
        for ch in range(chunks):
            for lane in range(32):
                j = (ch << 5) + lane
                if j < rank and j != idx_i:
                    am_j = wt.supp(ax_p, j)
                    if am_j == am_i:
                        continue
                    is_sub = ((am_i & am_j) == am_j)
                    for dk in range(4):
                        se = (ab_start + dk) & 3
                        ok, da_pop = _check_split_flip_lds(wt, mode, ax_p, se & 1, (se >> 1) & 1, idx_i, j)
                        if ok:
                            sc = da_pop if is_sub else (32 + da_pop)
                            if sc > 126:
                                sc = 126
                            if sc < lane_sc[lane]:
                                lane_sc[lane] = sc
                                lane_j[lane] = j
                                lane_se[lane] = se
        valid_m = 0
        for lane in range(32):
            if lane_j[lane] >= 0:
                valid_m |= 1 << lane
        if valid_m != 0:
            active = valid_m
            for b in range(6, -1, -1):
                bit = 1 << b
                m = 0
                for lane in range(32):
                    if ((active >> lane) & 1) and (lane_sc[lane] & bit) == 0:
                        m |= 1 << lane
                if m != 0:
                    active = m
            wlane = _ctz32(active)
            sp_j = lane_j[wlane]
            sp_se = lane_se[wlane]
            _commit_split_flip_lds(wt, mode, ax_p, sp_se & 1, (sp_se >> 1) & 1, idx_i, sp_j, new_slot)
            rq[0] = new_slot
            rq[1] = sp_j
            rq[2] = idx_i
            return 1, rank + 1, 1

    chosen_j = -1
    chosen_ab = ab_start

    if move_kind == 1:
        best_j = -1
        best_ab = ab_start
        best_sc = 0
        seed_c = (d0 >> 10) & MASK32
        for pr in range(5):
            cr = _mod_u10(seed_c + pr * 19, rank - 1)
            cand = (cr + 1) if cr >= idx_i else cr
            found_ab = 4
            for dk in range(4):
                ab = (ab_start + dk) & 3
                if _check_plus_lds(wt, mode, ax_p, ab & 1, (ab >> 1) & 1, idx_i, cand):
                    found_ab = ab
                    break
            if found_ab >= 4:
                continue
            _stage_plus_vecs_slot84(wt, mode, ax_p, found_ab & 1, (found_ab >> 1) & 1, idx_i, cand)
            hu = hv = hw = 0
            for ch in range(chunks):
                for lane in range(32):
                    k = (ch << 5) + lane
                    if k < rank and k != idx_i and k != cand:
                        if wt.eq(0, 84, k):
                            hu |= 1 << lane
                        if wt.eq(1, 84, k):
                            hv |= 1 << lane
                        if _lds_eq_ax_signed(wt, 2, 84, k):
                            hw |= 1 << lane
            sc = (1 if hu != 0 else 0) + (1 if hv != 0 else 0) + (1 if hw != 0 else 0)
            if best_j < 0 or sc > best_sc:
                best_j = cand
                best_ab = found_ab
                best_sc = sc
                if best_sc >= 2:
                    break
        chosen_j = best_j
        chosen_ab = best_ab

    if chosen_j < 0 and (move_kind == 2 or (((walker_mode & 1) != 0) and move_kind != 3)):
        um_i = wt.supp(0, idx_i)
        vm_i = wt.supp(1, idx_i)
        wm_i = wt.supp(2, idx_i)
        lane_h = [127] * 32
        lane_j = [-1] * 32
        lane_ab = [ab_start] * 32
        for ch in range(chunks):
            for lane in range(32):
                j = (ch << 5) + lane
                if j < rank and j != idx_i:
                    ok_ab = 4
                    for dk in range(4):
                        ab = (ab_start + dk) & 3
                        if _check_plus_lds(wt, mode, ax_p, ab & 1, (ab >> 1) & 1, idx_i, j):
                            ok_ab = ab
                            break
                    if ok_ab < 4:
                        h = (
                            (wt.supp(0, j) ^ um_i).bit_count()
                            + (wt.supp(1, j) ^ vm_i).bit_count()
                            + (wt.supp(2, j) ^ wm_i).bit_count()
                        )
                        if h > 126:
                            h = 126
                        if h < lane_h[lane]:
                            lane_h[lane] = h
                            lane_j[lane] = j
                            lane_ab[lane] = ok_ab
        valid_m = 0
        for lane in range(32):
            if lane_j[lane] >= 0:
                valid_m |= 1 << lane
        if valid_m != 0:
            active = valid_m
            for b in range(6, -1, -1):
                bit = 1 << b
                m = 0
                for lane in range(32):
                    if ((active >> lane) & 1) and (lane_h[lane] & bit) == 0:
                        m |= 1 << lane
                if m != 0:
                    active = m
            wlane = _ctz32(active)
            chosen_j = lane_j[wlane]
            chosen_ab = lane_ab[wlane]

    if chosen_j < 0:
        ch_start = _mod_u10(d0 >> 32, chunks)
        for c in range(chunks):
            ch = ch_start + c
            if ch >= chunks:
                ch -= chunks
            bm = 0
            lane_ab = [ab_start] * 32
            for lane in range(32):
                j = (ch << 5) + lane
                if j < rank and j != idx_i:
                    for dk in range(4):
                        ab = (ab_start + dk) & 3
                        if _check_plus_lds(wt, mode, ax_p, ab & 1, (ab >> 1) & 1, idx_i, j):
                            bm |= 1 << lane
                            lane_ab[lane] = ab
                            break
            if bm != 0:
                wlane = _pick_from_mask32(bm, j_rot)
                chosen_j = (ch << 5) + wlane
                chosen_ab = lane_ab[wlane]
                break

    if chosen_j < 0:
        return 0, rank, 0

    _commit_plus_lds(wt, mode, ax_p, chosen_ab & 1, (chosen_ab >> 1) & 1, idx_i, chosen_j, new_slot)
    rq[0] = new_slot
    rq[1] = chosen_j
    rq[2] = idx_i
    return 1, rank + 1, 1


def _transpose_mask_sq(x: int, n: int) -> int:
    out = 0
    for i in range(n):
        for j in range(n):
            if (x >> (i * n + j)) & 1:
                out |= 1 << (j * n + i)
    return out


def _cpu_cyclic_shift_sq(wt: TensorWork3, mode: int, rank: int, n: int) -> None:
    for k in range(rank):
        u0, u1, u2 = wt.get(0, k)
        v0, v1, v2 = wt.get(1, k)
        w0, w1, w2 = wt.get(2, k)
        wt.set(0, k, v0, v1, v2)
        wt.set(1, k, _transpose_mask_sq(w0, n), _transpose_mask_sq(w1, n), _transpose_mask_sq(w2, n))
        wt.set(2, k, _transpose_mask_sq(u0, n), _transpose_mask_sq(u1, n), _transpose_mask_sq(u2, n))
        wt.canonicalize(k, mode)


def _apply_vec_shear(
    mode: int, is_row: int, mask: int, src_pos: int, dst_pos: int, neg_s: int,
    b0: int, b1: int, b2: int
) -> Tuple[bool, int, int, int]:
    if is_row:
        x0 = (((b0 >> src_pos) & mask) << dst_pos) & MASK20
        x1 = (((b1 >> src_pos) & mask) << dst_pos) & MASK20
        x2 = (((b2 >> src_pos) & mask) << dst_pos) & MASK20
    elif dst_pos > src_pos:
        sh = dst_pos - src_pos
        x0 = ((b0 & mask) << sh) & MASK20
        x1 = ((b1 & mask) << sh) & MASK20
        x2 = ((b2 & mask) << sh) & MASK20
    else:
        sh = src_pos - dst_pos
        x0 = ((b0 & mask) >> sh) & MASK20
        x1 = ((b1 & mask) >> sh) & MASK20
        x2 = ((b2 & mask) >> sh) & MASK20
    if neg_s:
        x0, x1, x2 = vec3_neg(x0, x1, x2)
    return _vec3_add(mode, b0, b1, b2, x0, x1, x2)


def _apply_vec_signed_swap(
    is_row: int, mask_a: int, mask_b: int, pos_a: int, pos_b: int, neg_b: int,
    b0: int, b1: int, b2: int,
) -> Tuple[int, int, int]:
    if is_row:
        a0 = (b0 >> pos_a) & mask_a
        a1 = (b1 >> pos_a) & mask_a
        a2 = (b2 >> pos_a) & mask_a
        c0 = (b0 >> pos_b) & mask_a
        c1 = (b1 >> pos_b) & mask_a
        c2 = (b2 >> pos_b) & mask_a
        clr = (~((mask_a << pos_a) | (mask_a << pos_b))) & MASK20
        b0 &= clr
        b1 &= clr
        b2 &= clr
        if neg_b == 0:
            a0, a1, a2 = vec3_neg(a0, a1, a2)
        else:
            c0, c1, c2 = vec3_neg(c0, c1, c2)
        b0 = (b0 | (a0 << pos_b) | (c0 << pos_a)) & MASK20
        b1 = (b1 | (a1 << pos_b) | (c1 << pos_a)) & MASK20
        b2 = (b2 | (a2 << pos_b) | (c2 << pos_a)) & MASK20
        return b0, b1, b2
    a0, a1, a2 = b0 & mask_a, b1 & mask_a, b2 & mask_a
    c0, c1, c2 = b0 & mask_b, b1 & mask_b, b2 & mask_b
    clr = (~(mask_a | mask_b)) & MASK20
    b0 &= clr
    b1 &= clr
    b2 &= clr
    if neg_b == 0:
        a0, a1, a2 = vec3_neg(a0, a1, a2)
    else:
        c0, c1, c2 = vec3_neg(c0, c1, c2)
    if pos_b > pos_a:
        sh = pos_b - pos_a
        b0 = (b0 | (a0 << sh) | (c0 >> sh)) & MASK20
        b1 = (b1 | (a1 << sh) | (c1 >> sh)) & MASK20
        b2 = (b2 | (a2 << sh) | (c2 >> sh)) & MASK20
    else:
        sh = pos_a - pos_b
        b0 = (b0 | (a0 >> sh) | (c0 << sh)) & MASK20
        b1 = (b1 | (a1 >> sh) | (c1 << sh)) & MASK20
        b2 = (b2 | (a2 >> sh) | (c2 << sh)) & MASK20
    return b0, b1, b2


def _cpu_gl_shear(wt: TensorWork3, mode: int, rank: int, n: int, m: int, p: int, d0: int) -> None:
    sh_ax = _mod_u10(d0 >> 40, 3)
    dim_len = n if sh_ax == 0 else (m if sh_ax == 1 else p)
    if dim_len < 2:
        return
    idx_a = _mod_u10(d0 >> 48, dim_len)
    off_b = 1 + _mod_u10(d0 >> 52, dim_len - 1)
    idx_b = idx_a + off_b
    if idx_b >= dim_len:
        idx_b -= dim_len
    s_neg = (d0 >> 56) & 1
    want_swap = (d0 >> 57) & 1

    ma1 = mb1 = ma2 = mb2 = mask1 = mask2 = 0
    if sh_ax == 0:
        ax1, is_row1, ma1, mb1, pa1, pb1 = 0, 1, (1 << m) - 1, (1 << m) - 1, idx_a * m, idx_b * m
        src1, dst1, mask1, neg1 = pa1, pb1, ma1, s_neg ^ 1
        ax2, is_row2, ma2, mb2, pa2, pb2 = 2, 1, (1 << p) - 1, (1 << p) - 1, idx_a * p, idx_b * p
        src2, dst2, mask2, neg2 = pb2, pa2, ma2, s_neg
    elif sh_ax == 1:
        ax1, is_row1, pa1, pb1 = 0, 0, idx_a, idx_b
        for i in range(n):
            ma1 |= 1 << (i * m + idx_a)
            mb1 |= 1 << (i * m + idx_b)
        src1, dst1, mask1, neg1 = pb1, pa1, mb1, s_neg
        ax2, is_row2, ma2, mb2, pa2, pb2 = 1, 1, (1 << p) - 1, (1 << p) - 1, idx_a * p, idx_b * p
        src2, dst2, mask2, neg2 = pa2, pb2, ma2, s_neg ^ 1
    else:
        ax1, is_row1, pa1, pb1 = 1, 0, idx_a, idx_b
        for j in range(m):
            ma1 |= 1 << (j * p + idx_a)
            mb1 |= 1 << (j * p + idx_b)
        src1, dst1, mask1, neg1 = pb1, pa1, mb1, s_neg ^ 1
        ax2, is_row2, pa2, pb2 = 2, 0, idx_a, idx_b
        for i in range(n):
            ma2 |= 1 << (i * p + idx_a)
            mb2 |= 1 << (i * p + idx_b)
        src2, dst2, mask2, neg2 = pa2, pb2, ma2, s_neg

    if want_swap == 0 and mode == R3Z_MODE_Z:
        ok_shear = False
        for try_s in range(2):
            n1 = neg1 ^ try_s
            n2 = neg2 ^ try_s
            any_ovf = False
            for k in range(rank):
                ok1, *_ = _apply_vec_shear(mode, is_row1, mask1, src1, dst1, n1, *wt.get(ax1, k))
                ok2, *_ = _apply_vec_shear(mode, is_row2, mask2, src2, dst2, n2, *wt.get(ax2, k))
                if (not ok1) or (not ok2):
                    any_ovf = True
                    break
            if not any_ovf:
                neg1, neg2 = n1, n2
                ok_shear = True
                break
        if not ok_shear:
            want_swap = 1

    for k in range(rank):
        if want_swap == 0:
            _, b0, b1, b2 = _apply_vec_shear(mode, is_row1, mask1, src1, dst1, neg1, *wt.get(ax1, k))
            wt.set(ax1, k, b0, b1, b2)
            _, b0, b1, b2 = _apply_vec_shear(mode, is_row2, mask2, src2, dst2, neg2, *wt.get(ax2, k))
            wt.set(ax2, k, b0, b1, b2)
        else:
            b0, b1, b2 = _apply_vec_signed_swap(is_row1, ma1, mb1, pa1, pb1, s_neg, *wt.get(ax1, k))
            wt.set(ax1, k, b0, b1, b2)
            b0, b1, b2 = _apply_vec_signed_swap(is_row2, ma2, mb2, pa2, pb2, s_neg, *wt.get(ax2, k))
            wt.set(ax2, k, b0, b1, b2)
        wt.canonicalize(k, mode)


def choose_seed_for_epoch(widx: int, epoch: int, aux_flags: int) -> int:
    if (aux_flags & 0x10) != 0:
        return 3
    if epoch == 0:
        if widx < 12:
            return 0
        return (widx >> 5) & 3
    h = sm64_mix(widx ^ ((epoch * SM64_INC) & MASK64)) & 7
    if h == 7:
        return 3
    return _mod_u10(h, 3)


def assign_slot_target(widx: int, aux_flags: int = 0) -> Tuple[int, int, int]:
    focus = aux_flags & 0xF
    mode = widx & 1
    if 1 <= focus <= R3Z_NUM_SHAPES:
        tidx = focus - 1
    elif widx < 12:
        tidx = widx >> 1
    else:
        w = (widx >> 1) & 15
        if w < 1:
            tidx = 0
        elif w < 4:
            tidx = 1
        elif w < 8:
            tidx = 2
        elif w < 10:
            tidx = 3
        elif w < 13:
            tidx = 4
        else:
            tidx = 5
    return tidx, mode, choose_seed_for_epoch(widx, 0, aux_flags)


# ---------------------------------------------------------------------------
# Arena Global Header & Walker Slot Codec
# ---------------------------------------------------------------------------

def _unpack_ghdr(arena: bytes) -> Dict[str, Any]:
    best_even = list(struct.unpack_from("<12I", arena, 0))
    best_odd = list(struct.unpack_from("<12I", arena, 48))
    init_magic = struct.unpack_from("<I", arena, 96)[0]
    bank_seq = list(struct.unpack_from("<2Q", arena, 104))
    champ_even = list(struct.unpack_from("<384Q", arena, 160))
    champ_odd = list(struct.unpack_from("<384Q", arena, 160 + 3072))
    return {
        "best_even": best_even,
        "best_odd": best_odd,
        "init_magic": init_magic,
        "bank_seq": bank_seq,
        "champ_even": champ_even,
        "champ_odd": champ_odd,
    }


def _pack_ghdr(arena: bytearray, gh: Dict[str, Any]) -> None:
    struct.pack_into("<12I", arena, 0, *gh["best_even"])
    struct.pack_into("<12I", arena, 48, *gh["best_odd"])
    struct.pack_into("<I", arena, 96, gh["init_magic"] & MASK32)
    struct.pack_into("<2Q", arena, 104, gh["bank_seq"][0] & MASK64, gh["bank_seq"][1] & MASK64)
    struct.pack_into("<384Q", arena, 160, *gh["champ_even"])
    struct.pack_into("<384Q", arena, 160 + 3072, *gh["champ_odd"])


def _slot_off(widx: int) -> int:
    return R3Z_HEADER_BYTES + (widx * R3Z_SLOT_BYTES)


def _unpack_slot_hdr(arena: bytes, widx: int) -> Tuple[int, int, int, int, int, int, int]:
    off = _slot_off(widx)
    rng, bsl, bsh, m0, m1, m2, pad0 = struct.unpack_from("<7Q", arena, off)
    return rng, bsl, bsh, m0, m1, m2, pad0


def _pack_slot_hdr(
    arena: bytearray, widx: int, rng: int, bsl: int, bsh: int, m0: int, m1: int, m2: int, pad0: int = 0
) -> None:
    off = _slot_off(widx)
    struct.pack_into(
        "<8Q", arena, off,
        rng & MASK64, bsl & MASK64, bsh & MASK64,
        m0 & MASK64, m1 & MASK64, m2 & MASK64, pad0 & MASK64, 0,
    )


def _unpack_slot_uvw(arena: bytes, widx: int, best: bool) -> Tuple[List[int], List[int], List[int]]:
    base = _slot_off(widx) + 64 + (2016 if best else 0)
    us = list(struct.unpack_from("<84Q", arena, base + 0))
    vs = list(struct.unpack_from("<84Q", arena, base + 672))
    ws = list(struct.unpack_from("<84Q", arena, base + 1344))
    return us, vs, ws


def _pack_slot_uvw(arena: bytearray, widx: int, best: bool, us: Sequence[int], vs: Sequence[int], ws: Sequence[int]) -> None:
    base = _slot_off(widx) + 64 + (2016 if best else 0)
    struct.pack_into("<84Q", arena, base + 0, *us)
    struct.pack_into("<84Q", arena, base + 672, *vs)
    struct.pack_into("<84Q", arena, base + 1344, *ws)


# ---------------------------------------------------------------------------
# Full Bit-Exact CPU Mirrors of `r2_init_state` & `r2_step_batch`
# ---------------------------------------------------------------------------

def cpu_init_state(const_data: Dict[str, Any], cfg: Dict[str, Any]) -> Tuple[bytes, Dict[str, int]]:
    arena_bytes = int(cfg["arena_bytes"])
    num_walkers = (arena_bytes >> 12) - 2
    out_buf = bytearray(arena_bytes)
    seed_u64 = int(cfg["seed_u64"]) & MASK64
    aux_flags = int(cfg.get("aux_flags", 0)) & MASK64
    force_sb = 1 if (aux_flags & 0x10) != 0 else 0

    best_even = [0] * R3Z_NUM_SM
    best_odd = [0] * R3Z_NUM_SM
    for sm in range(R3Z_NUM_SM):
        tidx = sm >> 1
        sp = const_data["shapes"][tidx]
        init_r = int(sp["schoolbook_rank"]) if force_sb else int(sp["best_seed_rank"])
        best_even[sm] = init_r
        best_odd[sm] = init_r
    gh = {
        "best_even": best_even,
        "best_odd": best_odd,
        "init_magic": R3Z_ARENA_INIT_MAGIC,
        "bank_seq": [0, 0],
        "champ_even": [R3Z_NO_CHAMP_KEY] * (R3Z_NUM_SM * R3Z_BEAM_BUCKETS),
        "champ_odd": [R3Z_NO_CHAMP_KEY] * (R3Z_NUM_SM * R3Z_BEAM_BUCKETS),
    }
    _pack_ghdr(out_buf, gh)

    evals = 0
    xlo = 0
    xhi = 0
    for w in range(num_walkers):
        tidx, mode, sidx = assign_slot_target(w, aux_flags)
        sm = (tidx << 1) | mode
        sd = const_data["seeds_by_sm"][sm][sidx]
        srk = int(sd["seed_rank"])
        traj_seed = sg3_rng_seed(seed_u64, 0, sm, w)
        wmode = (traj_seed >> 40) & 0xFF
        ep_len = 2048 << ((wmode >> 6) & 3)
        m0 = (
            tidx
            | (mode << 4)
            | (sidx << 5)
            | (srk << 8)
            | (srk << 16)
            | (0 << 24)
            | (srk << 32)
            | (srk << 40)
            | (wmode << 48)
            | (srk << 56)
        ) & MASK64
        m1 = (ep_len << 16) & MASK64
        _pack_slot_hdr(out_buf, w, traj_seed, int(sd["sig_lo"]), int(sd["sig_hi"]), m0, m1, 0)
        evals += 1
        xlo ^= (int(sd["sig_lo"]) ^ ((sm << 56) & MASK64)) & MASK64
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
    return bytes(out_buf), stats


def cpu_step_batch(
    arena_in: bytes,
    const_data: Dict[str, Any],
    cfg: Dict[str, Any],
) -> Tuple[bytes, Dict[str, int], List[Dict[str, Any]]]:
    arena = bytearray(arena_in)
    arena_bytes = int(cfg["arena_bytes"])
    num_walkers = (arena_bytes >> 12) - 2
    grid_blocks = int(cfg["grid_blocks"])
    total_warps = grid_blocks * R3Z_WARPS_PER_WG
    work_offset = int(cfg["work_offset"])
    batch_seq = int(cfg["batch_seq"])
    seed_u64 = int(cfg["seed_u64"]) & MASK64
    aux_flags = int(cfg.get("aux_flags", 0)) & MASK64
    inner_iters = int(cfg["inner_iters"])
    max_out = int(cfg["max_out_records"])
    steps_this_batch = max(1, inner_iters * R3Z_STEPS_PER_ITER)

    gh_in = _unpack_ghdr(arena_in)
    gh_out = {
        "best_even": list(gh_in["best_even"]),
        "best_odd": list(gh_in["best_odd"]),
        "init_magic": gh_in["init_magic"],
        "bank_seq": list(gh_in["bank_seq"]),
        "champ_even": list(gh_in["champ_even"]),
        "champ_odd": list(gh_in["champ_odd"]),
    }
    stamp = (batch_seq + 1) & MASK64
    s0, s1 = gh_in["bank_seq"][0], gh_in["bank_seq"][1]
    wr_bank = 0 if s0 == stamp else (1 if s1 == stamp else (0 if s1 > s0 else 1))
    rd_bank = 1 - wr_bank
    rd_best = gh_in["best_even"] if rd_bank == 0 else gh_in["best_odd"]
    wr_best = gh_out["best_even"] if wr_bank == 0 else gh_out["best_odd"]
    rd_ch = gh_in["champ_even"] if rd_bank == 0 else gh_in["champ_odd"]
    wr_ch = gh_out["champ_even"] if wr_bank == 0 else gh_out["champ_odd"]
    active_warps = min(total_warps, num_walkers)
    small_arena = 1 if num_walkers <= 128 else 0
    if active_warps > 0:
        gh_out["bank_seq"][wr_bank] = stamp

    total_evals = 0
    total_hits = 0
    xlo = 0
    xhi = 0
    metric_a = 0
    metric_b = 0
    records: List[Dict[str, Any]] = []

    def _emit_chunks(
        sp: Dict[str, Any],
        widx: int, tidx: int, mode: int, rank: int, seed_idx: int, init_seed_rk: int,
        wmode: int, ep_step: int, ep_id: int, plus_done: int, rec_flags: int,
        sig_lo: int, sig_hi: int, us: Sequence[int], vs: Sequence[int], ws: Sequence[int],
    ) -> None:
        n_chunks = _ceil_div_7(rank)
        wr_z = int(sp["world_record_z"])
        beats_wr = 1 if rank < wr_z else 0
        rec_cap = max_out if beats_wr else min(max_out, R3Z_NON_WR_REC_CAP)
        if len(records) + n_chunks > rec_cap:
            return
        z_bonus = 1 if mode == R3Z_MODE_Z else 0
        score = (beats_wr << 40) | ((256 - rank) << 16) | (z_bonus << 12) | (tidx << 4) | (seed_idx & 7)
        sec = (tidx << 40) | (mode << 32) | (wr_z << 16) | rank
        shape_word = (
            int(sp["n"])
            | (int(sp["m"]) << 8)
            | (int(sp["p"]) << 16)
            | (init_seed_rk << 24)
            | (int(sp["schoolbook_rank"]) << 32)
            | (wmode << 40)
            | ((plus_done & 0xFFFF) << 48)
        ) & MASK64
        for c in range(n_chunks):
            pl = [0] * R2_PAYLOAD_U64_COUNT
            pl[0] = (
                tidx
                | (mode << 8)
                | (rank << 16)
                | (c << 24)
                | (n_chunks << 32)
                | (seed_idx << 40)
                | (wr_z << 48)
                | ((rec_flags & 0xFF) << 56)
            ) & MASK64
            pl[1] = (ep_step | ((ep_id & MASK32) << 32)) & MASK64
            t0 = c * R3Z_TRIPLES_PER_CHUNK
            for g in range(R3Z_TRIPLES_PER_CHUNK):
                k = t0 + g
                pl[2 + g * 3 + 0] = (us[k] if k < rank else 0) & MASK64
                pl[2 + g * 3 + 1] = (vs[k] if k < rank else 0) & MASK64
                pl[2 + g * 3 + 2] = (ws[k] if k < rank else 0) & MASK64
            pl[23] = shape_word
            records.append(
                {
                    "seed_u64": seed_u64,
                    "batch_seq": batch_seq & MASK64,
                    "work_id": widx & MASK64,
                    "hunt_id": R3Z_HUNT_ID,
                    "kind_id": 1 if mode == R3Z_MODE_Z else 2,
                    "score_q16": score,
                    "secondary_metric": sec,
                    "sig_lo": sig_lo & MASK64,
                    "sig_hi": sig_hi & MASK64,
                    "payload_u64": pl,
                }
            )

    for gw in range(active_warps):
        widx = ((work_offset >> 5) + gw) % num_walkers
        rng, bsl, bsh, m0, m1, m2, pad0_in = _unpack_slot_hdr(arena_in, widx)

        tidx = m0 & 15
        mode = (m0 >> 4) & 1
        seed_idx = (m0 >> 5) & 7
        r = (m0 >> 8) & 255
        best_rank = (m0 >> 16) & 255
        best_stored_rk = (m0 >> 24) & 255
        slot_ever_best = (m0 >> 32) & 255
        emitted_best_rk = (m0 >> 40) & 255
        walker_mode = (m0 >> 48) & 255
        init_seed_rk = (m0 >> 56) & 255

        ep_step = m1 & 65535
        ep_len = (m1 >> 16) & 65535
        stagnation = (m1 >> 32) & 65535
        best_step_idx = (m1 >> 48) & 65535

        restart_epoch = m2 & MASK32
        plus_done = (m2 >> 32) & 65535
        flips_done = (m2 >> 48) & 65535

        tunnel_cool = pad0_in & 255
        tunneled_flag = (pad0_in >> 8) & 255
        best_pop = (pad0_in >> 16) & 65535

        sm = (tidx << 1) | mode
        my_b = (widx >> 5) & (R3Z_BEAM_BUCKETS - 1)
        prev_gb = rd_best[sm]
        if prev_gb < wr_best[sm]:
            wr_best[sm] = prev_gb

        my_ckey = rd_ch[sm * R3Z_BEAM_BUCKETS + my_b]
        if my_ckey != R3Z_NO_CHAMP_KEY and my_ckey < wr_ch[sm * R3Z_BEAM_BUCKETS + my_b]:
            wr_ch[sm * R3Z_BEAM_BUCKETS + my_b] = my_ckey
        is_pinned = 1 if (my_ckey != R3Z_NO_CHAMP_KEY and (my_ckey & 0xFFFFFFFFFF) == widx) else 0

        min_c_rk = 255
        for b in range(R3Z_BEAM_BUCKETS):
            ck = rd_ch[sm * R3Z_BEAM_BUCKETS + b]
            if ck != R3Z_NO_CHAMP_KEY:
                cr = ck >> 40
                if cr < min_c_rk:
                    min_c_rk = cr
        picked_ck = R3Z_NO_CHAMP_KEY
        if min_c_rk < 255:
            start_b = (widx ^ batch_seq) & (R3Z_BEAM_BUCKETS - 1)
            for k in range(R3Z_BEAM_BUCKETS):
                b = (start_b + k) & (R3Z_BEAM_BUCKETS - 1)
                ck = rd_ch[sm * R3Z_BEAM_BUCKETS + b]
                if ck != R3Z_NO_CHAMP_KEY and (ck >> 40) <= min_c_rk + 1:
                    picked_ck = ck
                    break

        rd_c_rk = (picked_ck >> 40) if picked_ck != R3Z_NO_CHAMP_KEY else 255
        rd_c_idx = (picked_ck & 0xFFFFFFFFFF) if picked_ck != R3Z_NO_CHAMP_KEY else R3Z_NO_CHAMP_KEY

        sp = const_data["shapes"][tidx]
        wr_z = int(sp["world_record_z"])
        pmax = int(sp["plus_max_rank"])
        dn, dm, dp = int(sp["n"]), int(sp["m"]), int(sp["p"])

        emit_flag = 0
        emit_best_rk = 255
        emit_seed_idx = 0
        emit_step = 0
        emit_epoch = 0
        emit_wmode = 0
        emit_sig_lo = 0
        emit_sig_hi = 0
        emit_rec_flags = 0
        wrote_best = 0
        w_hits = 0

        wt = TensorWork3()
        want_clone = 0
        if rd_c_rk < 255:
            clone_gate = 1 if (((widx ^ batch_seq) & 3) != 0) else 0
            deferred_clone = 1 if (ep_step == 0 and seed_idx == 4) else 0
            if deferred_clone or (clone_gate and (rd_c_rk < best_rank or (ep_step == 0 and rd_c_rk <= best_rank))):
                want_clone = 1

        if want_clone:
            cus, cvs, cws = _unpack_slot_uvw(arena_in, rd_c_idx, best=True)
            r = rd_c_rk
            best_rank = rd_c_rk
            ep_step = 0
            stagnation = 0
            wt.load_packed(cus, cvs, cws, r)
            seed_idx = 4
            best_step_idx = 0
            flips_done = 0
            plus_done = 0
            emitted_best_rk = rd_c_rk
            tunnel_cool = 0
            tunneled_flag = 0
            if rd_c_rk < slot_ever_best:
                slot_ever_best = rd_c_rk
            need_champ_emit = 1 if (rd_c_rk < prev_gb and is_pinned == 0) else 0
            if need_champ_emit:
                slo, shi, pop = wt.compute_digest(r, mode)
                best_pop = pop
                best_stored_rk = r
                wrote_best = 1
                emit_flag = 1
                emit_best_rk = r
                emit_seed_idx = 4
                emit_step = 0
                emit_epoch = restart_epoch
                emit_wmode = walker_mode
                emit_sig_lo, emit_sig_hi = slo, shi
                emit_rec_flags = (1 if r < wr_z else 0) | (4 if r == wr_z else 0) | 8
                bus, bvs, bws = wt.store_packed(r)
                _pack_slot_uvw(arena, widx, True, bus, bvs, bws)
        elif ep_step == 0:
            sidx_cur = 3 if ((aux_flags & 0x10) != 0) else (seed_idx & 3)
            sd = const_data["seeds_by_sm"][sm][sidx_cur]
            r = int(sd["seed_rank"])
            best_rank = r
            seed_idx = sidx_cur
            tunnel_cool = 0
            tunneled_flag = 0
            wt.load_packed(sd["U"], sd["V"], sd["W"], r)
            if batch_seq <= 1 and work_offset == 0 and widx < 12 and is_pinned == 0:
                bus, bvs, bws = wt.store_packed(r)
                _pack_slot_uvw(arena, widx, True, bus, bvs, bws)
                slo, shi, pop = wt.compute_digest(r, mode)
                best_pop = pop
                best_stored_rk = r
                wrote_best = 1
                emit_flag = 1
                emit_best_rk = r
                emit_seed_idx = sidx_cur
                emit_step = 0
                emit_epoch = restart_epoch
                emit_wmode = walker_mode
                emit_sig_lo, emit_sig_hi = slo, shi
                emit_rec_flags = 2 | (4 if r == wr_z else 0)
                w_hits += 1
        else:
            aus, avs, aws = _unpack_slot_uvw(arena_in, widx, best=False)
            wt.load_packed(aus, avs, aws, r)

        for s_it in range(steps_this_batch):
            rq = [0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF]
            prev_rank = r

            smode = ((walker_mode >> 1) & 1) | (((walker_mode >> 5) & 1) << 1)
            max_slack = 2 if smode == 0 else (3 if smode == 1 else 4)
            p_plus = 48 << (((walker_mode >> 3) & 3) << 1)
            slack_lim = min(best_rank + max_slack, pmax, R3Z_MAX_RANK - 1)

            if stagnation >= 48 and ((ep_step + 1) & 127) == 0:
                rng, d0 = sm64_next(rng)
                if dn == dm and dm == dp and ((d0 >> 44) & 1) == 0:
                    _cpu_cyclic_shift_sq(wt, mode, r, dn)
                else:
                    _cpu_gl_shear(wt, mode, r, dn, dm, dp, d0)
            elif r >= slack_lim and stagnation >= (p_plus << 2):
                if rd_c_rk < 255 and rd_c_rk <= best_rank:
                    cus, cvs, cws = _unpack_slot_uvw(arena_in, rd_c_idx, best=True)
                    r = rd_c_rk
                    best_rank = rd_c_rk
                    wt.load_packed(cus, cvs, cws, r)
                elif best_stored_rk > 0 and best_stored_rk <= best_rank:
                    bus, bvs, bws = _unpack_slot_uvw(arena, widx, best=True)
                    r = best_stored_rk
                    best_rank = best_stored_rk
                    wt.load_packed(bus, bvs, bws, r)
                elif rd_c_rk < 255:
                    cus, cvs, cws = _unpack_slot_uvw(arena_in, rd_c_idx, best=True)
                    r = rd_c_rk
                    if rd_c_rk < best_rank:
                        best_rank = rd_c_rk
                    wt.load_packed(cus, cvs, cws, r)
                else:
                    sidx_p = 3 if ((aux_flags & 0x10) != 0) else (seed_idx & 3)
                    sd_p = const_data["seeds_by_sm"][sm][sidx_p]
                    r = int(sd_p["seed_rank"])
                    if r < best_rank:
                        best_rank = r
                    wt.load_packed(sd_p["U"], sd_p["V"], sd_p["W"], r)
                tunnel_cool = 0
                tunneled_flag = 0
                stagnation = 0
            elif stagnation >= p_plus and r >= 2 and r < slack_lim:
                n_jumps = 1
                if r == best_rank:
                    if smode == 3 and (r + 3) <= slack_lim:
                        n_jumps = 3
                    elif smode >= 1 and (r + 2) <= slack_lim:
                        n_jumps = 2
                elif smode == 3 and (r + 2) <= slack_lim:
                    n_jumps = 2
                for _jp in range(n_jumps):
                    if r < 2 or r >= slack_lim or r >= R3Z_MAX_RANK:
                        break
                    rq = [0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF]
                    rng, d0 = sm64_next(rng)
                    rng, d1 = sm64_next(rng)
                    pm, r, pd = _cpu_plus_or_split_step(wt, rq, mode, walker_mode, r, slack_lim, d0, d1)
                    plus_done = (plus_done + pd) & 0xFFFF
                    if pm:
                        r = _cpu_drain_reduce_queue(wt, rq, mode, r)
                tunnel_cool = 8 + ((walker_mode & 3) << 4)
                tunneled_flag = 1
                stagnation = 0
            else:
                rng, d0 = sm64_next(rng)
                rng, d1 = sm64_next(rng)
                moved, fd, tunnel_cool = _cpu_flip_step(wt, rq, mode, walker_mode, r, best_rank, tunnel_cool, d0, d1)
                flips_done = (flips_done + fd) & 0xFFFF
                if moved:
                    r = _cpu_drain_reduce_queue(wt, rq, mode, r)
                elif stagnation + 16 < 65535:
                    stagnation += 16

            ep_step += 1
            total_evals += 1

            if r < prev_rank:
                stagnation = 0
            elif stagnation < 65535:
                stagnation += 1

            if r < best_rank:
                best_rank = r
                stagnation = 0
                should_save = 1 if (is_pinned == 0 and (best_stored_rk == 0 or r < best_stored_rk)) else 0
                slo, shi, pop = wt.compute_digest(r, mode)
                tunnel_cool = 0
                tunneled_flag = 0
                best_pop = pop
                best_step_idx = ep_step
                bsl, bsh = slo, shi
                if r < slot_ever_best:
                    slot_ever_best = r
                w_hits += 1

                should_emit = 0
                if is_pinned == 0 and r < emitted_best_rk:
                    if r < wr_z:
                        should_emit = 1
                    elif r == wr_z:
                        if prev_gb > wr_z or small_arena or (slo & 1023) == 0:
                            should_emit = 1
                    elif r < prev_gb:
                        should_emit = 1

                if should_emit:
                    emitted_best_rk = r
                    if r < emit_best_rk:
                        emit_flag = 1
                        emit_best_rk = r
                        emit_seed_idx = seed_idx
                        emit_step = ep_step
                        emit_epoch = restart_epoch
                        emit_wmode = walker_mode
                        emit_sig_lo, emit_sig_hi = slo, shi
                        emit_rec_flags = (1 if r < wr_z else 0) | (4 if r == wr_z else 0)
                        should_save = 1

                if should_save and is_pinned == 0:
                    best_stored_rk = r
                    wrote_best = 1
                    bus, bvs, bws = wt.store_packed(r)
                    _pack_slot_uvw(arena, widx, True, bus, bvs, bws)
            elif r == best_rank and tunneled_flag != 0:
                tunneled_flag = 0
                if is_pinned == 0 and (best_stored_rk == 0 or r <= best_stored_rk):
                    slo, shi, pop = wt.compute_digest(r, mode)
                    if best_pop == 0 or pop < best_pop or (pop <= best_pop + 48 and slo != bsl):
                        best_pop = pop
                        bsl, bsh = slo, shi
                        best_stored_rk = r
                        wrote_best = 1
                        if emit_flag and emit_best_rk == r:
                            emit_step = ep_step
                            emit_sig_lo, emit_sig_hi = slo, shi
                        bus, bvs, bws = wt.store_packed(r)
                        _pack_slot_uvw(arena, widx, True, bus, bvs, bws)

            if ep_step >= ep_len:
                next_ep = (restart_epoch + 1) & MASK32
                next_ts = sm64_mix(
                    seed_u64
                    ^ sm64_mix(next_ep ^ ((sm << 56) & MASK64))
                    ^ sm64_mix(widx ^ 0x52335A3252455354)
                )
                rng = next_ts
                walker_mode = (next_ts >> 40) & 0xFF
                next_ep_len = 2048 << ((walker_mode >> 6) & 3)
                use_champ = 1 if (rd_c_rk < 255 and (((widx ^ next_ep) & 7) != 0)) else 0

                if use_champ:
                    cus, cvs, cws = _unpack_slot_uvw(arena_in, rd_c_idx, best=True)
                    r = rd_c_rk
                    best_rank = rd_c_rk
                    ep_step = 0
                    stagnation = 0
                    seed_idx = 4
                    best_step_idx = 0
                    ep_len = next_ep_len
                    flips_done = 0
                    plus_done = 0
                    emitted_best_rk = rd_c_rk
                    restart_epoch = next_ep
                    tunnel_cool = 0
                    tunneled_flag = 0
                    if s_it + 1 < steps_this_batch:
                        wt.load_packed(cus, cvs, cws, r)
                else:
                    next_sidx = choose_seed_for_epoch(widx, next_ep, aux_flags)
                    nsd = const_data["seeds_by_sm"][sm][next_sidx]
                    r = int(nsd["seed_rank"])
                    best_rank = r
                    ep_step = 0
                    stagnation = 0
                    seed_idx = next_sidx
                    init_seed_rk = r
                    best_step_idx = 0
                    ep_len = next_ep_len
                    flips_done = 0
                    plus_done = 0
                    emitted_best_rk = r
                    restart_epoch = next_ep
                    tunnel_cool = 0
                    tunneled_flag = 0
                    bsl, bsh = int(nsd["sig_lo"]), int(nsd["sig_hi"])
                    if s_it + 1 < steps_this_batch:
                        wt.load_packed(nsd["U"], nsd["V"], nsd["W"], r)

        if ep_step > 0:
            aus, avs, aws = wt.store_packed(r)
            _pack_slot_uvw(arena, widx, False, aus, avs, aws)

        new_m0 = (
            tidx
            | (mode << 4)
            | ((seed_idx & 7) << 5)
            | ((r & 255) << 8)
            | ((best_rank & 255) << 16)
            | ((best_stored_rk & 255) << 24)
            | ((slot_ever_best & 255) << 32)
            | ((emitted_best_rk & 255) << 40)
            | ((walker_mode & 255) << 48)
            | ((init_seed_rk & 255) << 56)
        ) & MASK64
        new_m1 = (
            (ep_step & 65535)
            | ((ep_len & 65535) << 16)
            | ((stagnation & 65535) << 32)
            | ((best_step_idx & 65535) << 48)
        ) & MASK64
        new_m2 = (
            (restart_epoch & MASK32)
            | ((plus_done & 65535) << 32)
            | ((flips_done & 65535) << 48)
        ) & MASK64
        new_pad0 = (
            (tunnel_cool & 255)
            | ((tunneled_flag & 255) << 8)
            | ((best_pop & 65535) << 16)
        ) & MASK64
        _pack_slot_hdr(arena, widx, rng, bsl, bsh, new_m0, new_m1, new_m2, new_pad0)

        if best_stored_rk > 0 and best_stored_rk <= R3Z_MAX_RANK and wrote_best:
            new_ckey = ((best_stored_rk << 40) | (widx & 0xFFFFFFFFFF)) & MASK64
            if new_ckey < wr_ch[sm * R3Z_BEAM_BUCKETS + my_b]:
                wr_ch[sm * R3Z_BEAM_BUCKETS + my_b] = new_ckey
            if best_stored_rk < wr_best[sm]:
                wr_best[sm] = best_stored_rk

        if emit_flag:
            if emit_best_rk < wr_best[sm]:
                wr_best[sm] = emit_best_rk
            if best_stored_rk == emit_best_rk and 1 <= emit_best_rk <= R3Z_MAX_RANK:
                bus, bvs, bws = _unpack_slot_uvw(arena, widx, best=True)
                _emit_chunks(
                    sp, widx, tidx, mode, emit_best_rk, emit_seed_idx, init_seed_rk,
                    emit_wmode, emit_step, emit_epoch, plus_done, emit_rec_flags,
                    emit_sig_lo, emit_sig_hi, bus, bvs, bws,
                )

        total_hits += w_hits
        sb_rk = int(sp["schoolbook_rank"])
        gain = (sb_rk - slot_ever_best) if sb_rk > slot_ever_best else 0
        wr_flag = 1 if slot_ever_best < wr_z else 0
        w_ma = (wr_flag << 40) | (gain << 16) | (sm << 8) | (255 - slot_ever_best)
        w_mb = (wr_flag << 32) | gain
        if w_ma > metric_a:
            metric_a = w_ma
        if w_mb > metric_b:
            metric_b = w_mb
        xlo ^= (bsl ^ ((r << 48) & MASK64) ^ ((ep_step << 32) & MASK64)) & MASK64
        xhi ^= sm64_mix(rng ^ widx ^ bsh)

    _pack_ghdr(arena, gh_out)
    stats = {
        "evals_completed": total_evals,
        "hits_total": total_hits,
        "records_emitted": len(records),
        "digest_xor_lo": xlo & MASK64,
        "digest_xor_hi": xhi & MASK64,
        "metric_a": metric_a,
        "metric_b": metric_b,
        "error_code": 0,
    }
    return bytes(arena), stats, records


# ---------------------------------------------------------------------------
# Direct Multi-Chunk Witness Reassembly & Exhaustive Verification (< 1 ms!)
# ---------------------------------------------------------------------------

def reassemble_and_verify_batch_records(
    records: Sequence[Dict[str, Any]],
    const_data: Dict[str, Any],
) -> Tuple[List[Dict[str, Any]], List[str]]:
    """Reassemble 7-triple-per-chunk records and exhaustively verify exact Z / F_3 MM tensors!"""
    groups: Dict[Tuple[int, int, int, int, int, int, int], Dict[int, Dict[str, Any]]] = {}
    errors: List[str] = []

    for idx, rec in enumerate(records):
        if int(rec["hunt_id"]) != R3Z_HUNT_ID:
            errors.append(f"rec[{idx}]: bad hunt_id={rec['hunt_id']}")
            continue
        kid = int(rec["kind_id"])
        if kid not in (1, 2):
            errors.append(f"rec[{idx}]: bad kind_id={kid}")
            continue
        pl = rec["payload_u64"]
        if len(pl) != R2_PAYLOAD_U64_COUNT:
            errors.append(f"rec[{idx}]: bad payload len={len(pl)}")
            continue
        p0 = int(pl[0]) & MASK64
        tidx = p0 & 0xFF
        mode = (p0 >> 8) & 0xFF
        rank = (p0 >> 16) & 0xFF
        cidx = (p0 >> 24) & 0xFF
        n_chunks = (p0 >> 32) & 0xFF
        expected_mode = R3Z_MODE_Z if kid == 1 else R3Z_MODE_F3
        if mode != expected_mode:
            errors.append(f"rec[{idx}]: kind_id={kid} mode={mode} mismatch")
            continue
        if not (0 <= tidx < R3Z_NUM_SHAPES) or not (1 <= rank <= R3Z_MAX_RANK):
            errors.append(f"rec[{idx}]: out of range tidx={tidx} rank={rank}")
            continue
        exp_chunks = _ceil_div_7(rank)
        if n_chunks != exp_chunks or cidx >= n_chunks:
            errors.append(f"rec[{idx}]: bad chunk ({cidx}/{n_chunks}) expected {exp_chunks}")
            continue

        gkey = (
            int(rec["batch_seq"]),
            int(rec["work_id"]),
            tidx,
            mode,
            rank,
            int(rec["sig_lo"]) & MASK64,
            int(rec["sig_hi"]) & MASK64,
        )
        g = groups.setdefault(gkey, {})
        if cidx in g:
            errors.append(f"rec[{idx}]: duplicate chunk {cidx} for {gkey}")
            continue
        g[cidx] = rec

    witnesses: List[Dict[str, Any]] = []
    for gkey, ch_map in groups.items():
        batch_seq, work_id, tidx, mode, rank, claim_lo, claim_hi = gkey
        n_chunks = _ceil_div_7(rank)
        if len(ch_map) != n_chunks:
            errors.append(f"wid={work_id} t={tidx} r={rank}: incomplete chunks {len(ch_map)}/{n_chunks}")
            continue

        rec0 = ch_map[0]
        p0 = int(rec0["payload_u64"][0]) & MASK64
        p1 = int(rec0["payload_u64"][1]) & MASK64
        p23 = int(rec0["payload_u64"][23]) & MASK64
        seed_idx = (p0 >> 40) & 0xFF
        claim_wr = (p0 >> 48) & 0xFF
        rec_flags = (p0 >> 56) & 0xFF
        ep_step = p1 & MASK32
        ep_id = (p1 >> 32) & MASK32
        cn = p23 & 0xFF
        cm = (p23 >> 8) & 0xFF
        cp = (p23 >> 16) & 0xFF
        init_seed_rk = (p23 >> 24) & 0xFF
        walker_mode = (p23 >> 40) & 0xFF
        plus_done = (p23 >> 48) & 0xFFFF

        sp = const_data["shapes"][tidx]
        n, m, pp = int(sp["n"]), int(sp["m"]), int(sp["p"])
        wr_z = int(sp["world_record_z"])
        if cn != n or cm != m or cp != pp or claim_wr != wr_z:
            errors.append(f"wid={work_id}: shape/WR mismatch ({cn},{cm},{cp},wr={claim_wr})")
            continue

        triples: List[PackedTriple] = []
        pad_err = False
        for c in range(n_chunks):
            pl = ch_map[c]["payload_u64"]
            t0 = c * R3Z_TRIPLES_PER_CHUNK
            for g in range(R3Z_TRIPLES_PER_CHUNK):
                k = t0 + g
                u60 = int(pl[2 + g * 3 + 0]) & MASK64
                v60 = int(pl[2 + g * 3 + 1]) & MASK64
                w60 = int(pl[2 + g * 3 + 2]) & MASK64
                if k < rank:
                    triples.append((u60, v60, w60))
                elif u60 != 0 or v60 != 0 or w60 != 0:
                    pad_err = True
        if pad_err or len(triples) != rank:
            errors.append(f"wid={work_id}: nonzero padding or triple count mismatch")
            continue

        calc_lo, calc_hi = scheme_signature(triples, mode=mode)
        if calc_lo != claim_lo or calc_hi != claim_hi:
            errors.append(
                f"wid={work_id} t={tidx} r={rank}: digest mismatch calc=({hex(calc_lo)},{hex(calc_hi)}) "
                f"claim=({hex(claim_lo)},{hex(claim_hi)})"
            )
            continue

        mod_p = 0 if mode == R3Z_MODE_Z else 3
        mm_errs = verify_mm_tensor_exact(n, m, pp, triples, mod_p=mod_p)
        if mm_errs != 0:
            errors.append(f"wid={work_id} <{n},{m},{pp}> mode={mode} r={rank}: MM VERIFY FAILED errs={mm_errs}")
            continue

        exact_z_errs = 0 if mode == R3Z_MODE_Z else verify_mm_tensor_exact(n, m, pp, triples, mod_p=0)
        max_abs = 0
        dim_a, dim_b, dim_c = n * m, m * pp, n * pp
        for u60, v60, w60 in triples:
            for vec in (
                b3_to_vec(*unpack_vec60(u60), dim_a),
                b3_to_vec(*unpack_vec60(v60), dim_b),
                b3_to_vec(*unpack_vec60(w60), dim_c),
            ):
                for val in vec:
                    av = -val if val < 0 else val
                    if av > max_abs:
                        max_abs = av

        witnesses.append(
            {
                "tidx": tidx,
                "shape": f"<{n},{m},{pp}>",
                "n": n,
                "m": m,
                "p": pp,
                "mode": mode,
                "mode_name": "Z" if mode == R3Z_MODE_Z else "F3",
                "rank": rank,
                "n_chunks": n_chunks,
                "seed_idx": seed_idx,
                "seed_rank": init_seed_rk,
                "best_seed_rank": int(sp["best_seed_rank"]),
                "schoolbook_rank": int(sp["schoolbook_rank"]),
                "world_record_z": wr_z,
                "best_step_idx": ep_step,
                "ep_id": ep_id,
                "walker_mode": walker_mode,
                "plus_done": plus_done,
                "rec_flags": rec_flags,
                "work_id": work_id,
                "batch_seq": batch_seq,
                "sig_lo": claim_lo,
                "sig_hi": claim_hi,
                "mm_errs": mm_errs,
                "exact_z_errs": exact_z_errs,
                "max_abs_coeff": max_abs,
                "beats_world_record_z": (rank < wr_z and exact_z_errs == 0),
                "beats_world_record_f3": (mode == R3Z_MODE_F3 and rank < wr_z),
                "triples": triples,
            }
        )

    return witnesses, errors


# ---------------------------------------------------------------------------
# Frozen R2_ABI_V1 Struct & `.r2q` Queue File Codec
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
        int(cfg.get("aux_flags", 0)) & MASK64,
        0, 0, 0, 0,
    )


def unpack_batch_stats(raw: bytes, offset: int = 0) -> Dict[str, int]:
    vals = struct.unpack_from("<8Q", raw, offset)
    return {
        "evals_completed": vals[0],
        "hits_total": vals[1],
        "records_emitted": vals[2],
        "digest_xor_lo": vals[3],
        "digest_xor_hi": vals[4],
        "metric_a": vals[5],
        "metric_b": vals[6],
        "error_code": vals[7],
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
    vals = struct.unpack_from("<QQQIIqqQQ24Q", raw, offset)
    return {
        "seed_u64": vals[0],
        "batch_seq": vals[1],
        "work_id": vals[2],
        "hunt_id": vals[3],
        "kind_id": vals[4],
        "score_q16": vals[5],
        "secondary_metric": vals[6],
        "sig_lo": vals[7],
        "sig_hi": vals[8],
        "payload_u64": list(vals[9:33]),
    }


def pack_candidate_record(rec: Dict[str, Any]) -> bytes:
    p = rec["payload_u64"]
    assert len(p) == R2_PAYLOAD_U64_COUNT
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
        *[int(x) & MASK64 for x in p],
    )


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
    last_exc: Optional[BaseException] = None
    for attempt in range(max_retries):
        try:
            return path.read_bytes()
        except (PermissionError, OSError) as exc:
            last_exc = exc
            if attempt + 1 < max_retries:
                _sleep_ms(retry_sleep_ms)
    if last_exc is not None:
        raise last_exc
    return b""


def _safe_replace(src: Path, dst: Path, max_retries: int = 40, retry_sleep_ms: int = 25) -> None:
    last_exc: Optional[BaseException] = None
    for attempt in range(max_retries):
        try:
            os.replace(src, dst)
            return
        except (PermissionError, OSError) as exc:
            last_exc = exc
            if attempt + 1 < max_retries:
                _sleep_ms(retry_sleep_ms)
    if last_exc is not None:
        raise last_exc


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
) -> bytes:
    assert len(hsaco_blake3) == 32
    hdr = struct.pack(
        "<QIIIIQQQQQQ32s2Q8x",
        R2_QUEUE_FILE_MAGIC,
        hunt_id & MASK32,
        slot_id & MASK32,
        stream_idx & MASK32,
        len(records) & MASK32,
        seed_u64 & MASK64,
        batch_seq & MASK64,
        work_offset & MASK64,
        kernel_wall_ns & MASK64,
        dispatch_start_ns & MASK64,
        dispatch_end_ns & MASK64,
        hsaco_blake3,
        0, 0,
    )
    body = bytearray(hdr)
    body.extend(pack_batch_stats(stats))
    for rec in records:
        body.extend(pack_candidate_record(rec))
    digest = V3.blake3_hash(bytes(body))
    body.extend(digest)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    tmp = out_path.parent.joinpath(f"{out_path.name}.tmp.{os.getpid()}")
    tmp.write_bytes(bytes(body))
    _safe_replace(tmp, out_path)
    return digest


def read_and_verify_r2q_file(path: Path) -> Tuple[bool, Dict[str, Any]]:
    raw = _safe_read_bytes(path)
    if len(raw) < 128 + 64 + 32:
        return False, {"error": f"truncated .r2q file: {len(raw)} B"}
    payload = raw[:-32]
    tail_b3 = raw[-32:]
    calc_b3 = V3.blake3_hash(payload)
    if calc_b3 != tail_b3:
        return False, {"error": "BLAKE3-256 mismatch"}

    hdr = struct.unpack_from("<QIIIIQQQQQQ32s2Q8x", payload, 0)
    if hdr[0] != R2_QUEUE_FILE_MAGIC:
        return False, {"error": f"bad file magic {hex(hdr[0])}"}
    rec_cnt = hdr[4]
    expected_len = 128 + 64 + (rec_cnt * 256)
    if len(payload) != expected_len:
        return False, {"error": f"framing length mismatch: expected {expected_len}, got {len(payload)}"}

    stats = unpack_batch_stats(payload, 128)
    if stats["records_emitted"] != rec_cnt:
        return False, {"error": f"stats.records_emitted={stats['records_emitted']} != header={rec_cnt}"}

    recs = [unpack_candidate_record(payload, 192 + i * 256) for i in range(rec_cnt)]
    return True, {
        "file_path": str(path),
        "blake3": calc_b3.hex(),
        "header": {
            "hunt_id": hdr[1],
            "slot_id": hdr[2],
            "stream_idx": hdr[3],
            "record_count": rec_cnt,
            "seed_u64": hdr[5],
            "batch_seq": hdr[6],
            "work_offset": hdr[7],
            "kernel_wall_ns": hdr[8],
            "dispatch_start_ns": hdr[9],
            "dispatch_end_ns": hdr[10],
            "hsaco_blake3": hdr[11].hex(),
        },
        "stats": stats,
        "records": recs,
    }


# ---------------------------------------------------------------------------
# Brief (< 5 s) Single-Slot Live GPU == CPU Bit-Exact Replay + Live Drop Proof
# ---------------------------------------------------------------------------

def _sort_records_key(rec: Dict[str, Any]) -> Tuple[int, int, int, int, int, int]:
    return (
        rec["work_id"],
        rec["kind_id"],
        rec["payload_u64"][0],
        rec["score_q16"],
        rec["sig_lo"],
        rec["sig_hi"],
    )


def run_gpu_smoke_test(
    hsaco_path: Path = DEFAULT_HSACO_PATH,
    const_path: Path = DEFAULT_CONST_BIN,
    smoke_queue_dir: Path = DEFAULT_SMOKE_DIR,
    bench_inner_iters: int = 128,
) -> Dict[str, Any]:
    raw_const = _safe_read_bytes(const_path)
    const_data = parse_r3z_const(raw_const)
    hsaco_bytes = _safe_read_bytes(hsaco_path)
    hsaco_b3 = V3.blake3_hash(hsaco_bytes)

    seed = 0x52333554454E535A
    smoke_walkers = 32  # 32 walkers + 2 header pages = 34 * 4096 = 139,264 B
    smoke_arena_bytes = (smoke_walkers + 2) * R3Z_SLOT_BYTES
    smoke_blocks = 2    # 16 active Wave32 walkers per batch
    smoke_threads = 256
    smoke_iters = 40    # 80 steps/batch -> exercises flip, lookahead, plus/split, GL shear, AND ping-pong beam!
    max_out = 4096

    # 1. Pre-compute CPU bit-exact reference BEFORE acquiring GPU slot!
    t_cpu0 = time.perf_counter_ns()
    cfg_init = {
        "abi_magic": R2_ABI_MAGIC,
        "hunt_id": R3Z_HUNT_ID,
        "slot_id": 1,
        "seed_u64": seed,
        "batch_seq": 0,
        "work_offset": 0,
        "inner_iters": smoke_iters,
        "grid_blocks": smoke_blocks,
        "block_threads": smoke_threads,
        "max_out_records": max_out,
        "arena_bytes": smoke_arena_bytes,
        "const_bytes": len(raw_const),
        "aux_flags": 0,
    }
    cpu_arena0, cpu_init_st = cpu_init_state(const_data, cfg_init)
    # Test stride-2 dual-stream batch_seq = 1, 3, 5 (proving race-free bank_seq[2] flip under --streams 2!)
    cfg_step0 = dict(cfg_init, batch_seq=1, work_offset=0)
    cpu_arena1, cpu_st0, cpu_recs0 = cpu_step_batch(cpu_arena0, const_data, cfg_step0)
    # Batch 3 runs on slots 16..31 (testing ping-pong beam inheritance from batch 1 across stride-2!)
    cfg_step1 = dict(cfg_init, batch_seq=3, work_offset=16 << 5)
    cpu_arena2, cpu_st1, cpu_recs1 = cpu_step_batch(cpu_arena1, const_data, cfg_step1)
    # Batch 5 runs again on slots 0..15 (stagnation triggers GL shear + cyclic + plus/split + pullback!)
    cfg_step2 = dict(cfg_init, batch_seq=5, work_offset=0)
    cpu_arena3, cpu_st2, cpu_recs2 = cpu_step_batch(cpu_arena2, const_data, cfg_step2)
    cpu_wall_ns = time.perf_counter_ns() - t_cpu0

    # 2. Acquire 1 GPU slot briefly (< 5 s total!)
    with GR.GpuSlotLease(
        who="r35-tensor-z",
        what="Round-3.5 Slot-1 r3-tensor-z bit-exact GPU==CPU replay + live reduction smoke",
        evidence=str(smoke_queue_dir),
    ) as lease:
        slot_id = int(lease.slot_idx if lease.slot_idx is not None else 1)
        cfg_init["slot_id"] = slot_id
        cfg_step0["slot_id"] = slot_id
        cfg_step1["slot_id"] = slot_id
        cfg_step2["slot_id"] = slot_id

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
                    runner.dll.hipMemcpyAsync(
                        dst_ptr, ctypes.byref(buf), len(data), GR.HIP_MEMCPY_HOST_TO_DEVICE, runner.stream
                    ),
                    "hipMemcpyAsync H2D",
                )
                runner.sync_stream()

            # Init + 3 batches for 100% bit-exact GPU == CPU parity
            _upload_into(d_cfg, pack_dispatch_config(cfg_init))
            runner.memset_async(d_stats, 0, 64)
            runner.launch("r2_init_state", smoke_blocks * smoke_threads, [d_arena, d_const, d_cfg, d_stats], block_x=smoke_threads)
            gpu_init_st = unpack_batch_stats(runner.download_bytes(d_stats, 64))
            gpu_arena0 = runner.download_bytes(d_arena, smoke_arena_bytes)

            gpu_batch_sts: List[Dict[str, int]] = []
            gpu_batch_recs: List[List[Dict[str, Any]]] = []
            gpu_batch_times: List[Tuple[int, int]] = []
            for c_st in (cfg_step0, cfg_step1, cfg_step2):
                _upload_into(d_cfg, pack_dispatch_config(c_st))
                runner.memset_async(d_stats, 0, 64)
                ts = time.perf_counter_ns()
                runner.launch("r2_step_batch", smoke_blocks * smoke_threads, [d_arena, d_const, d_cfg, d_stats, d_out], block_x=smoke_threads)
                te = time.perf_counter_ns()
                st = unpack_batch_stats(runner.download_bytes(d_stats, 64))
                raw_r = runner.download_bytes(d_out, st["records_emitted"] * 256) if st["records_emitted"] > 0 else b""
                recs = [unpack_candidate_record(raw_r, i * 256) for i in range(st["records_emitted"])]
                gpu_batch_sts.append(st)
                gpu_batch_recs.append(recs)
                gpu_batch_times.append((ts, te))
            gpu_arena3 = runner.download_bytes(d_arena, smoke_arena_bytes)
            runner.free(d_arena)

            # 3. Live Schoolbook From-Scratch Proof (`aux_flags = 0x10`, persistent 16,384 walkers, <= 1.5s)!
            sb_blocks = 2048  # 16,384 concurrent walkers
            sb_arena_bytes = (sb_blocks * 8 + 2) * R3Z_SLOT_BYTES
            d_sb = runner.alloc(sb_arena_bytes)
            cfg_sb = {
                "abi_magic": R2_ABI_MAGIC,
                "hunt_id": R3Z_HUNT_ID,
                "slot_id": slot_id,
                "seed_u64": seed ^ 0x10,
                "batch_seq": 0,
                "work_offset": 0,
                "inner_iters": 300,
                "grid_blocks": sb_blocks,
                "block_threads": 256,
                "max_out_records": max_out,
                "arena_bytes": sb_arena_bytes,
                "const_bytes": len(raw_const),
                "aux_flags": 0x10,  # Schoolbook-only across all 6 shapes!
            }
            _upload_into(d_cfg, pack_dispatch_config(cfg_sb))
            runner.memset_async(d_stats, 0, 64)
            runner.launch("r2_init_state", sb_blocks * 256, [d_sb, d_const, d_cfg, d_stats], block_x=256)
            sb_recs_all: List[Dict[str, Any]] = []
            sb_t0 = time.perf_counter_ns()
            for bseq in range(24):
                cfg_sb_step = dict(cfg_sb, batch_seq=bseq, work_offset=0)
                _upload_into(d_cfg, pack_dispatch_config(cfg_sb_step))
                runner.memset_async(d_stats, 0, 64)
                runner.launch("r2_step_batch", sb_blocks * 256, [d_sb, d_const, d_cfg, d_stats, d_out], block_x=256)
                st_b = unpack_batch_stats(runner.download_bytes(d_stats, 64))
                if st_b["records_emitted"] > 0:
                    rr = runner.download_bytes(d_out, st_b["records_emitted"] * 256)
                    sb_recs_all.extend(unpack_candidate_record(rr, i * 256) for i in range(st_b["records_emitted"]))
            sb_wall_ns = time.perf_counter_ns() - sb_t0

            # 3b. Live Block-Strassen Seed Drop Proof (`<3,4,4> 40 -> <= 39`, persistent 16,384 walkers, <= 2.0s)!
            cfg_bs_drop = dict(cfg_sb, seed_u64=0xFEDCBA9876543210 ^ 3, aux_flags=3)
            _upload_into(d_cfg, pack_dispatch_config(cfg_bs_drop))
            runner.memset_async(d_stats, 0, 64)
            runner.launch("r2_init_state", sb_blocks * 256, [d_sb, d_const, d_cfg, d_stats], block_x=256)
            bs_drop_recs: List[Dict[str, Any]] = []
            bs_t0 = time.perf_counter_ns()
            for bseq in range(36):
                cfg_s = dict(cfg_bs_drop, batch_seq=bseq, work_offset=0)
                _upload_into(d_cfg, pack_dispatch_config(cfg_s))
                runner.memset_async(d_stats, 0, 64)
                runner.launch("r2_step_batch", sb_blocks * 256, [d_sb, d_const, d_cfg, d_stats, d_out], block_x=256)
                st_b = unpack_batch_stats(runner.download_bytes(d_stats, 64))
                if st_b["records_emitted"] > 0:
                    rr = runner.download_bytes(d_out, st_b["records_emitted"] * 256)
                    bs_drop_recs.extend(unpack_candidate_record(rr, i * 256) for i in range(st_b["records_emitted"]))
            bs_drop_wall_ns = time.perf_counter_ns() - bs_t0
            runner.free(d_sb)

            # 4. Live 1.5 GiB (1536 MiB) Default-Mode Throughput Probe (2 batches <= 0.4s)!
            big_arena_bytes = 1_610_612_736  # 1,536 MiB exact (393,214 persistent walkers)
            big_blocks = 2048  # 16,384 active Wave32 collaborative walkers
            d_big = runner.alloc(big_arena_bytes)
            cfg_big = {
                "abi_magic": R2_ABI_MAGIC,
                "hunt_id": R3Z_HUNT_ID,
                "slot_id": slot_id,
                "seed_u64": seed ^ 0xBEEF,
                "batch_seq": 0,
                "work_offset": 0,
                "inner_iters": bench_inner_iters,
                "grid_blocks": big_blocks,
                "block_threads": 256,
                "max_out_records": max_out,
                "arena_bytes": big_arena_bytes,
                "const_bytes": len(raw_const),
                "aux_flags": 0,
            }
            _upload_into(d_cfg, pack_dispatch_config(cfg_big))
            runner.memset_async(d_stats, 0, 64)
            t_ib0 = time.perf_counter_ns()
            runner.launch("r2_init_state", big_blocks * 256, [d_big, d_const, d_cfg, d_stats], block_x=256)
            init_big_ns = time.perf_counter_ns() - t_ib0
            big_init_st = unpack_batch_stats(runner.download_bytes(d_stats, 64))

            big_recs_all: List[Dict[str, Any]] = []
            big_step_ns = 0
            big_step_st: Dict[str, int] = {}
            for bseq in range(2):
                cfg_bs = dict(cfg_big, batch_seq=bseq, work_offset=(bseq * big_blocks * 256))
                _upload_into(d_cfg, pack_dispatch_config(cfg_bs))
                runner.memset_async(d_stats, 0, 64)
                t_sb0 = time.perf_counter_ns()
                runner.launch("r2_step_batch", big_blocks * 256, [d_big, d_const, d_cfg, d_stats, d_out], block_x=256)
                dt_ns = time.perf_counter_ns() - t_sb0
                st_b = unpack_batch_stats(runner.download_bytes(d_stats, 64))
                if bseq == 0:
                    big_step_ns = dt_ns
                    big_step_st = st_b
                if st_b["records_emitted"] > 0:
                    rr = runner.download_bytes(d_out, st_b["records_emitted"] * 256)
                    big_recs_all.extend(unpack_candidate_record(rr, i * 256) for i in range(st_b["records_emitted"]))
            peak_vram_bytes = runner.vram_pool.peak_bytes

            lease.set_outcome("completed", f"r35_tensor_z_replay_ok big_step_ms={big_step_ns // 1_000_000}")
        finally:
            runner.close()

    gpu_st0, gpu_st1, gpu_st2 = gpu_batch_sts
    gpu_recs0, gpu_recs1, gpu_recs2 = gpu_batch_recs

    # 5. Verify 100% bit-exact GPU == CPU equality!
    init_stats_match = (gpu_init_st == cpu_init_st)
    arena0_match = (gpu_arena0 == cpu_arena0)
    st0_match = (gpu_st0 == cpu_st0)
    st1_match = (gpu_st1 == cpu_st1)
    st2_match = (gpu_st2 == cpu_st2)
    arena3_match = (gpu_arena3 == cpu_arena3)
    recs0_match = (sorted(gpu_recs0, key=_sort_records_key) == sorted(cpu_recs0, key=_sort_records_key))
    recs1_match = (sorted(gpu_recs1, key=_sort_records_key) == sorted(cpu_recs1, key=_sort_records_key))
    recs2_match = (sorted(gpu_recs2, key=_sort_records_key) == sorted(cpu_recs2, key=_sort_records_key))

    # Reassemble & exhaustively verify ALL emitted witnesses from replay, schoolbook, block-drop, and 1.75 GiB!
    wits_rep, errs_rep = reassemble_and_verify_batch_records(gpu_recs0 + gpu_recs1 + gpu_recs2, const_data)
    wits_sb, errs_sb = reassemble_and_verify_batch_records(sb_recs_all, const_data)
    wits_bsd, errs_bsd = reassemble_and_verify_batch_records(bs_drop_recs, const_data)
    wits_big, errs_big = reassemble_and_verify_batch_records(big_recs_all, const_data)
    all_wits_ok = (len(errs_rep) == 0 and len(errs_sb) == 0 and len(errs_bsd) == 0 and len(errs_big) == 0)

    def _summarize_best(wits: Sequence[Dict[str, Any]]) -> Dict[str, Dict[str, Any]]:
        best: Dict[str, Dict[str, Any]] = {}
        for w in wits:
            k = f"t{w['tidx']}_{w['shape']}_{w['mode_name']}"
            if k not in best or w["rank"] < best[k]["rank"]:
                best[k] = {
                    "rank": w["rank"],
                    "seed_rank": w["best_seed_rank"],
                    "schoolbook": w["schoolbook_rank"],
                    "wr_z": w["world_record_z"],
                    "max_abs": w["max_abs_coeff"],
                    "mm_errs": w["mm_errs"],
                    "exact_z_errs": w["exact_z_errs"],
                }
        return best

    # Write smoke `.r2q` files for `cert_r3_z.py --once`
    smoke_queue_dir.mkdir(parents=True, exist_ok=True)
    for old_f in smoke_queue_dir.glob("*.r2q"):
        old_f.unlink()
    for b_i, (st_b, recs_b, (ts, te)) in enumerate(zip(gpu_batch_sts, gpu_batch_recs, gpu_batch_times)):
        write_r2q_file(
            smoke_queue_dir.joinpath(f"batch_{b_i:08d}_s0.r2q"),
            hunt_id=R3Z_HUNT_ID, slot_id=slot_id, stream_idx=0, seed_u64=seed,
            batch_seq=b_i, work_offset=(16 << 5 if b_i == 1 else 0),
            kernel_wall_ns=te - ts, dispatch_start_ns=ts, dispatch_end_ns=te,
            hsaco_blake3=hsaco_b3, stats=st_b, records=recs_b,
        )

    evals_per_sec = (big_step_st.get("evals_completed", 0) * 1_000_000_000) // max(1, big_step_ns)
    rec_inner_iters = max(8, (bench_inner_iters * 350_000_000) // max(1, big_step_ns))

    replay_ok = (
        init_stats_match
        and arena0_match
        and st0_match
        and st1_match
        and st2_match
        and arena3_match
        and recs0_match
        and recs1_match
        and recs2_match
        and all_wits_ok
        and gpu_st0["error_code"] == 0
        and gpu_st1["error_code"] == 0
        and gpu_st2["error_code"] == 0
        and big_init_st["error_code"] == 0
        and big_step_st.get("error_code", 1) == 0
    )

    return {
        "replay_ok": replay_ok,
        "checks": {
            "init_stats_match": init_stats_match,
            "arena0_match": arena0_match,
            "batch0_stats_match": st0_match,
            "batch1_stats_match": st1_match,
            "batch2_stats_match": st2_match,
            "arena3_match": arena3_match,
            "batch0_records_match": recs0_match,
            "batch1_records_match": recs1_match,
            "batch2_records_match": recs2_match,
            "all_witnesses_verified": all_wits_ok,
            "errs_rep": errs_rep[:8],
            "errs_sb": errs_sb[:8],
            "errs_bsd": errs_bsd[:8],
            "errs_big": errs_big[:8],
        },
        "hsaco_blake3": hsaco_b3.hex(),
        "const_blake3": const_data["blake3"],
        "smoke_replay": {
            "walkers": smoke_walkers,
            "inner_iters": smoke_iters,
            "cpu_wall_ns": cpu_wall_ns,
            "batch0_stats": gpu_st0,
            "batch1_stats": gpu_st1,
            "batch2_stats": gpu_st2,
            "witnesses_verified": len(wits_rep),
        },
        "schoolbook_from_scratch_proof": {
            "wall_ns": sb_wall_ns,
            "witnesses_verified": len(wits_sb),
            "best_by_shape_mode": _summarize_best(wits_sb),
        },
        "block_strassen_drop_proof": {
            "wall_ns": bs_drop_wall_ns,
            "witnesses_verified": len(wits_bsd),
            "best_by_shape_mode": _summarize_best(wits_bsd),
        },
        "benchmark_1p75gib": {
            "arena_bytes": big_arena_bytes,
            "persistent_walkers_per_stream": (big_arena_bytes >> 12) - 2,
            "grid_blocks": big_blocks,
            "block_threads": 256,
            "inner_iters": bench_inner_iters,
            "init_wall_ns": init_big_ns,
            "step0_wall_ns": big_step_ns,
            "step0_evals_completed": big_step_st.get("evals_completed", 0),
            "step0_hits_total": big_step_st.get("hits_total", 0),
            "step0_records_emitted": big_step_st.get("records_emitted", 0),
            "flip_steps_per_sec": evals_per_sec,
            "recommended_inner_iters_350ms": rec_inner_iters,
            "peak_vram_bytes": peak_vram_bytes,
            "best_3batch_by_shape_mode": _summarize_best(wits_big),
        },
    }


def run_cpu_self_test(const_path: Path = DEFAULT_CONST_BIN) -> Dict[str, Any]:
    """Pure CPU-only bit-exact self-test for Round-4 `r3-tensor-z` (ZERO GPU launches!).

    Verifies:
      1. `arena_mb = 1536` (`1,610,612,736 B`) walker capacity (`393,214` walkers/stream)
      2. v3 mode-isolated const buffer (`98,752 B`, 48 seeds): `MODE_Z` zero F_3 leakage,
         `MODE_F3` strict `{-1,0,+1}` unit seeds (including BOTH `r35z_t2_f3_r39` & `r35z_t2_z_r39_mod3`)
      3. Direct exactness of `_cpu_gl_shear` (both elementary shears AND 0-overflow `SL` signed swaps)
         across ALL 3 axes `sh_ax in {0, 1, 2}` on `<3,4,4>` Z r39 (`max|c|=2`) and F_3 r39 (`0` errs!)
      4. Multi-batch deterministic CPU replay (`cpu_init_state` + 6 stride-2 dual-stream batches
         covering all 12 `(shape, mode)` slots, `+2/+3` tunneling chains up to `best_rank + 4`,
         signed swaps/shears, ping-pong beam inheritance, & multi-chunk witness reassembly)
      5. Schoolbook calibration (`aux_flags = 0x10`) live CPU rank drops on `<3,3,3>` & `<3,3,4>`
      6. Exhaustive basis verification of EVERY walker's live `(U, V, W)` and `best_(U, V, W)`!
    """
    t0 = time.perf_counter_ns()
    raw_const = _safe_read_bytes(const_path)
    const_data = parse_r3z_const(raw_const)
    assert const_data["version"] == 3 and const_data["total_bytes"] == 98752

    # 1. Verify arena_mb = 1536 exact arithmetic
    arena_1536_bytes = 1536 * 1024 * 1024
    assert arena_1536_bytes == 1_610_612_736
    walkers_1536 = (arena_1536_bytes >> 12) - 2
    assert walkers_1536 == 393_214

    # 2. Verify all 48 mode-isolated seeds & zero cross-mode leakage
    for tidx in range(R3Z_NUM_SHAPES):
        sp = const_data["shapes"][tidx]
        n, m, p = int(sp["n"]), int(sp["m"]), int(sp["p"])
        for mode in (R3Z_MODE_Z, R3Z_MODE_F3):
            sm = (tidx << 1) | mode
            for sidx in range(R3Z_SEEDS_PER_SHAPE):
                sd = const_data["seeds_by_sm"][sm][sidx]
                mod_p = 0 if mode == R3Z_MODE_Z else 3
                assert verify_mm_tensor_exact(n, m, p, sd["triples"], mod_p=mod_p) == 0
                slo, shi = scheme_signature(sd["triples"], mode=mode)
                assert slo == sd["sig_lo"] and shi == sd["sig_hi"]

    # 3. Exhaustively test _cpu_gl_shear (shears + SL signed swaps) across ALL 3 axes on <3,4,4> Z r39 & F_3 r39!
    shear_swap_checks = 0
    for mode in (R3Z_MODE_Z, R3Z_MODE_F3):
        sm = (2 << 1) | mode
        sd = const_data["seeds_by_sm"][sm][0]
        rk = int(sd["seed_rank"])
        assert rk == 39
        wt = TensorWork3()
        wt.load_packed(sd["U"], sd["V"], sd["W"], rk)
        for sh_ax in range(3):
            for want_swap in (0, 1):
                for s_neg in (0, 1):
                    d0 = (sh_ax << 40) | (1 << 48) | (1 << 52) | (s_neg << 56) | (want_swap << 57)
                    _cpu_gl_shear(wt, mode, rk, 3, 4, 4, d0)
                    us, vs, ws = wt.store_packed(rk)
                    trs = [(us[k], vs[k], ws[k]) for k in range(rk)]
                    mod_p = 0 if mode == R3Z_MODE_Z else 3
                    assert verify_mm_tensor_exact(3, 4, 4, trs, mod_p=mod_p) == 0
                    shear_swap_checks += 1

    # 4. Multi-batch deterministic CPU replay across 48 persistent walkers & stride-2 dual-stream batches
    n_walkers = 48
    arena_bytes = (n_walkers + 2) * R3Z_SLOT_BYTES
    seed_u64 = 0x5234545A5F53454C
    cfg_base = {
        "abi_magic": R2_ABI_MAGIC,
        "hunt_id": R3Z_HUNT_ID,
        "slot_id": 1,
        "seed_u64": seed_u64,
        "batch_seq": 0,
        "work_offset": 0,
        "inner_iters": 40,  # 80 steps/batch -> exercises flip, lookahead, +2/+3 tunneling, SL swap/shear, beam!
        "grid_blocks": 3,   # 24 active walkers per batch
        "block_threads": 256,
        "max_out_records": 4096,
        "arena_bytes": arena_bytes,
        "const_bytes": len(raw_const),
        "aux_flags": 0,
    }
    arena, init_st = cpu_init_state(const_data, cfg_base)
    assert init_st["error_code"] == 0 and init_st["evals_completed"] == n_walkers

    all_recs: List[Dict[str, Any]] = []
    total_evals = 0
    for b_idx in range(6):
        bseq = 1 + (b_idx * 2)  # Stride-2 dual-stream bank_seq[2] flip test
        woff = 0 if (b_idx % 2 == 0) else (24 << 5)
        cfg_step = dict(cfg_base, batch_seq=bseq, work_offset=woff)
        arena, st_b, recs_b = cpu_step_batch(arena, const_data, cfg_step)
        assert st_b["error_code"] == 0
        total_evals += st_b["evals_completed"]
        all_recs.extend(recs_b)

    wits, errs = reassemble_and_verify_batch_records(all_recs, const_data)
    assert len(errs) == 0, f"Witness verify errors: {errs[:4]}"
    assert len(wits) >= 12, f"Expected all 12 (shape, mode) baselines emitted, got {len(wits)}"
    sm_seen = {(w["tidx"], w["mode"]) for w in wits}
    assert len(sm_seen) == 12, f"Missing (shape, mode) baselines: {sm_seen}"

    # Exhaustively verify EVERY walker's live (U,V,W) & best_(U,V,W) in the final arena!
    live_verified = 0
    max_rank_seen_above_seed = 0
    for w in range(n_walkers):
        _rng, _bsl, _bsh, m0, m1, _m2, _p0 = _unpack_slot_hdr(arena, w)
        tidx = m0 & 15
        mode = (m0 >> 4) & 1
        rk = (m0 >> 8) & 255
        best_rk = (m0 >> 16) & 255
        stored_rk = (m0 >> 24) & 255
        ep_step = m1 & 65535
        sp = const_data["shapes"][tidx]
        n, m, p = int(sp["n"]), int(sp["m"]), int(sp["p"])
        mod_p = 0 if mode == R3Z_MODE_Z else 3
        if rk > best_rk:
            max_rank_seen_above_seed = max(max_rank_seen_above_seed, rk - best_rk)
        if ep_step > 0:
            us, vs, ws = _unpack_slot_uvw(arena, w, best=False)
            trs = [(us[k], vs[k], ws[k]) for k in range(rk)]
            assert verify_mm_tensor_exact(n, m, p, trs, mod_p=mod_p) == 0
            live_verified += 1
        if stored_rk > 0:
            bus, bvs, bws = _unpack_slot_uvw(arena, w, best=True)
            btrs = [(bus[k], bvs[k], bws[k]) for k in range(stored_rk)]
            assert verify_mm_tensor_exact(n, m, p, btrs, mod_p=mod_p) == 0

    # 5. Schoolbook calibration test (`aux_flags = 0x11`: focus `<3,3,3>` + universal `seed_idx = 3`)
    sb_walkers = 16
    sb_arena_bytes = (sb_walkers + 2) * R3Z_SLOT_BYTES
    cfg_sb = dict(
        cfg_base,
        seed_u64=seed_u64 ^ 0x10,
        inner_iters=80,
        grid_blocks=2,
        arena_bytes=sb_arena_bytes,
        aux_flags=0x11,  # focus=1 (<3,3,3>) + schoolbook-only (0x10)
    )
    sb_arena, sb_ist = cpu_init_state(const_data, cfg_sb)
    assert sb_ist["error_code"] == 0
    for w in range(sb_walkers):
        m0_sb = _unpack_slot_hdr(sb_arena, w)[3]
        assert ((m0_sb >> 5) & 7) == 3 and ((m0_sb >> 8) & 255) == 27
    sb_recs: List[Dict[str, Any]] = []
    for bseq in range(1, 5):
        sb_arena, sb_st, recs_s = cpu_step_batch(sb_arena, const_data, dict(cfg_sb, batch_seq=bseq))
        assert sb_st["error_code"] == 0
        sb_recs.extend(recs_s)
    sb_wits, sb_errs = reassemble_and_verify_batch_records(sb_recs, const_data)
    assert len(sb_errs) == 0
    sb_flips_total = 0
    sb_plus_total = 0
    sb_max_r = 27
    for w in range(sb_walkers):
        _r, _bl, _bh, m0_s, m1_s, m2_s, _p0 = _unpack_slot_hdr(sb_arena, w)
        rk_s = (m0_s >> 8) & 255
        md_s = (m0_s >> 4) & 1
        sb_max_r = max(sb_max_r, rk_s)
        sb_flips_total += (m2_s >> 48) & 65535
        sb_plus_total += (m2_s >> 32) & 65535
        if (m1_s & 65535) > 0:
            us_s, vs_s, ws_s = _unpack_slot_uvw(sb_arena, w, best=False)
            assert verify_mm_tensor_exact(3, 3, 3, [(us_s[k], vs_s[k], ws_s[k]) for k in range(rk_s)], mod_p=(0 if md_s == 0 else 3)) == 0
    assert sb_flips_total > 0 and sb_plus_total > 0 and sb_max_r >= 29

    # 6. Direct +3 chained `plus`/split tunneling test on <3,4,4> Z r39 (max_slack = 4 -> r39 -> r42!)
    sd_z39 = const_data["seeds_by_sm"][(2 << 1) | R3Z_MODE_Z][0]
    wt_t3 = TensorWork3()
    wt_t3.load_packed(sd_z39["U"], sd_z39["V"], sd_z39["W"], 39)
    r_t3 = 39
    slack_t3 = 39 + 4  # best_rank + 4 = 43 <= 54
    rng_t3 = 0x123456789ABCDEF1
    jumps_done = 0
    for _jp in range(3):
        rq_t3 = [0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF]
        rng_t3, d0_t3 = sm64_next(rng_t3)
        rng_t3, d1_t3 = sm64_next(rng_t3)
        pm_t3, r_t3, pd_t3 = _cpu_plus_or_split_step(wt_t3, rq_t3, R3Z_MODE_Z, 0x22, r_t3, slack_t3, d0_t3, d1_t3)
        jumps_done += pd_t3
        if pm_t3:
            r_t3 = _cpu_drain_reduce_queue(wt_t3, rq_t3, R3Z_MODE_Z, r_t3)
    assert jumps_done == 3, f"Expected 3 chained plus/split jumps on Z r39, got {jumps_done}"
    us_t3, vs_t3, ws_t3 = wt_t3.store_packed(r_t3)
    assert verify_mm_tensor_exact(3, 4, 4, [(us_t3[k], vs_t3[k], ws_t3[k]) for k in range(r_t3)], mod_p=0) == 0

    # 7. Direct flip-to-reduce recovery test: perturb Laderman-23 by +1 KM-plus -> 24, then recover <= 23 via CPU flips!
    sd_lad = const_data["seeds_by_sm"][(0 << 1) | R3Z_MODE_Z][0]
    wt_rec = TensorWork3()
    wt_rec.load_packed(sd_lad["U"], sd_lad["V"], sd_lad["W"], 23)
    rq_rec = [0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF]
    pm_rec, r_rec, _ = _cpu_plus_or_split_step(wt_rec, rq_rec, R3Z_MODE_Z, 0, 23, 27, 0x0300000000000001, 0)
    assert pm_rec == 1 and r_rec == 24
    rng_rec = 0xCAFEBABE12345678
    min_rec = r_rec
    for _st in range(120):
        rq_rec = [0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF]
        rng_rec, d0_r = sm64_next(rng_rec)
        rng_rec, d1_r = sm64_next(rng_rec)
        mv_r, _fd, _nc = _cpu_flip_step(wt_rec, rq_rec, R3Z_MODE_Z, 0, r_rec, 23, 0, d0_r, d1_r)
        if mv_r:
            r_rec = _cpu_drain_reduce_queue(wt_rec, rq_rec, R3Z_MODE_Z, r_rec)
            if r_rec < min_rec:
                min_rec = r_rec
                break
    assert min_rec <= 23, f"Expected flip-to-reduce recovery 24 -> <=23, got {min_rec}"
    us_rc, vs_rc, ws_rc = wt_rec.store_packed(r_rec)
    assert verify_mm_tensor_exact(3, 3, 3, [(us_rc[k], vs_rc[k], ws_rc[k]) for k in range(r_rec)], mod_p=0) == 0

    return {
        "self_test": "PASS",
        "cpu_only": True,
        "tests_passed": 7,
        "const_version": const_data["version"],
        "const_bytes": const_data["total_bytes"],
        "const_blake3": const_data["blake3"],
        "arena_1536_mib_bytes": arena_1536_bytes,
        "arena_1536_mib_walkers_per_stream": walkers_1536,
        "all_48_mode_isolated_seeds_verified": True,
        "shear_and_sl_swap_checks_passed": shear_swap_checks,
        "plus3_chain_jumps_verified_z_r39": jumps_done,
        "plus3_chain_post_rank_z_r39": r_t3,
        "flip_to_reduce_recovery_rank": min_rec,
        "multi_batch_evals": total_evals,
        "witnesses_reassembled_and_verified": len(wits),
        "shape_mode_baselines_covered": len(sm_seen),
        "live_walkers_exhaustively_verified": live_verified,
        "max_tunnel_slack_observed": max_rank_seen_above_seed,
        "schoolbook_3x3x3_flips": sb_flips_total,
        "schoolbook_3x3x3_plus": sb_plus_total,
        "schoolbook_3x3x3_max_tunnel_rank": sb_max_r,
        "wall_ns": time.perf_counter_ns() - t0,
    }


def main(argv: Sequence[str]) -> int:
    ap = argparse.ArgumentParser(description="Round-4 Slot-1 r3-tensor-z bit-exact CPU replay & self-test")
    ap.add_argument("--self-test", action="store_true", help="Run pure CPU-only bit-exact self-test (NO GPU!)")
    ap.add_argument("--smoke-test", action="store_true", help="Run brief GPU==CPU replay & live reduction smoke")
    ap.add_argument("--bench-iters", type=int, default=128, help="inner_iters for 1.5 GiB throughput probe")
    ap.add_argument("--const-file", type=str, default=str(DEFAULT_CONST_BIN))
    ap.add_argument("--out-json", type=str, default="", help="Optional path to save JSON output")
    args = ap.parse_args(list(argv))

    if args.self_test:
        res = run_cpu_self_test(const_path=Path(args.const_file))
        if args.out_json:
            p = Path(args.out_json)
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")
        print(json.dumps(res, indent=2))
        return 0 if res.get("self_test") == "PASS" else 1

    if args.smoke_test:
        res = run_gpu_smoke_test(const_path=Path(args.const_file), bench_inner_iters=args.bench_iters)
        if args.out_json:
            p = Path(args.out_json)
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")
        print(json.dumps(res, indent=2))
        return 0 if res["replay_ok"] else 1

    print("Usage: python -B replay_r3_z.py --self-test | --smoke-test [--bench-iters 128]")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
