"""100% Bit-Exact Pure-Integer CPU Replay & GPU==CPU Smoke Harness for Round-2 Hunt C.

Mirrors `hunts_r2/hunt_c_alien/r2_hunt_c_alien.hip` bit-for-bit:
  * Exact `r2_init_state` and `r2_step_batch` across all 4 expanded alien families
    (`kind_id = 1..4`: `n = 8..16` non-assoc/ternary algebras, `S_16` reversible circuits & YBE,
    3D/4D piecewise-dyadic XOR maps, 64-cell Radius-2/4-state/reversible CAs).
  * Exact `int64` `16 x 16 x 16` matrix products matching gfx1100 `v_wmma_i32_16x16x16_iu8_w32`.
  * Exact deterministic on-device pure-integer signed perceptron / margin weight updates.
  * Exact single-candidate `eval_candidate_exact(kind_id, payload_u64, loaded_const)` used by
    async CPU certifier `cert_hunt_c.py`.

Strictly ZERO floats (`verify_v3.scan_python_file == 0`).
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
from typing import Any, Dict, List, NamedTuple, Optional, Sequence, Tuple

import numpy as np

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import gpu_runtime as GR  # noqa: E402
from hunts_r2.hunt_c_alien import hunt_c_common as HC  # noqa: E402

GFLAG_VALID: int = 1 << 0
GFLAG_CLASSICAL: int = 1 << 1
GFLAG_NOVEL: int = 1 << 2
EMIT_SCORE_MIN_Q16: int = 32768
MASK32: int = HC.MASK32
MASK64: int = HC.MASK64


# ---------------------------------------------------------------------------
# Nibble & Pure-Integer Helpers (Bit-Exact Mirror of r2_hunt_c_alien.hip)
# ---------------------------------------------------------------------------

def get_nib(w: int, idx: int) -> int:
    return (w >> (idx << 2)) & 15


def set_nib(w: int, idx: int, val: int) -> int:
    sh = idx << 2
    return ((w & ~(15 << sh)) | ((val & 15) << sh)) & MASK64


def swap_nibs(w: int, i: int, j: int) -> int:
    vi = get_nib(w, i)
    vj = get_nib(w, j)
    w = set_nib(w, i, vj)
    w = set_nib(w, j, vi)
    return w


def calc_active_demes(arena_bytes: int) -> int:
    q = arena_bytes // HC.DEME_STRIDE_BYTES
    return HC.NUM_DEMES_MAX if q > HC.NUM_DEMES_MAX else q


def calc_deme_quota(max_out: int, active_demes: int) -> int:
    q = 0
    for k in range(1, 9):
        if k * active_demes <= max_out:
            q = k
    return q


def _feat_pack(vals: Sequence[int]) -> List[int]:
    return [HC.clamp_i8(v) for v in vals]


class EvalResult(NamedTuple):
    payload_u64: List[int]
    sig_lo: int
    sig_hi: int
    score_q16: int
    secondary_metric: int
    flags: int
    feat: List[int]


# ---------------------------------------------------------------------------
# Family 1 (`kind_id = 1`): `n = 8..16` Non-Associative & Ternary Algebras
# ---------------------------------------------------------------------------

def eval_kind1_alg(payload_in: Sequence[int], const_c: HC.LoadedConstC) -> EvalResult:
    p = [int(v) & MASK64 for v in payload_in]
    meta = p[0]
    subtype = meta & 3
    n = 8 if subtype == 0 else 16
    mask_n = n - 1
    full_mask = (1 << n) - 1
    rows = p[1:17]
    u_word = p[17]
    v_word = p[18]

    tbl = [[(rows[a] >> (b << 2)) & mask_n for b in range(n)] for a in range(n)]
    u_tab = [(u_word >> (i << 2)) & mask_n for i in range(n)]
    v_tab = [(v_word >> (i << 2)) & 15 for i in range(16)]

    idemp_cnt = 0
    left_bij = 0
    right_bij = 0
    comm_cnt = 0
    flex_cnt = 0
    jordan_cnt = 0
    proj_l = 0
    proj_r = 0
    img_mask = 0
    u_aut_cnt = 0

    for x in range(n):
        tx = tbl[x]
        xx = tx[x]
        if xx == x:
            idemp_cnt += 1
        rmask = 0
        cmask = 0
        ux = u_tab[x]
        tux = tbl[ux]
        for y in range(n):
            ty = tbl[y]
            xy = tx[y]
            yx = ty[x]
            rmask |= 1 << xy
            cmask |= 1 << yx
            img_mask |= 1 << xy
            if xy == yx:
                comm_cnt += 1
            if xy == x:
                proj_l += 1
            if xy == y:
                proj_r += 1
            if tbl[xy][x] == tx[yx]:
                flex_cnt += 1
            if tbl[xy][xx] == tx[ty[xx]]:
                jordan_cnt += 1
            if u_tab[xy] == tux[u_tab[y]]:
                u_aut_cnt += 1
        if rmask == full_mask:
            left_bij += 1
        if cmask == full_mask:
            right_bij += 1

    n2 = 64 if n == 8 else 256
    img_card = HC.popcount32(img_mask)
    is_trivial = (img_card < 3) or (proj_l == n2) or (proj_r == n2)

    assoc_ok = 0
    lsd_ok = 0
    rsd_ok = 0
    bol_ok = 0
    malcev_ok = 0
    tern_sd_ok = 0

    if subtype < 2:
        if n == 8:
            for x in range(8):
                tx = tbl[x]
                for y in range(8):
                    ty = tbl[y]
                    xy = tx[y]
                    txy = tbl[xy]
                    txyx = tbl[txy[x]]
                    for z in range(8):
                        yz = ty[z]
                        xz = tx[z]
                        xyz_l = txy[z]
                        xyz_r = tx[yz]
                        if xyz_l == xyz_r:
                            assoc_ok += 1
                        if xyz_r == txy[xz]:
                            lsd_ok += 1
                        if xyz_l == tbl[xz][yz]:
                            rsd_ok += 1
                        if tx[ty[xz]] == txyx[z]:
                            bol_ok += 1
        else:
            for x in range(16):
                tx = tbl[x]
                for y in range(16):
                    ty = tbl[y]
                    xy = tx[y]
                    txy = tbl[xy]
                    txyx = tbl[txy[x]]
                    for z in ((x ^ y) & 15, (x + y + 3) & 15):
                        yz = ty[z]
                        xz = tx[z]
                        xyz_l = txy[z]
                        xyz_r = tx[yz]
                        if xyz_l == xyz_r:
                            assoc_ok += 1
                        if xyz_r == txy[xz]:
                            lsd_ok += 1
                        if xyz_l == tbl[xz][yz]:
                            rsd_ok += 1
                        if tx[ty[xz]] == txyx[z]:
                            bol_ok += 1
    else:
        u16 = [(u_word >> (i << 2)) & 15 for i in range(16)]
        for x in range(16):
            tx = tbl[x]
            ux = u16[x]
            vx = v_tab[x]
            tx_ux = tbl[tx[ux]]
            for y in range(16):
                ty = tbl[y]
                uy = u16[y]
                vy = v_tab[y]
                tx_uy = tbl[tx[uy]]
                t_xyy = tx_uy[vy]
                t_xxy = tx_ux[vy]
                t_yxx = tbl[ty[ux]][vx]
                if t_xyy == x:
                    malcev_ok += 1
                if t_xxy == y:
                    malcev_ok += 1
                if t_xxy == x and t_yxx == x:
                    tern_sd_ok += 1
                z = (x ^ y ^ 5) & 15
                t_xyz = tx_uy[v_tab[z]]
                lhs_h = tbl[tbl[t_xyz][uy]][vx]
                t_zyx = tbl[tbl[z][uy]][vx]
                rhs_h = tx_uy[v_tab[t_zyx]]
                if lhs_h == rhs_h:
                    lsd_ok += 1
                if tbl[tx[y]][z] == tx[ty[z]]:
                    assoc_ok += 1

    bin_lo, bin_hi = HC.alg_struct_sig_bin(n, rows)
    is_cl = is_trivial or HC.classical_ht_lookup(const_c.classical_ht, bin_lo, bin_hi)
    if subtype < 2 and assoc_ok == 512 and left_bij == n and right_bij == n:
        is_cl = True
    if subtype < 2 and assoc_ok == 512 and comm_cnt == n2 and idemp_cnt == n:
        is_cl = True

    assoc_fail = 512 - assoc_ok
    non_comm = n2 - comm_cnt
    law_bits = (
        (1 if idemp_cnt == n else 0)
        | (2 if left_bij == n else 0)
        | (4 if right_bij == n else 0)
        | (8 if lsd_ok == 512 else 0)
        | (16 if rsd_ok == 512 else 0)
        | (32 if flex_cnt == n2 else 0)
        | (64 if jordan_cnt == n2 else 0)
        | (128 if bol_ok == 512 else 0)
        | (256 if assoc_fail > 0 else 0)
        | (512 if non_comm > 0 else 0)
        | (1024 if (u_aut_cnt == n2 and u_word != 0xFEDCBA9876543210) else 0)
    )

    score = 0
    if not is_cl:
        if subtype < 2:
            score += lsd_ok * 96
            score += rsd_ok * 80
            score += bol_ok * 64
            score += flex_cnt * (256 if n == 8 else 64)
            score += jordan_cnt * (192 if n == 8 else 48)
            score += (left_bij + right_bij) * (2048 if n == 8 else 1024)
            score += idemp_cnt * (1536 if n == 8 else 768)
            if assoc_fail > 0:
                score += 8192
            if non_comm > 0:
                score += 4096
            if lsd_ok == 512 and assoc_fail > 0:
                score += 65536
            if rsd_ok == 512 and assoc_fail > 0:
                score += 49152
            if bol_ok == 512 and assoc_fail > 0:
                score += 49152
            if flex_cnt == n2 and assoc_fail > 0:
                score += 32768
            if jordan_cnt == n2 and assoc_fail > 0:
                score += 32768
            if left_bij == n and right_bij == n and assoc_fail > 0:
                score += 32768
            u_mask = 0xFFFFFFFF if n == 8 else MASK64
            u_id = 0x76543210 if n == 8 else 0xFEDCBA9876543210
            if u_aut_cnt == n2 and (u_word & u_mask) != u_id:
                score += 24576
        else:
            score += malcev_ok * 160
            score += tern_sd_ok * 128
            score += lsd_ok * 192
            score += (left_bij + right_bij) * 1024
            if malcev_ok == 512:
                score += 65536
            if lsd_ok == 256:
                score += 65536
            if assoc_fail > 0:
                score += 8192
        if n == 16:
            score += 16384

    dmdl = 0 if is_cl else min(10000, max(0, HC.popcount32(law_bits) * 750 + (lsd_ok >> 1) + (left_bij << 6)))
    sig_lo, sig_hi = bin_lo, bin_hi
    if subtype == 2:
        sig_lo = HC.splitmix64_mix(bin_lo ^ u_word ^ 0x7E2A0001)
        sig_hi = HC.splitmix64_mix(bin_hi ^ v_word ^ (malcev_ok << 32) ^ 0x7E2A0002)
        if sig_lo == 0 and sig_hi == 0:
            sig_lo = 1

    p[19] = (law_bits | (assoc_fail << 32)) & MASK64
    p[20] = (lsd_ok | (rsd_ok << 16) | (bol_ok << 32) | (flex_cnt << 48)) & MASK64
    p[21] = (left_bij | (right_bij << 8) | (idemp_cnt << 16) | (jordan_cnt << 24) | (malcev_ok << 40)) & MASK64
    flags = GFLAG_VALID | (GFLAG_CLASSICAL if is_cl else 0) | (subtype << 3)
    sh_n = 0 if n == 8 else 1
    feat = _feat_pack([
        n * 6 - 64,
        subtype * 48 - 48,
        (lsd_ok >> 2) - 64,
        (rsd_ok >> 2) - 64,
        (bol_ok >> 2) - 64,
        (assoc_fail >> 2) - 64,
        left_bij * 7 - 56,
        right_bij * 7 - 56,
        idemp_cnt * 7 - 56,
        (flex_cnt >> sh_n) - 64,
        (jordan_cnt >> sh_n) - 64,
        (non_comm >> sh_n) - 64,
        img_card * 7 - 56,
        HC.popcount32(law_bits) * 16 - 64,
        (dmdl >> 7) - 40,
        -96 if is_cl else 64,
    ])
    return EvalResult(p, sig_lo, sig_hi, score, dmdl, flags, feat)


# ---------------------------------------------------------------------------
# Family 2 (`kind_id = 2`): 4-Bit Reversible Circuits / `S_16` & Yang-Baxter
# ---------------------------------------------------------------------------

def _update_lcm_pp(clen: int, pp: List[int]) -> None:
    c2 = 1
    v = clen
    while (v & 1) == 0 and v > 0:
        c2 <<= 1
        v >>= 1
    if c2 > pp[0]:
        pp[0] = c2
    if v == 9:
        if 9 > pp[1]:
            pp[1] = 9
    elif v in (3, 15):
        if 3 > pp[1]:
            pp[1] = 3
    if v in (5, 15):
        pp[2] = 5
    if v == 7:
        pp[3] = 7
    if v == 11:
        pp[4] = 11
    if v == 13:
        pp[5] = 13


def eval_kind2_s16(payload_in: Sequence[int], const_c: HC.LoadedConstC) -> EvalResult:
    p = [int(v) & MASK64 for v in payload_in]
    subtype = p[0] & 3
    f_word = p[1]
    g_word = p[2]

    seen_mask = 0
    fixed_cnt = 0
    invol_cnt = 0
    wcons_cnt = 0
    pcons_cnt = 0
    antip_cnt = 0
    shell1_moved = 0
    shell2_moved = 0
    shell3_moved = 0
    dist_mask = 0
    max_clen = 0
    pp = [1, 1, 1, 1, 1, 1]

    for x in range(16):
        fx = get_nib(f_word, x)
        seen_mask |= 1 << fx
        if fx == x:
            fixed_cnt += 1
        if get_nib(f_word, fx) == x:
            invol_cnt += 1
        wx = HC.popcount32(x)
        wfx = HC.popcount32(fx)
        if wx == wfx:
            wcons_cnt += 1
        if ((wx ^ wfx) & 1) == 0:
            pcons_cnt += 1
        if get_nib(f_word, x ^ 15) == (fx ^ 15):
            antip_cnt += 1
        if fx != x:
            dist_mask |= 1 << HC.popcount32(x ^ fx)
            if wx == 1:
                shell1_moved += 1
            elif wx == 2:
                shell2_moved += 1
            elif wx == 3:
                shell3_moved += 1
        cur = fx
        clen = 1
        while cur != x and clen < 16:
            cur = get_nib(f_word, cur)
            clen += 1
        if clen > max_clen:
            max_clen = clen
        _update_lcm_pp(clen, pp)

    is_bij = seen_mask == 0xFFFF
    order = (pp[0] * pp[1] * pp[2] * pp[3] * pp[4] * pp[5]) if is_bij else 0

    f0 = get_nib(f_word, 0)
    affine_fail = 0
    for a in range(1, 16):
        fa = get_nib(f_word, a)
        for b in range(a + 1, 16):
            fab = get_nib(f_word, a ^ b)
            fb = get_nib(f_word, b)
            if (fab ^ f0) != (fa ^ fb):
                affine_fail += 1
    z_a = (get_nib(f_word, 1) - f0) & 15
    z16_fail = 0
    for x in range(16):
        if get_nib(f_word, x) != ((z_a * x + f0) & 15):
            z16_fail += 1

    is_single_swap_toff_fred = False
    if fixed_cnt == 14 and invol_cnt == 16:
        if dist_mask == (1 << 1) or (dist_mask == (1 << 2) and wcons_cnt == 16):
            is_single_swap_toff_fred = True

    ybe_ok = 0
    non_swap_ybe = 0
    for a in range(4):
        for b in range(4):
            ab = (a << 2) | b
            rab = get_nib(f_word, ab)
            if rab != ((b << 2) | a):
                non_swap_ybe += 1
            for c in range(4):
                l_a1 = rab >> 2
                l_b1 = rab & 3
                r23_l = get_nib(f_word, (l_b1 << 2) | c)
                l_b2 = r23_l >> 2
                l_c2 = r23_l & 3
                r12_l = get_nib(f_word, (l_a1 << 2) | l_b2)
                lhs = (r12_l << 2) | l_c2

                r23_r = get_nib(f_word, (b << 2) | c)
                r_b1 = r23_r >> 2
                r_c1 = r23_r & 3
                r12_r = get_nib(f_word, (a << 2) | r_b1)
                r_a2 = r12_r >> 2
                r_b2 = r12_r & 3
                r23_r2 = get_nib(f_word, (r_b2 << 2) | r_c1)
                rhs = (r_a2 << 4) | r23_r2
                if lhs == rhs:
                    ybe_ok += 1

    braid_ok = 0
    braid_noncomm = 0
    if subtype == 1:
        for x in range(16):
            fgx = get_nib(f_word, get_nib(g_word, x))
            gfx = get_nib(g_word, get_nib(f_word, x))
            if fgx != gfx:
                braid_noncomm += 1
            if get_nib(f_word, gfx) == get_nib(g_word, fgx):
                braid_ok += 1

    p_lo, p_hi = HC.perm16_struct_sig(f_word)
    is_cl = (
        (not is_bij)
        or (fixed_cnt == 16)
        or (affine_fail == 0)
        or (z16_fail == 0)
        or is_single_swap_toff_fred
        or HC.classical_ht_lookup(const_c.classical_ht, p_lo, p_hi)
    )

    shell_decoupled = (wcons_cnt == 16) and (
        (shell2_moved > 0 and (shell1_moved == 0 or shell3_moved == 0))
        or (shell1_moved > 0 and shell3_moved == 0)
    )
    law_bits = (
        (1 if wcons_cnt == 16 else 0)
        | (2 if pcons_cnt == 16 else 0)
        | (4 if antip_cnt == 16 else 0)
        | (8 if invol_cnt == 16 else 0)
        | (16 if shell_decoupled else 0)
        | (32 if (ybe_ok == 64 and non_swap_ybe > 0) else 0)
        | (64 if (braid_ok == 16 and braid_noncomm > 0) else 0)
        | (128 if order >= 12 else 0)
        | (256 if HC.popcount32(dist_mask) >= 3 else 0)
    )

    score = 0
    if not is_cl:
        score += ybe_ok * 1024
        if ybe_ok == 64 and non_swap_ybe > 0:
            score += 98304
        if wcons_cnt == 16:
            score += 49152
        if shell_decoupled:
            score += 49152
        if pcons_cnt == 16:
            score += 16384
        if antip_cnt == 16:
            score += 24576
        if invol_cnt == 16:
            score += 16384
        if braid_ok == 16 and braid_noncomm > 0:
            score += 65536
        score += braid_ok * 512
        score += HC.popcount32(dist_mask) * 6144
        score += (60 if order > 60 else order) * 768
        if affine_fail >= 24:
            score += 8192

    dmdl = 0 if is_cl else min(10000, max(0, HC.popcount32(law_bits) * 1100 + (ybe_ok << 5) + (order << 4)))
    sig_lo = HC.splitmix64_mix(p_lo ^ f_word ^ (ybe_ok << 48))
    sig_hi = HC.splitmix64_mix(p_hi ^ (g_word if subtype == 1 else order) ^ (law_bits << 32))
    if sig_lo == 0 and sig_hi == 0:
        sig_lo = 1

    p[19] = (law_bits | (order << 32)) & MASK64
    p[20] = (ybe_ok | (wcons_cnt << 16) | (antip_cnt << 24) | (affine_fail << 32) | (braid_ok << 48)) & MASK64
    p[21] = (fixed_cnt | (invol_cnt << 8) | (dist_mask << 16) | (max_clen << 24)) & MASK64
    flags = GFLAG_VALID | (GFLAG_CLASSICAL if is_cl else 0) | (subtype << 3)
    feat = _feat_pack([
        ybe_ok * 2 - 64,
        wcons_cnt * 7 - 56,
        pcons_cnt * 7 - 56,
        antip_cnt * 7 - 56,
        invol_cnt * 7 - 56,
        fixed_cnt * 7 - 56,
        (120 if order > 120 else order) - 60,
        max_clen * 7 - 56,
        (120 if affine_fail > 120 else affine_fail) - 60,
        braid_ok * 7 - 56,
        96 if shell_decoupled else -48,
        HC.popcount32(dist_mask) * 28 - 56,
        HC.popcount32(law_bits) * 16 - 64,
        subtype * 48 - 48,
        (dmdl >> 7) - 40,
        -96 if is_cl else 64,
    ])
    return EvalResult(p, sig_lo, sig_hi, score, dmdl, flags, feat)


# ---------------------------------------------------------------------------
# Family 3 (`kind_id = 3`): 3D & 4D Piecewise-Dyadic Arithmetic-vs-XOR Maps
# ---------------------------------------------------------------------------

def dyadic_step_py(
    dim: int,
    mode: int,
    p1: int,
    p2: int,
    p3: int,
    p4: int,
    x0: int,
    x1: int,
    x2: int,
    x3: int,
    disable_xor: bool = False,
) -> Tuple[int, int, int, int]:
    th = (((p4 >> 48) & 15) - 7) * 16
    pos = x0 >= th
    br = p1 if pos else p2
    cp = p3 if pos else p4

    a0 = (br & 7) - 3
    a1 = ((br >> 4) & 7) - 3
    a2 = ((br >> 8) & 7) - 3
    a3 = ((br >> 12) & 7) - 3
    sr = (br >> 16) & 3
    b0 = (((br >> 20) & 15) - 7) * 16
    b1 = (((br >> 24) & 15) - 7) * 16
    b2 = (((br >> 28) & 15) - 7) * 16
    b3 = (((br >> 32) & 15) - 7) * 16

    xm0 = cp & 255
    xm1 = (cp >> 8) & 255
    xm2 = (cp >> 16) & 255
    xm3 = (cp >> 24) & 255
    rot = (cp >> 32) & 7
    amask = ((cp >> 36) & 255) | 15

    n0 = (a0 * x0 + x1 + b0) >> sr
    n1 = (a1 * x1 + x2 + b1) >> sr
    n2 = (a2 * x2 + (x3 if dim == 4 else x0) + b2) >> sr
    n3 = ((a3 * x3 + x0 + b3) >> sr) if dim == 4 else 0

    if not disable_xor:
        u0 = x0 & 255
        u1 = x1 & 255
        u2 = x2 & 255
        u3 = x3 & 255
        r0 = ((u1 << rot) | (u1 >> (8 - rot))) & 255
        r1 = ((u2 << rot) | (u2 >> (8 - rot))) & 255
        r2 = ((u0 << rot) | (u0 >> (8 - rot))) & 255
        r3 = ((u3 << rot) | (u3 >> (8 - rot))) & 255
        n0 ^= ((r0 & amask) ^ xm0) - 128
        n1 ^= ((r1 & amask) ^ xm1) - 128
        n2 ^= ((r2 & amask) ^ xm2) - 128
        if dim == 4:
            n3 ^= ((r3 & amask) ^ xm3) - 128

    if mode == 0:
        n0 = HC.to_signed_i8(n0 & 255)
        n1 = HC.to_signed_i8(n1 & 255)
        n2 = HC.to_signed_i8(n2 & 255)
        n3 = HC.to_signed_i8(n3 & 255) if dim == 4 else 0
    else:
        n0 = -2048 if n0 < -2048 else (2047 if n0 > 2047 else n0)
        n1 = -2048 if n1 < -2048 else (2047 if n1 > 2047 else n1)
        n2 = -2048 if n2 < -2048 else (2047 if n2 > 2047 else n2)
        n3 = (-2048 if n3 < -2048 else (2047 if n3 > 2047 else n3)) if dim == 4 else 0
    return (n0, n1, n2, n3)


def pack_state4(x0: int, x1: int, x2: int, x3: int) -> int:
    return (
        (x0 & 0xFFFF)
        | ((x1 & 0xFFFF) << 16)
        | ((x2 & 0xFFFF) << 32)
        | ((x3 & 0xFFFF) << 48)
    ) & MASK64


def _unpack_dyadic_branch(br: int, cp: int) -> Tuple[int, int, int, int, int, int, int, int, int, int, int, int, int, int, int, int]:
    rot = (cp >> 32) & 7
    return (
        (br & 7) - 3,
        ((br >> 4) & 7) - 3,
        ((br >> 8) & 7) - 3,
        ((br >> 12) & 7) - 3,
        (br >> 16) & 3,
        (((br >> 20) & 15) - 7) * 16,
        (((br >> 24) & 15) - 7) * 16,
        (((br >> 28) & 15) - 7) * 16,
        (((br >> 32) & 15) - 7) * 16,
        cp & 255,
        (cp >> 8) & 255,
        (cp >> 16) & 255,
        (cp >> 24) & 255,
        rot,
        8 - rot,
        ((cp >> 36) & 255) | 15,
    )


def dyadic_brent_probe_py(
    dim: int, mode: int, p1: int, p2: int, p3: int, p4: int, s0: int, s1: int, s2: int, s3: int
) -> Tuple[int, int, int, int]:
    th = (((p4 >> 48) & 15) - 7) * 16
    b_pos = _unpack_dyadic_branch(p1, p3)
    b_neg = _unpack_dyadic_branch(p2, p4)
    is_d4 = dim == 4
    is_m0 = mode == 0

    def _step(x0: int, x1: int, x2: int, x3: int) -> Tuple[int, int, int, int]:
        a0, a1, a2, a3, sr, b0, b1, b2, b3, xm0, xm1, xm2, xm3, rot, r8, amask = b_pos if x0 >= th else b_neg
        n0 = (a0 * x0 + x1 + b0) >> sr
        n1 = (a1 * x1 + x2 + b1) >> sr
        n2 = (a2 * x2 + (x3 if is_d4 else x0) + b2) >> sr
        n3 = ((a3 * x3 + x0 + b3) >> sr) if is_d4 else 0
        u0 = x0 & 255
        u1 = x1 & 255
        u2 = x2 & 255
        n0 ^= ((((u1 << rot) | (u1 >> r8)) & amask) ^ xm0) - 128
        n1 ^= ((((u2 << rot) | (u2 >> r8)) & amask) ^ xm1) - 128
        n2 ^= ((((u0 << rot) | (u0 >> r8)) & amask) ^ xm2) - 128
        if is_d4:
            u3 = x3 & 255
            n3 ^= ((((u3 << rot) | (u3 >> r8)) & amask) ^ xm3) - 128
        if is_m0:
            n0 &= 255
            if n0 >= 128:
                n0 -= 256
            n1 &= 255
            if n1 >= 128:
                n1 -= 256
            n2 &= 255
            if n2 >= 128:
                n2 -= 256
            if is_d4:
                n3 &= 255
                if n3 >= 128:
                    n3 -= 256
        else:
            if n0 < -2048:
                n0 = -2048
            elif n0 > 2047:
                n0 = 2047
            if n1 < -2048:
                n1 = -2048
            elif n1 > 2047:
                n1 = 2047
            if n2 < -2048:
                n2 = -2048
            elif n2 > 2047:
                n2 = 2047
            if is_d4:
                if n3 < -2048:
                    n3 = -2048
                elif n3 > 2047:
                    n3 = 2047
        return (n0, n1, n2, n3)

    tx0, tx1, tx2, tx3 = s0, s1, s2, (s3 if is_d4 else 0)
    hx0, hx1, hx2, hx3 = _step(tx0, tx1, tx2, tx3)
    power = 1
    lam = 1
    found = False
    bounded = True

    for _ in range(96):
        if hx0 < -512 or hx0 > 512 or hx1 < -512 or hx1 > 512 or hx2 < -512 or hx2 > 512 or hx3 < -512 or hx3 > 512:
            bounded = False
        if tx0 == hx0 and tx1 == hx1 and tx2 == hx2 and tx3 == hx3:
            found = True
            break
        if power == lam:
            tx0, tx1, tx2, tx3 = hx0, hx1, hx2, hx3
            power <<= 1
            lam = 0
        hx0, hx1, hx2, hx3 = _step(hx0, hx1, hx2, hx3)
        lam += 1

    if not found:
        return (0, pack_state4(hx0, hx1, hx2, hx3), 1 if bounded else 0, 0)

    check_len = 64 if lam > 64 else lam
    cx0, cx1, cx2, cx3 = hx0, hx1, hx2, hx3
    min_st = pack_state4(cx0, cx1, cx2, cx3)
    p0_par = (cx0 ^ cx1 ^ cx2 ^ cx3) & 1
    p1_par = (cx0 + cx1 + cx2 + cx3) & 3
    p2_par = (cx0 ^ cx2) & 1
    p3_par = (cx1 ^ cx3) & 1
    inv_m = 15

    for _ in range(check_len):
        cx0, cx1, cx2, cx3 = _step(cx0, cx1, cx2, cx3)
        if cx0 < -512 or cx0 > 512 or cx1 < -512 or cx1 > 512 or cx2 < -512 or cx2 > 512 or cx3 < -512 or cx3 > 512:
            bounded = False
        ps = pack_state4(cx0, cx1, cx2, cx3)
        if ps < min_st:
            min_st = ps
        if ((cx0 ^ cx1 ^ cx2 ^ cx3) & 1) != p0_par:
            inv_m &= ~1
        if ((cx0 + cx1 + cx2 + cx3) & 3) != p1_par:
            inv_m &= ~2
        if ((cx0 ^ cx2) & 1) != p2_par:
            inv_m &= ~4
        if ((cx1 ^ cx3) & 1) != p3_par:
            inv_m &= ~8

    return (lam, min_st, 1 if bounded else 0, inv_m)


def eval_kind3_dyadic(payload_in: Sequence[int], const_c: HC.LoadedConstC) -> EvalResult:
    p = [int(v) & MASK64 for v in payload_in]
    meta = p[0]
    dim = 4 if (meta & 1) != 0 else 3
    mode = (meta >> 1) & 1
    p1, p2, p3, p4 = p[1], p[2], p[3], p[4]

    probes = ((64, -32, 16, -8), (-48, 80, -24, 12), (-64, 32, -16, 8), (17, 53, -39, 71))
    pers: List[int] = [0, 0, 0, 0]
    mss: List[int] = [0, 0, 0, 0]
    all_bnd = 1
    common_inv = 15
    for idx, (s0, s1, s2, s3) in enumerate(probes):
        per, ms, bnd, inv = dyadic_brent_probe_py(dim, mode, p1, p2, p3, p4, s0, s1, s2, s3)
        all_bnd &= bnd
        common_inv &= inv
        pers[idx] = per
        mss[idx] = ms

    ax = dyadic_step_py(dim, mode, p1, p2, p3, p4, 64, -32, 16, -8 if dim == 4 else 0, False)
    bx = dyadic_step_py(dim, mode, p1, p2, p3, p4, 64, -32, 16, -8 if dim == 4 else 0, True)
    xor_active = ax != bx
    has_jump = (p1 != p2) or (p3 != p4)

    ms0, ms1, ms2, ms3 = mss
    per0, per1, per2, per3 = pers
    dist_attr = 1
    if ms1 != ms0:
        dist_attr += 1
    if ms2 != ms0 and ms2 != ms1:
        dist_attr += 1
    if ms3 != ms0 and ms3 != ms1 and ms3 != ms2:
        dist_attr += 1

    chiral_asym = per0 >= 2 and per2 >= 2 and per0 != per2
    max_per = max(per0, per1, per2, per3)

    sig_lo = HC.splitmix64_mix(ms0 ^ HC.rotl64(ms2, 19) ^ (per0 << 48) ^ (per2 << 32) ^ (dim << 56) ^ 0x33330000D7AD0001)
    sig_hi = HC.splitmix64_mix(ms1 ^ HC.rotl64(ms3, 23) ^ (per1 << 40) ^ (common_inv << 16) ^ mode ^ 0x33330000D7AD0002)
    if sig_lo == 0 and sig_hi == 0:
        sig_lo = 1

    is_cl = (not has_jump) or (not xor_active) or (max_per < 2) or HC.classical_ht_lookup(const_c.classical_ht, sig_lo, sig_hi)
    law_bits = (
        (1 if all_bnd else 0)
        | (2 if chiral_asym else 0)
        | (4 if dist_attr >= 2 else 0)
        | (8 if dist_attr >= 3 else 0)
        | (16 if common_inv != 0 else 0)
        | (32 if max_per >= 6 else 0)
        | (64 if max_per >= 12 else 0)
        | (128 if dim == 4 else 0)
        | (256 if (mode == 1 and all_bnd) else 0)
    )

    score = 0
    if not is_cl:
        score += (48 if max_per > 48 else max_per) * 1536
        score += dist_attr * 12288
        score += HC.popcount32(common_inv) * 16384
        if chiral_asym:
            score += 49152
        if all_bnd:
            score += 24576
        if mode == 1 and all_bnd and per0 >= 3:
            score += 32768
        if dim == 4:
            score += 16384

    dmdl = 0 if is_cl else min(10000, max(0, HC.popcount32(law_bits) * 900 + (max_per << 6) + dist_attr * 512))
    p[19] = (law_bits | (per0 << 16) | (per1 << 28) | (per2 << 40) | (per3 << 52)) & MASK64
    p[20] = ms0
    p[21] = ms2
    flags = GFLAG_VALID | (GFLAG_CLASSICAL if is_cl else 0) | (((2 if dim == 4 else 0) | mode) << 3)
    feat = _feat_pack([
        64 if dim == 4 else -32,
        64 if mode == 1 else -32,
        (63 if per0 > 63 else per0) * 2 - 64,
        (63 if per1 > 63 else per1) * 2 - 64,
        (63 if per2 > 63 else per2) * 2 - 64,
        (63 if per3 > 63 else per3) * 2 - 64,
        96 if chiral_asym else -48,
        96 if all_bnd else -64,
        dist_attr * 32 - 64,
        HC.popcount32(common_inv) * 32 - 64,
        64 if xor_active else -96,
        64 if has_jump else -96,
        HC.popcount32(law_bits) * 16 - 64,
        (63 if max_per > 63 else max_per) * 2 - 64,
        (dmdl >> 7) - 40,
        -96 if is_cl else 64,
    ])
    return EvalResult(p, sig_lo, sig_hi, score, dmdl, flags, feat)


# ---------------------------------------------------------------------------
# Family 4 (`kind_id = 4`): 64-Cell Radius-2 / 4-State / 2nd-Order Reversible CAs
# ---------------------------------------------------------------------------

def ca64_rad2_step_py(s: int, rule32: int) -> int:
    m64 = MASK64
    s &= m64
    b4 = ((s << 2) | (s >> 62)) & m64
    b3 = ((s << 1) | (s >> 63)) & m64
    b2 = s
    b1 = ((s >> 1) | (s << 63)) & m64
    b0 = ((s >> 2) | (s << 62)) & m64
    nb4, nb3, nb2, nb1, nb0 = b4 ^ m64, b3 ^ m64, b2 ^ m64, b1 ^ m64, b0 ^ m64

    q0 = nb1 & nb0
    q1 = nb1 & b0
    q2 = b1 & nb0
    q3 = b1 & b0
    nxt = 0
    for hi3 in range(8):
        nib = (rule32 >> (hi3 << 2)) & 15
        if nib != 0:
            mh = (b4 if (hi3 & 4) else nb4) & (b3 if (hi3 & 2) else nb3) & (b2 if (hi3 & 1) else nb2)
            ml = 0
            if nib & 1:
                ml |= q0
            if nib & 2:
                ml |= q1
            if nib & 4:
                ml |= q2
            if nib & 8:
                ml |= q3
            nxt |= mh & ml
    return nxt & m64


def ca32_4state_step_py(s: int, lut_lo: int, lut_hi: int) -> int:
    """Bit-parallel 32-cell 4-state Radius-1 CA step (bit-identical to per-cell loop)."""
    m32 = MASK32
    lo = s & m32
    hi = (s >> 32) & m32
    l0 = ((lo << 1) | (lo >> 31)) & m32
    l1 = ((hi << 1) | (hi >> 31)) & m32
    r0 = ((lo >> 1) | (lo << 31)) & m32
    r1 = ((hi >> 1) | (hi << 31)) & m32
    nl0, nl1 = l0 ^ m32, l1 ^ m32
    nc0, nc1 = lo ^ m32, hi ^ m32
    nr0, nr1 = r0 ^ m32, r1 ^ m32

    cl_m = (nl1 & nl0, nl1 & l0, l1 & nl0, l1 & l0)
    cc_m = (nc1 & nc0, nc1 & lo, hi & nc0, hi & lo)
    cr_m = (nr1 & nr0, nr1 & r0, r1 & nr0, r1 & r0)
    cr0, cr1, cr2, cr3 = cr_m

    nlo = 0
    nhi = 0
    for cl in range(4):
        lm = cl_m[cl]
        if lm == 0:
            continue
        sh_l = cl << 4
        for cc in range(4):
            lcm = lm & cc_m[cc]
            if lcm == 0:
                continue
            sh = sh_l | (cc << 2)
            n_lo = (lut_lo >> sh) & 15
            if n_lo:
                rm = 0
                if n_lo & 1:
                    rm |= cr0
                if n_lo & 2:
                    rm |= cr1
                if n_lo & 4:
                    rm |= cr2
                if n_lo & 8:
                    rm |= cr3
                nlo |= lcm & rm
            n_hi = (lut_hi >> sh) & 15
            if n_hi:
                rm = 0
                if n_hi & 1:
                    rm |= cr0
                if n_hi & 2:
                    rm |= cr1
                if n_hi & 4:
                    rm |= cr2
                if n_hi & 8:
                    rm |= cr3
                nhi |= lcm & rm
    return ((nlo & m32) | ((nhi & m32) << 32)) & MASK64


def rad2_is_classical_eca_or_affine(r: int) -> bool:
    r &= MASK32
    if ((r ^ (r >> 16)) & 0x0000FFFF) == 0 and ((r ^ (r >> 1)) & 0x55555555) == 0:
        return True
    if ((r ^ (r >> 1)) & 0x55555555) == 0 and ((r ^ (r >> 2)) & 0x33333333) == 0:
        return True
    if ((r ^ (r >> 16)) & 0x0000FFFF) == 0 and ((r ^ (r >> 8)) & 0x00FF00FF) == 0:
        return True
    c0 = r & 1
    w0 = ((r >> 1) & 1) ^ c0
    w1 = ((r >> 2) & 1) ^ c0
    w2 = ((r >> 4) & 1) ^ c0
    w3 = ((r >> 8) & 1) ^ c0
    w4 = ((r >> 16) & 1) ^ c0
    aff = 0
    for k in range(32):
        bit = (
            c0
            ^ (w0 if (k & 1) else 0)
            ^ (w1 if (k & 2) else 0)
            ^ (w2 if (k & 4) else 0)
            ^ (w3 if (k & 8) else 0)
            ^ (w4 if (k & 16) else 0)
        )
        aff |= bit << k
    return aff == r


def rad2_reflect32(r: int) -> int:
    out = 0
    for k in range(32):
        rk = ((k & 1) << 4) | ((k & 2) << 2) | (k & 4) | ((k & 8) >> 2) | ((k & 16) >> 4)
        if (r >> rk) & 1:
            out |= 1 << k
    return out


def rad2_complement32(r: int) -> int:
    out = 0
    for k in range(32):
        if ((r >> (31 - k)) & 1) == 0:
            out |= 1 << k
    return out


def eval_kind4_ca64(payload_in: Sequence[int], const_c: HC.LoadedConstC) -> EvalResult:
    p = [int(v) & MASK64 for v in payload_in]
    subtype = p[0] & 3
    rule_lo = p[1]
    rule_hi = p[2]
    r32 = rule_lo & MASK32

    is_cl = False
    canon_r32 = r32
    if subtype in (0, 2):
        if rad2_is_classical_eca_or_affine(r32):
            is_cl = True
        center8 = 0
        for j in range(8):
            if (r32 >> (j << 1)) & 1:
                center8 |= 1 << j
        # Exact mirror of const_buf eca_lut[center8] (center in lo32, left in hi32)
        ew_lo = HC.eca_lift32_center(center8)
        ew_hi = HC.eca_lift32_left(center8)
        if r32 == ew_lo or r32 == ew_hi:
            is_cl = True
        rr = rad2_reflect32(r32)
        rc = rad2_complement32(r32)
        rrc = rad2_complement32(rr)
        canon_r32 = min(canon_r32, rr, rc, rrc)
    else:
        if rule_lo in (0, MASK64) or rule_hi in (0, MASK64):
            is_cl = True
        if rule_lo in (0xF0F0F0F0F0F0F0F0, 0xCCCCCCCCCCCCCCCC):
            is_cl = True

    probes = (
        0x000000000000001B,
        0x0000000F00000035,
        0x5A3C69A53C5AA569,
        0xD2E1B47896A5C30F,
    )
    cons_steps = 0
    glider_hits = 0
    glider_best_p = 0
    glider_best_sh = 0
    rev_ok = 0
    active_steps = 0
    entropy_ok = 0
    traj_hash = 0

    for probe, s0 in enumerate(probes):
        cur = s0
        prev = (HC.rotl64(s0, 3) ^ 0x1001001001001001) & MASK64
        mass0 = HC.popcount64(s0)
        probe_glider = False

        for step in range(1, 33):
            if subtype == 0:
                nxt = ca64_rad2_step_py(cur, r32)
            elif subtype == 1:
                nxt = ca32_4state_step_py(cur, rule_lo, rule_hi)
            else:
                nxt = (ca64_rad2_step_py(cur, r32) ^ prev) & MASK64
                prev = cur
            if nxt != cur and nxt != 0 and nxt != MASK64:
                active_steps += 1
            mc = HC.popcount64(nxt)
            if mc == mass0:
                cons_steps += 1
            if 10 <= mc <= 54 and HC.popcount64(nxt ^ cur) >= 6:
                entropy_ok += 1
            if probe < 2 and (not probe_glider) and mc == mass0 and nxt != s0:
                for sh in range(1, 64):
                    if nxt == HC.rotl64(s0, sh):
                        glider_hits += 1
                        probe_glider = True
                        if glider_best_p == 0:
                            glider_best_p = step
                            glider_best_sh = sh
                        break
            cur = nxt
            if (step & 7) == 0:
                traj_hash = (traj_hash ^ HC.splitmix64_mix(cur ^ (probe << 48) ^ step)) & MASK64

        if subtype == 2:
            r_cur = prev
            r_nxt = cur
            for _ in range(32):
                r_prev = (ca64_rad2_step_py(r_cur, r32) ^ r_nxt) & MASK64
                r_nxt = r_cur
                r_cur = r_prev
            if r_nxt == s0 and cur != s0:
                rev_ok += 1

    sig_lo = HC.splitmix64_mix((rule_lo if subtype == 1 else canon_r32) ^ (subtype << 56) ^ 0x44440000CA640001)
    sig_hi = HC.splitmix64_mix((rule_hi if subtype == 1 else traj_hash) ^ (cons_steps << 32) ^ 0x44440000CA640002)
    if sig_lo == 0 and sig_hi == 0:
        sig_lo = 1

    if active_steps < 16 or HC.classical_ht_lookup(const_c.classical_ht, sig_lo, sig_hi):
        is_cl = True

    exact_mass_cons = cons_steps == 128
    exact_rev = subtype == 2 and rev_ok == 4
    law_bits = (
        (1 if exact_mass_cons else 0)
        | (2 if glider_hits > 0 else 0)
        | (4 if exact_rev else 0)
        | (8 if entropy_ok >= 48 else 0)
        | (16 if active_steps >= 100 else 0)
        | (32 if subtype == 1 else 0)
        | (64 if subtype == 2 else 0)
    )

    score = 0
    if not is_cl:
        score += cons_steps * 512
        if exact_mass_cons:
            score += 81920
        if glider_hits > 0:
            score += 65536 + glider_hits * 16384
        if exact_rev and entropy_ok >= 48:
            score += 57344
        score += entropy_ok * 384
        score += active_steps * 128

    dmdl = 0 if is_cl else min(10000, max(0, HC.popcount32(law_bits) * 1000 + (cons_steps << 4) + glider_hits * 1500))
    p[19] = (law_bits | (cons_steps << 16) | (glider_best_p << 32) | (glider_best_sh << 48)) & MASK64
    p[20] = traj_hash
    p[21] = (active_steps | (entropy_ok << 16) | (rev_ok << 32) | (canon_r32 << 36)) & MASK64
    flags = GFLAG_VALID | (GFLAG_CLASSICAL if is_cl else 0) | (subtype << 3)
    feat = _feat_pack([
        subtype * 48 - 48,
        cons_steps - 64,
        112 if exact_mass_cons else -48,
        112 if glider_hits > 0 else -48,
        glider_best_p * 3 - 48,
        glider_best_sh * 2 - 64,
        96 if exact_rev else -48,
        entropy_ok - 64,
        active_steps - 64,
        HC.popcount32(r32) * 4 - 64,
        HC.popcount64(rule_lo) * 2 - 64,
        HC.popcount64(rule_hi) * 2 - 64,
        HC.popcount32(law_bits) * 18 - 64,
        rev_ok * 28 - 56,
        (dmdl >> 7) - 40,
        -96 if is_cl else 64,
    ])
    return EvalResult(p, sig_lo, sig_hi, score, dmdl, flags, feat)


def eval_candidate_exact(kind_id: int, payload_u64: Sequence[int], const_c: HC.LoadedConstC) -> EvalResult:
    """Bit-exact pure-integer evaluator matching GPU `eval_dispatch` for any single record."""
    if kind_id == 1:
        return eval_kind1_alg(payload_u64, const_c)
    if kind_id == 2:
        return eval_kind2_s16(payload_u64, const_c)
    if kind_id == 3:
        return eval_kind3_dyadic(payload_u64, const_c)
    if kind_id == 4:
        return eval_kind4_ca64(payload_u64, const_c)
    raise ValueError(f"Invalid Hunt C kind_id={kind_id}")


# ---------------------------------------------------------------------------
# Unbiased Init, Mutation, Exact WMMA & Online Weight Update (Bit-Identical!)
# ---------------------------------------------------------------------------

class CpuGenome:
    __slots__ = ("payload_u64", "sig_lo", "sig_hi", "score_q16", "secondary_metric", "work_id", "nn_score", "flags", "feat")

    def __init__(self) -> None:
        self.payload_u64: List[int] = [0] * 24
        self.sig_lo: int = 0
        self.sig_hi: int = 0
        self.score_q16: int = 0
        self.secondary_metric: int = 0
        self.work_id: int = 0
        self.nn_score: int = 0
        self.flags: int = 0
        self.feat: List[int] = [0] * 16

    def copy_from(self, other: "CpuGenome") -> None:
        self.payload_u64 = list(other.payload_u64)
        self.sig_lo = other.sig_lo
        self.sig_hi = other.sig_hi
        self.score_q16 = other.score_q16
        self.secondary_metric = other.secondary_metric
        self.work_id = other.work_id
        self.nn_score = other.nn_score
        self.flags = other.flags
        self.feat = list(other.feat)


def init_genome_unbiased_py(kind_id: int, g: int, rng: int) -> List[int]:
    p = [0] * 24
    if kind_id == 1:
        s_sel = g & 3
        subtype = 0 if s_sel == 0 else (2 if s_sel == 3 else 1)
        n = 8 if subtype == 0 else 16
        mask_n = n - 1
        p[0] = (subtype | (n << 4)) & MASK64
        latin_init = (g & 4) != 0
        for r in range(n):
            if latin_init:
                rw = 0x0000000076543210 if n == 8 else 0xFEDCBA9876543210
                for _ in range(16):
                    rng, rv = HC.sm64_step(rng)
                    rw = swap_nibs(rw, rv & mask_n, (rv >> 4) & mask_n)
            else:
                rng, rv = HC.sm64_step(rng)
                rw = (rv & 0x0000000077777777) if n == 8 else rv
            if (g & 8) != 0:
                rw = set_nib(rw, r, r)
            p[1 + r] = rw
        uw = 0x0000000076543210 if n == 8 else 0xFEDCBA9876543210
        vw = uw
        for _ in range(12):
            rng, rv = HC.sm64_step(rng)
            uw = swap_nibs(uw, rv & mask_n, (rv >> 4) & mask_n)
            vw = swap_nibs(vw, (rv >> 8) & mask_n, (rv >> 12) & mask_n)
        p[17] = uw
        p[18] = vw
    elif kind_id == 2:
        subtype = 1 if (g & 3) == 1 else (2 if (g & 3) == 2 else 0)
        p[0] = subtype
        fw = 0xFEDCBA9876543210
        gw = 0xFEDCBA9876543210
        shell_only = (g & 4) != 0
        for _ in range(24):
            rng, rv = HC.sm64_step(rng)
            a = rv & 15
            b = (rv >> 4) & 15
            if (not shell_only) or HC.popcount32(a) == HC.popcount32(b):
                fw = swap_nibs(fw, a, b)
            c = (rv >> 8) & 15
            d = (rv >> 12) & 15
            if (not shell_only) or HC.popcount32(c) == HC.popcount32(d):
                gw = swap_nibs(gw, c, d)
        p[1] = fw
        p[2] = gw
        rng, p[3] = HC.sm64_step(rng)
    elif kind_id == 3:
        dim_bit = g & 1
        mode = (g >> 1) & 1
        p[0] = dim_bit | (mode << 1)
        rng, p[1] = HC.sm64_step(rng)
        rng, p[2] = HC.sm64_step(rng)
        rng, p[3] = HC.sm64_step(rng)
        rng, p[4] = HC.sm64_step(rng)
    else:
        s_sel = g & 3
        subtype = 2 if s_sel == 3 else (1 if s_sel == 2 else 0)
        p[0] = subtype
        rng, rlo = HC.sm64_step(rng)
        rng, rhi = HC.sm64_step(rng)
        if subtype != 1:
            if (g & 4) != 0:
                bal = 0x0000FFFF
                for _ in range(32):
                    rng, rv = HC.sm64_step(rng)
                    a = rv & 31
                    b = (rv >> 5) & 31
                    if ((bal >> a) & 1) != ((bal >> b) & 1):
                        bal ^= (1 << a) | (1 << b)
                rlo = bal
            else:
                rlo &= MASK32
            rhi = 0
        p[1] = rlo
        p[2] = rhi
    return p


def mutate_genome_py(pa: CpuGenome, pb: CpuGenome, kind_id: int, rng: int) -> List[int]:
    rng, rx = HC.sm64_step(rng)
    do_xover = ((rx & 3) == 0) and ((pa.payload_u64[0] & 15) == (pb.payload_u64[0] & 15))
    dst = [
        (pb.payload_u64[i] if (do_xover and (i & 1) != 0 and 1 <= i <= 18) else pa.payload_u64[i])
        for i in range(24)
    ]
    n_edits = 1 if pa.nn_score > 512 else (4 if pa.nn_score < -512 else 2)

    if kind_id == 1:
        subtype = dst[0] & 3
        n = 8 if subtype == 0 else 16
        mask_n = n - 1
        for _ in range(n_edits):
            rng, rv = HC.sm64_step(rng)
            op_mode = rv & 3
            r = (rv >> 2) & mask_n
            c1 = (rv >> 6) & mask_n
            c2 = (rv >> 10) & mask_n
            if op_mode == 0:
                dst[1 + r] = swap_nibs(dst[1 + r], c1, c2)
            elif op_mode == 1:
                dst[1 + r] = set_nib(dst[1 + r], c1, c2)
            elif op_mode == 2:
                dst[1 + r], dst[1 + c1] = dst[1 + c1], dst[1 + r]
            else:
                if (rv >> 16) & 1:
                    dst[17] = swap_nibs(dst[17], c1, c2)
                else:
                    dst[18] = swap_nibs(dst[18], c1, c2)
    elif kind_id == 2:
        fw = dst[1]
        gw = dst[2]
        for _ in range(n_edits):
            rng, rv = HC.sm64_step(rng)
            a = rv & 15
            b = (rv >> 4) & 15
            keep_shell = ((rv >> 8) & 1) != 0
            if (not keep_shell) or HC.popcount32(a) == HC.popcount32(b):
                fw = swap_nibs(fw, a, b)
            else:
                rot_a = ((a << 1) | (a >> 3)) & 15
                fw = swap_nibs(fw, a, rot_a)
            if (dst[0] & 3) == 1 and ((rv >> 12) & 1) != 0:
                gw = swap_nibs(gw, (rv >> 16) & 15, (rv >> 20) & 15)
        dst[1] = fw
        dst[2] = gw
    elif kind_id == 3:
        for _ in range(n_edits):
            rng, rv = HC.sm64_step(rng)
            word_i = 1 + (rv & 3)
            bit_pos = (rv >> 4) & 63
            dst[word_i] = (dst[word_i] ^ (1 << bit_pos)) & MASK64
            if (rv >> 12) & 1:
                bit_pos2 = (rv >> 16) & 63
                dst[word_i] = (dst[word_i] ^ (1 << bit_pos2)) & MASK64
    else:
        subtype = dst[0] & 3
        for _ in range(n_edits):
            rng, rv = HC.sm64_step(rng)
            if subtype != 1:
                a = rv & 31
                b = (rv >> 5) & 31
                r32 = dst[1] & MASK32
                if ((rv >> 12) & 1) != 0:
                    if ((r32 >> a) & 1) != ((r32 >> b) & 1):
                        r32 ^= (1 << a) | (1 << b)
                else:
                    r32 ^= 1 << a
                dst[1] = r32
            else:
                bit_pos = rv & 63
                if (rv >> 8) & 1:
                    dst[1] = (dst[1] ^ (1 << bit_pos)) & MASK64
                else:
                    dst[2] = (dst[2] ^ (1 << bit_pos)) & MASK64
    return dst


class CpuWmmaBank:
    __slots__ = ("w1", "b1", "w2", "b2")

    def __init__(self, w1_bytes: bytes, b1_tup: Tuple[int, ...], w2_bytes: bytes, b2_tup: Tuple[int, ...]) -> None:
        self.w1 = np.frombuffer(w1_bytes, dtype=np.int8).reshape((32, 16)).astype(np.int64)
        self.b1 = np.array(b1_tup, dtype=np.int64)
        self.w2 = np.frombuffer(w2_bytes, dtype=np.int8).reshape((16, 32)).astype(np.int64)
        self.b2 = np.array(b2_tup, dtype=np.int64)

    def forward_batch_1024(self, feats_1024x16: np.ndarray) -> np.ndarray:
        """Bit-exact `16->32->16` WMMA forward pass over 1,024 genomes matching `wave_wmma_forward_16x32x16`."""
        h_raw = (feats_1024x16 @ self.w1.transpose()) + self.b1
        h_raw[h_raw < 0] = 0
        h_q = np.right_shift(h_raw + 64, 7)
        h_q[h_q < -128] = -128
        h_q[h_q > 127] = 127

        y_raw = (h_q @ self.w2[:4].transpose()) + self.b2[:4]
        y_raw[y_raw < HC.I32_MIN] = HC.I32_MIN
        y_raw[y_raw > HC.I32_MAX] = HC.I32_MAX
        s = y_raw[:, 0] + y_raw[:, 1] - y_raw[:, 2] - y_raw[:, 3]
        out = np.right_shift(s, 4)
        out[out < HC.I32_MIN] = HC.I32_MIN
        out[out > HC.I32_MAX] = HC.I32_MAX
        return out

    def online_margin_update(self, f_pos: Sequence[int], f_neg: Sequence[int], margin_target: int) -> None:
        """Bit-exact mirror of `online_margin_update_block`."""
        fp = np.array(f_pos, dtype=np.int64)
        fn = np.array(f_neg, dtype=np.int64)
        dp = (self.w1 @ fp) + self.b1
        dn = (self.w1 @ fn) + self.b1
        hp = [HC.clamp_i8(int(v + 64) >> 7) if int(v) > 0 else 0 for v in dp]
        hn = [HC.clamp_i8(int(v + 64) >> 7) if int(v) > 0 else 0 for v in dn]

        sp = 0
        sn = 0
        for o in range(4):
            vp = int(self.b2[o])
            vn = int(self.b2[o])
            row = self.w2[o]
            for k in range(32):
                wv = int(row[k])
                vp += hp[k] * wv
                vn += hn[k] * wv
            if o < 2:
                sp += vp
                sn += vn
            else:
                sp -= vp
                sn -= vn
        diff = (sp >> 4) - (sn >> 4)
        if diff < margin_target:
            for k in range(32):
                d_sign = 1 if hp[k] > hn[k] else (-1 if hp[k] < hn[k] else 0)
                if d_sign != 0:
                    self.w2[0, k] = HC.clamp_i8(int(self.w2[0, k]) + d_sign)
                    self.w2[1, k] = HC.clamp_i8(int(self.w2[1, k]) + d_sign)
                    self.w2[2, k] = HC.clamp_i8(int(self.w2[2, k]) - d_sign)
                    self.w2[3, k] = HC.clamp_i8(int(self.w2[3, k]) - d_sign)
            for o in range(4):
                bd = 4 if o < 2 else -4
                self.b2[o] = HC.clamp_i32(int(self.b2[o]) + bd)


class CpuDemeState:
    def __init__(self, d: int, const_c: HC.LoadedConstC) -> None:
        self.d = d
        self.kind_id = (d & 3) + 1
        bank_idx = d & (HC.HUNT_C_NUM_WEIGHT_BANKS - 1)
        self.bank_p = CpuWmmaBank(*const_c.prover_banks[bank_idx])
        self.bank_f = CpuWmmaBank(*const_c.falsifier_banks[bank_idx])
        self.pop_cur: List[CpuGenome] = [CpuGenome() for _ in range(HC.GENOMES_PER_DEME)]
        self.pop_next: List[CpuGenome] = [CpuGenome() for _ in range(HC.GENOMES_PER_DEME)]
        self.archive: Dict[int, Tuple[int, int]] = {}  # sparse mirror of 131,072-slot open-addressing HT
        self.elite_ring: List[CpuGenome] = [CpuGenome() for _ in range(HC.DEME_ELITE_RING_SLOTS)]
        self.gen_counter: int = 0
        self.wmma_updates: int = 0
        self.archive_inserts: int = 0
        self.ring_cnt: int = 0
        self.ring_cursor: int = 0
        self.best_score: int = 0

    def archive_insert(self, sig_lo: int, sig_hi: int) -> bool:
        if sig_lo == 0 and sig_hi == 0:
            sig_lo = 1
        slot = (sig_lo ^ (sig_hi >> 17)) & HC.DEME_ARCHIVE_MASK
        for _ in range(32):
            cur = self.archive.get(slot)
            if cur is None:
                self.archive[slot] = (sig_lo, sig_hi)
                return True
            if cur[0] == sig_lo and cur[1] == sig_hi:
                return False
            slot = (slot + 1) & HC.DEME_ARCHIVE_MASK
        return False


class HuntCCpuReplay:
    """Persistent CPU state mirroring `r2_init_state` + `r2_step_batch` bit-for-bit."""

    def __init__(self, const_c: HC.LoadedConstC, arena_bytes: int) -> None:
        self.const_c = const_c
        self.arena_bytes = arena_bytes
        self.active_demes = calc_active_demes(arena_bytes)
        self.demes: List[CpuDemeState] = []

    def init_state(self, seed_u64: int) -> Tuple[int, int, int, int, int, int, int, int]:
        self.demes = [CpuDemeState(d, self.const_c) for d in range(self.active_demes)]
        evals = 0
        hits = 0
        xlo = 0
        xhi = 0
        for d in range(self.active_demes):
            dm = self.demes[d]
            kind_id = dm.kind_id
            for g in range(HC.GENOMES_PER_DEME):
                rng = HC.splitmix64_mix(seed_u64 ^ (d << 32) ^ g ^ 0x494E495443320001)
                raw_p = init_genome_unbiased_py(kind_id, g, rng)
                ev = eval_candidate_exact(kind_id, raw_p, self.const_c)
                gs = dm.pop_cur[g]
                gs.payload_u64 = ev.payload_u64
                gs.sig_lo = ev.sig_lo
                gs.sig_hi = ev.sig_hi
                gs.score_q16 = ev.score_q16
                gs.secondary_metric = ev.secondary_metric
                gs.work_id = ((d << 40) | g) & MASK64
                gs.nn_score = 0
                gs.flags = ev.flags
                gs.feat = ev.feat
                evals += 1
                if (gs.flags & GFLAG_CLASSICAL) == 0 and gs.score_q16 >= EMIT_SCORE_MIN_Q16:
                    hits += 1
                xlo = (xlo ^ HC.splitmix64_mix(gs.sig_lo ^ (gs.score_q16 & MASK64) ^ gs.work_id)) & MASK64
                xhi = (xhi ^ HC.splitmix64_mix(gs.sig_hi ^ (gs.secondary_metric & MASK64) ^ (kind_id << 56))) & MASK64
        return (evals, hits, 0, xlo, xhi, 0, 0, 0)

    def step_batch(
        self,
        seed_u64: int,
        batch_seq: int,
        inner_iters: int,
        max_out_records: int,
    ) -> Tuple[Tuple[int, int, int, int, int, int, int, int], List[bytes]]:
        evals = 0
        hits = 0
        xlo = 0
        xhi = 0
        metric_a = 0
        metric_b = 0
        emitted: List[bytes] = []
        base_quota = calc_deme_quota(max_out_records, self.active_demes)

        for d in range(self.active_demes):
            dm = self.demes[d]
            kind_id = dm.kind_id
            deme_quota = base_quota
            if deme_quota == 0 and max_out_records > 0:
                rot_d = (d + (batch_seq & 511)) & 511
                while rot_d >= self.active_demes:
                    rot_d -= self.active_demes
                if rot_d < max_out_records:
                    deme_quota = 1
            q_cap = 1 if self.active_demes >= 64 else 2
            if deme_quota > q_cap:
                deme_quota = q_cap

            cand_emit_g: List[int] = []
            cand_emit_sc: List[int] = []

            gen0 = dm.gen_counter
            for it in range(inner_iters):
                gen = gen0 + it + 1
                ring_cnt = dm.ring_cnt

                # Phase A1 + A2: Mutate + Evaluate
                for g in range(HC.GENOMES_PER_DEME):
                    rng = HC.splitmix64_mix(seed_u64 ^ (d << 40) ^ (gen << 16) ^ g ^ 0x5354455043320001)
                    rng, rpa = HC.sm64_step(rng)
                    rng, rpb = HC.sm64_step(rng)
                    pa_i = rpa & 1023
                    pb_i = rpb & 1023
                    pa_g = dm.pop_cur[pa_i]
                    pb_g = dm.pop_cur[pb_i]
                    ea = -1000000000 if (pa_g.flags & GFLAG_CLASSICAL) else (pa_g.score_q16 + pa_g.nn_score)
                    eb = -1000000000 if (pb_g.flags & GFLAG_CLASSICAL) else (pb_g.score_q16 + pb_g.nn_score)
                    win_i = pb_i if (eb > ea or (eb == ea and pb_i < pa_i)) else pa_i
                    sec_i = pb_i if win_i == pa_i else pa_i
                    rng, r_sel = HC.sm64_step(rng)
                    if ring_cnt > 0 and (r_sel & 7) == 0:
                        cap_mask = (
                            1023 if ring_cnt >= 1024
                            else 255 if ring_cnt >= 256
                            else 63 if ring_cnt >= 64
                            else 15 if ring_cnt >= 16
                            else 3 if ring_cnt >= 4
                            else 0
                        )
                        e_idx = (r_sel >> 8) & cap_mask
                        child_p = mutate_genome_py(dm.elite_ring[e_idx], dm.pop_cur[sec_i], kind_id, rng)
                    else:
                        child_p = mutate_genome_py(dm.pop_cur[win_i], dm.pop_cur[sec_i], kind_id, rng)

                    ev = eval_candidate_exact(kind_id, child_p, self.const_c)
                    ng = dm.pop_next[g]
                    ng.payload_u64 = ev.payload_u64
                    ng.sig_lo = ev.sig_lo
                    ng.sig_hi = ev.sig_hi
                    ng.score_q16 = ev.score_q16
                    ng.secondary_metric = ev.secondary_metric
                    ng.work_id = ((d << 40) | ((gen & 0x3FFFFFFF) << 10) | g) & MASK64
                    ng.flags = ev.flags
                    ng.feat = ev.feat

                # Phase B: Exact WMMA 16->32->16 forward pass (Prover & Falsifier)
                fmat = np.array([g.feat for g in dm.pop_next], dtype=np.int64)
                p_out = dm.bank_p.forward_batch_1024(fmat)
                f_out = dm.bank_f.forward_batch_1024(fmat)
                for g in range(HC.GENOMES_PER_DEME):
                    diff = int(p_out[g]) - int(f_out[g])
                    nns = diff >> 2
                    dm.pop_next[g].nn_score = -4096 if nns < -4096 else (4096 if nns > 4096 else nns)
                metric_b += 512

                # Phase C: Reduction + Digest + Online Margin Weight Update
                g_best = 1024
                best_sc = -2000000000
                g_worst = 1024
                worst_sc = 2000000000
                for g in range(HC.GENOMES_PER_DEME):
                    ng = dm.pop_next[g]
                    is_cl = (ng.flags & GFLAG_CLASSICAL) != 0
                    sc = -1000000000 if is_cl else ng.score_q16
                    if (not is_cl) and (sc > best_sc or (sc == best_sc and g < g_best)):
                        best_sc = sc
                        g_best = g
                    if sc < worst_sc or (sc == worst_sc and g < g_worst):
                        worst_sc = sc
                        g_worst = g
                    if (not is_cl) and sc >= EMIT_SCORE_MIN_Q16:
                        hits += 1
                    xlo = (xlo ^ HC.splitmix64_mix(ng.sig_lo ^ (ng.score_q16 & MASK64) ^ (ng.nn_score & MASK32))) & MASK64
                    xhi = (xhi ^ HC.splitmix64_mix(ng.sig_hi ^ (ng.secondary_metric & MASK64) ^ ng.work_id)) & MASK64

                if g_best < HC.GENOMES_PER_DEME and g_worst < HC.GENOMES_PER_DEME and g_best != g_worst:
                    dm.bank_p.online_margin_update(dm.pop_next[g_best].feat, dm.pop_next[g_worst].feat, 2048)
                    dm.bank_f.online_margin_update(dm.pop_next[g_worst].feat, dm.pop_next[g_best].feat, 2048)
                    dm.wmma_updates += 1

                # Phase D: Novelty Archive + Champion Tracking
                if g_best < HC.GENOMES_PER_DEME and dm.pop_next[g_best].score_q16 >= EMIT_SCORE_MIN_Q16:
                    bg = dm.pop_next[g_best]
                    if dm.archive_insert(bg.sig_lo, bg.sig_hi):
                        bg.flags |= GFLAG_NOVEL
                        dm.archive_inserts += 1
                        metric_a += 1
                        rpos = dm.ring_cursor
                        dm.ring_cursor = 0 if (rpos + 1 >= HC.DEME_ELITE_RING_SLOTS) else (rpos + 1)
                        dm.elite_ring[rpos].copy_from(bg)
                        dm.ring_cnt += 1
                        if bg.score_q16 > dm.best_score:
                            dm.best_score = bg.score_q16
                        if deme_quota > 0:
                            if len(cand_emit_g) < deme_quota:
                                cand_emit_g.append(rpos)
                                cand_emit_sc.append(bg.score_q16)
                            else:
                                min_i = 0
                                min_s = cand_emit_sc[0]
                                for q in range(1, deme_quota):
                                    if cand_emit_sc[q] < min_s:
                                        min_s = cand_emit_sc[q]
                                        min_i = q
                                if bg.score_q16 > min_s:
                                    cand_emit_g[min_i] = rpos
                                    cand_emit_sc[min_i] = bg.score_q16

                # Phase E: Elitist Selection + Intra-Deme Cluster Migration
                for g in range(HC.GENOMES_PER_DEME):
                    dst_g = ((g + 128) & 1023) if ((gen & 3) == 0) else g
                    ng = dm.pop_next[g]
                    cg = dm.pop_cur[dst_g]
                    next_cl = (ng.flags & GFLAG_CLASSICAL) != 0
                    cur_cl = (cg.flags & GFLAG_CLASSICAL) != 0
                    e_next = ng.score_q16 + ng.nn_score
                    e_cur = cg.score_q16 + cg.nn_score
                    div_inject = (not next_cl) and ng.score_q16 > 0 and (((g ^ (gen & MASK32)) & 15) == 0)
                    if ((not next_cl) and (cur_cl or e_next >= e_cur)) or div_inject:
                        cg.copy_from(ng)

            dm.gen_counter = gen0 + inner_iters
            evals += HC.GENOMES_PER_DEME * inner_iters
            for rpos in cand_emit_g:
                if len(emitted) < max_out_records:
                    src = dm.elite_ring[rpos]
                    rec_b = HC.ST_R2_CANDIDATE_RECORD.pack(
                        seed_u64 & MASK64,
                        batch_seq & MASK64,
                        src.work_id & MASK64,
                        HC.R2_HUNT_ID_ALIEN,
                        kind_id,
                        src.score_q16,
                        src.secondary_metric,
                        src.sig_lo & MASK64,
                        src.sig_hi & MASK64,
                        *(v & MASK64 for v in src.payload_u64),
                    )
                    emitted.append(rec_b)

        return (evals, hits, len(emitted), xlo, xhi, metric_a, metric_b, 0), emitted


# ---------------------------------------------------------------------------
# Brief (< 5 s) Live RX 7900 XTX Bit-Exact Replay + 1.75 GiB Throughput Smoke
# ---------------------------------------------------------------------------

def _write_r2q_file(
    out_path: Path,
    *,
    slot_id: int,
    stream_idx: int,
    seed_u64: int,
    batch_seq: int,
    work_offset: int,
    kernel_wall_ns: int,
    dispatch_start_ns: int,
    dispatch_end_ns: int,
    hsaco_b3: bytes,
    stats_bytes: bytes,
    records_bytes: bytes,
    record_count: int,
) -> bytes:
    hdr = HC.ST_R2_QUEUE_FILE_HEADER.pack(
        HC.R2_QUEUE_FILE_MAGIC,
        HC.R2_HUNT_ID_ALIEN,
        slot_id,
        stream_idx,
        record_count,
        seed_u64 & MASK64,
        batch_seq & MASK64,
        work_offset & MASK64,
        kernel_wall_ns,
        dispatch_start_ns,
        dispatch_end_ns,
        hsaco_b3,
        0,
        0,
    )
    body = hdr + stats_bytes + records_bytes
    tail = GR.blake3_hash(body)
    full = body + tail
    out_path.parent.mkdir(parents=True, exist_ok=True)
    tmp = out_path.with_suffix(".tmp")
    tmp.write_bytes(full)
    os.replace(tmp, out_path)
    return tail


def run_gpu_smoke_test(
    *,
    hsaco_path: Path = HC.DEFAULT_HSACO_PATH,
    const_path: Path = HC.DEFAULT_CONST_PATH,
    queue_dir: Path = HC.DEFAULT_QUEUE_DIR,
    write_smoke_r2q: bool = True,
) -> Dict[str, Any]:
    const_c = HC.load_const_c(const_path)
    hsaco_b3 = GR.blake3_hash(hsaco_path.read_bytes())
    seed_u64 = 0xACFF8462B46A4094  # Bench-v3-Alpha Seed 0

    t_all0 = time.perf_counter_ns()

    with GR.GpuSlotLease(
        who="r2-hunt-c",
        what="Round-2 Hunt C <5s bit-exact GPU==CPU replay + 1.75 GiB smoke test",
        evidence="hunts_r2/hunt_c_alien/replay_hunt_c.py",
        max_wait_ms=15000,
    ) as lease:
        slot_id = lease.slot_idx
        runner = GR.HipModuleRunner(hsaco_path)
        try:
            d_const = runner.upload_bytes(const_c.raw_bytes)
            d_stats = runner.zeros(64)
            d_cfg = runner.zeros(128)

            # --- Part 1: Full-Arena Bit-Exact Replay (4 demes = 14 MiB, all 4 alien families) ---
            small_demes = 4
            small_arena_bytes = small_demes * HC.DEME_STRIDE_BYTES
            max_out_small = 16
            d_arena_small = runner.alloc(small_arena_bytes)
            d_out_small = runner.zeros(max_out_small * 256)

            def _upload_cfg(batch_seq: int, inner_iters: int, grid_blocks: int, block_threads: int, max_out: int, arena_b: int) -> None:
                cfg_b = HC.ST_R2_DISPATCH_CONFIG.pack(
                    HC.R2_ABI_MAGIC,
                    HC.R2_HUNT_ID_ALIEN,
                    slot_id,
                    seed_u64,
                    batch_seq,
                    0,
                    inner_iters,
                    grid_blocks,
                    block_threads,
                    max_out,
                    arena_b,
                    len(const_c.raw_bytes),
                    0,
                    0, 0, 0, 0,
                )
                buf = (ctypes.c_uint8 * 128).from_buffer_copy(cfg_b)
                runner._check(
                    runner.dll.hipMemcpyAsync(d_cfg, ctypes.byref(buf), 128, GR.HIP_MEMCPY_HOST_TO_DEVICE, runner.stream),
                    "cfg H2D",
                )
                runner.sync_stream()

            # 1a. r2_init_state on GPU (defer CPU replay until AFTER releasing GPU slot!)
            runner.memset_async(d_stats, 0, 64)
            _upload_cfg(0, 0, 4, 256, max_out_small, small_arena_bytes)
            runner.launch("r2_init_state", 4 * 256, [d_arena_small, d_const, d_cfg, d_stats], block_x=256)
            gpu_init_stats = HC.ST_R2_BATCH_STATS.unpack(runner.download_bytes(d_stats, 64))

            # 1b. r2_step_batch Batch 1 & Batch 2 on GPU
            gpu_step_raw: List[Tuple[int, bytes, bytes, int, int]] = []
            for bseq in (1, 2):
                runner.memset_async(d_stats, 0, 64)
                runner.memset_async(d_out_small, 0, max_out_small * 256)
                _upload_cfg(bseq, 2, 4, 256, max_out_small, small_arena_bytes)
                t0 = time.perf_counter_ns()
                runner.launch("r2_step_batch", 4 * 256, [d_arena_small, d_const, d_cfg, d_stats, d_out_small], block_x=256)
                t1 = time.perf_counter_ns()

                gpu_stats_b = runner.download_bytes(d_stats, 64)
                n_rec = HC.ST_R2_BATCH_STATS.unpack(gpu_stats_b)[2]
                gpu_recs_b = runner.download_bytes(d_out_small, n_rec * 256)
                gpu_step_raw.append((bseq, gpu_stats_b, gpu_recs_b, t0, t1))

            runner.free(d_arena_small)
            runner.free(d_out_small)

            # --- Part 2: Full 1,792 MiB (1.75 GiB, 512 demes = 524,288 genomes!) Throughput Benchmark ---
            full_arena_bytes = HC.NUM_DEMES_MAX * HC.DEME_STRIDE_BYTES  # 1,879,048,192 B = 1.75 GiB
            max_out_full = 512
            d_arena_full = runner.alloc(full_arena_bytes)
            d_out_full = runner.zeros(max_out_full * 256)

            runner.memset_async(d_stats, 0, 64)
            _upload_cfg(0, 0, 512, 256, max_out_full, full_arena_bytes)
            ti0 = time.perf_counter_ns()
            runner.launch("r2_init_state", 512 * 256, [d_arena_full, d_const, d_cfg, d_stats], block_x=256)
            ti1 = time.perf_counter_ns()
            full_init_stats = HC.ST_R2_BATCH_STATS.unpack(runner.download_bytes(d_stats, 64))
            assert full_init_stats[7] == 0 and full_init_stats[0] == 524288

            bench_iters = 8
            runner.memset_async(d_stats, 0, 64)
            runner.memset_async(d_out_full, 0, max_out_full * 256)
            _upload_cfg(100, bench_iters, 512, 256, max_out_full, full_arena_bytes)
            tb0 = time.perf_counter_ns()
            runner.launch("r2_step_batch", 512 * 256, [d_arena_full, d_const, d_cfg, d_stats, d_out_full], block_x=256)
            tb1 = time.perf_counter_ns()
            full_stats_b = runner.download_bytes(d_stats, 64)
            full_stats = HC.ST_R2_BATCH_STATS.unpack(full_stats_b)
            assert full_stats[7] == 0 and full_stats[0] == 524288 * bench_iters

            full_nrec = full_stats[2]
            full_recs_b = runner.download_bytes(d_out_full, full_nrec * 256)

            bench_wall_ns = max(1, tb1 - tb0)
            evals_per_sec = (full_stats[0] * 1_000_000_000) // bench_wall_ns
            wmma_ops_per_sec = (full_stats[6] * 1_000_000_000) // bench_wall_ns
            est_iters_350ms = max(1, (bench_iters * 350_000_000) // bench_wall_ns)
            peak_vram = runner.vram_pool.peak_bytes

            lease.set_outcome("completed", f"PASS gpu_smoke_only evals_s={evals_per_sec}")
        finally:
            runner.close()

    # GPU slot is now RELEASED! Run 100% bit-exact CPU replay offline.
    cpu = HuntCCpuReplay(const_c, small_arena_bytes)
    cpu_init_stats = cpu.init_state(seed_u64)
    if gpu_init_stats != cpu_init_stats:
        raise AssertionError(f"r2_init_state MISMATCH!\n  GPU={gpu_init_stats}\n  CPU={cpu_init_stats}")

    smoke_batches: List[Dict[str, Any]] = []
    for bseq, gpu_stats_b, gpu_recs_b, t0, t1 in gpu_step_raw:
        gpu_stats = HC.ST_R2_BATCH_STATS.unpack(gpu_stats_b)
        n_rec = gpu_stats[2]
        cpu_stats, cpu_recs = cpu.step_batch(seed_u64, bseq, 2, max_out_small)
        if gpu_stats != cpu_stats:
            raise AssertionError(f"r2_step_batch({bseq}) STATS MISMATCH!\n  GPU={gpu_stats}\n  CPU={cpu_stats}")
        gpu_list = [gpu_recs_b[i * 256 : (i + 1) * 256] for i in range(n_rec)]
        gpu_sorted = sorted(gpu_list, key=lambda b: struct.unpack_from("<Q", b, 16)[0])
        cpu_sorted = sorted(cpu_recs, key=lambda b: struct.unpack_from("<Q", b, 16)[0])
        if gpu_sorted != cpu_sorted:
            raise AssertionError(f"r2_step_batch({bseq}) RECORD BYTES MISMATCH! count={n_rec}")
        if write_smoke_r2q:
            qpath = queue_dir.joinpath(f"batch_{bseq:08d}_s0.r2q")
            _write_r2q_file(
                qpath,
                slot_id=slot_id,
                stream_idx=0,
                seed_u64=seed_u64,
                batch_seq=bseq,
                work_offset=0,
                kernel_wall_ns=t1 - t0,
                dispatch_start_ns=t0,
                dispatch_end_ns=t1,
                hsaco_b3=hsaco_b3,
                stats_bytes=gpu_stats_b,
                records_bytes=gpu_recs_b,
                record_count=n_rec,
            )
        smoke_batches.append({
            "batch_seq": bseq,
            "evals": gpu_stats[0],
            "hits": gpu_stats[1],
            "records_emitted": n_rec,
            "digest_xor_lo": f"{gpu_stats[3]:016x}",
            "digest_xor_hi": f"{gpu_stats[4]:016x}",
            "archive_inserts": gpu_stats[5],
            "wmma_ops": gpu_stats[6],
            "wall_ns": t1 - t0,
        })

    by_kind: Dict[int, int] = {1: 0, 2: 0, 3: 0, 4: 0}
    for i in range(full_nrec):
        unp = HC.ST_R2_CANDIDATE_RECORD.unpack_from(full_recs_b, i * 256)
        k_id, sc_q16, sec_m, s_lo, s_hi, pay = unp[4], unp[5], unp[6], unp[7], unp[8], unp[9:33]
        ev = eval_candidate_exact(k_id, pay, const_c)
        if ev.score_q16 != sc_q16 or ev.secondary_metric != sec_m or ev.sig_lo != s_lo or ev.sig_hi != s_hi:
            raise AssertionError(f"1.75GiB emitted record {i} (kind={k_id}) failed exact CPU replay!")
        if (ev.flags & GFLAG_CLASSICAL) != 0:
            raise AssertionError(f"1.75GiB emitted record {i} flagged classical on CPU replay!")
        by_kind[k_id] = by_kind.get(k_id, 0) + 1

    if write_smoke_r2q:
        qpath_full = queue_dir.joinpath("batch_00000100_s0.r2q")
        _write_r2q_file(
            qpath_full,
            slot_id=slot_id,
            stream_idx=0,
            seed_u64=seed_u64,
            batch_seq=100,
            work_offset=0,
            kernel_wall_ns=tb1 - tb0,
            dispatch_start_ns=tb0,
            dispatch_end_ns=tb1,
            hsaco_b3=hsaco_b3,
            stats_bytes=full_stats_b,
            records_bytes=full_recs_b,
            record_count=full_nrec,
        )

    total_wall_ns = time.perf_counter_ns() - t_all0
    return {
        "schema": "R2_HUNT_C_GPU_SMOKE_V1",
        "verdict": "PASS",
        "hsaco_blake3": hsaco_b3.hex(),
        "const_blake3": const_c.file_blake3.hex(),
        "bit_exact_init_stats": {
            "evals": gpu_init_stats[0],
            "hits": gpu_init_stats[1],
            "digest_xor_lo": f"{gpu_init_stats[3]:016x}",
            "digest_xor_hi": f"{gpu_init_stats[4]:016x}",
        },
        "bit_exact_step_batches": smoke_batches,
        "full_scale_1792mib": {
            "arena_bytes": full_arena_bytes,
            "live_genomes_per_stream": 524288,
            "live_genomes_dual_stream": 1048576,
            "peak_slot_vram_bytes": peak_vram,
            "init_wall_ns": ti1 - ti0,
            "bench_inner_iters": bench_iters,
            "bench_evals": full_stats[0],
            "bench_hits": full_stats[1],
            "bench_records_emitted": full_nrec,
            "bench_records_by_kind": {str(k): v for k, v in sorted(by_kind.items())},
            "bench_archive_inserts": full_stats[5],
            "bench_wmma_ops": full_stats[6],
            "bench_wall_ns": bench_wall_ns,
            "evals_per_sec": evals_per_sec,
            "wmma_ops_per_sec": wmma_ops_per_sec,
            "est_inner_iters_for_350ms": est_iters_350ms,
            "digest_xor_lo": f"{full_stats[3]:016x}",
            "digest_xor_hi": f"{full_stats[4]:016x}",
        },
        "total_smoke_wall_ns": total_wall_ns,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Bit-exact CPU replay & GPU smoke test for Round-2 Hunt C")
    parser.add_argument("--smoke-gpu", action="store_true", help="Run brief (<5s) GPU==CPU bit-exact replay + 1.75 GiB smoke test")
    parser.add_argument("--no-write-r2q", action="store_true", help="Do not emit smoke .r2q files to queue")
    parser.add_argument("--hsaco", type=Path, default=HC.DEFAULT_HSACO_PATH)
    parser.add_argument("--const", type=Path, default=HC.DEFAULT_CONST_PATH)
    parser.add_argument("--queue-dir", type=Path, default=HC.DEFAULT_QUEUE_DIR)
    args = parser.parse_args(argv)

    if args.smoke_gpu:
        res = run_gpu_smoke_test(
            hsaco_path=args.hsaco,
            const_path=args.const,
            queue_dir=args.queue_dir,
            write_smoke_r2q=(not args.no_write_r2q),
        )
        print(json.dumps(res, indent=2, sort_keys=True))
        return 0

    # CPU-only self-test (no GPU needed)
    const_c = HC.load_const_c(args.const)
    cpu = HuntCCpuReplay(const_c, 4 * HC.DEME_STRIDE_BYTES)
    st0 = cpu.init_state(0xACFF8462B46A4094)
    st1, recs = cpu.step_batch(0xACFF8462B46A4094, 1, 1, 16)
    print(f"[replay_hunt_c CPU-only] OK init_evals={st0[0]} step_evals={st1[0]} recs={len(recs)} wmma_ops={st1[6]}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
