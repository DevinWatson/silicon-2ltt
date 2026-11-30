"""100% Bit-Exact Pure-Integer CPU Reference Replay & Witness Verifier for Round-2 Track A (`hunt_a_pvsnp`).

Mirrors `hunts_r2/hunt_a_pvsnp/r2_hunt_a_pvsnp.hip` (`r2_init_state` and `r2_step_batch`)
bit-for-bit in pure integer arithmetic (ZERO floats, ZERO `/` float division, ZERO `pow`
with dynamic/negative exponents, ZERO `time.perf_counter()`).

Also provides:
  * `verify_candidate_record(rec, const_data)` for independent witness re-verification in `cert_hunt_a.py`;
  * `read_and_verify_r2q_file(path)` / `write_r2q_file(...)` matching `hunts_r2/native/r2_abi.h`;
  * `--smoke-test`: brief (< 5 s) single-slot live RX 7900 XTX bit-exact GPU==CPU replay
    plus 1.75 GiB (14.68M-slot) throughput benchmark via `gpu_runtime.GpuSlotLease`.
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
from hunts_r2.hunt_a_pvsnp.build_const_a import (  # noqa: E402
    CONST_TOTAL_BYTES,
    DEFAULT_CONST_BIN,
    parse_hunt_a_const,
)

# Frozen R2_ABI_V1 constants (must match hunts_r2/native/r2_abi.h verbatim)
R2_ABI_MAGIC: int = 0x3156494241325200
R2_QUEUE_FILE_MAGIC: int = 0x3156513252424200
R2_HUNT_ID_PVSNP: int = 1
R2_PAYLOAD_U64_COUNT: int = 24

DEFAULT_HSACO_PATH: Path = Path(r"E:\math-big-bang-v2\hunts_r2\hsaco\r2_hunt_a_pvsnp.hsaco")
DEFAULT_SMOKE_DIR: Path = Path(r"E:\math-big-bang-v2\hunts_r2\cert\hunt_a\smoke_queue")

MASK16: int = 0xFFFF
MASK32: int = 0xFFFFFFFF
MASK64: int = 0xFFFFFFFFFFFFFFFF

_B2_OPS: Tuple[int, ...] = (1, 2, 4, 6, 7, 8, 9, 11, 13, 14)
_U2_OPS: Tuple[int, ...] = (1, 2, 4, 7, 8, 11, 13, 14)


# ---------------------------------------------------------------------------
# Pure-Integer Helpers Matching `r2_hunt_a_pvsnp.hip` Bit-for-Bit
# ---------------------------------------------------------------------------

def _s16(x: int) -> int:
    v = x & 0xFFFF
    return v - 0x10000 if (v & 0x8000) else v


def _s32(x: int) -> int:
    v = x & 0xFFFFFFFF
    return v - 0x100000000 if (v & 0x80000000) else v


def _sm64_mix(z: int) -> int:
    z &= MASK64
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
    return (z ^ (z >> 31)) & MASK64


def _sm64_next(st: int) -> Tuple[int, int]:
    st = (st + 0x9E3779B97F4A7C15) & MASK64
    return st, _sm64_mix(st)


def _mod_small(x: int, m: int) -> int:
    if m <= 1:
        return 0
    r = x & 255
    for bit in range(7, -1, -1):
        sub = m << bit
        if r >= sub:
            r -= sub
    return r


def _mod_u64(x: int, m: int) -> int:
    if m <= 1:
        return 0
    return (x & MASK64) % (m & MASK64)


def _pick_b2_op(r: int) -> int:
    return _B2_OPS[_mod_small(r & 255, 10)]


def _pick_u2_op(r: int) -> int:
    return _U2_OPS[r & 7]


def _pick_op_for_basis(basis_id: int, r: int) -> int:
    return _pick_u2_op(r) if basis_id == 1 else _pick_b2_op(r)


def _is_xor_op(op: int) -> int:
    m = op & 15
    return 1 if (m == 6 or m == 9) else 0


def _gen_random_gate(nv: int, g_idx: int, basis_id: int, draw: int) -> int:
    avail = nv + g_idx
    u = _mod_small(draw & 255, avail)
    v_raw = _mod_small((draw >> 8) & 255, avail - 1)
    v = (v_raw + 1) if v_raw >= u else v_raw
    if u > v:
        u, v = v, u
    op = _pick_op_for_basis(basis_id, (draw >> 16) & 255)
    return (op & 15) | ((u & 63) << 4) | ((v & 63) << 10)


def _eval_b2_u16(op: int, a: int, b: int) -> int:
    na = (~a) & MASK16
    nb = (~b) & MASK16
    r = 0
    if op & 1:
        r |= na & nb
    if op & 2:
        r |= na & b
    if op & 4:
        r |= a & nb
    if op & 8:
        r |= a & b
    return r & MASK16


def _eval_wire_u16(w: int, nv: int, chunk_id: int, g_vals: Sequence[int]) -> int:
    if w < nv:
        if w == 0:
            return 0xAAAA
        if w == 1:
            return 0xCCCC
        if w == 2:
            return 0xF0F0
        if w == 3:
            return 0xFF00
        if w == 4:
            return 0xFFFF if (chunk_id & 1) else 0
        if w == 5:
            return 0xFFFF if (chunk_id & 2) else 0
        if w == 6:
            return 0xFFFF if (chunk_id & 4) else 0
        return 0xFFFF if (chunk_id & 8) else 0
    return g_vals[w - nv]


def eval_circuit_chunk16(nv: int, ng: int, chunk_id: int, gates_u16: Sequence[int]) -> int:
    g_vals = [0] * ng
    last_val = 0
    for g in range(ng):
        pk = gates_u16[g]
        op = pk & 15
        u = (pk >> 4) & 63
        v = (pk >> 10) & 63
        a = _eval_wire_u16(u, nv, chunk_id, g_vals)
        b = _eval_wire_u16(v, nv, chunk_id, g_vals)
        last_val = _eval_b2_u16(op, a, b)
        g_vals[g] = last_val
    return last_val


def eval_circuit_tt64(ng: int, gates_u16: Sequence[int]) -> int:
    tt = 0
    for c in range(4):
        v = eval_circuit_chunk16(6, ng, c, gates_u16)
        tt |= v << (c << 4)
    return tt & MASK64


def count_active_gates(nv: int, ng: int, gates_u16: Sequence[int]) -> int:
    live = 1 << (ng - 1)
    for g in range(ng - 1, -1, -1):
        if (live >> g) & 1:
            pk = gates_u16[g]
            u = (pk >> 4) & 63
            v = (pk >> 10) & 63
            if u >= nv:
                live |= 1 << (u - nv)
            if v >= nv:
                live |= 1 << (v - nv)
    return live.bit_count()


def best_1v_elim(nv: int, ng: int, gates_u16: Sequence[int]) -> int:
    best_e = 0
    for vi in range(nv):
        for bval in (0, 1):
            cm = 1 << vi
            vm = (1 << vi) if bval else 0
            ec = 0
            for g in range(ng):
                pk = gates_u16[g]
                op = pk & 15
                u = (pk >> 4) & 63
                v = (pk >> 10) & 63
                cu = (cm >> u) & 1
                cv = (cm >> v) & 1
                vu = (vm >> u) & 1
                vv = (vm >> v) & 1
                gw = nv + g
                if cu and cv:
                    ec += 1
                    cm |= 1 << gw
                    if (op >> ((vu << 1) | vv)) & 1:
                        vm |= 1 << gw
                elif cu:
                    ec += 1
                    b0 = (op >> (vu << 1)) & 1
                    b1 = (op >> ((vu << 1) | 1)) & 1
                    if b0 == b1:
                        cm |= 1 << gw
                        if b0:
                            vm |= 1 << gw
                elif cv:
                    ec += 1
                    b0 = (op >> vv) & 1
                    b1 = (op >> (2 | vv)) & 1
                    if b0 == b1:
                        cm |= 1 << gw
                        if b0:
                            vm |= 1 << gw
            if ec > best_e:
                best_e = ec
    return best_e


def _eval_ge_bench_elim(
    topo: Dict[str, Any],
    fixed_var_mask: int,
    fixed_val_mask: int,
    sub_var: int,
    rep_var: int,
    sub_flip: int,
) -> int:
    nv = topo["n_vars"]
    ng = topo["n_gates"]
    gates = topo["gates"]
    const_mask = fixed_var_mask
    val_mask = fixed_val_mask
    alias_mask = 0
    alias_neg = 0
    if sub_var < nv and rep_var < nv and ((const_mask >> rep_var) & 1) == 0:
        alias_mask = (1 << rep_var) | (1 << sub_var)
        if sub_flip & 1:
            alias_neg = 1 << sub_var
    elim_cnt = 0
    rem_xor = 0
    seen1 = 0
    seen2 = 0

    for g in range(ng):
        pk = gates[g]
        op = pk & 15
        u = (pk >> 4) & 31
        v = (pk >> 10) & 31
        cu = (const_mask >> u) & 1
        cv = (const_mask >> v) & 1
        vu = (val_mask >> u) & 1
        vv = (val_mask >> v) & 1
        au = (alias_mask >> u) & 1
        av = (alias_mask >> v) & 1
        gw = nv + g
        if cu and cv:
            elim_cnt += 1
            const_mask |= 1 << gw
            if (op >> ((vu << 1) | vv)) & 1:
                val_mask |= 1 << gw
        elif cu:
            elim_cnt += 1
            b0 = (op >> (vu << 1)) & 1
            b1 = (op >> ((vu << 1) | 1)) & 1
            if b0 == b1:
                const_mask |= 1 << gw
                if b0:
                    val_mask |= 1 << gw
            elif av:
                alias_mask |= 1 << gw
                if (((alias_neg >> v) & 1) ^ (b0 & 1)) != 0:
                    alias_neg |= 1 << gw
        elif cv:
            elim_cnt += 1
            b0 = (op >> vv) & 1
            b1 = (op >> (2 | vv)) & 1
            if b0 == b1:
                const_mask |= 1 << gw
                if b0:
                    val_mask |= 1 << gw
            elif au:
                alias_mask |= 1 << gw
                if (((alias_neg >> u) & 1) ^ (b0 & 1)) != 0:
                    alias_neg |= 1 << gw
        elif au and av:
            elim_cnt += 1
            nu = (alias_neg >> u) & 1
            nvb = (alias_neg >> v) & 1
            o0 = (op >> ((nu << 1) | nvb)) & 1
            o1 = (op >> (((nu ^ 1) << 1) | (nvb ^ 1))) & 1
            if o0 == o1:
                const_mask |= 1 << gw
                if o0:
                    val_mask |= 1 << gw
            else:
                alias_mask |= 1 << gw
                if o0:
                    alias_neg |= 1 << gw
        else:
            ru = rep_var if au else u
            rv = rep_var if av else v
            if seen1 & (1 << ru):
                seen2 |= 1 << ru
            seen1 |= 1 << ru
            if seen1 & (1 << rv):
                seen2 |= 1 << rv
            seen1 |= 1 << rv
            if _is_xor_op(op):
                rem_xor += 1

    var_mask = (1 << nv) - 1
    deg1_vars = ((seen1 & (~seen2)) & var_mask).bit_count()
    deg2_vars = (seen2 & var_mask).bit_count()
    bundle_g = (seen2 & ((~var_mask) & MASK32)).bit_count()
    return (
        (elim_cnt & 0x3F)
        | ((deg1_vars & 0x3F) << 6)
        | ((deg2_vars & 0x3F) << 12)
        | ((rem_xor & 0x3F) << 18)
        | ((bundle_g & 0x3F) << 24)
    )


def score_ge_topo_q16(
    topo: Dict[str, Any],
    basis_id: int,
    w_deg1: int,
    w_deg2: int,
    w_xor: int,
    w_bundle: int,
) -> int:
    base_pk = _eval_ge_bench_elim(topo, 0, 0, 16, 0, 0)
    b_d1 = (base_pk >> 6) & 0x3F
    b_d2 = (base_pk >> 12) & 0x3F
    b_xr = (base_pk >> 18) & 0x3F
    b_bn = (base_pk >> 24) & 0x3F
    ng = topo["n_gates"]
    nv = topo["n_vars"]
    phi0 = 16 * ng + w_deg1 * b_d1 + w_deg2 * b_d2 + w_xor * b_xr + w_bundle * b_bn

    best_q16 = -1048576
    for vi in range(nv):
        for bv in (0, 1):
            r = _eval_ge_bench_elim(topo, 1 << vi, (1 << vi) if bv else 0, 16, 0, 0)
            rem_g = ng - (r & 0x3F)
            phi1 = (
                16 * rem_g
                + w_deg1 * ((r >> 6) & 0x3F)
                + w_deg2 * ((r >> 12) & 0x3F)
                + w_xor * ((r >> 18) & 0x3F)
                + w_bundle * ((r >> 24) & 0x3F)
            )
            sq16 = (phi0 - phi1) * 4096
            if sq16 > best_q16:
                best_q16 = sq16

    p0 = topo["gates"][0]
    u0 = (p0 >> 4) & 31
    v0 = (p0 >> 10) & 31
    if u0 < nv and v0 < nv and u0 != v0:
        pm = (1 << u0) | (1 << v0)
        for ab in range(4):
            vm = ((1 << u0) if (ab & 1) else 0) | ((1 << v0) if ((ab >> 1) & 1) else 0)
            r2 = _eval_ge_bench_elim(topo, pm, vm, 16, 0, 0)
            rem_g = ng - (r2 & 0x3F)
            phi1 = (
                16 * rem_g
                + w_deg1 * ((r2 >> 6) & 0x3F)
                + w_deg2 * ((r2 >> 12) & 0x3F)
                + w_xor * ((r2 >> 18) & 0x3F)
                + w_bundle * ((r2 >> 24) & 0x3F)
            )
            sq16 = (phi0 - phi1) * 2048
            if sq16 > best_q16:
                best_q16 = sq16
        if basis_id == 0:
            for c in (0, 1):
                ra = _eval_ge_bench_elim(topo, 0, 0, v0, u0, c)
                rem_g = ng - (ra & 0x3F)
                phi1 = (
                    16 * rem_g
                    + w_deg1 * ((ra >> 6) & 0x3F)
                    + w_deg2 * ((ra >> 12) & 0x3F)
                    + w_xor * ((ra >> 18) & 0x3F)
                    + w_bundle * ((ra >> 24) & 0x3F)
                )
                sq16 = (phi0 - phi1) * 4096
                if sq16 > best_q16:
                    best_q16 = sq16
    vmax = 0
    if w_deg1 > vmax:
        vmax = w_deg1
    if w_deg2 > vmax:
        vmax = w_deg2
    return best_q16 - (vmax * 4096)


def eval_tensor_err(tgt: Dict[str, Any], triples: Sequence[int]) -> int:
    err = 0
    dim_c = tgt["dim_c"]
    slo = tgt["slice_lo"]
    shi = tgt["slice_hi"]
    for c in range(dim_c):
        alo = slo[c] & MASK64
        ahi = shi[c] & 0x1FFFF
        for t in range(24):
            tr = triples[t]
            if (tr & (1 << 27)) == 0:
                continue
            w = (tr >> 18) & 0x1FF
            if ((w >> c) & 1) == 0:
                continue
            u = tr & 0x1FF
            v = (tr >> 9) & 0x1FF
            for ai in range(9):
                if (u >> ai) & 1:
                    sh = ai * 9
                    if sh < 64:
                        alo ^= (v << sh) & MASK64
                        if sh + 9 > 64:
                            ahi ^= v >> (64 - sh)
                    else:
                        ahi ^= v << (sh - 64)
        err += (alo & MASK64).bit_count() + (ahi & 0x1FFFF).bit_count()
    return err


def _count_active_triples(triples: Sequence[int]) -> int:
    return sum(1 for tr in triples if (tr >> 27) & 1)


def _hash_triples(triples: Sequence[int]) -> int:
    h = 0x54454E534F5232
    for tr in triples:
        if (tr >> 27) & 1:
            h ^= _sm64_mix(tr & 0x0FFFFFFF)
    return h & MASK64


def _gf2_flip_and_reduce_step(triples: List[int], rng: int) -> Tuple[int, int]:
    rng, draw = _sm64_next(rng)
    start = _mod_small(draw & 255, 24)
    mode_pref = (draw >> 8) & 3

    idx_i = 24
    for k in range(24):
        cand = start + k
        if cand >= 24:
            cand -= 24
        if (triples[cand] >> 27) & 1:
            idx_i = cand
            break
    if idx_i >= 24:
        return 0, rng

    ti = triples[idx_i]
    ui = ti & 0x1FF
    vi = (ti >> 9) & 0x1FF
    wi = (ti >> 18) & 0x1FF

    j_start = _mod_small((draw >> 16) & 255, 24)
    idx_j = 24
    match_kind = 0
    for k in range(24):
        cand = j_start + k
        if cand >= 24:
            cand -= 24
        if cand == idx_i:
            continue
        tj = triples[cand]
        if ((tj >> 27) & 1) == 0:
            continue
        uj = tj & 0x1FF
        vj = (tj >> 9) & 0x1FF
        wj = (tj >> 18) & 0x1FF
        if (mode_pref == 0 or mode_pref == 3) and ui == uj:
            idx_j = cand
            match_kind = 1
            break
        if (mode_pref == 1 or mode_pref == 3) and vi == vj:
            idx_j = cand
            match_kind = 2
            break
        if (mode_pref == 2 or mode_pref == 3) and wi == wj:
            idx_j = cand
            match_kind = 3
            break

    if idx_j >= 24 and mode_pref < 3:
        for k in range(24):
            cand = j_start + k
            if cand >= 24:
                cand -= 24
            if cand == idx_i:
                continue
            tj = triples[cand]
            if ((tj >> 27) & 1) == 0:
                continue
            uj = tj & 0x1FF
            vj = (tj >> 9) & 0x1FF
            wj = (tj >> 18) & 0x1FF
            if ui == uj:
                idx_j = cand
                match_kind = 1
                break
            if vi == vj:
                idx_j = cand
                match_kind = 2
                break
            if wi == wj:
                idx_j = cand
                match_kind = 3
                break

    if idx_j < 24:
        tj = triples[idx_j]
        uj = tj & 0x1FF
        vj = (tj >> 9) & 0x1FF
        wj = (tj >> 18) & 0x1FF

        if match_kind == 1:
            if (draw >> 24) & 1:
                vi ^= vj
                wj ^= wi
            else:
                vj ^= vi
                wi ^= wj
        elif match_kind == 2:
            if (draw >> 24) & 1:
                ui ^= uj
                wj ^= wi
            else:
                uj ^= ui
                wi ^= wj
        else:
            if (draw >> 24) & 1:
                ui ^= uj
                vj ^= vi
            else:
                uj ^= ui
                vi ^= vj

        act_i = 1 if (ui != 0 and vi != 0 and wi != 0) else 0
        act_j = 1 if (uj != 0 and vj != 0 and wj != 0) else 0
        triples[idx_i] = (ui | (vi << 9) | (wi << 18) | (1 << 27)) if act_i else 0
        triples[idx_j] = (uj | (vj << 9) | (wj << 18) | (1 << 27)) if act_j else 0

        reduced = 1 if (act_i == 0 or act_j == 0) else 0
        for p_idx in range(2):
            m_idx = idx_i if p_idx == 0 else idx_j
            tm = triples[m_idx]
            if ((tm >> 27) & 1) == 0:
                continue
            um = tm & 0x1FF
            vm = (tm >> 9) & 0x1FF
            wm = (tm >> 18) & 0x1FF
            for k in range(24):
                if k == m_idx:
                    continue
                tk = triples[k]
                if ((tk >> 27) & 1) == 0:
                    continue
                uk = tk & 0x1FF
                vk = (tk >> 9) & 0x1FF
                wk = (tk >> 18) & 0x1FF
                if um == uk and vm == vk:
                    wk ^= wm
                    triples[m_idx] = 0
                    triples[k] = (uk | (vk << 9) | (wk << 18) | (1 << 27)) if wk != 0 else 0
                    reduced = 1
                    break
                if um == uk and wm == wk:
                    vk ^= vm
                    triples[m_idx] = 0
                    triples[k] = (uk | (vk << 9) | (wk << 18) | (1 << 27)) if vk != 0 else 0
                    reduced = 1
                    break
                if vm == vk and wm == wk:
                    uk ^= um
                    triples[m_idx] = 0
                    triples[k] = (uk | (vk << 9) | (wk << 18) | (1 << 27)) if uk != 0 else 0
                    reduced = 1
                    break
        return reduced, rng

    if ((draw >> 28) & 7) == 0 and ui.bit_count() >= 2:
        free_idx = 24
        for k in range(24):
            if ((triples[k] >> 27) & 1) == 0:
                free_idx = k
                break
        if free_idx < 24:
            low_bit = ui & (-ui)
            rem_u = ui ^ low_bit
            if rem_u != 0:
                triples[idx_i] = rem_u | (vi << 9) | (wi << 18) | (1 << 27)
                triples[free_idx] = low_bit | (vi << 9) | (wi << 18) | (1 << 27)
    return 0, rng


def anf_transform_6(tt: int) -> int:
    tt &= MASK64
    tt ^= ((tt & 0x5555555555555555) << 1) & MASK64
    tt ^= ((tt & 0x3333333333333333) << 2) & MASK64
    tt ^= ((tt & 0x0F0F0F0F0F0F0F0F) << 4) & MASK64
    tt ^= ((tt & 0x00FF00FF00FF00FF) << 8) & MASK64
    tt ^= ((tt & 0x0000FFFF0000FFFF) << 16) & MASK64
    tt ^= ((tt & 0x00000000FFFFFFFF) << 32) & MASK64
    return tt & MASK64


def eval_rr97_pred(theta: int, tt: int) -> int:
    anf = anf_transform_6(tt)
    min_deg = theta & 7
    min_hi_wt = (theta >> 3) & 63
    min_inf2 = (theta >> 9) & 127
    max_dbias = (theta >> 16) & 63
    min_anf_wt = (theta >> 22) & 63
    clause_mask = (theta >> 28) & 15
    max_deg = (theta >> 32) & 7
    min_wt_lo = (theta >> 36) & 63
    max_wt_hi = (theta >> 42) & 63

    if anf & 0x8000000000000000:
        deg = 6
    elif anf & 0xE880800080000000:
        deg = 5
    elif anf & 0xFEE8E880E8808000:
        deg = 4
    elif anf & 0xFFFEFEE8FEE8E880:
        deg = 3
    elif anf & 0xFFFFFFFEFFFEFEE8:
        deg = 2
    elif anf & 0xFFFFFFFFFFFFFFFE:
        deg = 1
    else:
        deg = 0

    if deg < min_deg or deg > max_deg:
        return 0
    wt = (tt & MASK64).bit_count()
    if wt < min_wt_lo or wt > max_wt_hi:
        return 0
    if clause_mask & 1:
        if (anf & 0xFEE8E880E8808000).bit_count() < min_hi_wt:
            return 0
    if clause_mask & 2:
        if anf.bit_count() < min_anf_wt:
            return 0
    if clause_mask & 12:
        tot_inf = 0
        mb = 0
        shifts = (
            (((tt & 0x5555555555555555) << 1) | ((tt >> 1) & 0x5555555555555555)) & MASK64,
            (((tt & 0x3333333333333333) << 2) | ((tt >> 2) & 0x3333333333333333)) & MASK64,
            (((tt & 0x0F0F0F0F0F0F0F0F) << 4) | ((tt >> 4) & 0x0F0F0F0F0F0F0F0F)) & MASK64,
            (((tt & 0x00FF00FF00FF00FF) << 8) | ((tt >> 8) & 0x00FF00FF00FF00FF)) & MASK64,
            (((tt & 0x0000FFFF0000FFFF) << 16) | ((tt >> 16) & 0x0000FFFF0000FFFF)) & MASK64,
            (((tt << 32) | (tt >> 32)) & MASK64),
        )
        for sh in shifts:
            ii = (tt ^ sh).bit_count()
            tot_inf += ii
            bi = (ii - 32) if ii >= 32 else (32 - ii)
            if bi > mb:
                mb = bi
        if (clause_mask & 4) and ((tot_inf >> 1) < min_inf2):
            return 0
        if (clause_mask & 8) and (mb > max_dbias):
            return 0
    return 1


def _sanitize_rr97_theta(raw: int) -> int:
    min_deg = 2 + _mod_small(raw & 255, 5)
    max_deg = min_deg + _mod_small((raw >> 32) & 255, 7 - min_deg)
    min_hi = _mod_small((raw >> 3) & 255, 20)
    min_inf = 64 + ((raw >> 9) & 63)
    max_db = 4 + _mod_small((raw >> 16) & 255, 25)
    min_awt = 12 + _mod_small((raw >> 22) & 255, 32)
    cmask = ((raw >> 28) & 15) | 5
    wt_lo = 16 + ((raw >> 36) & 15)
    wt_hi = 32 + ((raw >> 42) & 15)
    return (
        min_deg
        | (min_hi << 3)
        | (min_inf << 9)
        | (max_db << 16)
        | (min_awt << 22)
        | (cmask << 28)
        | (max_deg << 32)
        | (wt_lo << 36)
        | (wt_hi << 42)
    ) & MASK64


# ---------------------------------------------------------------------------
# Packing Helpers for R2ArenaSlotA (128 B), R2DispatchConfig (128 B), etc.
# ---------------------------------------------------------------------------

def _words_to_gates_u16(words: Sequence[int], ng: int) -> List[int]:
    gates = [0] * ng
    for g in range(ng):
        w = words[g >> 1]
        gates[g] = (w >> ((g & 1) << 4)) & MASK16
    return gates


def _gates_u16_to_words(gates: Sequence[int], n_words: int) -> List[int]:
    words = [0] * n_words
    for g, val in enumerate(gates):
        wi = g >> 1
        if g & 1:
            words[wi] = (words[wi] & 0x0000FFFF) | ((val & MASK16) << 16)
        else:
            words[wi] = (words[wi] & 0xFFFF0000) | (val & MASK16)
    return words


def pack_dispatch_config(cfg: Dict[str, Any]) -> bytes:
    return struct.pack(
        "<QIIQQQIIIIQQQ4Q16x",
        int(cfg.get("abi_magic", R2_ABI_MAGIC)) & MASK64,
        int(cfg.get("hunt_id", R2_HUNT_ID_PVSNP)) & MASK32,
        int(cfg.get("slot_id", 0)) & MASK32,
        int(cfg["seed_u64"]) & MASK64,
        int(cfg.get("batch_seq", 0)) & MASK64,
        int(cfg.get("work_offset", 0)) & MASK64,
        int(cfg.get("inner_iters", 64)) & MASK32,
        int(cfg["grid_blocks"]) & MASK32,
        int(cfg["block_threads"]) & MASK32,
        int(cfg.get("max_out_records", 1024)) & MASK32,
        int(cfg["arena_bytes"]) & MASK64,
        int(cfg.get("const_bytes", CONST_TOTAL_BYTES)) & MASK64,
        int(cfg.get("aux_flags", 0)) & MASK64,
        0,
        0,
        0,
        0,
    )


def unpack_batch_stats(raw: bytes) -> Dict[str, int]:
    vals = struct.unpack_from("<8Q", raw, 0)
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
        st["evals_completed"] & MASK64,
        st["hits_total"] & MASK64,
        st["records_emitted"] & MASK64,
        st["digest_xor_lo"] & MASK64,
        st["digest_xor_hi"] & MASK64,
        st["metric_a"] & MASK64,
        st["metric_b"] & MASK64,
        st["error_code"] & MASK64,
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
    payload = rec["payload_u64"]
    assert len(payload) == R2_PAYLOAD_U64_COUNT
    return struct.pack(
        "<QQQIIqqQQ24Q",
        rec["seed_u64"] & MASK64,
        rec["batch_seq"] & MASK64,
        rec["work_id"] & MASK64,
        rec["hunt_id"] & MASK32,
        rec["kind_id"] & MASK32,
        int(rec["score_q16"]),
        int(rec["secondary_metric"]),
        rec["sig_lo"] & MASK64,
        rec["sig_hi"] & MASK64,
        *[int(x) & MASK64 for x in payload],
    )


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
    """Write atomic R2_ABI_V1 `.r2q` queue file with trailing 32-byte official BLAKE3-256."""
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
        0,
        0,
    )
    assert len(hdr) == 128
    body = bytearray(hdr)
    body.extend(pack_batch_stats(stats))
    for rec in records:
        body.extend(pack_candidate_record(rec))
    digest = GR.blake3_hash(bytes(body))
    body.extend(digest)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    tmp_path = out_path.with_suffix(".r2q.tmp")
    tmp_path.write_bytes(bytes(body))
    os.replace(tmp_path, out_path)
    return digest


def read_and_verify_r2q_file(path: Path) -> Dict[str, Any]:
    """Read and BLAKE3-verify one `.r2q` queue file matching `r2_abi.h`."""
    raw = path.read_bytes()
    if len(raw) < 128 + 64 + 32:
        raise ValueError(f"Truncated .r2q file ({len(raw)} B): {path}")
    got_digest = raw[-32:]
    exp_digest = GR.blake3_hash(raw[:-32])
    if got_digest != exp_digest:
        raise ValueError(f"BLAKE3 mismatch in {path}: got={got_digest.hex()} exp={exp_digest.hex()}")

    vals = struct.unpack_from("<QIIIIQQQQQQ32s2Q8x", raw, 0)
    if vals[0] != R2_QUEUE_FILE_MAGIC:
        raise ValueError(f"Bad R2_QUEUE_FILE_MAGIC {vals[0]:#x} in {path}")
    rec_cnt = vals[4]
    exp_len = 128 + 64 + rec_cnt * 256 + 32
    if len(raw) != exp_len:
        raise ValueError(f"Length mismatch in {path}: len={len(raw)} expected={exp_len}")

    stats = unpack_batch_stats(raw[128:192])
    records = [unpack_candidate_record(raw, 192 + i * 256) for i in range(rec_cnt)]
    return {
        "path": str(path),
        "blake3": exp_digest.hex(),
        "header": {
            "hunt_id": vals[1],
            "slot_id": vals[2],
            "stream_idx": vals[3],
            "record_count": rec_cnt,
            "seed_u64": vals[5],
            "batch_seq": vals[6],
            "work_offset": vals[7],
            "kernel_wall_ns": vals[8],
            "dispatch_start_ns": vals[9],
            "dispatch_end_ns": vals[10],
            "hsaco_blake3": vals[11].hex(),
        },
        "stats": stats,
        "records": records,
    }


def _pack_slot(rng: int, meta0: int, meta1: int, best_sig: int, extra: int, words: Sequence[int]) -> bytes:
    assert len(words) == 24
    return struct.pack(
        "<QIIQQ24I",
        rng & MASK64,
        meta0 & MASK32,
        meta1 & MASK32,
        best_sig & MASK64,
        extra & MASK64,
        *[w & MASK32 for w in words],
    )


def _unpack_slot(buf: bytes, slot_idx: int) -> Tuple[int, int, int, int, int, List[int]]:
    vals = struct.unpack_from("<QIIQQ24I", buf, slot_idx * 128)
    return vals[0], vals[1], vals[2], vals[3], vals[4], list(vals[5:29])


# ---------------------------------------------------------------------------
# 100% Bit-Exact CPU Mirrors of `r2_init_state` & `r2_step_batch`
# ---------------------------------------------------------------------------

def cpu_init_state(
    const_data: Dict[str, Any],
    cfg: Dict[str, Any],
) -> Tuple[bytes, Dict[str, int]]:
    """Bit-exact CPU mirror of `r2_init_state`."""
    num_slots = int(cfg["arena_bytes"]) >> 7
    seed_u64 = int(cfg["seed_u64"]) & MASK64
    out_arena = bytearray(num_slots * 128)

    k1 = const_data["k1"]
    k2 = const_data["k2"]
    k3 = const_data["k3"]
    k4 = const_data["k4"]

    evals = 0
    xlo = 0
    xhi = 0

    for s in range(num_slots):
        rng = GR.sg3_rng_seed(seed_u64, 0, 1, s)
        kind_idx = s & 3
        words = [0] * 24
        meta0 = kind_idx
        meta1 = 0
        best_sig = 0
        extra = 0

        if kind_idx == 0:
            tidx = (s >> 2) & 15
            ng = 24
            gates = [0] * ng
            for g in range(ng):
                rng, d = _sm64_next(rng)
                gates[g] = _gen_random_gate(6, g, 0, d)
            tt = eval_circuit_tt64(ng, gates)
            tgt = k1[tidx]["tt"]
            hp = (tt ^ tgt).bit_count()
            hn = (((~tt) & MASK64) ^ tgt).bit_count()
            hmin = hn if hn < hp else hp
            ag = count_active_gates(6, ng, gates)
            energy = (hmin << 6) + ag
            gw = _gates_u16_to_words(gates, 12)
            for w in range(12):
                words[w] = gw[w]
                words[12 + w] = gw[w]
            meta0 = kind_idx | (tidx << 2) | (ng << 6) | (6 << 12) | ((hmin & 255) << 16) | ((ag & 63) << 24)
            meta1 = energy & MASK16
            best_sig = _sm64_mix(tt ^ (ag << 32) ^ tidx)
            extra = 1 if hn < hp else 0
        elif kind_idx == 1:
            tidx = (s >> 2) & 15
            ng = 28
            gates = [0] * ng
            for g in range(ng):
                rng, d = _sm64_next(rng)
                gates[g] = _gen_random_gate(6, g, 1, d)
            tt = eval_circuit_tt64(ng, gates)
            tgt = k2[tidx]["tt"]
            hp = (tt ^ tgt).bit_count()
            hn = (((~tt) & MASK64) ^ tgt).bit_count()
            hmin = hn if hn < hp else hp
            ag = count_active_gates(6, ng, gates)
            energy = (hmin << 6) + ag
            gw = _gates_u16_to_words(gates, 14)
            for w in range(14):
                words[w] = gw[w]
            meta0 = kind_idx | (tidx << 2) | (ng << 6) | (6 << 12) | ((hmin & 255) << 16) | ((ag & 63) << 24)
            meta1 = energy & MASK16
            best_sig = _sm64_mix(tt ^ (ag << 32) ^ (tidx << 8))
            extra = 1 if hn < hp else 0
        elif kind_idx == 2:
            sub = (s >> 2) & 1
            if sub == 0:
                tidx = (s >> 3) & 15
                nv = k3[tidx]["n_vars"]
                bid = k3[tidx]["basis_id"]
                ng = 28
                gates = [0] * ng
                for g in range(ng):
                    rng, d = _sm64_next(rng)
                    gates[g] = _gen_random_gate(nv, g, bid, d)
                n_chunks = 16 if nv == 8 else 8
                hp = 0
                sig_acc = 0x4B333A ^ tidx
                tgt_tt = k3[tidx]["tt"]
                for c in range(n_chunks):
                    cv = eval_circuit_chunk16(nv, ng, c, gates)
                    tw = (tgt_tt[c >> 2] >> ((c & 3) << 4)) & MASK16
                    hp += ((cv ^ tw) & MASK16).bit_count()
                    sig_acc ^= _sm64_mix((cv << 16) | c)
                total_bits = 256 if nv == 8 else 128
                hn = total_bits - hp
                hmin = hn if hn < hp else hp
                ag = count_active_gates(nv, ng, gates)
                energy = (hmin << 6) + ag
                gw = _gates_u16_to_words(gates, 14)
                for w in range(14):
                    words[w] = gw[w]
                h_clamp = 255 if hmin > 255 else hmin
                meta0 = kind_idx | (tidx << 2) | (ng << 6) | (nv << 12) | (h_clamp << 16) | ((ag & 63) << 24)
                meta1 = energy & MASK16
                best_sig = sig_acc & MASK64
                extra = (bid << 1) | (1 if hn < hp else 0)
            else:
                bid = (s >> 3) & 1
                rng, d0 = _sm64_next(rng)
                wd1 = _mod_small(d0 & 255, 33) - 16
                wd2 = _mod_small((d0 >> 8) & 255, 33) - 16
                wxr = 0 if bid == 1 else (0 - _mod_small((d0 >> 16) & 255, 13))
                wbn = 0 - _mod_small((d0 >> 24) & 255, 13)
                if wxr + wbn < -15:
                    wbn = -15 - wxr
                extra = (
                    (wd1 & MASK16)
                    | ((wd2 & MASK16) << 16)
                    | ((wxr & MASK16) << 32)
                    | ((wbn & MASK16) << 48)
                )
                meta0 = kind_idx | (bid << 2) | (15 << 12)
                meta1 = 0
                best_sig = _sm64_mix(extra ^ 0x4745504F54)
        else:
            sub = (s >> 2) & 1
            if sub == 0:
                tidx = (s >> 3) & 7
                triples = list(k4[tidx]["seed_triples"])
                for _ in range(4):
                    _, rng = _gf2_flip_and_reduce_step(triples, rng)
                rk = _count_active_triples(triples)
                words = list(triples)
                meta0 = kind_idx | (tidx << 2) | ((rk & 63) << 6) | ((rk & 63) << 24)
                meta1 = rk & MASK16
                best_sig = _hash_triples(triples)
                extra = k4[tidx]["seed_rank"]
            else:
                rng, d0 = _sm64_next(rng)
                theta = _sanitize_rr97_theta(d0)
                meta0 = kind_idx | (15 << 12)
                meta1 = 0
                best_sig = _sm64_mix(theta ^ 0x52523937)
                extra = theta

        packed = _pack_slot(rng, meta0, meta1, best_sig, extra, words)
        out_arena[s * 128 : (s + 1) * 128] = packed
        evals += 1
        xlo ^= best_sig
        xhi ^= _sm64_mix(rng ^ s)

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
    return bytes(out_arena), stats


def cpu_step_batch(
    arena_in: bytes,
    const_data: Dict[str, Any],
    cfg: Dict[str, Any],
) -> Tuple[bytes, Dict[str, int], List[Dict[str, Any]]]:
    """Bit-exact CPU mirror of `r2_step_batch`."""
    num_slots = int(cfg["arena_bytes"]) >> 7
    total_threads = int(cfg["grid_blocks"]) * int(cfg["block_threads"])
    work_offset = int(cfg.get("work_offset", 0))
    batch_seq = int(cfg.get("batch_seq", 0))
    seed_u64 = int(cfg["seed_u64"]) & MASK64
    inner_iters = int(cfg.get("inner_iters", 64))
    max_out = int(cfg.get("max_out_records", 1024))

    arena = bytearray(arena_in)
    k1 = const_data["k1"]
    k2 = const_data["k2"]
    k3 = const_data["k3"]
    ge = const_data["ge"]
    k4 = const_data["k4"]
    rr_rand = const_data["rr_rand"]
    rr_prg = const_data["rr_prg"]

    tot_evals = 0
    tot_hits = 0
    tot_xlo = 0
    tot_xhi = 0
    tot_ma = 0
    tot_mb = 0
    tot_err = 0
    records: List[Dict[str, Any]] = []

    active_threads = min(total_threads, num_slots)
    for tid in range(active_threads):
        slot_idx = _mod_u64(work_offset + tid, num_slots)
        rng_s, meta0, meta1, best_sig, extra, words = _unpack_slot(arena, slot_idx)
        kind_idx = meta0 & 3
        rng = _sm64_mix(rng_s ^ ((batch_seq + 1) & MASK64))

        l_evals = 0
        l_hits = 0
        l_xlo = 0
        l_xhi = 0
        l_ma = 0
        l_mb = 0
        l_err = 0

        if kind_idx == 0:
            tidx = (meta0 >> 2) & 15
            ng = 24
            best_h = (meta0 >> 16) & 255
            best_g = (meta0 >> 24) & 63
            cur_e = meta1 & MASK16
            tgt = k1[tidx]["tt"]
            rec_gates = k1[tidx]["record_gates"]
            gates = _words_to_gates_u16(words[0:12], ng)
            elite = list(words[12:24])

            emit_flag = 0
            emit_h = 255
            emit_g = 63
            emit_neg = 0
            emit_tt = 0
            emit_sig = 0

            for it in range(inner_iters):
                rng, d = _sm64_next(rng)
                do_xover = 1 if (d & 3) == 0 else 0
                g0 = _mod_small((d >> 8) & 255, ng)
                old_g0 = gates[g0]
                g1 = g0
                old_g1 = old_g0
                if do_xover:
                    ew0 = elite[g0 >> 1]
                    gates[g0] = (ew0 >> ((g0 & 1) << 4)) & MASK16
                    g1 = (g0 + 1) if (g0 + 1 < ng) else 0
                    old_g1 = gates[g1]
                    ew1 = elite[g1 >> 1]
                    gates[g1] = (ew1 >> ((g1 & 1) << 4)) & MASK16
                else:
                    if (d >> 16) & 1:
                        gates[g0] = (old_g0 & 0xFFF0) | _pick_b2_op((d >> 24) & 255)
                    else:
                        rng, d2 = _sm64_next(rng)
                        gates[g0] = _gen_random_gate(6, g0, 0, d2)

                tt = eval_circuit_tt64(ng, gates)
                hp = (tt ^ tgt).bit_count()
                hn = (((~tt) & MASK64) ^ tgt).bit_count()
                neg = 1 if hn < hp else 0
                hmin = hn if neg else hp
                ag = count_active_gates(6, ng, gates)
                new_e = (hmin << 6) + ag

                phase = it & 63
                temp = (40 - phase) if phase < 40 else 1
                accept = 0
                if new_e <= cur_e:
                    accept = 1
                elif (new_e - cur_e) <= (temp << 3) and (((d >> 48) & 255) < (temp << 2)):
                    accept = 1

                if accept:
                    cur_e = new_e
                    if hmin < best_h or (hmin == best_h and ag < best_g):
                        best_h = hmin
                        best_g = ag
                        best_sig = _sm64_mix(tt ^ (ag << 32) ^ tidx)
                        elite = _gates_u16_to_words(gates, 12)
                        if (hmin == 0 and ag <= rec_gates) or (hmin <= 1 and ag <= 14 and 5 <= tidx <= 8) or emit_flag != 0:
                            emit_flag = 1
                            emit_h = hmin
                            emit_g = ag
                            emit_neg = neg
                            emit_tt = tt
                            emit_sig = best_sig
                            l_hits += 1
                else:
                    gates[g0] = old_g0
                    if do_xover:
                        gates[g1] = old_g1
                l_evals += 1

            words = _gates_u16_to_words(gates, 12) + elite
            meta0 = (meta0 & 0x0000FFFF) | ((best_h & 255) << 16) | ((best_g & 63) << 24)
            meta1 = cur_e & MASK16
            score = (
                (((64 - best_g) << 16) | (1 << 15) | tidx)
                if best_h == 0
                else (((64 - min(best_h, 63)) << 12) | ((32 - min(best_g, 31)) << 4))
            )
            l_ma = score
            l_mb = ((64 - best_g) << 32) if best_h == 0 else 0
            l_xlo = best_sig ^ (cur_e << 40)
            l_xhi = _sm64_mix(rng ^ slot_idx)

            if emit_flag and len(records) < max_out:
                escore = (
                    (((64 - emit_g) << 16) | (1 << 15) | tidx)
                    if emit_h == 0
                    else (((64 - min(emit_h, 63)) << 12) | ((32 - min(emit_g, 31)) << 4))
                )
                payload = [0] * R2_PAYLOAD_U64_COUNT
                payload[0] = tidx | (6 << 8) | (0 << 16) | (ng << 24) | (emit_g << 32) | (emit_h << 40) | (emit_neg << 48)
                payload[1] = tgt
                payload[2] = emit_tt
                payload[3] = rec_gates
                for i in range(6):
                    payload[4 + i] = elite[2 * i] | (elite[2 * i + 1] << 32)
                records.append({
                    "seed_u64": seed_u64,
                    "batch_seq": batch_seq,
                    "work_id": slot_idx,
                    "hunt_id": R2_HUNT_ID_PVSNP,
                    "kind_id": 1,
                    "score_q16": escore,
                    "secondary_metric": (emit_h << 32) | emit_g,
                    "sig_lo": emit_sig,
                    "sig_hi": emit_tt,
                    "payload_u64": payload,
                })

        elif kind_idx == 1:
            tidx = (meta0 >> 2) & 15
            ng = 28
            best_h = (meta0 >> 16) & 255
            best_g = (meta0 >> 24) & 63
            cur_e = meta1 & MASK16
            tgt = k2[tidx]["tt"]
            rec_gates = k2[tidx]["record_gates"]
            gates = _words_to_gates_u16(words[0:14], ng)
            snap_words = list(words[0:14])

            emit_flag = 0
            emit_g = 63
            emit_neg = 0
            emit_e1 = 0
            emit_tt = 0
            emit_sig = 0

            for it in range(inner_iters):
                rng, d = _sm64_next(rng)
                g0 = _mod_small(d & 255, ng)
                old_g0 = gates[g0]
                mode = (d >> 8) & 3
                if mode == 0:
                    new_pk = (old_g0 & 0xFFF0) | _pick_u2_op((d >> 16) & 255)
                elif mode == 1 and g0 > 0:
                    src_g = _mod_small((d >> 16) & 255, g0)
                    new_pk = (gates[src_g] & 0xFFF0) | _pick_u2_op((d >> 24) & 255)
                else:
                    rng, d2 = _sm64_next(rng)
                    new_pk = _gen_random_gate(6, g0, 1, d2)
                gates[g0] = new_pk

                tt = eval_circuit_tt64(ng, gates)
                hp = (tt ^ tgt).bit_count()
                hn = (((~tt) & MASK64) ^ tgt).bit_count()
                neg = 1 if hn < hp else 0
                hmin = hn if neg else hp
                ag = count_active_gates(6, ng, gates)
                new_e = (hmin << 6) + ag

                phase = it & 63
                temp = (40 - phase) if phase < 40 else 1
                accept = 0
                if new_e <= cur_e:
                    accept = 1
                elif (new_e - cur_e) <= (temp << 3) and (((d >> 48) & 255) < (temp << 2)):
                    accept = 1

                if accept:
                    cur_e = new_e
                    if hmin < best_h or (hmin == best_h and ag < best_g):
                        best_h = hmin
                        best_g = ag
                        best_sig = _sm64_mix(tt ^ (ag << 32) ^ (tidx << 8))
                        if hmin == 0 and ag <= rec_gates:
                            emit_flag = 1
                            emit_g = ag
                            emit_neg = neg
                            emit_tt = tt
                            emit_sig = best_sig
                            emit_e1 = best_1v_elim(6, ng, gates)
                            snap_words = _gates_u16_to_words(gates, 14)
                            l_hits += 1
                else:
                    gates[g0] = old_g0
                l_evals += 1

            if emit_flag and len(records) < max_out:
                escore = ((64 - emit_g) << 16) | (1 << 15) | (emit_e1 << 8) | tidx
                payload = [0] * R2_PAYLOAD_U64_COUNT
                payload[0] = tidx | (6 << 8) | (1 << 16) | (ng << 24) | (emit_g << 32) | (emit_e1 << 40) | (emit_neg << 48)
                payload[1] = tgt
                payload[2] = emit_tt
                payload[3] = rec_gates
                for i in range(7):
                    payload[4 + i] = snap_words[2 * i] | (snap_words[2 * i + 1] << 32)
                records.append({
                    "seed_u64": seed_u64,
                    "batch_seq": batch_seq,
                    "work_id": slot_idx,
                    "hunt_id": R2_HUNT_ID_PVSNP,
                    "kind_id": 2,
                    "score_q16": escore,
                    "secondary_metric": (emit_e1 << 16) | emit_g,
                    "sig_lo": emit_sig,
                    "sig_hi": emit_tt,
                    "payload_u64": payload,
                })

            words[0:14] = _gates_u16_to_words(gates, 14)
            meta0 = (meta0 & 0x0000FFFF) | ((best_h & 255) << 16) | ((best_g & 63) << 24)
            meta1 = cur_e & MASK16
            score = (
                (((64 - best_g) << 16) | (1 << 15) | tidx)
                if best_h == 0
                else (((64 - min(best_h, 63)) << 12) | ((32 - min(best_g, 31)) << 4))
            )
            l_ma = score
            l_mb = (64 - best_g) if best_h == 0 else 0
            l_xlo = best_sig ^ (cur_e << 40)
            l_xhi = _sm64_mix(rng ^ slot_idx)

        elif kind_idx == 2:
            aux_sub = (meta0 >> 12) & 15
            if aux_sub != 15:
                tidx = (meta0 >> 2) & 15
                nv = k3[tidx]["n_vars"]
                bid = k3[tidx]["basis_id"]
                rec_gates = k3[tidx]["record_gates"]
                tgt_tt = k3[tidx]["tt"]
                ng = 28
                best_h = (meta0 >> 16) & 255
                best_g = (meta0 >> 24) & 63
                cur_e = meta1 & MASK16
                n_chunks = 16 if nv == 8 else 8
                total_bits = 256 if nv == 8 else 128
                gates = _words_to_gates_u16(words[0:14], ng)
                snap_words = list(words[0:14])

                emit_flag = 0
                emit_h = 255
                emit_g = 63
                emit_neg = 0
                emit_sig = 0

                steps = max(1, (inner_iters + 1) >> 1)
                for it in range(steps):
                    rng, d = _sm64_next(rng)
                    g0 = _mod_small(d & 255, ng)
                    old_g0 = gates[g0]
                    if (d >> 8) & 1:
                        gates[g0] = (old_g0 & 0xFFF0) | _pick_op_for_basis(bid, (d >> 16) & 255)
                    else:
                        rng, d2 = _sm64_next(rng)
                        gates[g0] = _gen_random_gate(nv, g0, bid, d2)

                    hp = 0
                    sig_acc = 0x4B333A ^ tidx
                    for c in range(n_chunks):
                        cv = eval_circuit_chunk16(nv, ng, c, gates)
                        tw = (tgt_tt[c >> 2] >> ((c & 3) << 4)) & MASK16
                        hp += ((cv ^ tw) & MASK16).bit_count()
                        sig_acc ^= _sm64_mix((cv << 16) | c)
                    sig_acc &= MASK64
                    hn = total_bits - hp
                    neg = 1 if hn < hp else 0
                    hmin = hn if neg else hp
                    ag = count_active_gates(nv, ng, gates)
                    new_e = (hmin << 6) + ag

                    phase = it & 63
                    temp = (40 - phase) if phase < 40 else 1
                    accept = 0
                    if new_e <= cur_e:
                        accept = 1
                    elif (new_e - cur_e) <= (temp << 4) and (((d >> 48) & 255) < (temp << 2)):
                        accept = 1

                    if accept:
                        cur_e = new_e
                        hc = 255 if hmin > 255 else hmin
                        if hc < best_h or (hc == best_h and ag < best_g):
                            best_h = hc
                            best_g = ag
                            best_sig = sig_acc
                            if (hmin == 0 and ag <= rec_gates) or (nv == 8 and hmin <= 12 and ag <= 22):
                                emit_flag = 1
                                emit_h = hc
                                emit_g = ag
                                emit_neg = neg
                                emit_sig = sig_acc
                                snap_words = _gates_u16_to_words(gates, 14)
                                l_hits += 1
                    else:
                        gates[g0] = old_g0
                    l_evals += 1

                if emit_flag and len(records) < max_out:
                    escore = (
                        (((64 - emit_g) << 16) | (1 << 15) | tidx)
                        if emit_h == 0
                        else (((256 - emit_h) << 8) | (32 - min(emit_g, 31)))
                    )
                    payload = [0] * R2_PAYLOAD_U64_COUNT
                    payload[0] = (
                        0 | (tidx << 8) | (nv << 16) | (bid << 24)
                        | (emit_g << 32) | (emit_h << 40) | (emit_neg << 48)
                    )
                    payload[1], payload[2], payload[3], payload[4] = tgt_tt
                    for i in range(7):
                        payload[5 + i] = snap_words[2 * i] | (snap_words[2 * i + 1] << 32)
                    records.append({
                        "seed_u64": seed_u64,
                        "batch_seq": batch_seq,
                        "work_id": slot_idx,
                        "hunt_id": R2_HUNT_ID_PVSNP,
                        "kind_id": 3,
                        "score_q16": escore,
                        "secondary_metric": (emit_h << 32) | emit_g,
                        "sig_lo": emit_sig,
                        "sig_hi": tgt_tt[0],
                        "payload_u64": payload,
                    })

                words[0:14] = _gates_u16_to_words(gates, 14)
                meta0 = (meta0 & 0x0000FFFF) | ((best_h & 255) << 16) | ((best_g & 63) << 24)
                meta1 = cur_e & MASK16
                l_ma = (256 - best_h) << 8
                l_xlo = best_sig ^ (cur_e << 40)
                l_xhi = _sm64_mix(rng ^ slot_idx)
            else:
                bid = (meta0 >> 2) & 1
                base_topo = 32 if bid else 0
                wpack = extra
                wd1 = _s16(wpack & MASK16)
                wd2 = _s16((wpack >> 16) & MASK16)
                wxr = _s16((wpack >> 32) & MASK16)
                wbn = _s16((wpack >> 48) & MASK16)
                best_slope = _s32(words[0])

                emit_slope = 0
                emit_worst = 0
                emit_flag = 0
                emit_wpack = 0
                emit_sig = 0
                emit_thresh = 360448 if bid == 0 else 262144
                elite_thresh = 393217 if bid == 0 else 266240
                steps = max(1, (inner_iters + 7) >> 3)

                for it in range(steps):
                    rng, d = _sm64_next(rng)
                    nd1, nd2, nxr, nbn = wd1, wd2, wxr, wbn
                    which = d & 3
                    delta = 1 if ((d >> 4) & 1) else -1
                    if (d >> 5) & 1:
                        delta *= 2
                    if which == 0:
                        nd1 = max(-16, min(16, nd1 + delta))
                    elif which == 1:
                        nd2 = max(-16, min(16, nd2 + delta))
                    elif which == 2 and bid == 0:
                        nxr = max(-12, min(0, nxr + delta))
                    else:
                        nbn = max(-12, min(0, nbn + delta))
                    if nxr + nbn < -15:
                        nbn = -15 - nxr

                    min_q16 = 1048576
                    worst_idx = 0
                    off0 = (it & 3) << 3
                    for k in range(8):
                        ti = base_topo + off0 + k
                        sq = score_ge_topo_q16(ge[ti], bid, nd1, nd2, nxr, nbn)
                        if sq < min_q16:
                            min_q16 = sq
                            worst_idx = ti
                        l_evals += 1
                    if min_q16 > best_slope:
                        min_q16 = 1048576
                        for k in range(32):
                            ti = base_topo + k
                            sq = score_ge_topo_q16(ge[ti], bid, nd1, nd2, nxr, nbn)
                            if sq < min_q16:
                                min_q16 = sq
                                worst_idx = ti
                            l_evals += 1
                        if min_q16 > best_slope:
                            best_slope = min_q16
                            wd1, wd2, wxr, wbn = nd1, nd2, nxr, nbn
                            wpack = (
                                (wd1 & MASK16)
                                | ((wd2 & MASK16) << 16)
                                | ((wxr & MASK16) << 32)
                                | ((wbn & MASK16) << 48)
                            )
                            best_sig = _sm64_mix(wpack ^ ((best_slope & MASK32) << 32) ^ bid)
                            if best_slope >= emit_thresh:
                                l_hits += 1
                                if best_slope >= elite_thresh or ((slot_idx >> 4) & 1023) == 0 or emit_flag != 0:
                                    emit_flag = 1
                                    emit_slope = best_slope
                                    emit_worst = worst_idx
                                    emit_wpack = wpack
                                    emit_sig = best_sig

                extra = wpack
                words[0] = best_slope & MASK32
                if emit_flag and len(records) < max_out:
                    payload = [0] * R2_PAYLOAD_U64_COUNT
                    payload[0] = 1 | (bid << 8) | (emit_worst << 16) | (16 << 32)
                    payload[1] = emit_wpack
                    payload[2] = emit_slope & MASK32
                    records.append({
                        "seed_u64": seed_u64,
                        "batch_seq": batch_seq,
                        "work_id": slot_idx,
                        "hunt_id": R2_HUNT_ID_PVSNP,
                        "kind_id": 3,
                        "score_q16": emit_slope,
                        "secondary_metric": (bid << 32) | emit_worst,
                        "sig_lo": emit_sig,
                        "sig_hi": emit_wpack,
                        "payload_u64": payload,
                    })

                l_ma = best_slope if best_slope > 0 else 0
                l_xlo = best_sig ^ wpack
                l_xhi = _sm64_mix(rng ^ slot_idx)

        else:
            aux_sub = (meta0 >> 12) & 15
            if aux_sub != 15:
                tidx = (meta0 >> 2) & 7
                tgt = k4[tidx]
                best_rk = (meta0 >> 24) & 63
                triples = list(words)
                snap_triples = list(words)

                emit_flag = 0
                emit_rk = 63
                emit_sig = 0

                for _ in range(inner_iters):
                    reduced, rng = _gf2_flip_and_reduce_step(triples, rng)
                    l_evals += 1
                    if reduced:
                        rk = _count_active_triples(triples)
                        if rk < best_rk:
                            err = eval_tensor_err(tgt, triples)
                            if err != 0:
                                l_err = 6
                                break
                            best_rk = rk
                            best_sig = _hash_triples(triples)
                            if rk <= tgt["record_rank"]:
                                l_hits += 1
                                is_frontier = (rk < tgt["record_rank"]) or (tidx in (3, 4, 6, 7))
                                if is_frontier or ((slot_idx >> 6) & 511) == 0 or emit_flag != 0:
                                    emit_flag = 1
                                    emit_rk = rk
                                    emit_sig = best_sig
                                    snap_triples = list(triples)

                if l_err == 0 and not emit_flag and tidx == 5:
                    rk = _count_active_triples(triples)
                    h = _hash_triples(triples)
                    if rk <= tgt["record_rank"] and h != best_sig and ((slot_idx >> 6) & 2047) == 0:
                        err = eval_tensor_err(tgt, triples)
                        if err != 0:
                            l_err = 6
                        else:
                            best_sig = h
                            emit_flag = 1
                            emit_rk = rk
                            emit_sig = h
                            snap_triples = list(triples)
                            l_hits += 1

                if emit_flag and l_err == 0 and len(records) < max_out:
                    escore = ((32 - emit_rk) << 16) | (1 << 15) | tidx
                    payload = [0] * R2_PAYLOAD_U64_COUNT
                    payload[0] = (
                        0 | (tidx << 8) | (emit_rk << 16)
                        | (tgt["dim_a"] << 24) | (tgt["dim_b"] << 32) | (tgt["dim_c"] << 40)
                    )
                    payload[1] = tgt["seed_rank"] | (tgt["record_rank"] << 32)
                    for i in range(12):
                        payload[2 + i] = snap_triples[2 * i] | (snap_triples[2 * i + 1] << 32)
                    records.append({
                        "seed_u64": seed_u64,
                        "batch_seq": batch_seq,
                        "work_id": slot_idx,
                        "hunt_id": R2_HUNT_ID_PVSNP,
                        "kind_id": 4,
                        "score_q16": escore,
                        "secondary_metric": (tidx << 32) | emit_rk,
                        "sig_lo": emit_sig,
                        "sig_hi": (tgt["seed_rank"] << 32) | emit_rk,
                        "payload_u64": payload,
                    })

                words = list(triples)
                meta0 = (meta0 & 0x00FFFFFF) | ((best_rk & 63) << 24)
                meta1 = best_rk & MASK16
                l_ma = (32 - min(best_rk, 31)) << 16
                l_xlo = best_sig ^ (best_rk << 48)
                l_xhi = _sm64_mix(rng ^ slot_idx)
            else:
                cur_theta = extra
                best_sc = words[0]
                emit_flag = 0
                emit_theta = 0
                emit_sig = 0
                emit_rand = 0
                emit_prg = 0
                emit_hard = 0
                emit_sc = 0
                steps = max(1, (inner_iters + 1) >> 1)

                for it in range(steps):
                    rng, d = _sm64_next(rng)
                    cand = cur_theta ^ (1 << _mod_small(d & 255, 48))
                    if (d >> 8) & 1:
                        cand ^= 1 << _mod_small((d >> 16) & 255, 48)
                    cand = _sanitize_rr97_theta(cand)

                    base_s = (it & 31) << 5
                    rh = 0
                    ph = 0
                    hh = 0
                    for k in range(32):
                        rh += eval_rr97_pred(cand, rr_rand[base_s + k])
                        ph += eval_rr97_pred(cand, rr_prg[base_s + k])
                    for k in range(16):
                        hh += eval_rr97_pred(cand, k1[k]["tt"])
                    l_evals += 80

                    gap = (rh - ph) if rh >= ph else (ph - rh)
                    if (rh <= 1 and hh >= 5) or (gap >= 12):
                        fr = 0
                        fp = 0
                        for k in range(1024):
                            fr += eval_rr97_pred(cand, rr_rand[k])
                            fp += eval_rr97_pred(cand, rr_prg[k])
                        l_evals += 2048
                        fgap = (fr - fp) if fr >= fp else (fp - fr)
                        if fr <= 6 and (hh >= 6 or (fr == 0 and hh >= 5) or fgap >= 140):
                            sc = (hh << 12) + ((64 - fr) << 6) + fgap
                            if sc > best_sc:
                                best_sc = sc
                                cur_theta = cand
                                best_sig = _sm64_mix(cand ^ (fr << 32) ^ (hh << 48))
                                l_hits += 1
                                if hh >= 6 or fgap >= 140 or ((slot_idx >> 4) & 4095) == 0 or emit_flag != 0:
                                    emit_flag = 1
                                    emit_theta = cand
                                    emit_sig = best_sig
                                    emit_rand = fr
                                    emit_prg = fp
                                    emit_hard = hh
                                    emit_sc = sc
                    elif ((d >> 48) & 15) == 0:
                        cur_theta = cand

                extra = cur_theta
                words[0] = best_sc & MASK32
                if emit_flag and len(records) < max_out:
                    payload = [0] * R2_PAYLOAD_U64_COUNT
                    payload[0] = 1 | (emit_hard << 8) | (emit_rand << 16) | (emit_prg << 32)
                    payload[1] = emit_theta
                    records.append({
                        "seed_u64": seed_u64,
                        "batch_seq": batch_seq,
                        "work_id": slot_idx,
                        "hunt_id": R2_HUNT_ID_PVSNP,
                        "kind_id": 4,
                        "score_q16": emit_sc << 4,
                        "secondary_metric": (emit_hard << 32) | (emit_rand << 16) | emit_prg,
                        "sig_lo": emit_sig,
                        "sig_hi": emit_theta,
                        "payload_u64": payload,
                    })

                l_ma = best_sc << 4
                l_xlo = best_sig ^ cur_theta
                l_xhi = _sm64_mix(rng ^ slot_idx)

        arena[slot_idx * 128 : (slot_idx + 1) * 128] = _pack_slot(rng, meta0, meta1, best_sig, extra, words)
        tot_evals += l_evals
        tot_hits += l_hits
        tot_xlo = (tot_xlo ^ (l_xlo & MASK64)) & MASK64
        tot_xhi = (tot_xhi ^ (l_xhi & MASK64)) & MASK64
        if l_ma > tot_ma:
            tot_ma = l_ma
        if l_mb > tot_mb:
            tot_mb = l_mb
        if l_err > tot_err:
            tot_err = l_err

    stats = {
        "evals_completed": tot_evals,
        "hits_total": tot_hits,
        "records_emitted": len(records),
        "digest_xor_lo": tot_xlo,
        "digest_xor_hi": tot_xhi,
        "metric_a": tot_ma,
        "metric_b": tot_mb,
        "error_code": tot_err,
    }
    return bytes(arena), stats, records


# ---------------------------------------------------------------------------
# Precomputed Exact Fast Verification Tables (100x-300x Speedup, Bit-Identical)
# ---------------------------------------------------------------------------

def _rr97_tt_features(tt: int) -> Tuple[int, int, int, int, int, int]:
    """Extract exact 6-integer feature tuple `(deg, wt, hi_wt, awt, tot_inf_half, max_dbias)` for one 64-bit TT."""
    anf = anf_transform_6(tt)
    if anf & 0x8000000000000000:
        deg = 6
    elif anf & 0xE880800080000000:
        deg = 5
    elif anf & 0xFEE8E880E8808000:
        deg = 4
    elif anf & 0xFFFEFEE8FEE8E880:
        deg = 3
    elif anf & 0xFFFFFFFEFFFEFEE8:
        deg = 2
    elif anf & 0xFFFFFFFFFFFFFFFE:
        deg = 1
    else:
        deg = 0
    wt = (tt & MASK64).bit_count()
    hi_wt = (anf & 0xFEE8E880E8808000).bit_count()
    awt = anf.bit_count()
    tot_inf = 0
    mb = 0
    shifts = (
        (((tt & 0x5555555555555555) << 1) | ((tt >> 1) & 0x5555555555555555)) & MASK64,
        (((tt & 0x3333333333333333) << 2) | ((tt >> 2) & 0x3333333333333333)) & MASK64,
        (((tt & 0x0F0F0F0F0F0F0F0F) << 4) | ((tt >> 4) & 0x0F0F0F0F0F0F0F0F)) & MASK64,
        (((tt & 0x00FF00FF00FF00FF) << 8) | ((tt >> 8) & 0x00FF00FF00FF00FF)) & MASK64,
        (((tt & 0x0000FFFF0000FFFF) << 16) | ((tt >> 16) & 0x0000FFFF0000FFFF)) & MASK64,
        (((tt << 32) | (tt >> 32)) & MASK64),
    )
    for sh in shifts:
        ii = (tt ^ sh).bit_count()
        tot_inf += ii
        bi = (ii - 32) if ii >= 32 else (32 - ii)
        if bi > mb:
            mb = bi
    return (deg, wt, hi_wt, awt, tot_inf >> 1, mb)


class FastVerifyTables:
    """Bit-exact precomputed lookup tables for real-time 30-min CPU certification (zero skipping!)."""

    def __init__(self, const_data: Dict[str, Any]) -> None:
        self.const_data = const_data
        # 1. Precompute GE restriction deltas for all 64 topologies:
        #    ge_deltas[bid][k] = list of `(16*elim, d_d1, d_d2, d_xr, d_bn, scale)`
        self.ge_deltas: List[List[List[Tuple[int, int, int, int, int, int]]]] = [[], []]
        for bid in (0, 1):
            base_topo = 32 if bid else 0
            for k in range(32):
                topo = const_data["ge"][base_topo + k]
                base_pk = _eval_ge_bench_elim(topo, 0, 0, 16, 0, 0)
                b_d1 = (base_pk >> 6) & 0x3F
                b_d2 = (base_pk >> 12) & 0x3F
                b_xr = (base_pk >> 18) & 0x3F
                b_bn = (base_pk >> 24) & 0x3F
                nv = topo["n_vars"]
                rows: List[Tuple[int, int, int, int, int, int]] = []
                for vi in range(nv):
                    for bv in (0, 1):
                        r = _eval_ge_bench_elim(topo, 1 << vi, (1 << vi) if bv else 0, 16, 0, 0)
                        rows.append((
                            16 * (r & 0x3F),
                            b_d1 - ((r >> 6) & 0x3F),
                            b_d2 - ((r >> 12) & 0x3F),
                            b_xr - ((r >> 18) & 0x3F),
                            b_bn - ((r >> 24) & 0x3F),
                            4096,
                        ))
                p0 = topo["gates"][0]
                u0 = (p0 >> 4) & 31
                v0 = (p0 >> 10) & 31
                if u0 < nv and v0 < nv and u0 != v0:
                    pm = (1 << u0) | (1 << v0)
                    for ab in range(4):
                        vm = ((1 << u0) if (ab & 1) else 0) | ((1 << v0) if ((ab >> 1) & 1) else 0)
                        r2 = _eval_ge_bench_elim(topo, pm, vm, 16, 0, 0)
                        rows.append((
                            16 * (r2 & 0x3F),
                            b_d1 - ((r2 >> 6) & 0x3F),
                            b_d2 - ((r2 >> 12) & 0x3F),
                            b_xr - ((r2 >> 18) & 0x3F),
                            b_bn - ((r2 >> 24) & 0x3F),
                            2048,
                        ))
                    if bid == 0:
                        for c in (0, 1):
                            ra = _eval_ge_bench_elim(topo, 0, 0, v0, u0, c)
                            rows.append((
                                16 * (ra & 0x3F),
                                b_d1 - ((ra >> 6) & 0x3F),
                                b_d2 - ((ra >> 12) & 0x3F),
                                b_xr - ((ra >> 18) & 0x3F),
                                b_bn - ((ra >> 24) & 0x3F),
                                4096,
                            ))
                self.ge_deltas[bid].append(rows)

        # 2. Precompute RR97 6-integer feature tuples for all 1024 rand + 1024 prg + 16 k1 targets
        self.rr_rand_feats = [_rr97_tt_features(tt) for tt in const_data["rr_rand"]]
        self.rr_prg_feats = [_rr97_tt_features(tt) for tt in const_data["rr_prg"]]
        self.rr_k1_feats = [_rr97_tt_features(t["tt"]) for t in const_data["k1"]]

        # Bounded memoization caches (cleared cleanly if > 16,384 entries)
        self._ge_cache: Dict[Tuple[int, int], Tuple[int, int]] = {}
        self._rr_cache: Dict[int, Tuple[int, int, int]] = {}
        self._k4_cache: Dict[Tuple[int, Tuple[int, ...]], Tuple[int, int]] = {}

    def eval_k3b_min_slope(self, bid: int, wpack: int, wd1: int, wd2: int, wxr: int, wbn: int) -> Tuple[int, int]:
        key = (bid, wpack)
        hit = self._ge_cache.get(key)
        if hit is not None:
            return hit
        vmax = 0
        if wd1 > vmax:
            vmax = wd1
        if wd2 > vmax:
            vmax = wd2
        pen = vmax * 4096
        base_topo = 32 if bid else 0
        min_q16 = 1048576
        worst_idx = base_topo
        for k, rows in enumerate(self.ge_deltas[bid]):
            best_q16 = -1048576
            for e16, dd1, dd2, dxr, dbn, sc in rows:
                sq = (e16 + wd1 * dd1 + wd2 * dd2 + wxr * dxr + wbn * dbn) * sc
                if sq > best_q16:
                    best_q16 = sq
            net = best_q16 - pen
            if net < min_q16:
                min_q16 = net
                worst_idx = base_topo + k
        res = (min_q16, worst_idx)
        if len(self._ge_cache) >= 16384:
            self._ge_cache.clear()
        self._ge_cache[key] = res
        return res

    def eval_k4b_counts(self, theta: int) -> Tuple[int, int, int]:
        hit = self._rr_cache.get(theta)
        if hit is not None:
            return hit
        min_deg = theta & 7
        min_hi_wt = (theta >> 3) & 63
        min_inf2 = (theta >> 9) & 127
        max_dbias = (theta >> 16) & 63
        min_anf_wt = (theta >> 22) & 63
        cm = (theta >> 28) & 15
        max_deg = (theta >> 32) & 7
        min_wt_lo = (theta >> 36) & 63
        max_wt_hi = (theta >> 42) & 63
        c1 = cm & 1
        c2 = cm & 2
        c4 = cm & 4
        c8 = cm & 8

        def _cnt(feats: Sequence[Tuple[int, int, int, int, int, int]]) -> int:
            tot = 0
            for deg, wt, hi_wt, awt, inf2, mb in feats:
                if deg < min_deg or deg > max_deg:
                    continue
                if wt < min_wt_lo or wt > max_wt_hi:
                    continue
                if c1 and hi_wt < min_hi_wt:
                    continue
                if c2 and awt < min_anf_wt:
                    continue
                if c4 and inf2 < min_inf2:
                    continue
                if c8 and mb > max_dbias:
                    continue
                tot += 1
            return tot

        res = (_cnt(self.rr_rand_feats), _cnt(self.rr_prg_feats), _cnt(self.rr_k1_feats))
        if len(self._rr_cache) >= 16384:
            self._rr_cache.clear()
        self._rr_cache[theta] = res
        return res

    def eval_k4a_rank_err(self, tidx: int, triples: Sequence[int]) -> Tuple[int, int]:
        key = (tidx, tuple(triples))
        hit = self._k4_cache.get(key)
        if hit is not None:
            return hit
        rk = _count_active_triples(triples)
        err = eval_tensor_err(self.const_data["k4"][tidx], triples)
        res = (rk, err)
        if len(self._k4_cache) >= 16384:
            self._k4_cache.clear()
        self._k4_cache[key] = res
        return res


# ---------------------------------------------------------------------------
# Independent Pure-Integer Candidate Witness Verifier (Used by cert_hunt_a.py)
# ---------------------------------------------------------------------------

def verify_candidate_record(
    rec: Dict[str, Any],
    const_data: Dict[str, Any],
    fast_tables: Optional[FastVerifyTables] = None,
) -> Tuple[bool, Dict[str, Any]]:
    """Independently verify any emitted Hunt-A `R2CandidateRecord` payload bit-for-bit on CPU."""
    if rec["hunt_id"] != R2_HUNT_ID_PVSNP:
        return False, {"error": f"wrong hunt_id {rec['hunt_id']}"}
    kid = rec["kind_id"]
    p = rec["payload_u64"]

    if kid == 1:
        p0 = p[0]
        tidx = p0 & 0xFF
        nv = (p0 >> 8) & 0xFF
        bid = (p0 >> 16) & 0xFF
        ng = (p0 >> 24) & 0xFF
        claim_ag = (p0 >> 32) & 0xFF
        claim_h = (p0 >> 40) & 0xFF
        claim_neg = (p0 >> 48) & 1
        if tidx >= 16 or nv != 6 or bid != 0 or ng != 24:
            return False, {"error": "invalid k1 metadata"}
        words12 = []
        for i in range(6):
            words12.append(p[4 + i] & MASK32)
            words12.append((p[4 + i] >> 32) & MASK32)
        gates = _words_to_gates_u16(words12, ng)
        # Check acyclicity
        for g in range(ng):
            u = (gates[g] >> 4) & 63
            v = (gates[g] >> 10) & 63
            if not (u < v < nv + g):
                return False, {"error": f"acyclic fail at gate {g}"}
        tt = eval_circuit_tt64(ng, gates)
        tgt = const_data["k1"][tidx]["tt"]
        hp = (tt ^ tgt).bit_count()
        hn = (((~tt) & MASK64) ^ tgt).bit_count()
        neg = 1 if hn < hp else 0
        hmin = hn if neg else hp
        ag = count_active_gates(nv, ng, gates)
        ok = (tt == p[2] and tgt == p[1] and hmin == claim_h and ag == claim_ag and neg == claim_neg)
        return ok, {
            "subtrack": "k1_b2_n6",
            "target_idx": tidx,
            "n_vars": nv,
            "basis_id": bid,
            "n_gates": ng,
            "active_gates": ag,
            "hmin": hmin,
            "out_neg": neg,
            "tt": tt,
            "target_tt": tgt,
            "gates_u16": gates,
        }

    if kid == 2:
        p0 = p[0]
        tidx = p0 & 0xFF
        nv = (p0 >> 8) & 0xFF
        bid = (p0 >> 16) & 0xFF
        ng = (p0 >> 24) & 0xFF
        claim_ag = (p0 >> 32) & 0xFF
        claim_e1 = (p0 >> 40) & 0xFF
        claim_neg = (p0 >> 48) & 1
        if tidx >= 16 or nv != 6 or bid != 1 or ng != 28:
            return False, {"error": "invalid k2 metadata"}
        words14 = []
        for i in range(7):
            words14.append(p[4 + i] & MASK32)
            words14.append((p[4 + i] >> 32) & MASK32)
        gates = _words_to_gates_u16(words14, ng)
        for g in range(ng):
            op = gates[g] & 15
            u = (gates[g] >> 4) & 63
            v = (gates[g] >> 10) & 63
            if op in (6, 9):
                return False, {"error": f"U2 violation (XOR/XNOR) at gate {g}"}
            if not (u < v < nv + g):
                return False, {"error": f"acyclic fail at gate {g}"}
        tt = eval_circuit_tt64(ng, gates)
        tgt = const_data["k2"][tidx]["tt"]
        hp = (tt ^ tgt).bit_count()
        hn = (((~tt) & MASK64) ^ tgt).bit_count()
        neg = 1 if hn < hp else 0
        hmin = hn if neg else hp
        ag = count_active_gates(nv, ng, gates)
        e1 = best_1v_elim(nv, ng, gates)
        ok = (tt == p[2] and tgt == p[1] and hmin == 0 and ag == claim_ag and e1 == claim_e1 and neg == claim_neg)
        return ok, {
            "subtrack": "k2_u2_n6",
            "target_idx": tidx,
            "n_vars": nv,
            "basis_id": bid,
            "n_gates": ng,
            "active_gates": ag,
            "hmin": hmin,
            "best_1v_elim": e1,
            "out_neg": neg,
            "tt": tt,
            "target_tt": tgt,
            "gates_u16": gates,
        }

    if kid == 3:
        p0 = p[0]
        sub = p0 & 0xFF
        if sub == 0:
            tidx = (p0 >> 8) & 0xFF
            nv = (p0 >> 16) & 0xFF
            bid = (p0 >> 24) & 0xFF
            claim_ag = (p0 >> 32) & 0xFF
            claim_h = (p0 >> 40) & 0xFF
            claim_neg = (p0 >> 48) & 1
            if tidx >= 16 or nv not in (7, 8) or bid not in (0, 1):
                return False, {"error": "invalid k3A metadata"}
            ng = 28
            words14 = []
            for i in range(7):
                words14.append(p[5 + i] & MASK32)
                words14.append((p[5 + i] >> 32) & MASK32)
            gates = _words_to_gates_u16(words14, ng)
            for g in range(ng):
                op = gates[g] & 15
                u = (gates[g] >> 4) & 63
                v = (gates[g] >> 10) & 63
                if bid == 1 and op in (6, 9):
                    return False, {"error": f"k3A U2 violation at gate {g}"}
                if not (u < v < nv + g):
                    return False, {"error": f"k3A acyclic fail at gate {g}"}
            tgt_tt = const_data["k3"][tidx]["tt"]
            n_chunks = 16 if nv == 8 else 8
            hp = 0
            for c in range(n_chunks):
                cv = eval_circuit_chunk16(nv, ng, c, gates)
                tw = (tgt_tt[c >> 2] >> ((c & 3) << 4)) & MASK16
                hp += ((cv ^ tw) & MASK16).bit_count()
            total_bits = 256 if nv == 8 else 128
            hn = total_bits - hp
            neg = 1 if hn < hp else 0
            hmin = hn if neg else hp
            ag = count_active_gates(nv, ng, gates)
            ok = (min(hmin, 255) == claim_h and ag == claim_ag and neg == claim_neg)
            return ok, {
                "subtrack": "k3a_highn_circuit",
                "target_idx": tidx,
                "n_vars": nv,
                "basis_id": bid,
                "active_gates": ag,
                "hmin": hmin,
                "out_neg": neg,
            }
        if sub == 1:
            bid = (p0 >> 8) & 0xFF
            claim_worst = (p0 >> 16) & 0xFFFF
            w_g = (p0 >> 32) & 0xFFFF
            wpack = p[1]
            claim_slope = _s32(p[2] & MASK32)
            if bid not in (0, 1) or w_g != 16:
                return False, {"error": "invalid k3B metadata"}
            wd1 = _s16(wpack & MASK16)
            wd2 = _s16((wpack >> 16) & MASK16)
            wxr = _s16((wpack >> 32) & MASK16)
            wbn = _s16((wpack >> 48) & MASK16)
            if wxr > 0 or wbn > 0 or (wxr + wbn) < -15:
                return False, {"error": "unsound k3B potential weights"}
            if fast_tables is not None:
                min_q16, worst_idx = fast_tables.eval_k3b_min_slope(bid, wpack, wd1, wd2, wxr, wbn)
            else:
                base_topo = 32 if bid else 0
                min_q16 = 1048576
                worst_idx = base_topo
                for k in range(32):
                    ti = base_topo + k
                    sq = score_ge_topo_q16(const_data["ge"][ti], bid, wd1, wd2, wxr, wbn)
                    if sq < min_q16:
                        min_q16 = sq
                        worst_idx = ti
            ok = (min_q16 == claim_slope and worst_idx == claim_worst)
            return ok, {
                "subtrack": "k3b_ge_potential",
                "basis_id": bid,
                "w_g": w_g,
                "weights": [wd1, wd2, wxr, wbn],
                "min_slope_q16": min_q16,
                "worst_topo_idx": worst_idx,
            }
        return False, {"error": f"unknown k3 sub {sub}"}

    if kid == 4:
        p0 = p[0]
        sub = p0 & 0xFF
        if sub == 0:
            tidx = (p0 >> 8) & 0xFF
            claim_rk = (p0 >> 16) & 0xFF
            if tidx >= 8:
                return False, {"error": "invalid k4A tidx"}
            triples = []
            for i in range(12):
                triples.append(p[2 + i] & MASK32)
                triples.append((p[2 + i] >> 32) & MASK32)
            tgt = const_data["k4"][tidx]
            if fast_tables is not None:
                rk, err = fast_tables.eval_k4a_rank_err(tidx, triples)
            else:
                rk = _count_active_triples(triples)
                err = eval_tensor_err(tgt, triples)
            ok = (err == 0 and rk == claim_rk and rk <= tgt["record_rank"])
            return ok, {
                "subtrack": "k4a_gf2_tensor",
                "tensor_idx": tidx,
                "rank": rk,
                "seed_rank": tgt["seed_rank"],
                "record_rank": tgt["record_rank"],
                "tensor_err": err,
                "triples": triples,
            }
        if sub == 1:
            claim_hh = (p0 >> 8) & 0xFF
            claim_fr = (p0 >> 16) & 0xFFFF
            claim_fp = (p0 >> 32) & 0xFFFF
            theta = p[1]
            if fast_tables is not None:
                fr, fp, hh = fast_tables.eval_k4b_counts(theta)
            else:
                fr = sum(eval_rr97_pred(theta, x) for x in const_data["rr_rand"])
                fp = sum(eval_rr97_pred(theta, x) for x in const_data["rr_prg"])
                hh = sum(eval_rr97_pred(theta, t["tt"]) for t in const_data["k1"])
            ok = (fr == claim_fr and fp == claim_fp and hh == claim_hh and fr <= 6)
            return ok, {
                "subtrack": "k4b_rr97_probe",
                "theta": theta,
                "rand_hits_1024": fr,
                "prg_hits_1024": fp,
                "hard_hits_16": hh,
                "non_large": fr < 128,
            }
        return False, {"error": f"unknown k4 sub {sub}"}

    return False, {"error": f"unknown kind_id {kid}"}


# ---------------------------------------------------------------------------
# Brief (< 5 s) Single-Slot Live GPU == CPU Replay & 1.75 GiB Throughput Probe
# ---------------------------------------------------------------------------

def _sort_records_key(rec: Dict[str, Any]) -> Tuple[int, int, int, int, int]:
    return (rec["work_id"], rec["kind_id"], rec["score_q16"], rec["sig_lo"], rec["sig_hi"])


def run_gpu_smoke_test(
    hsaco_path: Path = DEFAULT_HSACO_PATH,
    const_path: Path = DEFAULT_CONST_BIN,
    smoke_queue_dir: Path = DEFAULT_SMOKE_DIR,
    bench_inner_iters: int = 128,
) -> Dict[str, Any]:
    """Run brief (< 5 s) GPU==CPU bit-exact replay + 1.75 GiB throughput smoke test via GpuSlotLease."""
    raw_const = const_path.read_bytes()
    const_data = parse_hunt_a_const(raw_const)
    hsaco_bytes = hsaco_path.read_bytes()
    hsaco_b3 = GR.blake3_hash(hsaco_bytes)

    seed = 0x523248554E544101
    smoke_slots = 512
    smoke_arena_bytes = smoke_slots * 128  # 65,536 B
    smoke_blocks = 2
    smoke_threads = 256
    smoke_iters = 48
    max_out = 1024

    # 1. Compute CPU reference BEFORE acquiring GPU slot so slot hold time is minimal (< 2 s)!
    t_cpu0 = time.perf_counter_ns()
    cfg_init = {
        "abi_magic": R2_ABI_MAGIC,
        "hunt_id": R2_HUNT_ID_PVSNP,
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
        "aux_flags": 0,
    }
    cpu_arena0, cpu_init_st = cpu_init_state(const_data, cfg_init)
    cfg_step0 = dict(cfg_init, batch_seq=0, work_offset=0)
    cpu_arena1, cpu_st0, cpu_recs0 = cpu_step_batch(cpu_arena0, const_data, cfg_step0)
    cfg_step1 = dict(cfg_init, batch_seq=1, work_offset=256)
    cpu_arena2, cpu_st1, cpu_recs1 = cpu_step_batch(cpu_arena1, const_data, cfg_step1)
    cpu_wall_ns = time.perf_counter_ns() - t_cpu0

    # 2. Acquire 1 shared GPU slot briefly (< 5 s total!)
    with GR.GpuSlotLease(
        who="r2-hunt-a",
        what="Round-2 Hunt-A bit-exact GPU==CPU replay + 1.75 GiB throughput smoke test",
        evidence=str(smoke_queue_dir),
    ) as lease:
        slot_id = int(lease.slot_idx or 0)
        cfg_init["slot_id"] = slot_id
        cfg_step0["slot_id"] = slot_id
        cfg_step1["slot_id"] = slot_id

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

            # Init state on GPU
            _upload_into(d_cfg, pack_dispatch_config(cfg_init))
            runner.memset_async(d_stats, 0, 64)
            runner.launch("r2_init_state", smoke_blocks * smoke_threads, [d_arena, d_const, d_cfg, d_stats], block_x=smoke_threads)
            gpu_init_st = unpack_batch_stats(runner.download_bytes(d_stats, 64))
            gpu_arena0 = runner.download_bytes(d_arena, smoke_arena_bytes)

            # Batch 0 on GPU
            _upload_into(d_cfg, pack_dispatch_config(cfg_step0))
            runner.memset_async(d_stats, 0, 64)
            t_b0_start = time.perf_counter_ns()
            runner.launch("r2_step_batch", smoke_blocks * smoke_threads, [d_arena, d_const, d_cfg, d_stats, d_out], block_x=smoke_threads)
            t_b0_end = time.perf_counter_ns()
            gpu_st0 = unpack_batch_stats(runner.download_bytes(d_stats, 64))
            gpu_recs0_raw = runner.download_bytes(d_out, gpu_st0["records_emitted"] * 256)
            gpu_recs0 = [unpack_candidate_record(gpu_recs0_raw, i * 256) for i in range(gpu_st0["records_emitted"])]

            # Batch 1 on GPU
            _upload_into(d_cfg, pack_dispatch_config(cfg_step1))
            runner.memset_async(d_stats, 0, 64)
            t_b1_start = time.perf_counter_ns()
            runner.launch("r2_step_batch", smoke_blocks * smoke_threads, [d_arena, d_const, d_cfg, d_stats, d_out], block_x=smoke_threads)
            t_b1_end = time.perf_counter_ns()
            gpu_st1 = unpack_batch_stats(runner.download_bytes(d_stats, 64))
            gpu_recs1_raw = runner.download_bytes(d_out, gpu_st1["records_emitted"] * 256)
            gpu_recs1 = [unpack_candidate_record(gpu_recs1_raw, i * 256) for i in range(gpu_st1["records_emitted"])]
            gpu_arena2 = runner.download_bytes(d_arena, smoke_arena_bytes)

            # Free small arena before 1.75 GiB benchmark
            runner.free(d_arena)

            # Live 1.75 GiB (14,680,064 slots) single-dispatch throughput probe!
            big_arena_bytes = 1_879_048_192  # 1.75 GiB exact (14,680,064 x 128 B slots)
            big_blocks = 2048
            big_threads = 256
            d_big = runner.alloc(big_arena_bytes)
            cfg_big = {
                "abi_magic": R2_ABI_MAGIC,
                "hunt_id": R2_HUNT_ID_PVSNP,
                "slot_id": slot_id,
                "seed_u64": seed ^ 0xBEEF,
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
            t_init_big0 = time.perf_counter_ns()
            runner.launch("r2_init_state", big_blocks * big_threads, [d_big, d_const, d_cfg, d_stats], block_x=big_threads)
            init_big_ns = time.perf_counter_ns() - t_init_big0
            big_init_st = unpack_batch_stats(runner.download_bytes(d_stats, 64))

            runner.memset_async(d_stats, 0, 64)
            t_step_big0 = time.perf_counter_ns()
            runner.launch("r2_step_batch", big_blocks * big_threads, [d_big, d_const, d_cfg, d_stats, d_out], block_x=big_threads)
            step_big_ns = time.perf_counter_ns() - t_step_big0
            big_step_st = unpack_batch_stats(runner.download_bytes(d_stats, 64))
            peak_vram_bytes = runner.vram_pool.peak_bytes

            lease.set_outcome("completed", f"replay_ok big_step_ms={step_big_ns // 1_000_000}")
        finally:
            runner.close()

    # 3. Verify 100% bit-exact GPU == CPU equality!
    init_stats_match = (gpu_init_st == cpu_init_st)
    arena0_match = (gpu_arena0 == cpu_arena0)
    st0_match = (gpu_st0 == cpu_st0)
    st1_match = (gpu_st1 == cpu_st1)
    arena2_match = (gpu_arena2 == cpu_arena2)
    recs0_match = (sorted(gpu_recs0, key=_sort_records_key) == sorted(cpu_recs0, key=_sort_records_key))
    recs1_match = (sorted(gpu_recs1, key=_sort_records_key) == sorted(cpu_recs1, key=_sort_records_key))

    # Independently verify EVERY emitted GPU record!
    all_recs_verified = True
    verified_by_kind: Dict[str, int] = {"1": 0, "2": 0, "3": 0, "4": 0}
    for rec in gpu_recs0 + gpu_recs1:
        ok, _ = verify_candidate_record(rec, const_data)
        if not ok:
            all_recs_verified = False
        verified_by_kind[str(rec["kind_id"])] = verified_by_kind.get(str(rec["kind_id"]), 0) + 1

    # Write smoke `.r2q` files for `cert_hunt_a.py --once` end-to-end test
    smoke_queue_dir.mkdir(parents=True, exist_ok=True)
    for old_f in smoke_queue_dir.glob("*.r2q"):
        old_f.unlink()
    q0_path = smoke_queue_dir.joinpath("batch_00000000_s0.r2q")
    q1_path = smoke_queue_dir.joinpath("batch_00000001_s0.r2q")
    q0_b3 = write_r2q_file(
        q0_path,
        hunt_id=R2_HUNT_ID_PVSNP,
        slot_id=slot_id,
        stream_idx=0,
        seed_u64=seed,
        batch_seq=0,
        work_offset=0,
        kernel_wall_ns=t_b0_end - t_b0_start,
        dispatch_start_ns=t_b0_start,
        dispatch_end_ns=t_b0_end,
        hsaco_blake3=hsaco_b3,
        stats=gpu_st0,
        records=gpu_recs0,
    )
    q1_b3 = write_r2q_file(
        q1_path,
        hunt_id=R2_HUNT_ID_PVSNP,
        slot_id=slot_id,
        stream_idx=0,
        seed_u64=seed,
        batch_seq=1,
        work_offset=256,
        kernel_wall_ns=t_b1_end - t_b1_start,
        dispatch_start_ns=t_b1_start,
        dispatch_end_ns=t_b1_end,
        hsaco_blake3=hsaco_b3,
        stats=gpu_st1,
        records=gpu_recs1,
    )

    evals_per_sec = (big_step_st["evals_completed"] * 1_000_000_000) // max(1, step_big_ns)
    evals_per_min = evals_per_sec * 60
    # Target ~350 ms dispatch: recommended inner_iters scaled linearly in integer arithmetic
    rec_inner_iters = max(16, (bench_inner_iters * 350_000_000) // max(1, step_big_ns))

    replay_ok = (
        init_stats_match
        and arena0_match
        and st0_match
        and st1_match
        and arena2_match
        and recs0_match
        and recs1_match
        and all_recs_verified
        and gpu_st0["error_code"] == 0
        and gpu_st1["error_code"] == 0
        and big_init_st["error_code"] == 0
        and big_step_st["error_code"] == 0
    )

    return {
        "replay_ok": replay_ok,
        "checks": {
            "init_stats_match": init_stats_match,
            "arena0_match": arena0_match,
            "batch0_stats_match": st0_match,
            "batch1_stats_match": st1_match,
            "arena2_match": arena2_match,
            "batch0_records_match": recs0_match,
            "batch1_records_match": recs1_match,
            "all_records_verified": all_recs_verified,
        },
        "hsaco_blake3": hsaco_b3.hex(),
        "const_blake3": const_data["blake3"],
        "smoke_replay": {
            "slots": smoke_slots,
            "inner_iters": smoke_iters,
            "cpu_wall_ns": cpu_wall_ns,
            "batch0_stats": gpu_st0,
            "batch1_stats": gpu_st1,
            "arena0_blake3": GR.blake3_hash(gpu_arena0).hex(),
            "arena2_blake3": GR.blake3_hash(gpu_arena2).hex(),
            "verified_records_by_kind": verified_by_kind,
            "smoke_r2q_files": [
                {"path": str(q0_path), "blake3": q0_b3.hex()},
                {"path": str(q1_path), "blake3": q1_b3.hex()},
            ],
        },
        "benchmark_1p75gib": {
            "arena_bytes": big_arena_bytes,
            "persistent_slots_per_stream": big_arena_bytes >> 7,
            "grid_blocks": big_blocks,
            "block_threads": big_threads,
            "inner_iters": bench_inner_iters,
            "init_wall_ns": init_big_ns,
            "step_wall_ns": step_big_ns,
            "step_evals_completed": big_step_st["evals_completed"],
            "step_hits_total": big_step_st["hits_total"],
            "step_records_emitted": big_step_st["records_emitted"],
            "evals_per_sec": evals_per_sec,
            "evals_per_min": evals_per_min,
            "recommended_inner_iters_350ms": rec_inner_iters,
            "peak_vram_bytes": peak_vram_bytes,
            "digest_xor_lo_hex": hex(big_step_st["digest_xor_lo"]),
            "digest_xor_hi_hex": hex(big_step_st["digest_xor_hi"]),
        },
    }


def main(argv: Sequence[str]) -> int:
    ap = argparse.ArgumentParser(description="Round-2 Hunt-A bit-exact CPU replay & GPU smoke test")
    ap.add_argument("--smoke-test", action="store_true", help="Run brief GPU==CPU replay & 1.75 GiB throughput test")
    ap.add_argument("--bench-iters", type=int, default=128, help="inner_iters for 1.75 GiB throughput probe")
    ap.add_argument("--out-json", type=str, default="", help="Optional path to save smoke-test JSON")
    args = ap.parse_args(list(argv))

    if args.smoke_test:
        res = run_gpu_smoke_test(bench_inner_iters=args.bench_iters)
        if args.out_json:
            p = Path(args.out_json)
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")
        print(json.dumps(res, indent=2))
        return 0 if res["replay_ok"] else 1

    print("Usage: python replay_hunt_a.py --smoke-test [--bench-iters 128]")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
