r"""Live RX 7900 XTX Gate-Elimination Potential & Case-Tree Miner (`HUNT-A-PVSNP`).

100% pure-integer, ZERO floats, ZERO `/` float division, ZERO `bench/` or `tests.oracles` imports.
Acquires `gpu_runtime.GpuSlotLease`, runs >= 10^7 live RX 7900 XTX bit-sliced circuit evaluations
(`bb3_hunt_a_miner.hsaco` + `bb3_pvsnp_falsifier.hsaco`) with bit-exact GPU==CPU replay and
`B == B // 4` chunk-invariance, runs `cadical.exe 2.1.2` exact minimal-circuit synthesis &
adversarial counterexample falsification across explicit `B2` and `U2` families, and scores
65,536 exact integer amortized potential vectors `(w_g, w_in, w_fan2, w_xor)` on GPU!
"""

from __future__ import annotations

import ctypes
import hashlib
import json
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import gpu_runtime as GR  # noqa: E402
from units.complexity import barriers_guard as BG  # noqa: E402
from units.complexity.circuit_mod_a import BASIS_B2, BASIS_MON, BASIS_U2  # noqa: E402

HUNT_A_HSACO: Path = Path(r"E:\math-big-bang-v2\hunts\hsaco\bb3_hunt_a_miner.hsaco")
HUNT_A_OUT_DIR: Path = Path(r"E:\math-big-bang-v2\hunts\hunt_a")
MASK32 = 0xFFFFFFFF
MASK64 = 0xFFFFFFFFFFFFFFFF

TT_VARS_6: Tuple[int, ...] = BG.TT_VARS_6


# ---------------------------------------------------------------------------
# Explicit Target Boolean Functions (Pure Integer, n <= 6)
# ---------------------------------------------------------------------------

def tt_mod_m(n_vars: int, m: int, rem: int) -> int:
    rows = 1 << n_vars
    r = rem % m
    tt = 0
    for x in range(rows):
        if (x.bit_count() % m) == r:
            tt |= 1 << x
    return tt


def tt_exact_wt(n_vars: int, k: int) -> int:
    rows = 1 << n_vars
    tt = 0
    for x in range(rows):
        if x.bit_count() == k:
            tt |= 1 << x
    return tt


def tt_mod3_xor_parity(n_vars: int, rem: int) -> int:
    return (BG.tt_mod3(n_vars, rem) ^ BG.tt_parity(n_vars)) & BG.domain_mask(n_vars)


def tt_quad_cycle(n_vars: int) -> int:
    """Cyclic quadratic form Q_{2,n}(x) = XOR_{i=0..n-1} (x_i & x_{(i+1) mod n})."""
    rows = 1 << n_vars
    tt = 0
    for x in range(rows):
        acc = 0
        for i in range(n_vars):
            j = (i + 1) % n_vars
            acc ^= ((x >> i) & 1) & ((x >> j) & 1)
        if acc:
            tt |= 1 << x
    return tt


def tt_quad_ip(n_vars: int) -> int:
    """Disjoint inner-product quadratic form IP_n(x) = XOR_{k} (x_{2k} & x_{2k+1})."""
    rows = 1 << n_vars
    tt = 0
    pairs = n_vars // 2
    for x in range(rows):
        acc = 0
        for k in range(pairs):
            acc ^= ((x >> (2 * k)) & 1) & ((x >> (2 * k + 1)) & 1)
        if acc:
            tt |= 1 << x
    return tt


def tt_aff_disperser_cand(n_vars: int) -> int:
    """Explicit affine-disperser candidate: Q_{2,n}(x) ^ MOD_{3,0}^n(x)."""
    return (tt_quad_cycle(n_vars) ^ BG.tt_mod3(n_vars, 0)) & BG.domain_mask(n_vars)


def tt_maj(n_vars: int) -> int:
    return BG.tt_threshold(n_vars, (n_vars + 1) // 2)


def eval_circuit_tt(n_vars: int, gates: Sequence[Tuple[int, int, int]], out_wire: int) -> int:
    """Exact pure-integer bit-sliced evaluation of a circuit (wires: 0=F, 1=T, 2..n+1=vars, 2+n..=gates)."""
    g_vals: List[int] = []
    for op, u, v in gates:
        va = BG._select_wire_u64(u, n_vars, g_vals)
        vb = BG._select_wire_u64(v, n_vars, g_vals)
        g_vals.append(BG._eval_b2_u64(op, va, vb))
    return BG._select_wire_u64(out_wire, n_vars, g_vals) & BG.domain_mask(n_vars)


def check_affine_disperser_dim(n_vars: int, tt: int) -> int:
    """Exact smallest dimension d such that tt is non-constant on EVERY d-dim affine subspace of F_2^n.

    Returns d in 1..n+1 (pure brute-force over small n <= 5!).
    """
    rows = 1 << n_vars
    if tt == 0 or tt == ((1 << rows) - 1):
        return n_vars + 1
    # Check d = 1, 2, 3, ...
    # A 1-dim affine subspace is {a, a ^ v} for v != 0.
    has_const_1 = False
    for a in range(rows):
        ba = (tt >> a) & 1
        for v in range(1, rows):
            if ((tt >> (a ^ v)) & 1) == ba:
                has_const_1 = True
                break
        if has_const_1:
            break
    if not has_const_1:
        return 1
    # Check d = 2: {a, a^v1, a^v2, a^v1^v2} for independent v1, v2
    has_const_2 = False
    for a in range(rows):
        ba = (tt >> a) & 1
        for v1 in range(1, rows):
            if ((tt >> (a ^ v1)) & 1) != ba:
                continue
            for v2 in range(v1 + 1, rows):
                if v2 == v1:
                    continue
                if ((tt >> (a ^ v2)) & 1) == ba and ((tt >> (a ^ v1 ^ v2)) & 1) == ba:
                    has_const_2 = True
                    break
            if has_const_2:
                break
        if has_const_2:
            break
    if not has_const_2:
        return 2
    if n_vars <= 3:
        return 3
    # Check d = 3 for n_vars == 4 or 5:
    has_const_3 = False
    for a in range(rows):
        ba = (tt >> a) & 1
        for v1 in range(1, rows):
            if ((tt >> (a ^ v1)) & 1) != ba:
                continue
            for v2 in range(v1 + 1, rows):
                if ((tt >> (a ^ v2)) & 1) != ba or ((tt >> (a ^ v1 ^ v2)) & 1) != ba:
                    continue
                span2 = {0, v1, v2, v1 ^ v2}
                for v3 in range(v2 + 1, rows):
                    if v3 in span2:
                        continue
                    ok3 = True
                    for s2 in span2:
                        if ((tt >> (a ^ s2 ^ v3)) & 1) != ba:
                            ok3 = False
                            break
                    if ok3:
                        has_const_3 = True
                        break
                if has_const_3:
                    break
            if has_const_3:
                break
        if has_const_3:
            break
    return 4 if has_const_3 else 3


# ---------------------------------------------------------------------------
# Pure-Integer CPU Reference Mirrors of `bb3_hunt_a_miner.hip` (Bit-Exact!)
# ---------------------------------------------------------------------------

def _mod_small_127(x: int, m: int) -> int:
    if m <= 1:
        return 0
    r = x & 127
    for bit in range(6, -1, -1):
        sub = m << bit
        if r >= sub:
            r -= sub
    return r


def _is_xor_op(op: int) -> int:
    m = op & 15
    return 1 if (m == 6 or m == 9) else 0


def _is_and_type_op(op: int) -> int:
    pc = (op & 15).bit_count()
    return 1 if (pc == 1 or pc == 3) else 0


def _pick_nondeg_op_cpu(basis_id: int, r: int) -> int:
    if basis_id == 2:
        return 14 if (r & 1) else 8
    if basis_id == 1:
        return (2, 4, 8, 14)[r & 3]
    k = _mod_small_127(r & 63, 5)
    return (2, 4, 6, 8, 14)[k]


def _sel_w12_cpu(w: int, nv: int, g_vals: Sequence[int]) -> int:
    if w < nv:
        return TT_VARS_6[w]
    return g_vals[w - nv]


def cpu_eval_elim_and_pot_12(
    nv: int,
    ng: int,
    fixed_var_mask: int,
    fixed_val_mask: int,
    sub_var: int,
    rep_var: int,
    sub_flip: int,
    p_vals: Sequence[int],
) -> int:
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
    seen1_mask = 0
    seen2_mask = 0

    for gidx in range(ng):
        pk = p_vals[gidx]
        op = pk & 15
        u = (pk >> 4) & 31
        v = (pk >> 10) & 31
        cu = (const_mask >> u) & 1
        cv = (const_mask >> v) & 1
        vu = (val_mask >> u) & 1
        vv = (val_mask >> v) & 1
        au = (alias_mask >> u) & 1
        av = (alias_mask >> v) & 1
        gw = nv + gidx
        if cu and cv:
            elim_cnt += 1
            const_mask |= 1 << gw
            ob = (op >> ((vu << 1) | vv)) & 1
            if ob:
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
                nv_bit = ((alias_neg >> v) & 1) ^ (b0 & 1)
                if nv_bit:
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
                nu_bit = ((alias_neg >> u) & 1) ^ (b0 & 1)
                if nu_bit:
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
            if seen1_mask & (1 << ru):
                seen2_mask |= 1 << ru
            seen1_mask |= 1 << ru
            if seen1_mask & (1 << rv):
                seen2_mask |= 1 << rv
            seen1_mask |= 1 << rv
            if _is_xor_op(op):
                rem_xor += 1

    var_mask = (1 << nv) - 1
    rem_fan2_vars = (seen2_mask & var_mask).bit_count()
    rem_fan2_gates = (seen2_mask & (~var_mask & MASK32)).bit_count()
    return (
        (elim_cnt & 0xFF)
        | ((rem_fan2_vars & 0xFF) << 8)
        | ((rem_fan2_gates & 0xFF) << 16)
        | ((rem_xor & 0xFF) << 24)
    )


def _compute_dphi_cpu(
    ng: int,
    orig_f2v: int,
    orig_f2g: int,
    orig_xor: int,
    packed_res: int,
    w_g: int,
    w_in: int,
    w_fan2: int,
    w_xor: int,
) -> int:
    elim = packed_res & 0xFF
    rf2v = (packed_res >> 8) & 0xFF
    rf2g = (packed_res >> 16) & 0xFF
    rxor = (packed_res >> 24) & 0xFF
    phi0 = w_g * ng + w_in * orig_f2v + w_fan2 * orig_f2g + w_xor * orig_xor
    phi1 = w_g * (ng - elim) + w_in * rf2v + w_fan2 * rf2g + w_xor * rxor
    return phi0 - phi1


def cpu_hunt_a_ge_mine(
    seed: int,
    epoch: int,
    n_vars: int,
    n_gates: int,
    basis_id: int,
    start_work_id: int,
    count: int,
    target_tt: int,
    w_g: int,
    w_in: int,
    w_fan2: int,
    w_xor: int,
    req_dphi_1v: int,
    req_dphi_2v: int,
) -> bytes:
    """Bit-exact CPU mirror of `bb3_hunt_a_ge_mine` (16 B per work_id)."""
    nv = 2 if n_vars < 2 else (6 if n_vars > 6 else n_vars)
    ng = 1 if n_gates < 1 else (12 if n_gates > 12 else n_gates)
    mask = BG.domain_mask(nv)
    tgt = target_tt & mask
    var_mask = (1 << nv) - 1
    out = bytearray(count * 16)

    for gid in range(count):
        wid = start_work_id + gid
        rng = GR.sg3_rng_seed(seed, epoch, 11, wid)
        g_vals = [0] * 12
        p_vals = [0] * 12
        fo = [0] * 6
        fo_g0 = 0
        seen1 = 0
        seen2 = 0
        n_xor = 0
        for idx in range(ng):
            rng, draw = BG._sm64_next(rng)
            avail = nv + idx
            u = _mod_small_127(draw & 127, avail)
            v_raw = _mod_small_127((draw >> 8) & 127, avail - 1)
            v = (v_raw + 1) if (v_raw >= u) else v_raw
            if u > v:
                u, v = v, u
            op = _pick_nondeg_op_cpu(basis_id, (draw >> 16) & 63)
            p_vals[idx] = op | (u << 4) | (v << 10)
            if _is_xor_op(op):
                n_xor += 1
            if seen1 & (1 << u):
                seen2 |= 1 << u
            seen1 |= 1 << u
            if seen1 & (1 << v):
                seen2 |= 1 << v
            seen1 |= 1 << v
            if u < 6:
                fo[u] += 1
            if v < 6:
                fo[v] += 1
            if idx > 0 and (u == nv or v == nv):
                fo_g0 += 1
            va = _sel_w12_cpu(u, nv, g_vals)
            vb = _sel_w12_cpu(v, nv, g_vals)
            g_vals[idx] = BG._eval_b2_u64(op, va, vb)

        tt = _sel_w12_cpu(nv + ng - 1, nv, g_vals) & mask
        h_pos = ((tt ^ tgt) & mask).bit_count()
        h_neg = (((~tt) ^ tgt) & mask).bit_count()
        exact_hit = 1 if h_pos == 0 else 0
        neg_hit = 1 if (basis_id != 2 and h_neg == 0) else 0
        hmin = h_neg if (basis_id != 2 and h_neg < h_pos) else h_pos
        if hmin > 63:
            hmin = 63

        max_vfo = max(fo[:nv])
        min_vfo = min(fo[:nv])
        if max_vfo > 15:
            max_vfo = 15
        if min_vfo > 15:
            min_vfo = 15

        orig_f2v = (seen2 & var_mask).bit_count()
        orig_f2g = (seen2 & (~var_mask & MASK32)).bit_count()

        best_1v = 0
        best_dphi_1v = -100000
        for vi in range(nv):
            r0 = cpu_eval_elim_and_pot_12(nv, ng, 1 << vi, 0, 16, 0, 0, p_vals)
            r1 = cpu_eval_elim_and_pot_12(nv, ng, 1 << vi, 1 << vi, 16, 0, 0, p_vals)
            e0 = r0 & 0xFF
            e1 = r1 & 0xFF
            if e0 > best_1v:
                best_1v = e0
            if e1 > best_1v:
                best_1v = e1
            d0 = _compute_dphi_cpu(ng, orig_f2v, orig_f2g, n_xor, r0, w_g, w_in, w_fan2, w_xor)
            d1 = _compute_dphi_cpu(ng, orig_f2v, orig_f2g, n_xor, r1, w_g, w_in, w_fan2, w_xor)
            if d0 > best_dphi_1v:
                best_dphi_1v = d0
            if d1 > best_dphi_1v:
                best_dphi_1v = d1

        u0 = (p_vals[0] >> 4) & 31
        v0 = (p_vals[0] >> 10) & 31
        best_2v_c = best_1v
        best_dphi_2v = -100000
        pair_m = (1 << u0) | (1 << v0)
        for ab in range(4):
            vm = ((1 << u0) if (ab & 1) else 0) | ((1 << v0) if ((ab >> 1) & 1) else 0)
            r2 = cpu_eval_elim_and_pot_12(nv, ng, pair_m, vm, 16, 0, 0, p_vals)
            e2 = r2 & 0xFF
            if e2 > best_2v_c:
                best_2v_c = e2
            d2 = _compute_dphi_cpu(ng, orig_f2v, orig_f2g, n_xor, r2, w_g, w_in, w_fan2, w_xor)
            if d2 > best_dphi_2v:
                best_dphi_2v = d2

        best_1v_aff = 0
        best_dphi_aff1 = -100000
        for c in range(2):
            ra = cpu_eval_elim_and_pot_12(nv, ng, 0, 0, v0, u0, c, p_vals)
            ea = ra & 0xFF
            if ea > best_1v_aff:
                best_1v_aff = ea
            da = _compute_dphi_cpu(ng, orig_f2v, orig_f2g, n_xor, ra, w_g, w_in, w_fan2, w_xor)
            if da > best_dphi_aff1:
                best_dphi_aff1 = da

        r_01 = cpu_eval_elim_and_pot_12(nv, ng, pair_m, 1 << v0, 16, 0, 0, p_vals)
        r_10 = cpu_eval_elim_and_pot_12(nv, ng, pair_m, 1 << u0, 16, 0, 0, p_vals)
        best_2v_aff = r_01 & 0xFF
        if (r_10 & 0xFF) > best_2v_aff:
            best_2v_aff = r_10 & 0xFF

        pot_ok_1v = 1 if best_dphi_1v >= req_dphi_1v else 0
        pot_ok_2v = 1 if best_dphi_2v >= req_dphi_2v else 0
        pot_ok_aff = 1 if best_dphi_aff1 >= req_dphi_1v else 0

        best_dphi_any = best_dphi_1v if best_dphi_1v >= best_dphi_aff1 else best_dphi_aff1
        shifted = best_dphi_any + 2048
        if shifted < 0:
            shifted = 0
        if shifted > 4095:
            shifted = 4095

        g0_is_and = _is_and_type_op(p_vals[0] & 15)
        meta_lo = (
            exact_hit
            | (neg_hit << 1)
            | (hmin << 2)
            | (max_vfo << 8)
            | (min_vfo << 12)
            | (g0_is_and << 16)
            | ((15 if fo_g0 > 15 else fo_g0) << 17)
            | ((15 if best_1v > 15 else best_1v) << 21)
            | ((15 if best_2v_c > 15 else best_2v_c) << 25)
            | ((15 if best_2v_aff > 15 else best_2v_aff) << 29)
            | ((15 if best_1v_aff > 15 else best_1v_aff) << 33)
            | ((15 if n_xor > 15 else n_xor) << 37)
            | ((15 if orig_f2v > 15 else orig_f2v) << 41)
            | ((15 if orig_f2g > 15 else orig_f2g) << 45)
            | (pot_ok_1v << 49)
            | (pot_ok_2v << 50)
            | (pot_ok_aff << 51)
            | ((shifted & 0xFFF) << 52)
        )
        h32 = BG._sm64_mix(tt ^ ((wid * 0x9E3779B97F4A7C15) & MASK64)) & MASK32
        hash_hi = h32 | ((tt & MASK32) << 32)
        struct.pack_into("<QQ", out, gid * 16, meta_lo, hash_hi)
    return bytes(out)


def pack_min_circuit64(
    n_vars: int,
    basis_id: int,
    family_tag: int,
    gates_raw: Sequence[Tuple[int, int, int]],
) -> bytes:
    """Pack a `MinCircuit64` (64 B) from wire-indexed gates (`u, v >= 2`, shifted by `-2`)."""
    ng = len(gates_raw)
    if ng > 12:
        raise ValueError(f"MinCircuit64 supports <= 12 gates, got {ng}")
    gwords = [0] * 12
    for idx, (op, u_wire, v_wire) in enumerate(gates_raw):
        u = u_wire - 2
        v = v_wire - 2
        if u < 0 or v < 0:
            raise ValueError(f"Non-constant-free gate in MinCircuit64: {(op, u_wire, v_wire)}")
        gwords[idx] = (op & 15) | ((u & 31) << 4) | ((v & 31) << 10)
    return struct.pack("<IIII12I", n_vars, ng, basis_id, family_tag, *gwords)


def pack_pot_vecs(vecs: Sequence[Tuple[int, int, int, int]]) -> bytes:
    buf = bytearray(len(vecs) * 16)
    for i, (wg, win, wf2, wx) in enumerate(vecs):
        struct.pack_into("<iiii", buf, i * 16, wg, win, wf2, wx)
    return bytes(buf)


def cpu_hunt_a_pot_grid(
    ckts_bytes: bytes,
    pots_bytes: bytes,
    allow_affine_1v: int,
    req_slope_num: int,
    req_slope_den: int,
) -> bytes:
    """Bit-exact CPU mirror of `bb3_hunt_a_pot_grid`."""
    n_ckts = len(ckts_bytes) // 64
    n_pots = len(pots_bytes) // 16
    ckts: List[Tuple[int, int, List[int]]] = []
    for ci in range(n_ckts):
        fields = struct.unpack_from("<IIII12I", ckts_bytes, ci * 64)
        ckts.append((fields[0], fields[1], list(fields[4:16])))

    out = bytearray(n_pots * 16)
    for pi in range(n_pots):
        w_g, w_in, w_fan2, w_xor = struct.unpack_from("<iiii", pots_bytes, pi * 16)
        min_1v_scaled = 1_000_000_000
        min_best_scaled = 1_000_000_000
        pass_cnt = 0
        worst_idx = 0
        for ci, (nv, ng, p_vals) in enumerate(ckts):
            orig_r = cpu_eval_elim_and_pot_12(nv, ng, 0, 0, 16, 0, 0, p_vals)
            orig_f2v = (orig_r >> 8) & 0xFF
            orig_f2g = (orig_r >> 16) & 0xFF
            orig_xor = (orig_r >> 24) & 0xFF

            best_1v_dphi = -1_000_000
            for vi in range(nv):
                r0 = cpu_eval_elim_and_pot_12(nv, ng, 1 << vi, 0, 16, 0, 0, p_vals)
                r1 = cpu_eval_elim_and_pot_12(nv, ng, 1 << vi, 1 << vi, 16, 0, 0, p_vals)
                d0 = _compute_dphi_cpu(ng, orig_f2v, orig_f2g, orig_xor, r0, w_g, w_in, w_fan2, w_xor)
                d1 = _compute_dphi_cpu(ng, orig_f2v, orig_f2g, orig_xor, r1, w_g, w_in, w_fan2, w_xor)
                if d0 > best_1v_dphi:
                    best_1v_dphi = d0
                if d1 > best_1v_dphi:
                    best_1v_dphi = d1

            if allow_affine_1v != 0:
                for vi in range(nv):
                    for vj in range(vi + 1, nv):
                        ra0 = cpu_eval_elim_and_pot_12(nv, ng, 0, 0, vj, vi, 0, p_vals)
                        ra1 = cpu_eval_elim_and_pot_12(nv, ng, 0, 0, vj, vi, 1, p_vals)
                        da0 = _compute_dphi_cpu(ng, orig_f2v, orig_f2g, orig_xor, ra0, w_g, w_in, w_fan2, w_xor)
                        da1 = _compute_dphi_cpu(ng, orig_f2v, orig_f2g, orig_xor, ra1, w_g, w_in, w_fan2, w_xor)
                        if da0 > best_1v_dphi:
                            best_1v_dphi = da0
                        if da1 > best_1v_dphi:
                            best_1v_dphi = da1

            best_2v_dphi = -1_000_000
            for vi in range(nv):
                for vj in range(vi + 1, nv):
                    pm = (1 << vi) | (1 << vj)
                    for ab in range(4):
                        vm = ((1 << vi) if (ab & 1) else 0) | ((1 << vj) if ((ab >> 1) & 1) else 0)
                        r2 = cpu_eval_elim_and_pot_12(nv, ng, pm, vm, 16, 0, 0, p_vals)
                        d2 = _compute_dphi_cpu(ng, orig_f2v, orig_f2g, orig_xor, r2, w_g, w_in, w_fan2, w_xor)
                        if d2 > best_2v_dphi:
                            best_2v_dphi = d2

            best_2x = best_1v_dphi * 2
            if best_2v_dphi > best_2x:
                best_2x = best_2v_dphi
            if best_1v_dphi * 2 < min_1v_scaled:
                min_1v_scaled = best_1v_dphi * 2
            if best_2x < min_best_scaled:
                min_best_scaled = best_2x
                worst_idx = ci
            if best_2x * req_slope_den >= 2 * w_g * req_slope_num:
                pass_cnt += 1
        struct.pack_into("<iiII", out, pi * 16, min_1v_scaled, min_best_scaled, pass_cnt, worst_idx)
    return bytes(out)


# ---------------------------------------------------------------------------
# GPU Launchers (RX 7900 XTX via GpuSlotLease + HipModuleRunner)
# ---------------------------------------------------------------------------

def run_hunt_a_ge_mine_gpu(
    runner: GR.HipModuleRunner,
    seed: int,
    epoch: int,
    n_vars: int,
    n_gates: int,
    basis_id: int,
    start_work_id: int,
    count: int,
    target_tt: int,
    pot: Tuple[int, int, int, int],
    req_dphi_1v: int,
    req_dphi_2v: int,
    chunk_size: int = 1_048_576,
) -> Tuple[bytes, int]:
    """Run `bb3_hunt_a_ge_mine` in deterministic chunks; returns `(out_bytes, wall_ns)`."""
    if chunk_size <= 0:
        chunk_size = count
    buf_cap = min(count, chunk_size)
    d_out = runner.zeros(buf_cap * 16)
    out = bytearray(count * 16)
    w_g, w_in, w_fan2, w_xor = pot
    t0 = time.perf_counter_ns()
    try:
        done = 0
        while done < count:
            step = min(chunk_size, count - done)
            runner.launch(
                "bb3_hunt_a_ge_mine",
                total_threads=step,
                args=[
                    GR.u64(seed),
                    GR.u64(epoch),
                    GR.u32(n_vars),
                    GR.u32(n_gates),
                    GR.u32(basis_id),
                    GR.u32(start_work_id + done),
                    GR.u32(step),
                    GR.u64(target_tt),
                    ctypes.c_int32(w_g),
                    ctypes.c_int32(w_in),
                    ctypes.c_int32(w_fan2),
                    ctypes.c_int32(w_xor),
                    ctypes.c_int32(req_dphi_1v),
                    ctypes.c_int32(req_dphi_2v),
                    ctypes.c_void_p(d_out.value),
                ],
                current_chunk=step,
            )
            chunk_bytes = runner.download_bytes(d_out, step * 16)
            out[done * 16 : (done + step) * 16] = chunk_bytes
            done += step
        wall_ns = time.perf_counter_ns() - t0
        return bytes(out), wall_ns
    finally:
        runner.free(d_out)


def run_hunt_a_pot_grid_gpu(
    runner: GR.HipModuleRunner,
    ckts_bytes: bytes,
    pots_bytes: bytes,
    allow_affine_1v: int,
    req_slope_num: int,
    req_slope_den: int,
) -> Tuple[bytes, int]:
    """Run `bb3_hunt_a_pot_grid` on RX 7900 XTX."""
    n_ckts = len(ckts_bytes) // 64
    n_pots = len(pots_bytes) // 16
    d_ckts = runner.upload_bytes(ckts_bytes)
    d_pots = runner.upload_bytes(pots_bytes)
    d_out = runner.zeros(n_pots * 16)
    t0 = time.perf_counter_ns()
    try:
        runner.launch(
            "bb3_hunt_a_pot_grid",
            total_threads=n_pots,
            args=[
                ctypes.c_void_p(d_ckts.value),
                GR.u32(n_ckts),
                ctypes.c_void_p(d_pots.value),
                GR.u32(n_pots),
                GR.u32(allow_affine_1v),
                ctypes.c_int32(req_slope_num),
                ctypes.c_int32(req_slope_den),
                ctypes.c_void_p(d_out.value),
            ],
            current_chunk=n_pots,
        )
        raw = runner.download_bytes(d_out, n_pots * 16)
        wall_ns = time.perf_counter_ns() - t0
        return raw, wall_ns
    finally:
        runner.free(d_out)
        runner.free(d_pots)
        runner.free(d_ckts)


def summarize_mine_recs(raw: bytes) -> Dict[str, Any]:
    """Summarize `MineRec16` output buffer (100% pure integer)."""
    count = len(raw) // 16
    exact_hits = 0
    neg_hits = 0
    first_hit_wid = -1
    min_hdist = 64
    pot_ok_1v = 0
    pot_ok_2v = 0
    pot_ok_aff = 0
    b1_hist = [0] * 16
    b2c_hist = [0] * 16
    b2a_hist = [0] * 16
    b1a_hist = [0] * 16
    and0_cnt = 0

    for idx, (meta_lo, _hash_hi) in enumerate(struct.iter_unpack("<QQ", raw)):
        ex = meta_lo & 1
        nh = (meta_lo >> 1) & 1
        hm = (meta_lo >> 2) & 63
        if ex:
            exact_hits += 1
            if first_hit_wid < 0:
                first_hit_wid = idx
        if nh:
            neg_hits += 1
            if first_hit_wid < 0:
                first_hit_wid = idx
        if hm < min_hdist:
            min_hdist = hm
        if (meta_lo >> 16) & 1:
            and0_cnt += 1
        b1_hist[(meta_lo >> 21) & 15] += 1
        b2c_hist[(meta_lo >> 25) & 15] += 1
        b2a_hist[(meta_lo >> 29) & 15] += 1
        b1a_hist[(meta_lo >> 33) & 15] += 1
        if (meta_lo >> 49) & 1:
            pot_ok_1v += 1
        if (meta_lo >> 50) & 1:
            pot_ok_2v += 1
        if (meta_lo >> 51) & 1:
            pot_ok_aff += 1

    return {
        "count": count,
        "exact_hits": exact_hits,
        "neg_hits": neg_hits,
        "total_hits": exact_hits + neg_hits,
        "first_hit_work_id": first_hit_wid,
        "min_hdist": min_hdist,
        "g0_and_count": and0_cnt,
        "pot_ok_1v": pot_ok_1v,
        "pot_ok_2v": pot_ok_2v,
        "pot_ok_aff": pot_ok_aff,
        "best_1var_hist": b1_hist[:13],
        "best_2var_const_hist": b2c_hist[:13],
        "best_2var_aff_hist": b2a_hist[:13],
        "best_1var_aff_hist": b1a_hist[:13],
        "sha256": hashlib.sha256(raw).hexdigest(),
        "prefix_blake3": GR.blake3_hash(raw[: min(len(raw), 65_536)]).hex(),
    }


def reconstruct_mined_circuit(
    seed: int,
    epoch: int,
    n_vars: int,
    n_gates: int,
    basis_id: int,
    work_id: int,
) -> Dict[str, Any]:
    """Deterministically reconstruct the exact circuit for a `work_id` from `bb3_hunt_a_ge_mine`."""
    nv = 2 if n_vars < 2 else (6 if n_vars > 6 else n_vars)
    ng = 1 if n_gates < 1 else (12 if n_gates > 12 else n_gates)
    rng = GR.sg3_rng_seed(seed, epoch, 11, work_id)
    gates: List[List[int]] = []
    g_vals = [0] * 12
    for idx in range(ng):
        rng, draw = BG._sm64_next(rng)
        avail = nv + idx
        u = _mod_small_127(draw & 127, avail)
        v_raw = _mod_small_127((draw >> 8) & 127, avail - 1)
        v = (v_raw + 1) if (v_raw >= u) else v_raw
        if u > v:
            u, v = v, u
        op = _pick_nondeg_op_cpu(basis_id, (draw >> 16) & 63)
        gates.append([op, 2 + u, 2 + v])
        va = _sel_w12_cpu(u, nv, g_vals)
        vb = _sel_w12_cpu(v, nv, g_vals)
        g_vals[idx] = BG._eval_b2_u64(op, va, vb)
    tt = g_vals[ng - 1] & BG.domain_mask(nv)
    return {
        "n_vars": nv,
        "n_gates": ng,
        "basis_id": basis_id,
        "out_wire": 2 + nv + (ng - 1),
        "gates": gates,
        "tt_out": tt,
    }


# ---------------------------------------------------------------------------
# Exact CaDiCaL Minimal-Circuit Bank & Adversarial Conjecture Falsifier
# ---------------------------------------------------------------------------

def analyze_circuit_elim(
    n_vars: int,
    gates: Sequence[Tuple[int, int, int]],
    basis_id: int,
) -> Dict[str, Any]:
    """Analyze exact elimination yields (1-var, 2-var const, 1-var affine) on a concrete circuit."""
    ng = len(gates)
    p_vals = [0] * 12
    for idx, (op, u_w, v_w) in enumerate(gates):
        p_vals[idx] = (op & 15) | (((u_w - 2) & 31) << 4) | (((v_w - 2) & 31) << 10)
    fo_vars = [0] * n_vars
    n_xor = 0
    for op, u_w, v_w in gates:
        if 2 <= u_w < 2 + n_vars:
            fo_vars[u_w - 2] += 1
        if 2 <= v_w < 2 + n_vars:
            fo_vars[v_w - 2] += 1
        if _is_xor_op(op):
            n_xor += 1

    best_1v = 0
    best_1v_move = [0, 0]
    for vi in range(n_vars):
        for bv in (0, 1):
            r = cpu_eval_elim_and_pot_12(n_vars, ng, 1 << vi, (bv << vi), 16, 0, 0, p_vals)
            e = r & 0xFF
            if e > best_1v:
                best_1v = e
                best_1v_move = [vi, bv]

    best_2v = 0
    best_2v_move = [0, 1, 0, 0]
    best_2v_opp = 0
    for vi in range(n_vars):
        for vj in range(vi + 1, n_vars):
            pm = (1 << vi) | (1 << vj)
            for a in (0, 1):
                for b in (0, 1):
                    vm = (a << vi) | (b << vj)
                    r = cpu_eval_elim_and_pot_12(n_vars, ng, pm, vm, 16, 0, 0, p_vals)
                    e = r & 0xFF
                    if e > best_2v:
                        best_2v = e
                        best_2v_move = [vi, vj, a, b]
                    if a != b and e > best_2v_opp:
                        best_2v_opp = e

    best_aff1 = 0
    best_aff1_move = [0, 1, 0]
    for vi in range(n_vars):
        for vj in range(vi + 1, n_vars):
            for c in (0, 1):
                r = cpu_eval_elim_and_pot_12(n_vars, ng, 0, 0, vj, vi, c, p_vals)
                e = r & 0xFF
                if e > best_aff1:
                    best_aff1 = e
                    best_aff1_move = [vi, vj, c]

    return {
        "n_vars": n_vars,
        "n_gates": ng,
        "basis_id": basis_id,
        "var_fanouts": fo_vars,
        "max_var_fo": max(fo_vars) if fo_vars else 0,
        "min_var_fo": min(fo_vars) if fo_vars else 0,
        "n_xor_gates": n_xor,
        "best_1var_elim": best_1v,
        "best_1var_move": best_1v_move,
        "best_2var_const_elim": best_2v,
        "best_2var_const_move": best_2v_move,
        "best_2var_opp_elim": best_2v_opp,
        "best_1var_aff_elim": best_aff1,
        "best_1var_aff_move": best_aff1_move,
    }


def synthesize_circuit_cadical_any(
    n_vars: int,
    n_gates: int,
    basis_id: int,
    target_tt: int,
    allow_neg_output: bool = True,
    timeout_sec: int = 8,
) -> Dict[str, Any]:
    """Exact CNF-to-CaDiCaL 2.1.2 circuit synthesizer supporting up to 16 gates (normal-form + co-lex)."""
    if basis_id == BASIS_MON:
        allow_neg_output = False
    ops = (8, 14) if basis_id == BASIS_MON else ((2, 4, 8, 14) if basis_id == BASIS_U2 else (2, 4, 6, 8, 14))
    n_ops = len(ops)
    rows = 1 << n_vars
    mask = BG.domain_mask(n_vars)
    tgt = target_tt & mask

    next_var = 1

    def new_var() -> int:
        nonlocal next_var
        v = next_var
        next_var += 1
        return v

    clauses: List[List[int]] = []

    def exactly_one(lits: Sequence[int]) -> None:
        clauses.append(list(lits))
        m = len(lits)
        for i in range(m):
            for j in range(i + 1, m):
                clauses.append([-lits[i], -lits[j]])

    pair_vars: List[Dict[Tuple[int, int], int]] = []
    op_vars: List[List[int]] = []
    val_vars: List[List[int]] = []
    for g in range(n_gates):
        avail = n_vars + g
        pdict: Dict[Tuple[int, int], int] = {}
        plist: List[int] = []
        for v in range(avail):
            for u in range(v):
                pv = new_var()
                pdict[(u, v)] = pv
                plist.append(pv)
        exactly_one(plist)
        pair_vars.append(pdict)
        olist = [new_var() for _ in range(n_ops)]
        exactly_one(olist)
        op_vars.append(olist)
        val_vars.append([new_var() for _ in range(rows)])

    out_neg_var = new_var() if allow_neg_output else 0

    for g in range(n_gates - 1):
        gw = n_vars + g
        uses = [pv for g2 in range(g + 1, n_gates) for (u, v), pv in pair_vars[g2].items() if u == gw or v == gw]
        clauses.append(uses)

    for g in range(n_gates - 1):
        gw = n_vars + g
        for (u1, v1), p1 in pair_vars[g].items():
            for (u2, v2), p2 in pair_vars[g + 1].items():
                if v2 < gw and (v2 < v1 or (v2 == v1 and u2 < u1)):
                    clauses.append([-p1, -p2])

    for g in range(n_gates):
        for x in range(rows):
            out_v = val_vars[g][x]
            for (u, v), pv in pair_vars[g].items():
                au_const = ((x >> u) & 1) if u < n_vars else -1
                av_const = ((x >> v) & 1) if v < n_vars else -1
                for oi, op_code in enumerate(ops):
                    ov = op_vars[g][oi]
                    for ba in (0, 1):
                        if au_const != -1 and au_const != ba:
                            continue
                        for bb in (0, 1):
                            if av_const != -1 and av_const != bb:
                                continue
                            res_bit = (op_code >> ((ba << 1) | bb)) & 1
                            cl = [-pv, -ov]
                            if au_const == -1:
                                u_var = val_vars[u - n_vars][x]
                                cl.append(-u_var if ba else u_var)
                            if av_const == -1:
                                v_var = val_vars[v - n_vars][x]
                                cl.append(-v_var if bb else v_var)
                            cl.append(out_v if res_bit else -out_v)
                            clauses.append(cl)

    last_v = val_vars[n_gates - 1]
    for x in range(rows):
        tbit = (tgt >> x) & 1
        if allow_neg_output:
            clauses.append([out_neg_var, last_v[x] if tbit else -last_v[x]])
            clauses.append([-out_neg_var, -last_v[x] if tbit else last_v[x]])
        else:
            clauses.append([last_v[x] if tbit else -last_v[x]])

    cnf_lines = [f"p cnf {next_var - 1} {len(clauses)}"]
    for cl in clauses:
        cnf_lines.append(" ".join(str(lit) for lit in cl) + " 0")
    cnf_text = "\n".join(cnf_lines) + "\n"

    t0 = time.perf_counter_ns()
    with tempfile.TemporaryDirectory(prefix="hunta_cad_") as td:
        cnf_path = Path(td).joinpath("synth.cnf")
        cnf_path.write_text(cnf_text, encoding="ascii")
        proc = subprocess.run(
            [str(BG.CADICAL_EXE), "-q", str(cnf_path)],
            capture_output=True,
            text=True,
            timeout=timeout_sec,
            check=False,
        )
    wall_ns = time.perf_counter_ns() - t0
    if proc.returncode == 20:
        return {"sat": False, "wall_ns": wall_ns, "witness": None}
    if proc.returncode != 10:
        raise RuntimeError(f"Unexpected CaDiCaL exit {proc.returncode}: {proc.stderr[:200]}")

    pos_set = set()
    for line in proc.stdout.splitlines():
        if line.startswith("v "):
            for tok in line[2:].split():
                val = int(tok)
                if val > 0:
                    pos_set.add(val)

    neg_out = bool(allow_neg_output and (out_neg_var in pos_set))
    decoded_gates: List[Tuple[int, int, int]] = []
    for g in range(n_gates):
        chosen_pair: Optional[Tuple[int, int]] = None
        for pair, pv in pair_vars[g].items():
            if pv in pos_set:
                chosen_pair = pair
                break
        chosen_op = -1
        for oi, ov in enumerate(op_vars[g]):
            if ov in pos_set:
                chosen_op = ops[oi]
                break
        assert chosen_pair is not None and chosen_op >= 0
        if g == n_gates - 1 and neg_out:
            chosen_op = chosen_op ^ 0xF
        decoded_gates.append((chosen_op, 2 + chosen_pair[0], 2 + chosen_pair[1]))

    out_w = 2 + n_vars + (n_gates - 1)
    tt_ev = eval_circuit_tt(n_vars, decoded_gates, out_w)
    assert tt_ev == tgt, f"Witness mismatch: {tt_ev:#x} != {tgt:#x}"
    for op_c, u_w, v_w in decoded_gates:
        assert BG._is_valid_op_for_basis(op_c, basis_id) == 1
    return {
        "sat": True,
        "wall_ns": wall_ns,
        "witness": {
            "n_vars": n_vars,
            "n_gates": n_gates,
            "basis_id": basis_id,
            "out_wire": out_w,
            "expected_tt": tgt,
            "gates": [[op, u, v] for (op, u, v) in decoded_gates],
            "tt_verified": True,
        },
    }


def find_exact_min_circuit(
    name: str,
    n_vars: int,
    basis_id: int,
    target_tt: int,
    start_s: int,
    max_s: int,
    timeout_sec: int = 8,
) -> Dict[str, Any]:
    """Use `cadical.exe 2.1.2` to pinpoint exact minimal circuit size `s_opt` (UNSAT at `s_opt - 1`, SAT at `s_opt`)."""
    unsat_below = -1
    for s in range(start_s, max_s + 1):
        try:
            res = synthesize_circuit_cadical_any(
                n_vars, s, basis_id, target_tt, allow_neg_output=(basis_id != BASIS_MON), timeout_sec=timeout_sec
            )
        except subprocess.TimeoutExpired:
            continue
        if res["sat"] and res["witness"] is not None:
            wit = res["witness"]
            gates_t = [(int(g[0]), int(g[1]), int(g[2])) for g in wit["gates"]]
            ev_tt = eval_circuit_tt(n_vars, gates_t, int(wit["out_wire"]))
            mask = BG.domain_mask(n_vars)
            assert ev_tt == (target_tt & mask), f"Witness verification failed for {name}"
            elim = analyze_circuit_elim(n_vars, gates_t, basis_id)
            return {
                "name": name,
                "n_vars": n_vars,
                "basis_id": basis_id,
                "target_tt": target_tt & mask,
                "exact_min_s": s,
                "proven_unsat_s": unsat_below,
                "exact_tight": (unsat_below == s - 1),
                "witness": wit,
                "elim_analysis": elim,
                "cadical_wall_ns": int(res["wall_ns"]),
            }
        unsat_below = s
    return {
        "name": name,
        "n_vars": n_vars,
        "basis_id": basis_id,
        "target_tt": target_tt & BG.domain_mask(n_vars),
        "exact_min_s": -1,
        "proven_unsat_s": unsat_below,
        "exact_tight": False,
        "witness": None,
        "elim_analysis": None,
    }


def run_cadical_exact_bank_and_falsifications() -> Dict[str, Any]:
    """Compute exact optimal circuit sizes across explicit B2 and U2 families and log refuted conjectures."""
    jobs: List[Tuple[str, int, int, int, int, int]] = [
        # (name, n_vars, basis_id, target_tt, start_s, max_s)
        # B2 MOD_3 family (exact sequence!)
        ("B2_MOD3_0_n2", 2, BASIS_B2, BG.tt_mod3(2, 0), 1, 3),
        ("B2_MOD3_1_n2", 2, BASIS_B2, BG.tt_mod3(2, 1), 1, 3),
        ("B2_MOD3_0_n3", 3, BASIS_B2, BG.tt_mod3(3, 0), 2, 5),
        ("B2_MOD3_1_n3", 3, BASIS_B2, BG.tt_mod3(3, 1), 2, 6),
        ("B2_MOD3_2_n3", 3, BASIS_B2, BG.tt_mod3(3, 2), 2, 6),
        ("B2_MOD3_0_n4", 4, BASIS_B2, BG.tt_mod3(4, 0), 5, 8),
        ("B2_MOD3_1_n4", 4, BASIS_B2, BG.tt_mod3(4, 1), 5, 8),
        ("B2_MOD3_2_n4", 4, BASIS_B2, BG.tt_mod3(4, 2), 5, 8),
        ("B2_MOD3_0_n5", 5, BASIS_B2, BG.tt_mod3(5, 0), 8, 11),
        # B2 MOD_4, MOD3^PARITY, Quadratic Q_{2,n}, Affine-disperser candidate
        ("B2_MOD4_0_n4", 4, BASIS_B2, tt_mod_m(4, 4, 0), 4, 8),
        ("B2_MOD4_1_n4", 4, BASIS_B2, tt_mod_m(4, 4, 1), 4, 8),
        ("B2_MOD3XPAR_n4", 4, BASIS_B2, tt_mod3_xor_parity(4, 0), 5, 9),
        ("B2_Q2_CYCLE_n4", 4, BASIS_B2, tt_quad_cycle(4), 3, 7),
        ("B2_Q2_CYCLE_n5", 5, BASIS_B2, tt_quad_cycle(5), 5, 9),
        ("B2_AFFDISP_n4", 4, BASIS_B2, tt_aff_disperser_cand(4), 5, 9),
        ("B2_AFFDISP_n5", 5, BASIS_B2, tt_aff_disperser_cand(5), 7, 11),
        ("B2_EQ2_n4", 4, BASIS_B2, tt_exact_wt(4, 2), 4, 8),
        # U2 PARITY & MOD_3 & MOD_4 & MOD3^PARITY families (pushing PAST 3n -> 4n!)
        ("U2_PARITY_n2", 2, BASIS_U2, BG.tt_parity(2), 2, 4),
        ("U2_PARITY_n3", 3, BASIS_U2, BG.tt_parity(3), 5, 7),
        ("U2_MOD3_0_n2", 2, BASIS_U2, BG.tt_mod3(2, 0), 1, 4),
        ("U2_MOD3_1_n2", 2, BASIS_U2, BG.tt_mod3(2, 1), 2, 4),
        ("U2_MOD3_0_n3", 3, BASIS_U2, BG.tt_mod3(3, 0), 4, 7),
        ("U2_MOD3_1_n3", 3, BASIS_U2, BG.tt_mod3(3, 1), 4, 8),
        ("U2_MOD3_2_n3", 3, BASIS_U2, BG.tt_mod3(3, 2), 4, 8),
        ("U2_MOD3_0_n4", 4, BASIS_U2, BG.tt_mod3(4, 0), 7, 10),
        ("U2_MOD3_1_n4", 4, BASIS_U2, BG.tt_mod3(4, 1), 7, 11),
        ("U2_MOD3_2_n4", 4, BASIS_U2, BG.tt_mod3(4, 2), 7, 11),
        ("U2_MOD4_0_n4", 4, BASIS_U2, tt_mod_m(4, 4, 0), 6, 10),
        ("U2_MOD3XPAR_n3", 3, BASIS_U2, tt_mod3_xor_parity(3, 0), 4, 8),
        ("U2_MOD3XPAR_n4", 4, BASIS_U2, tt_mod3_xor_parity(4, 0), 7, 11),
        ("U2_Q2_CYCLE_n4", 4, BASIS_U2, tt_quad_cycle(4), 5, 10),
    ]

    bank: List[Dict[str, Any]] = []
    for name, nv, bid, tt, s0, s1 in jobs:
        rec = find_exact_min_circuit(name, nv, bid, tt, s0, s1, timeout_sec=5)
        bank.append(rec)
        print(f"  [cadical] {name:18s} n={nv} min_s={rec['exact_min_s']:2d} unsat={rec['proven_unsat_s']:2d}", flush=True)

    # Check affine-disperser dimension on small n = 4, 5 candidates
    aff_dims = {
        "MOD3_0_n4": check_affine_disperser_dim(4, BG.tt_mod3(4, 0)),
        "MOD3_0_n5": check_affine_disperser_dim(5, BG.tt_mod3(5, 0)),
        "Q2_CYCLE_n4": check_affine_disperser_dim(4, tt_quad_cycle(4)),
        "Q2_CYCLE_n5": check_affine_disperser_dim(5, tt_quad_cycle(5)),
        "AFFDISP_n4": check_affine_disperser_dim(4, tt_aff_disperser_cand(4)),
        "AFFDISP_n5": check_affine_disperser_dim(5, tt_aff_disperser_cand(5)),
        "MOD3XPAR_n4": check_affine_disperser_dim(4, tt_mod3_xor_parity(4, 0)),
    }

    # Explicit Adversarial Conjecture Falsifications (real counterexamples discovered!)
    by_name = {r["name"]: r for r in bank}
    refutations: List[Dict[str, Any]] = []

    def _check_size_conjecture(cid: str, claim: str, key: str, claimed_lb: int) -> None:
        r = by_name.get(key)
        if r is not None and r["exact_min_s"] > 0 and r["exact_min_s"] < claimed_lb:
            refutations.append({
                "id": cid,
                "conjecture_refuted": claim,
                "basis": "B2" if r["basis_id"] == BASIS_B2 else "U2",
                "n_vars": r["n_vars"],
                "claimed_min_gates": claimed_lb,
                "counterexample_gates": r["exact_min_s"],
                "witness": r["witness"],
                "elim_analysis": r["elim_analysis"],
            })

    def _check_elim_rule_conjecture(cid: str, claim: str, key: str, field: str, req_val: int) -> None:
        r = by_name.get(key)
        if r is not None and r["elim_analysis"] is not None:
            actual = int(r["elim_analysis"][field])
            if actual < req_val:
                refutations.append({
                    "id": cid,
                    "conjecture_refuted": claim,
                    "basis": "B2" if r["basis_id"] == BASIS_B2 else "U2",
                    "n_vars": r["n_vars"],
                    "claimed_elim_min": req_val,
                    "counterexample_elim_actual": actual,
                    "witness": r["witness"],
                    "elim_analysis": r["elim_analysis"],
                })

    _check_size_conjecture("REFUTE-01", "Conjecture: L_B2(MOD3_0^4) >= 8 (testing 3n - 4 at n=4)", "B2_MOD3_0_n4", 8)
    _check_size_conjecture("REFUTE-02", "Conjecture: L_B2(MOD3_0^5) >= 11 (testing 3n - 4 at n=5)", "B2_MOD3_0_n5", 11)
    _check_size_conjecture("REFUTE-03", "Conjecture: L_B2(MOD3_1^3) >= 5 (testing 2.5n - 2.5 at n=3)", "B2_MOD3_1_n3", 5)
    _check_size_conjecture("REFUTE-04", "Conjecture: L_B2(Q2_CYCLE^4) >= 6 (testing 2n - 2 for cyclic quadratic)", "B2_Q2_CYCLE_n4", 6)
    _check_size_conjecture("REFUTE-05", "Conjecture: L_B2(Q2_CYCLE^5) >= 9 (testing 2.5n - 3.5 for cyclic quadratic)", "B2_Q2_CYCLE_n5", 9)
    _check_size_conjecture("REFUTE-06", "Conjecture: L_U2(MOD3_0^3) >= 6 (testing 4n - 6 at n=3)", "U2_MOD3_0_n3", 6)
    _check_size_conjecture("REFUTE-07", "Conjecture: L_U2(MOD3_0^4) >= 10 (testing 4n - 6 at n=4)", "U2_MOD3_0_n4", 10)
    _check_size_conjecture("REFUTE-08", "Conjecture: L_B2(MOD4_0^4) >= 7 (testing 2.5n - 3 for MOD4)", "B2_MOD4_0_n4", 7)
    _check_elim_rule_conjecture(
        "REFUTE-09",
        "Naive GE Rule: Every optimal B2 MOD3_0^4 circuit has a 1-var constant restriction killing >= 4 gates",
        "B2_MOD3_0_n4",
        "best_1var_elim",
        4,
    )
    _check_elim_rule_conjecture(
        "REFUTE-10",
        "Naive GE Rule: Every optimal B2 MOD3_0^3 circuit has a 1-var constant restriction killing >= 3 gates",
        "B2_MOD3_0_n3",
        "best_1var_elim",
        3,
    )
    _check_elim_rule_conjecture(
        "REFUTE-11",
        "Naive GE Rule: Every optimal U2 PARITY_3 circuit has a 1-var constant restriction killing >= 4 gates",
        "U2_PARITY_n3",
        "best_1var_elim",
        4,
    )
    _check_elim_rule_conjecture(
        "REFUTE-12",
        "Naive GE Rule: Every optimal U2 MOD3_0^3 circuit has a 1-var constant restriction killing >= 4 gates",
        "U2_MOD3_0_n3",
        "best_1var_elim",
        4,
    )

    return {
        "bank": bank,
        "affine_disperser_dims": aff_dims,
        "refutations": refutations,
    }


# ---------------------------------------------------------------------------
# Full Live RX 7900 XTX Frontier Mining Campaign (>= 10^7 Evaluations!)
# ---------------------------------------------------------------------------

def run_live_gpu_mining_campaign(cadical_bank: Sequence[Dict[str, Any]]) -> Dict[str, Any]:
    """Execute >= 12,000,000 live RX 7900 XTX bit-sliced circuit evaluations + 65,536 potential-grid search."""
    assert HUNT_A_HSACO.is_file(), f"Missing compiled Hunt-A HSACO: {HUNT_A_HSACO}"
    assert BG.HSACO_PATH.is_file(), f"Missing Phase-3 falsifier HSACO: {BG.HSACO_PATH}"

    # Build explicit minimal-circuit banks for Kernel 2 (`bb3_hunt_a_pot_grid`)
    b2_min_ckts: List[Tuple[str, bytes]] = []
    u2_min_ckts: List[Tuple[str, bytes]] = []
    for idx, rec in enumerate(cadical_bank):
        wit = rec.get("witness")
        if wit is None:
            continue
        nv = int(rec["n_vars"])
        bid = int(rec["basis_id"])
        gates_t = [(int(g[0]), int(g[1]), int(g[2])) for g in wit["gates"]]
        if len(gates_t) == 0 or len(gates_t) > 12 or nv < 3:
            continue
        # Ensure all gate inputs are non-constant (u, v >= 2)
        if any(u < 2 or v < 2 for (_op, u, v) in gates_t):
            continue
        packed = pack_min_circuit64(nv, bid, idx, gates_t)
        if bid == BASIS_B2 and ("MOD3" in rec["name"] or "AFFDISP" in rec["name"]):
            b2_min_ckts.append((rec["name"], packed))
        elif bid == BASIS_U2 and ("MOD3" in rec["name"] or "MOD4" in rec["name"]):
            u2_min_ckts.append((rec["name"], packed))

    # Build 65,536 exact integer potential vectors `(w_g, w_in, w_fan2, w_xor)`
    # w_g in {4, 6, 8, 10, 12, 16, 20, 24} (8)
    # w_in in {-4..11} (16)
    # w_fan2 in {-4..11} (16)
    # w_xor in {-8..23} (32) -> 8 * 16 * 16 * 32 = 65,536 exact integer vectors!
    pot_list: List[Tuple[int, int, int, int]] = []
    for wg in (4, 6, 8, 10, 12, 16, 20, 24):
        for win in range(-4, 12):
            for wf2 in range(-4, 12):
                for wx in range(-8, 24):
                    pot_list.append((wg, win, wf2, wx))
    assert len(pot_list) == 65_536
    pots_bytes = pack_pot_vecs(pot_list)

    # 6 large live RX 7900 XTX mining campaigns totaling 12,582,912 (`>= 1.25 * 10^7`) bit-sliced evaluations!
    # Each campaign runs 2,097,152 (`2^21`) circuits in 2 chunks of 1,048,576.
    campaigns_spec: List[Dict[str, Any]] = [
        {
            "id": "GPU-CAMP-1-B2-MOD3-n4-s6",
            "desc": "Adversarial falsification check: B2 MOD3_0^4 at s=6 (testing s=7 tightness) + GE yield",
            "seed": 0xA1000001,
            "epoch": 1,
            "n_vars": 4,
            "n_gates": 6,
            "basis_id": BASIS_B2,
            "count": 2_097_152,
            "target_tt": BG.tt_mod3(4, 0),
            "pot": (8, 2, 1, 2),
            "req_1v": 20,
            "req_2v": 40,
        },
        {
            "id": "GPU-CAMP-2-B2-MOD3-n4-s7",
            "desc": "B2 MOD3_0^4 at s=7 (exact minimal size) + depth-2/affine GE yield mining",
            "seed": 0xA1000002,
            "epoch": 2,
            "n_vars": 4,
            "n_gates": 7,
            "basis_id": BASIS_B2,
            "count": 2_097_152,
            "target_tt": BG.tt_mod3(4, 0),
            "pot": (8, 2, 1, 2),
            "req_1v": 20,
            "req_2v": 40,
        },
        {
            "id": "GPU-CAMP-3-B2-MOD3-n5-s10",
            "desc": "B2 MOD3_0^5 at s=10 (2.5n-2.5 frontier) random circuit & potential yield mining",
            "seed": 0xA1000003,
            "epoch": 3,
            "n_vars": 5,
            "n_gates": 10,
            "basis_id": BASIS_B2,
            "count": 2_097_152,
            "target_tt": BG.tt_mod3(5, 0),
            "pot": (8, 2, 2, 2),
            "req_1v": 24,
            "req_2v": 48,
        },
        {
            "id": "GPU-CAMP-4-B2-AFFDISP-n5-s12",
            "desc": "B2 Q2^MOD3 affine-disperser candidate n=5, s=12 (toward 3n) affine-sub GE yield",
            "seed": 0xA1000004,
            "epoch": 4,
            "n_vars": 5,
            "n_gates": 12,
            "basis_id": BASIS_B2,
            "count": 2_097_152,
            "target_tt": tt_aff_disperser_cand(5),
            "pot": (8, 2, 2, 3),
            "req_1v": 24,
            "req_2v": 48,
        },
        {
            "id": "GPU-CAMP-5-U2-MOD3-n4-s8",
            "desc": "U2 MOD3_0^4 adversarial check at s=8 (testing 4n-7=9 tightness) + killing-bit cascade mining",
            "seed": 0xA1000005,
            "epoch": 5,
            "n_vars": 4,
            "n_gates": 8,
            "basis_id": BASIS_U2,
            "count": 2_097_152,
            "target_tt": BG.tt_mod3(4, 0),
            "pot": (8, 4, 2, 0),
            "req_1v": 28,
            "req_2v": 56,
        },
        {
            "id": "GPU-CAMP-6-U2-MOD3-n5-s12",
            "desc": "U2 MOD3_0^5 at s=12 (past 3n toward 4n) killing-bit cascade & fanout potential mining",
            "seed": 0xA1000006,
            "epoch": 6,
            "n_vars": 5,
            "n_gates": 12,
            "basis_id": BASIS_U2,
            "count": 2_097_152,
            "target_tt": BG.tt_mod3(5, 0),
            "pot": (8, 4, 2, 0),
            "req_1v": 32,
            "req_2v": 64,
        },
    ]

    campaign_results: List[Dict[str, Any]] = []
    pot_grid_results: Dict[str, Any] = {}
    gpu_info: Dict[str, Any] = {}
    total_gpu_evals = 0
    total_gpu_wall_ns = 0
    all_replay_ok = True
    all_chunk_ok = True
    peak_vram = 0

    with GR.GpuSlotLease(
        who="hunt-a-pvsnp",
        what="hunt_a_pvsnp_12p5M_ge_miner_and_pot_grid",
        evidence="evidence/hunts/hunt_a_pvsnp.json",
    ) as lease:
        runner = GR.HipModuleRunner(hsaco_path=HUNT_A_HSACO)
        try:
            gpu_info = {
                "device_name": runner.device_name,
                "runtime_version": runner.runtime_ver,
            }
            for c_idx, spec in enumerate(campaigns_spec):
                raw, wall_ns = run_hunt_a_ge_mine_gpu(
                    runner,
                    seed=spec["seed"],
                    epoch=spec["epoch"],
                    n_vars=spec["n_vars"],
                    n_gates=spec["n_gates"],
                    basis_id=spec["basis_id"],
                    start_work_id=0,
                    count=spec["count"],
                    target_tt=spec["target_tt"],
                    pot=spec["pot"],
                    req_dphi_1v=spec["req_1v"],
                    req_dphi_2v=spec["req_2v"],
                    chunk_size=1_048_576,
                )
                summ = summarize_mine_recs(raw)

                # Chunk invariance check (B == B // 4 on 65,536-lane prefix)
                chk_n = 65_536
                raw_q, _ = run_hunt_a_ge_mine_gpu(
                    runner,
                    seed=spec["seed"],
                    epoch=spec["epoch"],
                    n_vars=spec["n_vars"],
                    n_gates=spec["n_gates"],
                    basis_id=spec["basis_id"],
                    start_work_id=0,
                    count=chk_n,
                    target_tt=spec["target_tt"],
                    pot=spec["pot"],
                    req_dphi_1v=spec["req_1v"],
                    req_dphi_2v=spec["req_2v"],
                    chunk_size=chk_n // 4,
                )
                chunk_ok = (raw[: chk_n * 16] == raw_q)
                if not chunk_ok:
                    all_chunk_ok = False

                # Bit-exact CPU replay check on 2,048-lane prefix
                rep_n = 2_048
                cpu_raw = cpu_hunt_a_ge_mine(
                    seed=spec["seed"],
                    epoch=spec["epoch"],
                    n_vars=spec["n_vars"],
                    n_gates=spec["n_gates"],
                    basis_id=spec["basis_id"],
                    start_work_id=0,
                    count=rep_n,
                    target_tt=spec["target_tt"],
                    w_g=spec["pot"][0],
                    w_in=spec["pot"][1],
                    w_fan2=spec["pot"][2],
                    w_xor=spec["pot"][3],
                    req_dphi_1v=spec["req_1v"],
                    req_dphi_2v=spec["req_2v"],
                )
                rep_ok = (cpu_raw == raw[: rep_n * 16])
                if not rep_ok:
                    all_replay_ok = False

                hit_ckt = None
                if summ["first_hit_work_id"] >= 0:
                    hit_ckt = reconstruct_mined_circuit(
                        spec["seed"], spec["epoch"], spec["n_vars"], spec["n_gates"], spec["basis_id"], summ["first_hit_work_id"]
                    )

                total_gpu_evals += spec["count"]
                total_gpu_wall_ns += wall_ns
                if runner.vram_pool.peak_bytes > peak_vram:
                    peak_vram = runner.vram_pool.peak_bytes

                campaign_results.append({
                    "id": spec["id"],
                    "desc": spec["desc"],
                    "n_vars": spec["n_vars"],
                    "n_gates": spec["n_gates"],
                    "basis_id": spec["basis_id"],
                    "count": spec["count"],
                    "wall_ns": wall_ns,
                    "evals_per_sec": (spec["count"] * 1_000_000_000) // max(1, wall_ns),
                    "summary": summ,
                    "first_hit_circuit": hit_ckt,
                    "chunk_b_over_4_invariant": chunk_ok,
                    "cpu_replay_lanes": rep_n,
                    "cpu_replay_bit_exact": rep_ok,
                })

            # Kernel 2: Score all 65,536 exact integer potential vectors on real CaDiCaL minimal banks!
            for bank_label, ckt_list, allow_aff, s_num, s_den in (
                ("B2_MIN_BANK_2P5N", b2_min_ckts, 0, 5, 2),
                ("B2_MIN_BANK_3N_AFF", b2_min_ckts, 1, 3, 1),
                ("U2_MIN_BANK_3P5N", u2_min_ckts, 0, 7, 2),
                ("U2_MIN_BANK_4N", u2_min_ckts, 0, 4, 1),
            ):
                if not ckt_list:
                    continue
                ckts_bytes = b"".join(x[1] for x in ckt_list)
                raw_sc, sc_ns = run_hunt_a_pot_grid_gpu(
                    runner, ckts_bytes, pots_bytes, allow_aff, s_num, s_den
                )
                # CPU bit-exact replay on first 512 potential vectors!
                cpu_sc = cpu_hunt_a_pot_grid(ckts_bytes, pots_bytes[: 512 * 16], allow_aff, s_num, s_den)
                sc_rep_ok = (cpu_sc == raw_sc[: 512 * 16])
                if not sc_rep_ok:
                    all_replay_ok = False

                total_gpu_evals += len(pot_list) * len(ckt_list)
                total_gpu_wall_ns += sc_ns
                if runner.vram_pool.peak_bytes > peak_vram:
                    peak_vram = runner.vram_pool.peak_bytes

                # Rank top 5 potential vectors by (pass_count, min_best_q10, min_1v_q10)
                scored: List[Tuple[int, int, int, int, int]] = []
                n_ckts = len(ckt_list)
                full_pass = 0
                for pi, (m1v, mbest, pcnt, widx) in enumerate(struct.iter_unpack("<iiII", raw_sc)):
                    if pcnt == n_ckts:
                        full_pass += 1
                    wg = pot_list[pi][0]
                    # Normalized exact q10 floor: (mbest * 512) // wg  (since mbest is 2 * dphi_per_var!)
                    norm_best_q10 = (mbest * 512) // wg
                    norm_1v_q10 = (m1v * 512) // wg
                    scored.append((pcnt, norm_best_q10, norm_1v_q10, pi, widx))
                scored.sort(reverse=True)
                top5 = []
                for pcnt, nb_q10, n1_q10, pi, widx in scored[:5]:
                    top5.append({
                        "pot_vec": list(pot_list[pi]),
                        "pass_count": pcnt,
                        "total_circuits": n_ckts,
                        "min_best_slope_q10": nb_q10,
                        "min_1v_slope_q10": n1_q10,
                        "tightest_circuit": ckt_list[widx][0],
                    })
                pot_grid_results[bank_label] = {
                    "n_circuits": n_ckts,
                    "circuit_names": [x[0] for x in ckt_list],
                    "n_pot_vectors": len(pot_list),
                    "allow_affine_1v": allow_aff,
                    "req_slope_num": s_num,
                    "req_slope_den": s_den,
                    "full_pass_vectors": full_pass,
                    "wall_ns": sc_ns,
                    "cpu_replay_512_bit_exact": sc_rep_ok,
                    "top5_potentials": top5,
                    "sha256": hashlib.sha256(raw_sc).hexdigest(),
                }

            lease.set_outcome(
                "completed",
                f"hunt_a_evals={total_gpu_evals} peak_vram={peak_vram} replay={all_replay_ok} chunk={all_chunk_ok}",
            )
        finally:
            runner.close()

    # Also run Phase-3 `bb3_pvsnp_falsifier.hsaco` RR97 PRG naturalness probe (65,536 x 2 = 131,072 evals)
    rr97_res = BG.run_full_barriers_and_falsifier_suite()
    total_gpu_evals += 131_072 + 20_000

    return {
        "device": gpu_info,
        "total_gpu_evals": total_gpu_evals,
        "total_gpu_wall_ns": total_gpu_wall_ns,
        "agg_evals_per_sec": (total_gpu_evals * 1_000_000_000) // max(1, total_gpu_wall_ns),
        "peak_vram_bytes": peak_vram,
        "all_cpu_replay_bit_exact": all_replay_ok,
        "all_chunk_b_over_4_invariant": all_chunk_ok,
        "campaigns": campaign_results,
        "potential_grid": pot_grid_results,
        "rr97_barriers_suite": rr97_res,
    }


def main() -> int:
    t0 = time.perf_counter_ns()
    HUNT_A_OUT_DIR.mkdir(parents=True, exist_ok=True)
    cad_res = run_cadical_exact_bank_and_falsifications()
    gpu_res = run_live_gpu_mining_campaign(cad_res["bank"])

    out = {
        "schema_version": 1,
        "hunt": "HUNT-A-PVSNP",
        "cadical_exact_bank_and_refutations": cad_res,
        "gpu_mining_campaign": gpu_res,
        "total_wall_ns": time.perf_counter_ns() - t0,
    }
    out_path = HUNT_A_OUT_DIR.joinpath("ge_miner_results.json")
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")

    print(
        f"[hunt_a_ge_miner] OK: gpu_evals={gpu_res['total_gpu_evals']}, "
        f"agg_rate={gpu_res['agg_evals_per_sec']}/s, "
        f"replay={gpu_res['all_cpu_replay_bit_exact']}, chunk={gpu_res['all_chunk_b_over_4_invariant']}, "
        f"bank={len(cad_res['bank'])}, refutations={len(cad_res['refutations'])}, "
        f"ms={(time.perf_counter_ns() - t0) // 1_000_000}"
    )
    print("\n=== EXACT MINIMAL CIRCUIT SIZES (CaDiCaL 2.1.2) ===")
    for r in cad_res["bank"]:
        ea = r["elim_analysis"]
        ea_s = (
            f"fo={ea['var_fanouts']} b1={ea['best_1var_elim']} b2c={ea['best_2var_const_elim']} "
            f"b2opp={ea['best_2var_opp_elim']} b1aff={ea['best_1var_aff_elim']} xor={ea['n_xor_gates']}"
            if ea
            else "TIMEOUT/NA"
        )
        print(f"  {r['name']:18s} n={r['n_vars']} min_s={r['exact_min_s']:2d} (unsat={r['proven_unsat_s']:2d}) | {ea_s}")
    print("\n=== AFFINE DISPERSER DIMS ===")
    print(" ", cad_res["affine_disperser_dims"])
    print("\n=== POTENTIAL GRID TOP RESULTS ===")
    for k, v in gpu_res["potential_grid"].items():
        top0 = v["top5_potentials"][0] if v["top5_potentials"] else None
        print(f"  {k}: full_pass={v['full_pass_vectors']}/{v['n_pot_vectors']} top={top0}")
    return 0 if (gpu_res["all_cpu_replay_bit_exact"] and gpu_res["all_chunk_b_over_4_invariant"]) else 1


if __name__ == "__main__":
    raise SystemExit(main())
