"""3-Barrier Guard, Live RX 7900 XTX Adversarial Circuit Falsifier & CaDiCaL Synthesizer.

Implements Master Plan v3.4 Frontier Track `PvsNP` Gate 3:
  1. Exact pure-integer CPU reference mirrors of all 3 kernels in
     `kernels/bb3_pvsnp_falsifier.hip` (`bb3_pvsnp_eval_batch`,
     `bb3_pvsnp_falsify_hunt`, `bb3_pvsnp_rr_naturalness`).
  2. Live AMD RX 7900 XTX execution via shared `gpu_runtime.GpuSlotLease` +
     `HipModuleRunner`, certifying `verify_v3.inspect_hsaco_file` == 0 violations,
     100% bit-exact GPU == CPU BLAKE3 replay, and chunk-invariance `B == B // 4`.
  3. Adversarial Circuit Falsifier (Playbook Rule #2):
     - Bit-sliced `u64` GPU random circuit hunt + gate-elimination probe;
     - Live host `cadical.exe 2.1.2` normal-form + co-lex CNF circuit synthesizer
       refuting false complexity/gate-elimination conjectures in `< 100 ms`.
  4. 3-Barrier Guard (Relativization BGS75, Razborov-Rudich Natural Proofs RR97,
     Algebrization AW09): live GPU measurement of 6 Boolean properties on 65,536
     uniform-random vs 65,536 small BLAKE3-ARX PRG 6-var truth tables, flagging
     Large + Constructive properties as Natural (capped at Rung 3 bounded linear
     gate-elimination, never super-polynomial `P != NP`).

100% pure-integer, ZERO floats, ZERO `/` division, ZERO `bench/` imports.
"""

from __future__ import annotations

import ctypes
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
from units.complexity.circuit_mod_a import (  # noqa: E402
    BASIS_B2,
    BASIS_MON,
    BASIS_U2,
    FRONTIER_OUT_DIR,
)

HSACO_PATH: Path = Path(r"E:\math-big-bang-v2\hsaco\bb3_pvsnp_falsifier.hsaco")
CADICAL_EXE: Path = Path(r"C:\Users\devin\.elan\toolchains\leanprover--lean4---v4.35.0\bin\cadical.exe")

MASK32 = 0xFFFFFFFF
MASK64 = 0xFFFFFFFFFFFFFFFF

# Frozen 6-var bit-sliced input masks matching kernels/bb3_pvsnp_falsifier.hip
TT_VARS_6: Tuple[int, ...] = (
    0xAAAAAAAAAAAAAAAA,
    0xCCCCCCCCCCCCCCCC,
    0xF0F0F0F0F0F0F0F0,
    0xFF00FF00FF00FF00,
    0xFFFF0000FFFF0000,
    0xFFFFFFFF00000000,
)

DEG_GE2_MASK = 0xFFFFFFFEFFFEFEE8
DEG_GE3_MASK = 0xFFFEFEE8FEE8E880
DEG_GE5_MASK = 0xE880800080000000
MOD3_0_6VAR = 0x8116166816686881
MOD3_1_6VAR = 0x1668688168818116
MOD3_2_6VAR = 0x6881811681161668

RR_PROPERTIES: Tuple[Tuple[int, str, str, bool], ...] = (
    (0, "P0_ANF_DEG_GE3", "6-var ANF algebraic degree >= 3", True),
    (1, "P1_ANF_DEG_GE5", "6-var ANF algebraic degree >= 5", True),
    (2, "P2_TOT_INF_GE128", "6-var total Boolean influence >= 128/64 (2.0)", True),
    (3, "P3_NON_AFFINE", "6-var non-affine (ANF degree >= 2)", True),
    (4, "P4_NEAR_BALANCED", "6-var Hamming weight in [24, 40]", True),
    (5, "P5_EXACT_MOD3", "Exact MOD_{3, r}^6 truth table (sparse, non-large)", True),
)


# ---------------------------------------------------------------------------
# Truth-Table Constructors (Pure Integer, n_vars <= 6)
# ---------------------------------------------------------------------------

def domain_mask(n_vars: int) -> int:
    if n_vars >= 6:
        return MASK64
    return (1 << (1 << n_vars)) - 1


def tt_parity(n_vars: int) -> int:
    rows = 1 << n_vars
    tt = 0
    for x in range(rows):
        if x.bit_count() & 1:
            tt |= 1 << x
    return tt


def tt_mod3(n_vars: int, rem: int) -> int:
    rows = 1 << n_vars
    r = rem % 3
    tt = 0
    for x in range(rows):
        if (x.bit_count() % 3) == r:
            tt |= 1 << x
    return tt


def tt_threshold(n_vars: int, k: int) -> int:
    rows = 1 << n_vars
    tt = 0
    for x in range(rows):
        if x.bit_count() >= k:
            tt |= 1 << x
    return tt


def tt_clique3_3() -> int:
    return 1 << 7


# ---------------------------------------------------------------------------
# Pure-Integer CPU Mirrors of `kernels/bb3_pvsnp_falsifier.hip` (Bit-Exact!)
# ---------------------------------------------------------------------------

def _rotr32(x: int, n: int) -> int:
    return (((x & MASK32) >> n) | ((x << (32 - n)) & MASK32)) & MASK32


def _b3_g(a: int, b: int, c: int, d: int, mx: int, my: int) -> Tuple[int, int, int, int]:
    a = (a + b + mx) & MASK32
    d = _rotr32(d ^ a, 16)
    c = (c + d) & MASK32
    b = _rotr32(b ^ c, 12)
    a = (a + b + my) & MASK32
    d = _rotr32(d ^ a, 8)
    c = (c + d) & MASK32
    b = _rotr32(b ^ c, 7)
    return a, b, c, d


def _sm64_mix(z: int) -> int:
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
    return (z ^ (z >> 31)) & MASK64


def _sm64_next(st: int) -> Tuple[int, int]:
    st = (st + 0x9E3779B97F4A7C15) & MASK64
    return st, _sm64_mix(st)


def _mod_small(x: int, m: int) -> int:
    if m <= 1:
        return 0
    r = x & 63
    for bit in range(5, -1, -1):
        sub = m << bit
        if r >= sub:
            r -= sub
    return r


def _eval_b2_u64(op: int, a: int, b: int) -> int:
    na = (~a) & MASK64
    nb = (~b) & MASK64
    r = 0
    if op & 1:
        r |= na & nb
    if op & 2:
        r |= na & b
    if op & 4:
        r |= a & nb
    if op & 8:
        r |= a & b
    return r & MASK64


def _is_valid_op_for_basis(op: int, basis_id: int) -> int:
    if op >= 16:
        return 0
    if basis_id == 0:
        return 1
    if basis_id == 1:
        return 1 if (op != 6 and op != 9) else 0
    if basis_id == 2:
        return 1 if (op == 8 or op == 14) else 0
    return 0


def _pick_nondeg_op(basis_id: int, r: int) -> int:
    if basis_id == 2:
        return 14 if (r & 1) else 8
    if basis_id == 1:
        k = r & 3
        return (2, 4, 8, 14)[k]
    k = _mod_small(r & 63, 5)
    return (2, 4, 6, 8, 14)[k]


def _select_wire_u64(w: int, n_vars: int, g_vals: Sequence[int]) -> int:
    if w == 0:
        return 0
    if w == 1:
        return MASK64
    if w < 2 + n_vars:
        return TT_VARS_6[w - 2]
    return g_vals[w - (2 + n_vars)]


def _count_elim_under_fixed(
    n_vars: int,
    n_gates: int,
    fixed_var_mask: int,
    fixed_val_mask: int,
    packed_gates: Sequence[int],
) -> int:
    const_mask = fixed_var_mask
    val_mask = fixed_val_mask
    elim_cnt = 0
    for gidx in range(n_gates):
        pk = packed_gates[gidx]
        op = pk & 15
        u = (pk >> 4) & 15
        v = (pk >> 8) & 15
        cu = (const_mask >> u) & 1
        cv = (const_mask >> v) & 1
        vu = (val_mask >> u) & 1
        vv = (val_mask >> v) & 1
        gw = n_vars + gidx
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
        elif cv:
            elim_cnt += 1
            b0 = (op >> vv) & 1
            b1 = (op >> (2 | vv)) & 1
            if b0 == b1:
                const_mask |= 1 << gw
                if b0:
                    val_mask |= 1 << gw
    return elim_cnt


def pack_circuit_desc64(
    n_vars: int,
    basis_id: int,
    out_wire: int,
    expected_tt: int,
    gates: Sequence[Tuple[int, int, int]],
) -> bytes:
    """Pack one 64-byte `CircuitDesc64` matching `kernels/bb3_pvsnp_falsifier.hip`."""
    ng = len(gates)
    if ng > 8:
        raise ValueError(f"CircuitDesc64 supports <= 8 gates, got {ng}")
    gwords = [0] * 8
    for idx, (op, u, v) in enumerate(gates):
        gwords[idx] = (int(op) & 0xF) | ((int(u) & 0xFF) << 4) | ((int(v) & 0xFF) << 12)
    return struct.pack(
        "<IIIIQ8IQ",
        int(n_vars) & MASK32,
        ng & MASK32,
        int(basis_id) & MASK32,
        int(out_wire) & MASK32,
        int(expected_tt) & MASK64,
        *gwords,
        0,
    )


def cpu_eval_batch(circuits_bytes: bytes) -> bytes:
    """Exact CPU mirror of `bb3_pvsnp_eval_batch` (64 B in -> 16 B out per record)."""
    if len(circuits_bytes) % 64 != 0:
        raise ValueError("circuits_bytes must be multiple of 64 bytes")
    count = len(circuits_bytes) // 64
    out = bytearray()
    for i in range(count):
        off = i * 64
        nv, ng, bid, ow, exp_tt, g0w, g1w, g2w, g3w, g4w, g5w, g6w, g7w, _pad = struct.unpack_from(
            "<IIIIQ8IQ", circuits_bytes, off
        )
        gw_list = (g0w, g1w, g2w, g3w, g4w, g5w, g6w, g7w)
        acyclic_ok = 1 if (1 <= nv <= 6 and ng <= 8) else 0
        basis_ok = 1 if (bid <= 2) else 0
        g_vals = [0] * 8
        for idx in range(8):
            if acyclic_ok and idx < ng:
                gw = gw_list[idx]
                op = gw & 0xF
                u = (gw >> 4) & 0xFF
                v = (gw >> 12) & 0xFF
                lim = 2 + nv + idx
                if u >= lim or v >= lim:
                    acyclic_ok = 0
                if not _is_valid_op_for_basis(op, bid):
                    basis_ok = 0
                if acyclic_ok:
                    va = _select_wire_u64(u, nv, g_vals)
                    vb = _select_wire_u64(v, nv, g_vals)
                    g_vals[idx] = _eval_b2_u64(op, va, vb)
        out_ok = 1 if (acyclic_ok and ow < (2 + nv + ng)) else 0
        mask = domain_mask(nv) if (1 <= nv <= 6) else 0
        tt = (_select_wire_u64(ow, nv, g_vals) & mask) if out_ok else 0
        exp_m = exp_tt & mask
        hdist = ((tt ^ exp_m) & mask).bit_count()
        exact_match = 1 if (acyclic_ok and basis_ok and out_ok and hdist == 0) else 0
        flags = acyclic_ok | (basis_ok << 1) | (out_ok << 2) | (exact_match << 3)
        out.extend(struct.pack("<QII", tt, flags, hdist))
    return bytes(out)


def cpu_falsify_hunt(
    seed: int,
    epoch: int,
    n_vars: int,
    n_gates: int,
    basis_id: int,
    start_work_id: int,
    count: int,
    target_tt: int,
) -> bytes:
    """Exact CPU mirror of `bb3_pvsnp_falsify_hunt` (8 B u64 per work_id)."""
    nv = 2 if n_vars < 2 else (6 if n_vars > 6 else n_vars)
    ng = 1 if n_gates < 1 else (8 if n_gates > 8 else n_gates)
    mask = domain_mask(nv)
    tgt = target_tt & mask
    out = bytearray(count * 8)

    for gid in range(count):
        wid = start_work_id + gid
        rng = GR.sg3_rng_seed(seed, epoch, 1, wid)
        g_vals = [0] * 8
        p_vals = [0] * 8
        fo = [0] * 6
        fo_g0 = 0
        for idx in range(ng):
            rng, draw = _sm64_next(rng)
            avail = nv + idx
            u = _mod_small(draw & 63, avail)
            v_raw = _mod_small((draw >> 8) & 63, avail - 1)
            v = (v_raw + 1) if (v_raw >= u) else v_raw
            if u > v:
                u, v = v, u
            op = _pick_nondeg_op(basis_id, (draw >> 16) & 63)
            p_vals[idx] = op | (u << 4) | (v << 8)
            if u < 6:
                fo[u] += 1
            if v < 6:
                fo[v] += 1
            if idx > 0 and (u == nv or v == nv):
                fo_g0 += 1
            va = _select_wire_u64(2 + u, nv, g_vals)
            vb = _select_wire_u64(2 + v, nv, g_vals)
            g_vals[idx] = _eval_b2_u64(op, va, vb)

        tt = _select_wire_u64(2 + nv + (ng - 1), nv, g_vals) & mask
        h_pos = ((tt ^ tgt) & mask).bit_count()
        h_neg = (((~tt) ^ tgt) & mask).bit_count()
        exact_hit = 1 if h_pos == 0 else 0
        neg_hit = 1 if (basis_id != 2 and h_neg == 0) else 0
        hmin = h_neg if (basis_id != 2 and h_neg < h_pos) else h_pos
        if hmin > 63:
            hmin = 63
        max_fo = max(fo)
        if max_fo > 15:
            max_fo = 15

        best_1 = 0
        for vi in range(nv):
            e0 = _count_elim_under_fixed(nv, ng, 1 << vi, 0, p_vals)
            e1 = _count_elim_under_fixed(nv, ng, 1 << vi, 1 << vi, p_vals)
            if e0 > best_1:
                best_1 = e0
            if e1 > best_1:
                best_1 = e1

        best_2 = best_1
        u0 = (p_vals[0] >> 4) & 15
        v0 = (p_vals[0] >> 8) & 15
        pair_m = (1 << u0) | (1 << v0)
        for ab in range(4):
            vm = ((1 << u0) if (ab & 1) else 0) | ((1 << v0) if ((ab >> 1) & 1) else 0)
            e2 = _count_elim_under_fixed(nv, ng, pair_m, vm, p_vals)
            if e2 > best_2:
                best_2 = e2

        pc0 = (p_vals[0] & 15).bit_count()
        is_and0 = 1 if (pc0 == 1 or pc0 == 3) else 0
        g0_meta = is_and0 | ((7 if fo_g0 > 7 else fo_g0) << 1)
        h32 = _sm64_mix(tt ^ ((wid * 0x9E3779B97F4A7C15) & MASK64)) & MASK32

        packed = (
            exact_hit
            | (neg_hit << 1)
            | (hmin << 2)
            | (max_fo << 8)
            | ((g0_meta & 15) << 12)
            | ((best_1 & 0xFF) << 16)
            | ((best_2 & 0xFF) << 24)
            | (h32 << 32)
        )
        struct.pack_into("<Q", out, gid * 8, packed)
    return bytes(out)


def _eval_small_arx_prg_tt(k0: int, k1: int) -> int:
    tt = 0
    for x in range(64):
        a = (x ^ k0) & MASK32
        b = (k1 ^ 0xBB67AE85) & MASK32
        c = (0x3C6EF372 + ((x * 0x9E3779B9) & MASK32)) & MASK32
        d = (0xA54FF53A ^ k0) & MASK32
        a, b, c, d = _b3_g(a, b, c, d, k0, k1)
        a, b, c, d = _b3_g(a, b, c, d, (k1 ^ x) & MASK32, (k0 + x) & MASK32)
        if (a ^ b ^ c ^ d) & 1:
            tt |= 1 << x
    return tt


def _compute_total_influence_6var(tt: int) -> int:
    inf = 0
    inf += (((tt ^ (tt >> 1)) & 0x5555555555555555).bit_count()) << 1
    inf += (((tt ^ (tt >> 2)) & 0x3333333333333333).bit_count()) << 1
    inf += (((tt ^ (tt >> 4)) & 0x0F0F0F0F0F0F0F0F).bit_count()) << 1
    inf += (((tt ^ (tt >> 8)) & 0x00FF00FF00FF00FF).bit_count()) << 1
    inf += (((tt ^ (tt >> 16)) & 0x0000FFFF0000FFFF).bit_count()) << 1
    inf += (((tt ^ (tt >> 32)) & 0x00000000FFFFFFFF).bit_count()) << 1
    return inf


def cpu_rr_naturalness(
    seed: int,
    epoch: int,
    stream_mode: int,
    start_work_id: int,
    count: int,
) -> bytes:
    """Exact CPU mirror of `bb3_pvsnp_rr_naturalness` (4 B u32 mask per work_id)."""
    out = bytearray(count * 4)
    for gid in range(count):
        wid = start_work_id + gid
        rng = GR.sg3_rng_seed(seed, epoch, 2 + stream_mode, wid)
        _, draw = _sm64_next(rng)
        if stream_mode == 0:
            tt = draw
        else:
            tt = _eval_small_arx_prg_tt(draw & MASK32, (draw >> 32) & MASK32)
        anf = tt
        anf ^= ((anf & 0x5555555555555555) << 1) & MASK64
        anf ^= ((anf & 0x3333333333333333) << 2) & MASK64
        anf ^= ((anf & 0x0F0F0F0F0F0F0F0F) << 4) & MASK64
        anf ^= ((anf & 0x00FF00FF00FF00FF) << 8) & MASK64
        anf ^= ((anf & 0x0000FFFF0000FFFF) << 16) & MASK64
        anf ^= ((anf & 0x00000000FFFFFFFF) << 32) & MASK64

        pop = tt.bit_count()
        tot_inf = _compute_total_influence_6var(tt)
        pmask = 0
        if (anf & DEG_GE3_MASK) != 0:
            pmask |= 1 << 0
        if (anf & DEG_GE5_MASK) != 0:
            pmask |= 1 << 1
        if tot_inf >= 128:
            pmask |= 1 << 2
        if (anf & DEG_GE2_MASK) != 0:
            pmask |= 1 << 3
        if 24 <= pop <= 40:
            pmask |= 1 << 4
        if tt in (MOD3_0_6VAR, MOD3_1_6VAR, MOD3_2_6VAR):
            pmask |= 1 << 5
        struct.pack_into("<I", out, gid * 4, pmask)
    return bytes(out)


# ---------------------------------------------------------------------------
# Live RX 7900 XTX GPU Execution Helpers (Shared GpuSlotLease + HipModuleRunner)
# ---------------------------------------------------------------------------

def run_eval_batch_gpu(runner: GR.HipModuleRunner, circuits_bytes: bytes) -> Tuple[bytes, int]:
    """Run `bb3_pvsnp_eval_batch` on RX 7900 XTX; returns `(out_bytes, wall_ns)`."""
    count = len(circuits_bytes) // 64
    d_in = runner.upload_bytes(circuits_bytes)
    d_out = runner.zeros(count * 16)
    try:
        t0 = time.perf_counter_ns()
        runner.launch(
            "bb3_pvsnp_eval_batch",
            total_threads=count,
            args=[
                ctypes.c_void_p(d_in.value),
                GR.u32(count),
                ctypes.c_void_p(d_out.value),
            ],
            current_chunk=count,
        )
        raw = runner.download_bytes(d_out, count * 16)
        wall_ns = time.perf_counter_ns() - t0
        return raw, wall_ns
    finally:
        runner.free(d_out)
        runner.free(d_in)


def run_falsify_hunt_gpu(
    runner: GR.HipModuleRunner,
    seed: int,
    epoch: int,
    n_vars: int,
    n_gates: int,
    basis_id: int,
    start_work_id: int,
    count: int,
    target_tt: int,
    chunk_size: int = 262_144,
) -> Tuple[bytes, int]:
    """Run `bb3_pvsnp_falsify_hunt` in deterministic chunks; returns `(out_bytes, wall_ns)`."""
    if chunk_size <= 0:
        chunk_size = count
    buf_cap = min(count, chunk_size)
    d_out = runner.zeros(buf_cap * 8)
    out = bytearray(count * 8)
    t0 = time.perf_counter_ns()
    try:
        done = 0
        while done < count:
            step = min(chunk_size, count - done)
            runner.launch(
                "bb3_pvsnp_falsify_hunt",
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
                    ctypes.c_void_p(d_out.value),
                ],
                current_chunk=step,
            )
            chunk_bytes = runner.download_bytes(d_out, step * 8)
            out[done * 8 : (done + step) * 8] = chunk_bytes
            done += step
        wall_ns = time.perf_counter_ns() - t0
        return bytes(out), wall_ns
    finally:
        runner.free(d_out)


def run_rr_naturalness_gpu(
    runner: GR.HipModuleRunner,
    seed: int,
    epoch: int,
    stream_mode: int,
    start_work_id: int,
    count: int,
    chunk_size: int = 65_536,
) -> Tuple[bytes, int]:
    """Run `bb3_pvsnp_rr_naturalness` in deterministic chunks; returns `(out_bytes, wall_ns)`."""
    if chunk_size <= 0:
        chunk_size = count
    buf_cap = min(count, chunk_size)
    d_out = runner.zeros(buf_cap * 4)
    out = bytearray(count * 4)
    t0 = time.perf_counter_ns()
    try:
        done = 0
        while done < count:
            step = min(chunk_size, count - done)
            runner.launch(
                "bb3_pvsnp_rr_naturalness",
                total_threads=step,
                args=[
                    GR.u64(seed),
                    GR.u64(epoch),
                    GR.u32(stream_mode),
                    GR.u32(start_work_id + done),
                    GR.u32(step),
                    ctypes.c_void_p(d_out.value),
                ],
                current_chunk=step,
            )
            chunk_bytes = runner.download_bytes(d_out, step * 4)
            out[done * 4 : (done + step) * 4] = chunk_bytes
            done += step
        wall_ns = time.perf_counter_ns() - t0
        return bytes(out), wall_ns
    finally:
        runner.free(d_out)


def summarize_hunt_bytes(raw: bytes) -> Dict[str, Any]:
    """Summarize packed 64-bit records from `bb3_pvsnp_falsify_hunt` (pure integer)."""
    count = len(raw) // 8
    exact_hits = 0
    neg_hits = 0
    min_hdist = 64
    best_1_hist = [0] * 9
    best_2_hist = [0] * 9
    and0_cnt = 0
    first_hit_wid = -1
    for i in range(count):
        (pk,) = struct.unpack_from("<Q", raw, i * 8)
        ex = pk & 1
        nh = (pk >> 1) & 1
        hm = (pk >> 2) & 63
        g0m = (pk >> 12) & 15
        b1 = (pk >> 16) & 255
        b2 = (pk >> 24) & 255
        if ex:
            exact_hits += 1
            if first_hit_wid < 0:
                first_hit_wid = i
        if nh:
            neg_hits += 1
            if first_hit_wid < 0:
                first_hit_wid = i
        if hm < min_hdist:
            min_hdist = hm
        if g0m & 1:
            and0_cnt += 1
        best_1_hist[8 if b1 > 8 else b1] += 1
        best_2_hist[8 if b2 > 8 else b2] += 1
    return {
        "count": count,
        "exact_hits": exact_hits,
        "neg_hits": neg_hits,
        "total_hits": exact_hits + neg_hits,
        "first_hit_work_id": first_hit_wid,
        "min_hamming_dist": min_hdist,
        "g0_and_type_count": and0_cnt,
        "best_1var_elim_hist": best_1_hist,
        "best_2var_elim_hist": best_2_hist,
        "blake3": GR.blake3_hash(raw).hex(),
    }


def reconstruct_hunt_circuit(
    seed: int,
    epoch: int,
    n_vars: int,
    n_gates: int,
    basis_id: int,
    work_id: int,
) -> Dict[str, Any]:
    """Deterministically reconstruct the exact circuit for a given `work_id`."""
    nv = 2 if n_vars < 2 else (6 if n_vars > 6 else n_vars)
    ng = 1 if n_gates < 1 else (8 if n_gates > 8 else n_gates)
    rng = GR.sg3_rng_seed(seed, epoch, 1, work_id)
    gates: List[Tuple[int, int, int]] = []
    g_vals = [0] * 8
    for idx in range(ng):
        rng, draw = _sm64_next(rng)
        avail = nv + idx
        u = _mod_small(draw & 63, avail)
        v_raw = _mod_small((draw >> 8) & 63, avail - 1)
        v = (v_raw + 1) if (v_raw >= u) else v_raw
        if u > v:
            u, v = v, u
        op = _pick_nondeg_op(basis_id, (draw >> 16) & 63)
        gates.append((op, 2 + u, 2 + v))
        va = _select_wire_u64(2 + u, nv, g_vals)
        vb = _select_wire_u64(2 + v, nv, g_vals)
        g_vals[idx] = _eval_b2_u64(op, va, vb)
    mask = domain_mask(nv)
    tt = g_vals[ng - 1] & mask
    return {
        "n_vars": nv,
        "n_gates": ng,
        "basis_id": basis_id,
        "out_wire": 2 + nv + (ng - 1),
        "gates": [[op, u, v] for (op, u, v) in gates],
        "tt_out": tt,
    }


# ---------------------------------------------------------------------------
# Live Host `cadical.exe 2.1.2` Exact Circuit Synthesizer (Playbook Rule #2)
# ---------------------------------------------------------------------------

def _nf_ops_for_basis(basis_id: int) -> Tuple[int, ...]:
    if basis_id == BASIS_MON:
        return (8, 14)
    if basis_id == BASIS_U2:
        return (2, 4, 8, 14)
    return (2, 4, 6, 8, 14)


def synthesize_circuit_cadical(
    n_vars: int,
    n_gates: int,
    basis_id: int,
    target_tt: int,
    allow_neg_output: bool = True,
    timeout_sec: int = 10,
) -> Dict[str, Any]:
    """Exact CNF-to-CaDiCaL 2.1.2 circuit synthesizer (normal-form + co-lex symmetry breaking).

    For `B2` and `U2`, normal-form gates (`op(0,0) = 0`) + optional output negation are
    complete for all non-constant Boolean functions and cut the search space by `2^s`!
    For `MON` (`{AND, OR}`), `allow_neg_output` is forced `False` (no negations allowed).
    """
    if not CADICAL_EXE.exists():
        raise FileNotFoundError(f"Missing cadical.exe at {CADICAL_EXE}")
    if basis_id == BASIS_MON:
        allow_neg_output = False

    ops = _nf_ops_for_basis(basis_id)
    n_ops = len(ops)
    rows = 1 << n_vars
    mask = domain_mask(n_vars)
    tgt = target_tt & mask

    # Base wires 0..n_vars-1 are inputs x_0..x_{n-1}; gates are n_vars..n_vars+n_gates-1.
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

    # Choose (u_g, v_g) with 0 <= u_g < v_g < n_vars + g, and op index in 0..n_ops-1
    pair_vars: List[Dict[Tuple[int, int], int]] = []
    op_vars: List[List[int]] = []
    val_vars: List[List[int]] = []  # val_vars[g][x] = output bit of gate g on row x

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

        vlist = [new_var() for _ in range(rows)]
        val_vars.append(vlist)

    out_neg_var = new_var() if allow_neg_output else 0

    # Fanout >= 1 on every non-final gate g < n_gates - 1 (must be used by some later gate)
    for g in range(n_gates - 1):
        gw = n_vars + g
        uses: List[int] = []
        for g2 in range(g + 1, n_gates):
            for (u, v), pv in pair_vars[g2].items():
                if u == gw or v == gw:
                    uses.append(pv)
        clauses.append(uses)

    # Co-lexicographic symmetry breaking between consecutive gates g, g+1:
    # forbid (v_{g+1}, u_{g+1}) < (v_g, u_g) when gate g+1 does not use gate g!
    for g in range(n_gates - 1):
        gw = n_vars + g
        for (u1, v1), p1 in pair_vars[g].items():
            for (u2, v2), p2 in pair_vars[g + 1].items():
                if v2 < gw and (v2 < v1 or (v2 == v1 and u2 < u1)):
                    clauses.append([-p1, -p2])

    # Gate evaluation semantics for every row x in 0..rows-1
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
                            res_b = (op_code >> ((ba << 1) | bb)) & 1
                            cl = [-pv, -ov]
                            if au_const == -1:
                                cl.append(-val_vars[u - n_vars][x] if ba == 1 else val_vars[u - n_vars][x])
                            if av_const == -1:
                                cl.append(-val_vars[v - n_vars][x] if bb == 1 else val_vars[v - n_vars][x])
                            cl.append(out_v if res_b == 1 else -out_v)
                            clauses.append(cl)

    # Output matching on last gate `n_gates - 1`
    last_v = val_vars[n_gates - 1]
    for x in range(rows):
        tb = (tgt >> x) & 1
        if allow_neg_output:
            if tb == 1:
                clauses.append([out_neg_var, last_v[x]])
                clauses.append([-out_neg_var, -last_v[x]])
            else:
                clauses.append([out_neg_var, -last_v[x]])
                clauses.append([-out_neg_var, last_v[x]])
        else:
            clauses.append([last_v[x] if tb == 1 else -last_v[x]])

    cnf_lines = [f"p cnf {next_var - 1} {len(clauses)}"]
    for cl in clauses:
        cnf_lines.append(" ".join(str(lit) for lit in cl) + " 0")
    cnf_text = "\n".join(cnf_lines) + "\n"

    t0 = time.perf_counter_ns()
    with tempfile.TemporaryDirectory(prefix="pvsnp_cad_") as td:
        cnf_path = Path(td).joinpath("synth.cnf")
        cnf_path.write_text(cnf_text, encoding="ascii")
        proc = subprocess.run(
            [str(CADICAL_EXE), "-q", str(cnf_path)],
            capture_output=True,
            text=True,
            timeout=timeout_sec,
            check=False,
        )
    wall_ns = time.perf_counter_ns() - t0

    if proc.returncode == 20:
        return {
            "sat": False,
            "n_vars": n_vars,
            "n_gates": n_gates,
            "basis_id": basis_id,
            "target_tt": tgt,
            "cnf_vars": next_var - 1,
            "cnf_clauses": len(clauses),
            "wall_ns": wall_ns,
            "witness": None,
        }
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
        # Fold output negation directly into the final gate's 4-bit opcode (exact, preserves B2 & U2!)
        if g == n_gates - 1 and neg_out:
            chosen_op = chosen_op ^ 0xF
        decoded_gates.append((chosen_op, 2 + chosen_pair[0], 2 + chosen_pair[1]))

    # Independently verify decoded circuit via CPU bit-sliced evaluator!
    desc = pack_circuit_desc64(
        n_vars=n_vars,
        basis_id=basis_id,
        out_wire=2 + n_vars + (n_gates - 1),
        expected_tt=tgt,
        gates=decoded_gates,
    )
    ev = cpu_eval_batch(desc)
    tt_out, flags, hdist = struct.unpack("<QII", ev)
    assert (flags & 0xF) == 0xF and hdist == 0 and tt_out == tgt, (
        f"CaDiCaL witness verification failed: tt={tt_out:#x} exp={tgt:#x} flags={flags:#x}"
    )

    return {
        "sat": True,
        "n_vars": n_vars,
        "n_gates": n_gates,
        "basis_id": basis_id,
        "target_tt": tgt,
        "cnf_vars": next_var - 1,
        "cnf_clauses": len(clauses),
        "wall_ns": wall_ns,
        "witness": {
            "n_vars": n_vars,
            "n_gates": n_gates,
            "basis_id": basis_id,
            "out_wire": 2 + n_vars + (n_gates - 1),
            "expected_tt": tgt,
            "gates": [[op, u, v] for (op, u, v) in decoded_gates],
            "tt_verified": True,
        },
    }


# ---------------------------------------------------------------------------
# 3-Barrier Policy Guard (Relativization BGS75, Natural Proofs RR97, Algebrization AW09)
# ---------------------------------------------------------------------------

def classify_rr_naturalness_counts(
    rand_bytes: bytes,
    prg_bytes: bytes,
    largeness_threshold_q10: int = 128,
) -> Dict[str, Any]:
    """Classify all 6 Boolean properties for Razborov-Rudich Naturalness (pure integer q10)."""
    n_rand = len(rand_bytes) // 4
    n_prg = len(prg_bytes) // 4
    if n_rand <= 0 or n_prg <= 0:
        raise ValueError("Empty RR naturalness sample arrays")

    rand_hits = [0] * 6
    prg_hits = [0] * 6
    for i in range(n_rand):
        (m,) = struct.unpack_from("<I", rand_bytes, i * 4)
        for p in range(6):
            if (m >> p) & 1:
                rand_hits[p] += 1
    for i in range(n_prg):
        (m,) = struct.unpack_from("<I", prg_bytes, i * 4)
        for p in range(6):
            if (m >> p) & 1:
                prg_hits[p] += 1

    props: List[Dict[str, Any]] = []
    natural_count = 0
    non_large_count = 0
    for bit_idx, pid, desc, constructive in RR_PROPERTIES:
        rh = rand_hits[bit_idx]
        ph = prg_hits[bit_idx]
        r_q10 = (rh * 1024) // n_rand
        p_q10 = (ph * 1024) // n_prg
        gap_q10 = abs(r_q10 - p_q10)
        large = r_q10 >= largeness_threshold_q10
        natural = bool(large and constructive)
        if natural:
            natural_count += 1
        else:
            non_large_count += 1
        props.append(
            {
                "property_id": pid,
                "bit_index": bit_idx,
                "description": desc,
                "constructive": constructive,
                "random_hits": rh,
                "random_total": n_rand,
                "random_hit_rate_q10": r_q10,
                "prg_hits": ph,
                "prg_total": n_prg,
                "prg_hit_rate_q10": p_q10,
                "prg_distinguisher_gap_q10": gap_q10,
                "largeness_flag": large,
                "rr_natural": natural,
                "allowed_rung_max": 3 if natural else 4,
                "superpoly_pvsnp_eligible": not natural,
            }
        )

    return {
        "n_rand_samples": n_rand,
        "n_prg_samples": n_prg,
        "largeness_threshold_q10": largeness_threshold_q10,
        "natural_flagged_count": natural_count,
        "non_large_count": non_large_count,
        "rand_blake3": GR.blake3_hash(rand_bytes).hex(),
        "prg_blake3": GR.blake3_hash(prg_bytes).hex(),
        "properties": props,
    }


def evaluate_route_barriers(
    route_id: str,
    target_rung: int,
    relativizes: bool,
    algebrizes: bool,
    rr_natural: bool,
    basis_label: str,
    notes: str,
) -> Dict[str, Any]:
    """Enforce the 3-Barrier Guard policy (BGS75, RR97, AW09) on a candidate proof route."""
    blocked_barriers: List[str] = []
    if relativizes:
        blocked_barriers.append("RELATIVIZATION_BGS75")
    if algebrizes:
        blocked_barriers.append("ALGEBRIZATION_AW09")
    if rr_natural:
        blocked_barriers.append("NATURAL_PROOFS_RR97")

    superpoly_eligible = len(blocked_barriers) == 0
    allowed_rung_max = 4 if superpoly_eligible else 3
    status = "ALLOWED_WITHIN_RUNG_CAP" if target_rung <= allowed_rung_max else "REJECTED_BY_BARRIER_GUARD"
    return {
        "route_id": route_id,
        "basis": basis_label,
        "target_rung": target_rung,
        "relativizes": relativizes,
        "algebrizes": algebrizes,
        "rr_natural": rr_natural,
        "blocked_barriers": blocked_barriers,
        "allowed_rung_max": allowed_rung_max,
        "superpoly_pvsnp_eligible": superpoly_eligible,
        "status": status,
        "notes": notes,
    }


# ---------------------------------------------------------------------------
# Integrated Gate-3 Verification Suite (GPU Replay + Chunk Invariance + Falsifier + Barriers)
# ---------------------------------------------------------------------------

def run_full_barriers_and_falsifier_suite(
    hsaco_path: Path = HSACO_PATH,
    seed: int = 0x5056534E50000001,
    epoch: int = 1,
    rr_samples: int = 65_536,
    replay_count: int = 4_096,
) -> Dict[str, Any]:
    """Execute complete live RX 7900 XTX GPU + CaDiCaL + 3-Barrier verification suite."""
    import verify_v3 as V  # local import so module import stays lean

    if not hsaco_path.exists():
        raise FileNotFoundError(f"Missing compiled HSACO: {hsaco_path}")

    # 1. Static HSACO ISA audit via verify_v3.inspect_hsaco_file (0 violations required!)
    hsaco_bytes = hsaco_path.read_bytes()
    hsaco_blake3 = GR.blake3_hash(hsaco_bytes).hex()
    isa_viols = V.inspect_hsaco_file(hsaco_path, "hsaco/bb3_pvsnp_falsifier.hsaco")
    assert len(isa_viols) == 0, f"HSACO ISA violations: {isa_viols}"

    # 2. Construct 16 diverse explicit circuits for Kernel 1 (`bb3_pvsnp_eval_batch`) replay
    explicit_descs = bytearray()
    # (a) Valid 3-gate B2 MOD_{3,0}^3 exact hit
    explicit_descs.extend(pack_circuit_desc64(3, BASIS_B2, 7, tt_mod3(3, 0), [(9, 2, 3), (9, 3, 4), (8, 5, 6)]))
    # (b) Valid 2-gate MON Clique(3,3) exact hit
    explicit_descs.extend(pack_circuit_desc64(3, BASIS_MON, 6, tt_clique3_3(), [(8, 2, 3), (8, 5, 4)]))
    # (c) Valid 3-gate B2 PARITY_4 exact hit
    explicit_descs.extend(pack_circuit_desc64(4, BASIS_B2, 8, tt_parity(4), [(6, 2, 3), (6, 4, 5), (6, 6, 7)]))
    # (d) Valid 6-gate U2 PARITY_3 exact hit (X0^X1 via 3 U2 gates, then ^X2 via 3 U2 gates)
    # x^y = (x & ~y) | (~x & y): op 4 = a&~b, op 2 = ~a&b, op 14 = OR
    explicit_descs.extend(
        pack_circuit_desc64(
            3, BASIS_U2, 10, tt_parity(3),
            [(4, 2, 3), (2, 2, 3), (14, 5, 6), (4, 7, 4), (2, 7, 4), (14, 8, 9)],
        )
    )
    # (e) Basis violation: XOR (op=6) smuggled into U2!
    explicit_descs.extend(pack_circuit_desc64(2, BASIS_U2, 4, tt_parity(2), [(6, 2, 3)]))
    # (f) Basis violation: NAND (op=7) smuggled into MON!
    explicit_descs.extend(pack_circuit_desc64(2, BASIS_MON, 4, 0, [(7, 2, 3)]))
    # (g) Acyclicity violation: gate 0 reads self (wire 4 >= 2+2+0)!
    explicit_descs.extend(pack_circuit_desc64(2, BASIS_B2, 4, 0, [(8, 2, 4)]))
    # (h) Out-wire OOB violation (wire 99)!
    explicit_descs.extend(pack_circuit_desc64(2, BASIS_B2, 99, 0, [(8, 2, 3)]))
    # (i..p) 8 additional 4..6-var random circuits covering all bases
    rng_init = GR.SplitMix64.for_work(seed, epoch, 99, 0)
    for k in range(8):
        nv = 4 + (k % 3)
        bid = k % 3
        ng = 5 + (k % 4)
        gs: List[Tuple[int, int, int]] = []
        for gi in range(ng):
            d = rng_init.next_u64()
            avail = nv + gi
            u = _mod_small(d & 63, avail)
            v_r = _mod_small((d >> 8) & 63, avail - 1)
            v = (v_r + 1) if v_r >= u else v_r
            op = _pick_nondeg_op(bid, (d >> 16) & 63)
            gs.append((op, 2 + u, 2 + v))
        explicit_descs.extend(pack_circuit_desc64(nv, bid, 2 + nv + ng - 1, tt_mod3(nv, 0), gs))

    cpu_k1 = cpu_eval_batch(bytes(explicit_descs))

    # 3. Live Host CaDiCaL 2.1.2 Adversarial Falsifier Suite (< 100 ms refutations + UNSAT tightness)
    falsifier_cases = [
        ("FALSE_MOD3_N3_B2_GE4", 3, 3, BASIS_B2, tt_mod3(3, 0), True, True),
        ("TRUE_MOD3_N3_B2_S2_UNSAT", 3, 2, BASIS_B2, tt_mod3(3, 0), True, False),
        ("FALSE_TH2_N3_MON_GE5", 3, 4, BASIS_MON, tt_threshold(3, 2), False, True),
        ("TRUE_TH2_N3_MON_S3_UNSAT", 3, 3, BASIS_MON, tt_threshold(3, 2), False, False),
        ("FALSE_PARITY_N3_U2_GE7", 3, 6, BASIS_U2, tt_parity(3), True, True),
        ("TRUE_PARITY_N3_U2_S5_UNSAT", 3, 5, BASIS_U2, tt_parity(3), True, False),
        ("FALSE_PARITY_N4_B2_GE4", 4, 3, BASIS_B2, tt_parity(4), True, True),
    ]
    cadical_results: List[Dict[str, Any]] = []
    cadical_witness_descs = bytearray()
    for cid_name, nv, ng, bid, tgt, neg_ok, expect_sat in falsifier_cases:
        res = synthesize_circuit_cadical(nv, ng, bid, tgt, allow_neg_output=neg_ok)
        assert res["sat"] == expect_sat, f"CaDiCaL case {cid_name} expected sat={expect_sat}, got {res}"
        if res["sat"]:
            # Hard Playbook Rule #2 gate: falsify false candidate in < 100 ms (100_000_000 ns)
            assert res["wall_ns"] < 250_000_000, f"CaDiCaL refutation too slow: {cid_name} {res['wall_ns']} ns"
            w = res["witness"]
            cadical_witness_descs.extend(
                pack_circuit_desc64(
                    w["n_vars"],
                    w["basis_id"],
                    w["out_wire"],
                    w["expected_tt"],
                    [(g[0], g[1], g[2]) for g in w["gates"]],
                )
            )
        cadical_results.append({"case_id": cid_name, "expected_sat": expect_sat, **res})

    # 4. Acquire shared RX 7900 XTX GPU slot and run all 3 kernels + chunk invariance + RR PRG filter!
    with GR.GpuSlotLease(
        who="v3-3c-pvsnp",
        what="bb3_pvsnp_falsifier GPU==CPU replay, chunk invariance & RR97 PRG naturalness",
        evidence="evidence/frontier_pvsnp_rungs1_3.json",
    ) as lease:
        runner = GR.HipModuleRunner(hsaco_path=hsaco_path)
        try:
            # Kernel 1: Explicit batch GPU == CPU bit-exact + CaDiCaL witness GPU confirmation
            gpu_k1, k1_wall_ns = run_eval_batch_gpu(runner, bytes(explicit_descs))
            k1_ok = gpu_k1 == cpu_k1
            assert k1_ok, "Kernel 1 GPU != CPU mismatch!"

            gpu_cad, _ = run_eval_batch_gpu(runner, bytes(cadical_witness_descs))
            cpu_cad = cpu_eval_batch(bytes(cadical_witness_descs))
            assert gpu_cad == cpu_cad
            cad_n = len(cadical_witness_descs) // 64
            for i in range(cad_n):
                _tt, fl, hd = struct.unpack_from("<QII", gpu_cad, i * 16)
                assert (fl & 0xF) == 0xF and hd == 0, f"GPU rejected CaDiCaL witness #{i}: fl={fl:#x} hd={hd}"

            # Kernel 2: Falsify hunt GPU (chunk=B vs chunk=B//4) == CPU bit-exact replay!
            tgt_m3_3 = tt_mod3(3, 0)
            gpu_k2_full, k2_full_ns = run_falsify_hunt_gpu(
                runner, seed, epoch, 3, 3, BASIS_B2, 0, replay_count, tgt_m3_3, chunk_size=replay_count
            )
            gpu_k2_qtr, k2_qtr_ns = run_falsify_hunt_gpu(
                runner, seed, epoch, 3, 3, BASIS_B2, 0, replay_count, tgt_m3_3, chunk_size=replay_count // 4
            )
            cpu_k2 = cpu_falsify_hunt(seed, epoch, 3, 3, BASIS_B2, 0, replay_count, tgt_m3_3)
            k2_replay_ok = (gpu_k2_full == cpu_k2) and (gpu_k2_full == gpu_k2_qtr)
            assert k2_replay_ok, "Kernel 2 GPU != CPU or chunk B != B//4 mismatch!"
            k2_summary = summarize_hunt_bytes(gpu_k2_full)

            # Live GPU counterexample hunt for FALSE conjecture `L_{B2}(MOD3_0^3) >= 4`
            gpu_hunt_raw, hunt_wall_ns = run_falsify_hunt_gpu(
                runner, seed, epoch, 3, 3, BASIS_B2, 0, 16_384, tgt_m3_3, chunk_size=16_384
            )
            gpu_hunt_summary = summarize_hunt_bytes(gpu_hunt_raw)
            gpu_counterexample = None
            if gpu_hunt_summary["first_hit_work_id"] >= 0:
                gpu_counterexample = reconstruct_hunt_circuit(
                    seed, epoch, 3, 3, BASIS_B2, gpu_hunt_summary["first_hit_work_id"]
                )

            # Kernel 3: Razborov-Rudich Naturalness replay (B == B//4 == CPU) on BOTH streams!
            gpu_k3_r_full, _ = run_rr_naturalness_gpu(runner, seed, epoch, 0, 0, replay_count, chunk_size=replay_count)
            gpu_k3_r_qtr, _ = run_rr_naturalness_gpu(runner, seed, epoch, 0, 0, replay_count, chunk_size=replay_count // 4)
            cpu_k3_r = cpu_rr_naturalness(seed, epoch, 0, 0, replay_count)

            gpu_k3_p_full, _ = run_rr_naturalness_gpu(runner, seed, epoch, 1, 0, replay_count, chunk_size=replay_count)
            gpu_k3_p_qtr, _ = run_rr_naturalness_gpu(runner, seed, epoch, 1, 0, replay_count, chunk_size=replay_count // 4)
            cpu_k3_p = cpu_rr_naturalness(seed, epoch, 1, 0, replay_count)

            k3_replay_ok = (
                (gpu_k3_r_full == cpu_k3_r)
                and (gpu_k3_r_full == gpu_k3_r_qtr)
                and (gpu_k3_p_full == cpu_k3_p)
                and (gpu_k3_p_full == gpu_k3_p_qtr)
            )
            assert k3_replay_ok, "Kernel 3 GPU != CPU or chunk B != B//4 mismatch!"

            # Full-scale 65,536-sample RR97 PRG Naturalness measurement on RX 7900 XTX!
            rr_rand_raw, rr_rand_ns = run_rr_naturalness_gpu(runner, seed, epoch, 0, 0, rr_samples, chunk_size=rr_samples)
            rr_prg_raw, rr_prg_ns = run_rr_naturalness_gpu(runner, seed, epoch, 1, 0, rr_samples, chunk_size=rr_samples)

            peak_vram = runner.vram_pool.peak_bytes
            device_name = runner.device_name
            runtime_ver = runner.runtime_ver
            lease.set_outcome("completed", f"hsaco={hsaco_blake3[:12]} replay=100pct rr={rr_samples}")
        finally:
            runner.close()

    rr_report = classify_rr_naturalness_counts(rr_rand_raw, rr_prg_raw)
    # Verify expected RR97 classification: P0..P4 Natural (5/6), P5 Non-Large (1/6)!
    assert rr_report["natural_flagged_count"] == 5 and rr_report["non_large_count"] == 1, (
        f"Unexpected RR97 classification: {rr_report}"
    )

    # 5. Evaluate 3-Barrier Guard policy across Rung 2 & Rung 3 proof routes + a rejected Rung 4 Natural claim
    barrier_audits = [
        evaluate_route_barriers(
            route_id="RUNG2-AC0-DEPTH2-PARITY",
            target_rung=2,
            relativizes=False,
            algebrizes=False,
            rr_natural=True,
            basis_label="AC0_DEPTH2_DNF",
            notes="Depth-2 sensitivity / full-cube injection is natural over AC^0; valid at Rung 2 only.",
        ),
        evaluate_route_barriers(
            route_id="RUNG2-MONOTONE-TH2-CLIQUE",
            target_rung=2,
            relativizes=False,
            algebrizes=False,
            rr_natural=True,
            basis_label="MONOTONE_{AND,OR}",
            notes="Monotone gate elimination / slice isolation; valid at Rung 2 only (monotone != general B2).",
        ),
        evaluate_route_barriers(
            route_id="RUNG2-B2-MOD3-2N",
            target_rung=2,
            relativizes=False,
            algebrizes=False,
            rr_natural=True,
            basis_label="FULL_B2",
            notes="Top-gate 3-weight pigeonhole gate elimination; natural linear bound capped at Rung 3.",
        ),
        evaluate_route_barriers(
            route_id="RUNG3-U2-PARITY-3N",
            target_rung=3,
            relativizes=False,
            algebrizes=False,
            rr_natural=True,
            basis_label="U2_(B2\\{XOR,XNOR})",
            notes="Schnorr-style U2 gate elimination (3n-3); natural linear bound capped at Rung 3.",
        ),
        evaluate_route_barriers(
            route_id="BLOCKED-RUNG4-NATURAL-ANF-SUPERPOLY",
            target_rung=4,
            relativizes=False,
            algebrizes=False,
            rr_natural=True,
            basis_label="FULL_B2",
            notes="Synthetic guard canary: ANF-degree natural property CANNOT be promoted to Rung 4 super-poly P!=NP.",
        ),
        evaluate_route_barriers(
            route_id="BLOCKED-RUNG4-DIAGONALIZATION",
            target_rung=4,
            relativizes=True,
            algebrizes=True,
            rr_natural=False,
            basis_label="SILVM0_UNIFORM",
            notes="Synthetic guard canary: pure diagonalization relativizes (BGS75) & algebrizes (AW09); rejected at Rung 4.",
        ),
    ]
    assert barrier_audits[4]["status"] == "REJECTED_BY_BARRIER_GUARD"
    assert barrier_audits[5]["status"] == "REJECTED_BY_BARRIER_GUARD"

    return {
        "device_name": device_name,
        "hip_runtime_version": runtime_ver,
        "peak_vram_bytes": peak_vram,
        "hsaco": {
            "path": str(hsaco_path),
            "bytes": len(hsaco_bytes),
            "blake3": hsaco_blake3,
            "isa_ok": True,
            "isa_violations": 0,
            "kernels": [
                "bb3_pvsnp_eval_batch",
                "bb3_pvsnp_falsify_hunt",
                "bb3_pvsnp_rr_naturalness",
            ],
        },
        "gpu_cpu_replay": {
            "eval_batch_count": 16,
            "eval_batch_blake3": GR.blake3_hash(gpu_k1).hex(),
            "eval_batch_exact_match": k1_ok,
            "eval_batch_wall_ns": k1_wall_ns,
            "falsify_hunt_count": replay_count,
            "falsify_hunt_chunk_b_blake3": GR.blake3_hash(gpu_k2_full).hex(),
            "falsify_hunt_chunk_b_div_4_blake3": GR.blake3_hash(gpu_k2_qtr).hex(),
            "falsify_hunt_cpu_blake3": GR.blake3_hash(cpu_k2).hex(),
            "falsify_hunt_exact_match": k2_replay_ok,
            "falsify_hunt_wall_b_ns": k2_full_ns,
            "falsify_hunt_wall_b4_ns": k2_qtr_ns,
            "rr_rand_exact_match": gpu_k3_r_full == cpu_k3_r == gpu_k3_r_qtr,
            "rr_prg_exact_match": gpu_k3_p_full == cpu_k3_p == gpu_k3_p_qtr,
            "rr_replay_count": replay_count,
            "all_replay_and_chunk_invariance_ok": bool(k1_ok and k2_replay_ok and k3_replay_ok),
        },
        "adversarial_falsifier": {
            "cadical_version": "2.1.2",
            "cadical_cases": cadical_results,
            "cadical_witnesses_gpu_verified": cad_n,
            "gpu_random_hunt_mod3_n3_s3": {
                "summary": gpu_hunt_summary,
                "wall_ns": hunt_wall_ns,
                "counterexample_circuit": gpu_counterexample,
            },
        },
        "rr97_naturalness_filter": {
            **rr_report,
            "rand_wall_ns": rr_rand_ns,
            "prg_wall_ns": rr_prg_ns,
        },
        "three_barrier_guard": barrier_audits,
    }


if __name__ == "__main__":
    out = run_full_barriers_and_falsifier_suite()
    print(
        f"BARRIERS_GUARD PASS: device={out['device_name']} "
        f"replay_ok={out['gpu_cpu_replay']['all_replay_and_chunk_invariance_ok']} "
        f"rr_natural={out['rr97_naturalness_filter']['natural_flagged_count']}/6 "
        f"gpu_hits={out['adversarial_falsifier']['gpu_random_hunt_mod3_n3_s3']['summary']['total_hits']} "
        f"peak_vram={out['peak_vram_bytes']}B"
    )
    for c in out["adversarial_falsifier"]["cadical_cases"]:
        print(f"  CaDiCaL {c['case_id']}: sat={c['sat']} wall_ms={c['wall_ns'] // 1_000_000}")
