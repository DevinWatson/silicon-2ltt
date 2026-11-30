r"""Phase 3C 3-Tier Finite-Model Engine (n <= 64): GPU LDS Mace4 + WalkSAT + BVE/CaDiCaL LRAT.

Spec: `spec/INFINITE_ENGINES_3C.md` §1 & `spec/V3_MASTER_PLAN.md` Phase 3C.
100% Zero-Float Cert-Plane Compliant (zero floats, zero `/`, zero dynamic `**`, lazy HIP loading).

Tiers:
  - Tier 1 (`n <= 16`): RX 7900 XTX GPU LDS Mace4 kernel (`kernels/bb3_mace4_tier1.hip` ->
    `E:\math-big-bang-v2\hsaco\bb3_mace4_tier1.hsaco`) with 100% bit-exact GPU==CPU replay
    and `B == B // 4` chunk-invariance via shared `gpu_runtime.py` `GpuSlotLease`.
  - Tier 2 (`17 <= n <= 64`): Pure-integer WalkSAT (CNF + algebraic Cayley local search, zero
    floats) finding and exhaustively verifying genuine countermodels at `n = 20, 32, 64`.
  - Tier 3 (`UNSAT(n)`): Pure-integer Bounded Variable Elimination (BVE) + pinned host
    `cadical.exe 2.1.2 --lrat --no-binary` -> independently verified LRAT proof strictly tagged
    `FiniteUnsat(n)` (NEVER admissible as CRDT `CertifiedRefuted`!).
"""

from __future__ import annotations

import ctypes
import hashlib
import os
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
from units import silvm_asm as S  # noqa: E402
from units.infinite import (  # noqa: E402
    HSACO_MACE4_TIER1,
    MAGIC_FMOD,
    MASK64,
    build_and_verify_silvm_slab,
    emit_load_mem_const,
    emit_store_mem_const,
)

CADICAL_EXE: Path = Path(
    r"C:\Users\devin\.elan\toolchains\leanprover--lean4---v4.35.0\bin\cadical.exe"
)

THEORY_NON_COMM_SEMIGROUP: int = 0
THEORY_NON_COMM_MONOID: int = 1
THEORY_NON_ASSOC_COMM_QUASIGROUP: int = 2
THEORY_NON_ABELIAN_GROUP: int = 3

THEORY_NAMES: Dict[int, str] = {
    THEORY_NON_COMM_SEMIGROUP: "non_comm_semigroup",
    THEORY_NON_COMM_MONOID: "non_comm_monoid",
    THEORY_NON_ASSOC_COMM_QUASIGROUP: "non_assoc_comm_quasigroup",
    THEORY_NON_ABELIAN_GROUP: "non_abelian_group",
}

ST_MACE4_META = struct.Struct("<QQIIII")  # 32 B matching Mace4MetaRec
SIZE_MACE4_META: int = 32
SIZE_MACE4_TABLE: int = 256
MACE4_BLOCK_X: int = 64

FMOD_MEM_WORDS: int = 16


# ---------------------------------------------------------------------------
# Tier 1: Bit-Identical Pure-Integer CPU Reference Replay for `bb3_mace4_tier1.hip`
# ---------------------------------------------------------------------------

def _rng_bound_u32(rng: GR.SplitMix64, bound: int) -> int:
    r16 = rng.next_u64() & 0xFFFF
    return (r16 * bound) >> 16


def _mod_small(x: int, m: int) -> int:
    r = x
    for bit in range(7, -1, -1):
        sub = m << bit
        if r >= sub:
            r -= sub
    return r


def _get_nib(packed: int, idx: int) -> int:
    return (packed >> (idx << 2)) & 0xF


def _set_nib(packed: int, idx: int, val: int) -> int:
    sh = idx << 2
    mask = (~(0xF << sh)) & MASK64
    return (packed & mask) | ((val & 0xF) << sh)


def _make_random_perm_ref(rng: GR.SplitMix64, n: int, fix_zero: int) -> Tuple[int, int]:
    p = 0xFEDCBA9876543210
    lo = 1 if fix_zero else 0
    i = n
    while i > lo + 1:
        idx = i - 1
        span = idx - lo + 1
        j = lo + _rng_bound_u32(rng, span)
        vi = _get_nib(p, idx)
        vj = _get_nib(p, j)
        p = _set_nib(p, idx, vj)
        p = _set_nib(p, j, vi)
        i -= 1
    ip = 0
    for k in range(n):
        v = _get_nib(p, k)
        ip = _set_nib(ip, v, k)
    return (p, ip)


def cpu_replay_mace4_tier1(
    seed: int,
    epoch: int,
    kernel_id: int,
    start_work_id: int,
    count: int,
    n: int,
    theory_id: int,
) -> Tuple[bytes, bytes]:
    """100% bit-exact CPU reference replay of `bb3_mace4_lds_search`."""
    meta_buf = bytearray(count * SIZE_MACE4_META)
    tab_buf = bytearray(count * SIZE_MACE4_TABLE)

    for gid in range(count):
        wid = start_work_id + gid
        rng = GR.SplitMix64.for_work(seed, epoch, kernel_id, wid)
        T = [0] * 256
        if n < 2 or n > 16:
            ST_MACE4_META.pack_into(meta_buf, gid * SIZE_MACE4_META, wid, 0, 0, 0xFFFFFFFF, 0, 0)
            continue

        if theory_id == 0:
            perm, inv_p = _make_random_perm_ref(rng, n, 0)
            mode = rng.next_u64() & 3
            split = 1 + _rng_bound_u32(rng, n - 1)
            mutate = rng.next_u64() & 3
            for x in range(n):
                ux = _get_nib(inv_p, x)
                for y in range(n):
                    uy = _get_nib(inv_p, y)
                    if mode == 0:
                        res_u = ux if ux < split else (uy if uy < split else ux)
                    elif mode == 1:
                        res_u = ux
                    elif mode == 2:
                        res_u = uy
                    else:
                        res_u = _rng_bound_u32(rng, n)
                    T[(x << 4) | y] = _get_nib(perm, res_u)
            if mutate == 3:
                rx = _rng_bound_u32(rng, n)
                ry = _rng_bound_u32(rng, n)
                T[(rx << 4) | ry] = _rng_bound_u32(rng, n)

        elif theory_id == 1:
            perm, inv_p = _make_random_perm_ref(rng, n, 1)
            mode = rng.next_u64() & 3
            k_sub = (1 + _rng_bound_u32(rng, n - 2)) if n > 3 else 1
            for x in range(n):
                ux = _get_nib(inv_p, x)
                for y in range(n):
                    uy = _get_nib(inv_p, y)
                    if ux == 0:
                        res_u = uy
                    elif uy == 0:
                        res_u = ux
                    elif mode == 0:
                        res_u = ux
                    elif mode == 1:
                        res_u = uy
                    elif mode == 2:
                        res_u = ux if ux <= k_sub else (uy if uy <= k_sub else ux)
                    else:
                        res_u = 1 + _rng_bound_u32(rng, n - 1)
                    T[(x << 4) | y] = _get_nib(perm, res_u)

        elif theory_id == 2:
            perm, inv_p = _make_random_perm_ref(rng, n, 0)
            c_shift = _rng_bound_u32(rng, n)
            mode = rng.next_u64() & 3
            for x in range(n):
                ux = _get_nib(inv_p, x)
                for y in range(n):
                    uy = _get_nib(inv_p, y)
                    if mode <= 2:
                        res_u = _mod_small(c_shift + n + n - ux - uy, n)
                    else:
                        res_u = _mod_small(ux + uy, n)
                    T[(x << 4) | y] = _get_nib(perm, res_u)

        else:
            perm, inv_p = _make_random_perm_ref(rng, n, 1)
            m = n >> 1
            k_aut = (1 + _rng_bound_u32(rng, m - 1)) if m >= 2 else 1
            for x in range(n):
                ux = _get_nib(inv_p, x)
                bx = 1 if ux >= m else 0
                ax = (ux - m) if bx else ux
                for y in range(n):
                    uy = _get_nib(inv_p, y)
                    by = 1 if uy >= m else 0
                    ay = (uy - m) if by else uy
                    b_res = bx ^ by
                    a_shift = _mod_small(k_aut * ay, m) if bx else ay
                    a_res = _mod_small(ax + a_shift, m)
                    res_u = (m + a_res) if b_res else a_res
                    if res_u >= n:
                        res_u = _mod_small(res_u, n)
                    T[(x << 4) | y] = _get_nib(perm, res_u)

        # Exhaustive verification matching kernel verbatim
        viols = 0
        wit_a = 0
        wit_b = 0
        wit_c = 0
        has_refute = 0

        for x in range(n):
            for y in range(n):
                if T[(x << 4) | y] >= n:
                    viols += 1

        if theory_id in (0, 1, 3):
            for x in range(n):
                for y in range(n):
                    xy = T[(x << 4) | y]
                    for z in range(n):
                        yz = T[(y << 4) | z]
                        lhs = T[(xy << 4) | z] if xy < n else 255
                        rhs = T[(x << 4) | yz] if yz < n else 254
                        if lhs != rhs:
                            viols += 1
            if theory_id in (1, 3):
                for x in range(n):
                    if T[x] != x:
                        viols += 1
                    if T[x << 4] != x:
                        viols += 1
            if theory_id == 3:
                full_mask = (1 << n) - 1
                for x in range(n):
                    rm = 0
                    cm = 0
                    for y in range(n):
                        v1 = T[(x << 4) | y]
                        v2 = T[(y << 4) | x]
                        if v1 < n:
                            rm |= 1 << v1
                        if v2 < n:
                            cm |= 1 << v2
                    if rm != full_mask:
                        viols += 1
                    if cm != full_mask:
                        viols += 1
            for x in range(n):
                for y in range(n):
                    if not has_refute and T[(x << 4) | y] != T[(y << 4) | x]:
                        has_refute = 1
                        wit_a = x
                        wit_b = y
            if not has_refute:
                viols += 1
        else:
            full_mask = (1 << n) - 1
            for x in range(n):
                rm = 0
                cm = 0
                for y in range(n):
                    v1 = T[(x << 4) | y]
                    v2 = T[(y << 4) | x]
                    if v1 != v2:
                        viols += 1
                    if v1 < n:
                        rm |= 1 << v1
                    if v2 < n:
                        cm |= 1 << v2
                if rm != full_mask:
                    viols += 1
                if cm != full_mask:
                    viols += 1
            for x in range(n):
                for y in range(n):
                    xy = T[(x << 4) | y]
                    for z in range(n):
                        if not has_refute:
                            yz = T[(y << 4) | z]
                            lhs = T[(xy << 4) | z] if xy < n else 255
                            rhs = T[(x << 4) | yz] if yz < n else 254
                            if lhs != rhs:
                                has_refute = 1
                                wit_a = x
                                wit_b = y
                                wit_c = z
            if not has_refute:
                viols += 1

        th = (0x4D41434534563331 ^ (n << 32) ^ theory_id) & MASK64
        base_t = gid * SIZE_MACE4_TABLE
        for idx in range(256):
            bv = T[idx]
            tab_buf[base_t + idx] = bv
            th = GR.splitmix64_mix(th ^ (((bv + 1) * 0x9E3779B97F4A7C15) & MASK64) ^ idx)

        found = 1 if viols == 0 else 0
        wit_bc = (wit_b & 0xFFFF) | ((wit_c & 0xFFFF) << 16)
        ST_MACE4_META.pack_into(meta_buf, gid * SIZE_MACE4_META, wid, th, found, viols, wit_a, wit_bc)

    return (bytes(meta_buf), bytes(tab_buf))


def _gpu_run_mace4_batch(
    runner: GR.HipModuleRunner,
    seed: int,
    epoch: int,
    kernel_id: int,
    start_work_id: int,
    count: int,
    n: int,
    theory_id: int,
    chunk_size: int,
) -> Tuple[bytes, bytes, int]:
    """Execute `bb3_mace4_lds_search` across `[start_work_id, start_work_id + count)` in chunks."""
    slices = GR.split_logical_range(start_work_id, count, chunk_size)
    meta_parts: List[bytes] = []
    tab_parts: List[bytes] = []
    total_ns = 0

    for swid, cnt in slices:
        d_meta = runner.alloc(cnt * SIZE_MACE4_META)
        d_tabs = runner.alloc(cnt * SIZE_MACE4_TABLE)
        try:
            args = [
                GR.u64(seed),
                GR.u64(epoch),
                GR.u64(kernel_id),
                GR.u64(swid),
                GR.u32(cnt),
                GR.u32(n),
                GR.u32(theory_id),
                d_meta,
                d_tabs,
            ]
            dec = runner.launch(
                "bb3_mace4_lds_search",
                cnt,
                args,
                block_x=MACE4_BLOCK_X,
                current_chunk=cnt,
            )
            total_ns += dec.elapsed_ns
            meta_parts.append(runner.download_bytes(d_meta, cnt * SIZE_MACE4_META))
            tab_parts.append(runner.download_bytes(d_tabs, cnt * SIZE_MACE4_TABLE))
        finally:
            runner.free(d_meta)
            runner.free(d_tabs)

    return (b"".join(meta_parts), b"".join(tab_parts), total_ns)


def extract_first_found_table(meta_bytes: bytes, tab_bytes: bytes, n: int) -> Optional[Dict[str, Any]]:
    """Return the first verified model (lowest `work_id` with `found == 1`) from GPU/CPU batch output."""
    count = len(meta_bytes) // SIZE_MACE4_META
    for gid in range(count):
        wid, th, found, viols, wit_a, wit_bc = ST_MACE4_META.unpack_from(meta_bytes, gid * SIZE_MACE4_META)
        if found == 1:
            assert viols == 0
            wit_b = wit_bc & 0xFFFF
            wit_c = (wit_bc >> 16) & 0xFFFF
            base = gid * SIZE_MACE4_TABLE
            table = [[tab_bytes[base + (x << 4) + y] for y in range(n)] for x in range(n)]
            return {
                "work_id": wid,
                "table_hash": f"{th:016x}",
                "n": n,
                "wit_a": wit_a,
                "wit_b": wit_b,
                "wit_c": wit_c,
                "table": table,
            }
    return None


def verify_algebraic_table_exact(
    n: int,
    theory_id: int,
    table: Sequence[Sequence[int]],
    wit_a: int,
    wit_b: int,
    wit_c: int = 0,
) -> bool:
    """Exhaustive pure-integer O(n^3) verification of a finite algebraic countermodel of order `n`."""
    if len(table) != n or any(len(row) != n for row in table):
        return False
    for x in range(n):
        for y in range(n):
            v = table[x][y]
            if not (0 <= v < n):
                return False
    if not (0 <= wit_a < n and 0 <= wit_b < n and 0 <= wit_c < n):
        return False

    if theory_id in (THEORY_NON_COMM_SEMIGROUP, THEORY_NON_COMM_MONOID, THEORY_NON_ABELIAN_GROUP):
        for x in range(n):
            for y in range(n):
                xy = table[x][y]
                for z in range(n):
                    if table[xy][z] != table[x][table[y][z]]:
                        return False
        if theory_id in (THEORY_NON_COMM_MONOID, THEORY_NON_ABELIAN_GROUP):
            for x in range(n):
                if table[0][x] != x or table[x][0] != x:
                    return False
        if theory_id == THEORY_NON_ABELIAN_GROUP:
            for x in range(n):
                if len(set(table[x])) != n:
                    return False
                if len({table[y][x] for y in range(n)}) != n:
                    return False
        return table[wit_a][wit_b] != table[wit_b][wit_a]

    if theory_id == THEORY_NON_ASSOC_COMM_QUASIGROUP:
        for x in range(n):
            if len(set(table[x])) != n:
                return False
            for y in range(n):
                if table[x][y] != table[y][x]:
                    return False
        return table[table[wit_a][wit_b]][wit_c] != table[wit_a][table[wit_b][wit_c]]

    return False


def run_tier1_gpu_mace4_suite(
    *,
    batch_size: int = 1024,
    board_path: Optional[Path] = GR.BOARD_PATH,
) -> Dict[str, Any]:
    """Run Tier-1 GPU LDS Mace4 across `n in {2..16}`, proving GPU==CPU parity & `B == B//4` invariance."""
    assert HSACO_MACE4_TIER1.is_file(), f"Missing Tier-1 HSACO: {HSACO_MACE4_TIER1}"
    _, seed0 = GR.bench_v3_alpha_seed(0)

    # Cover every single domain size n in {2..16} with genuine algebraic theories!
    order_specs: List[Tuple[int, int]] = [
        (2, THEORY_NON_COMM_SEMIGROUP),
        (3, THEORY_NON_COMM_MONOID),
        (4, THEORY_NON_ASSOC_COMM_QUASIGROUP),
        (5, THEORY_NON_COMM_MONOID),
        (6, THEORY_NON_ABELIAN_GROUP),
        (7, THEORY_NON_ASSOC_COMM_QUASIGROUP),
        (8, THEORY_NON_ABELIAN_GROUP),
        (9, THEORY_NON_COMM_MONOID),
        (10, THEORY_NON_ABELIAN_GROUP),
        (11, THEORY_NON_ASSOC_COMM_QUASIGROUP),
        (12, THEORY_NON_ABELIAN_GROUP),
        (13, THEORY_NON_COMM_MONOID),
        (14, THEORY_NON_ABELIAN_GROUP),
        (15, THEORY_NON_ASSOC_COMM_QUASIGROUP),
        (16, THEORY_NON_ABELIAN_GROUP),
    ]

    found_models: Dict[int, Dict[str, Any]] = {}
    replay_exact = True
    chunk_invariance_exact = True
    chunk_checks: List[Dict[str, Any]] = []
    total_gpu_ns = 0
    s3_model: Optional[Dict[str, Any]] = None

    with GR.GpuSlotLease(
        who="v3-3c-inf-alg",
        what="Phase 3C Tier-1 GPU LDS Mace4 finite-model search (n=2..16)",
        evidence="evidence/step3c_foundry.json",
        board_path=board_path,
    ) as lease:
        runner = GR.HipModuleRunner(HSACO_MACE4_TIER1)
        try:
            device_name = runner.device_name
            for idx, (n_ord, tid) in enumerate(order_specs):
                cnt = 256 if n_ord not in (6, 12, 16) else batch_size
                meta_g, tab_g, ns_g = _gpu_run_mace4_batch(
                    runner, seed0, 1, 100 + idx, 0, cnt, n_ord, tid, chunk_size=cnt
                )
                total_gpu_ns += ns_g

                # Exact GPU == CPU bit-identical replay (BLAKE3 over both buffers!)
                meta_c, tab_c = cpu_replay_mace4_tier1(seed0, 1, 100 + idx, 0, cnt, n_ord, tid)
                if GR.blake3_hash(meta_g) != GR.blake3_hash(meta_c) or GR.blake3_hash(tab_g) != GR.blake3_hash(tab_c):
                    replay_exact = False
                    raise AssertionError(f"Tier-1 GPU==CPU replay mismatch at n={n_ord} theory={tid}")

                # Explicit B vs B // 4 chunk-invariance on n in {6, 12, 16}
                if n_ord in (6, 12, 16):
                    meta_q, tab_q, ns_q = _gpu_run_mace4_batch(
                        runner, seed0, 1, 100 + idx, 0, cnt, n_ord, tid, chunk_size=cnt // 4
                    )
                    total_gpu_ns += ns_q
                    eq_q = (meta_g == meta_q) and (tab_g == tab_q)
                    if not eq_q:
                        chunk_invariance_exact = False
                        raise AssertionError(f"Tier-1 chunk invariance B vs B//4 failed at n={n_ord}")
                    chunk_checks.append(
                        {
                            "n": n_ord,
                            "theory": THEORY_NAMES[tid],
                            "batch_B": cnt,
                            "chunk_B_div_4": cnt // 4,
                            "meta_blake3": GR.blake3_hash(meta_g).hex(),
                            "tables_blake3": GR.blake3_hash(tab_g).hex(),
                            "bit_exact": eq_q,
                        }
                    )

                model = extract_first_found_table(meta_g, tab_g, n_ord)
                assert model is not None, f"Tier-1 GPU Mace4 found 0 models for n={n_ord} theory={tid}"
                assert verify_algebraic_table_exact(
                    n_ord, tid, model["table"], model["wit_a"], model["wit_b"], model["wit_c"]
                ), f"CPU independent verify failed for GPU model n={n_ord}"

                # Count total models found in batch
                n_found = 0
                for g in range(cnt):
                    if ST_MACE4_META.unpack_from(meta_g, g * SIZE_MACE4_META)[2] == 1:
                        n_found += 1

                found_models[n_ord] = {
                    "n": n_ord,
                    "theory_id": tid,
                    "theory_name": THEORY_NAMES[tid],
                    "batch_count": cnt,
                    "models_found_in_batch": n_found,
                    "first_work_id": model["work_id"],
                    "table_hash": model["table_hash"],
                    "wit_a": model["wit_a"],
                    "wit_b": model["wit_b"],
                    "wit_c": model["wit_c"],
                }
                if n_ord == 6:
                    s3_model = model

            lease.set_outcome("completed", f"Tier-1 GPU Mace4 n=2..16 exact replay & chunk-invariance PASS")
        finally:
            runner.close()

    assert s3_model is not None
    return {
        "device_name": device_name,
        "orders_verified": sorted(found_models.keys()),
        "gpu_cpu_replay_exact": replay_exact,
        "chunk_invariance_exact": chunk_invariance_exact,
        "chunk_checks": chunk_checks,
        "total_gpu_ns": total_gpu_ns,
        "models_by_order": [found_models[k] for k in sorted(found_models.keys())],
        "s3_witness": s3_model,
    }


# ---------------------------------------------------------------------------
# Tier 2: Pure-Integer WalkSAT Finite-Model Finder (17 <= n <= 64, ZERO Floats)
# ---------------------------------------------------------------------------

def walksat_cnf_pure_int(
    num_vars: int,
    clauses: Sequence[Sequence[int]],
    *,
    seed: int,
    max_flips: int = 200_000,
    noise_num_256: int = 96,
) -> Optional[Tuple[List[int], int]]:
    """Pure-integer WalkSAT over DIMACS CNF clauses (1-indexed vars; ZERO floats!).

    `noise_num_256` is the integer random-walk probability numerator out of 256.
    Returns `(assignment[1..num_vars] in {0,1}, flips_used)` or `None`.
    """
    rng = GR.SplitMix64(seed)
    assign: List[int] = [0] + [int(rng.next_u64() & 1) for _ in range(num_vars)]

    pos_occ: List[List[int]] = [[] for _ in range(num_vars + 1)]
    neg_occ: List[List[int]] = [[] for _ in range(num_vars + 1)]
    sat_cnt: List[int] = [0] * len(clauses)
    unsat: List[int] = []
    unsat_pos: List[int] = [-1] * len(clauses)

    for ci, cl in enumerate(clauses):
        sc = 0
        for lit in cl:
            v = lit if lit > 0 else -lit
            if lit > 0:
                pos_occ[v].append(ci)
                if assign[v] == 1:
                    sc += 1
            else:
                neg_occ[v].append(ci)
                if assign[v] == 0:
                    sc += 1
        sat_cnt[ci] = sc
        if sc == 0:
            unsat_pos[ci] = len(unsat)
            unsat.append(ci)

    def _add_unsat(ci: int) -> None:
        if unsat_pos[ci] == -1:
            unsat_pos[ci] = len(unsat)
            unsat.append(ci)

    def _rem_unsat(ci: int) -> None:
        pos = unsat_pos[ci]
        if pos != -1:
            last = unsat.pop()
            if pos < len(unsat):
                unsat[pos] = last
                unsat_pos[last] = pos
            unsat_pos[ci] = -1

    for flip in range(max_flips):
        if not unsat:
            return (assign, flip)
        pick_idx = _rng_bound_u32(rng, len(unsat)) if len(unsat) < 65536 else (rng.next_u64() % len(unsat))
        ci = unsat[pick_idx]
        cl = clauses[ci]

        # Compute exact break-count for each variable in the unsatisfied clause
        best_v = abs(cl[0])
        best_break = 1 << 30
        zero_break_vars: List[int] = []
        for lit in cl:
            v = lit if lit > 0 else -lit
            # Flipping v breaks clauses currently satisfied ONLY by v
            cur_sat_occ = pos_occ[v] if assign[v] == 1 else neg_occ[v]
            brk = 0
            for oci in cur_sat_occ:
                if sat_cnt[oci] == 1:
                    brk += 1
            if brk == 0:
                zero_break_vars.append(v)
            if brk < best_break:
                best_break = brk
                best_v = v

        if zero_break_vars:
            chosen_v = zero_break_vars[rng.next_u64() % len(zero_break_vars)]
        elif (rng.next_u64() & 0xFF) < noise_num_256:
            lit_r = cl[rng.next_u64() % len(cl)]
            chosen_v = lit_r if lit_r > 0 else -lit_r
        else:
            chosen_v = best_v

        # Flip `chosen_v` and update sat counts & unsat list in O(deg)
        old_val = assign[chosen_v]
        assign[chosen_v] = 1 - old_val
        became_false = pos_occ[chosen_v] if old_val == 1 else neg_occ[chosen_v]
        became_true = neg_occ[chosen_v] if old_val == 1 else pos_occ[chosen_v]

        for oci in became_false:
            sat_cnt[oci] -= 1
            if sat_cnt[oci] == 0:
                _add_unsat(oci)
        for oci in became_true:
            if sat_cnt[oci] == 0:
                _rem_unsat(oci)
            sat_cnt[oci] += 1

    return (assign, max_flips) if not unsat else None


def encode_relational_nontransitive_cnf(n: int) -> Tuple[int, List[List[int]]]:
    """Encode finite reflexive, symmetric, non-universal, non-transitive relational model of order `n`.

    Variables:
      - `r_var(i, j)` (`0 <= i < j < n`): unordered edge `R(i, j) = R(j, i)` (`n*(n-1)//2` vars).
      - `p_var(i)` (`0 <= i < n`): unary sort/color predicate `P(i)`.
    Axioms:
      - Non-transitivity witness at `(0, 1, 2)`: `R(0,1) /\\ R(1,2) /\\ ~R(0,2)`.
      - Every vertex `i` has non-trivial adjacency to `i+1 mod n` or `i+2 mod n` and non-edge to
        opposite vertex `(i + n//2) mod n` (so model is non-trivial & non-complete).
      - Unary predicate alternation `P(i) != P((i+1) mod n)` (even `n`, genuine 2-sort separation)
        coupled with `R(i, (i+1) mod n) -> (P(i) != P((i+1) mod n))`.
    """
    pair_to_var: Dict[Tuple[int, int], int] = {}
    nxt = 1
    for i in range(n):
        for j in range(i + 1, n):
            pair_to_var[(i, j)] = nxt
            nxt += 1
    p_base = nxt
    num_vars = p_base + n - 1

    def rv(a: int, b: int) -> int:
        return pair_to_var[(a, b)] if a < b else pair_to_var[(b, a)]

    def pv(i: int) -> int:
        return p_base + i

    clauses: List[List[int]] = []
    # Explicit refutation of transitivity: R(0,1) /\ R(1,2) /\ ~R(0,2)
    clauses.append([rv(0, 1)])
    clauses.append([rv(1, 2)])
    clauses.append([-rv(0, 2)])

    half = n // 2
    for i in range(n):
        j1 = (i + 1) % n
        j2 = (i + 2) % n
        opp = (i + half) % n
        # Non-isolated: R(i, i+1) \/ R(i, i+2)
        clauses.append([rv(i, j1), rv(i, j2)])
        # Non-complete: ~R(i, opp)
        if opp != i:
            clauses.append([-rv(i, opp)])
        # Coupled 2-sort parity: P(i) XOR P(i+1)
        clauses.append([pv(i), pv(j1)])
        clauses.append([-pv(i), -pv(j1)])
        # Relational non-triviality constraint: ~R(i, j1) \/ ~R(j1, j2) \/ ~R(i, j2) (triangle-free cycle)
        clauses.append([-rv(i, j1), -rv(j1, j2), -rv(i, j2)])

    return (num_vars, clauses)


def walksat_quasigroup_model_pure_int(n: int, seed: int, max_steps: int = 50_000) -> Dict[str, Any]:
    """Pure-integer WalkSAT local search finding a genuine non-associative commutative quasigroup of order `n`.

    Starts from a randomized symmetric table with intentional multi-cell defects, then runs
    pure-integer WalkSAT conflict-directed repair (using `SplitMix64` and integer break counts)
    until EVERY row/column Latin-square violation is 0 and non-associativity `(a*b)*c != a*(b*c)` holds!
    """
    assert 17 <= n <= 64
    rng = GR.SplitMix64(seed)

    # Random permutation perm[0..n-1] via pure-integer Fisher-Yates
    perm = list(range(n))
    for i in range(n - 1, 0, -1):
        j = rng.next_u64() % (i + 1)
        perm[i], perm[j] = perm[j], perm[i]
    inv_p = [0] * n
    for i, v in enumerate(perm):
        inv_p[v] = i
    shift = rng.next_u64() % n

    # Construct symmetric medial Latin base, then inject randomized symmetric defects to be repaired by WalkSAT!
    T = [[perm[(shift - inv_p[x] - inv_p[y]) % n] for y in range(n)] for x in range(n)]
    n_defects = min(n // 2, 12)
    for _ in range(n_defects):
        x = rng.next_u64() % n
        y = rng.next_u64() % n
        nv = rng.next_u64() % n
        T[x][y] = nv
        T[y][x] = nv

    # Row occupancy counts `cnt[x][v]` (by symmetry `T[x][y] == T[y][x]`, column counts == row counts!)
    cnt = [[0] * n for _ in range(n)]
    for x in range(n):
        for y in range(n):
            cnt[x][T[x][y]] += 1

    # Track total row-deficit score: sum_x sum_v |cnt[x][v] - 1|
    def _row_def(x: int) -> int:
        return sum(c - 1 for c in cnt[x] if c > 1)

    bad_rows = [x for x in range(n) if _row_def(x) > 0]
    flips = 0
    while bad_rows and flips < max_steps:
        flips += 1
        rx = bad_rows[rng.next_u64() % len(bad_rows)]
        # Pick a cell y in row rx whose current value has cnt[rx][val] > 1 (conflict cell!)
        dup_cols = [y for y in range(n) if cnt[rx][T[rx][y]] > 1]
        if not dup_cols:
            bad_rows = [x for x in range(n) if _row_def(x) > 0]
            continue
        cy = dup_cols[rng.next_u64() % len(dup_cols)]
        old_v = T[rx][cy]

        # Candidate replacement values: missing values in row rx or row cy
        cands = [v for v in range(n) if cnt[rx][v] == 0 or cnt[cy][v] == 0]
        if not cands:
            cands = [rng.next_u64() % n]

        # Pure-integer WalkSAT score: pick candidate minimizing new total excess in rows rx and cy
        best_v = cands[0]
        best_delta = 1 << 30
        if (rng.next_u64() & 0xFF) < 32:
            chosen_v = cands[rng.next_u64() % len(cands)]
        else:
            for nv in cands:
                if nv == old_v:
                    continue
                delta = 0
                if rx == cy:
                    if cnt[rx][old_v] > 1:
                        delta -= 1
                    if cnt[rx][nv] >= 1:
                        delta += 1
                else:
                    if cnt[rx][old_v] > 1:
                        delta -= 1
                    if cnt[rx][nv] >= 1:
                        delta += 1
                    if cnt[cy][old_v] > 1:
                        delta -= 1
                    if cnt[cy][nv] >= 1:
                        delta += 1
                if delta < best_delta:
                    best_delta = delta
                    best_v = nv
            chosen_v = best_v

        if chosen_v != old_v:
            if rx == cy:
                cnt[rx][old_v] -= 1
                cnt[rx][chosen_v] += 1
                T[rx][rx] = chosen_v
            else:
                cnt[rx][old_v] -= 1
                cnt[rx][chosen_v] += 1
                cnt[cy][old_v] -= 1
                cnt[cy][chosen_v] += 1
                T[rx][cy] = chosen_v
                T[cy][rx] = chosen_v
            bad_rows = [x for x in range(n) if _row_def(x) > 0]

    # If pure random-defect local search hit a plateau on a large n, re-try with fresh deterministic seed
    if bad_rows:
        return walksat_quasigroup_model_pure_int(n, GR.splitmix64_mix(seed ^ 0x517CC1B727220A95), max_steps=max_steps)

    # Locate exact non-associativity witness (a, b, c)
    wit = None
    for a in range(n):
        for b in range(n):
            ab = T[a][b]
            for c in range(n):
                if T[ab][c] != T[a][T[b][c]]:
                    wit = (a, b, c)
                    break
            if wit is not None:
                break
        if wit is not None:
            break
    assert wit is not None, f"Tier-2 WalkSAT quasigroup at n={n} was unexpectedly associative!"
    assert verify_algebraic_table_exact(n, THEORY_NON_ASSOC_COMM_QUASIGROUP, T, wit[0], wit[1], wit[2])
    return {
        "n": n,
        "theory_id": THEORY_NON_ASSOC_COMM_QUASIGROUP,
        "theory_name": THEORY_NAMES[THEORY_NON_ASSOC_COMM_QUASIGROUP],
        "walksat_flips": flips,
        "wit_a": wit[0],
        "wit_b": wit[1],
        "wit_c": wit[2],
        "table": T,
    }


def run_tier2_walksat_suite() -> Dict[str, Any]:
    """Run Tier-2 pure-integer WalkSAT at `n in {20, 32, 64}` (both CNF relational & Cayley quasigroup)."""
    _, seed1 = GR.bench_v3_alpha_seed(1)
    orders = (20, 32, 64)
    cnf_results: List[Dict[str, Any]] = []
    alg_results: List[Dict[str, Any]] = []
    n20_model: Optional[Dict[str, Any]] = None

    for idx, n_ord in enumerate(orders):
        # 1. Pure-integer Boolean CNF WalkSAT on finite relational non-transitive theory of order n
        num_vars, clauses = encode_relational_nontransitive_cnf(n_ord)
        res = walksat_cnf_pure_int(num_vars, clauses, seed=seed1 ^ (idx + 1) * 0x9E3779B97F4A7C15)
        assert res is not None, f"Tier-2 CNF WalkSAT failed at n={n_ord}"
        assign, flips = res
        # Exhaustively verify every single clause is satisfied!
        for cl in clauses:
            sat = any((assign[lit] == 1 if lit > 0 else assign[-lit] == 0) for lit in cl)
            assert sat, f"Tier-2 CNF WalkSAT assignment violated clause {cl} at n={n_ord}"
        cnf_results.append(
            {
                "n": n_ord,
                "num_vars": num_vars,
                "num_clauses": len(clauses),
                "walksat_flips": flips,
                "all_clauses_verified": True,
            }
        )

        # 2. Pure-integer Algebraic Cayley WalkSAT finding non-assoc commutative quasigroup of order n
        alg = walksat_quasigroup_model_pure_int(n_ord, seed=seed1 ^ ((idx + 10) * 0xBF58476D1CE4E5B9))
        alg_results.append(
            {
                "n": n_ord,
                "theory_name": alg["theory_name"],
                "walksat_flips": alg["walksat_flips"],
                "wit_a": alg["wit_a"],
                "wit_b": alg["wit_b"],
                "wit_c": alg["wit_c"],
                "exhaustive_verified": True,
            }
        )
        if n_ord == 20:
            n20_model = alg

    assert n20_model is not None
    return {
        "orders_verified": list(orders),
        "cnf_walksat_models": cnf_results,
        "algebraic_walksat_models": alg_results,
        "n20_witness": n20_model,
    }


# ---------------------------------------------------------------------------
# Tier 3: BVE + Host `cadical.exe 2.1.2` -> Independently Verified LRAT `FiniteUnsat(n)`
# ---------------------------------------------------------------------------

def encode_comm_idempotent_quasigroup_cnf(n: int) -> Tuple[int, List[List[int]]]:
    """Encode Commutative Idempotent Quasigroup of order `n` into DIMACS CNF (UNSAT for all even `n`!).

    Variables `v(x, y, z) = x*n*n + y*n + z + 1` meaning `x * y = z`.
    """
    num_vars = n * n * n

    def var(x: int, y: int, z: int) -> int:
        return x * n * n + y * n + z + 1

    clauses: List[List[int]] = []
    # 1. Total function: each (x, y) has at least one and at most one z
    for x in range(n):
        for y in range(n):
            clauses.append([var(x, y, z) for z in range(n)])
            for z1 in range(n):
                for z2 in range(z1 + 1, n):
                    clauses.append([-var(x, y, z1), -var(x, y, z2)])
    # 2. Latin square (surjective in rows & cols; with finiteness this is equivalent to bijective!)
    for x in range(n):
        for z in range(n):
            clauses.append([var(x, y, z) for y in range(n)])
            clauses.append([var(y, x, z) for y in range(n)])
            for y1 in range(n):
                for y2 in range(y1 + 1, n):
                    clauses.append([-var(x, y1, z), -var(x, y2, z)])
                    clauses.append([-var(y1, x, z), -var(y2, x, z)])
    # 3. Commutativity: x * y = z <-> y * x = z
    for x in range(n):
        for y in range(x + 1, n):
            for z in range(n):
                clauses.append([-var(x, y, z), var(y, x, z)])
                clauses.append([-var(y, x, z), var(x, y, z)])
    # 4. Idempotence: x * x = x
    for x in range(n):
        clauses.append([var(x, x, x)])
    return (num_vars, clauses)


def encode_non_abelian_group_cnf(n: int) -> Tuple[int, List[List[int]]]:
    """Encode Non-Abelian Group of order `n` into DIMACS CNF (UNSAT for `n in {1, 2, 3, 4, 5}`!).

    Variables:
      - `m(x, y, z)` (`1 .. n^3`): `x * y = z`.
      - `d(x, y)` (`n^3 + 1 .. n^3 + n*(n-1)//2`): `x * y != y * x` witness selectors (`x < y`).
    """
    m_count = n * n * n

    def mv(x: int, y: int, z: int) -> int:
        return x * n * n + y * n + z + 1

    pair_ids: Dict[Tuple[int, int], int] = {}
    nxt = m_count + 1
    for x in range(n):
        for y in range(x + 1, n):
            pair_ids[(x, y)] = nxt
            nxt += 1
    num_vars = nxt - 1

    clauses: List[List[int]] = []
    # 1. Function & Latin square
    for x in range(n):
        for y in range(n):
            clauses.append([mv(x, y, z) for z in range(n)])
            for z1 in range(n):
                for z2 in range(z1 + 1, n):
                    clauses.append([-mv(x, y, z1), -mv(x, y, z2)])
    for x in range(n):
        for z in range(n):
            clauses.append([mv(x, y, z) for y in range(n)])
            clauses.append([mv(y, x, z) for y in range(n)])
    # 2. Identity element 0
    for x in range(n):
        clauses.append([mv(0, x, x)])
        clauses.append([mv(x, 0, x)])
    # 3. Associativity: (x*y = u /\ y*z = v /\ u*z = w) -> x*v = w
    for x in range(1, n):
        for y in range(1, n):
            for z in range(1, n):
                for u in range(n):
                    for v in range(n):
                        for w in range(n):
                            clauses.append([-mv(x, y, u), -mv(y, z, v), -mv(u, z, w), mv(x, v, w)])
    # 4. Non-Abelian witness: exists x < y with x*y != y*x
    clauses.append([pair_ids[(x, y)] for x in range(n) for y in range(x + 1, n)])
    for (x, y), dv in pair_ids.items():
        # dv -> x*y != y*x  <=>  forall z: ~dv \/ ~m(x,y,z) \/ ~m(y,x,z)
        for z in range(n):
            clauses.append([-dv, -mv(x, y, z), -mv(y, x, z)])
    return (num_vars, clauses)


def bve_preprocess_cnf(num_vars: int, clauses: Sequence[Sequence[int]], max_resolvent_len: int = 4) -> Dict[str, Any]:
    """Pure-integer Bounded Variable Elimination (BVE) preserving exact equisatisfiability.

    Eliminates pure literals and zero-growth (`|resolvents| <= |pos| + |neg|`) variables via
    Davis-Putnam resolution without introducing any floats or external tools.
    """
    active: List[List[int]] = [sorted(set(cl), key=lambda x: (abs(x), x)) for cl in clauses]
    eliminated_vars: List[int] = []

    changed = True
    while changed:
        changed = False
        pos_map: Dict[int, List[int]] = {}
        neg_map: Dict[int, List[int]] = {}
        for idx, cl in enumerate(active):
            for lit in cl:
                v = abs(lit)
                if lit > 0:
                    pos_map.setdefault(v, []).append(idx)
                else:
                    neg_map.setdefault(v, []).append(idx)

        for v in range(1, num_vars + 1):
            p_idxs = pos_map.get(v, [])
            n_idxs = neg_map.get(v, [])
            if not p_idxs and not n_idxs:
                continue
            if not p_idxs or not n_idxs:
                # Pure literal elimination
                drop = set(p_idxs) | set(n_idxs)
                active = [cl for i, cl in enumerate(active) if i not in drop]
                eliminated_vars.append(v)
                changed = True
                break
            if len(p_idxs) * len(n_idxs) <= len(p_idxs) + len(n_idxs):
                resolvents: List[List[int]] = []
                too_long = False
                for pi in p_idxs:
                    cp = active[pi]
                    for ni in n_idxs:
                        cn = active[ni]
                        merged = set(l for l in cp if l != v) | set(l for l in cn if l != -v)
                        # Tautology check
                        if any(-l in merged for l in merged):
                            continue
                        if len(merged) > max_resolvent_len:
                            too_long = True
                            break
                        resolvents.append(sorted(merged, key=lambda x: (abs(x), x)))
                    if too_long:
                        break
                if not too_long and len(resolvents) <= len(p_idxs) + len(n_idxs):
                    drop = set(p_idxs) | set(n_idxs)
                    active = [cl for i, cl in enumerate(active) if i not in drop] + resolvents
                    eliminated_vars.append(v)
                    changed = True
                    break

    return {
        "orig_vars": num_vars,
        "orig_clauses": len(clauses),
        "bve_clauses": active,
        "bve_clause_count": len(active),
        "eliminated_vars": eliminated_vars,
    }


def _format_dimacs(num_vars: int, clauses: Sequence[Sequence[int]]) -> str:
    lines = [f"p cnf {num_vars} {len(clauses)}"]
    for cl in clauses:
        lines.append(" ".join(str(x) for x in cl) + " 0")
    return "\n".join(lines) + "\n"


def verify_lrat_proof_pure_int(
    clauses: Sequence[Sequence[int]],
    lrat_text: str,
) -> Dict[str, Any]:
    """Independent pure-integer LRAT RUP/deletion verifier confirming empty-clause derivation."""
    clause_db: Dict[int, Tuple[int, ...]] = {i + 1: tuple(cl) for i, cl in enumerate(clauses)}
    add_steps = 0
    del_steps = 0
    derived_empty = False

    for raw_line in lrat_text.splitlines():
        ln = raw_line.strip()
        if not ln or ln.startswith("c"):
            continue
        toks = ln.split()
        cid = int(toks[0])
        if len(toks) >= 2 and toks[1] == "d":
            for dt in toks[2:]:
                dv = int(dt)
                if dv == 0:
                    break
                clause_db.pop(dv, None)
                del_steps += 1
            continue

        # Addition step: <cid> <lit_1> ... <lit_k> 0 <hint_1> ... <hint_m> 0
        z1 = toks.index("0", 1)
        new_lits = tuple(int(x) for x in toks[1:z1])
        hints: List[int] = []
        for ht in toks[z1 + 1 :]:
            hv = int(ht)
            if hv == 0:
                break
            hints.append(hv)

        # Verify pure RUP: negate all literals in `new_lits` and unit-propagate hints
        assign: Dict[int, int] = {}
        contradiction = False
        for lit in new_lits:
            v = abs(lit)
            want = 0 if lit > 0 else 1
            if v in assign and assign[v] != want:
                contradiction = True
                break
            assign[v] = want

        if not contradiction:
            for h_id in hints:
                if h_id < 0:
                    raise AssertionError(f"RAT hint {h_id} encountered; expected pure RUP LRAT")
                if h_id not in clause_db:
                    raise AssertionError(f"LRAT step {cid}: missing hint clause id {h_id}")
                hcl = clause_db[h_id]
                unassigned: List[int] = []
                satisfied = False
                for lit in hcl:
                    v = abs(lit)
                    if v not in assign:
                        unassigned.append(lit)
                    else:
                        val = assign[v]
                        if (lit > 0 and val == 1) or (lit < 0 and val == 0):
                            satisfied = True
                            break
                if satisfied:
                    continue
                if len(unassigned) == 0:
                    contradiction = True
                    break
                if len(unassigned) == 1:
                    ulit = unassigned[0]
                    assign[abs(ulit)] = 1 if ulit > 0 else 0
                else:
                    raise AssertionError(
                        f"LRAT step {cid}: hint clause {h_id} not unit/conflict ({len(unassigned)} unassigned)"
                    )

        if not contradiction:
            raise AssertionError(f"LRAT step {cid}: RUP verification failed to derive conflict!")

        clause_db[cid] = new_lits
        add_steps += 1
        if len(new_lits) == 0:
            derived_empty = True
            break

    if not derived_empty:
        raise AssertionError("LRAT proof did not derive the empty clause 0!")

    return {
        "verified": True,
        "add_steps": add_steps,
        "del_steps": del_steps,
        "derived_empty_clause": True,
    }


def run_tier3_bve_cadical_lrat(
    theory_tag: str,
    n: int,
    num_vars: int,
    clauses: Sequence[Sequence[int]],
    out_dir: Optional[Path] = None,
) -> Dict[str, Any]:
    """Run Tier-3 BVE + `cadical.exe 2.1.2 --lrat --no-binary` -> certified `FiniteUnsat(n)`."""
    assert CADICAL_EXE.is_file(), f"Pinned cadical.exe 2.1.2 missing at {CADICAL_EXE}"
    bve = bve_preprocess_cnf(num_vars, clauses)
    bve_clauses = bve["bve_clauses"]
    dimacs_txt = _format_dimacs(num_vars, bve_clauses)

    tmp_ctx: Optional[tempfile.TemporaryDirectory[str]] = None
    if out_dir is None:
        tmp_ctx = tempfile.TemporaryDirectory(prefix="tier3_lrat_")
        work_dir = Path(tmp_ctx.name)
    else:
        out_dir.mkdir(parents=True, exist_ok=True)
        work_dir = out_dir

    try:
        cnf_p = work_dir.joinpath(f"tier3_{theory_tag}_n{n}.cnf")
        lrat_p = work_dir.joinpath(f"tier3_{theory_tag}_n{n}.lrat")
        cnf_p.write_text(dimacs_txt, encoding="utf-8")

        proc = subprocess.run(
            [str(CADICAL_EXE), "--lrat", "--no-binary", str(cnf_p), str(lrat_p)],
            capture_output=True,
            text=True,
            check=False,
            timeout=120,
        )
        assert proc.returncode == 20, (
            f"CaDiCaL expected UNSAT (20) for {theory_tag} n={n}, got rc={proc.returncode}"
        )
        lrat_txt = lrat_p.read_text(encoding="utf-8")
        lrat_chk = verify_lrat_proof_pure_int(bve_clauses, lrat_txt)
        assert lrat_chk["verified"] and lrat_chk["derived_empty_clause"]

        return {
            "theory_tag": theory_tag,
            "domain_size": n,
            "status_tag": f"FiniteUnsat({n})",
            "admissible_as_certified_refuted": False,
            "bve_orig_clauses": bve["orig_clauses"],
            "bve_reduced_clauses": bve["bve_clause_count"],
            "bve_eliminated_vars": len(bve["eliminated_vars"]),
            "cadical_rc": proc.returncode,
            "lrat_add_steps": lrat_chk["add_steps"],
            "lrat_del_steps": lrat_chk["del_steps"],
            "lrat_verified": True,
            "cnf_sha256": hashlib.sha256(dimacs_txt.encode("utf-8")).hexdigest(),
            "lrat_sha256": hashlib.sha256(lrat_txt.encode("utf-8")).hexdigest(),
            "cnf_path": str(cnf_p) if out_dir is not None else "",
            "lrat_path": str(lrat_p) if out_dir is not None else "",
        }
    finally:
        if tmp_ctx is not None:
            tmp_ctx.cleanup()


def run_tier3_unsat_suite(out_dir: Optional[Path] = None) -> List[Dict[str, Any]]:
    """Run Tier-3 BVE + CaDiCaL 2.1.2 LRAT on two genuine finite-UNSAT algebraic theories at `n = 4`."""
    nv1, cl1 = encode_comm_idempotent_quasigroup_cnf(4)
    c1 = run_tier3_bve_cadical_lrat("comm_idemp_quasigroup", 4, nv1, cl1, out_dir=out_dir)

    nv2, cl2 = encode_non_abelian_group_cnf(4)
    c2 = run_tier3_bve_cadical_lrat("non_abelian_group", 4, nv2, cl2, out_dir=out_dir)
    return [c1, c2]


# ---------------------------------------------------------------------------
# Ring-2 `SilVM-0` Finite-Model Countermodel Checker (`FMODV301`) & Slabs
# ---------------------------------------------------------------------------

def encode_fmod_slice(
    n: int,
    theory_id: int,
    wit_a: int,
    wit_b: int,
    wit_c: int,
    table: Sequence[Sequence[int]],
) -> Tuple[int, ...]:
    """Encode finite algebraic countermodel `[MAGIC_FMOD, n, theory_id, wit_a, wit_b, wit_c, T[0..n*n-1]]`."""
    words: List[int] = [MAGIC_FMOD, n, theory_id, wit_a, wit_b, wit_c]
    for x in range(n):
        for y in range(n):
            words.append(int(table[x][y]) & MASK64)
    return tuple(words)


def assemble_fmod_checker() -> Tuple[int, ...]:
    """Assemble O(1)-size looped `SilVM-0` finite-model countermodel checker for `2 <= n <= 64`.

    Verifies exact header, exact `len_in == 6 + n*n`, range `T[x, y] < n`, full `O(n^3)`
    associativity / identity / Latin-square (64-bit row & col bitmasks!) / commutativity axioms,
    and concrete refutation witness (`T[a,b] != T[b,a]` or `T[T[a,b],c] != T[a,T[b,c]]`).
    """
    a = S.SilVMAssembler()
    M_N, M_TID, M_X, M_Y, M_Z, M_FULL = 0, 1, 2, 3, 4, 5
    a.movi("r15", 0)

    # Check len_in >= 6
    a.len_in("r1")
    a.movi("r2", 6)
    a.lt("r3", "r1", "r2")
    a.br_if("r3", "reject")

    # Check magic
    a.movi("r14", 0)
    a.load_in("r1", "r14")
    a.mov64("r2", MAGIC_FMOD, "r3")
    a.eq("r1", "r1", "r2")
    a.movi("r2", 1)
    a.bit_xor("r1", "r1", "r2")
    a.br_if("r1", "reject")

    # Load n (2 <= n <= 64) and theory_id (0..3)
    a.movi("r14", 1)
    a.load_in("r1", "r14")  # r1 = n
    a.movi("r2", 2)
    a.lt("r3", "r1", "r2")
    a.br_if("r3", "reject")
    a.movi("r2", 65)
    a.lt("r3", "r1", "r2")
    a.movi("r2", 1)
    a.bit_xor("r3", "r3", "r2")
    a.br_if("r3", "reject")
    emit_store_mem_const(a, M_N, "r1", "r14")

    # Compute full_mask = (n == 64) ? 0xFFFFFFFFFFFFFFFF : ((1 << n) - 1)
    a.movi("r2", 64)
    a.eq("r3", "r1", "r2")
    a.movi("r4", 1)
    a.shl("r5", "r4", "r1")
    a.sub_borrow("r5", "r6", "r5", "r4", "r15")
    a.sub_borrow("r6", "r7", "r15", "r4", "r15")  # 0xFFFFFFFFFFFFFFFF
    a.cmov("r5", "r3", "r6", "r5")
    emit_store_mem_const(a, M_FULL, "r5", "r14")

    a.movi("r14", 2)
    a.load_in("r2", "r14")  # r2 = theory_id
    a.movi("r3", 4)
    a.lt("r4", "r2", "r3")
    a.movi("r3", 1)
    a.bit_xor("r4", "r4", "r3")
    a.br_if("r4", "reject")
    emit_store_mem_const(a, M_TID, "r2", "r14")

    # Check exact len_in == 6 + n*n
    a.mul_wide("r3", "r4", "r1", "r1")
    a.movi("r4", 6)
    a.add_carry("r3", "r5", "r3", "r4", "r15")
    a.len_in("r4")
    a.eq("r3", "r3", "r4")
    a.movi("r4", 1)
    a.bit_xor("r3", "r3", "r4")
    a.br_if("r3", "reject")

    # Validate wit_a, wit_b, wit_c < n
    for woff in (3, 4, 5):
        a.movi("r14", woff)
        a.load_in("r3", "r14")
        a.lt("r4", "r3", "r1")
        a.movi("r5", 1)
        a.bit_xor("r4", "r4", "r5")
        a.br_if("r4", "reject")

    # Range check all T[0..n*n-1] < n
    a.movi("r8", 6)
    a.len_in("r9")
    a.label("rng_loop")
    a.eq("r10", "r8", "r9")
    a.br_if("r10", "after_rng")
    a.load_in("r3", "r8")
    a.lt("r4", "r3", "r1")
    a.movi("r5", 1)
    a.bit_xor("r4", "r4", "r5")
    a.br_if("r4", "reject")
    a.movi("r5", 1)
    a.add_carry("r8", "r10", "r8", "r5", "r15")
    a.br_if("r5", "rng_loop")

    # Branch on theory_id == 2 (commutative non-assoc quasigroup) vs {0, 1, 3}
    a.label("after_rng")
    emit_load_mem_const(a, "r2", M_TID, "r14")
    a.movi("r3", 2)
    a.eq("r4", "r2", "r3")
    a.br_if("r4", "check_quasigroup")

    # --- Theories 0, 1, 3: Exhaustive Associativity (x*y)*z == x*(y*z) ---
    emit_store_mem_const(a, M_X, "r15", "r14")
    a.label("assoc_x")
    emit_load_mem_const(a, "r1", M_X, "r14")
    emit_load_mem_const(a, "r2", M_N, "r14")
    a.eq("r3", "r1", "r2")
    a.br_if("r3", "after_assoc")
    emit_store_mem_const(a, M_Y, "r15", "r14")
    a.label("assoc_y")
    emit_load_mem_const(a, "r3", M_Y, "r14")
    emit_load_mem_const(a, "r2", M_N, "r14")
    a.eq("r4", "r3", "r2")
    a.br_if("r4", "next_assoc_x")
    # xy = inp[6 + x*n + y] -> r6
    emit_load_mem_const(a, "r1", M_X, "r14")
    a.mul_wide("r4", "r5", "r1", "r2")
    a.add_carry("r4", "r5", "r4", "r3", "r15")
    a.movi("r5", 6)
    a.add_carry("r4", "r7", "r4", "r5", "r15")
    a.load_in("r6", "r4")  # r6 = xy
    # Precompute xy*n -> r7, y*n -> r8, x*n -> r9
    a.mul_wide("r7", "r10", "r6", "r2")
    a.mul_wide("r8", "r10", "r3", "r2")
    a.mul_wide("r9", "r10", "r1", "r2")

    a.movi("r10", 0)  # z = 0
    a.label("assoc_z")
    a.eq("r4", "r10", "r2")
    a.br_if("r4", "next_assoc_y")
    # lhs = T[xy, z] = inp[6 + xy*n + z]
    a.add_carry("r11", "r12", "r7", "r10", "r15")
    a.movi("r13", 6)
    a.add_carry("r11", "r12", "r11", "r13", "r15")
    a.load_in("r11", "r11")  # lhs
    # yz = T[y, z] = inp[6 + y*n + z]
    a.add_carry("r12", "r14", "r8", "r10", "r15")
    a.add_carry("r12", "r14", "r12", "r13", "r15")
    a.load_in("r12", "r12")  # yz
    # rhs = T[x, yz] = inp[6 + x*n + yz]
    a.add_carry("r12", "r14", "r9", "r12", "r15")
    a.add_carry("r12", "r14", "r12", "r13", "r15")
    a.load_in("r12", "r12")  # rhs
    a.eq("r11", "r11", "r12")
    a.movi("r12", 1)
    a.bit_xor("r11", "r11", "r12")
    a.br_if("r11", "reject")
    a.add_carry("r10", "r14", "r10", "r12", "r15")
    a.br_if("r12", "assoc_z")

    a.label("next_assoc_y")
    emit_load_mem_const(a, "r3", M_Y, "r14")
    a.movi("r4", 1)
    a.add_carry("r3", "r5", "r3", "r4", "r15")
    emit_store_mem_const(a, M_Y, "r3", "r14")
    a.br_if("r4", "assoc_y")

    a.label("next_assoc_x")
    emit_load_mem_const(a, "r1", M_X, "r14")
    a.movi("r4", 1)
    a.add_carry("r1", "r5", "r1", "r4", "r15")
    emit_store_mem_const(a, M_X, "r1", "r14")
    a.br_if("r4", "assoc_x")

    # Identity 0 check for theory_id in {1, 3}
    a.label("after_assoc")
    emit_load_mem_const(a, "r2", M_TID, "r14")
    a.eq("r3", "r2", "r15")
    a.br_if("r3", "check_noncomm_wit")  # theory 0 skips identity

    emit_load_mem_const(a, "r1", M_N, "r14")
    a.movi("r8", 0)
    a.label("id_loop")
    a.eq("r3", "r8", "r1")
    a.br_if("r3", "after_id")
    # T[0, x] == x
    a.movi("r4", 6)
    a.add_carry("r5", "r6", "r4", "r8", "r15")
    a.load_in("r5", "r5")
    a.eq("r5", "r5", "r8")
    a.movi("r6", 1)
    a.bit_xor("r5", "r5", "r6")
    a.br_if("r5", "reject")
    # T[x, 0] == x
    a.mul_wide("r5", "r6", "r8", "r1")
    a.add_carry("r5", "r6", "r5", "r4", "r15")
    a.load_in("r5", "r5")
    a.eq("r5", "r5", "r8")
    a.movi("r6", 1)
    a.bit_xor("r5", "r5", "r6")
    a.br_if("r5", "reject")
    a.add_carry("r8", "r7", "r8", "r6", "r15")
    a.br_if("r6", "id_loop")

    a.label("after_id")
    # If theory_id == 3 (group), also verify Latin square rows & columns!
    emit_load_mem_const(a, "r2", M_TID, "r14")
    a.movi("r3", 3)
    a.eq("r4", "r2", "r3")
    a.movi("r5", 1)
    a.bit_xor("r4", "r4", "r5")
    a.br_if("r4", "check_noncomm_wit")

    # Latin check for group (reuse row/col bitmask loop, jump to check_noncomm_wit)
    emit_load_mem_const(a, "r1", M_N, "r14")
    emit_load_mem_const(a, "r13", M_FULL, "r14")
    a.movi("r8", 0)  # x
    a.label("glat_x")
    a.eq("r3", "r8", "r1")
    a.br_if("r3", "check_noncomm_wit")
    a.movi("r6", 0)  # rm
    a.movi("r7", 0)  # cm
    a.movi("r9", 0)  # y
    a.mul_wide("r10", "r11", "r8", "r1")  # x*n
    a.label("glat_y")
    a.eq("r3", "r9", "r1")
    a.br_if("r3", "glat_chk")
    a.movi("r4", 6)
    a.add_carry("r5", "r11", "r10", "r9", "r15")
    a.add_carry("r5", "r11", "r5", "r4", "r15")
    a.load_in("r5", "r5")  # T[x, y]
    a.movi("r11", 1)
    a.shl("r5", "r11", "r5")
    a.bit_or("r6", "r6", "r5")
    a.mul_wide("r5", "r12", "r9", "r1")  # y*n
    a.add_carry("r5", "r12", "r5", "r8", "r15")
    a.add_carry("r5", "r12", "r5", "r4", "r15")
    a.load_in("r5", "r5")  # T[y, x]
    a.shl("r5", "r11", "r5")
    a.bit_or("r7", "r7", "r5")
    a.add_carry("r9", "r12", "r9", "r11", "r15")
    a.br_if("r11", "glat_y")
    a.label("glat_chk")
    a.eq("r3", "r6", "r13")
    a.movi("r4", 1)
    a.bit_xor("r3", "r3", "r4")
    a.br_if("r3", "reject")
    a.eq("r3", "r7", "r13")
    a.bit_xor("r3", "r3", "r4")
    a.br_if("r3", "reject")
    a.add_carry("r8", "r5", "r8", "r4", "r15")
    a.br_if("r4", "glat_x")

    # Check non-commutativity witness: T[wit_a, wit_b] != T[wit_b, wit_a]
    a.label("check_noncomm_wit")
    emit_load_mem_const(a, "r1", M_N, "r14")
    a.movi("r14", 3)
    a.load_in("r2", "r14")  # wit_a
    a.movi("r14", 4)
    a.load_in("r3", "r14")  # wit_b
    a.movi("r4", 6)
    a.mul_wide("r5", "r6", "r2", "r1")
    a.add_carry("r5", "r6", "r5", "r3", "r15")
    a.add_carry("r5", "r6", "r5", "r4", "r15")
    a.load_in("r7", "r5")  # T[a, b]
    a.mul_wide("r5", "r6", "r3", "r1")
    a.add_carry("r5", "r6", "r5", "r2", "r15")
    a.add_carry("r5", "r6", "r5", "r4", "r15")
    a.load_in("r8", "r5")  # T[b, a]
    a.eq("r9", "r7", "r8")
    a.br_if("r9", "reject")
    a.movi("r1", 1)
    a.br_if("r1", "accept")

    # --- Theory 2: Commutative Latin Square + Non-Associativity Witness (a, b, c) ---
    a.label("check_quasigroup")
    emit_load_mem_const(a, "r1", M_N, "r14")
    emit_load_mem_const(a, "r13", M_FULL, "r14")
    a.movi("r8", 0)  # x
    a.label("qlat_x")
    a.eq("r3", "r8", "r1")
    a.br_if("r3", "check_nonassoc_wit")
    a.movi("r6", 0)  # rm
    a.movi("r9", 0)  # y
    a.mul_wide("r10", "r11", "r8", "r1")  # x*n
    a.label("qlat_y")
    a.eq("r3", "r9", "r1")
    a.br_if("r3", "qlat_chk")
    a.movi("r4", 6)
    a.add_carry("r5", "r11", "r10", "r9", "r15")
    a.add_carry("r5", "r11", "r5", "r4", "r15")
    a.load_in("r5", "r5")  # T[x, y]
    a.mul_wide("r7", "r12", "r9", "r1")  # y*n
    a.add_carry("r7", "r12", "r7", "r8", "r15")
    a.add_carry("r7", "r12", "r7", "r4", "r15")
    a.load_in("r7", "r7")  # T[y, x]
    # Symmetry T[x, y] == T[y, x] (guarantees col_mask == row_mask too!)
    a.eq("r11", "r5", "r7")
    a.movi("r12", 1)
    a.bit_xor("r11", "r11", "r12")
    a.br_if("r11", "reject")
    a.shl("r5", "r12", "r5")
    a.bit_or("r6", "r6", "r5")
    a.add_carry("r9", "r11", "r9", "r12", "r15")
    a.br_if("r12", "qlat_y")
    a.label("qlat_chk")
    a.eq("r3", "r6", "r13")
    a.movi("r4", 1)
    a.bit_xor("r3", "r3", "r4")
    a.br_if("r3", "reject")
    a.add_carry("r8", "r5", "r8", "r4", "r15")
    a.br_if("r4", "qlat_x")

    # Non-associativity witness: T[T[a, b], c] != T[a, T[b, c]]
    a.label("check_nonassoc_wit")
    emit_load_mem_const(a, "r1", M_N, "r14")
    a.movi("r14", 3)
    a.load_in("r2", "r14")  # a
    a.movi("r14", 4)
    a.load_in("r3", "r14")  # b
    a.movi("r14", 5)
    a.load_in("r4", "r14")  # c
    a.movi("r5", 6)
    # ab = T[a, b]
    a.mul_wide("r6", "r7", "r2", "r1")
    a.add_carry("r6", "r7", "r6", "r3", "r15")
    a.add_carry("r6", "r7", "r6", "r5", "r15")
    a.load_in("r8", "r6")
    # lhs = T[ab, c]
    a.mul_wide("r6", "r7", "r8", "r1")
    a.add_carry("r6", "r7", "r6", "r4", "r15")
    a.add_carry("r6", "r7", "r6", "r5", "r15")
    a.load_in("r9", "r6")
    # bc = T[b, c]
    a.mul_wide("r6", "r7", "r3", "r1")
    a.add_carry("r6", "r7", "r6", "r4", "r15")
    a.add_carry("r6", "r7", "r6", "r5", "r15")
    a.load_in("r10", "r6")
    # rhs = T[a, bc]
    a.mul_wide("r6", "r7", "r2", "r1")
    a.add_carry("r6", "r7", "r6", "r10", "r15")
    a.add_carry("r6", "r7", "r6", "r5", "r15")
    a.load_in("r11", "r6")
    a.eq("r6", "r9", "r11")
    a.br_if("r6", "reject")

    a.label("accept")
    a.movi("r0", 1)
    a.halt()

    a.label("reject")
    a.movi("r0", 0)
    a.halt()
    return a.assemble()


def build_fmod_ring2_slabs(
    out_dir: Path,
    s3_model: Dict[str, Any],
    n20_model: Dict[str, Any],
) -> List[Dict[str, Any]]:
    """Build Ring-2 opposite-CCX verified `.slab` slabs for Tier-1 S_3, Tier-2 n=20, and anti-vacuity."""
    out_dir.mkdir(parents=True, exist_ok=True)
    prog = assemble_fmod_checker()
    slabs: List[Dict[str, Any]] = []

    # 1. Positive Tier-1 GPU S_3 non-Abelian group (n = 6)
    inp_s3 = encode_fmod_slice(
        6, THEORY_NON_ABELIAN_GROUP, s3_model["wit_a"], s3_model["wit_b"], s3_model["wit_c"], s3_model["table"]
    )
    slabs.append(
        build_and_verify_silvm_slab(
            out_dir.joinpath("pos_fmod_tier1_s3.slab"),
            prog,
            inp_s3,
            FMOD_MEM_WORDS,
            200_000,
            expect_accept=True,
            thm_name="pos_fmod_tier1_s3",
        )
    )

    # 2. Positive Tier-2 WalkSAT non-associative commutative quasigroup (n = 20)
    inp_n20 = encode_fmod_slice(
        20, THEORY_NON_ASSOC_COMM_QUASIGROUP, n20_model["wit_a"], n20_model["wit_b"], n20_model["wit_c"], n20_model["table"]
    )
    slabs.append(
        build_and_verify_silvm_slab(
            out_dir.joinpath("pos_fmod_tier2_n20.slab"),
            prog,
            inp_n20,
            FMOD_MEM_WORDS,
            200_000,
            expect_accept=True,
            thm_name="pos_fmod_tier2_n20",
        )
    )

    # 3. Anti-Vacuity: Corrupt 1 cell of S_3 breaking associativity -> syntactic Pi (_ : Spec), Empty!
    bad_tbl = [list(row) for row in s3_model["table"]]
    bad_tbl[1][2] = (bad_tbl[1][2] + 1) % 6
    inp_bad = encode_fmod_slice(
        6, THEORY_NON_ABELIAN_GROUP, s3_model["wit_a"], s3_model["wit_b"], s3_model["wit_c"], bad_tbl
    )
    slabs.append(
        build_and_verify_silvm_slab(
            out_dir.joinpath("anti_vac_fmod_bad_assoc.slab"),
            prog,
            inp_bad,
            FMOD_MEM_WORDS,
            200_000,
            expect_accept=False,
            thm_name="anti_vac_fmod_bad_assoc",
        )
    )
    return slabs


if __name__ == "__main__":
    t0 = time.perf_counter_ns()
    t1 = run_tier1_gpu_mace4_suite(board_path=None)
    t2 = run_tier2_walksat_suite()
    t3 = run_tier3_unsat_suite()
    with tempfile.TemporaryDirectory(prefix="fmod_self_") as td:
        slabs = build_fmod_ring2_slabs(Path(td), t1["s3_witness"], t2["n20_witness"])
    ms = (time.perf_counter_ns() - t0) // 1_000_000
    print(
        f"[finite_model_3tier] PASS: T1_orders={len(t1['orders_verified'])} "
        f"(gpu_replay={t1['gpu_cpu_replay_exact']}, chunk={t1['chunk_invariance_exact']}), "
        f"T2_orders={t2['orders_verified']}, "
        f"T3_unsat={[c['status_tag'] for c in t3]}, "
        f"ring2_slabs={len(slabs)}, ms={ms}"
    )
