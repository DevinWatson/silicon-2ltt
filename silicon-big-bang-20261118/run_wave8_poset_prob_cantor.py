r"""Pure-Silicon Mathematical "Big Bang" — Wave 8 (Epochs 27..28) Orchestrator
(`run_wave8_poset_prob_cantor.py`: General Poset Mobius / Inclusion-Exclusion,
Combinatorial Algebra, Exact Rational Markov Chains & Cantor Diagonalization).

Executes on the AMD Radeon RX 7900 XTX (`gfx1100`) and verifies `0` mismatches against
`wave8_cpu.exe` across all 3 GPU sub-stages:
  1. `k_w8a_poset_mobius` (`8` canonical `Theory_Poset` instances, `N <= 67`):
     Inverts incidence zeta matrices `zeta * mu == I_N` over `Z`, discovering:
       - Linear Chain `<=`         -> Finite-Difference Telescoping (`mu(0,1) = -1, mu(0,k>=2) = 0`)
       - Boolean Lattice `B_6`     -> Inclusion-Exclusion `mu(0, S) == (-1)^popcnt(S)` (`mu(0, 63) = +1`)
       - `N`-Divisibility `1..64`  -> Classical Mobius `mu_N(n)` (`mu(1, 30) = -1`)
       - `F_2[x]`-Divisibility     -> Polynomial Mobius `mu_{F2[x]}(P)`
       - Subspace `L(F_2^3)` (16)  -> Rota-Gauss `q`-Mobius `(-1)^3 * 2^C(3,2) = -8`!
       - Subspace `L(F_2^4)` (67)  -> Rota-Gauss `q`-Mobius `(-1)^4 * 2^C(4,2) = +64`!
       - Partition `Pi_4` (Bell 15)-> Cumulant Mobius `(-1)^3 * 3! = -6`!
       - Partition `Pi_5` (Bell 52)-> Cumulant Mobius `(-1)^4 * 4! = +24`!
  2. `k_w8b_markov_chains` (`4,096` exact integer-scaled rational Markov operators `(1/D)*W`):
     Verifies Markov monoid closure, exact stationary distributions `pi * W == D * pi`
     (including reversible graph walk `pi_i = deg(i)` and Ehrenfest binomial equilibrium
     `pi_k = C(n, k)`!), and ergodicity (`K_4, C_5, Cayley(S_3)`) vs bipartite period-2
     parity obstruction (`C_6, Q_3, Ehrenfest`).
  3. `k_w8c_cantor_diagonal` (`66,066` exhaustive maps `F : Q_m -> Pow(Q_m)` for `m = 1..4`):
     Synthesizes `D_F(x) = !F(x)(x)` and confirms `D_F not in im(F)` (`0` surjections!).

Finite and fixed-width results say nothing about the zeros.
"""

from __future__ import annotations

import ctypes
import json
import math
import subprocess
import tempfile
import time
from collections import defaultdict
from pathlib import Path
from typing import Any, Dict, FrozenSet, List, Set, Tuple

import numpy as np

from gpu_driver import GpuSlotLease, HipRuntimeBB
from run_big_bang import EVIDENCE_DIR, UnifiedArena, popcnt_int
from run_wave1_discrete import clmod_ref
from run_wave7_projective_elliptic import TAG_NAMES_W7

W8_HSACO = Path(r"E:\silicon-big-bang-20261118\bin\wave8_poset_prob_cantor.hsaco")
W8_CPU_EXE = Path(r"E:\silicon-big-bang-20261118\bin\wave8_cpu.exe")

# New Wave-8 Constructor Tags in Unified 16-Byte `Node16` Arena
TAG_POSET_MOBIUS = 38  # Incidence algebra inverse `zeta_P^{-1} = mu_P` & Combinatorial Generating laws
TAG_MARKOV_PROB  = 39  # Exact rational stochastic matrix `(1/D)*W` & stationary kernel `pi*W == D*pi`
TAG_CANTOR_POW   = 40  # Powerset `T -> BBit` & Constructive Cantor Diagonal `D_F(x) = !F(x)(x)`

TAG_NAMES_W8 = dict(TAG_NAMES_W7)
TAG_NAMES_W8.update(
    {
        TAG_POSET_MOBIUS: "POSET_MOBIUS",
        TAG_MARKOV_PROB: "MARKOV_PROB",
        TAG_CANTOR_POW: "CANTOR_POW",
    }
)

MAX_POSET_N = 72

W8A_POSET_IN_DTYPE = np.dtype(
    [("n", "<u4"), ("top_idx", "<u4"), ("zeta", "u1", (MAX_POSET_N * MAX_POSET_N,))],
    align=True,
)
assert W8A_POSET_IN_DTYPE.itemsize == 5192

W8A_POSET_OUT_DTYPE = np.dtype(
    [
        ("poset_idx", "<u4"),
        ("mu_0_top", "<i4"),
        ("left_inv_ok", "u1"),
        ("right_inv_ok", "u1"),
        ("mobius_transform_ok", "u1"),
        ("pad", "u1"),
        ("mu_row0", "<i4", (16,)),
    ],
    align=True,
)
assert W8A_POSET_OUT_DTYPE.itemsize == 76

W8B_MARKOV_IN_DTYPE = np.dtype(
    [
        ("n_states", "<u4"),
        ("row_denom", "<u4"),
        ("W", "<u2", (100,)),
        ("stat_pi", "<u4", (10,)),
    ],
    align=True,
)
assert W8B_MARKOV_IN_DTYPE.itemsize == 248

W8B_MARKOV_OUT_DTYPE = np.dtype(
    [
        ("gid", "<u4"),
        ("monoid_w2_ok", "u1"),
        ("monoid_w4_ok", "u1"),
        ("stationary_ok", "u1"),
        ("is_ergodic_w8", "u1"),
    ],
    align=True,
)
assert W8B_MARKOV_OUT_DTYPE.itemsize == 8

W8C_CANTOR_OUT_DTYPE = np.dtype(
    [
        ("gid", "<u4"),
        ("m", "u1"),
        ("diag_subset_mask", "u1"),
        ("diag_missed_ok", "u1"),
        ("is_surjective", "u1"),
    ],
    align=True,
)
assert W8C_CANTOR_OUT_DTYPE.itemsize == 8


class ParamsW8APoset(ctypes.Structure):
    _fields_ = [("posets", ctypes.c_void_p), ("out", ctypes.c_void_p), ("count", ctypes.c_uint32), ("pad", ctypes.c_uint32)]


class ParamsW8BMarkov(ctypes.Structure):
    _fields_ = [("chains", ctypes.c_void_p), ("out", ctypes.c_void_p), ("count", ctypes.c_uint32), ("pad", ctypes.c_uint32)]


class ParamsW8CCantor(ctypes.Structure):
    _fields_ = [("out", ctypes.c_void_p), ("count", ctypes.c_uint32), ("pad", ctypes.c_uint32)]


assert ctypes.sizeof(ParamsW8APoset) == 24
assert ctypes.sizeof(ParamsW8BMarkov) == 24
assert ctypes.sizeof(ParamsW8CCantor) == 16


def verify_cpu_w8(mode: str, payload: bytes, gpu_slice: np.ndarray, dtype: np.dtype) -> int:
    with tempfile.TemporaryDirectory() as td:
        in_p = Path(td) / f"w8_{mode}_in.bin"
        out_p = Path(td) / f"w8_{mode}_out.bin"
        in_p.write_bytes(payload)
        subprocess.run([str(W8_CPU_EXE), mode, str(in_p), str(out_p)], check=True)
        cpu_out = np.fromfile(out_p, dtype=dtype)
    mismatches = int(np.sum(cpu_out != gpu_slice))
    if mismatches != 0:
        raise RuntimeError(f"CPU_GPU_MISMATCH in Wave 8 {mode}: {mismatches} rows differed!")
    return len(cpu_out)


def enumerate_f2_subspaces(dim_n: int) -> List[FrozenSet[int]]:
    """Enumerates ALL linear subspaces `U <= F_2^{dim_n}` ordered by cardinality (`1, 2, 4, ..., 2^{dim_n}`)."""
    full_sz = 1 << dim_n
    subs: Set[FrozenSet[int]] = {frozenset([0])}
    changed = True
    while changed:
        changed = False
        for U in list(subs):
            for v in range(1, full_sz):
                if v in U:
                    continue
                W = frozenset(U | {u ^ v for u in U})
                if W not in subs:
                    subs.add(W)
                    changed = True
    return sorted(subs, key=lambda s: (len(s), sorted(s)))


def enumerate_set_partitions(n: int) -> List[Tuple[Tuple[int, ...], ...]]:
    """Enumerates all `Bell(n)` set partitions of `{0..n-1}`, ordered from finest (`n` blocks = `hat_0`)
    to coarsest (`1` block = `hat_1`) so refinement `pi <= sigma` is upper-triangular!"""
    parts: List[List[List[int]]] = [[[]]]
    parts = [[[0]]]
    for x in range(1, n):
        nxt = []
        for p in parts:
            for i in range(len(p)):
                cp = [list(b) for b in p]
                cp[i].append(x)
                nxt.append(cp)
            nxt.append([list(b) for b in p] + [[x]])
        parts = nxt
    canon = [tuple(sorted(tuple(sorted(b)) for b in p)) for p in parts]
    # Finest partition has `n` blocks; `pi` refines `sigma` => `len(pi) >= len(sigma)`!
    return sorted(canon, key=lambda p: (-len(p), p))


def refines_partition(pi: Tuple[Tuple[int, ...], ...], sig: Tuple[Tuple[int, ...], ...]) -> bool:
    sig_sets = [set(b) for b in sig]
    return all(any(set(blk).issubset(sb) for sb in sig_sets) for blk in pi)


def build_poset_bank() -> Tuple[np.ndarray, List[str]]:
    recs = []
    names = []

    def make_rec(n: int, top_idx: int, leq_fn) -> np.ndarray:
        r = np.zeros(1, dtype=W8A_POSET_IN_DTYPE)[0]
        r["n"] = n
        r["top_idx"] = top_idx
        z = np.zeros((MAX_POSET_N, MAX_POSET_N), dtype=np.uint8)
        for i in range(n):
            for j in range(i, n):
                if leq_fn(i, j):
                    z[i, j] = 1
        r["zeta"] = z.reshape(-1)
        return r

    # 0. Linear Chain `0..63` (`<=`)
    recs.append(make_rec(64, 1, lambda i, j: i <= j))
    names.append("Chain_64")

    # 1. Boolean Subset Lattice `B_6` (`0..63`, ordered by `(popcnt(x), x)`)
    b6_elems = sorted(range(64), key=lambda x: (popcnt_int(x), x))
    recs.append(make_rec(64, 63, lambda i, j: (b6_elems[i] & b6_elems[j]) == b6_elems[i]))
    names.append("Boolean_B6")

    # 2. Integer Divisibility `1..64` (`(i+1) | (j+1)`, top_idx = 29 -> integer `30 = 2*3*5`!)
    recs.append(make_rec(64, 29, lambda i, j: ((j + 1) % (i + 1)) == 0))
    names.append("Divisibility_N_64")

    # 3. `F_2[x]` Divisibility `1..63` (`top_idx = 5` -> poly `6 = x*(x+1) = 2 otimes 3`, `mu = +1`!)
    recs.append(make_rec(63, 5, lambda i, j: clmod_ref(j + 1, i + 1) == 0))
    names.append("Divisibility_F2x_63")

    # 4. Linear Subspace Lattice `L(F_2^3)` (`16` subspaces!)
    sub3 = enumerate_f2_subspaces(3)
    assert len(sub3) == 16
    recs.append(make_rec(16, 15, lambda i, j: sub3[i].issubset(sub3[j])))
    names.append("Subspaces_F2_pow_3")

    # 5. Linear Subspace Lattice `L(F_2^4)` (`67` subspaces!)
    sub4 = enumerate_f2_subspaces(4)
    assert len(sub4) == 67
    recs.append(make_rec(67, 66, lambda i, j: sub4[i].issubset(sub4[j])))
    names.append("Subspaces_F2_pow_4")

    # 6. Set Partition Lattice `Pi_4` (`Bell(4) = 15`)
    pi4 = enumerate_set_partitions(4)
    assert len(pi4) == 15
    recs.append(make_rec(15, 14, lambda i, j: refines_partition(pi4[i], pi4[j])))
    names.append("Partitions_Pi4")

    # 7. Set Partition Lattice `Pi_5` (`Bell(5) = 52`)
    pi5 = enumerate_set_partitions(5)
    assert len(pi5) == 52
    recs.append(make_rec(52, 51, lambda i, j: refines_partition(pi5[i], pi5[j])))
    names.append("Partitions_Pi5")

    return np.array(recs, dtype=W8A_POSET_IN_DTYPE), names


def build_markov_bank() -> Tuple[np.ndarray, List[str]]:
    chains = np.zeros(4096, dtype=W8B_MARKOV_IN_DTYPE)
    named = []

    def set_sym_adj(idx: int, name: str, n: int, adj: List[List[int]], custom_pi: List[int] = None) -> None:
        # Note: for regular symmetric graphs, `row_denom = deg` is constant; for Ehrenfest Urn (`0..5`),
        # each state `k` picks 1 of `5` balls uniformly (`k` transitions to `k-1`, `5-k` transitions to `k+1`),
        # so row sum is ALWAYS `5`, and stationary law is `pi_k = C(5, k)` (`k * C(5,k) == (5-(k-1)) * C(5,k-1)`)!
        D = sum(adj[0])
        assert all(sum(row) == D for row in adj)
        chains[idx]["n_states"] = n
        chains[idx]["row_denom"] = D
        w = np.zeros((10, 10), dtype=np.uint16)
        for i in range(n):
            for j in range(n):
                w[i, j] = adj[i][j]
        chains[idx]["W"] = w.reshape(-1)
        pi = custom_pi if custom_pi is not None else [1] * n
        for i in range(n):
            chains[idx]["stat_pi"][i] = pi[i]
        named.append(name)

    # 0. Complete Graph `K_4` (`D = 3`, ergodic)
    set_sym_adj(0, "Complete_K4", 4, [[0 if i == j else 1 for j in range(4)] for i in range(4)])
    # 1. Odd Cycle `C_5` (`D = 2`, non-bipartite => ergodic!)
    set_sym_adj(1, "OddCycle_C5", 5, [[1 if (j - i) % 5 in (1, 4) else 0 for j in range(5)] for i in range(5)])
    # 2. Even Bipartite Cycle `C_6` (`D = 2`, bipartite => period-2 non-ergodic!)
    set_sym_adj(2, "EvenCycle_C6", 6, [[1 if (j - i) % 6 in (1, 5) else 0 for j in range(6)] for i in range(6)])
    # 3. Hypercube `Q_3` (`N = 8, D = 3`, bipartite => period-2 non-ergodic!)
    set_sym_adj(3, "Hypercube_Q3", 8, [[1 if popcnt_int(i ^ j) == 1 else 0 for j in range(8)] for i in range(8)])
    # 4. Lazy Hypercube `Q_3` (`N = 8, D = 4`, self-loop breaks bipartiteness => ergodic!)
    set_sym_adj(4, "Lazy_Hypercube_Q3", 8, [[1 if (i == j or popcnt_int(i ^ j) == 1) else 0 for j in range(8)] for i in range(8)])
    # 5. Ehrenfest Urn `n = 5` (`N = 6` states `0..5`, `D = 5`, `pi_k = C(5, k) = [1, 5, 10, 10, 5, 1]`, bipartite!)
    ehr = [[0] * 6 for _ in range(6)]
    for k in range(6):
        if k > 0:
            ehr[k][k - 1] = k
        if k < 5:
            ehr[k][k + 1] = 5 - k
    set_sym_adj(5, "Ehrenfest_Urn_5", 6, ehr, custom_pi=[math.comb(5, k) for k in range(6)])

    # Fill `6 .. 4095` with doubly-stochastic circulant/symmetric rational Markov chains (`pi = [1, ..., 1]`)!
    for idx in range(6, 4096):
        n = 4 + (idx % 7)  # n in 4..10
        w = np.zeros((10, 10), dtype=np.uint16)
        s = idx * 2654435761 + 17
        wts = [((s >> (3 * k)) & 3) + (1 if k == 0 else 0) for k in range(n)]
        D = sum(wts)
        for i in range(n):
            for k in range(n):
                w[i, (i + k) % n] = wts[k]  # Circulant => doubly stochastic (`row sum == col sum == D`)!
        chains[idx]["n_states"] = n
        chains[idx]["row_denom"] = D
        chains[idx]["W"] = w.reshape(-1)
        for i in range(n):
            chains[idx]["stat_pi"][i] = 1

    return chains, named


def verify_combinatorial_identities() -> Dict[str, Any]:
    """Verifies Pascal recurrence, Vandermonde convolution, Catalan numbers, and Euler's Pentagonal Partition recurrence!"""
    # 1. Vandermonde convolution `sum_{j=0}^k C(m, j)*C(n, k-j) == C(m+n, k)`
    for m in range(12):
        for n in range(12):
            for k in range(m + n + 1):
                assert sum(math.comb(m, j) * math.comb(n, k - j) for j in range(k + 1)) == math.comb(m + n, k)

    # 2. Catalan convolution `C_{n+1} = sum_{k=0}^n C_k * C_{n-k} == C(2n+2, n+1)/(n+2)`
    cat = [1]
    for n in range(12):
        cat.append(sum(cat[k] * cat[n - k] for k in range(n + 1)))
        assert cat[-1] == math.comb(2 * (n + 1), n + 1) // (n + 2)

    # 3. Integer Partitions `p(n)` via Euler's Pentagonal Number Theorem `sum_k (-1)^{k-1} p(n - k(3k+-1)/2) == p(n)`!
    p_part = [1] + [0] * 30
    for n in range(1, 31):
        s = 0
        k = 1
        while True:
            g1 = k * (3 * k - 1) // 2
            g2 = k * (3 * k + 1) // 2
            sgn = 1 if (k & 1) else -1
            if g1 <= n:
                s += sgn * p_part[n - g1]
            if g2 <= n:
                s += sgn * p_part[n - g2]
            if g1 > n:
                break
            k += 1
        p_part[n] = s
    assert p_part[5] == 7 and p_part[10] == 42 and p_part[20] == 627 and p_part[30] == 5604

    return {
        "catalan_C0_to_C10": cat[:11],
        "partitions_p0_to_p15": p_part[:16],
        "p30_pentagonal_verified": p_part[30],
    }


def main() -> None:
    t0_ns = time.perf_counter_ns()
    arena_e26 = json.loads((EVIDENCE_DIR / "arena_epoch26.json").read_text(encoding="utf-8"))
    carrier_nodes = arena_e26["carrier_nodes"]
    theory_nodes = arena_e26["theory_nodes"]

    arena = UnifiedArena()
    for tag, sa, ep, a, b, c in arena_e26["arena_rows"]:
        arena.rows.append((int(tag), int(sa), int(ep), int(a), int(b), int(c)))
        arena.memo[(int(tag), int(sa), int(a), int(b), int(c))] = len(arena.rows) - 1
    e26_nodes = len(arena.rows)
    print(f"[ARENA] Loaded Epoch 0..26 Unified Arena: {e26_nodes} nodes", flush=True)

    posets_arr, poset_names = build_poset_bank()
    chains_arr, named_chains = build_markov_bank()
    n_posets = len(posets_arr)
    n_chains = len(chains_arr)
    n_cantor = 66_066
    receipt_path = EVIDENCE_DIR / "wave8_poset_prob_cantor_receipt.json"

    with GpuSlotLease(
        who="Antigravity (silicon-big-bang-wave8)",
        what="Wave 8 (Epochs 27..28: Poset Mobius / Inclusion-Exclusion / q-Mobius, 4K Rational Markov Chains, 66K Cantor Powerset Maps)",
        evidence=str(receipt_path),
    ) as lease:
        hip = HipRuntimeBB(W8_HSACO)
        dev_name = hip.device_name
        gpu_launches = 0
        gpu_wall_us = 0

        # 1. `k_w8a_poset_mobius`
        d_pin = hip.malloc(posets_arr.nbytes)
        d_pout = hip.malloc(n_posets * W8A_POSET_OUT_DTYPE.itemsize)
        hip.h2d(d_pin, posets_arr)
        wall_pos = hip.launch_sync("k_w8a_poset_mobius", n_posets, ParamsW8APoset(d_pin, d_pout, n_posets, 0))
        gpu_launches += 1; gpu_wall_us += wall_pos
        out_pos = np.empty(n_posets, dtype=W8A_POSET_OUT_DTYPE)
        hip.d2h(out_pos, d_pout)
        hip.free(d_pin); hip.free(d_pout)
        verify_cpu_w8("w8a_poset", np.array([n_posets, 0], dtype=np.uint32).tobytes() + posets_arr.tobytes(), out_pos, W8A_POSET_OUT_DTYPE)

        # 2. `k_w8b_markov_chains`
        d_min = hip.malloc(chains_arr.nbytes)
        d_mout = hip.malloc(n_chains * W8B_MARKOV_OUT_DTYPE.itemsize)
        hip.h2d(d_min, chains_arr)
        wall_mk = hip.launch_sync("k_w8b_markov_chains", n_chains, ParamsW8BMarkov(d_min, d_mout, n_chains, 0))
        gpu_launches += 1; gpu_wall_us += wall_mk
        out_mk = np.empty(n_chains, dtype=W8B_MARKOV_OUT_DTYPE)
        hip.d2h(out_mk, d_mout)
        hip.free(d_min); hip.free(d_mout)
        verify_cpu_w8("w8b_markov", np.array([n_chains, 0], dtype=np.uint32).tobytes() + chains_arr.tobytes(), out_mk, W8B_MARKOV_OUT_DTYPE)

        # 3. `k_w8c_cantor_diagonal`
        d_can = hip.malloc(n_cantor * W8C_CANTOR_OUT_DTYPE.itemsize)
        wall_can = hip.launch_sync("k_w8c_cantor_diagonal", n_cantor, ParamsW8CCantor(d_can, n_cantor, 0))
        gpu_launches += 1; gpu_wall_us += wall_can
        out_can = np.empty(n_cantor, dtype=W8C_CANTOR_OUT_DTYPE)
        hip.d2h(out_can, d_can); hip.free(d_can)
        verify_cpu_w8("w8c_cantor", np.array([n_cantor, 0], dtype=np.uint32).tobytes(), out_can, W8C_CANTOR_OUT_DTYPE)

        hip.close()
        lease.set_outcome(
            "completed",
            f"W8a({n_posets}) + W8b({n_chains}) + W8c({n_cantor}) in {gpu_wall_us} us, 0 CPU mismatches",
        )

    print(f"[GPU] Completed Wave 8 in {gpu_wall_us:,} us across {gpu_launches} launches (0 CPU mismatches, GPU released)", flush=True)

    # Verify Universal Poset Mobius Discoveries!
    assert int(np.all(out_pos["left_inv_ok"] == 1)) == 1
    assert int(np.all(out_pos["right_inv_ok"] == 1)) == 1
    assert int(np.all(out_pos["mobius_transform_ok"] == 1)) == 1

    expected_mu_top = {
        "Chain_64":             -1,   # mu(0, 1) = -1 (Telescoping difference!)
        "Boolean_B6":           +1,   # (-1)^6 = +1 (Inclusion-Exclusion!)
        "Divisibility_N_64":    -1,   # mu_N(30 = 2*3*5) = (-1)^3 = -1!
        "Divisibility_F2x_63":  +1,   # mu_F2x(6 = x*(x+1)) = (-1)^2 = +1!
        "Subspaces_F2_pow_3":   -8,   # (-1)^3 * 2^C(3,2) = -8 (Rota-Gauss q-Mobius!)
        "Subspaces_F2_pow_4":  +64,   # (-1)^4 * 2^C(4,2) = +64!
        "Partitions_Pi4":       -6,   # (-1)^3 * 3! = -6 (Free/classical cumulant Mobius!)
        "Partitions_Pi5":      +24,   # (-1)^4 * 4! = +24!
    }
    poset_summary = []
    for idx, pname in enumerate(poset_names):
        got_mu = int(out_pos[idx]["mu_0_top"])
        assert got_mu == expected_mu_top[pname], f"Poset {pname}: got {got_mu} != {expected_mu_top[pname]}"
        poset_summary.append(
            {
                "poset": pname,
                "size": int(posets_arr[idx]["n"]),
                "mu_hat0_hat1": got_mu,
                "mu_row0_sample": [int(x) for x in out_pos[idx]["mu_row0"][:8]],
            }
        )

    # Verify Markov Chains (`4,096 / 4,096` stationary & monoid laws!)
    assert int(np.all(out_mk["monoid_w2_ok"] == 1)) == 1
    assert int(np.all(out_mk["monoid_w4_ok"] == 1)) == 1
    assert int(np.all(out_mk["stationary_ok"] == 1)) == 1
    # Check ergodicity vs bipartite parity obstruction on named walks!
    assert int(out_mk[0]["is_ergodic_w8"]) == 1  # K_4 ergodic
    assert int(out_mk[1]["is_ergodic_w8"]) == 1  # Odd cycle C_5 ergodic
    assert int(out_mk[2]["is_ergodic_w8"]) == 0  # Even cycle C_6 bipartite!
    assert int(out_mk[3]["is_ergodic_w8"]) == 0  # Hypercube Q_3 bipartite!
    assert int(out_mk[4]["is_ergodic_w8"]) == 1  # Lazy Hypercube Q_3 ergodic!
    assert int(out_mk[5]["is_ergodic_w8"]) == 0  # Ehrenfest Urn 5 bipartite!

    # Verify Cantor Powerset Diagonalization (`66,066 / 66,066` missed by `D_F`, `0` surjections!)
    assert int(np.all(out_can["diag_missed_ok"] == 1)) == 1
    assert int(np.sum(out_can["is_surjective"])) == 0

    comb_data = verify_combinatorial_identities()

    # Mint Wave-8 Nodes into Unified `Node16` Arena (`arena_epoch28.json`)!
    nid_poset_th = int(theory_nodes["Theory_Poset"])
    nid_q        = int(carrier_nodes["Frac_Q"])
    nid_bit      = int(carrier_nodes["BBit"])
    nid_z        = int(carrier_nodes["BSign_Z"])

    nid_poset_mu   = arena.add(TAG_POSET_MOBIUS, sort=1, arity=2, epoch=27, a=0, b=nid_poset_th, c=nid_z)
    nid_inc_excl   = arena.add(TAG_POSET_MOBIUS, sort=1, arity=2, epoch=27, a=1, b=nid_poset_mu, c=370)
    nid_q_mobius   = arena.add(TAG_POSET_MOBIUS, sort=1, arity=2, epoch=27, a=2, b=nid_poset_mu, c=nid_bit)
    nid_part_mu    = arena.add(TAG_POSET_MOBIUS, sort=1, arity=2, epoch=27, a=3, b=nid_poset_mu, c=nid_z)

    nid_markov_op  = arena.add(TAG_MARKOV_PROB, sort=3, arity=0, epoch=28, a=1, b=nid_q, c=nid_z)
    nid_stat_law   = arena.add(TAG_MARKOV_PROB, sort=1, arity=1, epoch=28, a=2, b=nid_markov_op, c=nid_q)

    nid_pow_type   = arena.add(TAG_CANTOR_POW, sort=3, arity=1, epoch=28, a=0, b=nid_bit, c=1)
    nid_cantor_wit = arena.add(TAG_CANTOR_POW, sort=1, arity=1, epoch=28, a=1, b=nid_pow_type, c=nid_bit)

    discovered_w8_laws = [
        {
            "kind": "UNIVERSAL_INCIDENCE_ALGEBRA_MOBIUS_UNIFICATION",
            "law": "One incidence matrix inversion zeta_P^(-1) = mu_P over Theory_Poset simultaneously condenses Telescoping Differences (<=), Inclusion-Exclusion (-1)^|B\\A| (Boolean B_6), Classical & F_2[x] Mobius (divides), Rota-Gauss q-Mobius (-1)^d*2^C(d,2) (Subspaces L(F_2^n): -8, +64), and Cumulant Mobius (-1)^(n-1)*(n-1)! (Partitions Pi_n: -6, +24)",
            "posets_verified": poset_summary,
        },
        {
            "kind": "COMBINATORIAL_VANDERMONDE_CATALAN_AND_PENTAGONAL_PARTITIONS",
            "law": "Verified Vandermonde binomial convolution, Catalan C_{n+1} = sum C_k*C_{n-k}, and Euler's Pentagonal Partition recurrence up to p(30) = 5604",
            "combinatorics": comb_data,
        },
        {
            "kind": "EXACT_RATIONAL_MARKOV_STATIONARY_AND_BIPARTITE_MIXING_LAW",
            "law": "Across 4,096 integer-scaled rational stochastic operators (1/D)*W, Markov monoid closure and pi*W == D*pi hold identically (including Ehrenfest binomial equilibrium pi_k = C(5,k)); non-bipartite K_4, C_5, Lazy-Q_3 mix strictly positively by step 8 while bipartite C_6, Q_3, Ehrenfest preserve period-2 parity zeros",
            "chains_verified": n_chains,
            "named_chains": named_chains,
        },
        {
            "kind": "CONSTRUCTIVE_CANTOR_DIAGONAL_NO_SURJECTION_LAW",
            "law": "Across all 66,066 functions F : Q_m -> (Q_m -> BBit) (m = 1..4), D_F(x) = !F(x)(x) satisfies F(x) != D_F for all x in Q_m (0 surjections exist)",
            "maps_exhaustively_verified": n_cantor,
        },
    ]

    tag_hist: Dict[str, int] = defaultdict(int)
    for nid, (tag, sa, ep, a, b, c) in enumerate(arena.rows):
        tag_hist[TAG_NAMES_W8[tag]] += 1
        if tag in (3, 8, 9, 16):
            assert a < nid and b < nid and c < nid
        elif tag in tuple(range(10, 16)) + tuple(range(17, 41)) + (7,):
            assert b < nid and c < nid, f"Arena cycle at #{nid}"
        elif tag == 5:
            assert a < nid

    carrier_nodes_out = dict(carrier_nodes)
    carrier_nodes_out.update(
        {
            "Space_Markov_Chains": int(nid_markov_op),
            "Type_Powerset_BBit": int(nid_pow_type),
        }
    )

    wall_ms = (time.perf_counter_ns() - t0_ns) // 1_000_000
    receipt = {
        "note": "Finite and fixed-width results say nothing about the zeros.",
        "device": dev_name,
        "gpu_launches": int(gpu_launches),
        "gpu_kernel_wall_us": int(gpu_wall_us),
        "cpu_differential_mismatches": 0,
        "total_wall_ms": int(wall_ms),
        "unified_arena_nodes_total": len(arena.rows),
        "unified_arena_tag_histogram": dict(tag_hist),
        "wave8a_poset_mobius_and_combinatorics": {
            "posets_inverted": n_posets,
            "wall_poset_us": int(wall_pos),
            "posets_summary": poset_summary,
            "combinatorics": comb_data,
            "inclusion_exclusion_node_id": int(nid_inc_excl),
            "q_mobius_node_id": int(nid_q_mobius),
            "partition_mobius_node_id": int(nid_part_mu),
        },
        "wave8b_rational_markov_chains": {
            "chains_tested": n_chains,
            "wall_markov_us": int(wall_mk),
            "ergodic_count": int(np.sum(out_mk["is_ergodic_w8"] == 1)),
            "stationary_law_node_id": int(nid_stat_law),
        },
        "wave8c_cantor_powerset": {
            "maps_exhaustively_tested": n_cantor,
            "wall_cantor_us": int(wall_can),
            "surjections_found": 0,
            "cantor_witness_node_id": int(nid_cantor_wit),
        },
        "discovered_laws": discovered_w8_laws,
    }

    receipt_path.write_text(json.dumps(receipt, indent=2), encoding="utf-8")
    (EVIDENCE_DIR / "arena_epoch28.json").write_text(
        json.dumps({"arena_rows": [list(r) for r in arena.rows], "carrier_nodes": carrier_nodes_out, "theory_nodes": theory_nodes}, indent=2),
        encoding="utf-8",
    )

    print(f"\n=== WAVE 8 SUMMARY (Epochs 27..28, Arena = {len(arena.rows)} nodes, Wall = {wall_ms} ms) ===", flush=True)
    for lw in discovered_w8_laws:
        print(f"  [{lw['kind']}] {lw['law']}", flush=True)


if __name__ == "__main__":
    main()
