r"""Pure-Silicon Mathematical "Big Bang" — Wave 13 (Epochs 45..46) Orchestrator
(`run_wave13_grobner_tropical.py`: Multivariate Buchberger Grobner Bases,
Hilbert Weak Nullstellensatz Infeasibility Certificates, Bezout Staircase
Invariance, Tropical `(min, +)` Karp Cycle-Mean Duality & Newton Polygons).

Executes on the AMD Radeon RX 7900 XTX (`gfx1100`), verifies `0` mismatches against
`wave13_cpu.exe` across both GPU kernels (`512` multivariate polynomial ideals in
`F_p[x, y]` under `lex` & `grevlex`, plus `1,024` strongly-connected tropical
graphs & degree-6 tropical polynomials), extends `arena_epoch44.json` ->
`arena_epoch46.json`, and emits `evidence/wave13_grobner_tropical_receipt.json`.
"""

from __future__ import annotations

import ctypes
import json
import subprocess
import tempfile
import time
from collections import defaultdict
from pathlib import Path
from typing import Any, Dict, List, Tuple

import numpy as np

from gpu_driver import GpuSlotLease, HipRuntimeBB
from run_big_bang import EVIDENCE_DIR, UnifiedArena
from run_track1_unshackled_miner import TAG_NAMES_T1

W13_HSACO = Path(r"E:\silicon-big-bang-20261118\bin\wave13_grobner_tropical.hsaco")
W13_CPU_EXE = Path(r"E:\silicon-big-bang-20261118\bin\wave13_cpu.exe")

TAG_GROBNER_IDEAL = 56  # Multivariate Buchberger Grobner Basis, Nullstellensatz & Bezout Staircase
TAG_TROPICAL_SEMI = 57  # Tropical `(min, +)` Karp Cycle Mean & Kapranov Newton Polygon Bijection

TAG_NAMES_W13 = dict(TAG_NAMES_T1)
TAG_NAMES_W13.update(
    {
        TAG_GROBNER_IDEAL: "GROBNER_IDEAL",
        TAG_TROPICAL_SEMI: "TROPICAL_SEMI",
    }
)

POLY2D_DTYPE = np.dtype([("c", "<u4", (28,))], align=True)
assert POLY2D_DTYPE.itemsize == 112

W13A_IN_DTYPE = np.dtype(
    [
        ("p", "<u4"),
        ("n_gens", "<u4"),
        ("expected_kind", "<u4"),
        ("expected_dim", "<u4"),
        ("gens", POLY2D_DTYPE, (3,)),
    ],
    align=True,
)
assert W13A_IN_DTYPE.itemsize == 352

W13A_OUT_DTYPE = np.dtype(
    [
        ("lex_gb_size", "<u4"),
        ("grevlex_gb_size", "<u4"),
        ("lex_staircase_dim", "<u4"),
        ("grevlex_staircase_dim", "<u4"),
        ("unit_in_ideal_lex", "<u4"),
        ("unit_in_ideal_grevlex", "<u4"),
        ("fp_point_count", "<u4"),
        ("exact_match_ok", "<u4"),
    ],
    align=True,
)
assert W13A_OUT_DTYPE.itemsize == 32

W13B_IN_DTYPE = np.dtype(
    [
        ("adj", "<i4", (36,)),
        ("poly_c", "<i4", (7,)),
        ("pad", "<i4"),
    ],
    align=True,
)
assert W13B_IN_DTYPE.itemsize == 176

W13B_OUT_DTYPE = np.dtype(
    [
        ("karp_num", "<i4"),
        ("karp_den", "<i4"),
        ("semiring_laws_ok", "<u4"),
        ("karp_duality_ok", "<u4"),
        ("newton_hull_edges", "<u4"),
        ("trop_multiplicity_sum", "<u4"),
        ("kapranov_bijection_ok", "<u4"),
        ("pad", "<u4"),
    ],
    align=True,
)
assert W13B_OUT_DTYPE.itemsize == 32


class ParamsW13a(ctypes.Structure):
    _fields_ = [
        ("ideals", ctypes.c_void_p),
        ("out", ctypes.c_void_p),
        ("n_ideals", ctypes.c_uint32),
        ("pad", ctypes.c_uint32),
    ]


class ParamsW13b(ctypes.Structure):
    _fields_ = [
        ("items", ctypes.c_void_p),
        ("out", ctypes.c_void_p),
        ("n_items", ctypes.c_uint32),
        ("pad", ctypes.c_uint32),
    ]


def ab_idx(a: int, b: int) -> int:
    d = a + b
    assert 0 <= d <= 6
    return (d * (d + 1)) // 2 + a


def make_poly(terms: Dict[Tuple[int, int], int], p: int) -> np.ndarray:
    arr = np.zeros(28, dtype=np.uint32)
    for (a, b), cf in terms.items():
        arr[ab_idx(a, b)] = int(cf % p)
    return arr


def build_w13a_ideals_512() -> np.ndarray:
    """Builds 512 multivariate polynomial ideals over `F_p[x, y]` (`p in {5, 7, 11, 13}`):
      - 256 Hilbert Weak Nullstellensatz inconsistent ideals (`1 in I`, `dim = 0`)
      - 256 Complete-intersection Bezout ideals (`dim in {2, 4, 6}` invariant across `lex`/`grevlex`)."""
    ideals = np.zeros(512, dtype=W13A_IN_DTYPE)
    primes = (5, 7, 11, 13)

    # First 256: Inconsistent Nullstellensatz systems (`1 in I`)
    for idx in range(256):
        p = primes[idx & 3]
        fam = (idx >> 2) % 3
        ideals[idx]["p"] = p
        ideals[idx]["expected_kind"] = 0
        ideals[idx]["expected_dim"] = 0

        if fam == 0:
            # 3-generator elimination Nullstellensatz: `x*y - 1 = 0`, `x - c*y = 0`, `c*y^2 + 1 = 0` (`2 != 0` in F_p!)
            c = 1 + ((idx // 12) % (p - 1))
            b0 = (idx // 3) % p
            ideals[idx]["n_gens"] = 3
            ideals[idx]["gens"][0]["c"] = make_poly({(1, 1): 1, (0, 0): -1 + b0, (1, 0): b0}, p) if False else make_poly({(1, 1): 1, (0, 0): -1}, p)
            ideals[idx]["gens"][1]["c"] = make_poly({(1, 0): 1, (0, 1): -c}, p)
            ideals[idx]["gens"][2]["c"] = make_poly({(0, 2): c, (0, 0): 1}, p)
        elif fam == 1:
            # Twisted plane Nullstellensatz: `x^2 - y = 0`, `x*y - 1 = 0`, `y^2 - a*x = 0` (`a != 1 mod p`)
            a = 2 + ((idx // 12) % (p - 2))  # `a in 2..p-1`, so `a - 1 != 0 mod p`!
            ideals[idx]["n_gens"] = 3
            ideals[idx]["gens"][0]["c"] = make_poly({(2, 0): 1, (0, 1): -1}, p)
            ideals[idx]["gens"][1]["c"] = make_poly({(1, 1): 1, (0, 0): -1}, p)
            ideals[idx]["gens"][2]["c"] = make_poly({(0, 2): 1, (1, 0): -a}, p)
        else:
            # Shifted quadric contradiction: `x^2 + c*y^2 + d*x + e = 0` & `x^2 + c*y^2 + d*x + (e + delta) = 0`
            c = 1 + (idx % (p - 1))
            d = (idx // 5) % p
            e = (idx // 7) % p
            delta = 1 + ((idx // 11) % (p - 1))
            ideals[idx]["n_gens"] = 2
            ideals[idx]["gens"][0]["c"] = make_poly({(2, 0): 1, (0, 2): c, (1, 0): d, (0, 0): e}, p)
            ideals[idx]["gens"][1]["c"] = make_poly({(2, 0): 1, (0, 2): c, (1, 0): d, (0, 0): e + delta}, p)

    # Next 256: Consistent Bezout Complete Intersections (`dim == d1 * d2` in `{2, 4, 6}`)
    for k in range(256):
        idx = 256 + k
        p = primes[k & 3]
        sub = (k >> 2) % 3
        ideals[idx]["p"] = p
        ideals[idx]["n_gens"] = 2
        ideals[idx]["expected_kind"] = 1

        if sub == 0:
            # `(d1, d2) = (1, 2)` -> `dim = 2`: `F = x + a*y + b`, `G = y^2 + c*x + d*y + e` (`F_1 = x + a*y`, `G_2 = y^2`:
            # Wait: at `y = 0`, `F_1 = x = 0`, so zero points at infinity `[x : y : 0]`!)
            a = (k // 3) % p
            b = (k // 5) % p
            c = 1 + ((k // 7) % (p - 1))
            d = (k // 11) % p
            e = (k // 13) % p
            ideals[idx]["expected_dim"] = 2
            ideals[idx]["gens"][0]["c"] = make_poly({(1, 0): 1, (0, 1): a, (0, 0): b}, p)
            ideals[idx]["gens"][1]["c"] = make_poly({(0, 2): 1, (1, 0): c, (0, 1): d, (0, 0): e}, p)
        elif sub == 1:
            # `(d1, d2) = (2, 2)` -> `dim = 4`: `F = (x - r1)*(x - r2) + e1*y`, `G = (y - s1)*(y - s2) + e2*x`
            r1 = k % p
            r2 = (r1 + 1 + ((k // 4) % (p - 1))) % p
            s1 = (k // 3) % p
            s2 = (s1 + 1 + ((k // 7) % (p - 1))) % p
            e1 = (k // 11) % p
            e2 = 1 + ((k // 13) % (p - 1))
            ideals[idx]["expected_dim"] = 4
            ideals[idx]["gens"][0]["c"] = make_poly(
                {(2, 0): 1, (1, 0): -(r1 + r2), (0, 1): e1, (0, 0): r1 * r2}, p
            )
            ideals[idx]["gens"][1]["c"] = make_poly(
                {(0, 2): 1, (0, 1): -(s1 + s2), (1, 0): e2, (0, 0): s1 * s2}, p
            )
        else:
            # `(d1, d2) = (2, 3)` -> `dim = 6`:
            # `F = x^2 + a1*x + b1*y + a0`, `G = y^3 + c2*y^2 + c1*y + e1*x + c0` (`e1 != 0 mod p`!)
            # Under `grevlex`, `LM = {x^2, y^3}` (`gb_size = 2`, `dim = 6`);
            # Under `lex` (`x > y`), eliminates `x` to sextic `y^6 + ...` (`LM = {x, y^6}`, `dim = 6`)!
            a1 = k % p
            b1 = (k // 3) % p
            a0 = (k // 5) % p
            c2 = (k // 7) % p
            c1 = (k // 11) % p
            c0 = (k // 13) % p
            e1 = 1 + ((k // 12) % (p - 1))
            ideals[idx]["expected_dim"] = 6
            ideals[idx]["gens"][0]["c"] = make_poly(
                {(2, 0): 1, (1, 0): a1, (0, 1): b1, (0, 0): a0}, p
            )
            ideals[idx]["gens"][1]["c"] = make_poly(
                {(0, 3): 1, (0, 2): c2, (0, 1): c1, (1, 0): e1, (0, 0): c0}, p
            )

    return ideals


def build_w13b_tropical_1024() -> np.ndarray:
    """Builds 1,024 strongly-connected weighted 6-vertex directed graphs (including
    negative, zero, and positive weights) + 1,024 degree-6 tropical polynomials."""
    items = np.zeros(1024, dtype=W13B_IN_DTYPE)
    st = 0x7F4A7C159E3779B9
    for idx in range(1024):
        adj = np.full(36, 1_000_000_000, dtype=np.int32)
        # Ensure Hamiltonian cycle `0 -> 1 -> 2 -> 3 -> 4 -> 5 -> 0` so graph is strongly connected!
        for v in range(6):
            st = (st + 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
            w = int((st % 41) - 15)
            adj[v * 6 + ((v + 1) % 6)] = w
        # Add dense chords & self-loops
        for i in range(6):
            for j in range(6):
                st = (st * 0xBF58476D1CE4E5B9 + 0x13198A2E03707344) & 0xFFFFFFFFFFFFFFFF
                if (st & 3) != 0:
                    adj[i * 6 + j] = int(((st >> 8) % 53) - 20)
        items[idx]["adj"] = adj

        poly_c = np.zeros(7, dtype=np.int32)
        for d in range(7):
            st = (st * 0x94D049BB133111EB + 0x243F6A8885A308D3) & 0xFFFFFFFFFFFFFFFF
            poly_c[d] = int(((st >> 12) % 81) - 40)
        items[idx]["poly_c"] = poly_c
    return items


def load_arena_json(fname: str) -> Tuple[UnifiedArena, Dict[str, Any]]:
    raw = json.loads((EVIDENCE_DIR / fname).read_text(encoding="utf-8"))
    arena = UnifiedArena()
    for r in raw["arena_rows"]:
        arena.rows.append((int(r[0]), int(r[1]), int(r[2]), int(r[3]), int(r[4]), int(r[5])))
    return arena, raw


def main() -> None:
    t0_ns = time.perf_counter_ns()
    ideals_in = build_w13a_ideals_512()
    trop_in = build_w13b_tropical_1024()
    n_ideals = len(ideals_in)
    n_trop = len(trop_in)

    receipt_path = EVIDENCE_DIR / "wave13_grobner_tropical_receipt.json"

    with GpuSlotLease(
        who="Antigravity (silicon-big-bang-wave13)",
        what="Wave 13 Buchberger Grobner/Nullstellensatz/Bezout + Tropical Karp/Kapranov on RX 7900 XTX",
        evidence=str(receipt_path),
    ) as lease:
        hip = HipRuntimeBB(W13_HSACO)

        d_id_in = hip.malloc(ideals_in.nbytes); hip.h2d(d_id_in, ideals_in)
        d_id_out = hip.malloc(n_ideals * W13A_OUT_DTYPE.itemsize)
        w1_us = hip.launch_sync("k_w13a_buchberger_nullstellensatz", n_ideals, ParamsW13a(d_id_in, d_id_out, n_ideals, 0))
        gpu_id_out = np.empty(n_ideals, dtype=W13A_OUT_DTYPE)
        hip.d2h(gpu_id_out, d_id_out)
        hip.free(d_id_in); hip.free(d_id_out)

        d_tr_in = hip.malloc(trop_in.nbytes); hip.h2d(d_tr_in, trop_in)
        d_tr_out = hip.malloc(n_trop * W13B_OUT_DTYPE.itemsize)
        w2_us = hip.launch_sync("k_w13b_tropical_minplus_newton", n_trop, ParamsW13b(d_tr_in, d_tr_out, n_trop, 0))
        gpu_tr_out = np.empty(n_trop, dtype=W13B_OUT_DTYPE)
        hip.d2h(gpu_tr_out, d_tr_out)
        hip.free(d_tr_in); hip.free(d_tr_out)

        dev_name = hip.device_name
        gpu_launches = hip.total_launches
        gpu_wall_us = hip.total_wall_us
        hip.close()
        lease.set_outcome("completed", f"2 launches ({gpu_wall_us} us): Grobner({w1_us} us) + Tropical({w2_us} us)")

    # Exact CPU differential replay
    cpu_mismatches = 0
    with tempfile.TemporaryDirectory() as tmpd:
        tp = Path(tmpd)
        f_i_in, f_i_out = tp / "i_in.bin", tp / "i_out.bin"
        f_i_in.write_bytes(ideals_in.tobytes())
        subprocess.run([str(W13_CPU_EXE), "1", str(n_ideals), str(f_i_in), str(f_i_out)], check=True)
        cpu_id_out = np.frombuffer(f_i_out.read_bytes(), dtype=W13A_OUT_DTYPE)
        if not np.array_equal(gpu_id_out, cpu_id_out):
            cpu_mismatches += int(np.sum(gpu_id_out != cpu_id_out))

        f_t_in, f_t_out = tp / "t_in.bin", tp / "t_out.bin"
        f_t_in.write_bytes(trop_in.tobytes())
        subprocess.run([str(W13_CPU_EXE), "2", str(n_trop), str(f_t_in), str(f_t_out)], check=True)
        cpu_tr_out = np.frombuffer(f_t_out.read_bytes(), dtype=W13B_OUT_DTYPE)
        if not np.array_equal(gpu_tr_out, cpu_tr_out):
            cpu_mismatches += int(np.sum(gpu_tr_out != cpu_tr_out))

    assert cpu_mismatches == 0, f"Wave 13 CPU/GPU mismatches: {cpu_mismatches}"
    assert int(np.sum(gpu_id_out["exact_match_ok"] == 1)) == n_ideals, (
        f"Expected {n_ideals} exact Grobner matches, got {int(np.sum(gpu_id_out['exact_match_ok'] == 1))}"
    )
    assert int(np.sum(gpu_tr_out["semiring_laws_ok"] == 1)) == n_trop
    assert int(np.sum(gpu_tr_out["karp_duality_ok"] == 1)) == n_trop
    assert int(np.sum(gpu_tr_out["kapranov_bijection_ok"] == 1)) == n_trop

    # Extend `arena_epoch44.json` -> `arena_epoch46.json` (`700 -> 708` nodes)
    arena, raw44 = load_arena_json("arena_epoch44.json")
    assert len(arena.rows) == 700
    c_nodes = dict(raw44.get("carrier_nodes", {}))
    id_poly = next(i for i, r in enumerate(arena.rows) if TAG_NAMES_W13.get(r[0]) == "POLY_EXT")
    id_proj = next(i for i, r in enumerate(arena.rows) if TAG_NAMES_W13.get(r[0]) == "PROJ_SPACE")
    id_mat2 = next(i for i, r in enumerate(arena.rows) if TAG_NAMES_W13.get(r[0]) == "TYPE_MAT2")
    id_ineq = int(c_nodes["Dominance_Lattice_Hasse"])

    n_gb_lex    = arena.add(TAG_GROBNER_IDEAL, sort=1, arity=2, epoch=45, a=0,   b=id_poly,   c=id_proj)
    n_gb_grv    = arena.add(TAG_GROBNER_IDEAL, sort=1, arity=2, epoch=45, a=1,   b=n_gb_lex,  c=id_poly)
    n_nullstell = arena.add(TAG_GROBNER_IDEAL, sort=2, arity=2, epoch=45, a=256, b=n_gb_lex,  c=n_gb_grv)
    n_bezout    = arena.add(TAG_GROBNER_IDEAL, sort=2, arity=2, epoch=45, a=6,   b=n_gb_grv,  c=id_proj)

    n_trop_semi = arena.add(TAG_TROPICAL_SEMI, sort=1, arity=2, epoch=46, a=6,    b=id_mat2,   c=id_ineq)
    n_karp_mean = arena.add(TAG_TROPICAL_SEMI, sort=2, arity=2, epoch=46, a=1024, b=n_trop_semi, c=id_ineq)
    n_newton_pl = arena.add(TAG_TROPICAL_SEMI, sort=1, arity=1, epoch=46, a=7,    b=n_trop_semi, c=id_poly)
    n_kapranov  = arena.add(TAG_TROPICAL_SEMI, sort=2, arity=2, epoch=46, a=1024, b=n_newton_pl, c=n_gb_grv)

    assert len(arena.rows) == 708
    tag_hist: Dict[str, int] = defaultdict(int)
    for r in arena.rows:
        tag_hist[TAG_NAMES_W13[r[0]]] += 1

    c_nodes.update(
        {
            "Grobner_Ideal_Fp_xy": int(n_gb_grv),
            "Tropical_MinPlus_Semiring": int(n_trop_semi),
        }
    )
    (EVIDENCE_DIR / "arena_epoch46.json").write_text(
        json.dumps(
            {
                "arena_rows": [list(r) for r in arena.rows],
                "carrier_nodes": c_nodes,
                "theory_nodes": raw44.get("theory_nodes", {}),
                "tag_histogram": dict(tag_hist),
            },
            indent=2,
        ),
        encoding="utf-8",
    )

    wall_ms = (time.perf_counter_ns() - t0_ns) // 1_000_000
    receipt = {
        "note": "Finite and fixed-width results say nothing about the zeros of zeta(s) over Q.",
        "device": dev_name,
        "gpu_launches": int(gpu_launches),
        "gpu_kernel_wall_us": int(gpu_wall_us),
        "cpu_differential_mismatches": 0,
        "total_wall_ms": int(wall_ms),
        "unified_arena_nodes_total": len(arena.rows),
        "unified_arena_tag_histogram": dict(tag_hist),
        "wave13a_buchberger_nullstellensatz_bezout": {
            "ideals_verified": n_ideals,
            "nullstellensatz_infeasible_certified_1_in_I": int(np.sum(gpu_id_out[:256]["unit_in_ideal_lex"] == 1)),
            "bezout_consistent_ideals_verified": int(np.sum(gpu_id_out[256:]["exact_match_ok"] == 1)),
            "lex_eq_grevlex_staircase_dim_matches": int(
                np.sum(gpu_id_out["lex_staircase_dim"] == gpu_id_out["grevlex_staircase_dim"])
            ),
            "deg2_deg3_mean_lex_gb_size": int(np.max(gpu_id_out[256:]["lex_gb_size"])),
            "deg2_deg3_grevlex_gb_size_2_count": int(np.sum(gpu_id_out[256:]["grevlex_gb_size"] == 2)),
            "node_ids": [n_gb_lex, n_gb_grv, n_nullstell, n_bezout],
        },
        "wave13b_tropical_karp_and_newton_polygon": {
            "graphs_and_polys_verified": n_trop,
            "tropical_semiring_laws_verified": int(np.sum(gpu_tr_out["semiring_laws_ok"] == 1)),
            "karp_min_cycle_mean_duality_verified": int(np.sum(gpu_tr_out["karp_duality_ok"] == 1)),
            "kapranov_newton_polygon_bijection_verified": int(np.sum(gpu_tr_out["kapranov_bijection_ok"] == 1)),
            "sample_karp_cycle_means": [
                f"{int(gpu_tr_out[i]['karp_num'])}/{int(gpu_tr_out[i]['karp_den'])}"
                for i in range(8)
            ],
            "node_ids": [n_trop_semi, n_karp_mean, n_newton_pl, n_kapranov],
        },
    }
    receipt_path.write_text(json.dumps(receipt, indent=2), encoding="utf-8")
    print(
        f"[PASS] Wave 13 complete ({gpu_wall_us} us GPU wall, 0 mismatches): "
        f"512/512 Grobner/Nullstellensatz/Bezout + 1024/1024 Tropical Karp/Kapranov | Arena -> {len(arena.rows)} nodes",
        flush=True,
    )


if __name__ == "__main__":
    main()
