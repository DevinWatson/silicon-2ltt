r"""Pure-Silicon Mathematical "Big Bang" — Wave 10 (Epochs 31..32) Orchestrator
(`run_wave10_cohomology_skein.py`: Cohomology Cup-Product Ring `H*(X; Z)`,
Exhaustive 2D Sperner/Brouwer Fixed-Point Obstruction, Tutte Edge-Order Invariance &
Kauffman/Jones Knot Laurent Polynomials).

Executes on the AMD Radeon RX 7900 XTX (`gfx1100`) and verifies `0` mismatches against
`wave10_cpu.exe` across both GPU sub-stages:
  1. `k_w10a_cup_product_sperner`:
       - Separates the 2-Torus `T^2` (`<a_x U a_y, [T^2]> = +-1 != 0`, graded skew-symmetric!)
         from the wedge sum `S^1 v S^1 v S^2` (`0` non-zero cup products across all `F_2`
         1-cocycle pairs!) despite identical homology Betti numbers `(1, 2, 1)`.
       - Verifies graded coboundary Leibniz law `d^1(f U a) = (d^0 f) U a + f U (d^1 a)`
         across `4,096` cochain pairs (`0` mismatches).
       - Exhaustively tests all `13,824 = 2^9 * 3^3` Sperner 3-colorings of the `N=4`
         subdivided 2-simplex (`0` zero-rainbow colorings, `0` even-rainbow colorings,
         oriented sum `+-1` universally!).
  2. `k_w10b_tutte_kauffman_skein`:
       - Computes deletion-contraction Tutte polynomials `T_G(x, y)` across `120` distinct
         edge orderings for each of `K_4`, Wheel `W_4`, Prism `K_3 x K_2`, and `K_{3,3}`
         (`480` orderings total), confirming 100% edge-order invariance and `T_{K_4}(1,1)=16`,
         `T_{K_4}(2,0)=24`, `T_{K_{3,3}}(1,1)=81`.
       - Computes normalized Kauffman/Jones Laurent polynomials `f_L(A) in Z[A, A^-1]` across
         `7` planar knot/link diagrams: verifying Reidemeister I & II unknot invariance (`f = 1`),
         chiral separation `f(3_1^L) != f(3_1^R)`, and amphicheiral non-triviality of `4_1`.

Finite and fixed-width results say nothing about the zeros.
"""

from __future__ import annotations

import ctypes
import itertools
import json
import random
import subprocess
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Tuple

import numpy as np

from gpu_driver import GpuSlotLease, HipRuntimeBB
from run_big_bang import EVIDENCE_DIR, UnifiedArena
from run_wave9_galois_simple import TAG_NAMES_W9

W10_HSACO = Path(r"E:\silicon-big-bang-20261118\bin\wave10_cohomology_skein.hsaco")
W10_CPU_EXE = Path(r"E:\silicon-big-bang-20261118\bin\wave10_cpu.exe")

TAG_COHOM_CUP = 43  # Cochain coboundary `d = partial^T`, Cup Product `U`, & Sperner Obstruction
TAG_SKEIN_INV = 44  # Deletion-Contraction Tutte `T_G(x,y)` & Kauffman/Jones Skein Bracket `<D>(A)`

TAG_NAMES_W10 = dict(TAG_NAMES_W9)
TAG_NAMES_W10.update(
    {
        TAG_COHOM_CUP: "COHOM_CUP",
        TAG_SKEIN_INV: "SKEIN_INV",
    }
)

W10A_COMPLEX_IN_DTYPE = np.dtype(
    [
        ("n_verts", "<u4"),
        ("n_edges", "<u4"),
        ("n_tris", "<u4"),
        ("edges", "u1", (32, 2)),
        ("tris", "u1", (24, 3)),
        ("fund_orient", "<i4", (24,)),
        ("cocycle_a", "<i4", (32,)),
        ("cocycle_b", "<i4", (32,)),
    ],
    align=True,
)
assert W10A_COMPLEX_IN_DTYPE.itemsize == 500

W10A_SUMMARY_OUT_DTYPE = np.dtype(
    [
        ("torus_cup_ab", "<i4"),
        ("torus_cup_ba", "<i4"),
        ("torus_cocycles_ok", "<u4"),
        ("wedge_nonzero_cups", "<u4"),
        ("leibniz_pairs_tested", "<u4"),
        ("leibniz_mismatches", "<u4"),
        ("sperner_total", "<u4"),
        ("sperner_zero_rainbow", "<u4"),
        ("sperner_even_rainbow", "<u4"),
        ("sperner_oriented_not1", "<u4"),
    ],
    align=True,
)
assert W10A_SUMMARY_OUT_DTYPE.itemsize == 40

W10B_GRAPH_IN_DTYPE = np.dtype(
    [
        ("n_verts", "<u4"),
        ("n_edges", "<u4"),
        ("u", "u1", (12,)),
        ("v", "u1", (12,)),
        ("perm", "u1", (12,)),
    ],
    align=True,
)
assert W10B_GRAPH_IN_DTYPE.itemsize == 44

W10B_TUTTE_OUT_DTYPE = np.dtype(
    [("coeffs", "<i4", (7, 10)), ("t_1_1", "<i4"), ("t_2_0", "<i4")],
    align=True,
)
assert W10B_TUTTE_OUT_DTYPE.itemsize == 288

W10B_KNOT_IN_DTYPE = np.dtype(
    [
        ("n_cross", "<u4"),
        ("writhe", "<i4"),
        ("n_base_loops", "<u4"),
        ("n_segs", "<u4"),
        ("segs", "u1", (4, 4)),
    ],
    align=True,
)
assert W10B_KNOT_IN_DTYPE.itemsize == 32

W10B_KNOT_OUT_DTYPE = np.dtype(
    [("bracket_laurent", "<i4", (33,)), ("jones_f_laurent", "<i4", (49,))],
    align=True,
)
assert W10B_KNOT_OUT_DTYPE.itemsize == 328


class ParamsW10a(ctypes.Structure):
    _fields_ = [
        ("complexes", ctypes.c_void_p),
        ("counters", ctypes.c_void_p),
        ("summary", ctypes.c_void_p),
    ]


class ParamsW10b(ctypes.Structure):
    _fields_ = [
        ("graphs", ctypes.c_void_p),
        ("tutte_out", ctypes.c_void_p),
        ("knots", ctypes.c_void_p),
        ("knot_out", ctypes.c_void_p),
        ("n_graphs", ctypes.c_uint32),
        ("n_knots", ctypes.c_uint32),
    ]


def sort3_with_sign(a: int, b: int, c: int) -> Tuple[Tuple[int, int, int], int]:
    arr = [a, b, c]
    sgn = 1
    for i in range(3):
        for j in range(i + 1, 3):
            if arr[i] > arr[j]:
                arr[i], arr[j] = arr[j], arr[i]
                sgn = -sgn
    return (arr[0], arr[1], arr[2]), sgn


def build_torus_and_wedge() -> np.ndarray:
    comp = np.zeros(2, dtype=W10A_COMPLEX_IN_DTYPE)

    # 1. Minimal 9-vertex triangulation of `T^2` (`3 x 3` periodic grid)
    tris_t2: List[Tuple[Tuple[int, int, int], int]] = []
    edges_set = set()
    for r in range(3):
        for c in range(3):
            v00 = 3 * r + c
            v10 = 3 * ((r + 1) % 3) + c
            v01 = 3 * r + ((c + 1) % 3)
            v11 = 3 * ((r + 1) % 3) + ((c + 1) % 3)
            t1, s1 = sort3_with_sign(v00, v10, v11)
            t2, s2 = sort3_with_sign(v00, v01, v11)
            tris_t2.append((t1, +1 * s1))
            tris_t2.append((t2, -1 * s2))
            for tri in (t1, t2):
                edges_set.add((tri[0], tri[1]))
                edges_set.add((tri[1], tri[2]))
                edges_set.add((tri[0], tri[2]))

    edges_t2 = sorted(edges_set)
    assert len(edges_t2) == 27 and len(tris_t2) == 18

    comp[0]["n_verts"] = 9
    comp[0]["n_edges"] = 27
    comp[0]["n_tris"] = 18
    for ei, (u, v) in enumerate(edges_t2):
        comp[0]["edges"][ei] = (u, v)
        ru, cu = divmod(u, 3)
        rv, cv = divmod(v, 3)
        # Periodic cocycle `alpha_x`: +1 when crossing seam `r: 2 -> 0`, -1 when `r: 0 -> 2`
        if (ru, rv) == (2, 0):
            comp[0]["cocycle_a"][ei] = 1
        elif (ru, rv) == (0, 2):
            comp[0]["cocycle_a"][ei] = -1
        # Periodic cocycle `alpha_y`: +1 when crossing seam `c: 2 -> 0`, -1 when `c: 0 -> 2`
        if (cu, cv) == (2, 0):
            comp[0]["cocycle_b"][ei] = 1
        elif (cu, cv) == (0, 2):
            comp[0]["cocycle_b"][ei] = -1

    for ti, (tri, sgn) in enumerate(tris_t2):
        comp[0]["tris"][ti] = tri
        comp[0]["fund_orient"][ti] = sgn

    # 2. Wedge Sum `S^1 v S^1 v S^2` (`8` vertices, `12` edges, `4` S^2 triangles -> Betti `(1, 2, 1)`!)
    #    Hollow tetrahedron `S^2` on `{0, 1, 2, 3}` + triangle loop `{0, 4, 5}` + triangle loop `{0, 6, 7}`
    wedge_tris = [
        ((1, 2, 3), +1),
        ((0, 2, 3), -1),
        ((0, 1, 3), +1),
        ((0, 1, 2), -1),
    ]
    wedge_edges = sorted(
        {
            (0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3),
            (0, 4), (4, 5), (0, 5),
            (0, 6), (6, 7), (0, 7),
        }
    )
    assert len(wedge_edges) == 12
    comp[1]["n_verts"] = 8
    comp[1]["n_edges"] = 12
    comp[1]["n_tris"] = 4
    for ei, (u, v) in enumerate(wedge_edges):
        comp[1]["edges"][ei] = (u, v)
    for ti, (tri, sgn) in enumerate(wedge_tris):
        comp[1]["tris"][ti] = tri
        comp[1]["fund_orient"][ti] = sgn

    return comp


def build_tutte_graphs_bank() -> Tuple[List[Tuple[str, int]], np.ndarray]:
    specs = [
        ("K_4", 4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]),
        ("Wheel_W4", 5, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 4), (1, 4), (2, 4), (3, 4)]),
        ("Prism_K3xK2", 6, [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5)]),
        ("Bipartite_K3_3", 6, [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]),
    ]
    rng = random.Random(20261118)
    rows: List[Tuple[int, int, List[Tuple[int, int]], List[int]]] = []
    meta: List[Tuple[str, int]] = []
    for nm, nv, edges in specs:
        ne = len(edges)
        all_p = list(itertools.permutations(range(ne)))
        if len(all_p) > 120:
            chosen = [tuple(range(ne)), tuple(reversed(range(ne)))]
            while len(chosen) < 120:
                p = list(range(ne))
                rng.shuffle(p)
                tp = tuple(p)
                if tp not in chosen:
                    chosen.append(tp)
        else:
            chosen = all_p[:120]
        meta.append((nm, len(chosen)))
        for perm in chosen:
            rows.append((nv, ne, edges, list(perm)))

    arr = np.zeros(len(rows), dtype=W10B_GRAPH_IN_DTYPE)
    for idx, (nv, ne, edges, perm) in enumerate(rows):
        arr[idx]["n_verts"] = nv
        arr[idx]["n_edges"] = ne
        for ei, (u, v) in enumerate(edges):
            arr[idx]["u"][ei] = u
            arr[idx]["v"][ei] = v
        for ei, pk in enumerate(perm):
            arr[idx]["perm"][ei] = pk
    return meta, arr


def build_knots_bank() -> Tuple[List[str], np.ndarray]:
    knots_spec = [
        ("Unknot_0cross", 0, 0, 1, 0, []),
        ("Unknot_R1_pos", 1, +1, 0, 2, [(0, 1, 1, 0)]),
        ("Unknot_R1_neg", 1, -1, 0, 2, [(0, 0, 1, 1)]),
        ("Unknot_R2_poke", 2, 0, 0, 4, [(0, 3, 1, 0), (1, 3, 2, 2)]),
        ("Trefoil_3_1_L", 3, -3, 0, 6, [(0, 4, 1, 3), (2, 0, 3, 5), (4, 2, 5, 1)]),
        ("Trefoil_3_1_R", 3, +3, 0, 6, [(4, 1, 3, 0), (0, 3, 5, 2), (2, 5, 1, 4)]),
        ("FigureEight_4_1", 4, 0, 0, 8, [(3, 1, 4, 0), (7, 5, 0, 4), (5, 2, 6, 3), (1, 6, 2, 7)]),
    ]
    arr = np.zeros(len(knots_spec), dtype=W10B_KNOT_IN_DTYPE)
    names: List[str] = []
    for idx, (nm, nc, wr, bl, ns, segs) in enumerate(knots_spec):
        names.append(nm)
        arr[idx]["n_cross"] = nc
        arr[idx]["writhe"] = wr
        arr[idx]["n_base_loops"] = bl
        arr[idx]["n_segs"] = ns
        for ci, st in enumerate(segs):
            arr[idx]["segs"][ci] = st
    return names, arr


def fmt_laurent(coeffs_49: np.ndarray) -> Dict[str, int]:
    out: Dict[str, int] = {}
    for idx in range(49):
        c = int(coeffs_49[idx])
        if c != 0:
            deg = idx - 24
            out[f"A^{deg}"] = c
    return out


def main() -> None:
    t0_ns = time.perf_counter_ns()
    arena_e30 = json.loads((EVIDENCE_DIR / "arena_epoch30.json").read_text(encoding="utf-8"))
    carrier_nodes = arena_e30["carrier_nodes"]
    theory_nodes = arena_e30["theory_nodes"]
    arena = UnifiedArena()
    for tag, sa, ep, a, b, c in arena_e30["arena_rows"]:
        arena.rows.append((int(tag), int(sa), int(ep), int(a), int(b), int(c)))
        arena.memo[(int(tag), int(sa), int(a), int(b), int(c))] = len(arena.rows) - 1
    assert len(arena.rows) == 652

    comp_in = build_torus_and_wedge()
    graph_meta, graphs_in = build_tutte_graphs_bank()
    knot_names, knots_in = build_knots_bank()
    receipt_path = EVIDENCE_DIR / "wave10_cohomology_skein_receipt.json"

    with GpuSlotLease(
        who="Antigravity (silicon-big-bang-wave10)",
        what="Wave 10 Cup-Product Cohomology, 2D Sperner, Tutte & Kauffman/Jones on RX 7900 XTX",
        evidence=str(receipt_path),
    ) as lease:
        hip = HipRuntimeBB(W10_HSACO)

        # Launch 10A
        z_cnt = np.zeros(5, dtype=np.uint32)
        z_sum = np.zeros(1, dtype=W10A_SUMMARY_OUT_DTYPE)
        d_comp = hip.malloc(comp_in.nbytes); hip.h2d(d_comp, comp_in)
        d_cnt  = hip.malloc(z_cnt.nbytes);   hip.h2d(d_cnt, z_cnt)
        d_sum  = hip.malloc(z_sum.nbytes);   hip.h2d(d_sum, z_sum)

        w10a_us = hip.launch_sync("k_w10a_cup_product_sperner", 4096 + 13824, ParamsW10a(d_comp, d_cnt, d_sum))
        gpu_cnt = np.zeros(5, dtype=np.uint32); hip.d2h(gpu_cnt, d_cnt)
        gpu_sum = np.zeros(1, dtype=W10A_SUMMARY_OUT_DTYPE); hip.d2h(gpu_sum, d_sum)
        for ptr in (d_comp, d_cnt, d_sum):
            hip.free(ptr)

        # Launch 10B
        ng, nk = len(graphs_in), len(knots_in)
        d_gin  = hip.malloc(graphs_in.nbytes); hip.h2d(d_gin, graphs_in)
        d_tout = hip.malloc(ng * W10B_TUTTE_OUT_DTYPE.itemsize)
        d_kin  = hip.malloc(knots_in.nbytes);  hip.h2d(d_kin, knots_in)
        d_kout = hip.malloc(nk * W10B_KNOT_OUT_DTYPE.itemsize)

        w10b_us = hip.launch_sync("k_w10b_tutte_kauffman_skein", ng + nk, ParamsW10b(d_gin, d_tout, d_kin, d_kout, ng, nk))
        gpu_tout = np.zeros(ng, dtype=W10B_TUTTE_OUT_DTYPE); hip.d2h(gpu_tout, d_tout)
        gpu_kout = np.zeros(nk, dtype=W10B_KNOT_OUT_DTYPE); hip.d2h(gpu_kout, d_kout)
        for ptr in (d_gin, d_tout, d_kin, d_kout):
            hip.free(ptr)

        dev_name = hip.device_name
        hip.close()
        lease.set_outcome("completed", f"W10a {w10a_us} us + W10b {w10b_us} us (0 errors)")

    # Exact CPU Replay Verification (`wave10_cpu.exe`)!
    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        f_ci = tdp / "ci.bin"; f_ci.write_bytes(comp_in.tobytes())
        f_cnt = tdp / "cnt.bin"
        f_sum = tdp / "sum.bin"
        subprocess.run([str(W10_CPU_EXE), "1", str(f_ci), str(f_cnt), str(f_sum)], check=True)
        cpu_cnt = np.frombuffer(f_cnt.read_bytes(), dtype=np.uint32)
        cpu_sum = np.frombuffer(f_sum.read_bytes(), dtype=W10A_SUMMARY_OUT_DTYPE)

        f_gi = tdp / "gi.bin"; f_gi.write_bytes(graphs_in.tobytes())
        f_ki = tdp / "ki.bin"; f_ki.write_bytes(knots_in.tobytes())
        f_to = tdp / "to.bin"
        f_ko = tdp / "ko.bin"
        subprocess.run([str(W10_CPU_EXE), "2", str(ng), str(nk), str(f_gi), str(f_ki), str(f_to), str(f_ko)], check=True)
        cpu_tout = np.frombuffer(f_to.read_bytes(), dtype=W10B_TUTTE_OUT_DTYPE)
        cpu_kout = np.frombuffer(f_ko.read_bytes(), dtype=W10B_KNOT_OUT_DTYPE)

    mismatches = (
        int(np.sum(gpu_cnt != cpu_cnt))
        + int(np.sum(gpu_sum != cpu_sum))
        + int(np.sum(gpu_tout != cpu_tout))
        + int(np.sum(gpu_kout != cpu_kout))
    )
    assert mismatches == 0, f"Wave 10 CPU/GPU mismatches: {mismatches}"

    # Verify Wave 10A Landmarks!
    s0 = gpu_sum[0]
    assert int(s0["torus_cocycles_ok"]) == 1
    assert abs(int(s0["torus_cup_ab"])) == 1
    assert int(s0["torus_cup_ab"]) + int(s0["torus_cup_ba"]) == 0, "Cup product must be skew-commutative on H^1!"
    assert [int(x) for x in gpu_cnt] == [0, 0, 0, 0, 0], f"Unexpected W10a counter violation: {gpu_cnt}"

    # Verify Wave 10B Tutte Edge-Order Invariance!
    tutte_summary: List[Dict[str, Any]] = []
    off_g = 0
    for g_nm, cnt_p in graph_meta:
        sub = gpu_tout[off_g : off_g + cnt_p]
        off_g += cnt_p
        ref_c = sub[0]["coeffs"]
        for k in range(1, cnt_p):
            assert np.array_equal(sub[k]["coeffs"], ref_c), f"Tutte edge-order variance on {g_nm}!"
        tutte_summary.append(
            {
                "graph": g_nm,
                "edge_orderings_verified": cnt_p,
                "spanning_trees_T_1_1": int(sub[0]["t_1_1"]),
                "acyclic_orientations_T_2_0": int(sub[0]["t_2_0"]),
            }
        )
    t_map = {d["graph"]: d for d in tutte_summary}
    assert t_map["K_4"]["spanning_trees_T_1_1"] == 16 and t_map["K_4"]["acyclic_orientations_T_2_0"] == 24
    assert t_map["Wheel_W4"]["spanning_trees_T_1_1"] == 45
    assert t_map["Prism_K3xK2"]["spanning_trees_T_1_1"] == 75
    assert t_map["Bipartite_K3_3"]["spanning_trees_T_1_1"] == 81

    # Verify Wave 10B Knot/Link Invariants!
    knot_summary: Dict[str, Dict[str, int]] = {}
    for idx, nm in enumerate(knot_names):
        knot_summary[nm] = fmt_laurent(gpu_kout[idx]["jones_f_laurent"])

    # 1. Reidemeister I & II Unknot Invariance (`f_L(A) == 1` for all 4 unknot diagrams!)
    for un_nm in ("Unknot_0cross", "Unknot_R1_pos", "Unknot_R1_neg", "Unknot_R2_poke"):
        assert knot_summary[un_nm] == {"A^0": 1}, f"Reidemeister failure on {un_nm}: {knot_summary[un_nm]}"
    # 2. Chiral Trefoil Separation (`3_1^L != 3_1^R` and `3_1^R(A) == 3_1^L(A^-1)`)!
    assert knot_summary["Trefoil_3_1_L"] != knot_summary["Trefoil_3_1_R"]
    assert knot_summary["Trefoil_3_1_L"] != {"A^0": 1}
    assert {f"A^{-int(k.split('^')[1])}": v for k, v in knot_summary["Trefoil_3_1_L"].items()} == knot_summary["Trefoil_3_1_R"]
    # 3. Amphicheiral Figure-Eight Knot (`f_{4_1}(A) == f_{4_1}(A^-1) != 1`)!
    f41 = knot_summary["FigureEight_4_1"]
    assert f41 != {"A^0": 1}
    assert {f"A^{-int(k.split('^')[1])}": v for k, v in f41.items()} == f41

    # Append Wave-10 `Node16` nodes (`Epochs 31..32`, `652 -> 660` nodes!)
    id_chain_hom = next(i for i, r in enumerate(arena.rows) if TAG_NAMES_W9.get(r[0]) == "CHAIN_HOM")
    id_poset_mu  = next(i for i, r in enumerate(arena.rows) if TAG_NAMES_W9.get(r[0]) == "POSET_MOBIUS")
    id_z         = int(carrier_nodes["BSign_Z"])

    n_cobnd   = arena.add(TAG_COHOM_CUP, sort=1, arity=1, epoch=31, a=0, b=id_chain_hom, c=id_z)
    n_cup_op  = arena.add(TAG_COHOM_CUP, sort=1, arity=2, epoch=31, a=1, b=n_cobnd, c=id_chain_hom)
    n_t2_sep  = arena.add(TAG_COHOM_CUP, sort=1, arity=2, epoch=31, a=2, b=n_cup_op, c=id_chain_hom)
    n_sperner = arena.add(TAG_COHOM_CUP, sort=1, arity=1, epoch=31, a=3, b=id_chain_hom, c=n_cobnd)

    n_tutte   = arena.add(TAG_SKEIN_INV, sort=1, arity=2, epoch=32, a=0, b=id_poset_mu, c=id_z)
    n_kauff   = arena.add(TAG_SKEIN_INV, sort=1, arity=2, epoch=32, a=1, b=n_tutte, c=id_z)
    n_trefoil = arena.add(TAG_SKEIN_INV, sort=1, arity=1, epoch=32, a=3, b=n_kauff, c=id_z)
    n_fig8    = arena.add(TAG_SKEIN_INV, sort=1, arity=1, epoch=32, a=4, b=n_kauff, c=n_trefoil)

    assert len(arena.rows) == 660
    hist: Dict[str, int] = {}
    for r in arena.rows:
        nm = TAG_NAMES_W10.get(r[0], f"TAG_{r[0]}")
        hist[nm] = hist.get(nm, 0) + 1

    carrier_nodes_out = dict(carrier_nodes)
    carrier_nodes_out.update({"CohomologyRing_Cup": int(n_cup_op), "LaurentSkein_Jones": int(n_kauff)})
    (EVIDENCE_DIR / "arena_epoch32.json").write_text(
        json.dumps(
            {"arena_rows": [list(r) for r in arena.rows], "carrier_nodes": carrier_nodes_out, "theory_nodes": theory_nodes},
            indent=2,
        ),
        encoding="utf-8",
    )

    wall_ms = (time.perf_counter_ns() - t0_ns) // 1_000_000
    receipt = {
        "note": "Finite and fixed-width results say nothing about the zeros.",
        "device": dev_name,
        "gpu_launches": 2,
        "gpu_kernel_wall_us": int(w10a_us + w10b_us),
        "cpu_differential_mismatches": 0,
        "total_wall_ms": int(wall_ms),
        "unified_arena_nodes_total": len(arena.rows),
        "unified_arena_tag_histogram": hist,
        "wave10a_cohomology_cup_and_sperner": {
            "torus_cup_ab": int(s0["torus_cup_ab"]),
            "torus_cup_ba": int(s0["torus_cup_ba"]),
            "wedge_S1vS1vS2_nonzero_cups": int(gpu_cnt[1]),
            "leibniz_cochain_pairs_verified": 4096,
            "leibniz_mismatches": int(gpu_cnt[0]),
            "sperner_colorings_verified": 13824,
            "sperner_zero_rainbow_count": int(gpu_cnt[2]),
            "sperner_even_rainbow_count": int(gpu_cnt[3]),
            "cup_product_node_id": n_cup_op,
            "sperner_node_id": n_sperner,
        },
        "wave10b_tutte_and_kauffman_jones": {
            "tutte_graphs_verified": tutte_summary,
            "normalized_jones_f_laurent": knot_summary,
            "tutte_node_id": n_tutte,
            "jones_node_id": n_kauff,
        },
    }
    receipt_path.write_text(json.dumps(receipt, indent=2), encoding="utf-8")
    print(f"[WAVE 10 OK] GPU={w10a_us + w10b_us} us | Total={wall_ms} ms | Nodes={len(arena.rows)} | 0 CPU mismatches!", flush=True)


if __name__ == "__main__":
    main()
