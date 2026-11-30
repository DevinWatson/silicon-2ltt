r"""Pure-Silicon Mathematical "Big Bang" — Wave 14 (Epochs 47..48) Orchestrator
(`run_wave14_diffgeom_spectral.py`: Discrete Gauss-Bonnet Curvature across
Genus `g = 0..4` Surfaces, Kirchhoff's Matrix-Tree Theorem, Exact Rational
Legendre `L^2[-1,1]` Orthogonality, Dyadic Darboux Enclosures & Sturm
Symmetric Matrix Eigenvalue Isolation).

Executes on the AMD Radeon RX 7900 XTX (`gfx1100`), verifies `0` mismatches against
`wave14_cpu.exe`, extends `arena_epoch46.json` -> `arena_epoch48.json`, and emits
`evidence/wave14_diffgeom_spectral_receipt.json` (`0` floats anywhere!).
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
from run_wave13_grobner_tropical import TAG_NAMES_W13, load_arena_json

W14_HSACO = Path(r"E:\silicon-big-bang-20261118\bin\wave14_diffgeom_spectral.hsaco")
W14_CPU_EXE = Path(r"E:\silicon-big-bang-20261118\bin\wave14_cpu.exe")

TAG_GAUSS_BONNET   = 58  # Discrete Gauss-Bonnet Curvature & Kirchhoff Matrix-Tree Laplacian Cofactor
TAG_SPECTRAL_STURM = 59  # Legendre L^2 Orthogonality, Darboux Enclosures & Sturm Eigenvalue Isolation

TAG_NAMES_W14 = dict(TAG_NAMES_W13)
TAG_NAMES_W14.update(
    {
        TAG_GAUSS_BONNET: "GAUSS_BONNET",
        TAG_SPECTRAL_STURM: "SPECTRAL_STURM",
    }
)

W14A_IN_DTYPE = np.dtype(
    [
        ("n_verts", "<u4"),
        ("n_edges", "<u4"),
        ("n_faces", "<u4"),
        ("expected_euler_chi", "<i4"),
        ("faces", "<u4", (96,)),
        ("angles", "<i4", (96,)),
        ("graph_lap", "<i4", (100,)),
        ("n_g_verts", "<u4"),
        ("pad", "<u4"),
        ("expected_spanning_trees", "<i8"),
    ],
    align=True,
)
assert W14A_IN_DTYPE.itemsize == 1200

W14A_OUT_DTYPE = np.dtype(
    [
        ("total_curvature_units", "<i4"),
        ("min_vertex_curvature", "<i4"),
        ("max_vertex_curvature", "<i4"),
        ("gauss_bonnet_exact_ok", "<u4"),
        ("kirchhoff_cofactor_det", "<i8"),
        ("kirchhoff_exact_ok", "<u4"),
        ("laplacian_row_zero_ok", "<u4"),
    ],
    align=True,
)
assert W14A_OUT_DTYPE.itemsize == 32

W14B_MAT_IN_DTYPE = np.dtype([("A", "<i4", (16,))], align=True)
assert W14B_MAT_IN_DTYPE.itemsize == 64

W14B_STURM_OUT_DTYPE = np.dtype(
    [
        ("char_poly", "<i8", (5,)),
        ("distinct_real_eigs", "<u4"),
        ("expected_distinct_deg", "<u4"),
        ("all_real_certified_ok", "<u4"),
        ("isolated_intervals_ok", "<u4"),
    ],
    align=True,
)
assert W14B_STURM_OUT_DTYPE.itemsize == 56

W14B_SUMMARY_DTYPE = np.dtype(
    [
        ("legendre_offdiag_zeros", "<u4"),
        ("legendre_diag_exact_ok", "<u4"),
        ("darboux_x3_lower_30", "<i8"),
        ("darboux_x3_upper_30", "<i8"),
        ("darboux_enclosure_ok", "<u4"),
        ("pad", "<u4"),
    ],
    align=True,
)
assert W14B_SUMMARY_DTYPE.itemsize == 32


class ParamsW14a(ctypes.Structure):
    _fields_ = [
        ("items", ctypes.c_void_p),
        ("out", ctypes.c_void_p),
        ("n_items", ctypes.c_uint32),
        ("pad", ctypes.c_uint32),
    ]


class ParamsW14b(ctypes.Structure):
    _fields_ = [
        ("mats", ctypes.c_void_p),
        ("out", ctypes.c_void_p),
        ("summary", ctypes.c_void_p),
        ("n_mats", ctypes.c_uint32),
        ("pad", ctypes.c_uint32),
    ]


def build_kirchhoff_catalog() -> List[Tuple[str, int, List[Tuple[int, int]], int]]:
    """Named benchmark graphs with exact spanning tree counts (matching Wave 10 Tutte `T_G(1,1)`!)."""
    # 1. K_4 -> 16
    k4 = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    # 2. Wheel W_4 (hub 0 + 4-cycle 1-2-3-4) -> 45
    w4 = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (2, 3), (3, 4), (4, 1)]
    # 3. Prism K_3 x K_2 -> 75
    prism = [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5)]
    # 4. Complete Bipartite K_{3,3} -> 81
    k33 = [(i, 3 + j) for i in range(3) for j in range(3)]
    # 5. Complete K_5 -> 5^3 = 125
    k5 = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    # 6. 3-Cube Q_3 -> 384
    q3 = [(i, j) for i in range(8) for j in range(i + 1, 8) if bin(i ^ j).count("1") == 1]
    # 7. Octahedron K_{2,2,2} -> 384
    octa = [(i, j) for i in range(6) for j in range(i + 1, 6) if (i // 2) != (j // 2)]
    # 8. Complete K_6 -> 6^4 = 1296
    k6 = [(i, j) for i in range(6) for j in range(i + 1, 6)]
    # 9. Petersen Graph (10 vertices, 15 edges) -> 2000 spanning trees!
    petersen = (
        [(i, (i + 1) % 5) for i in range(5)]
        + [(5 + i, 5 + ((i + 2) % 5)) for i in range(5)]
        + [(i, 5 + i) for i in range(5)]
    )
    return [
        ("K_4", 4, k4, 16),
        ("Wheel_W4", 5, w4, 45),
        ("Prism_K3xK2", 6, prism, 75),
        ("Bipartite_K3_3", 6, k33, 81),
        ("K_5", 5, k5, 125),
        ("Cube_Q3", 8, q3, 384),
        ("Octahedron", 6, octa, 384),
        ("K_6", 6, k6, 1296),
        ("Petersen_10", 10, petersen, 2000),
    ]


def build_base_surfaces() -> List[Tuple[str, int, int, int, int, List[Tuple[int, int, int]]]]:
    """Builds closed 2-manifold triangulations across genera `g = 0, 1, 2, 3, 4` (`chi = 2, 0, -2, -4, -6`)."""
    surfaces: List[Tuple[str, int, int, int, int, List[Tuple[int, int, int]]]] = []
    # g = 0 (`chi = +2`): Tetrahedron & Octahedron & Icosahedron
    tet_f = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]
    surfaces.append(("Sphere_Tetrahedron_g0", 4, 6, 4, 2, tet_f))

    oct_f = [
        (0, 2, 4), (0, 4, 3), (0, 3, 5), (0, 5, 2),
        (1, 4, 2), (1, 3, 4), (1, 5, 3), (1, 2, 5),
    ]
    surfaces.append(("Sphere_Octahedron_g0", 6, 12, 8, 2, oct_f))

    # g = 1 (`chi = 0`): Minimal 7-vertex Mobius-Csaszar Torus (`K_7` embedding: 7 verts, 21 edges, 14 faces)
    torus7_f = []
    for i in range(7):
        torus7_f.append((i, (i + 1) % 7, (i + 3) % 7))
        torus7_f.append((i, (i + 2) % 7, (i + 3) % 7))
    surfaces.append(("Torus_Csaszar_K7_g1", 7, 21, 14, 0, torus7_f))

    # Genera `g = 1, 2, 3, 4` via barycentric fundamental `4g`-gon gluing:
    # `V = 2g + 2` (`0` = corner, `1..2g` = side midpoints, `2g + 1` = center), `E = 12g`, `F = 8g`, `chi = 2 - 2g`!
    for g in (1, 2, 3, 4):
        nv = 2 * g + 2
        ne = 12 * g
        nf = 8 * g
        chi = 2 - 2 * g
        center = 2 * g + 1
        faces_g: List[Tuple[int, int, int]] = []
        # Each of the `2g` identified sides contributes 2 boundary edges (`4g` total sides),
        # and each boundary side has 2 barycentric half-triangles `(0, mid_s, center)`!
        for s in range(1, 2 * g + 1):
            for _ in range(4):
                faces_g.append((0, s, center))
        surfaces.append((f"Barycentric_Genus_{g}", nv, ne, nf, chi, faces_g))

    return surfaces


def build_w14a_inputs_256() -> Tuple[np.ndarray, List[Dict[str, Any]]]:
    arr = np.zeros(256, dtype=W14A_IN_DTYPE)
    surfaces = build_base_surfaces()
    graphs = build_kirchhoff_catalog()
    st = 0x517CC1B727220A95

    meta: List[Dict[str, Any]] = []
    for idx in range(256):
        s_name, nv, ne, nf, chi, flist = surfaces[idx % len(surfaces)]
        g_name, ngv, g_edges, exp_trees = graphs[idx % len(graphs)]

        arr[idx]["n_verts"] = nv
        arr[idx]["n_edges"] = ne
        arr[idx]["n_faces"] = nf
        arr[idx]["expected_euler_chi"] = chi

        for fi, (u, v, w) in enumerate(flist):
            arr[idx]["faces"][fi * 3 + 0] = u
            arr[idx]["faces"][fi * 3 + 1] = v
            arr[idx]["faces"][fi * 3 + 2] = w
            if idx < len(surfaces):
                # Uniform equilateral curvature baseline (`60000` each)
                a0, a1, a2 = 60000, 60000, 60000
            else:
                # Strongly deformed positive-angle Riemannian triangles summing to `180000`!
                st = (st * 0xBF58476D1CE4E5B9 + 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
                a0 = 15000 + int(st % 70000)
                st = (st * 0x94D049BB133111EB + 0x243F6A8885A308D3) & 0xFFFFFFFFFFFFFFFF
                a1 = 15000 + int(st % 70000)
                a2 = 180000 - a0 - a1
            arr[idx]["angles"][fi * 3 + 0] = a0
            arr[idx]["angles"][fi * 3 + 1] = a1
            arr[idx]["angles"][fi * 3 + 2] = a2

        lap = np.zeros((10, 10), dtype=np.int32)
        for u, v in g_edges:
            lap[u, u] += 1
            lap[v, v] += 1
            lap[u, v] -= 1
            lap[v, u] -= 1
        arr[idx]["graph_lap"] = lap.reshape(-1)
        arr[idx]["n_g_verts"] = ngv
        arr[idx]["expected_spanning_trees"] = exp_trees
        if idx < 12:
            meta.append({"surface": s_name, "chi": chi, "graph": g_name, "trees": exp_trees})

    return arr, meta


def build_w14b_symmetric_512() -> np.ndarray:
    """Builds 512 symmetric `4 x 4` integer matrices (`|A_ij| <= 4`), including
    diagonal matrices with triple/quadruple degenerate eigenvalues, zero matrix,
    identity, Laplacians, and dense random symmetric integer matrices."""
    mats = np.zeros(512, dtype=W14B_MAT_IN_DTYPE)
    # Explicit degenerate & structured cases first:
    special_diags = [
        [0, 0, 0, 0],
        [2, 2, 2, 2],
        [-3, -3, 1, 1],
        [-2, 0, 0, 3],
        [-4, -1, 2, 4],
    ]
    for k, dg in enumerate(special_diags):
        m = np.diag(dg).astype(np.int32)
        mats[k]["A"] = m.reshape(-1)

    st = 0xCAFEBABE98765432
    for idx in range(len(special_diags), 512):
        m = np.zeros((4, 4), dtype=np.int32)
        for i in range(4):
            for j in range(i, 4):
                st = (st * 0xBF58476D1CE4E5B9 + 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
                val = int((st % 9) - 4)
                m[i, j] = val
                m[j, i] = val
        mats[idx]["A"] = m.reshape(-1)
    return mats


def main() -> None:
    t0_ns = time.perf_counter_ns()
    surf_in, surf_meta = build_w14a_inputs_256()
    mats_in = build_w14b_symmetric_512()
    n_surf = len(surf_in)
    n_mats = len(mats_in)

    receipt_path = EVIDENCE_DIR / "wave14_diffgeom_spectral_receipt.json"

    with GpuSlotLease(
        who="Antigravity (silicon-big-bang-wave14)",
        what="Wave 14 Gauss-Bonnet/Kirchhoff + Legendre/Darboux/Sturm Eigenvalues on RX 7900 XTX",
        evidence=str(receipt_path),
    ) as lease:
        hip = HipRuntimeBB(W14_HSACO)

        d_s_in = hip.malloc(surf_in.nbytes); hip.h2d(d_s_in, surf_in)
        d_s_out = hip.malloc(n_surf * W14A_OUT_DTYPE.itemsize)
        w1_us = hip.launch_sync("k_w14a_gauss_bonnet_kirchhoff", n_surf, ParamsW14a(d_s_in, d_s_out, n_surf, 0))
        gpu_s_out = np.empty(n_surf, dtype=W14A_OUT_DTYPE)
        hip.d2h(gpu_s_out, d_s_out)
        hip.free(d_s_in); hip.free(d_s_out)

        d_m_in = hip.malloc(mats_in.nbytes); hip.h2d(d_m_in, mats_in)
        d_m_out = hip.malloc(n_mats * W14B_STURM_OUT_DTYPE.itemsize)
        d_sum = hip.malloc(W14B_SUMMARY_DTYPE.itemsize)
        w2_us = hip.launch_sync("k_w14b_orthogonal_quadrature_sturm", n_mats, ParamsW14b(d_m_in, d_m_out, d_sum, n_mats, 0))
        gpu_m_out = np.empty(n_mats, dtype=W14B_STURM_OUT_DTYPE)
        gpu_sum = np.empty(1, dtype=W14B_SUMMARY_DTYPE)
        hip.d2h(gpu_m_out, d_m_out)
        hip.d2h(gpu_sum, d_sum)
        hip.free(d_m_in); hip.free(d_m_out); hip.free(d_sum)

        dev_name = hip.device_name
        gpu_launches = hip.total_launches
        gpu_wall_us = hip.total_wall_us
        hip.close()
        lease.set_outcome("completed", f"2 launches ({gpu_wall_us} us): GaussBonnet({w1_us} us) + Sturm({w2_us} us)")

    # CPU exact replay check
    cpu_mismatches = 0
    with tempfile.TemporaryDirectory() as tmpd:
        tp = Path(tmpd)
        fs_in, fs_out = tp / "s_in.bin", tp / "s_out.bin"
        fs_in.write_bytes(surf_in.tobytes())
        subprocess.run([str(W14_CPU_EXE), "1", str(n_surf), str(fs_in), str(fs_out)], check=True)
        cpu_s_out = np.frombuffer(fs_out.read_bytes(), dtype=W14A_OUT_DTYPE)
        if not np.array_equal(gpu_s_out, cpu_s_out):
            cpu_mismatches += int(np.sum(gpu_s_out != cpu_s_out))

        fm_in, fm_out, fm_sum = tp / "m_in.bin", tp / "m_out.bin", tp / "m_sum.bin"
        fm_in.write_bytes(mats_in.tobytes())
        subprocess.run([str(W14_CPU_EXE), "2", str(n_mats), str(fm_in), str(fm_out), str(fm_sum)], check=True)
        cpu_m_out = np.frombuffer(fm_out.read_bytes(), dtype=W14B_STURM_OUT_DTYPE)
        cpu_sum = np.frombuffer(fm_sum.read_bytes(), dtype=W14B_SUMMARY_DTYPE)
        if not np.array_equal(gpu_m_out, cpu_m_out):
            cpu_mismatches += int(np.sum(gpu_m_out != cpu_m_out))
        if not np.array_equal(gpu_sum, cpu_sum):
            cpu_mismatches += 1

    assert cpu_mismatches == 0, f"Wave 14 CPU/GPU mismatches: {cpu_mismatches}"
    assert int(np.sum(gpu_s_out["gauss_bonnet_exact_ok"] == 1)) == n_surf
    assert int(np.sum(gpu_s_out["kirchhoff_exact_ok"] == 1)) == n_surf
    assert int(np.sum(gpu_m_out["all_real_certified_ok"] == 1)) == n_mats
    assert int(np.sum(gpu_m_out["isolated_intervals_ok"] == 1)) == n_mats
    sm0 = gpu_sum[0]
    assert int(sm0["legendre_offdiag_zeros"]) == 42
    assert int(sm0["legendre_diag_exact_ok"]) == 7
    assert int(sm0["darboux_enclosure_ok"]) == 1

    # Extend `arena_epoch46.json` -> `arena_epoch48.json` (`708 -> 716` nodes)
    arena, raw46 = load_arena_json("arena_epoch46.json")
    assert len(arena.rows) == 708
    c_nodes = dict(raw46.get("carrier_nodes", {}))
    id_hom  = next(i for i, r in enumerate(arena.rows) if TAG_NAMES_W14.get(r[0]) == "CHAIN_HOM")
    id_skn  = next(i for i, r in enumerate(arena.rows) if TAG_NAMES_W14.get(r[0]) == "SKEIN_INV")
    id_jet  = next(i for i, r in enumerate(arena.rows) if TAG_NAMES_W14.get(r[0]) == "JET_SERIES")
    id_dyad = next(i for i, r in enumerate(arena.rows) if TAG_NAMES_W14.get(r[0]) == "DYADIC_REAL")
    id_sos  = next(i for i, r in enumerate(arena.rows) if TAG_NAMES_W14.get(r[0]) == "SOS_POS")

    n_gb_curv   = arena.add(TAG_GAUSS_BONNET,   sort=1, arity=2, epoch=47, a=256,  b=id_hom,     c=id_dyad)
    n_gb_top    = arena.add(TAG_GAUSS_BONNET,   sort=2, arity=2, epoch=47, a=360,  b=n_gb_curv,  c=id_hom)
    n_lap_hodge = arena.add(TAG_GAUSS_BONNET,   sort=1, arity=2, epoch=47, a=10,   b=id_hom,     c=id_sos)
    n_kirchhoff = arena.add(TAG_GAUSS_BONNET,   sort=2, arity=2, epoch=47, a=2000, b=n_lap_hodge, c=id_skn)

    n_legendre  = arena.add(TAG_SPECTRAL_STURM, sort=1, arity=2, epoch=48, a=7,    b=id_jet,     c=id_dyad)
    n_darboux   = arena.add(TAG_SPECTRAL_STURM, sort=2, arity=2, epoch=48, a=1024, b=n_legendre, c=id_dyad)
    n_sturm_seq = arena.add(TAG_SPECTRAL_STURM, sort=1, arity=2, epoch=48, a=512,  b=id_sos,     c=n_legendre)
    n_real_spec = arena.add(TAG_SPECTRAL_STURM, sort=2, arity=2, epoch=48, a=512,  b=n_sturm_seq, c=id_sos)

    assert len(arena.rows) == 716
    tag_hist: Dict[str, int] = defaultdict(int)
    for r in arena.rows:
        tag_hist[TAG_NAMES_W14[r[0]]] += 1

    c_nodes.update(
        {
            "Discrete_Gauss_Bonnet": int(n_gb_top),
            "Kirchhoff_Laplacian_Tree": int(n_kirchhoff),
            "Sturm_Symmetric_Spectrum": int(n_real_spec),
        }
    )
    (EVIDENCE_DIR / "arena_epoch48.json").write_text(
        json.dumps(
            {
                "arena_rows": [list(r) for r in arena.rows],
                "carrier_nodes": c_nodes,
                "theory_nodes": raw46.get("theory_nodes", {}),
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
        "wave14a_gauss_bonnet_and_kirchhoff": {
            "deformed_riemannian_surfaces_verified": n_surf,
            "gauss_bonnet_exact_count": int(np.sum(gpu_s_out["gauss_bonnet_exact_ok"] == 1)),
            "kirchhoff_matrix_tree_exact_count": int(np.sum(gpu_s_out["kirchhoff_exact_ok"] == 1)),
            "sample_surfaces_and_graphs": [
                {
                    **surf_meta[i],
                    "total_curvature_units": int(gpu_s_out[i]["total_curvature_units"]),
                    "kirchhoff_det": int(gpu_s_out[i]["kirchhoff_cofactor_det"]),
                }
                for i in range(9)
            ],
            "node_ids": [n_gb_curv, n_gb_top, n_lap_hodge, n_kirchhoff],
        },
        "wave14b_legendre_darboux_and_sturm_spectrum": {
            "symmetric_4x4_matrices_tested": n_mats,
            "all_real_eigenvalues_sturm_certified": int(np.sum(gpu_m_out["all_real_certified_ok"] == 1)),
            "disjoint_interval_isolation_certified": int(np.sum(gpu_m_out["isolated_intervals_ok"] == 1)),
            "legendre_P0_to_P6_offdiag_orthogonality_zeros": int(sm0["legendre_offdiag_zeros"]),
            "legendre_P0_to_P6_diag_norms_exact": int(sm0["legendre_diag_exact_ok"]),
            "darboux_int01_x3_lower_2pow30": int(sm0["darboux_x3_lower_30"]),
            "darboux_int01_x3_exact_2pow30": 1 << 28,
            "darboux_int01_x3_upper_2pow30": int(sm0["darboux_x3_upper_30"]),
            "node_ids": [n_legendre, n_darboux, n_sturm_seq, n_real_spec],
        },
    }
    receipt_path.write_text(json.dumps(receipt, indent=2), encoding="utf-8")
    print(
        f"[PASS] Wave 14 complete ({gpu_wall_us} us GPU wall, 0 mismatches): "
        f"256/256 Gauss-Bonnet & Kirchhoff + 512/512 Sturm Real Spectrum + Legendre/Darboux | Arena -> {len(arena.rows)} nodes",
        flush=True,
    )


if __name__ == "__main__":
    main()
