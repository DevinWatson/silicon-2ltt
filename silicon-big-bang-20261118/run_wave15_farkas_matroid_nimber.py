r"""Pure-Silicon Mathematical "Big Bang" — Wave 15 (Epochs 49..50) Orchestrator
(`run_wave15_farkas_matroid_nimber.py`: Exact Rational Farkas LP Duality
Primal-or-Dual Certificates, Graphic/Fano Matroid Basis Exchange & Greedy
Optimality, and Pure `mex`-Synthesized Conway Nimber Field `(0..255, ^, (x))`).

Executes on the AMD Radeon RX 7900 XTX (`gfx1100`), verifies `0` mismatches against
`wave15_cpu.exe`, extends `arena_epoch48.json` -> `arena_epoch50.json`, and emits
`evidence/wave15_farkas_matroid_nimber_receipt.json` (`0` floats anywhere!).
"""

from __future__ import annotations

import ctypes
import json
import subprocess
import tempfile
import time
from collections import defaultdict
from pathlib import Path
from typing import Any, Dict, List

import numpy as np

from gpu_driver import GpuSlotLease, HipRuntimeBB
from run_big_bang import EVIDENCE_DIR
from run_wave13_grobner_tropical import load_arena_json
from run_wave14_diffgeom_spectral import TAG_NAMES_W14

W15_HSACO = Path(r"E:\silicon-big-bang-20261118\bin\wave15_farkas_matroid_nimber.hsaco")
W15_CPU_EXE = Path(r"E:\silicon-big-bang-20261118\bin\wave15_cpu.exe")

TAG_FARKAS_MATROID = 60  # Farkas LP Duality Primal-or-Dual Certificates & Matroid Greedy Exchange
TAG_CONWAY_NIMBER  = 61  # Pure `mex`-Synthesized Conway Nimber Field `(F_256)` & Sprague-Grundy

TAG_NAMES_W15 = dict(TAG_NAMES_W14)
TAG_NAMES_W15.update(
    {
        TAG_FARKAS_MATROID: "FARKAS_MATROID",
        TAG_CONWAY_NIMBER: "CONWAY_NIMBER",
    }
)

W15A_IN_DTYPE = np.dtype(
    [
        ("A", "<i4", (12,)),
        ("b", "<i4", (6,)),
        ("w_k4", "<i4", (6,)),
        ("w_fano", "<i4", (7,)),
        ("pad", "<i4"),
    ],
    align=True,
)
assert W15A_IN_DTYPE.itemsize == 128

W15A_OUT_DTYPE = np.dtype(
    [
        ("is_primal_feasible", "<u4"),
        ("is_dual_farkas_infeasible", "<u4"),
        ("primal_p0", "<i8"),
        ("primal_p1", "<i8"),
        ("primal_q", "<i8"),
        ("farkas_y", "<i8", (6,)),
        ("farkas_strong_alt_ok", "<u4"),
        ("k4_greedy_opt_ok", "<u4"),
        ("fano_greedy_opt_ok", "<u4"),
        ("matroid_exchange_ok", "<u4"),
    ],
    align=True,
)
assert W15A_OUT_DTYPE.itemsize == 96

W15B_SUMMARY_DTYPE = np.dtype(
    [
        ("mex16_matches_fermat16", "<u4"),
        ("comm_pairs_ok", "<u4"),
        ("distrib_triples_ok", "<u4"),
        ("assoc_triples_ok", "<u4"),
        ("nonzero_products_nonzero", "<u4"),
        ("fermat_pow255_eq_1_count", "<u4"),
        ("primitive_roots_order255", "<u4"),
        ("sprague_grundy_sum_ok", "<u4"),
    ],
    align=True,
)
assert W15B_SUMMARY_DTYPE.itemsize == 32


class ParamsW15a(ctypes.Structure):
    _fields_ = [
        ("items", ctypes.c_void_p),
        ("out", ctypes.c_void_p),
        ("n_items", ctypes.c_uint32),
        ("pad", ctypes.c_uint32),
    ]


class ParamsW15b(ctypes.Structure):
    _fields_ = [
        ("pair_flags", ctypes.c_void_p),
        ("summary", ctypes.c_void_p),
        ("n_pairs", ctypes.c_uint32),
        ("pad", ctypes.c_uint32),
    ]


def build_w15a_inputs_1024() -> np.ndarray:
    """Builds 1,024 integer polyhedra `A x <= b` (mix of bounded feasible polygons,
    unbounded feasible cones, parallel-slab contradictions, and 3-way triangle
    Farkas contradictions) + 1,024 matroid weight vectors."""
    arr = np.zeros(1024, dtype=W15A_IN_DTYPE)
    st = 0x243F6A8885A308D3

    for idx in range(1024):
        A = np.zeros((6, 2), dtype=np.int32)
        b = np.zeros(6, dtype=np.int32)
        mode = idx & 3
        if mode == 0:
            # Guaranteed feasible around a rational witness `(x0, x1)`
            st = (st * 0xBF58476D1CE4E5B9 + 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
            wx0 = int((st % 15) - 7)
            wx1 = int(((st >> 16) % 15) - 7)
            for i in range(6):
                st = (st * 0x94D049BB133111EB + 0x13198A2E03707344) & 0xFFFFFFFFFFFFFFFF
                a0 = int((st % 13) - 6)
                a1 = int(((st >> 12) % 13) - 6)
                if a0 == 0 and a1 == 0:
                    a0 = 1
                slack = int((st >> 24) % 9)
                A[i, 0] = a0
                A[i, 1] = a1
                b[i] = a0 * wx0 + a1 * wx1 + slack
        elif mode == 1:
            # 3-way simplex Farkas contradiction (`A_0 + A_1 + A_2 ~ 0` with negative RHS sum!)
            st = (st * 0xBF58476D1CE4E5B9 + 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
            u0 = 1 + int(st % 5)
            u1 = 1 + int((st >> 8) % 5)
            v0 = -1 - int((st >> 16) % 5)
            v1 = 1 + int((st >> 24) % 5)
            A[0] = [u0, u1]
            A[1] = [v0, v1]
            A[2] = [-(u0 + v0), -(u1 + v1)]
            b[0] = int((st >> 32) % 7) - 3
            b[1] = int((st >> 40) % 7) - 3
            b[2] = -(b[0] + b[1]) - (1 + int((st >> 48) % 6))
            for i in range(3, 6):
                st = (st * 0x94D049BB133111EB + 17) & 0xFFFFFFFFFFFFFFFF
                A[i] = [int((st % 11) - 5), int(((st >> 10) % 11) - 5)]
                b[i] = int(((st >> 20) % 21) - 5)
        else:
            # Completely unseeded random integer polyhedron `A x <= b`!
            for i in range(6):
                st = (st * 0xBF58476D1CE4E5B9 + 0x517CC1B727220A95) & 0xFFFFFFFFFFFFFFFF
                a0 = int((st % 15) - 7)
                a1 = int(((st >> 10) % 15) - 7)
                if a0 == 0 and a1 == 0:
                    a1 = 1
                A[i] = [a0, a1]
                b[i] = int(((st >> 20) % 31) - 12)

        arr[idx]["A"] = A.reshape(-1)
        arr[idx]["b"] = b

        for e in range(6):
            st = (st * 0x94D049BB133111EB + 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
            arr[idx]["w_k4"][e] = int((st % 201) - 50)
        for e in range(7):
            st = (st * 0xBF58476D1CE4E5B9 + 0x243F6A8885A308D3) & 0xFFFFFFFFFFFFFFFF
            arr[idx]["w_fano"][e] = int((st % 201) - 50)

    return arr


def main() -> None:
    t0_ns = time.perf_counter_ns()
    poly_in = build_w15a_inputs_1024()
    n_poly = len(poly_in)
    n_nim_pairs = 65_536

    receipt_path = EVIDENCE_DIR / "wave15_farkas_matroid_nimber_receipt.json"

    with GpuSlotLease(
        who="Antigravity (silicon-big-bang-wave15)",
        what="Wave 15 Farkas LP Duality/Matroids + Conway Nimber Field F_256 on RX 7900 XTX",
        evidence=str(receipt_path),
    ) as lease:
        hip = HipRuntimeBB(W15_HSACO)

        d_p_in = hip.malloc(poly_in.nbytes); hip.h2d(d_p_in, poly_in)
        d_p_out = hip.malloc(n_poly * W15A_OUT_DTYPE.itemsize)
        w1_us = hip.launch_sync("k_w15a_farkas_duality_matroids", n_poly, ParamsW15a(d_p_in, d_p_out, n_poly, 0))
        gpu_p_out = np.empty(n_poly, dtype=W15A_OUT_DTYPE)
        hip.d2h(gpu_p_out, d_p_out)
        hip.free(d_p_in); hip.free(d_p_out)

        d_flg = hip.malloc(n_nim_pairs)
        d_sum = hip.malloc(W15B_SUMMARY_DTYPE.itemsize)
        w2_us = hip.launch_sync("k_w15b_conway_nimber_field", n_nim_pairs, ParamsW15b(d_flg, d_sum, n_nim_pairs, 0))
        gpu_flg = np.empty(n_nim_pairs, dtype=np.uint8)
        gpu_sum = np.empty(1, dtype=W15B_SUMMARY_DTYPE)
        hip.d2h(gpu_flg, d_flg)
        hip.d2h(gpu_sum, d_sum)
        hip.free(d_flg); hip.free(d_sum)

        dev_name = hip.device_name
        gpu_launches = hip.total_launches
        gpu_wall_us = hip.total_wall_us
        hip.close()
        lease.set_outcome("completed", f"2 launches ({gpu_wall_us} us): Farkas/Matroid({w1_us} us) + Nimber({w2_us} us)")

    # CPU exact replay check
    cpu_mismatches = 0
    with tempfile.TemporaryDirectory() as tmpd:
        tp = Path(tmpd)
        fp_in, fp_out = tp / "p_in.bin", tp / "p_out.bin"
        fp_in.write_bytes(poly_in.tobytes())
        subprocess.run([str(W15_CPU_EXE), "1", str(n_poly), str(fp_in), str(fp_out)], check=True)
        cpu_p_out = np.frombuffer(fp_out.read_bytes(), dtype=W15A_OUT_DTYPE)
        if not np.array_equal(gpu_p_out, cpu_p_out):
            cpu_mismatches += int(np.sum(gpu_p_out != cpu_p_out))

        fn_flg, fn_sum = tp / "n_flg.bin", tp / "n_sum.bin"
        subprocess.run([str(W15_CPU_EXE), "2", str(n_nim_pairs), str(fn_flg), str(fn_sum)], check=True)
        cpu_flg = np.frombuffer(fn_flg.read_bytes(), dtype=np.uint8)
        cpu_sum = np.frombuffer(fn_sum.read_bytes(), dtype=W15B_SUMMARY_DTYPE)
        if not np.array_equal(gpu_flg, cpu_flg):
            cpu_mismatches += int(np.sum(gpu_flg != cpu_flg))
        if not np.array_equal(gpu_sum, cpu_sum):
            cpu_mismatches += 1

    assert cpu_mismatches == 0, f"Wave 15 CPU/GPU mismatches: {cpu_mismatches}"
    assert int(np.sum(gpu_p_out["farkas_strong_alt_ok"] == 1)) == n_poly, (
        f"Farkas strong alternative count = {int(np.sum(gpu_p_out['farkas_strong_alt_ok'] == 1))} / {n_poly}"
    )
    assert int(np.sum(gpu_p_out["k4_greedy_opt_ok"] == 1)) == n_poly
    assert int(np.sum(gpu_p_out["fano_greedy_opt_ok"] == 1)) == n_poly
    assert int(gpu_p_out[0]["matroid_exchange_ok"]) == 1

    assert int(np.sum(gpu_flg == 15)) == n_nim_pairs
    sm0 = gpu_sum[0]
    assert int(sm0["mex16_matches_fermat16"]) == 256
    assert int(sm0["fermat_pow255_eq_1_count"]) == 255
    assert int(sm0["primitive_roots_order255"]) == 128
    assert int(sm0["sprague_grundy_sum_ok"]) == 1

    feasible_cnt = int(np.sum(gpu_p_out["is_primal_feasible"] == 1))
    infeasible_cnt = int(np.sum(gpu_p_out["is_dual_farkas_infeasible"] == 1))
    assert feasible_cnt + infeasible_cnt == n_poly and feasible_cnt > 200 and infeasible_cnt > 200

    # Extend `arena_epoch48.json` -> `arena_epoch50.json` (`716 -> 724` nodes)
    arena, raw48 = load_arena_json("arena_epoch48.json")
    assert len(arena.rows) == 716
    c_nodes = dict(raw48.get("carrier_nodes", {}))
    id_sos  = next(i for i, r in enumerate(arena.rows) if TAG_NAMES_W15.get(r[0]) == "SOS_POS")
    id_code = next(i for i, r in enumerate(arena.rows) if TAG_NAMES_W15.get(r[0]) == "LINEAR_CODE")
    id_proj = next(i for i, r in enumerate(arena.rows) if TAG_NAMES_W15.get(r[0]) == "PROJ_SPACE")
    id_xor  = 264  # Epoch-4 carry-less XOR node

    n_farkas_pr = arena.add(TAG_FARKAS_MATROID, sort=1, arity=2, epoch=49, a=feasible_cnt,   b=id_sos,      c=id_proj)
    n_farkas_du = arena.add(TAG_FARKAS_MATROID, sort=2, arity=2, epoch=49, a=infeasible_cnt, b=n_farkas_pr, c=id_sos)
    n_mat_k4    = arena.add(TAG_FARKAS_MATROID, sort=1, arity=2, epoch=49, a=16,             b=id_code,     c=id_proj)
    n_mat_fano  = arena.add(TAG_FARKAS_MATROID, sort=2, arity=2, epoch=49, a=28,             b=n_mat_k4,    c=id_code)

    n_nim_add   = arena.add(TAG_CONWAY_NIMBER,  sort=1, arity=2, epoch=50, a=256,   b=id_xor,    c=id_code)
    n_nim_mul   = arena.add(TAG_CONWAY_NIMBER,  sort=1, arity=2, epoch=50, a=65536, b=n_nim_add, c=id_xor)
    n_nim_field = arena.add(TAG_CONWAY_NIMBER,  sort=2, arity=2, epoch=50, a=128,   b=n_nim_mul, c=n_nim_add)
    n_sg_thm    = arena.add(TAG_CONWAY_NIMBER,  sort=2, arity=2, epoch=50, a=256,   b=n_nim_add, c=n_nim_field)

    assert len(arena.rows) == 724
    tag_hist: Dict[str, int] = defaultdict(int)
    for r in arena.rows:
        tag_hist[TAG_NAMES_W15[r[0]]] += 1

    c_nodes.update(
        {
            "Farkas_LP_Strong_Duality": int(n_farkas_du),
            "Matroid_Fano_F7": int(n_mat_fano),
            "Conway_Nimber_Field_F256": int(n_nim_field),
        }
    )
    (EVIDENCE_DIR / "arena_epoch50.json").write_text(
        json.dumps(
            {
                "arena_rows": [list(r) for r in arena.rows],
                "carrier_nodes": c_nodes,
                "theory_nodes": raw48.get("theory_nodes", {}),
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
        "wave15a_farkas_duality_and_matroids": {
            "polyhedra_tested": n_poly,
            "primal_feasible_certified": feasible_cnt,
            "dual_farkas_infeasible_certified": infeasible_cnt,
            "strong_alternative_zero_duality_gap_count": int(np.sum(gpu_p_out["farkas_strong_alt_ok"] == 1)),
            "graphic_matroid_K4_greedy_optimal": int(np.sum(gpu_p_out["k4_greedy_opt_ok"] == 1)),
            "binary_fano_matroid_F7_greedy_optimal": int(np.sum(gpu_p_out["fano_greedy_opt_ok"] == 1)),
            "fano_F7_steinitz_basis_exchange_verified": True,
            "node_ids": [n_farkas_pr, n_farkas_du, n_mat_k4, n_mat_fano],
        },
        "wave15b_conway_nimber_field_and_sprague_grundy": {
            "pairs_verified_in_F256": n_nim_pairs,
            "literal_mex16_matches_fermat16": int(sm0["mex16_matches_fermat16"]),
            "field_axioms_comm_distrib_assoc_no_zero_divisors_pairs": int(np.sum(gpu_flg == 15)),
            "fermat_pow255_eq_1_units": int(sm0["fermat_pow255_eq_1_count"]),
            "primitive_roots_of_order_255": int(sm0["primitive_roots_order255"]),
            "sprague_grundy_2d_mex_eq_xor": True,
            "node_ids": [n_nim_add, n_nim_mul, n_nim_field, n_sg_thm],
        },
    }
    receipt_path.write_text(json.dumps(receipt, indent=2), encoding="utf-8")
    print(
        f"[PASS] Wave 15 complete ({gpu_wall_us} us GPU wall, 0 mismatches): "
        f"1024/1024 Farkas Duality ({feasible_cnt} primal + {infeasible_cnt} dual, 0 gap) + Matroids + Nimber F_256 (128 prim roots) | Arena -> {len(arena.rows)} nodes",
        flush=True,
    )


if __name__ == "__main__":
    main()
