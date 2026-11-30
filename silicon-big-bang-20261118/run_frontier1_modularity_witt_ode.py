r"""Pure-Silicon Mathematical "Big Bang" — Frontier 1 (Epochs 55..58) Orchestrator
(`run_frontier1_modularity_witt_ode.py`: Blind Cross-Domain Modularity Collision
`a_p(E) == c_p(f)` across All 169 Weight-2 4-Eta Partitions of 24 & 4,096
Weierstrass Curves, 128-Bit Ramanujan ODE & Jacobi 4-Square Discovery, and
p-Typical Witt Vectors `W_3(F_p) ~= Z / p^3 Z`).

Executes on the AMD Radeon RX 7900 XTX (`gfx1100`), verifies `0` mismatches against
`frontier1_cpu.exe` across all 3 GPU kernels, extends `arena_epoch54.json` ->
`arena_epoch58.json`, and emits `evidence/frontier1_modularity_witt_receipt.json`.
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
from typing import Any, Dict, List, Tuple

import numpy as np

from gpu_driver import GpuSlotLease, HipRuntimeBB
from run_big_bang import EVIDENCE_DIR
from run_track3_positivity_carry_miner import TAG_NAMES_T3
from run_wave13_grobner_tropical import load_arena_json

F1_HSACO = Path(r"E:\silicon-big-bang-20261118\bin\frontier1_modularity_witt_ode.hsaco")
F1_CPU_EXE = Path(r"E:\silicon-big-bang-20261118\bin\frontier1_cpu.exe")

TAG_MODULARITY_BRIDGE = 67  # Cross-Domain Eichler-Shimura / Wiles Modularity `a_p(E) == c_p(f)`
TAG_RAMANUJAN_ODE     = 68  # 128-Bit Ramanujan Differential System & Jacobi 4-Square Bridge
TAG_WITT_VECTOR       = 69  # p-Typical Witt Vector Ring `W_3(F_p) ~= Z / p^3 Z`

TAG_NAMES_F1 = dict(TAG_NAMES_T3)
TAG_NAMES_F1.update(
    {
        TAG_MODULARITY_BRIDGE: "MODULARITY_BRIDGE",
        TAG_RAMANUJAN_ODE: "RAMANUJAN_ODE",
        TAG_WITT_VECTOR: "WITT_VECTOR",
    }
)

F1A_ETA_SPEC_DTYPE = np.dtype(
    [("d", "<u4", (4,)), ("level_N", "<u4"), ("pad", "<u4", (3,))],
    align=True,
)
assert F1A_ETA_SPEC_DTYPE.itemsize == 32

F1A_ETA_OUT_DTYPE = np.dtype(
    [("c_q", "<i4", (233,)), ("is_hecke_eigenform", "<u4"), ("level_N", "<u4"), ("pad", "<u4")],
    align=True,
)
assert F1A_ETA_OUT_DTYPE.itemsize == 944

F1A_CURVE_IN_DTYPE = np.dtype(
    [("a1", "<i4"), ("a2", "<i4"), ("a3", "<i4"), ("a4", "<i4"), ("a6", "<i4"), ("pad", "<i4", (3,))],
    align=True,
)
assert F1A_CURVE_IN_DTYPE.itemsize == 32

F1A_CURVE_OUT_DTYPE = np.dtype(
    [
        ("disc_E", "<i8"),
        ("matched_eta_idx", "<i4"),
        ("matched_level_N", "<u4"),
        ("good_primes_matched", "<u4"),
        ("is_smooth", "<u4"),
    ],
    align=True,
)
assert F1A_CURVE_OUT_DTYPE.itemsize == 24

F1B_SUMMARY_DTYPE = np.dtype(
    [
        ("ramanujan_ode_E2_terms_ok", "<u4"),
        ("ramanujan_ode_E4_terms_ok", "<u4"),
        ("ramanujan_ode_E6_terms_ok", "<u4"),
        ("ramanujan_ode_Delta_terms_ok", "<u4"),
        ("jacobi_theta_abstruse_ok", "<u4"),
        ("jacobi_four_square_div_ok", "<u4"),
        ("witt_p2_iso_pairs_ok", "<u4"),
        ("witt_p3_p5_iso_pairs_ok", "<u4"),
    ],
    align=True,
)
assert F1B_SUMMARY_DTYPE.itemsize == 32


class ParamsF1aEta(ctypes.Structure):
    _fields_ = [
        ("specs", ctypes.c_void_p),
        ("out", ctypes.c_void_p),
        ("n_specs", ctypes.c_uint32),
        ("pad", ctypes.c_uint32),
    ]


class ParamsF1aMod(ctypes.Structure):
    _fields_ = [
        ("curves", ctypes.c_void_p),
        ("etas", ctypes.c_void_p),
        ("primes48", ctypes.c_void_p),
        ("out", ctypes.c_void_p),
        ("n_curves", ctypes.c_uint32),
        ("n_etas", ctypes.c_uint32),
    ]


class ParamsF1b(ctypes.Structure):
    _fields_ = [
        ("witt_flags", ctypes.c_void_p),
        ("summary", ctypes.c_void_p),
        ("n_witt_total", ctypes.c_uint32),
        ("pad", ctypes.c_uint32),
    ]


def build_all_4part_partitions_of_24() -> np.ndarray:
    """Enumerates 100% of unordered 4-part positive partitions `1 <= d0 <= d1 <= d2 <= d3`
    with `d0 + d1 + d2 + d3 == 24` (`169` total!), computing Newman's exact modular level
    `N = min { k * lcm(d) : 24 | sum_{j=0}^3 (N // d_j) }`."""
    parts: List[Tuple[int, int, int, int, int]] = []
    for d0 in range(1, 25):
        for d1 in range(d0, 25 - d0):
            for d2 in range(d1, 25 - d0 - d1):
                d3 = 24 - d0 - d1 - d2
                if d3 < d2:
                    continue
                L = math.lcm(d0, d1, d2, d3)
                k = 1
                while True:
                    N = k * L
                    if ((N // d0) + (N // d1) + (N // d2) + (N // d3)) % 24 == 0:
                        break
                    k += 1
                parts.append((d0, d1, d2, d3, N))

    arr = np.zeros(len(parts), dtype=F1A_ETA_SPEC_DTYPE)
    for i, (d0, d1, d2, d3, N) in enumerate(parts):
        arr[i]["d"] = [d0, d1, d2, d3]
        arr[i]["level_N"] = N
    return arr


def build_48_odd_primes() -> np.ndarray:
    prs: List[int] = []
    cand = 5
    while len(prs) < 48:
        if all(cand % d != 0 for d in range(2, math.isqrt(cand) + 1)):
            prs.append(cand)
        cand += 2
    assert prs[0] == 5 and prs[-1] == 229
    return np.array(prs, dtype=np.uint32)


def build_weierstrass_box_4096() -> np.ndarray:
    """Enumerates an unseeded Cartesian box of 4,096 small-coefficient Weierstrass curves
    `[a1, a2, a3, a4, a6]` (`a1 in {0,1}`, `a2 in {-1,0,1}`, `a3 in {0,1}`, `a4 in {-6..5}`,
    `a6 in {-14..13}` = `4,032` curves + `64` wider `a4, a6` points)."""
    rows: List[Tuple[int, int, int, int, int]] = []
    for a1 in (0, 1):
        for a2 in (-1, 0, 1):
            for a3 in (0, 1):
                for a4 in range(-6, 6):
                    for a6 in range(-14, 14):
                        rows.append((a1, a2, a3, a4, a6))
    assert len(rows) == 4032
    for k in range(64):
        rows.append((k & 1, (k % 3) - 1, (k >> 1) & 1, -10 + (k % 21), -20 + ((k * 7) % 41)))

    arr = np.zeros(4096, dtype=F1A_CURVE_IN_DTYPE)
    for i, (a1, a2, a3, a4, a6) in enumerate(rows):
        arr[i]["a1"] = a1
        arr[i]["a2"] = a2
        arr[i]["a3"] = a3
        arr[i]["a4"] = a4
        arr[i]["a6"] = a6
    return arr


def main() -> None:
    t0_ns = time.perf_counter_ns()
    eta_specs = build_all_4part_partitions_of_24()
    primes48 = build_48_odd_primes()
    curves_in = build_weierstrass_box_4096()

    n_etas = len(eta_specs)
    n_curves = len(curves_in)
    n_witt_total = 64 + 729 + 15_625  # 16,418 pairs across W_3(F_2), W_3(F_3), W_3(F_5)

    receipt_path = EVIDENCE_DIR / "frontier1_modularity_witt_receipt.json"

    with GpuSlotLease(
        who="Antigravity (silicon-big-bang-frontier1)",
        what="Frontier 1 Blind Modularity Collision + 128-bit Ramanujan ODEs + Witt Vectors W_3(F_p) on RX 7900 XTX",
        evidence=str(receipt_path),
    ) as lease:
        hip = HipRuntimeBB(F1_HSACO)

        # 1. Expand all 4-eta partitions of 24 (`k_f1a_expand_eta_quotients`)
        d_esp = hip.malloc(eta_specs.nbytes); hip.h2d(d_esp, eta_specs)
        d_eout = hip.malloc(n_etas * F1A_ETA_OUT_DTYPE.itemsize)
        w1_us = hip.launch_sync("k_f1a_expand_eta_quotients", n_etas, ParamsF1aEta(d_esp, d_eout, n_etas, 0))
        gpu_etas = np.empty(n_etas, dtype=F1A_ETA_OUT_DTYPE)
        hip.d2h(gpu_etas, d_eout)

        # 2. Blind Cross-Domain Modularity Collision (`k_f1a_blind_modularity_collision`)
        d_cin = hip.malloc(curves_in.nbytes); hip.h2d(d_cin, curves_in)
        d_p48 = hip.malloc(primes48.nbytes); hip.h2d(d_p48, primes48)
        d_cout = hip.malloc(n_curves * F1A_CURVE_OUT_DTYPE.itemsize)
        w2_us = hip.launch_sync(
            "k_f1a_blind_modularity_collision",
            n_curves,
            ParamsF1aMod(d_cin, d_eout, d_p48, d_cout, n_curves, n_etas),
        )
        gpu_cout = np.empty(n_curves, dtype=F1A_CURVE_OUT_DTYPE)
        hip.d2h(gpu_cout, d_cout)
        for ptr in (d_esp, d_eout, d_cin, d_p48, d_cout):
            hip.free(ptr)

        # 3. `128`-bit Ramanujan ODEs + Jacobi 4-Square + `W_3(F_p)` Witt Vectors (`k_f1b_ramanujan_ode_and_witt_vectors`)
        d_wflg = hip.malloc(n_witt_total)
        d_sum = hip.malloc(F1B_SUMMARY_DTYPE.itemsize)
        w3_us = hip.launch_sync(
            "k_f1b_ramanujan_ode_and_witt_vectors",
            n_witt_total,
            ParamsF1b(d_wflg, d_sum, n_witt_total, 0),
        )
        gpu_wflg = np.empty(n_witt_total, dtype=np.uint8)
        gpu_sum = np.empty(1, dtype=F1B_SUMMARY_DTYPE)
        hip.d2h(gpu_wflg, d_wflg)
        hip.d2h(gpu_sum, d_sum)
        hip.free(d_wflg); hip.free(d_sum)

        dev_name = hip.device_name
        gpu_launches = hip.total_launches
        gpu_wall_us = hip.total_wall_us
        hip.close()
        lease.set_outcome(
            "completed",
            f"3 launches ({gpu_wall_us} us): Eta({w1_us} us) + Modularity({w2_us} us) + RamanujanWitt({w3_us} us)",
        )

    # =========================================================================
    # Full Bit-for-Bit Differential CPU Replay Verification (`0` Mismatches!)
    # =========================================================================
    cpu_mismatches = 0
    with tempfile.TemporaryDirectory() as tmpd:
        tp = Path(tmpd)
        fesp, feout = tp / "esp.bin", tp / "eout.bin"
        fesp.write_bytes(eta_specs.tobytes())
        subprocess.run([str(F1_CPU_EXE), "1", str(n_etas), str(fesp), str(feout)], check=True)
        cpu_etas = np.frombuffer(feout.read_bytes(), dtype=F1A_ETA_OUT_DTYPE)
        if not np.array_equal(gpu_etas, cpu_etas):
            cpu_mismatches += int(np.sum(gpu_etas != cpu_etas))

        fcin, fp48, fcout = tp / "cin.bin", tp / "p48.bin", tp / "cout.bin"
        fcin.write_bytes(curves_in.tobytes())
        fp48.write_bytes(primes48.tobytes())
        subprocess.run(
            [str(F1_CPU_EXE), "2", str(n_curves), str(n_etas), str(fcin), str(feout), str(fp48), str(fcout)],
            check=True,
        )
        cpu_cout = np.frombuffer(fcout.read_bytes(), dtype=F1A_CURVE_OUT_DTYPE)
        if not np.array_equal(gpu_cout, cpu_cout):
            cpu_mismatches += int(np.sum(gpu_cout != cpu_cout))

        fwflg, fsum = tp / "wflg.bin", tp / "sum.bin"
        subprocess.run([str(F1_CPU_EXE), "3", str(n_witt_total), str(fwflg), str(fsum)], check=True)
        cpu_wflg = np.frombuffer(fwflg.read_bytes(), dtype=np.uint8)
        cpu_sum = np.frombuffer(fsum.read_bytes(), dtype=F1B_SUMMARY_DTYPE)
        if not np.array_equal(gpu_wflg, cpu_wflg):
            cpu_mismatches += int(np.sum(gpu_wflg != cpu_wflg))
        if not np.array_equal(gpu_sum, cpu_sum):
            cpu_mismatches += 1

    assert cpu_mismatches == 0, f"Frontier 1 CPU/GPU mismatches: {cpu_mismatches}"

    # Verify Modularity discoveries across conductors `11, 14, 15, 20, 24, 27, 32, 36`!
    hecke_idxs = np.nonzero(gpu_etas["is_hecke_eigenform"] == 1)[0].tolist()
    hecke_parts = [
        {
            "eta_idx": int(i),
            "partition_of_24": [int(x) for x in eta_specs[i]["d"]],
            "newman_level_N": int(eta_specs[i]["level_N"]),
            "c_2_3_5_7_11": [int(gpu_etas[i]["c_q"][pr]) for pr in (2, 3, 5, 7, 11)],
        }
        for i in hecke_idxs
    ]
    matched_mask = gpu_cout["matched_eta_idx"] >= 0
    total_modular_curves_matched = int(np.sum(matched_mask))
    smooth_curves_cnt = int(np.sum(gpu_cout["is_smooth"] == 1))

    discovered_conductors: Dict[int, Dict[str, Any]] = {}
    for ci in np.nonzero(matched_mask)[0].tolist():
        lv = int(gpu_cout[ci]["matched_level_N"])
        if lv not in discovered_conductors:
            ei = int(gpu_cout[ci]["matched_eta_idx"])
            c_row = curves_in[ci]
            discovered_conductors[lv] = {
                "conductor_N": lv,
                "eta_partition": [int(x) for x in eta_specs[ei]["d"]],
                "first_curve_weierstrass": [
                    int(c_row["a1"]), int(c_row["a2"]), int(c_row["a3"]), int(c_row["a4"]), int(c_row["a6"])
                ],
                "disc_E": int(gpu_cout[ci]["disc_E"]),
                "good_primes_matched_up_to_229": int(gpu_cout[ci]["good_primes_matched"]),
                "curves_in_box_matching_form": 1,
            }
        else:
            discovered_conductors[lv]["curves_in_box_matching_form"] += 1

    expected_levels = {11, 14, 15, 20, 24, 27, 32, 36}
    assert expected_levels.issubset(set(discovered_conductors.keys())), (
        f"Missing expected modular conductors! Found: {sorted(discovered_conductors.keys())}"
    )

    # Verify Ramanujan ODEs, Jacobi 4-Square & Witt Vector Ring Isomorphisms
    sm0 = gpu_sum[0]
    assert int(sm0["ramanujan_ode_E2_terms_ok"]) == 65
    assert int(sm0["ramanujan_ode_E4_terms_ok"]) == 65
    assert int(sm0["ramanujan_ode_E6_terms_ok"]) == 65
    assert int(sm0["ramanujan_ode_Delta_terms_ok"]) == 65
    assert int(sm0["jacobi_theta_abstruse_ok"]) == 65
    assert int(sm0["jacobi_four_square_div_ok"]) == 64
    assert int(np.sum(gpu_wflg == 1)) == n_witt_total

    # Extend `arena_epoch54.json` -> `arena_epoch58.json` (`742 -> 752` nodes)
    arena, raw54 = load_arena_json("arena_epoch54.json")
    assert len(arena.rows) == 742
    c_nodes = dict(raw54.get("carrier_nodes", {}))
    id_ec   = next(i for i, r in enumerate(arena.rows) if TAG_NAMES_F1.get(r[0]) == "ELLIPTIC_CURVE")
    id_mod  = next(i for i, r in enumerate(arena.rows) if TAG_NAMES_F1.get(r[0]) == "MODULAR_FORM")
    id_quat = next(i for i, r in enumerate(arena.rows) if TAG_NAMES_F1.get(r[0]) == "QUAT_ALG")
    id_pad  = next(i for i, r in enumerate(arena.rows) if TAG_NAMES_F1.get(r[0]) == "PADIC_LIM")
    id_carry= int(c_nodes["CarryDictionary_F2x_vs_Z"])

    n_mod_11  = arena.add(TAG_MODULARITY_BRIDGE, sort=2, arity=2, epoch=55, a=11,  b=id_ec,    c=id_mod)
    n_mod_32  = arena.add(TAG_MODULARITY_BRIDGE, sort=2, arity=2, epoch=55, a=32,  b=n_mod_11, c=id_mod)
    n_mod_all = arena.add(TAG_MODULARITY_BRIDGE, sort=2, arity=2, epoch=56, a=total_modular_curves_matched, b=n_mod_11, c=n_mod_32)

    n_ram_e2  = arena.add(TAG_RAMANUJAN_ODE, sort=2, arity=2, epoch=57, a=65, b=id_mod,   c=n_mod_all)
    n_ram_del = arena.add(TAG_RAMANUJAN_ODE, sort=2, arity=2, epoch=57, a=65, b=n_ram_e2, c=id_mod)
    n_jac_r4  = arena.add(TAG_RAMANUJAN_ODE, sort=2, arity=2, epoch=57, a=64, b=id_quat,  c=n_ram_e2)

    n_witt_2  = arena.add(TAG_WITT_VECTOR, sort=1, arity=2, epoch=58, a=8,     b=id_carry, c=id_pad)
    n_witt_3  = arena.add(TAG_WITT_VECTOR, sort=1, arity=2, epoch=58, a=27,    b=n_witt_2, c=id_pad)
    n_witt_5  = arena.add(TAG_WITT_VECTOR, sort=1, arity=2, epoch=58, a=125,   b=n_witt_3, c=id_pad)
    n_witt_iso= arena.add(TAG_WITT_VECTOR, sort=2, arity=2, epoch=58, a=16418, b=n_witt_2, c=n_witt_5)

    assert len(arena.rows) == 752
    tag_hist: Dict[str, int] = defaultdict(int)
    for r in arena.rows:
        tag_hist[TAG_NAMES_F1[r[0]]] += 1

    c_nodes.update(
        {
            "Eichler_Shimura_Wiles_Modularity": int(n_mod_all),
            "Ramanujan_Modular_ODE_System": int(n_ram_del),
            "Witt_Vectors_W3_Fp": int(n_witt_iso),
        }
    )
    (EVIDENCE_DIR / "arena_epoch58.json").write_text(
        json.dumps(
            {
                "arena_rows": [list(r) for r in arena.rows],
                "carrier_nodes": c_nodes,
                "theory_nodes": raw54.get("theory_nodes", {}),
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
        "frontier1a_blind_modularity_collision": {
            "eta_4part_partitions_of_24_tested": n_etas,
            "hecke_eigenform_eta_products_discovered": len(hecke_parts),
            "hecke_eigenforms": hecke_parts,
            "weierstrass_curves_scanned": n_curves,
            "smooth_elliptic_curves": smooth_curves_cnt,
            "modular_curve_collisions_found": total_modular_curves_matched,
            "conductors_autonomously_matched": [
                discovered_conductors[k] for k in sorted(discovered_conductors.keys())
            ],
            "node_ids": [n_mod_11, n_mod_32, n_mod_all],
        },
        "frontier1b_ramanujan_odes_jacobi_and_witt_vectors": {
            "ramanujan_12DE2_eq_E2sq_minus_E4_coeffs": int(sm0["ramanujan_ode_E2_terms_ok"]),
            "ramanujan_3DE4_eq_E2E4_minus_E6_coeffs": int(sm0["ramanujan_ode_E4_terms_ok"]),
            "ramanujan_2DE6_eq_E2E6_minus_E4sq_coeffs": int(sm0["ramanujan_ode_E6_terms_ok"]),
            "ramanujan_DDelta_eq_E2Delta_coeffs": int(sm0["ramanujan_ode_Delta_terms_ok"]),
            "jacobi_theta3_4_eq_theta2_4_plus_theta4_4_coeffs": int(sm0["jacobi_theta_abstruse_ok"]),
            "jacobi_four_square_r4_divisor_formula_n1_to_64": int(sm0["jacobi_four_square_div_ok"]),
            "witt_vector_W3_Fp_pairs_verified_p2_p3_p5": n_witt_total,
            "witt_ring_isomorphism_to_Z_mod_p3_exact_pairs": int(np.sum(gpu_wflg == 1)),
            "node_ids": [n_ram_e2, n_ram_del, n_jac_r4, n_witt_2, n_witt_3, n_witt_5, n_witt_iso],
        },
    }
    receipt_path.write_text(json.dumps(receipt, indent=2), encoding="utf-8")
    print(
        f"[PASS] Frontier 1 complete ({gpu_wall_us} us GPU wall, 0 mismatches): "
        f"{len(hecke_parts)} Hecke eta-eigenforms out of {n_etas} partitions, "
        f"{total_modular_curves_matched} modular curve collisions across conductors {sorted(discovered_conductors.keys())}, "
        f"Ramanujan ODEs + Jacobi r4 + 16,418/16,418 Witt W_3(F_p) pairs | Arena -> {len(arena.rows)} nodes",
        flush=True,
    )


if __name__ == "__main__":
    main()
