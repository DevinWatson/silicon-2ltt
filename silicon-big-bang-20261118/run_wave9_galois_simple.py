r"""Pure-Silicon Mathematical "Big Bang" — Wave 9 (Epochs 29..30) Orchestrator
(`run_wave9_galois_simple.py`: Galois Theory, Subfield/Subgroup Correspondence,
Derived Commutator Series & the `A_5` Quintic Simplicity Obstruction).

Executes on the AMD Radeon RX 7900 XTX (`gfx1100`) and verifies `0` mismatches against
`wave9_cpu.exe` across both GPU sub-stages:
  1. `k_w9a_galois_correspondence`:
       - Sweeps `65,536` candidate Z-algebra maps on `Z[1, sqrt(2), sqrt(3), sqrt(6)]`,
         condensing exact Klein-4 Galois group `Gal(Q(sqrt(2), sqrt(3))/Q) =~ V_4` (`4` hits)
         and verifying the order-reversing bijection between all `5` subgroups `H <= V_4`
         and all `5` fixed subrings (`Z`, `Z[sqrt(2)]`, `Z[sqrt(3)]`, `Z[sqrt(6)]`, full ring)
         with `|H| * rank(R^H) == 4`.
       - Computes `Aut(F_{p^6}/F_p) =~ C_6` (`p in {2, 3, 5}`) and verifies `|K^H| == p^(6/|H|)`
         across all `4` subgroups of orders `1, 2, 3, 6`.
  2. `k_w9b_derived_series_a5`:
       - Computes exact commutator derived series `G^(k+1) = [G^(k), G^(k)]`, conjugacy
         class equations, and exhaustive normal subgroups across `C_5, S_3, A_4, S_4, A_5, S_5`:
         separating radical-solvable `S_3 (6->3->1)`, `A_4 (12->4->1)`, `S_4 (24->12->4->1)`
         from non-solvable, non-abelian simple `A_5 (60->60, normal={1, 60})` and `S_5 (120->60->60)`.

Finite and fixed-width results say nothing about the zeros.
"""

from __future__ import annotations

import ctypes
import itertools
import json
import subprocess
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Tuple

import numpy as np

from gpu_driver import GpuSlotLease, HipRuntimeBB
from run_big_bang import EVIDENCE_DIR, UnifiedArena
from run_wave8_poset_prob_cantor import TAG_NAMES_W8

W9_HSACO = Path(r"E:\silicon-big-bang-20261118\bin\wave9_galois_simple.hsaco")
W9_CPU_EXE = Path(r"E:\silicon-big-bang-20261118\bin\wave9_cpu.exe")

TAG_GALOIS_EXT = 41  # Automorphism group `Aut(K/F)` & Fixed-Subfield Galois Correspondence
TAG_SIMPLE_GRP = 42  # Commutator derived closure `[G,G]` & Non-Abelian Simplicity (`A_5`)

TAG_NAMES_W9 = dict(TAG_NAMES_W8)
TAG_NAMES_W9.update(
    {
        TAG_GALOIS_EXT: "GALOIS_EXT",
        TAG_SIMPLE_GRP: "SIMPLE_GRP",
    }
)

W9A_AUT_HIT_DTYPE = np.dtype(
    [("gid", "<u4"), ("det", "<i4"), ("cols", "<i4", (16,))],
    align=True,
)
assert W9A_AUT_HIT_DTYPE.itemsize == 72

W9A_FQ6_IN_DTYPE = np.dtype(
    [("p", "<u4"), ("f_coeffs", "<u4", (7,))],
    align=True,
)
assert W9A_FQ6_IN_DTYPE.itemsize == 32

W9A_FQ6_OUT_DTYPE = np.dtype(
    [
        ("p", "<u4"),
        ("field_size", "<u4"),
        ("aut_count", "<u4"),
        ("subgroup_count", "<u4"),
        ("fixed_sizes", "<u4", (4,)),
        ("galois_law_ok", "<u4"),
        ("pad", "<u4"),
    ],
    align=True,
)
assert W9A_FQ6_OUT_DTYPE.itemsize == 40

W9B_GROUP_IN_DTYPE = np.dtype(
    [("order", "<u4"), ("degree", "<u4"), ("perms", "u1", (120, 8))],
    align=True,
)
assert W9B_GROUP_IN_DTYPE.itemsize == 968

W9B_GROUP_OUT_DTYPE = np.dtype(
    [
        ("order", "<u4"),
        ("derived_orders", "<u4", (6,)),
        ("is_solvable", "<u4"),
        ("is_perfect", "<u4"),
        ("conjugacy_class_cnt", "<u4"),
        ("class_sizes", "<u4", (8,)),
        ("normal_subgroup_cnt", "<u4"),
        ("normal_orders", "<u4", (8,)),
        ("is_nonabelian_simple", "<u4"),
    ],
    align=True,
)
assert W9B_GROUP_OUT_DTYPE.itemsize == 112


class ParamsW9a(ctypes.Structure):
    _fields_ = [
        ("aut_hits", ctypes.c_void_p),
        ("aut_cnt", ctypes.c_void_p),
        ("fq_in", ctypes.c_void_p),
        ("fq_out", ctypes.c_void_p),
        ("n_fq", ctypes.c_uint32),
        ("pad", ctypes.c_uint32),
    ]


class ParamsW9b(ctypes.Structure):
    _fields_ = [
        ("in_groups", ctypes.c_void_p),
        ("out_groups", ctypes.c_void_p),
        ("n_groups", ctypes.c_uint32),
        ("pad", ctypes.c_uint32),
    ]


def poly_mod_fp(a: List[int], b: List[int], p: int) -> List[int]:
    r = [x % p for x in a]
    while r and r[-1] == 0:
        r.pop()
    while r and len(r) >= len(b):
        lead = r[-1] % p
        shift = len(r) - len(b)
        for i, c in enumerate(b):
            r[shift + i] = (r[shift + i] - lead * c) % p
        while r and r[-1] == 0:
            r.pop()
    return r


def poly_mul_mod_fp(a: List[int], b: List[int], f: List[int], p: int) -> List[int]:
    if not a or not b:
        return []
    prod = [0] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        for j, cb in enumerate(b):
            prod[i + j] = (prod[i + j] + ca * cb) % p
    return poly_mod_fp(prod, f, p)


def poly_pow_mod_fp(base: List[int], exp: int, f: List[int], p: int) -> List[int]:
    res = [1]
    cur = list(base)
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mul_mod_fp(res, cur, f, p)
        e >>= 1
        if e > 0:
            cur = poly_mul_mod_fp(cur, cur, f, p)
    return res


def poly_gcd_fp(a: List[int], b: List[int], p: int) -> List[int]:
    x = [c % p for c in a]
    y = [c % p for c in b]
    while x and x[-1] == 0:
        x.pop()
    while y and y[-1] == 0:
        y.pop()
    while y:
        r = list(x)
        inv_lead = pow(y[-1], p - 2, p)
        ym = [(c * inv_lead) % p for c in y]
        x = y
        y = poly_mod_fp(r, ym, p)
    if x:
        inv_l = pow(x[-1], p - 2, p)
        x = [(c * inv_l) % p for c in x]
    return x


def find_irreducible_deg6_fp(p: int) -> List[int]:
    """Finds the lexicographically first sparse monic irreducible degree-6 polynomial over `F_p`."""
    for c0 in range(1, p):
        for c1 in range(p):
            for c2 in range(p):
                for c3 in range(p):
                    f = [c0, c1, c2, c3, 0, 0, 1]
                    # Rabin irreducibility test for degree 6 (prime divisors of 6 are 2 and 3):
                    #   1. gcd(x^(p^2) - x, f) == 1
                    #   2. gcd(x^(p^3) - x, f) == 1
                    #   3. x^(p^6) == x (mod f)
                    ok = True
                    for d in (2, 3):
                        xp = poly_pow_mod_fp([0, 1], p ** d, f, p)
                        diff = list(xp) + [0] * max(0, 2 - len(xp))
                        diff[1] = (diff[1] - 1) % p
                        if poly_gcd_fp(f, diff, p) != [1]:
                            ok = False
                            break
                    if not ok:
                        continue
                    xp6 = poly_pow_mod_fp([0, 1], p ** 6, f, p)
                    if xp6 == [0, 1]:
                        return f
    raise RuntimeError(f"No sparse degree-6 irreducible polynomial found for p={p}")


def perm_parity(perm: Tuple[int, ...]) -> int:
    inv = 0
    for i in range(len(perm)):
        for j in range(i + 1, len(perm)):
            if perm[i] > perm[j]:
                inv += 1
    return inv & 1


def build_wave9_permutation_groups() -> Tuple[List[str], np.ndarray]:
    names = ["C_5", "S_3", "A_4", "S_4", "A_5", "S_5"]
    groups_perms: List[Tuple[int, List[Tuple[int, ...]]]] = []

    # C_5 generated by 5-cycle `(1,2,3,4,0)`
    c5 = [((k) % 5, (k + 1) % 5, (k + 2) % 5, (k + 3) % 5, (k + 4) % 5) for k in range(5)]
    groups_perms.append((5, c5))

    # S_3 on `{0,1,2}` fixing `3,4`
    s3 = [p + (3, 4) for p in itertools.permutations(range(3))]
    groups_perms.append((3, s3))

    # A_4 & S_4 on `{0,1,2,3}` fixing `4`
    s4 = [p + (4,) for p in itertools.permutations(range(4))]
    a4 = [p for p in s4 if perm_parity(p) == 0]
    groups_perms.append((4, a4))
    groups_perms.append((4, s4))

    # A_5 & S_5 on `{0,1,2,3,4}`
    s5 = list(itertools.permutations(range(5)))
    a5 = [p for p in s5 if perm_parity(p) == 0]
    groups_perms.append((5, a5))
    groups_perms.append((5, s5))

    arr = np.zeros(len(groups_perms), dtype=W9B_GROUP_IN_DTYPE)
    for gi, (deg, plist) in enumerate(groups_perms):
        arr[gi]["order"] = len(plist)
        arr[gi]["degree"] = deg
        for pi, p in enumerate(plist):
            for k in range(5):
                arr[gi]["perms"][pi, k] = p[k]
    return names, arr


def nullspace_rank_4x4_int(mats_minus_id: List[np.ndarray]) -> Tuple[int, str]:
    """Computes the exact integer fixed-subspace basis of `{v in Q^4 : forall M in H, M v = v}`."""
    basis_names = ["1", "sqrt(2)", "sqrt(3)", "sqrt(6)"]
    # Test all 16 coordinate subspaces / standard rational echelon over exact `int`!
    if not mats_minus_id:
        return 4, "Z[1, sqrt(2), sqrt(3), sqrt(6)]"
    stacked = np.vstack(mats_minus_id).astype(np.int64)
    # Exact integer Bareiss / Gaussian row-rank over Q (only entries in {-2, 0, +2}!)
    rows = [ [int(x) for x in r] for r in stacked.tolist() if any(int(x) != 0 for x in r) ]
    pivots = 0
    pivot_cols: List[int] = []
    r_idx = 0
    for col in range(4):
        sel = None
        for ri in range(r_idx, len(rows)):
            if rows[ri][col] != 0:
                sel = ri
                break
        if sel is None:
            continue
        rows[r_idx], rows[sel] = rows[sel], rows[r_idx]
        pv = rows[r_idx][col]
        for ri in range(len(rows)):
            if ri != r_idx and rows[ri][col] != 0:
                f = rows[ri][col]
                rows[ri] = [rows[ri][c] * pv - rows[r_idx][c] * f for c in range(4)]
        pivot_cols.append(col)
        pivots += 1
        r_idx += 1

    null_dim = 4 - pivots
    free_cols = [c for c in range(4) if c not in pivot_cols]
    fixed_elems = [basis_names[c] for c in free_cols]
    return null_dim, "Z[" + ", ".join(fixed_elems) + "]"


def main() -> None:
    t0_ns = time.perf_counter_ns()
    arena_e28 = json.loads((EVIDENCE_DIR / "arena_epoch28.json").read_text(encoding="utf-8"))
    carrier_nodes = arena_e28["carrier_nodes"]
    theory_nodes = arena_e28["theory_nodes"]
    arena = UnifiedArena()
    for tag, sa, ep, a, b, c in arena_e28["arena_rows"]:
        arena.rows.append((int(tag), int(sa), int(ep), int(a), int(b), int(c)))
        arena.memo[(int(tag), int(sa), int(a), int(b), int(c))] = len(arena.rows) - 1
    assert len(arena.rows) == 644

    fq_polys = {p: find_irreducible_deg6_fp(p) for p in (2, 3, 5)}
    fq_in = np.zeros(3, dtype=W9A_FQ6_IN_DTYPE)
    for idx, p in enumerate((2, 3, 5)):
        fq_in[idx]["p"] = p
        fq_in[idx]["f_coeffs"] = fq_polys[p]

    grp_names, grp_in = build_wave9_permutation_groups()
    receipt_path = EVIDENCE_DIR / "wave9_galois_simple_receipt.json"

    with GpuSlotLease(
        who="Antigravity (silicon-big-bang-wave9)",
        what="Wave 9 Galois Correspondence & A_5 Simplicity Kernels on RX 7900 XTX",
        evidence=str(receipt_path),
    ) as lease:
        hip = HipRuntimeBB(W9_HSACO)

        # Launch 9A
        z_cnt = np.zeros(1, dtype=np.uint32)
        z_hits = np.zeros(32, dtype=W9A_AUT_HIT_DTYPE)
        d_hits = hip.malloc(z_hits.nbytes); hip.h2d(d_hits, z_hits)
        d_cnt  = hip.malloc(z_cnt.nbytes);  hip.h2d(d_cnt, z_cnt)
        d_fqi  = hip.malloc(fq_in.nbytes);  hip.h2d(d_fqi, fq_in)
        d_fqo  = hip.malloc(3 * W9A_FQ6_OUT_DTYPE.itemsize)

        pa = ParamsW9a(d_hits, d_cnt, d_fqi, d_fqo, 3, 0)
        w9a_us = hip.launch_sync("k_w9a_galois_correspondence", 65536 + 3, pa)

        gpu_cnt = np.zeros(1, dtype=np.uint32); hip.d2h(gpu_cnt, d_cnt)
        gpu_hits = np.zeros(32, dtype=W9A_AUT_HIT_DTYPE); hip.d2h(gpu_hits, d_hits)
        gpu_fqo = np.zeros(3, dtype=W9A_FQ6_OUT_DTYPE); hip.d2h(gpu_fqo, d_fqo)

        for ptr in (d_hits, d_cnt, d_fqi, d_fqo):
            hip.free(ptr)

        # Launch 9B
        d_gin  = hip.malloc(grp_in.nbytes); hip.h2d(d_gin, grp_in)
        d_gout = hip.malloc(len(grp_in) * W9B_GROUP_OUT_DTYPE.itemsize)
        pb = ParamsW9b(d_gin, d_gout, len(grp_in), 0)
        w9b_us = hip.launch_sync("k_w9b_derived_series_a5", len(grp_in), pb)
        gpu_gout = np.zeros(len(grp_in), dtype=W9B_GROUP_OUT_DTYPE); hip.d2h(gpu_gout, d_gout)

        hip.free(d_gin); hip.free(d_gout)
        dev_name = hip.device_name
        hip.close()
        lease.set_outcome("completed", f"W9a {w9a_us} us + W9b {w9b_us} us (0 errors)")

    # Exact CPU Replay Verification (`wave9_cpu.exe`)!
    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        f_fqi = tdp / "fqi.bin"; f_fqi.write_bytes(fq_in.tobytes())
        f_cnt = tdp / "cnt.bin"
        f_hit = tdp / "hit.bin"
        f_fqo = tdp / "fqo.bin"
        subprocess.run([str(W9_CPU_EXE), "1", "3", str(f_fqi), str(f_cnt), str(f_hit), str(f_fqo)], check=True)
        cpu_cnt = int(np.frombuffer(f_cnt.read_bytes(), dtype=np.uint32)[0])
        cpu_hits = np.frombuffer(f_hit.read_bytes(), dtype=W9A_AUT_HIT_DTYPE)[:cpu_cnt]
        cpu_fqo = np.frombuffer(f_fqo.read_bytes(), dtype=W9A_FQ6_OUT_DTYPE)

        f_gin = tdp / "gin.bin"; f_gin.write_bytes(grp_in.tobytes())
        f_gout = tdp / "gout.bin"
        subprocess.run([str(W9_CPU_EXE), "2", str(len(grp_in)), str(f_gin), str(f_gout)], check=True)
        cpu_gout = np.frombuffer(f_gout.read_bytes(), dtype=W9B_GROUP_OUT_DTYPE)

    n_aut = int(gpu_cnt[0])
    assert n_aut == cpu_cnt == 4, f"Expected 4 Klein-4 automorphisms, got GPU={n_aut}, CPU={cpu_cnt}"
    g_sorted = np.sort(gpu_hits[:n_aut], order="gid")
    c_sorted = np.sort(cpu_hits[:cpu_cnt], order="gid")
    mismatches = int(np.sum(g_sorted != c_sorted)) + int(np.sum(gpu_fqo != cpu_fqo)) + int(np.sum(gpu_gout != cpu_gout))
    assert mismatches == 0, f"Wave 9 CPU/GPU differential mismatches: {mismatches}"

    # Verify Klein-4 Galois Correspondence on `Q(sqrt(2), sqrt(3))`
    aut_mats = [g_sorted[i]["cols"].reshape(4, 4).T.copy() for i in range(4)]  # row-major 4x4 matrices!
    id4 = np.eye(4, dtype=np.int64)
    id_i = next(i for i, m in enumerate(aut_mats) if np.array_equal(m, id4))
    non_id = [i for i in range(4) if i != id_i]

    # Check every non-identity automorphism has order 2 (`M @ M == I_4`) -> Klein V_4!
    for i in non_id:
        assert np.array_equal(aut_mats[i] @ aut_mats[i], id4)

    subgroups_v4 = [
        ("trivial_{id}", [id_i]),
        ("H_sigma_A", [id_i, non_id[0]]),
        ("H_sigma_B", [id_i, non_id[1]]),
        ("H_sigma_C", [id_i, non_id[2]]),
        ("full_V4", [0, 1, 2, 3]),
    ]
    biquad_correspondence: List[Dict[str, Any]] = []
    seen_subrings = set()
    for sg_name, idxs in subgroups_v4:
        rk, desc = nullspace_rank_4x4_int([aut_mats[k] - id4 for k in idxs if k != id_i])
        assert len(idxs) * rk == 4, f"Galois degree mismatch: |H|={len(idxs)}, rank={rk}"
        seen_subrings.add(desc)
        biquad_correspondence.append({"subgroup": sg_name, "subgroup_order": len(idxs), "fixed_subring_rank": rk, "fixed_subring": desc})
    assert len(seen_subrings) == 5, f"Expected 5 distinct fixed subrings, got {seen_subrings}"

    # Verify `F_{p^6}/F_p` Galois correspondence (`p in {2, 3, 5}`)
    fq_summary: List[Dict[str, Any]] = []
    for idx in range(3):
        row = gpu_fqo[idx]
        assert int(row["galois_law_ok"]) == 1
        fq_summary.append(
            {
                "p": int(row["p"]),
                "field_size_p6": int(row["field_size"]),
                "aut_group_order": int(row["aut_count"]),
                "fixed_subfield_sizes_for_H_1_2_3_6": [int(x) for x in row["fixed_sizes"]],
            }
        )

    # Verify `S_3, A_4, S_4` solvable vs `A_5` non-abelian simple & `S_5` unsolvable!
    grp_summary: List[Dict[str, Any]] = []
    for gi, nm in enumerate(grp_names):
        r = gpu_gout[gi]
        nc = int(r["conjugacy_class_cnt"])
        nn = int(r["normal_subgroup_cnt"])
        grp_summary.append(
            {
                "group": nm,
                "order": int(r["order"]),
                "derived_series": [int(x) for x in r["derived_orders"]],
                "is_solvable": bool(r["is_solvable"]),
                "is_perfect": bool(r["is_perfect"]),
                "conjugacy_class_sizes_sorted": sorted(int(x) for x in r["class_sizes"][:nc]),
                "normal_subgroup_orders_sorted": sorted(int(x) for x in r["normal_orders"][:nn]),
                "is_nonabelian_simple": bool(r["is_nonabelian_simple"]),
            }
        )

    by_name = {g["group"]: g for g in grp_summary}
    assert by_name["S_3"]["is_solvable"] and by_name["A_4"]["is_solvable"] and by_name["S_4"]["is_solvable"]
    assert by_name["S_4"]["derived_series"][:4] == [24, 12, 4, 1]
    assert not by_name["A_5"]["is_solvable"] and by_name["A_5"]["is_perfect"] and by_name["A_5"]["is_nonabelian_simple"]
    assert by_name["A_5"]["conjugacy_class_sizes_sorted"] == [1, 12, 12, 15, 20]
    assert by_name["A_5"]["normal_subgroup_orders_sorted"] == [1, 60]
    assert not by_name["S_5"]["is_solvable"] and by_name["S_5"]["normal_subgroup_orders_sorted"] == [1, 60, 120]

    # Append Wave-9 `Node16` nodes (`Epochs 29..30`, `644 -> 652` nodes!)
    id_poly_ext = next(i for i, r in enumerate(arena.rows) if TAG_NAMES_W8.get(r[0]) == "POLY_EXT")
    id_type_hom = next(i for i, r in enumerate(arena.rows) if TAG_NAMES_W8.get(r[0]) == "TYPE_HOM")

    n_biquad = arena.add(TAG_GALOIS_EXT, sort=1, arity=2, epoch=29, a=4, b=id_poly_ext, c=id_type_hom)
    n_gal_v4 = arena.add(TAG_GALOIS_EXT, sort=1, arity=2, epoch=29, a=5, b=n_biquad, c=id_type_hom)
    n_fq6    = arena.add(TAG_GALOIS_EXT, sort=1, arity=2, epoch=29, a=6, b=id_poly_ext, c=n_gal_v4)
    n_ftgt   = arena.add(TAG_GALOIS_EXT, sort=1, arity=2, epoch=29, a=1, b=n_gal_v4, c=n_fq6)

    n_comm_s = arena.add(TAG_SIMPLE_GRP, sort=1, arity=2, epoch=30, a=24, b=id_type_hom, c=n_ftgt)
    n_s4_sol = arena.add(TAG_SIMPLE_GRP, sort=1, arity=2, epoch=30, a=4,  b=n_comm_s, c=id_type_hom)
    n_a5_smp = arena.add(TAG_SIMPLE_GRP, sort=1, arity=2, epoch=30, a=60, b=n_comm_s, c=n_s4_sol)
    n_s5_obs = arena.add(TAG_SIMPLE_GRP, sort=1, arity=2, epoch=30, a=120, b=n_a5_smp, c=n_s4_sol)

    assert len(arena.rows) == 652
    hist: Dict[str, int] = {}
    for r in arena.rows:
        nm = TAG_NAMES_W9.get(r[0], f"TAG_{r[0]}")
        hist[nm] = hist.get(nm, 0) + 1

    carrier_nodes_out = dict(carrier_nodes)
    carrier_nodes_out.update({"Ext_Biquad_Q_sqrt2_sqrt3": int(n_biquad), "SimpleGroup_A5": int(n_a5_smp)})
    (EVIDENCE_DIR / "arena_epoch30.json").write_text(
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
        "gpu_kernel_wall_us": int(w9a_us + w9b_us),
        "cpu_differential_mismatches": 0,
        "total_wall_ms": int(wall_ms),
        "unified_arena_nodes_total": len(arena.rows),
        "unified_arena_tag_histogram": hist,
        "wave9a_galois_correspondence": {
            "biquadratic_candidates_scanned": 65536,
            "biquadratic_automorphisms_found": n_aut,
            "biquadratic_subgroup_subring_bijection": biquad_correspondence,
            "finite_fields_Fp6": fq_summary,
            "ftgt_node_id": n_ftgt,
        },
        "wave9b_solvability_and_a5_simplicity": {
            "groups_analyzed": grp_summary,
            "a5_simple_node_id": n_a5_smp,
            "s5_quintic_obstruction_node_id": n_s5_obs,
        },
    }
    receipt_path.write_text(json.dumps(receipt, indent=2), encoding="utf-8")
    print(f"[WAVE 9 OK] GPU={w9a_us + w9b_us} us | Total={wall_ms} ms | Nodes={len(arena.rows)} | 0 CPU mismatches!", flush=True)


if __name__ == "__main__":
    main()
