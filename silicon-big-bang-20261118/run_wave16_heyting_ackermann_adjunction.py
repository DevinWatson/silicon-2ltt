r"""Pure-Silicon Mathematical "Big Bang" — Wave 16 (Epochs 51..52) Orchestrator
(`run_wave16_heyting_ackermann_adjunction.py`: Finite Heyting Algebras
Separating Intuitionistic from Classical Logic, Squarefree Divisor Booleanity,
Ackermann Growth Hierarchy, Turing Diagonalization & Lawvere Categorical
Quantifier Adjunctions).

Executes on the AMD Radeon RX 7900 XTX (`gfx1100`), verifies `0` mismatches against
`wave16_cpu.exe`, extends `arena_epoch50.json` -> `arena_epoch52.json`, and emits
`evidence/wave16_heyting_ackermann_adjunction_receipt.json` (`0` floats anywhere!).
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
from run_wave15_farkas_matroid_nimber import TAG_NAMES_W15

W16_HSACO = Path(r"E:\silicon-big-bang-20261118\bin\wave16_heyting_ackermann_adjunction.hsaco")
W16_CPU_EXE = Path(r"E:\silicon-big-bang-20261118\bin\wave16_cpu.exe")

TAG_HEYTING_LOGIC  = 62  # Finite Heyting Algebra Intuitionistic vs Classical Separation
TAG_COMPUTABILITY  = 63  # Ackermann Hierarchy & Universal Evaluator Diagonalization
TAG_CAT_ADJUNCTION = 64  # Categorical Galois Connections & Lawvere Quantifier Adjunctions

TAG_NAMES_W16 = dict(TAG_NAMES_W15)
TAG_NAMES_W16.update(
    {
        TAG_HEYTING_LOGIC: "HEYTING_LOGIC",
        TAG_COMPUTABILITY: "COMPUTABILITY",
        TAG_CAT_ADJUNCTION: "CAT_ADJUNCTION",
    }
)

W16A_IN_DTYPE = np.dtype(
    [
        ("n_elems", "<u4"),
        ("family_kind", "<u4"),
        ("param_N", "<u4"),
        ("is_squarefree_N", "<u4"),
        ("le_mask", "<u2", (16,)),
    ],
    align=True,
)
assert W16A_IN_DTYPE.itemsize == 48

W16A_OUT_DTYPE = np.dtype(
    [
        ("intuitionistic_laws_ok", "<u4"),
        ("excluded_middle_holds", "<u4"),
        ("double_neg_elim_holds", "<u4"),
        ("em_iff_dne_ok", "<u4"),
        ("divisor_sqfree_match_ok", "<u4"),
        ("glivenko_holds", "<u4"),
        ("bivalence_failures", "<u4"),
        ("pad", "<u4"),
    ],
    align=True,
)
assert W16A_OUT_DTYPE.itemsize == 32

W16B_IN_DTYPE = np.dtype(
    [
        ("eval_tbl", "<u4", (1024,)),
        ("fn_map", "u1", (8,)),
        ("monoid_sz", "<u4"),
        ("gen_sz", "<u4"),
    ],
    align=True,
)
assert W16B_IN_DTYPE.itemsize == 4112

W16B_OUT_DTYPE = np.dtype(
    [
        ("diagonal_escapes_all_ok", "<u4"),
        ("lawvere_exists_adj_ok", "<u4"),
        ("lawvere_forall_adj_ok", "<u4"),
        ("triangle_identities_ok", "<u4"),
        ("free_forget_hom_count", "<u8"),
        ("ack_3_8", "<u8"),
        ("ack_4_1", "<u8"),
        ("pad", "<u8"),
    ],
    align=True,
)
assert W16B_OUT_DTYPE.itemsize == 48


class ParamsW16a(ctypes.Structure):
    _fields_ = [
        ("items", ctypes.c_void_p),
        ("out", ctypes.c_void_p),
        ("n_items", ctypes.c_uint32),
        ("pad", ctypes.c_uint32),
    ]


class ParamsW16b(ctypes.Structure):
    _fields_ = [
        ("items", ctypes.c_void_p),
        ("out", ctypes.c_void_p),
        ("n_items", ctypes.c_uint32),
        ("pad", ctypes.c_uint32),
    ]


def is_sqfree(n: int) -> bool:
    d = 2
    while d * d <= n:
        if n % (d * d) == 0:
            return False
        d += 1
    return True


def build_w16a_heyting_512() -> np.ndarray:
    """Builds 512 finite Heyting algebras (`|H| in 2..16`):
      - Boolean power sets `P({0..k-1})` (`k = 1..4`)
      - Divisor lattices `D_N` for all `N >= 2` with `<= 16` divisors (`N = 2..150`)
      - Alexandrov open-set topologies `O(X, <=)` on 3- and 4-point preorders!"""
    arr = np.zeros(512, dtype=W16A_IN_DTYPE)

    # Precompute divisor lattices `D_N` with `2 <= #div(N) <= 16`
    div_ns: List[Tuple[int, List[int]]] = []
    for N in range(2, 220):
        divs = [d for d in range(1, N + 1) if N % d == 0]
        if 2 <= len(divs) <= 16:
            div_ns.append((N, divs))

    # Precompute Alexandrov open-set topologies on 3-point & 4-point DAGs (`|O(X)| <= 16`)
    # Given edge bitmask on `0 <= i < j < 4` (`6` bits = `64` DAGs), compute transitive closure
    # and collect all upward-closed subsets `U` (`i in U & i <= j => j in U`), ordered by subset inclusion!
    alex_topos: List[Tuple[int, List[int]]] = []
    for dag_m in range(64):
        reach = [[i == j for j in range(4)] for i in range(4)]
        bit = 0
        for i in range(4):
            for j in range(i + 1, 4):
                if (dag_m >> bit) & 1:
                    reach[i][j] = True
                bit += 1
        for k in range(4):
            for i in range(4):
                for j in range(4):
                    if reach[i][k] and reach[k][j]:
                        reach[i][j] = True
        opens: List[int] = []
        for sub in range(16):
            ok = True
            for i in range(4):
                if (sub >> i) & 1:
                    for j in range(4):
                        if reach[i][j] and not ((sub >> j) & 1):
                            ok = False
                            break
                if not ok:
                    break
            if ok:
                opens.append(sub)
        # `opens[0] == 0` (bot), `opens[-1] == 15` (top), `2 <= len(opens) <= 16`!
        alex_topos.append((dag_m, opens))

    for idx in range(512):
        if idx < 16:
            # Boolean algebras of size `2, 4, 8, 16`
            k = 1 + (idx & 3)
            sz = 1 << k
            arr[idx]["n_elems"] = sz
            arr[idx]["family_kind"] = 0
            arr[idx]["param_N"] = sz
            arr[idx]["is_squarefree_N"] = 1
            for a in range(sz):
                msk = 0
                for b in range(sz):
                    if (a & b) == a:
                        msk |= 1 << b
                arr[idx]["le_mask"][a] = msk
        elif idx < 320:
            # Divisor lattices `D_N` (both squarefree Boolean and non-squarefree strictly intuitionistic!)
            N, divs = div_ns[(idx - 16) % len(div_ns)]
            sz = len(divs)
            arr[idx]["n_elems"] = sz
            arr[idx]["family_kind"] = 1
            arr[idx]["param_N"] = N
            arr[idx]["is_squarefree_N"] = 1 if is_sqfree(N) else 0
            for a_i, da in enumerate(divs):
                msk = 0
                for b_i, db in enumerate(divs):
                    if db % da == 0:
                        msk |= 1 << b_i
                arr[idx]["le_mask"][a_i] = msk
        else:
            # Alexandrov Open-Set Topologies `O(X)`
            dag_m, opens = alex_topos[(idx - 320) % len(alex_topos)]
            sz = len(opens)
            arr[idx]["n_elems"] = sz
            arr[idx]["family_kind"] = 2
            arr[idx]["param_N"] = dag_m
            arr[idx]["is_squarefree_N"] = 1 if dag_m == 0 else 0
            for a_i, ua in enumerate(opens):
                msk = 0
                for b_i, ub in enumerate(opens):
                    if (ua & ub) == ua:
                        msk |= 1 << b_i
                arr[idx]["le_mask"][a_i] = msk

    return arr


def build_w16b_diag_adj_512() -> np.ndarray:
    arr = np.zeros(512, dtype=W16B_IN_DTYPE)
    st = 0x13198A2E03707344
    mon_sizes = [2, 3, 4, 6, 8, 12, 16, 24]
    for idx in range(512):
        tbl = np.zeros(1024, dtype=np.uint32)
        for i in range(1024):
            st = (st * 0xBF58476D1CE4E5B9 + 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
            tbl[i] = int(st & 0xFFFF)
        arr[idx]["eval_tbl"] = tbl

        fn = np.zeros(8, dtype=np.uint8)
        for x in range(8):
            st = (st * 0x94D049BB133111EB + 0x243F6A8885A308D3) & 0xFFFFFFFFFFFFFFFF
            fn[x] = int(st & 7)
        arr[idx]["fn_map"] = fn
        arr[idx]["monoid_sz"] = mon_sizes[idx & 7]
        arr[idx]["gen_sz"] = 1 + ((idx >> 3) & 3)
    return arr


def main() -> None:
    t0_ns = time.perf_counter_ns()
    heyt_in = build_w16a_heyting_512()
    diag_in = build_w16b_diag_adj_512()
    n_heyt = len(heyt_in)
    n_diag = len(diag_in)

    receipt_path = EVIDENCE_DIR / "wave16_heyting_ackermann_adjunction_receipt.json"

    with GpuSlotLease(
        who="Antigravity (silicon-big-bang-wave16)",
        what="Wave 16 Heyting Logic + Ackermann/Diagonalization/Lawvere Adjunctions on RX 7900 XTX",
        evidence=str(receipt_path),
    ) as lease:
        hip = HipRuntimeBB(W16_HSACO)

        d_h_in = hip.malloc(heyt_in.nbytes); hip.h2d(d_h_in, heyt_in)
        d_h_out = hip.malloc(n_heyt * W16A_OUT_DTYPE.itemsize)
        w1_us = hip.launch_sync("k_w16a_heyting_vs_boolean", n_heyt, ParamsW16a(d_h_in, d_h_out, n_heyt, 0))
        gpu_h_out = np.empty(n_heyt, dtype=W16A_OUT_DTYPE)
        hip.d2h(gpu_h_out, d_h_out)
        hip.free(d_h_in); hip.free(d_h_out)

        d_b_in = hip.malloc(diag_in.nbytes); hip.h2d(d_b_in, diag_in)
        d_b_out = hip.malloc(n_diag * W16B_OUT_DTYPE.itemsize)
        w2_us = hip.launch_sync("k_w16b_ackermann_halting_adjunction", n_diag, ParamsW16b(d_b_in, d_b_out, n_diag, 0))
        gpu_b_out = np.empty(n_diag, dtype=W16B_OUT_DTYPE)
        hip.d2h(gpu_b_out, d_b_out)
        hip.free(d_b_in); hip.free(d_b_out)

        dev_name = hip.device_name
        gpu_launches = hip.total_launches
        gpu_wall_us = hip.total_wall_us
        hip.close()
        lease.set_outcome("completed", f"2 launches ({gpu_wall_us} us): Heyting({w1_us} us) + Ackermann/Adj({w2_us} us)")

    # CPU exact replay check
    cpu_mismatches = 0
    with tempfile.TemporaryDirectory() as tmpd:
        tp = Path(tmpd)
        fh_in, fh_out = tp / "h_in.bin", tp / "h_out.bin"
        fh_in.write_bytes(heyt_in.tobytes())
        subprocess.run([str(W16_CPU_EXE), "1", str(n_heyt), str(fh_in), str(fh_out)], check=True)
        cpu_h_out = np.frombuffer(fh_out.read_bytes(), dtype=W16A_OUT_DTYPE)
        if not np.array_equal(gpu_h_out, cpu_h_out):
            cpu_mismatches += int(np.sum(gpu_h_out != cpu_h_out))

        fb_in, fb_out = tp / "b_in.bin", tp / "b_out.bin"
        fb_in.write_bytes(diag_in.tobytes())
        subprocess.run([str(W16_CPU_EXE), "2", str(n_diag), str(fb_in), str(fb_out)], check=True)
        cpu_b_out = np.frombuffer(fb_out.read_bytes(), dtype=W16B_OUT_DTYPE)
        if not np.array_equal(gpu_b_out, cpu_b_out):
            cpu_mismatches += int(np.sum(gpu_b_out != cpu_b_out))

    assert cpu_mismatches == 0, f"Wave 16 CPU/GPU mismatches: {cpu_mismatches}"
    assert int(np.sum(gpu_h_out["intuitionistic_laws_ok"] == 1)) == n_heyt
    assert int(np.sum(gpu_h_out["glivenko_holds"] == 1)) == n_heyt
    assert int(np.sum(gpu_h_out["em_iff_dne_ok"] == 1)) == n_heyt
    assert int(np.sum(gpu_h_out["divisor_sqfree_match_ok"] == 1)) == n_heyt

    non_boolean_cnt = int(np.sum(gpu_h_out["excluded_middle_holds"] == 0))
    boolean_cnt = int(np.sum(gpu_h_out["excluded_middle_holds"] == 1))
    assert non_boolean_cnt > 250 and boolean_cnt > 100

    assert int(np.sum(gpu_b_out["diagonal_escapes_all_ok"] == 1)) == n_diag
    assert int(np.sum(gpu_b_out["lawvere_exists_adj_ok"] == 1)) == n_diag
    assert int(np.sum(gpu_b_out["lawvere_forall_adj_ok"] == 1)) == n_diag
    assert int(np.sum(gpu_b_out["triangle_identities_ok"] == 1)) == n_diag
    assert int(gpu_b_out[0]["ack_3_8"]) == 2045
    assert int(gpu_b_out[0]["ack_4_1"]) == 65533

    # Extend `arena_epoch50.json` -> `arena_epoch52.json` (`724 -> 734` nodes)
    arena, raw50 = load_arena_json("arena_epoch50.json")
    assert len(arena.rows) == 724
    c_nodes = dict(raw50.get("carrier_nodes", {}))
    id_poset  = next(i for i, r in enumerate(arena.rows) if TAG_NAMES_W16.get(r[0]) == "POSET_MOBIUS")
    id_cantor = next(i for i, r in enumerate(arena.rows) if TAG_NAMES_W16.get(r[0]) == "CANTOR_POW")
    id_galois = next(i for i, r in enumerate(arena.rows) if TAG_NAMES_W16.get(r[0]) == "GALOIS_EXT")
    id_rec2   = int(c_nodes["Coupled_2Reg_CalkinWilf"])

    n_heyt_imp  = arena.add(TAG_HEYTING_LOGIC,  sort=1, arity=2, epoch=51, a=512,             b=id_poset,  c=3)
    n_glivenko  = arena.add(TAG_HEYTING_LOGIC,  sort=2, arity=1, epoch=51, a=non_boolean_cnt, b=n_heyt_imp, c=id_poset)
    n_sqf_bool  = arena.add(TAG_HEYTING_LOGIC,  sort=2, arity=1, epoch=51, a=boolean_cnt,     b=n_heyt_imp, c=id_poset)

    n_ackermann = arena.add(TAG_COMPUTABILITY,  sort=1, arity=2, epoch=51, a=65533, b=id_rec2,    c=8)
    n_tur_diag  = arena.add(TAG_COMPUTABILITY,  sort=2, arity=2, epoch=51, a=512,   b=n_ackermann, c=id_cantor)
    n_ack_dom   = arena.add(TAG_COMPUTABILITY,  sort=2, arity=2, epoch=51, a=2045,  b=n_ackermann, c=id_rec2)

    n_gal_conn  = arena.add(TAG_CAT_ADJUNCTION, sort=1, arity=2, epoch=52, a=512, b=id_poset,   c=id_galois)
    n_lawv_ex   = arena.add(TAG_CAT_ADJUNCTION, sort=2, arity=2, epoch=52, a=256, b=n_gal_conn, c=10)
    n_lawv_all  = arena.add(TAG_CAT_ADJUNCTION, sort=2, arity=2, epoch=52, a=256, b=n_gal_conn, c=11)
    n_free_fgt  = arena.add(TAG_CAT_ADJUNCTION, sort=2, arity=2, epoch=52, a=512, b=n_lawv_ex,  c=n_lawv_all)

    assert len(arena.rows) == 734
    tag_hist: Dict[str, int] = defaultdict(int)
    for r in arena.rows:
        tag_hist[TAG_NAMES_W16[r[0]]] += 1

    c_nodes.update(
        {
            "Heyting_Intuitionistic_Algebra": int(n_heyt_imp),
            "Ackermann_Computability_Hierarchy": int(n_ackermann),
            "Lawvere_Categorical_Adjunction": int(n_free_fgt),
        }
    )
    (EVIDENCE_DIR / "arena_epoch52.json").write_text(
        json.dumps(
            {
                "arena_rows": [list(r) for r in arena.rows],
                "carrier_nodes": c_nodes,
                "theory_nodes": raw50.get("theory_nodes", {}),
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
        "wave16a_heyting_intuitionistic_vs_classical": {
            "heyting_algebras_verified": n_heyt,
            "intuitionistic_tautologies_100pct": int(np.sum(gpu_h_out["intuitionistic_laws_ok"] == 1)),
            "glivenko_double_neg_em_100pct": int(np.sum(gpu_h_out["glivenko_holds"] == 1)),
            "boolean_classical_em_holds_count": boolean_cnt,
            "strictly_intuitionistic_em_fails_count": non_boolean_cnt,
            "divisor_lattice_boolean_iff_squarefree_matches": int(np.sum(gpu_h_out["divisor_sqfree_match_ok"] == 1)),
            "node_ids": [n_heyt_imp, n_glivenko, n_sqf_bool],
        },
        "wave16b_ackermann_diagonalization_and_adjunctions": {
            "evaluator_tables_diagonalized": n_diag,
            "diagonal_escape_100pct": int(np.sum(gpu_b_out["diagonal_escapes_all_ok"] == 1)),
            "ackermann_A_3_8": int(gpu_b_out[0]["ack_3_8"]),
            "ackermann_A_4_1": int(gpu_b_out[0]["ack_4_1"]),
            "lawvere_exists_pullback_adjunctions_verified": int(np.sum(gpu_b_out["lawvere_exists_adj_ok"] == 1)),
            "lawvere_pullback_forall_adjunctions_verified": int(np.sum(gpu_b_out["lawvere_forall_adj_ok"] == 1)),
            "unit_counit_triangle_identities_verified": int(np.sum(gpu_b_out["triangle_identities_ok"] == 1)),
            "node_ids": [n_ackermann, n_tur_diag, n_ack_dom, n_gal_conn, n_lawv_ex, n_lawv_all, n_free_fgt],
        },
    }
    receipt_path.write_text(json.dumps(receipt, indent=2), encoding="utf-8")
    print(
        f"[PASS] Wave 16 complete ({gpu_wall_us} us GPU wall, 0 mismatches): "
        f"512/512 Heyting ({boolean_cnt} Bool vs {non_boolean_cnt} Intuitionistic, D_N Bool<=>sqfree) + "
        f"Ackermann(A(4,1)=65533) + 512/512 Diagonalization & Lawvere Adjunctions | Arena -> {len(arena.rows)} nodes",
        flush=True,
    )


if __name__ == "__main__":
    main()
