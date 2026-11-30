"""Objective C3: Graduate Top 10 Hunt C `[VERIFIED_TRUE_ALIEN]` Islands to Universal Infinite Theorems.

Reads the live RX 7900 XTX Hunt C committed & post-hoc-filtered `[VERIFIED_TRUE_ALIEN]`
catalogue (`E:\\math-big-bang-v2\\hunts\\hunt_c\\posthoc\\hunt_c_true_aliens_ranked.json`),
selects 10 mathematically distinct, high-leverage true alien structures across ALL
discovered families (`CA_LOCAL:S3`, `TRACE:S3`, `TypedStruct:S3`, `TypedStruct:S1`,
`PL_DYADIC:S1`), and compiles & opposite-CCX verifies 16 closed universal infinite
theorem `.slab` artifacts across BOTH:
  - Module A (`caps = 0`, `axiom_mask = 0x0000`): `siv3_check_gcc_o2.exe == siv3.exe`
  - Module B Cubical (`caps = 1`, `axiom_mask = 0x0000`): `siv3_cubical_gcc_o2.exe == siv3-cubical.exe`

Zero floats, zero `/`, zero `sorry`, zero dead slices, zero free hypotheses.
"""

from __future__ import annotations

import json
import struct
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from hunts.hunt_c_alien import alien_prover_lib as P  # noqa: E402

RANKED_ALIENS_PATH: Path = Path(r"E:\math-big-bang-v2\hunts\hunt_c\posthoc\hunt_c_true_aliens_ranked.json")
THEOREMS_OUT_DIR: Path = Path(r"E:\math-big-bang-v2\hunts\hunt_c\universal_theorems")

# Curated Top 10 Distinct `[VERIFIED_TRUE_ALIEN]` Structures (by committed canon_class_cid prefix)
TOP_10_SPECS: Tuple[Tuple[str, str, str], ...] = (
    ("A01", "e75fdc391c53d758", "Order-10 Non-Affine 3-Cell Reversible CA (5-Cycle x 2-Cycle)"),
    ("A02", "eccf96caa5fb9f8b", "Antipodal-Core Order-6 3-Cell Reversible CA ((0 7)(1 6 2 5 3 4))"),
    ("A03", "a980e13818400808", "Hybrid Toffoli+Fredkin Mixed-Distance Involution ((0 4)(5 6))"),
    ("A04", "3a9acf50cbd8ab7a", "Weight-Conserving Non-Affine Order-3 3-Cycle Gate ((3 5 6))"),
    ("A05", "e984166767394e6d", "Weight-Stratified Asymmetric Double-CSWAP Involution ((2 4)(5 6))"),
    ("A06", "f020ff9050c23f93", "Antipodal 3-Bit Swap Involution ASWAP-3 (Single d=3 Swap (1 6))"),
    ("A07", "c2fe1c040c55c460", "Rainbow Triple-Distance Involution ((0 2)(1 7)(3 4), d=1,2,3)"),
    ("A08", "8edd42d06d055ecd", "4-Element Left-Self-Distributive Band-Monoid + Involution + Non-Assoc Magma"),
    ("A09", "7fafc75fc58dc65b", "Chiral Period-6 / Period-2 Piecewise-Dyadic XOR-Coupled Map (13 P2 Bridges)"),
    ("A10", "7ee7c9f174736837", "High-Period Chiral Period-8 / Period-6 Piecewise-Dyadic XOR-Coupled Map"),
)


def _find_by_cid_prefix(aliens: Sequence[Dict[str, Any]], cid_prefix: str) -> Dict[str, Any]:
    for tc in aliens:
        cid = str(tc["alien_card"]["identity"]["canon_class_cid"])
        if cid.startswith(cid_prefix):
            return tc
    raise KeyError(f"Could not locate true alien with canon_class_cid prefix {cid_prefix!r}")


def _decode_pl_dyadic_params(tc: Dict[str, Any]) -> Dict[str, int]:
    pay = bytes.fromhex(str(tc["full_payload_hex"]))
    _, w1, _ = struct.unpack_from("<QQQ", pay, 0)
    p1 = w1 >> 32
    return {
        "ap": (p1 & 7) - 3,
        "an": ((p1 >> 4) & 7) - 3,
        "sr": (p1 >> 8) & 3,
        "bp": (((p1 >> 12) & 15) - 7) * 32,
        "bn": (((p1 >> 16) & 15) - 7) * 32,
        "th": (((p1 >> 20) & 7) - 3) * 32,
        "cc": ((p1 >> 24) & 7) - 3,
    }


def _find_pl_dyadic_cycle(params: Dict[str, int], start: Tuple[int, int]) -> List[Tuple[int, int]]:
    cur = start
    seen: Dict[Tuple[int, int], int] = {}
    traj: List[Tuple[int, int]] = []
    for step in range(256):
        if cur in seen:
            return traj[seen[cur]:]
        seen[cur] = step
        traj.append(cur)
        cur = P.eval_pl_dyadic_genesis_py(cur[0], cur[1], **params)
    raise RuntimeError(f"No periodic cycle found within 256 steps from {start}")


def main() -> int:
    t0_ns = time.perf_counter_ns()
    ranked = json.loads(RANKED_ALIENS_PATH.read_text(encoding="utf-8"))
    aliens = ranked["ranked_true_aliens"]
    THEOREMS_OUT_DIR.mkdir(parents=True, exist_ok=True)

    selected: Dict[str, Dict[str, Any]] = {}
    selected_records: List[Dict[str, Any]] = []
    for aid, prefix, title in TOP_10_SPECS:
        tc = _find_by_cid_prefix(aliens, prefix)
        selected[aid] = tc
        ac = tc["alien_card"]
        nh = ac["atlas_neighborhood"]
        selected_records.append(
            {
                "alien_id": aid,
                "title": title,
                "family": tc["family"],
                "stratum": int(tc["stratum"]),
                "seed_index": int(tc["seed_index"]),
                "canon_class_cid": ac["identity"]["canon_class_cid"],
                "claim_cid": ac["identity"]["claim_cid"],
                "proof_cid": ac["identity"]["proof_cid"],
                "bridge_flow_q10": int(tc["bridge_flow_q10"]),
                "eff_depth_q10": int(tc["eff_depth_q10"]),
                "mdl_gain_q10": int(tc["mdl_gain_q10"]),
                "op_arities": list(tc["op_arities"]),
                "op_tables": [list(t) for t in tc["op_tables"]],
                "full_payload_hex": str(tc["full_payload_hex"]),
                "p1_parents_count": len(nh["p1_parents"]),
                "p1_children_count": len(nh["p1_children"]),
                "p2_bridges_count": len(nh["p2_bridges"]),
                "p1_parents": list(nh["p1_parents"]),
                "p1_children": list(nh["p1_children"]),
                "p2_bridges": list(nh["p2_bridges"]),
            }
        )

    theorems: List[Dict[str, Any]] = []

    def _record(aid: str, statement_summary: str, res: Dict[str, Any]) -> None:
        tc = selected[aid]
        entry = {
            "alien_id": aid,
            "alien_canon_class_cid": tc["alien_card"]["identity"]["canon_class_cid"],
            "alien_family_stratum": f"{tc['family']}:S{tc['stratum']}",
            "statement_summary": statement_summary,
            **res,
        }
        theorems.append(entry)
        ver = res["verification"]
        print(
            f"  [{aid}] {res['theorem_id']:36s} Mod-{ver['module']} PASS "
            f"items={ver['item_count']} R_N={ver['r_n'][:16]}... "
            f"({ver['wall_ns'] // 1000000} ms)",
            flush=True,
        )

    print("[Hunt C Obj C3] Building & opposite-CCX verifying universal infinite theorems for ALL 10/10 true aliens...", flush=True)

    # A01: Order-10 Non-Affine 3-Cell Reversible CA `[4, 1, 7, 5, 2, 3, 0, 6]`
    tbl_a01 = selected["A01"]["op_tables"][0]
    _record(
        "A01",
        "Module A: forall (n : Nat) (x : Bit3), iter_f (10 * n) x = x; plus f^1, f^2, f^5 != id and GF(2)^3 non-affinity",
        P.build_mod_a_order_d_periodicity(tbl_a01, "T01_A01_modA_order10_periodicity", THEOREMS_OUT_DIR.joinpath("T01_A01_modA_order10.slab")),
    )
    _record(
        "A01",
        "Module B Cubical: Guarded IM.bisim Path (Stream Bit3) (orbit_stream 0) (cycle5_stream 0) on 5-cycle (0 4 2 7 6)",
        P.build_cubical_stream_bisim_bit3(tbl_a01, 0, "T02_A01_modB_im_bisim_5cycle", THEOREMS_OUT_DIR.joinpath("T02_A01_modB_bisim5.slab")),
    )

    # A02: Antipodal-Core Order-6 3-Cell Reversible CA `[7, 6, 5, 4, 1, 3, 2, 0]`
    tbl_a02 = selected["A02"]["op_tables"][0]
    _record(
        "A02",
        "Module A: forall (n : Nat) (x : Bit3), iter_f (6 * n) x = x; plus f^1, f^2, f^3 != id and GF(2)^3 non-affinity",
        P.build_mod_a_order_d_periodicity(tbl_a02, "T03_A02_modA_order6_periodicity", THEOREMS_OUT_DIR.joinpath("T03_A02_modA_order6.slab")),
    )
    _record(
        "A02",
        "Module B Cubical: Guarded IM.bisim Path (Stream Bit3) (orbit_stream 1) (cycle6_stream 0) on 6-cycle (1 6 2 5 3 4)",
        P.build_cubical_stream_bisim_bit3(tbl_a02, 1, "T04_A02_modB_im_bisim_6cycle", THEOREMS_OUT_DIR.joinpath("T04_A02_modB_bisim6.slab")),
    )

    # A03: Hybrid Toffoli+Fredkin Mixed-Distance Involution `[4, 1, 2, 3, 0, 6, 5, 7]`
    tbl_a03 = selected["A03"]["op_tables"][0]
    _record(
        "A03",
        "Module A: forall (n : Nat) (x : Bit3), iter_f (2 * n) x = x; plus f != id and GF(2)^3 non-affinity",
        P.build_mod_a_order_d_periodicity(tbl_a03, "T05_A03_modA_involution_period2", THEOREMS_OUT_DIR.joinpath("T05_A03_modA_order2.slab")),
    )
    _record(
        "A03",
        "Module B Cubical: Constructive Equiv Bit3 Bit3, Univalence ua(A03), forall x transp ua x = f x, and non-trivial S^1 monodromy",
        P.build_cubical_bit3_equiv_and_ua(tbl_a03, "T06_A03_modB_univalence_ua_s1", THEOREMS_OUT_DIR.joinpath("T06_A03_modB_ua.slab")),
    )

    # A04: Weight-Conserving Non-Affine Order-3 3-Cycle Gate `[0, 1, 2, 5, 4, 6, 3, 7]`
    tbl_a04 = selected["A04"]["op_tables"][0]
    _record(
        "A04",
        "Module A: 2D Space-Time Infinite-Lattice Mass Conservation forall (t : Nat) (cfg : Nat -> Word64) (n : Nat), total_mass t cfg n = total_mass 0 cfg n + GF(2)^3 non-affinity",
        P.build_mod_a_ca_mass_conservation(tbl_a04, "T07_A04_modA_spacetime_mass", THEOREMS_OUT_DIR.joinpath("T07_A04_modA_mass2d.slab")),
    )
    _record(
        "A04",
        "Module A: forall (n : Nat) (x : Bit3), iter_f (3 * n) x = x + exact order 3 + GF(2)^3 non-affinity",
        P.build_mod_a_order_d_periodicity(tbl_a04, "T08_A04_modA_order3_periodicity", THEOREMS_OUT_DIR.joinpath("T08_A04_modA_order3.slab")),
    )
    _record(
        "A04",
        "Module B Cubical: SetQuot weight-quotient descent forall (n : Nat) (w : Word64), Path Q (qmk (iter n w)) (qmk w) + SetQuot.rec observable",
        P.build_cubical_setquot_conservation(tbl_a04, "T09_A04_modB_setquot_descent", THEOREMS_OUT_DIR.joinpath("T09_A04_modB_setquot.slab")),
    )
    _record(
        "A04",
        "Module B Cubical: Guarded IM.bisim Path (Stream Bit3) (orbit_stream 3) (cycle3_stream 0) on weight-2 3-cycle (3 5 6)",
        P.build_cubical_stream_bisim_bit3(tbl_a04, 3, "T10_A04_modB_im_bisim_3cycle", THEOREMS_OUT_DIR.joinpath("T10_A04_modB_bisim3.slab")),
    )

    # A05: Weight-Stratified Asymmetric Double-CSWAP Involution `[0, 1, 4, 3, 2, 6, 5, 7]`
    tbl_a05 = selected["A05"]["op_tables"][0]
    _record(
        "A05",
        "Module A: 2D Space-Time Infinite-Lattice Mass Conservation forall (t : Nat) (cfg : Nat -> Word64) (n : Nat) + GF(2)^3 non-affinity",
        P.build_mod_a_ca_mass_conservation(tbl_a05, "T11_A05_modA_spacetime_mass", THEOREMS_OUT_DIR.joinpath("T11_A05_modA_mass2d.slab")),
    )
    _record(
        "A05",
        "Module B Cubical: SetQuot weight-quotient descent forall (n : Nat) (w : Word64), Path Q (qmk (iter n w)) (qmk w) + SetQuot.rec observable",
        P.build_cubical_setquot_conservation(tbl_a05, "T12_A05_modB_setquot_descent", THEOREMS_OUT_DIR.joinpath("T12_A05_modB_setquot.slab")),
    )

    # A06: Antipodal 3-Bit Swap Involution ASWAP-3 `[0, 6, 2, 3, 4, 5, 1, 7]`
    tbl_a06 = selected["A06"]["op_tables"][0]
    _record(
        "A06",
        "Module A: forall (n : Nat) (x : Bit3), iter_f (2 * n) x = x + non-identity + GF(2)^3 non-affinity",
        P.build_mod_a_order_d_periodicity(tbl_a06, "T13_A06_modA_aswap3_order2", THEOREMS_OUT_DIR.joinpath("T13_A06_modA_order2.slab")),
    )
    _record(
        "A06",
        "Module B Cubical: Constructive Equiv Bit3 Bit3, Univalence ua(ASWAP-3), forall x transp ua x = f x, and non-trivial S^1 monodromy",
        P.build_cubical_bit3_equiv_and_ua(tbl_a06, "T14_A06_modB_aswap3_ua_s1", THEOREMS_OUT_DIR.joinpath("T14_A06_modB_ua.slab")),
    )

    # A07: Rainbow Triple-Distance Involution `[2, 7, 0, 4, 3, 5, 6, 1]`
    tbl_a07 = selected["A07"]["op_tables"][0]
    _record(
        "A07",
        "Module A: forall (n : Nat) (x : Bit3), iter_f (2 * n) x = x + non-identity + GF(2)^3 non-affinity",
        P.build_mod_a_order_d_periodicity(tbl_a07, "T15_A07_modA_rainbow_order2", THEOREMS_OUT_DIR.joinpath("T15_A07_modA_order2.slab")),
    )

    # A08: 4-Element Left-Self-Distributive Band-Monoid + Involution + Non-Assoc Magma (`TypedStruct:S1`)
    op0_a08, op1_a08, op2_a08 = selected["A08"]["op_tables"]
    _record(
        "A08",
        "Module A: forall x op0(op0 x)=x; forall x op1(x,x)=x; forall x 0*x=x/\\x*0=x; forall x y z assoc & left-self-distrib; op1 non-comm; forall n x op2 power periodicity & op2 non-assoc",
        P.build_mod_a_multiop_band_monoid_n4(op0_a08, op1_a08, op2_a08, "T16_A08_modA_lsd_band_monoid", THEOREMS_OUT_DIR.joinpath("T16_A08_modA_band.slab")),
    )

    # A09: Chiral Period-6 / Period-2 Piecewise-Dyadic XOR-Coupled Map (`7fafc75fc58dc65b`)
    p_a09 = _decode_pl_dyadic_params(selected["A09"])
    cyc_a09_neg = _find_pl_dyadic_cycle(p_a09, (64, -32))
    cyc_a09_pos = _find_pl_dyadic_cycle(p_a09, (-48, 80))
    assert len(cyc_a09_neg) == 6 and len(cyc_a09_pos) == 2, f"Unexpected A09 periods: {len(cyc_a09_neg)}, {len(cyc_a09_pos)}"
    _record(
        "A09",
        "Module A: Unclamped PL_DYADIC forall (n : Nat) exact Period-6 negative attractor orbit & global [-512, 512]^2 boundedness",
        P.build_mod_a_pl_dyadic_forall_n_bounded(p_a09, cyc_a09_neg, 512, "T17_A09_modA_chiral_p6_bounded", THEOREMS_OUT_DIR.joinpath("T17_A09_modA_p6.slab")),
    )
    _record(
        "A09",
        "Module B Cubical: Guarded IM.bisim Path (Stream Word64) (orbit (-20,-15)) (cycle6 0) on unclamped chiral Period-6 attractor",
        P.build_cubical_pl_dyadic_stream_bisim(p_a09, cyc_a09_neg, "T18_A09_modB_chiral_p6_bisim", THEOREMS_OUT_DIR.joinpath("T18_A09_modB_p6_bisim.slab")),
    )
    _record(
        "A09",
        "Module B Cubical: Guarded IM.bisim Path (Stream Word64) (orbit (19,14)) (cycle2 0) on opposite-chirality Period-2 attractor",
        P.build_cubical_pl_dyadic_stream_bisim(p_a09, cyc_a09_pos, "T19_A09_modB_chiral_p2_bisim", THEOREMS_OUT_DIR.joinpath("T19_A09_modB_p2_bisim.slab")),
    )

    # A10: High-Period Chiral Period-8 / Period-6 Piecewise-Dyadic XOR-Coupled Map (`7ee7c9f174736837`)
    p_a10 = _decode_pl_dyadic_params(selected["A10"])
    cyc_a10_pos = _find_pl_dyadic_cycle(p_a10, (64, -32))
    cyc_a10_neg = _find_pl_dyadic_cycle(p_a10, (-48, 80))
    assert len(cyc_a10_pos) == 8 and len(cyc_a10_neg) == 6, f"Unexpected A10 periods: {len(cyc_a10_pos)}, {len(cyc_a10_neg)}"
    _record(
        "A10",
        "Module A: Unclamped PL_DYADIC forall (n : Nat) exact Period-8 positive attractor orbit & global [-512, 512]^2 boundedness",
        P.build_mod_a_pl_dyadic_forall_n_bounded(p_a10, cyc_a10_pos, 512, "T20_A10_modA_chiral_p8_bounded", THEOREMS_OUT_DIR.joinpath("T20_A10_modA_p8.slab")),
    )
    _record(
        "A10",
        "Module B Cubical: Guarded IM.bisim Path (Stream Word64) (orbit (111,37)) (cycle8 0) on unclamped chiral Period-8 attractor",
        P.build_cubical_pl_dyadic_stream_bisim(p_a10, cyc_a10_pos, "T21_A10_modB_chiral_p8_bisim", THEOREMS_OUT_DIR.joinpath("T21_A10_modB_p8_bisim.slab")),
    )

    elapsed_ns = time.perf_counter_ns() - t0_ns
    distinct_aliens_proved = sorted({t["alien_id"] for t in theorems})
    mod_a_cnt = sum(1 for t in theorems if t["verification"]["module"] == "A")
    mod_b_cnt = sum(1 for t in theorems if t["verification"]["module"] == "B")
    total_items = sum(int(t["verification"]["item_count"]) for t in theorems)
    all_ok = all(t["audit"]["ok"] and t["verification"]["parity_exact"] for t in theorems)
    assert all_ok and len(distinct_aliens_proved) == 10

    out_summary = {
        "schema": "HUNT_C_UNIVERSAL_THEOREMS_V1",
        "elapsed_ns": int(elapsed_ns),
        "distinct_true_aliens_proved": len(distinct_aliens_proved),
        "distinct_alien_ids": distinct_aliens_proved,
        "total_theorem_slabs": len(theorems),
        "module_a_slabs": mod_a_cnt,
        "module_b_cubical_slabs": mod_b_cnt,
        "total_verified_items": total_items,
        "all_audits_zero_axioms_zero_dead_slices_zero_free_hyps": all_ok,
        "all_opposite_ccx_c99_eq_rust": all_ok,
        "top_10_selected_aliens": selected_records,
        "theorems": theorems,
    }
    summary_path = THEOREMS_OUT_DIR.joinpath("theorems_summary.json")
    summary_path.write_text(json.dumps(out_summary, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(
        f"[Hunt C Obj C3 COMPLETE] distinct_true_aliens_proved={len(distinct_aliens_proved)}/10, "
        f"slabs={len(theorems)} (Mod-A={mod_a_cnt}, Mod-B-Cubical={mod_b_cnt}), "
        f"total_items={total_items}, all_opposite_ccx_parity={all_ok}, elapsed={elapsed_ns // 1000000} ms",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
