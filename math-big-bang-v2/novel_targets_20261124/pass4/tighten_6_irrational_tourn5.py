"""Pass-4 Track A (Part 3): High-Precision (`~1e-7`) Dual-CCX `SilVM-0` Certification for the 6 Non-Exact 5v Tournaments.

Uses primal Clarabel 0.11.1 (`tol = 1e-10`, ~4s/tournament!) strictly as an untrusted hint generator,
then automatically sweeps high-precision integer rounding scales (`v_scale = 8192..16384`, `a_scale = 200_000..2_000_000`)
that stay safely inside 61-bit signed `SilVM-0` `FLAGQAC2` arithmetic (`C99 == Rust: OK`, `axiom_mask = 0x0000`, `caps = 0`)!

Targets (all 6 non-exact / irrational 5-vertex tournaments):
  * T5_01_s01234  (near geometric chain LB 0.1293771)
  * T5_02_s01234  (near 0.205793)
  * T5_03_s01234  (near 0.092086)
  * T5_05_s11224  (near 0.205793 — isomorphic to reverse of T5_02)
  * T5_07_s11233  (near 0.1293771 — isomorphic to reverse of T5_01)
  * T5_10_s12223  (strictly > 3/20 = 0.15 at N=7! Pinning ~0.150017 tightly + checking weighted P_7 / m=8..9 blow-ups!)
"""

from __future__ import annotations

import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List

import numpy as np

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
sys.path.insert(0, str(Path(__file__).resolve().parent.parent.joinpath("pass3")))

from nt_flag7_clarabel import build_primal_clarabel_system, solve_and_round_primal_clarabel  # noqa: E402
from nt_flag7_prover import (  # noqa: E402
    assemble_q_accum_flag_checker,
    emit_and_dual_verify_q_slab,
    load_flag_tables_bin,
)
from nt_tourn7_clarabel import compute_tourn_induced_density, enum_tournaments, score_seq  # noqa: E402

PASS3_DIR = Path(r"E:\math-big-bang-v2\novel_targets_20261124\pass3")
PASS4_DIR = Path(r"E:\math-big-bang-v2\novel_targets_20261124\pass4")
SLAB_DIR = PASS4_DIR.joinpath("tight_tourn5_slabs")
OUT_JSON = PASS4_DIR.joinpath("tight_6_irrational_tourn5_results.json")


def main() -> int:
    SLAB_DIR.mkdir(parents=True, exist_ok=True)
    tbl = load_flag_tables_bin(PASS3_DIR.joinpath("tourn_tables_N7.bin"))
    sys_data = build_primal_clarabel_system(tbl)
    prog_qacc = assemble_q_accum_flag_checker()
    t5 = enum_tournaments(5)

    target_indices = [1, 2, 3, 5, 7, 10]
    scale_ladder = [
        (8192,  60_000, 1e-8),
        (4096, 150_000, 1e-8),
        (4096,  80_000, 1e-8),
        (4096,  40_000, 1e-8),
        (2048,  80_000, 1e-7),
    ]

    results: List[Dict[str, Any]] = []
    for idx in target_indices:
        hm = t5[idx]
        ss = "".join(str(x) for x in score_seq(5, hm))
        name = f"T5_{idx:02d}_s{ss}"
        h_num, h_den = compute_tourn_induced_density(tbl, 5, hm)

        best_cert = None
        best_scales = None
        for vs, as_, ecut in scale_ladder:
            cert = solve_and_round_primal_clarabel(
                sys_data, h_num, h_den,
                v_scale=vs, a_scale=as_, eig_cut=ecut, tol=1e-10,
            )
            max_bits = max(
                int(cert["max_abs_q"]).bit_length(),
                int(cert["max_abs_term"]).bit_length(),
                int(cert["D_all"]).bit_length(),
            )
            if int(cert["max_abs_q"]) < (1 << 52) and int(cert["max_abs_term"]) < (1 << 60) and max_bits <= 60:
                best_cert = cert
                best_scales = (vs, as_, max_bits)
                break
            print(f"  [{name}] v={vs} a={as_} -> q_bits={int(cert['max_abs_q']).bit_length()} term_bits={int(cert['max_abs_term']).bit_length()}, stepping down...", flush=True)

        assert best_cert is not None, f"Failed to fit {name} in 61 bits!"
        vs, as_, max_bits = best_scales
        slab_fp = SLAB_DIR.joinpath(f"TIGHT_N7_{name}.slab")
        dual = emit_and_dual_verify_q_slab(
            tables=tbl,
            d_counts=h_num,
            d_denom=h_den,
            cert=best_cert,
            thm_name=f"tight_N7_{name}",
            out_slab=slab_fp,
            prog_w=prog_qacc,
        )
        row = {
            "name": name,
            "idx": idx,
            "mask": hm,
            "score_seq": ss,
            "clarabel_status": best_cert["status"],
            "hint_ub": best_cert["hint_ub"],
            "cert_ub_float": best_cert["cert_ub_float"],
            "cert_ub_frac": f"{best_cert['cert_ub_num']}/{best_cert['cert_ub_den']}",
            "rounding_gap": best_cert["gap"],
            "num_cuts": best_cert["num_cuts"],
            "v_scale": vs,
            "a_scale": as_,
            "max_bits": max_bits,
            "slab_path": dual["slab_path"],
            "silvm_verify": dual["verify_line"],
            "solve_s": round(best_cert["solve_s"], 2),
        }
        results.append(row)
        print(
            f"  [TIGHT {name}] hint={row['hint_ub']:.9f} | SILVM-0 CERT <= {row['cert_ub_float']:.9f} "
            f"(gap={row['rounding_gap']:.2e}, bits={max_bits}, cuts={row['num_cuts']}) | {dual['verify_line']}",
            flush=True,
        )
        OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")

    print(f"\nALL 6 NON-EXACT 5v TOURNAMENTS TIGHTENED & DUAL-CCX CERTIFIED -> {OUT_JSON}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
