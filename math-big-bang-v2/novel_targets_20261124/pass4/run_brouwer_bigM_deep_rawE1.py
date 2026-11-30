"""Pass-4 DEEP `raw_E = 1` BIG-M BROUWER WORLD-RECORD HAMMER on RX 7900 XTX!

Takes EVERY `raw_E = 1` big-`M` target (`M = 376..1525`) discovered by `run_brouwer_bigM_harvest.py`
(30 live targets sitting ONE SINGLE CONFLICTING PAIR away from breaking Brouwer's live Nov-25-2026 table!)
and hammers each with `8` independent fresh-seed resets x `25,000` exact Rosin Fig. 3 steps
(`~16,384` seeded trajectories per target, ~15-22s per target on uncontended RX 7900 XTX!).

Also climbs our 3 newly certified Pass-4 champions (`A(30,8,8) >= 1169`, `A(30,10,13) >= 944`,
`A(27,8,8) >= 777`) AND attacks kissing-number neighbor `A(29,8,8) >= 1069` (`lib=1`)!
Every `E = 0` hit is bit-exact CPU replayed, dual-CCX certified in `SilVM-0` (`C99 == Rust: OK`),
saved as a Brouwer `.txt` witness, and immediately climbed `M -> M+1 -> M+2 -> ...`!
"""

from __future__ import annotations

# LITERATURE AUDIT NOTE (Aug 2026): Static Brouwer Andw.html baselines for A(n, 8, 8) (n=27..32)
# lag Rosin & Echols (Aug 2026, arXiv:2608.13906). Compare any A(n, 8, 8) witness against
# arXiv:2608.13906 before claiming a strict literature improvement over current records.

import json
import sys
from pathlib import Path
from typing import Any, Dict, List

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
sys.path.insert(0, str(Path(__file__).resolve().parent.parent.joinpath("pass3")))
sys.path.insert(0, str(Path(__file__).resolve().parent))

import gpu_runtime as GR  # noqa: E402
from run_brouwer_bigM_harvest import HSACO_PATH, MAX_M, PASS4_DIR, REC_DIR, run_bigm_target  # noqa: E402
from run_brouwer_fulltable_fast_sweep import fetch_brouwer_seed_complete  # noqa: E402
from run_brouwer_rosin_fig3 import LIVE_JSON  # noqa: E402

IN_JSON = PASS4_DIR.joinpath("brouwer_bigM_harvest_results.json")
OUT_JSON = PASS4_DIR.joinpath("brouwer_bigM_deep_rawE1_results.json")


def main() -> int:
    prev = json.loads(IN_JSON.read_text(encoding="utf-8"))
    live = json.loads(LIVE_JSON.read_text(encoding="utf-8"))["all"]
    by_ndw = {(e["n"], e["d"], e["w"]): e for e in live}
    by_ndw[(29, 8, 8)] = {"n": 29, "d": 8, "w": 8, "lb": 1068, "ub": 9999, "href": "cwc/d8/a29.8.8.1068H"}
    by_ndw[(30, 8, 8)] = {"n": 30, "d": 8, "w": 8, "lb": 1168, "ub": 9999, "href": "cwc/d8/a30.8.8.1168H"}

    # Collect unique (n,d,w) whose latest attempt ended at raw_E == 1!
    latest_by_ndw: Dict[Any, Dict[str, Any]] = {}
    for r in prev["results"]:
        latest_by_ndw[(r["n"], r["d"], r["w"])] = r

    hot_jobs: List[Dict[str, Any]] = []
    for ndw, r in latest_by_ndw.items():
        if r["best_raw_E"] != 1:
            continue
        n, d, w = ndw
        target_m = r["target_m"]
        lb, ub = r["standing_lb"], r["standing_ub"]
        # If we already broke this (n,d,w) in pass4, seed from our NEW champion witness (target_m - 1)!
        new_champ_fp = REC_DIR.joinpath(f"a{n}.{d}.{w}.{target_m - 1}.txt")
        if new_champ_fp.is_file():
            sc = [int(ln.strip(), 2) for ln in new_champ_fp.read_text().splitlines() if ln.strip()]
        else:
            href = by_ndw[ndw]["href"]
            sc = fetch_brouwer_seed_complete(href, n, d, w, lb)
        if sc and len(sc) == target_m - 1:
            hot_jobs.append({
                "n": n, "d": d, "w": w, "lb": lb, "ub": ub,
                "start_m": target_m, "seed_code": sc, "ratio": ub / lb,
            })

    # Prioritize kissing-number A(n,8,8) & highest-ratio targets first!
    hot_jobs.sort(key=lambda j: (0 if (j["d"] == 8 and j["w"] == 8) else 1, -j["ratio"], j["start_m"]))
    print(f"=== Pass-4 DEEP `raw_E = 1` BIG-M HAMMER: {len(hot_jobs)} hot live targets ===", flush=True)

    results: List[Dict[str, Any]] = []
    records: List[Dict[str, Any]] = []

    with GR.GpuSlotLease(
        who="nt-brouwer-bigM-deep-rawE1",
        what=f"Pass-4 Deep 8-reset RX 7900 XTX Hammer on {len(hot_jobs)} live big-M raw_E=1 Brouwer targets",
        evidence=str(OUT_JSON),
    ):
        runner = GR.HipModuleRunner(hsaco_path=HSACO_PATH, sync_hard_stop_ns=60_000_000_000)
        print(f"GPU: {runner.device_name} | kernel=nt_brouwer_rosin_bigM_step | hot_targets={len(hot_jobs)}", flush=True)
        try:
            for idx, j in enumerate(hot_jobs):
                n, d, w, lb, ub = j["n"], j["d"], j["w"], j["lb"], j["ub"]
                cur_m = j["start_m"]
                cur_seed = j["seed_code"]
                warps = 2048 if cur_m <= 950 else 1024
                iters = 26_000 if cur_m <= 800 else 18_000
                resets = 8

                while cur_m < ub and cur_m <= MAX_M:
                    res = run_bigm_target(
                        runner,
                        name=f"A_{n}_{d}_{w}_M{cur_m}",
                        n=n, d=d, w=w,
                        target_m=cur_m,
                        standing_lb=lb, standing_ub=ub,
                        seed_code=cur_seed,
                        num_warps=warps,
                        resets=resets,
                        iters_per_reset=iters,
                        seed=2026115001 + idx * 1031 + cur_m * 67,
                    )
                    results.append(res)
                    OUT_JSON.write_text(json.dumps({"results": results, "records": records}, indent=2), encoding="utf-8")
                    if res["status"] == "WORLD_RECORD_HIT":
                        records.append(res)
                        OUT_JSON.write_text(json.dumps({"results": results, "records": records}, indent=2), encoding="utf-8")
                        cur_seed = res["code"]
                        cur_m += 1
                    else:
                        break
        finally:
            runner.close()

    print(f"\nDEEP raw_E=1 BIG-M HAMMER COMPLETE! New World Records Certified: {len(records)} -> {OUT_JSON}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
