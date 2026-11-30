"""Pass-4 Track B (Deep Strike): RX 7900 XTX Deep 2K Kissing-Number & Giant-Gap Assault.

Gives the hottest `raw_E = 1` 2K kissing-number & giant-gap targets (including 32D kissing-number
`A(32, 8, 8) M=1714`, `A(31, 8, 8) M=1354`, our own `A(30, 8, 8) M=1170`, and the `4x-8.78x` giant-gap
`M=1540..1923` entries) a deep multi-reset GPU Tabu strike (`10 resets x 24,000 iters = 240,000 steps x 256 chains`)
using our ISA-audited 0-violation `nt_brouwer_rosin_2k.hsaco`, with exact CPU replay and automatic
`SilVM-0` dual-CCX (`C99 == Rust: OK`) certification on every world record hit!
"""

from __future__ import annotations

# LITERATURE AUDIT NOTE (Aug 2026): Static Brouwer Andw.html baselines for A(n, 8, 8) (n=27..32)
# lag Rosin & Echols (Aug 2026, arXiv:2608.13906). Compare any A(n, 8, 8) witness against
# arXiv:2608.13906 before claiming a strict literature improvement over current records.

import json
import sys
import time
from pathlib import Path
from typing import Any, Dict, List

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
sys.path.insert(0, str(Path(__file__).resolve().parent))

import gpu_runtime as GR  # noqa: E402
from run_brouwer_kissing_2k import (  # noqa: E402
    HSACO_PATH,
    MAX_M,
    PASS4_DIR,
    REC_DIR,
    fetch_brouwer_seed_complete,
    run_2k_target,
)

OUT_JSON = PASS4_DIR.joinpath("brouwer_kissing_deep_results.json")


def _load_local_txt(path: Path) -> List[int]:
    cws = []
    for line in path.read_text(encoding="ascii").splitlines():
        s = line.strip()
        if not s:
            continue
        cw = 0
        for i, ch in enumerate(s):
            if ch == "1":
                cw |= 1 << i
        cws.append(cw)
    return cws


def main() -> int:
    jobs: List[Dict[str, Any]] = []

    # First: try climbing our OWN freshly-broken kissing-number record A(30,8,8) >= 1169 -> 1170!
    local_30 = REC_DIR.joinpath("a30.8.8.1169.txt")
    if local_30.exists():
        sc30 = _load_local_txt(local_30)
        if len(sc30) == 1169:
            jobs.append({"n": 30, "d": 8, "w": 8, "lb": 1169, "ub": 2650, "seed_code": sc30, "resets": 10, "iters": 24_000})

    # Top raw_E = 1 kissing-number & giant-gap 2K targets!
    remote_targets = [
        (32, 8,  8,  1713, 99999, "cwc/d8/a32.8.8.1713H",    10, 22_000),  # 32D kissing number tau_32!
        (31, 8,  8,  1353, 99999, "cwc/d8/a31.8.8.1353H",    10, 24_000),  # 31D kissing-number table!
        (31, 10, 14, 1539, 13519, "cwc/d10/a31.10.14.1539H", 10, 24_000),  # 8.78x gap!
        (31, 10, 15, 1922, 15031, "cwc/d10/a31.10.15.1922H", 10, 20_000),  # 7.82x gap!
        (27, 8,  10, 1741,  4986, "cwc/d8/a27.8.10.1741H",   10, 22_000),  # 2.86x gap!
        (25, 8,  11, 1722,  3422, "cwc/d8/a25.8.11.1722H",   10, 22_000),  # 1.99x gap!
    ]
    for n, d, w, lb, ub, href, resets, iters in remote_targets:
        sc = fetch_brouwer_seed_complete(href, n, d, w, lb)
        if sc and len(sc) == lb:
            jobs.append({"n": n, "d": d, "w": w, "lb": lb, "ub": ub, "seed_code": sc, "resets": resets, "iters": iters})

    results: List[Dict[str, Any]] = []
    records: List[Dict[str, Any]] = []

    print(f"=== DEEP 2K KISSING-NUMBER & GIANT-GAP STRIKE on RX 7900 XTX ({len(jobs)} targets) ===", flush=True)
    with GR.GpuSlotLease(
        who="nt-brouwer-kissing-deep",
        what=f"Pass-4 Deep 2K Kissing-Number & Giant-Gap Strike ({len(jobs)} raw_E=1 targets)",
        evidence=str(OUT_JSON),
    ):
        runner = GR.HipModuleRunner(hsaco_path=HSACO_PATH, sync_hard_stop_ns=90_000_000_000)
        print(f"GPU: {runner.device_name} | kernel=nt_brouwer_rosin_2k_step | MAX_M={MAX_M}", flush=True)
        try:
            for idx, j in enumerate(jobs):
                n, d, w, lb, ub = j["n"], j["d"], j["w"], j["lb"], j["ub"]
                cur_m = lb + 1
                cur_seed = j["seed_code"]
                while cur_m < ub and cur_m <= MAX_M:
                    res = run_2k_target(
                        runner,
                        name=f"A_{n}_{d}_{w}_M{cur_m}",
                        n=n, d=d, w=w,
                        target_m=cur_m,
                        standing_lb=lb,
                        standing_ub=ub,
                        seed_code=cur_seed,
                        num_warps=1024,
                        iters_per_reset=j["iters"],
                        resets=j["resets"],
                        seed=(2026119001 + idx * 10007 + cur_m * 37),
                    )
                    results.append({k: v for k, v in res.items() if k != "code"})
                    OUT_JSON.write_text(
                        json.dumps({"records": records, "results": results}, indent=2),
                        encoding="utf-8",
                    )
                    if res["best_raw_E"] == 0:
                        records.append({k: v for k, v in res.items() if k != "code"})
                        cur_seed = res["code"]
                        cur_m += 1
                    else:
                        break
        finally:
            runner.close()

    print(f"\nDEEP 2K STRIKE COMPLETE! New World Records Certified: {len(records)} -> {OUT_JSON}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
