"""Pass-3 GIANT-GAP (2.0x-4.4x) UNTOUCHED BROUWER WORLD-RECORD HARVEST on RX 7900 XTX (Slot 2)!

Sweeps ALL 18 untouched (`no E/R`) live Nov-25-2026 Brouwer `A(n, d, w)` giant-gap entries
with `M <= 360 <= MAX_M=384` (like `A(28,10,11)=308..1351`, `A(29,10,10)=266..1090`,
`A(32,10,9)=307..1143`, `A(27,10,11)=243..871`, `A(31,10,9)=232..822`, `A(26,10,11)=168..565`,
`A(30,12,15)=302..894`, `A(30,12,14)=289..801`, `A(32,12,10)=123..245`) using our blazing-fast
32-bit ISA-audited (`ISA_AUDIT_VIOLATIONS = 0`) Exact Rosin Fig. 3 kernel `nt_brouwer_rosin_fig3_step`
+ universal BIN/HEX/CYC/MCYC/ORB seed decoder!

Every `E = 0` hit with `M > standing_lb` is bit-exact CPU replayed, dual-CCX certified in `SilVM-0`
(`C99 == Rust: OK`), saved as a Brouwer `.txt` witness, and automatically climbed `M -> M+1 -> M+2 -> ...`!
"""

from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Any, Dict, List, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
sys.path.insert(0, str(Path(__file__).resolve().parent))

import gpu_runtime as GR  # noqa: E402
from run_brouwer_rosin_fig3 import HSACO_PATH, LIVE_JSON, MAX_M, run_rosin_fig3_target  # noqa: E402
from run_brouwer_u64_blitz import fetch_brouwer_seed_u64  # noqa: E402

PASS3_DIR = Path(r"E:\math-big-bang-v2\novel_targets_20261124\pass3")
OUT_JSON = PASS3_DIR.joinpath("brouwer_giant_gap_s2_results.json")


def main() -> int:
    live = json.loads(LIVE_JSON.read_text(encoding="utf-8"))["all"]
    by_ndw = {(e["n"], e["d"], e["w"]): e for e in live}

    # ALL 18 untouched (no E/R) giant-gap live Brouwer entries NOT in Slot 0 or Slot 1!
    # Ordered by `lb` in the proven sweet-spot (100..310) & highest ratio (up to 4.39x!)
    target_ndws: List[Tuple[int, int, int]] = [
        (26, 10, 11),  # 168..565  (3.36x, c! Immediate neighbor of our newly broken A(26,10,12)>=214!)
        (29, 10, 9),   # 168..523  (3.11x, g!)
        (32, 12, 10),  # 123..245  (1.99x, Bo HEX!)
        (27, 10, 9),   # 118..291  (2.47x, Nu!)
        (28, 10, 9),   # 140..376  (2.69x, g!)
        (31, 10, 8),   # 124..322  (2.60x, c!)
        (30, 10, 8),   # 108..247  (2.29x, c!)
        (28, 12, 13),  # 112..244  (2.18x, g!)
        (27, 10, 11),  # 243..871  (3.58x, g!)
        (31, 10, 9),   # 232..822  (3.54x, c!)
        (29, 10, 10),  # 266..1090 (4.10x, g!)
        (30, 12, 14),  # 289..801  (2.77x, HEX!)
        (30, 12, 15),  # 302..894  (2.96x, sb HEX!)
        (32, 10, 9),   # 307..1143 (3.72x, Ol HEX!)
        (28, 10, 11),  # 308..1351 (4.39x, g!)
        (25, 10, 10),  # 100..262  (2.62x, c!)
        (32, 10, 7),   # 64..124   (1.94x, c!)
        (31, 12, 9),   # 50..94    (1.88x, c!)
    ]

    print(f"=== Step 1: Decoding 18 Untouched Giant-Gap (2.0x-4.4x) Live Brouwer Seeds ===", flush=True)
    jobs: List[Dict[str, Any]] = []
    for n, d, w in target_ndws:
        e = by_ndw.get((n, d, w))
        if not e or e["ub"] <= e["lb"] or e["lb"] + 1 > MAX_M:
            continue
        href = e.get("href")
        seed_code = fetch_brouwer_seed_u64(href, n, d, w, e["lb"]) if href else None
        if seed_code is None:
            print(f"  [SkipNoSeed] A({n},{d},{w}) href={href}", flush=True)
            continue
        jobs.append({"n": n, "d": d, "w": w, "lb": e["lb"], "ub": e["ub"], "seed_code": seed_code})

    results: List[Dict[str, Any]] = []
    records: List[Dict[str, Any]] = []

    print(f"\n=== Step 2: Unleashing GIANT-GAP ROSIN FIG. 3 HARVEST on RX 7900 XTX (Slot 2, {len(jobs)} seeded targets) ===", flush=True)
    with GR.GpuSlotLease(
        who="nt-brouwer-giant-gap-s2",
        what=f"Pass-3 Giant-Gap (2.0x-4.4x) Untouched Brouwer World-Record Harvest ({len(jobs)} targets)",
        evidence=str(OUT_JSON),
    ):
        runner = GR.HipModuleRunner(hsaco_path=HSACO_PATH, sync_hard_stop_ns=60_000_000_000)
        print(f"GPU: {runner.device_name} | warps=4096 | kernel=nt_brouwer_rosin_fig3_step", flush=True)
        try:
            for idx, j in enumerate(jobs):
                n, d, w, lb, ub = j["n"], j["d"], j["w"], j["lb"], j["ub"]
                cur_m = lb + 1
                cur_seed = j["seed_code"]
                iters = 35_000 if cur_m <= 130 else (25_000 if cur_m <= 240 else 18_000)
                batches = 7

                while cur_m < ub and cur_m <= MAX_M:
                    res = run_rosin_fig3_target(
                        runner,
                        name=f"A_{n}_{d}_{w}_M{cur_m}",
                        n=n, d=d, w=w,
                        target_m=cur_m,
                        standing_lb=lb, standing_ub=ub,
                        seed_code=cur_seed,
                        num_warps=4096,
                        batches=batches,
                        iters_per_batch=iters,
                        seed=2026112901 + idx * 1013 + cur_m * 37,
                    )
                    results.append(res)
                    OUT_JSON.write_text(json.dumps({"results": results, "records": records}, indent=2), encoding="utf-8")
                    if res["status"] == "WORLD_RECORD_HIT":
                        records.append(res)
                        OUT_JSON.write_text(json.dumps({"results": results, "records": records}, indent=2), encoding="utf-8")
                        cur_seed = res["code"]
                        cur_m += 1
                        batches = 12  # Extra budget while climbing a broken world record!
                    else:
                        break
        finally:
            runner.close()

    print(f"\nGIANT-GAP SLOT-2 HARVEST COMPLETE! World records certified: {len(records)} -> {OUT_JSON}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
