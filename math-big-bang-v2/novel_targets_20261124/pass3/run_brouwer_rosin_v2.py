"""Pass-3 World-Record Strike: No-Restart Cage-Expansion Rosin/Echols GPU Tabu (v2) + Exact-Clique LNS!

Launches a focused strike on our 9 live Nov-25-2026 Brouwer `raw_E = 1..3` world-record near-misses:
  TIER 1 (`raw_E = 1` — ONE SINGLE CONFLICTING PAIR FROM A LIVE WORLD RECORD!):
    * A(23, 10, 10) >= 55  (standing 54..116, OLD BSSS!)
    * A(24, 10, 9)  >= 57  (standing 56..116, OLD cyclic!)
    * A(29, 12, 11) >= 88  (standing 87..197, OLD cyclic!)
  TIER 2 (`raw_E = 3` — THREE PAIRS FROM A LIVE WORLD RECORD!):
    * A(24, 10, 10) >= 73  (standing 72..170)
    * A(27, 12, 12) >= 83  (standing 82..139)
    * A(26, 10, 9)  >= 92  (standing 91..213)
    * A(25, 10, 11) >= 126 (standing 125..379)
    * A(26, 10, 10) >= 131 (standing 130..397)
    * A(27, 10, 10) >= 163 (standing 162..555)

Every single E = 0 hit is bit-exact CPU replay verified AND dual-CCX certified in `SilVM-0` (`C99 == Rust: OK`)
AND immediately climbed `M -> M + 1 -> M + 2 -> ...`!
"""

from __future__ import annotations

import json
import struct
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
sys.path.insert(0, str(Path(__file__).resolve().parent))

import gpu_runtime as GR  # noqa: E402
from certify_novel_targets import _build_and_dual_verify, assemble_code_lb_checker  # noqa: E402
from nt_brouwer_orbit_gpu import generate_all_cw_words, lns_exact_clique_polish_cw  # noqa: E402
from run_brouwer_cw_tabu import _cw_to_str, pick_best_append_cw  # noqa: E402
from run_brouwer_pt import exact_raw_energy, rand_cw_py  # noqa: E402

PASS3_DIR = Path(r"E:\math-big-bang-v2\novel_targets_20261124\pass3")
HSACO_PATH = PASS3_DIR.joinpath("hsaco", "nt_brouwer_rosin_v2.hsaco")
V1_JSON = PASS3_DIR.joinpath("brouwer_cw_tabu_results.json")
REC_DIR = PASS3_DIR.joinpath("brouwer_world_records")
OUT_JSON = PASS3_DIR.joinpath("brouwer_rosin_v2_results.json")

MAX_M = 384
TABU_SZ = 256


def run_rosin_v2_target(
    runner: GR.HipModuleRunner,
    *,
    name: str,
    n: int,
    d: int,
    w: int,
    target_m: int,
    standing_lb: int,
    standing_ub: int,
    seed_code: List[int],
    num_warps: int = 4096,
    batches: int = 25,
    iters_per_batch: int = 12000,
    seed: int = 2026112577,
) -> Dict[str, Any]:
    """Run continuous no-restart cage-expansion Rosin/Echols GPU Tabu (v2)."""
    t0_ns = time.perf_counter_ns()
    init_codes = bytearray(num_warps * MAX_M * 4)
    init_E = bytearray(num_warps * 4)
    init_rngs = bytearray(num_warps * 8)

    base_rng = GR.SplitMix64(seed ^ 0xCAFEBABE12345678)
    # Build 64 diverse minimal-deficit single-append variants if len(seed_code) < target_m
    append_pool: List[int] = []
    if len(seed_code) < target_m:
        for _ in range(64):
            append_pool.append(pick_best_append_cw(seed_code, n, d, w, base_rng, trials=1000))

    for wid in range(num_warps):
        rv = GR.sg3_rng_u64(seed, 0, 1201, wid)
        struct.pack_into("<Q", init_rngs, wid * 8, rv)
        struct.pack_into("<I", init_E, wid * 4, 999_999)
        rng = GR.SplitMix64(rv ^ 0x55AA55AA55AA55AA)

        words = list(seed_code[:target_m])
        if len(words) < target_m and append_pool:
            words.append(append_pool[wid % len(append_pool)])
        while len(words) < target_m:
            cand = rand_cw_py(rng, n, w)
            if cand not in words:
                words.append(cand)

        # Diverse starting kicks: 1/4 pure unperturbed seed (0 kicks), 3/4 with 1..6 random swaps!
        n_kicks = 0 if (wid & 3) == 0 else (1 + ((wid >> 2) % 6))
        for _ in range(n_kicks):
            ki = int(rng.next_u64() % target_m)
            cw = words[ki]
            ones = [b for b in range(n) if (cw >> b) & 1]
            zeros = [b for b in range(n) if not ((cw >> b) & 1)]
            b1 = ones[int(rng.next_u64() % len(ones))]
            b0 = zeros[int(rng.next_u64() % len(zeros))]
            words[ki] = cw ^ (1 << b1) ^ (1 << b0)

        off = wid * MAX_M * 4
        for j, cw in enumerate(words):
            struct.pack_into("<I", init_codes, off + j * 4, cw)

    d_best_codes = runner.upload_bytes(bytes(init_codes))
    d_best_E = runner.upload_bytes(bytes(init_E))
    d_cur_codes = runner.upload_bytes(bytes(init_codes))
    d_cur_E = runner.upload_bytes(bytes(init_E))
    d_rng_states = runner.upload_bytes(bytes(init_rngs))
    d_tabu_mem = runner.zeros(num_warps * TABU_SZ * 4)

    global_best_E = 999_999
    global_best_code: List[int] = []
    total_gpu_ns = 0

    try:
        for b in range(batches):
            dec = runner.launch(
                "nt_brouwer_rosin_v2_step",
                total_threads=num_warps * 32,
                args=[
                    d_best_codes,
                    d_best_E,
                    d_cur_codes,
                    d_cur_E,
                    d_rng_states,
                    d_tabu_mem,
                    GR.u32(target_m),
                    GR.u32(n),
                    GR.u32(d),
                    GR.u32(w),
                    GR.u32(iters_per_batch),
                    GR.u32(b),
                ],
                block_x=32,
            )
            total_gpu_ns += dec.elapsed_ns

            e_raw = runner.download_bytes(d_best_E, num_warps * 4)
            es = struct.unpack(f"<{num_warps}I", e_raw)
            top_wid = 0
            top_e = es[0]
            for wi, ev in enumerate(es):
                if ev < top_e:
                    top_e = ev
                    top_wid = wi

            if top_e < global_best_E:
                all_raw = runner.download_bytes(d_best_codes, num_warps * MAX_M * 4)
                off = top_wid * MAX_M * 4
                cand = list(struct.unpack_from(f"<{target_m}I", all_raw, off))
                cpu_e, msg = exact_raw_energy(cand, n, d, w)
                if cpu_e != top_e:
                    raise RuntimeError(f"EXACT_REPLAY_MISMATCH {name} b={b}: gpu={top_e} != cpu={cpu_e} ({msg})")
                global_best_E = cpu_e
                global_best_code = cand
                print(
                    f"  [ROSIN-V2 {name} M={target_m}] batch {b+1}/{batches}: NEW_GPU_BEST raw_E={cpu_e} "
                    f"(standing {standing_lb}..{standing_ub}, gpu_ms={total_gpu_ns // 1_000_000})",
                    flush=True,
                )
                if cpu_e == 0:
                    break
    finally:
        for ptr in (d_best_codes, d_best_E, d_cur_codes, d_cur_E, d_rng_states, d_tabu_mem):
            runner.free(ptr)

    wall_ms = (time.perf_counter_ns() - t0_ns) // 1_000_000
    status = "WORLD_RECORD_E0" if (global_best_E == 0 and target_m > standing_lb) else f"NEAR_MISS_E{global_best_E}"
    print(
        f"[DONE ROSIN-V2 {name} M={target_m}] raw_E={global_best_E} (standing={standing_lb}..{standing_ub}) -> {status} "
        f"| gpu_ms={total_gpu_ns // 1_000_000} | wall_ms={wall_ms}",
        flush=True,
    )
    return {
        "name": name,
        "n": n,
        "d": d,
        "w": w,
        "target_m": target_m,
        "standing_lb": standing_lb,
        "standing_ub": standing_ub,
        "final_raw_E": global_best_E,
        "status": status,
        "gpu_ms": total_gpu_ns // 1_000_000,
        "wall_ms": wall_ms,
        "codewords_hex": [f"0x{cw:08x}" for cw in global_best_code],
    }


def main() -> int:
    REC_DIR.mkdir(parents=True, exist_ok=True)
    prog_code = assemble_code_lb_checker()
    v1_data = json.loads(V1_JSON.read_text(encoding="utf-8"))
    v1_by_name = {r["name"]: r for r in v1_data.get("results", [])}

    # Sort all v1 near-misses with raw_E <= 4 (TIER 1 raw_E=1 first!)
    strike_list = [r for r in v1_data.get("results", []) if 0 < r["final_raw_E"] <= 4]
    strike_list.sort(key=lambda r: (r["final_raw_E"], r["target_m"]))
    print(f"=== Pass-3 Rosin-V2 World-Record Strike: {len(strike_list)} targets at raw_E <= 4 ===", flush=True)
    for r in strike_list:
        print(f"  * {r['name']}: A({r['n']},{r['d']},{r['w']}) M={r['target_m']} (standing={r['standing_lb']}..{r['standing_ub']}) start raw_E={r['final_raw_E']}", flush=True)

    records: List[Dict[str, Any]] = []
    results: List[Dict[str, Any]] = []

    def _certify_record(n: int, d: int, w: int, m: int, lb: int, ub: int, cws: List[int], src_tag: str) -> None:
        e_chk, msg = exact_raw_energy(cws, n, d, w)
        assert e_chk == 0 and len(set(cws)) == m, f"Verify fail: {msg}"
        inp = [0x434F444556333031, n, d, w, m] + cws
        gas = max(400_000, m * m * 100 + m * 400)
        slab_fp = REC_DIR.joinpath(f"WORLD_RECORD_A_{n}_{d}_{w}_M{m}.slab")
        cert = _build_and_dual_verify(prog_code, inp, 4, gas, f"world_record_A_{n}_{d}_{w}_ge_{m}", slab_fp)
        txt_fp = REC_DIR.joinpath(f"a{n}.{d}.{w}.{m}.txt")
        txt_fp.write_text("\n".join(_cw_to_str(cw, n) for cw in cws) + "\n", encoding="ascii")
        rec = {
            "n": n, "d": d, "w": w, "old_standing_lb": lb, "standing_ub": ub,
            "new_certified_lb": m, "gain": m - lb, "source": src_tag, "txt_path": str(txt_fp), "cert": cert,
        }
        records.append(rec)
        print(
            f"\n  *** [LIVE NOV-25-2026 WORLD RECORD CERTIFIED!] A({n},{d},{w}) >= {m} "
            f"(BEATS BROUWER LB {lb} by +{m - lb} via {src_tag}!) | C99==Rust: {cert['verify_line']} ***\n",
            flush=True,
        )
        OUT_JSON.write_text(json.dumps({"records": records, "results": results}, indent=2), encoding="utf-8")

    # Quick Exact-Clique LNS strike on A(23,10,10) M=55 (raw_E=1) & A(24,10,9) M=57 (raw_E=1) first!
    for tname in ("A_23_10_10_M55", "A_24_10_9_M57"):
        r0 = v1_by_name.get(tname)
        if not r0:
            continue
        n, d, w, lb, ub = r0["n"], r0["d"], r0["w"], r0["standing_lb"], r0["standing_ub"]
        seed_cws = [int(h, 16) for h in r0["codewords_hex"]]
        print(f"\n--> [Exact-Clique LNS Strike] {tname} (C({n},{w}) exact pool, 25s budget)...", flush=True)
        all_w = generate_all_cw_words(n, w)
        pol = lns_exact_clique_polish_cw(seed_cws, all_w, d, time_budget_s=25.0, seed=20261125 + n)
        ep, _ = exact_raw_energy(pol, n, d, w)
        print(f"  [LNS {tname}] best M={len(pol)} E={ep} (standing={lb})", flush=True)
        if ep == 0 and len(pol) > lb:
            _certify_record(n, d, w, len(pol), lb, ub, pol, "Exact-Clique-LNS")

    # Deep Cage-Expansion Rosin-V2 GPU Strike on RX 7900 XTX (Slot 0)!
    print("\n=== Deep Cage-Expansion Rosin-V2 RX 7900 XTX Strike (Slot 0) ===", flush=True)
    with GR.GpuSlotLease(
        who="nt-brouwer-rosin-v2-s0",
        what="Pass-3 World-Record Strike: No-Restart Cage-Expansion Rosin-V2 GPU Tabu on raw_E=1..3 near-misses",
        evidence=str(OUT_JSON),
    ):
        runner = GR.HipModuleRunner(hsaco_path=HSACO_PATH, sync_hard_stop_ns=60_000_000_000)
        try:
            print(f"GPU: {runner.device_name} | warps=4096 | kernel=nt_brouwer_rosin_v2_step", flush=True)
            for idx, r0 in enumerate(strike_list):
                n, d, w, lb, ub = r0["n"], r0["d"], r0["w"], r0["standing_lb"], r0["standing_ub"]
                cur_m = r0["target_m"]
                cur_seed = [int(h, 16) for h in r0["codewords_hex"]]
                # Give TIER-1 (raw_E=1) 35 batches x 12,000 iters = 420,000 continuous tabu steps x 4,096 warps!
                is_tier1 = (r0["final_raw_E"] == 1)
                bts = 35 if is_tier1 else 20
                iters = 12000 if cur_m <= 100 else 7000

                while cur_m <= ub and cur_m <= MAX_M:
                    res = run_rosin_v2_target(
                        runner,
                        name=f"A_{n}_{d}_{w}_M{cur_m}",
                        n=n, d=d, w=w,
                        target_m=cur_m,
                        standing_lb=lb, standing_ub=ub,
                        seed_code=cur_seed,
                        num_warps=4096,
                        batches=bts,
                        iters_per_batch=iters,
                        seed=2026112600 + idx * 1009 + cur_m * 53,
                    )
                    results.append(res)
                    OUT_JSON.write_text(json.dumps({"records": records, "results": results}, indent=2), encoding="utf-8")
                    if res["final_raw_E"] == 0:
                        hit_cws = [int(h, 16) for h in res["codewords_hex"]]
                        _certify_record(n, d, w, cur_m, lb, ub, hit_cws, "Rosin-V2-GPU-Tabu")
                        cur_seed = hit_cws
                        cur_m += 1
                        bts = 25
                    else:
                        break
        finally:
            runner.close()

    print(f"\nROSIN-V2 STRIKE COMPLETE! World records certified: {len(records)} -> {OUT_JSON}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
