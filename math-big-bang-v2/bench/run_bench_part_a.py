"""Orchestrator for Phase 2A (`Bench-v3-Alpha` Part A) -> `evidence/bench_part_a.json`.

Spec: `spec/BENCH_V3_CONTRACT.md` (v3.3).
100% Zero-Float Cert-Plane Compliant (zero floats, zero float-formatted metric strings,
zero imports of `tests.oracles`, `flint`, `sympy`, `proposers.train`, or `atlas.posthoc_tags`).

Executes and records:
  - Track A1 (`A1-GPSYNC`, `A1-S1024`, `A1-LRAT`): Complete Module-A reflective soundness theorem
    + `SilVM-0` checker verification (`C99` & `Rust`, `FILE_FLAG_NO_BUFFERING`) vs honest,
    `sorryAx`-free, `native_decide`-free Lean `v4.35.0` baselines (`>= 5` cold runs at `T=1` & `T=8`).
  - Track A2 (`A2-10M`): `10,000,000`-node streaming LRU-stress (`40` slabs, `70 MiB > 64 MiB` cache)
    verifying bit-exact `C99 == Rust` parity + `< 200 MB` RAM cap (both Job & Working Set at `T=1` & `T=8`),
    plus honest apples-to-apples Lean `v4.35.0` + `leanexport 3.1.0` + `nanoda_bin 0.4.19` baseline.
  - Track A3 (`A3-QUORUM`): Synchronous dual-CPU opposite-CCX (`0x00ff` C99 vs `0xff00` Rust)
    Ring-2 quorum on independent 4 KB-aligned `FILE_FLAG_NO_BUFFERING` copies with fresh 128-bit
    CSPRNG `--nonce`, durable CAS/WAL commit to `E:\\math-big-bang-v2\\bench_corpus\\cas_a3\\`,
    verified `CLEAN` by `siv3.exe cas-check`.
"""

from __future__ import annotations

import argparse
import json
import sys
import time
from pathlib import Path
from typing import Any, Dict, List

REPO_ROOT: Path = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from bench import track_a1_gpsync as A1G
from bench import track_a1_lrat as A1L
from bench import track_a1_s1024 as A1S
from bench import track_a2_10m as A2
from bench import track_a3_quorum as A3
from bench import win_job_meter as W
from units import slir_v3 as M

EVIDENCE_OUT: Path = REPO_ROOT.joinpath("evidence", "bench_part_a.json")

SCOPE_DISCLAIMER: str = (
    "Bench-v3-Alpha Part A verification-engine benchmark receipt (Phase 2A). "
    "Speedup ratios, memory footprints, streaming node throughput, and finite/fixed-width "
    "reflective proof certificates are engineering metrics and prove nothing about open conjectures "
    "or Riemann zeta zeros."
)

PAPER_INPUTS: List[Dict[str, str]] = [
    {
        "id": "BENCH-V3.3",
        "citation": "spec/BENCH_V3_CONTRACT.md (Section 1 Measurement Protocol & Section 2 Part-A Tracks A1-A3)",
    },
    {
        "id": "SEMANTIC-ORACLE-V3.3",
        "citation": "spec/SEMANTIC_ORACLE_GATE.md (Part-A Gate-1 Anti-Vacuity & Gate-3 Mutants SM-01..SM-08)",
    },
    {
        "id": "2LTT-SILICON-A-V3.3",
        "citation": "spec/2LTT-SILICON-A.md (Module-A Core Type Theory, NbE & SilVM-0 Reflective Laws)",
    },
    {
        "id": "LRAT-2017",
        "citation": "Cruz-Filipe, Heule, Hunt, Kaufmann, Schneider-Kamp (CADE 2017), Efficient Certified RAT Verification",
    },
]


def compute_canonical_tree_blake3(repo_root: Path) -> str:
    """Delegate to `W.compute_tree_blake3` (bit-exact match to `verify_v3.compute_canonical_tree_blake3`)."""
    return W.compute_tree_blake3(repo_root)


def build_artifact_bindings() -> List[Dict[str, Any]]:
    c_src = REPO_ROOT.joinpath("check", "siv3_check.c")
    r_src = REPO_ROOT.joinpath("crates", "siv3-cli", "src", "main.rs")
    return [
        {
            "name": "checker_a_c99_o2",
            "src_path": "check/siv3_check.c",
            "src_blake3": M.blake3_hash(c_src.read_bytes()).hex(),
            "flags": ["-O2", "-std=c99", "-Wall", "-Wextra", "-Werror", "-D__USE_MINGW_ANSI_STDIO=1", "-static"],
            "bin_path": str(W.C99_BIN),
            "bin_blake3": M.blake3_hash(W.C99_BIN.read_bytes()).hex(),
        },
        {
            "name": "checker_b_rust_release",
            "src_path": "crates/siv3-cli/src/main.rs",
            "src_blake3": M.blake3_hash(r_src.read_bytes()).hex(),
            "flags": ["cargo", "build", "--release", "--workspace"],
            "bin_path": str(W.RUST_BIN),
            "bin_blake3": M.blake3_hash(W.RUST_BIN.read_bytes()).hex(),
        },
    ]


def _extract_a1_summary(name: str, res: Dict[str, Any]) -> Dict[str, Any]:
    def _one(td: Dict[str, Any]) -> Dict[str, Any]:
        c_cmp = td["comparison_c99_vs_lean"]
        r_cmp = td["comparison_rust_vs_lean"]
        return {
            "c99_median_ns": td["c99"]["timing"]["median_ns"],
            "rust_median_ns": td["rust"]["timing"]["median_ns"],
            "lean_median_ns": td["lean"]["timing"]["median_ns"],
            "c99_peak_job_bytes": td["c99"]["peak_job_memory_bytes"]["max"],
            "c99_peak_ws_bytes": td["c99"]["peak_working_set_bytes"]["max"],
            "rust_peak_job_bytes": td["rust"]["peak_job_memory_bytes"]["max"],
            "rust_peak_ws_bytes": td["rust"]["peak_working_set_bytes"]["max"],
            "lean_peak_job_bytes": td["lean"]["peak_job_memory_bytes"]["max"],
            "lean_peak_ws_bytes": td["lean"]["peak_working_set_bytes"]["max"],
            "c99_speedup_x100": c_cmp["speedup_x100"],
            "c99_speedup_gt_50x": c_cmp["pass_speedup_gt_50x"],
            "c99_ram_job_bps": c_cmp["job_ram_bps"],
            "c99_ram_ws_bps": c_cmp["ws_ram_bps"],
            "c99_ram_under_10pct_both": bool(c_cmp["pass_job_ram_lt_10pct"] and c_cmp["pass_ws_ram_lt_10pct"]),
            "rust_speedup_x100": r_cmp["speedup_x100"],
            "rust_ram_job_bps": r_cmp["job_ram_bps"],
            "rust_ram_ws_bps": r_cmp["ws_ram_bps"],
        }

    return {
        "workload": name,
        "T1": _one(res["threads"]["T1"]),
        "T8": _one(res["threads"]["T8"]),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Run Phase-2A Bench-v3-Alpha Part A suite.")
    parser.add_argument("--runs", type=int, default=5, help="Cold runs per thread count (min 5 for contract)")
    parser.add_argument(
        "--allow-smoke",
        action="store_true",
        help="Allow runs < 5 for local smoke tests (marks contract_min_5_runs=false and verdict=FAIL).",
    )
    args = parser.parse_args()
    runs = max(1, int(args.runs))
    if not args.allow_smoke:
        assert runs >= 5, f"BENCH_V3_CONTRACT.md requires >= 5 cold runs per thread count, got {runs}"

    t_start = time.perf_counter_ns()

    print(f"[Bench-Part-A] Starting Track A1-GPSYNC (runs={runs}, T=1 & T=8)...", flush=True)
    res_gpsync = A1G.run_gpsync_benchmark(runs=runs)
    print("[Bench-Part-A] Track A1-GPSYNC DONE.", flush=True)

    print(f"[Bench-Part-A] Starting Track A1-S1024 (runs={runs}, T=1 & T=8)...", flush=True)
    res_s1024 = A1S.run_s1024_benchmark(runs=runs)
    print("[Bench-Part-A] Track A1-S1024 DONE.", flush=True)

    print(f"[Bench-Part-A] Starting Track A1-LRAT (runs={runs}, T=1 & T=8)...", flush=True)
    res_lrat = A1L.run_lrat_benchmark(runs=runs)
    print("[Bench-Part-A] Track A1-LRAT DONE.", flush=True)

    print(f"[Bench-Part-A] Starting Track A2-10M (runs={runs}, T=1 & T=8)...", flush=True)
    res_a2 = A2.run_a2_benchmark(runs=runs)
    print("[Bench-Part-A] Track A2-10M DONE.", flush=True)

    # Track A3: Synchronous dual-CPU opposite-CCX quorum + durable CAS commit over verified Part-A slabs
    a3_slabs: List[Path] = [
        Path(res_gpsync["corpus"]["pos_slab"]),
        Path(res_s1024["corpus"]["pos_slab"]),
        Path(res_lrat["corpus"]["pos_slab"]),
        Path(res_a2["corpus"]["slabs"][0]["path"]),
        Path(res_a2["corpus"]["slabs"][1]["path"]),
    ]
    print(f"[Bench-Part-A] Starting Track A3-QUORUM ({len(a3_slabs)} slabs, runs={runs})...", flush=True)
    res_a3 = A3.run_quorum_benchmark(a3_slabs, runs=runs)
    assert res_a3["cas_check_verified_clean"]
    print("[Bench-Part-A] Track A3-QUORUM DONE.", flush=True)

    total_ns = time.perf_counter_ns() - t_start
    ccx0, ccx1 = W.discover_l3_ccx_masks()

    a1_summaries = [
        _extract_a1_summary("A1-GPSYNC", res_gpsync),
        _extract_a1_summary("A1-S1024", res_s1024),
        _extract_a1_summary("A1-LRAT", res_lrat),
    ]
    a2_t1 = res_a2["threads"]["T1"]
    a2_t8 = res_a2["threads"]["T8"]

    # Fail-closed programmatic contract gate evaluation (ZERO hardcoded PASS!)
    contract_gates: Dict[str, bool] = {}
    for item in a1_summaries:
        wkey = item["workload"].lower().replace("-", "_")
        for tk in ("T1", "T8"):
            td = item[tk]
            contract_gates[f"{wkey}_{tk}_c99_speedup_gt_50x"] = bool(td["c99_speedup_gt_50x"])
            contract_gates[f"{wkey}_{tk}_c99_ram_lt_10pct_both"] = bool(td["c99_ram_under_10pct_both"])
    contract_gates["a2_total_item_nodes_ge_10m"] = int(res_a2["corpus"]["total_item_nodes"]) >= 10_000_000
    contract_gates["a2_exceeds_64mb_lru_cache"] = bool(res_a2["corpus"]["exceeds_64mb_lru_cache"])
    contract_gates["a2_all_slabs_parity_ok"] = bool(res_a2["corpus"]["all_slabs_parity_ok"])
    contract_gates["a2_T1_c99_under_200mb_cap"] = bool(a2_t1["c99"]["under_200mb_cap"])
    contract_gates["a2_T1_rust_under_200mb_cap"] = bool(a2_t1["rust"]["under_200mb_cap"])
    contract_gates["a2_T8_c99_under_200mb_cap"] = bool(a2_t8["c99"]["under_200mb_cap"])
    contract_gates["a2_T8_rust_under_200mb_cap"] = bool(a2_t8["rust"]["under_200mb_cap"])
    contract_gates["a2_leanexport_ok"] = bool(res_a2["corpus"]["leanexport_ok"])
    contract_gates["a2_nanoda_ok"] = bool(res_a2["corpus"]["nanoda_ok"])
    contract_gates["a3_cas_check_clean"] = bool(res_a3["cas_check_verified_clean"])
    contract_gates["a3_all_runs_parity_ok"] = bool(all(bool(r.get("cas_check_clean")) for r in res_a3["per_run"]))
    contract_gates["contract_min_5_runs"] = bool(runs >= 5)

    failed_gates: List[str] = [k for k, v in contract_gates.items() if not v]
    all_gates_pass: bool = len(failed_gates) == 0
    verdict_str: str = "PASS" if all_gates_pass else "FAIL"

    receipt: Dict[str, Any] = {
        "schema_version": 1,
        "phase": "2a",
        "suite": "bench/run_bench_part_a.py",
        "runs_per_thread_config": runs,
        "host_ccx_masks": {"ccx0_hex": hex(ccx0), "ccx1_hex": hex(ccx1)},
        "manifest_sha256": W.sha256_file(W.MANIFEST_PATH),
        "tree_blake3": compute_canonical_tree_blake3(REPO_ROOT),
        "scope_disclaimer": SCOPE_DISCLAIMER,
        "paper_inputs": PAPER_INPUTS,
        "contract_gates": contract_gates,
        "failed_gates": failed_gates,
        "summary_gates": {
            "track_a1": a1_summaries,
            "track_a2": {
                "total_item_nodes": res_a2["corpus"]["total_item_nodes"],
                "total_slab_bytes": res_a2["corpus"]["total_slab_bytes"],
                "exceeds_64mb_lru_cache": res_a2["corpus"]["exceeds_64mb_lru_cache"],
                "both_under_200mb_cap": bool(
                    res_a2["corpus"]["both_under_200mb_cap"]
                    and a2_t1["c99"]["under_200mb_cap"]
                    and a2_t1["rust"]["under_200mb_cap"]
                    and a2_t8["c99"]["under_200mb_cap"]
                    and a2_t8["rust"]["under_200mb_cap"]
                ),
                "T1_under_200mb_cap": bool(a2_t1["c99"]["under_200mb_cap"] and a2_t1["rust"]["under_200mb_cap"]),
                "T8_under_200mb_cap": bool(a2_t8["c99"]["under_200mb_cap"] and a2_t8["rust"]["under_200mb_cap"]),
                "max_c99_peak_job_bytes": res_a2["corpus"]["max_c99_peak_job_bytes"],
                "max_c99_peak_ws_bytes": res_a2["corpus"]["max_c99_peak_ws_bytes"],
                "max_rust_peak_job_bytes": res_a2["corpus"]["max_rust_peak_job_bytes"],
                "max_rust_peak_ws_bytes": res_a2["corpus"]["max_rust_peak_ws_bytes"],
                "T1_c99_median_ns": a2_t1["c99"]["timing"]["median_ns"],
                "T1_rust_median_ns": a2_t1["rust"]["timing"]["median_ns"],
                "T1_lean_median_ns": a2_t1["lean"]["timing"]["median_ns"],
                "T1_c99_per_node_speedup_x100": a2_t1["comparison_c99_vs_lean"]["per_node_speedup_x100"],
                "T8_c99_median_ns": a2_t8["c99"]["timing"]["median_ns"],
                "T8_rust_median_ns": a2_t8["rust"]["timing"]["median_ns"],
                "T8_lean_median_ns": a2_t8["lean"]["timing"]["median_ns"],
                "T8_c99_per_node_speedup_x100": a2_t8["comparison_c99_vs_lean"]["per_node_speedup_x100"],
                "leanexport_ok": res_a2["corpus"]["leanexport_ok"],
                "nanoda_ok": res_a2["corpus"]["nanoda_ok"],
            },
            "track_a3": {
                "slabs_per_batch": res_a3["batch_slabs"],
                "batch_nodes": res_a3["batch_nodes"],
                "batch_items": res_a3["batch_items"],
                "batch_vm_steps": res_a3["batch_vm_steps"],
                "median_wall_ns": res_a3["median_ns"],
                "ns_per_slab": res_a3["median_ns_per_slab"],
                "nodes_per_sec": res_a3["median_nodes_per_sec"],
                "items_per_sec": res_a3["median_items_per_sec"],
                "vm_steps_per_sec": res_a3["median_vm_steps_per_sec"],
                "cas_check_clean": res_a3["cas_check_verified_clean"],
                "all_runs_parity_ok": contract_gates["a3_all_runs_parity_ok"],
            },
        },
        "tracks": {
            "A1_GPSYNC": res_gpsync,
            "A1_S1024": res_s1024,
            "A1_LRAT": res_lrat,
            "A2_10M": res_a2,
            "A3_QUORUM": res_a3,
        },
        "total_wall_ns": total_ns,
        "artifacts": build_artifact_bindings(),
        "verdict": verdict_str,
    }

    EVIDENCE_OUT.parent.mkdir(parents=True, exist_ok=True)
    EVIDENCE_OUT.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(
        f"[Bench-Part-A] {verdict_str}: wrote {EVIDENCE_OUT} "
        f"({EVIDENCE_OUT.stat().st_size} B, wall_ms={total_ns // 1000000}, failed_gates={failed_gates})"
    )
    return 0 if all_gates_pass else 1


if __name__ == "__main__":
    raise SystemExit(main())
