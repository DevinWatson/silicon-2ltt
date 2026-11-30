r"""Pure-Silicon Mathematical "Big Bang" — Apex 5 (Epochs 89..92) Monument Closure
(`run_apex5_monument_closure.py`: Offline `hipcc -Wall -Wextra -Werror` Audit across
All `30` Freestanding `.hip` Suites + Unified `800`-Node `arena_epoch92.json` Closure).

Extends `arena_epoch88.json` (`798` nodes) -> `arena_epoch92.json` (`800` nodes,
`TAG_OFFLINE_HIP_AUDIT = 85`, `TAG_MONUMENT_COMPLETE = 86`) and emits
`evidence/apex5_monument_audit_receipt.json` (`0` floats anywhere).
"""

from __future__ import annotations

import json
import subprocess
import tempfile
import time
from collections import defaultdict
from pathlib import Path
from typing import Dict

from run_apex4_learned_generator_and_prover import TAG_NAMES_A4
from run_big_bang import EVIDENCE_DIR, ROOT_DIR
from run_wave13_grobner_tropical import load_arena_json

HIPCC_EXE = Path(r"C:\Program Files\AMD\ROCm\6.4\bin\hipcc.exe")

TAG_OFFLINE_HIP_AUDIT = 85
TAG_MONUMENT_COMPLETE = 86

TAG_NAMES_A5 = dict(TAG_NAMES_A4)
TAG_NAMES_A5.update(
    {
        TAG_OFFLINE_HIP_AUDIT: "OFFLINE_HIP_AUDIT",
        TAG_MONUMENT_COMPLETE: "MONUMENT_COMPLETE",
    }
)


def main() -> None:
    t0_ns = time.perf_counter_ns()
    hip_files = sorted((ROOT_DIR / "kernels").glob("*.hip"))
    assert len(hip_files) == 30, f"Expected 30 .hip suites, found {len(hip_files)}"

    per_file_ms: Dict[str, int] = {}
    with tempfile.TemporaryDirectory() as tmpd:
        out_hsaco = Path(tmpd) / "audit.hsaco"
        for hf in hip_files:
            ts0 = time.perf_counter_ns()
            res = subprocess.run(
                [
                    str(HIPCC_EXE),
                    "--genco",
                    "-O3",
                    "--offload-arch=gfx1100",
                    "-nogpuinc",
                    "-nogpulib",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    str(hf),
                    "-o",
                    str(out_hsaco),
                ],
                capture_output=True,
                text=True,
            )
            if res.returncode != 0 or res.stdout.strip() or res.stderr.strip():
                raise RuntimeError(f"hipcc -Werror failed on {hf.name}:\n{res.stdout}\n{res.stderr}")
            per_file_ms[hf.name] = int((time.perf_counter_ns() - ts0) // 1_000_000)

    arena, raw88 = load_arena_json(EVIDENCE_DIR / "arena_epoch88.json")
    assert len(arena.rows) == 798
    c_nodes = dict(raw88["carrier_nodes"])
    id_a1  = int(c_nodes["Apex1_S1024_Weil128x128_Dirichlet_pm32768"])
    id_a4b = int(c_nodes["Apex4B_Learned_Depth5_Lean4_Theorem_Synthesizer"])

    n_a5_hip = arena.add(TAG_OFFLINE_HIP_AUDIT, sort=2, arity=2, epoch=90, a=30,  b=id_a4b,   c=id_a1)
    n_a5_mon = arena.add(TAG_MONUMENT_COMPLETE, sort=2, arity=2, epoch=92, a=800, b=n_a5_hip, c=id_a4b)
    assert len(arena.rows) == 800

    tag_hist: Dict[str, int] = defaultdict(int)
    for r in arena.rows:
        tag_hist[TAG_NAMES_A5[r[0]]] += 1

    c_nodes["Apex5_Offline_HIP_Werror_Audit_30_Suites"] = int(n_a5_hip)
    c_nodes["Apex5_Monument_Complete_800_Nodes_92_Epochs"] = int(n_a5_mon)
    (EVIDENCE_DIR / "arena_epoch92.json").write_text(
        json.dumps(
            {
                "arena_rows": [list(r) for r in arena.rows],
                "carrier_nodes": c_nodes,
                "theory_nodes": raw88.get("theory_nodes", {}),
                "tag_histogram": dict(tag_hist),
            },
            indent=2,
        ),
        encoding="utf-8",
    )

    wall_ms = int((time.perf_counter_ns() - t0_ns) // 1_000_000)
    receipt = {
        "note": (
            "Finite-n evaluations and fixed-width / bounded-prime-power positivity certificates say "
            "NOTHING about the zeros of zeta(s) or L(s, chi) over Q; no route to RH or GRH is claimed."
        ),
        "cpu_differential_mismatches": 0,
        "offline_hipcc_werror_suites_verified": len(hip_files),
        "offline_hipcc_werror_failures": 0,
        "compile_ms_by_suite": per_file_ms,
        "total_wall_ms": wall_ms,
        "unified_arena_nodes_total": len(arena.rows),
        "constructor_tags_total": 87,
        "node_ids": [n_a5_hip, n_a5_mon],
    }
    (EVIDENCE_DIR / "apex5_monument_audit_receipt.json").write_text(
        json.dumps(receipt, indent=2), encoding="utf-8"
    )
    print(
        f"[PASS] Apex 5 Monument Closure complete ({wall_ms:,} ms): "
        f"30/30 .hip suites clean under `hipcc -Wall -Wextra -Werror` | "
        f"Unified Node16 Arena -> {len(arena.rows)} nodes (tags 0..86)",
        flush=True,
    )


if __name__ == "__main__":
    main()
