r"""Master Runner for Live RX 7900 XTX Frontier Hunt B (`RH-Min`).

Executes Objectives B1 (High-Width Ring-2 Weil `N = 32..256` & Schur Mining), B2 (`>= 10^8` RX 7900 XTX
Carry-Dictionary + 6-System Beurling Pruning + 12 Promoted Closed Ring-2 Theorems), B3 (Li `1..32` &
7 High-CA Factored Lagarias/Robin Ring-2 Certs), and B4 (Clean-Room `flint`/`sympy` Oracle + Tier-1/HSACO
Audit), emitting the fail-closed, zero-float, BLAKE3-bound receipt `evidence/hunts/hunt_b_rhmin.json`.
"""

from __future__ import annotations

import argparse
import json
import sys
import time
from pathlib import Path
from typing import Any, Dict, List

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import gpu_runtime as GR  # noqa: E402
import verify_v3 as V3  # noqa: E402
from hunts.hunt_b_rhmin import carry_beurling_hunt as B2  # noqa: E402
from hunts.hunt_b_rhmin import high_ca_robin_li32 as B3  # noqa: E402
from hunts.hunt_b_rhmin import verify_hunt_b as VB  # noqa: E402
from hunts.hunt_b_rhmin import weil_highwidth as B1  # noqa: E402

RECEIPT_PATH: Path = REPO_ROOT.joinpath("evidence", "hunts", "hunt_b_rhmin.json")
OUT_DIR: Path = Path(r"E:\math-big-bang-v2\hunts\hunt_b")

SCOPE_DISCLAIMER: str = (
    "Live RX 7900 XTX Frontier Hunt B (RH-Min) research receipt. NO route to proving or disproving "
    "the Riemann Hypothesis is claimed by anyone and none is known. Finite-width Weil positivity "
    "(N in {32, 64, 128, 256}), Schur/LDLT pivot structure mining, finite Li positivity (k = 1..32), "
    "finite-n Lagarias and Robin checks on colossally abundant integers (55440..6983776800), "
    "10^8-evaluation F_2[x] vs. Z carry-dictionary scans, and 6-system Beurling off-line-zero "
    "falsification experiments are certified finite laboratory artifacts and prove NOTHING about "
    "the location of Riemann zeta zeros."
)

PAPER_INPUTS: List[Dict[str, str]] = [
    {"id": "WEIL-1952", "citation": "A. Weil (1952), Sur les 'formules explicites' de la theorie des nombres premiers"},
    {"id": "BOMBIERI-2000", "citation": "E. Bombieri (2000), Problems of the Millennium: The Riemann Hypothesis (CMI)"},
    {"id": "LI-1997", "citation": "X.-J. Li (1997), The positivity of a sequence of numbers and the Riemann hypothesis, J. Number Theory 65"},
    {"id": "BOMBIERI-LAGARIAS-1999", "citation": "E. Bombieri & J. C. Lagarias (1999), Complements to Li's criterion for the Riemann hypothesis"},
    {"id": "ROBIN-1984", "citation": "G. Robin (1984), Grandes valeurs de la fonction somme des diviseurs et hypothese de Riemann"},
    {"id": "LAGARIAS-2002", "citation": "J. C. Lagarias (2002), An elementary problem equivalent to the Riemann hypothesis, Amer. Math. Monthly 109"},
    {"id": "DMV-2006", "citation": "H. G. Diamond, H. L. Montgomery, U. M. A. Vorhauer (2006), Beurling primes with large oscillation, Math. Ann. 334"},
    {"id": "WEIL-1948", "citation": "A. Weil (1948), Sur les courbes algebriques et les varietes qui s'en deduisent (RH for function fields over F_q)"},
    {"id": "ALAOGLU-ERDOS-1944", "citation": "L. Alaoglu & P. Erdos (1944), On highly composite and similar numbers (Colossally abundant numbers)"},
]


def _b3_file(path: Path) -> str:
    return GR.blake3_hash(path.read_bytes()).hex()


def run_all_hunt_b(*, require_dossier: bool = False) -> Dict[str, Any]:
    t0 = time.perf_counter_ns()
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    RECEIPT_PATH.parent.mkdir(parents=True, exist_ok=True)

    # Run Objectives B1, B2, B3
    res_b1 = B1.run_objective_b1(OUT_DIR)
    res_b2 = B2.run_objective_b2(OUT_DIR)
    res_b3 = B3.run_objective_b3(OUT_DIR)

    # Run Clean-Room Verifier + Flint/SymPy Oracle (pre-receipt)
    res_b4_pre = VB.run_verify_hunt_b(require_receipt=False, require_dossier=require_dossier, slab_dir=OUT_DIR)

    # Build live BLAKE3 source->binary bindings checked by `verify_v3.verify_receipt_binding`
    hip_src = REPO_ROOT.joinpath("hunts", "hunt_b_rhmin", "bb3_hunt_b_carry.hip")
    c99_src = REPO_ROOT.joinpath("check", "siv3_check.c")
    rust_src = REPO_ROOT.joinpath("crates", "siv3-cli", "src", "main.rs")
    mc_path = REPO_ROOT.joinpath("hunts", "hunt_b_rhmin", "MECHANISM_CARD.md")

    artifacts = [
        {
            "name": "bb3_hunt_b_carry.hsaco",
            "src_path": "hunts/hunt_b_rhmin/bb3_hunt_b_carry.hip",
            "src_blake3": _b3_file(hip_src),
            "bin_path": str(B2.HSACO_HUNT_B),
            "bin_blake3": _b3_file(B2.HSACO_HUNT_B),
            "flags": "--genco --offload-arch=gfx1100 -nogpuinc -nogpulib -O3 -std=c++17 -Wall -Wextra -Werror",
        },
        {
            "name": "siv3_check_gcc_o2.exe",
            "src_path": "check/siv3_check.c",
            "src_blake3": _b3_file(c99_src),
            "bin_path": str(B1.C99_BIN),
            "bin_blake3": _b3_file(B1.C99_BIN),
            "flags": "-std=c99 -O2 -Wall -Wextra -Werror -fno-strict-aliasing",
        },
        {
            "name": "siv3.exe",
            "src_path": "crates/siv3-cli/src/main.rs",
            "src_blake3": _b3_file(rust_src),
            "bin_path": str(B1.RUST_BIN),
            "bin_blake3": _b3_file(B1.RUST_BIN),
            "flags": "cargo build --release -p siv3-cli",
        },
    ]

    total_wall_ns = time.perf_counter_ns() - t0
    receipt: Dict[str, Any] = {
        "hunt_id": "hunt_b_rhmin",
        "verdict": "PASS" if res_b4_pre["verdict"] == "PASS" else "FAIL",
        "scope_disclaimer": SCOPE_DISCLAIMER,
        "paper_inputs": PAPER_INPUTS,
        "mechanism_card": {
            "path": "hunts/hunt_b_rhmin/MECHANISM_CARD.md",
            "blake3": _b3_file(mc_path),
        },
        "artifacts": artifacts,
        "objective_b1_weil_highwidth": res_b1,
        "objective_b2_carry_beurling_gpu": res_b2,
        "objective_b3_li32_high_ca_robin": res_b3,
        "objective_b4_cleanroom_verification": res_b4_pre,
        "total_wall_ns": total_wall_ns,
    }

    RECEIPT_PATH.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")

    # Fail-closed Tier-1 + live receipt-binding check on the emitted JSON receipt!
    rec_rel = RECEIPT_PATH.relative_to(REPO_ROOT).as_posix()
    _, jv = V3.scan_json_file(RECEIPT_PATH, rec_rel)
    bv = V3.verify_receipt_binding(REPO_ROOT, RECEIPT_PATH)
    assert not jv, f"Receipt JSON Tier-1 violations: {jv}"
    assert not bv, f"Receipt binding violations: {bv}"
    assert RECEIPT_PATH.stat().st_size < V3.MAX_REPO_FILE_BYTES, "Receipt exceeds 1MB repo file limit!"

    print(
        f"[HUNT-B MASTER] VERDICT={receipt['verdict']} | receipt={rec_rel} ({RECEIPT_PATH.stat().st_size} B) | "
        f"JSON_VIOLS=0 | BIND_VIOLS=0 | wall_ms={total_wall_ns // 1_000_000}"
    )
    return receipt


def main() -> int:
    ap = argparse.ArgumentParser(description="Run full Frontier Hunt B (RH-Min) and emit evidence receipt")
    ap.add_argument("--require-dossier", action="store_true")
    args = ap.parse_args()
    run_all_hunt_b(require_dossier=args.require_dossier)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
