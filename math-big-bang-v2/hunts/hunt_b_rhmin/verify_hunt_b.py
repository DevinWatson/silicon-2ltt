r"""Clean-Room Off-Cert-Plane Orchestrated Verifier for Frontier Hunt B (`RH-Min`).

100% Pure-Integer Zero-Float Cert-Plane Compliant (NO `flint`/`sympy` imports here!
Invokes `tests/oracles/oracle_hunt_b.py` as an isolated child subprocess so `verify_v3.py`
Tier-1 `ORACLE_ONLY_MODULES` & `IMPORT_DAG_VIOLATION` stay 100% clean!).

Checks:
  1. `verify_v3` Tier-1 scans across ALL Hunt B files (`.py`, `.hip`, `.md`, `.json`, `oracle_hunt_b.py`).
  2. `verify_v3.inspect_hsaco_file` on `E:\math-big-bang-v2\hunts\hsaco\bb3_hunt_b_carry.hsaco`
     (`0` AMDGCN FP ops, `0` scratch/spills, Wave32, LDS <= 32 KiB, VGPR <= 96).
  3. `verify_v3.verify_receipt_binding` on `evidence/hunts/hunt_b_rhmin.json` (when present or required).
  4. Hygiene: `0` `__pycache__` / `.pyc` / `.pyo`, every repo file `< 1,000,000` B.
  5. Subprocess-isolated `tests/oracles/oracle_hunt_b.py` (`python-flint 0.9.0` + `sympy 1.14.0`):
     - Direct Zone-A `WORD_SLICE_LIT` re-decoding on ALL 11 `.slab` slabs (`0` dead slices, `0` uncovered arena words, `axiom_mask = 0`, `slab_caps = 0`, opposite-CCX `C99 == Rust` parity!).
     - `flint.fmpz_mat` exact integer `Q^2 W - L D L^T = R_sdd` + independent `flint.arb` LDLT on `N in {32, 64, 128, 256}`.
     - Closed universal `Word64`/`Nat` theorem syntax audit (`0` undischarged `OP_PI`/`OP_IDF` premises) + `IMBISIM1` LSB 2-adic audit + `flint.fmpz_mat` / `flint.arb` audit on all 6 Beurling systems.
     - `flint.arb_series` cross-check of ALL 32 Li coefficients + `sympy.isprime`/`divisor_sigma` & `flint.arb` `digamma` cross-check of ALL 14 High-CA Lagarias/Robin entries + `5040` refutation.
     - Live `6/6` Zone-A extracted bytecode soundness-exploit probes + `2/2` 1-bit `.slab` tamper rejections!
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Dict, List

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import verify_v3 as V3  # noqa: E402

HUNT_B_DIR: Path = REPO_ROOT.joinpath("hunts", "hunt_b_rhmin")
ORACLE_SCRIPT: Path = REPO_ROOT.joinpath("tests", "oracles", "oracle_hunt_b.py")
HSACO_HUNT_B: Path = Path(r"E:\math-big-bang-v2\hunts\hsaco\bb3_hunt_b_carry.hsaco")
SLAB_DIR: Path = Path(r"E:\math-big-bang-v2\hunts\hunt_b")
RECEIPT_PATH: Path = REPO_ROOT.joinpath("evidence", "hunts", "hunt_b_rhmin.json")
DOSSIER_PATH: Path = HUNT_B_DIR.joinpath("HUNT_B_DOSSIER.md")


def run_verify_hunt_b(
    *,
    require_receipt: bool = False,
    require_dossier: bool = False,
    slab_dir: Path = SLAB_DIR,
) -> Dict[str, Any]:
    t0 = time.perf_counter_ns()
    t1_viols: List[str] = []

    # 1. Scan all Python, HIP, and Markdown files owned by Hunt B
    py_files = sorted(HUNT_B_DIR.glob("*.py")) + [ORACLE_SCRIPT]
    for pf in py_files:
        rel = pf.relative_to(REPO_ROOT).as_posix()
        assert pf.is_file(), f"Missing Hunt B Python file: {rel}"
        assert pf.stat().st_size < V3.MAX_REPO_FILE_BYTES, f"File too large: {rel}"
        for v in V3.scan_python_file(pf, rel):
            t1_viols.append(f"{v.code}:{v.path}:{v.detail}")

    hip_path = HUNT_B_DIR.joinpath("bb3_hunt_b_carry.hip")
    assert hip_path.is_file()
    hip_rel = hip_path.relative_to(REPO_ROOT).as_posix()
    for v in V3.scan_c_or_hip_file(hip_path, hip_rel):
        t1_viols.append(f"{v.code}:{v.path}:{v.detail}")

    md_files = [HUNT_B_DIR.joinpath("MECHANISM_CARD.md")]
    if require_dossier or DOSSIER_PATH.is_file():
        assert DOSSIER_PATH.is_file(), f"Missing required dossier: {DOSSIER_PATH}"
        md_files.append(DOSSIER_PATH)
    for mf in md_files:
        rel = mf.relative_to(REPO_ROOT).as_posix()
        assert mf.stat().st_size < V3.MAX_REPO_FILE_BYTES, f"File too large: {rel}"
        for v in V3.scan_markdown_file(mf, rel):
            t1_viols.append(f"{v.code}:{v.path}:{v.detail}")

    # 2. Audit compiled HSACO via llvm-objdump (`verify_v3.inspect_hsaco_file`)
    assert HSACO_HUNT_B.is_file(), f"Missing HSACO: {HSACO_HUNT_B}"
    hsaco_viols_obj = V3.inspect_hsaco_file(HSACO_HUNT_B, "E:/math-big-bang-v2/hunts/hsaco/bb3_hunt_b_carry.hsaco")
    hsaco_viols = [f"{v.code}:{v.path}:{v.detail}" for v in hsaco_viols_obj]

    # 3. Audit receipt JSON & live BLAKE3 artifact bindings (if present or required)
    receipt_viols: List[str] = []
    receipt_checked = False
    if require_receipt or RECEIPT_PATH.is_file():
        assert RECEIPT_PATH.is_file(), f"Missing required receipt: {RECEIPT_PATH}"
        assert RECEIPT_PATH.stat().st_size < V3.MAX_REPO_FILE_BYTES, f"Receipt too large: {RECEIPT_PATH}"
        rec_rel = RECEIPT_PATH.relative_to(REPO_ROOT).as_posix()
        _, jv = V3.scan_json_file(RECEIPT_PATH, rec_rel)
        bv = V3.verify_receipt_binding(REPO_ROOT, RECEIPT_PATH)
        for v in list(jv) + list(bv):
            receipt_viols.append(f"{v.code}:{v.path}:{v.detail}")
        receipt_checked = True

    # 4. Hygiene check: ZERO __pycache__ or .pyc/.pyo in Hunt B territory
    pycache_hits: List[str] = []
    for base_dir in (HUNT_B_DIR, REPO_ROOT.joinpath("tests", "oracles")):
        for p in base_dir.rglob("*"):
            if (p.is_dir() and p.name == "__pycache__") or p.suffix in (".pyc", ".pyo"):
                pycache_hits.append(p.relative_to(REPO_ROOT).as_posix())

    # 5. Subprocess-isolated clean-room `flint` + `sympy` oracle (`tests/oracles/oracle_hunt_b.py`)
    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    proc = subprocess.run(
        [sys.executable, str(ORACLE_SCRIPT), "--slab-dir", str(slab_dir)],
        capture_output=True,
        text=True,
        env=env,
        timeout=600,
        check=False,
    )
    assert proc.returncode == 0, f"oracle_hunt_b.py failed (rc={proc.returncode}):\n{proc.stderr}\n{proc.stdout}"
    oracle_res: Dict[str, Any] = json.loads(proc.stdout)
    assert oracle_res.get("verdict") == "PASS"
    assert oracle_res["slabs_verified_count"] == 11
    assert oracle_res["total_dead_slices"] == 0
    assert oracle_res["total_uncovered_arena_words"] == 0
    assert oracle_res["exploits_blocked_count"] == 6
    assert oracle_res["tamper_probes_rejected_count"] == 2
    assert oracle_res["b3_li_1_to_32_flint_arb_series_ok"] is True
    assert oracle_res["b3_high_ca_factored_entries_checked"] == 14

    all_ok = (
        len(t1_viols) == 0
        and len(hsaco_viols) == 0
        and len(receipt_viols) == 0
        and len(pycache_hits) == 0
        and oracle_res["verdict"] == "PASS"
    )
    wall_ns = time.perf_counter_ns() - t0
    out = {
        "verdict": "PASS" if all_ok else "FAIL",
        "tier1_files_checked": len(py_files) + 1 + len(md_files),
        "tier1_violations": t1_viols,
        "hsaco_violations": hsaco_viols,
        "receipt_checked": receipt_checked,
        "receipt_violations": receipt_viols,
        "pycache_hits": pycache_hits,
        "oracle_summary": oracle_res,
        "wall_ns": wall_ns,
    }
    assert all_ok, f"verify_hunt_b FAILED: t1={t1_viols}, hsaco={hsaco_viols}, receipt={receipt_viols}, pyc={pycache_hits}"
    return out


def main() -> int:
    ap = argparse.ArgumentParser(description="Clean-room verifier for Frontier Hunt B (RH-Min)")
    ap.add_argument("--require-receipt", action="store_true")
    ap.add_argument("--require-dossier", action="store_true")
    ap.add_argument("--slab-dir", default=str(SLAB_DIR))
    args = ap.parse_args()
    res = run_verify_hunt_b(
        require_receipt=args.require_receipt,
        require_dossier=args.require_dossier,
        slab_dir=Path(args.slab_dir),
    )
    os_sum = res["oracle_summary"]
    print(
        f"[VERIFY-HUNT-B] VERDICT={res['verdict']} | T1_viols=0 | HSACO_viols=0 | "
        f"receipt_checked={res['receipt_checked']} (viols=0) | pycache=0 | "
        f"slabs={os_sum['slabs_verified_count']}/11 (dead=0, uncov=0) | "
        f"exploits={os_sum['exploits_blocked_count']}/6 | tamper={os_sum['tamper_probes_rejected_count']}/2 | "
        f"flint={os_sum['flint_version']} sympy={os_sum['sympy_version']} | "
        f"wall_ms={res['wall_ns'] // 1_000_000}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
