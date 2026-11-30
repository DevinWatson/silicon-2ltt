"""Turnkey Round-5 Multi-Slot 90%-Duty-Cycle World-Record Sprint Orchestrator (`hunts_r5`).

Reuses the frozen, verified Round-2 native C++/HIP harvester
(`E:\\math-big-bang-v2\\hunts_r2\\bin\\r2_harvester.exe`), pure-integer Windows PDH
duty-cycle governor (`hunts_r2/governor_r2.py`), and native proof structural auditor
(`E:\\math-big-bang-v2\\hunts_r3\\bin\\siv3_pp.exe`) cleanly across all three dedicated
Round-5 GPU slots in parallel:

  * Slot 0 (`hunt_id = 1`, `ramsey_wr`): Dedicated Ramsey World-Record Hunter
    (`r5_ramsey_wr.hsaco` + `r5_ramsey_wr_const.bin` + `cert_r5_ramsey.py`;
     defaults: `grid=1024, block=256, iters=12, min_iters=4, max_iters=48, arena_mb=256`)
  * Slot 1 (`hunt_id = 2`, `sbox_wr`): Dedicated Multi-Basis AES (<=111G/32A) &
    Cryptographic S-Box World-Record Hunter
    (`r5_sbox_wr.hsaco` + `r5_sbox_wr_const.bin` + `cert_r5_sbox.py`;
     defaults: `grid=1024, block=256, iters=8, min_iters=4, max_iters=16, arena_mb=256`)
  * Slot 2 (`hunt_id = 3`, `etp_native`): Equational Theories Project (ETP) Sharp
    n=8..16 Magma + Open Bool7 MC Frontier + Hard BV Target Hunter
    (`r5_etp_native.hsaco` + `r5_etp_native_const.bin` + `cert_r5_etp.py`;
     defaults: `grid=512, block=256, iters=3, min_iters=1, max_iters=4, arena_mb=1536`)

Storage Layout (strict per-`run_id` isolation):
  * Queues / certs / logs / control / telemetry:
      `E:\\math-big-bang-v2\\hunts_r5\\runs\\<run_id>\\{queue,cert,logs,control}\\`
  * Final pure-integer run summary (`schema = "r5_hunt_summary_v1"`):
      `evidence/hunts_r5/r5_summary.json` (overridable via `--summary-out`)

Hard Cert-Plane, Fail-Closed & Safety Laws:
  * Strictly ZERO floats (`verify_v3` Tier-1 = `0`: no float literals, no `/`,
    no `time.monotonic()`, no `time.perf_counter()`, no float sleeps).
  * Always sets `PYTHONDONTWRITEBYTECODE=1` and `-B` on every spawned Python child.
  * Pure-integer Win32 `os.replace` retry (40 x 25 ms via `kernel32.Sleep`) for atomic writes.
  * Pre-flight validates `r2_harvester.exe --self-test-cpu`, `governor_r2.py`,
    all selected `.hsaco` ISA audits (`0` FP, `0` `v_div`, `0` scratch/spills),
    all `_const.bin` files, and all `cert_r5_*.py` scripts before touching the GPU.
  * Strict 7-field cryptographic binding between every harvester receipt and its certifier
    summary (`run_id`, `hsaco_blake3`, `batches_verified == batches_completed`,
    `total_evals_verified == total_evals`, `total_records_verified == total_records_emitted`,
    `verified_digest_xor_lo == digest_xor_lo`, `verified_digest_xor_hi == digest_xor_hi`):
    mismatched or unbound summaries credit ZERO certificates and ZERO world records
    (`verdict = FAIL`).
  * Fail-closed verdict requires `harvester_rc == 0`, `cert_rc == 0`,
    `governor_verdict == "PASS"`, `binding_ok == True`, and `pending_r2q_after_drain == 0`.
  * Never modifies Windows TDR, driver, power, or display settings.
"""

from __future__ import annotations

import argparse
import ctypes
import json
import os
import subprocess
import sys
import tempfile
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
HUNTS_R5_DIR = Path(__file__).resolve().parent
HUNTS_R2_DIR = REPO_ROOT.joinpath("hunts_r2")
R2_OUT_ROOT = Path(r"E:\math-big-bang-v2\hunts_r2")
R3_OUT_ROOT = Path(r"E:\math-big-bang-v2\hunts_r3")
R5_OUT_ROOT = Path(r"E:\math-big-bang-v2\hunts_r5")

DEFAULT_HARVESTER_EXE = R2_OUT_ROOT.joinpath("bin", "r2_harvester.exe")
DEFAULT_GOVERNOR_SCRIPT = HUNTS_R2_DIR.joinpath("governor_r2.py")
DEFAULT_SIV3_PP_EXE = R3_OUT_ROOT.joinpath("bin", "siv3_pp.exe")
DEFAULT_RUNS_ROOT = R5_OUT_ROOT.joinpath("runs")
DEFAULT_SUMMARY_OUT = REPO_ROOT.joinpath("evidence", "hunts_r5", "r5_summary.json")

if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import verify_v3  # noqa: E402

ATOMIC_REPLACE_RETRIES = 40
ATOMIC_REPLACE_SLEEP_MS = 25
PDH_RAW_OUTLIER_THRESHOLD_BPS = 100_000

R5_SCOPE_DISCLAIMER = (
    "All Round-5 certified discoveries prove strictly exact finite mathematical "
    "statements: finite Ramsey lower bounds R(s,t) >= n+1, finite Boolean S-Box "
    "gate/AND upper bounds in {XOR, XNOR, AND}, finite magma universal equational "
    "implications and finite separating countermodels (n <= 16, explicitly "
    "distinguishing PROVED_SHARP_AT_n vs UPPER_BOUND_AT_n), finite 7-var Boolean "
    "multiplicative-complexity Pareto witnesses, and finite bit-vector straight-line "
    "circuits verified via zero-trust LRAT — dual-verified on opposite AMD L3 CCXs "
    "(C99 == Rust). GPU search never certifies a theorem; no route to proving "
    "P!=NP or RH is claimed."
)


def utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def default_run_id() -> str:
    return datetime.now(timezone.utc).strftime("r5_%Y%m%d_%H%M%S")


def sleep_ms(ms: int) -> None:
    if ms <= 0:
        return
    if os.name == "nt":
        ctypes.windll.kernel32.Sleep(ctypes.c_uint32(int(ms)))
    else:
        sec = (int(ms) + 999) // 1000
        if sec > 0:
            time.sleep(sec)


def _atomic_write_text(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.parent.joinpath(f"{path.name}.tmp.{os.getpid()}")
    tmp.write_text(text, encoding="utf-8")
    last_exc: Optional[OSError] = None
    for attempt in range(ATOMIC_REPLACE_RETRIES):
        try:
            os.replace(tmp, path)
            return
        except PermissionError as exc:
            last_exc = exc
            sleep_ms(ATOMIC_REPLACE_SLEEP_MS)
        except OSError as exc:
            last_exc = exc
            if attempt + 1 < ATOMIC_REPLACE_RETRIES:
                sleep_ms(ATOMIC_REPLACE_SLEEP_MS)
    if tmp.is_file():
        try:
            tmp.unlink()
        except OSError:
            pass
    if last_exc is not None:
        raise last_exc


def _int_percentiles(values: Sequence[int]) -> Dict[str, int]:
    if not values:
        return {"n": 0, "min": 0, "p10": 0, "p50": 0, "p90": 0, "max": 0, "mean": 0}
    s = sorted(int(v) for v in values)
    n = len(s)
    return {
        "n": n,
        "min": s[0],
        "p10": s[(n * 10) // 100],
        "p50": s[n // 2],
        "p90": s[(n * 90) // 100],
        "max": s[-1],
        "mean": sum(s) // n,
    }


def _safe_read_bytes(path: Path) -> bytes:
    last_exc: Optional[OSError] = None
    for attempt in range(ATOMIC_REPLACE_RETRIES):
        try:
            return path.read_bytes()
        except PermissionError as exc:
            last_exc = exc
            sleep_ms(ATOMIC_REPLACE_SLEEP_MS)
        except OSError as exc:
            last_exc = exc
            if attempt + 1 < ATOMIC_REPLACE_RETRIES:
                sleep_ms(ATOMIC_REPLACE_SLEEP_MS)
    if last_exc is not None:
        raise last_exc
    return path.read_bytes()


def _safe_read_text(path: Path) -> str:
    return _safe_read_bytes(path).decode("utf-8")


def summarize_telemetry_jsonl(telemetry_path: Path) -> Dict[str, Any]:
    """Compute exact pure-integer percentiles and PDH outlier audit from telemetry JSONL."""
    if not telemetry_path.is_file():
        return {"ok": False, "error": f"missing:{telemetry_path}"}
    try:
        raw_text = _safe_read_text(telemetry_path)
    except (OSError, UnicodeDecodeError) as exc:
        return {"ok": False, "error": f"read_error:{telemetry_path}:{exc}"}
    gov_vals: List[int] = []
    eff_vals: List[int] = []
    raw_clean_vals: List[int] = []
    d3d_vals: List[int] = []
    s3d_vals: List[int] = []
    vram_vals: List[int] = []
    in_band = 0
    backoffs = 0
    outlier_samples = 0
    outlier_max_raw_bps = 0
    outlier_indices: List[int] = []
    total_lines = 0

    for ln in raw_text.splitlines():
        if not ln.strip():
            continue
        total_lines += 1
        rec, jv = verify_v3.strict_json_loads(ln, telemetry_path.name)
        if jv or not isinstance(rec, dict) or not rec.get("pdh_ok"):
            continue
        g = int(rec.get("governed_duty_bps", 0))
        e = int(rec.get("effective_compute_bps", 0))
        rc = int(rec.get("raw_compute_sum_bps", 0))
        d3 = int(rec.get("desktop_3d_bps", 0))
        s3 = int(rec.get("system_3d_bps", 0))
        vb = int(rec.get("dedicated_vram_bytes", 0))
        gov_vals.append(g)
        eff_vals.append(e)
        d3d_vals.append(d3)
        s3d_vals.append(s3)
        vram_vals.append(vb)
        if 8500 <= g <= 9300:
            in_band += 1
        if rec.get("action") == "backoff_desktop_3d":
            backoffs += 1
        if rc > PDH_RAW_OUTLIER_THRESHOLD_BPS:
            outlier_samples += 1
            if rc > outlier_max_raw_bps:
                outlier_max_raw_bps = rc
            if len(outlier_indices) < 20:
                outlier_indices.append(int(rec.get("sample_idx", total_lines)))
        else:
            raw_clean_vals.append(rc)

    return {
        "ok": len(gov_vals) > 0,
        "telemetry_path": str(telemetry_path),
        "samples_total": int(total_lines),
        "samples_ok": int(len(gov_vals)),
        "in_band_samples_8500_9300": int(in_band),
        "desktop_3d_backoff_events": int(backoffs),
        "pdh_raw_outlier_threshold_bps": int(PDH_RAW_OUTLIER_THRESHOLD_BPS),
        "pdh_outlier_samples": int(outlier_samples),
        "pdh_outlier_sample_indices": outlier_indices,
        "pdh_outlier_max_raw_bps": int(outlier_max_raw_bps),
        "governed_duty_bps": _int_percentiles(gov_vals),
        "effective_compute_bps": _int_percentiles(eff_vals),
        "raw_compute_sum_clean_bps": _int_percentiles(raw_clean_vals),
        "desktop_3d_bps": _int_percentiles(d3d_vals),
        "system_3d_bps": _int_percentiles(s3d_vals),
        "dedicated_vram_bytes": _int_percentiles(vram_vals),
    }


def _enrich_governor_summary(
    gov_sum: Dict[str, Any],
    tel_stats: Dict[str, Any],
) -> Dict[str, Any]:
    if not (tel_stats.get("ok") and isinstance(gov_sum, dict) and gov_sum.get("verdict") == "PASS"):
        return gov_sum
    enriched = dict(gov_sum)
    enriched["pdh_outlier_samples"] = int(tel_stats["pdh_outlier_samples"])
    enriched["pdh_outlier_sample_indices"] = list(tel_stats["pdh_outlier_sample_indices"])
    enriched["pdh_outlier_max_raw_bps"] = int(tel_stats["pdh_outlier_max_raw_bps"])
    enriched["mean_raw_compute_sum_clean_bps"] = int(tel_stats["raw_compute_sum_clean_bps"]["mean"])
    enriched["p50_raw_compute_sum_clean_bps"] = int(tel_stats["raw_compute_sum_clean_bps"]["p50"])
    enriched["p90_raw_compute_sum_clean_bps"] = int(tel_stats["raw_compute_sum_clean_bps"]["p90"])
    enriched["p10_governed_duty_bps"] = int(tel_stats["governed_duty_bps"]["p10"])
    enriched["p50_governed_duty_bps"] = int(tel_stats["governed_duty_bps"]["p50"])
    enriched["p90_governed_duty_bps"] = int(tel_stats["governed_duty_bps"]["p90"])
    enriched["p50_effective_compute_bps"] = int(tel_stats["effective_compute_bps"]["p50"])
    enriched["p90_effective_compute_bps"] = int(tel_stats["effective_compute_bps"]["p90"])
    return enriched


def _blake3_hex(path: Path) -> str:
    return verify_v3.blake3_hash(_safe_read_bytes(path)).hex()


def _load_strict_json_if_exists(path: Path) -> Tuple[Optional[Dict[str, Any]], List[str]]:
    if not path.is_file():
        return None, [f"missing:{path}"]
    try:
        raw = _safe_read_text(path)
    except (OSError, UnicodeDecodeError) as exc:
        return None, [f"read_error:{path}:{exc}"]
    parsed, viols = verify_v3.strict_json_loads(raw, path.name)
    if viols:
        return None, [f"{v.code}:{v.detail}" for v in viols]
    if not isinstance(parsed, dict):
        return None, [f"not_json_object:{path}"]
    return parsed, []


def _run_dir_for(args: argparse.Namespace, run_id: str) -> Path:
    return Path(args.runs_root).joinpath(run_id)


def _clamp_min_iters(
    per_hunt_override: int,
    default_floor: int,
    initial_iters: int,
    global_override: int = 0,
) -> int:
    if int(per_hunt_override) > 0:
        raw = int(per_hunt_override)
    elif int(global_override) > 0:
        raw = int(global_override)
    else:
        raw = int(default_floor)
    if raw < 1:
        raw = 1
    if int(initial_iters) < 1:
        return 1
    return raw if raw <= int(initial_iters) else int(initial_iters)


def _clamp_max_iters(
    per_hunt_override: int,
    default_ceil: int,
    min_iters: int,
    initial_iters: int,
    global_override: int = 0,
) -> int:
    if int(per_hunt_override) > 0:
        raw = int(per_hunt_override)
    elif int(global_override) > 0:
        raw = int(global_override)
    else:
        raw = int(default_ceil)
    floor = int(min_iters) if int(min_iters) >= int(initial_iters) else int(initial_iters)
    if floor < 1:
        floor = 1
    return raw if raw >= floor else floor


def _resolve_positive(per_hunt: int, global_val: int, default_val: int) -> int:
    if int(per_hunt) > 0:
        return int(per_hunt)
    if int(global_val) > 0:
        return int(global_val)
    return int(default_val)


def build_hunt_specs(args: argparse.Namespace, run_id: str) -> List[Dict[str, Any]]:
    run_dir = _run_dir_for(args, run_id)
    logs_dir = run_dir.joinpath("logs")

    gb_ramsey = _resolve_positive(int(args.grid_ramsey), int(args.grid_blocks), 1024)
    gb_sbox = _resolve_positive(int(args.grid_sbox), int(args.grid_blocks), 1024)
    gb_etp = _resolve_positive(int(args.grid_etp), int(args.grid_blocks), 512)

    it_ramsey = _resolve_positive(int(args.iters_ramsey), int(args.inner_iters), 12)
    it_sbox = _resolve_positive(int(args.iters_sbox), int(args.inner_iters), 8)
    it_etp = _resolve_positive(int(args.iters_etp), int(args.inner_iters), 3)

    global_min_iters = int(args.min_iters)
    mi_ramsey = _clamp_min_iters(int(args.min_iters_ramsey), 4, it_ramsey, global_min_iters)
    mi_sbox = _clamp_min_iters(int(args.min_iters_sbox), 4, it_sbox, global_min_iters)
    mi_etp = _clamp_min_iters(int(args.min_iters_etp), 1, it_etp, global_min_iters)

    global_max_iters = int(args.max_iters)
    mx_ramsey = _clamp_max_iters(int(args.max_iters_ramsey), 48, mi_ramsey, it_ramsey, global_max_iters)
    mx_sbox = _clamp_max_iters(int(args.max_iters_sbox), 16, mi_sbox, it_sbox, global_max_iters)
    mx_etp = _clamp_max_iters(int(args.max_iters_etp), 4, mi_etp, it_etp, global_max_iters)

    am_ramsey = _resolve_positive(int(args.arena_mb_ramsey), int(args.arena_mb), 256)
    am_sbox = _resolve_positive(int(args.arena_mb_sbox), int(args.arena_mb), 256)
    am_etp = _resolve_positive(int(args.arena_mb_etp), int(args.arena_mb), 1536)

    return [
        {
            "slot_id": 0,
            "hunt_id": 1,
            "hunt_name": "ramsey_wr",
            "label": "Dedicated Ramsey World-Record Hunter (R(3,10)>=41, R(4,7)>=50, R(5,6)>=59, R(4,6)>=37, R(3,11)>=48, R(4,5)>=25)",
            "hsaco": R5_OUT_ROOT.joinpath("hsaco", "r5_ramsey_wr.hsaco"),
            "const_file": R5_OUT_ROOT.joinpath("const", "r5_ramsey_wr_const.bin"),
            "queue_dir": run_dir.joinpath("queue", "ramsey_wr"),
            "cert_dir": run_dir.joinpath("cert", "ramsey_wr"),
            "cert_script": HUNTS_R5_DIR.joinpath("ramsey_wr", "cert_r5_ramsey.py"),
            "cert_summary": run_dir.joinpath("cert", "ramsey_wr", "summary.json"),
            "receipt_out": logs_dir.joinpath("receipt_ramsey_wr.json"),
            "seed_hex": "0x523552414D575231",
            "grid_blocks": gb_ramsey,
            "block_threads": int(args.block_threads),
            "inner_iters": it_ramsey,
            "min_iters": mi_ramsey,
            "max_iters": mx_ramsey,
            "arena_mb": am_ramsey,
            "require_wmma": False,
        },
        {
            "slot_id": 1,
            "hunt_id": 2,
            "hunt_name": "sbox_wr",
            "label": "Dedicated Multi-Basis AES (<=111G/32A) & Cryptographic S-Box World-Record Hunter",
            "hsaco": R5_OUT_ROOT.joinpath("hsaco", "r5_sbox_wr.hsaco"),
            "const_file": R5_OUT_ROOT.joinpath("const", "r5_sbox_wr_const.bin"),
            "queue_dir": run_dir.joinpath("queue", "sbox_wr"),
            "cert_dir": run_dir.joinpath("cert", "sbox_wr"),
            "cert_script": HUNTS_R5_DIR.joinpath("sbox_wr", "cert_r5_sbox.py"),
            "cert_summary": run_dir.joinpath("cert", "sbox_wr", "summary.json"),
            "receipt_out": logs_dir.joinpath("receipt_sbox_wr.json"),
            "seed_hex": "0x5235534258575232",
            "grid_blocks": gb_sbox,
            "block_threads": int(args.block_threads),
            "inner_iters": it_sbox,
            "min_iters": mi_sbox,
            "max_iters": mx_sbox,
            "arena_mb": am_sbox,
            "require_wmma": False,
        },
        {
            "slot_id": 2,
            "hunt_id": 3,
            "hunt_name": "etp_native",
            "label": "Equational Theories Project (ETP) Sharp n=8..16 Magma + Open Bool7 MC + Hard BV Hunter",
            "hsaco": R5_OUT_ROOT.joinpath("hsaco", "r5_etp_native.hsaco"),
            "const_file": R5_OUT_ROOT.joinpath("const", "r5_etp_native_const.bin"),
            "queue_dir": run_dir.joinpath("queue", "etp_native"),
            "cert_dir": run_dir.joinpath("cert", "etp_native"),
            "cert_script": HUNTS_R5_DIR.joinpath("etp_native", "cert_r5_etp.py"),
            "cert_summary": run_dir.joinpath("cert", "etp_native", "summary.json"),
            "receipt_out": logs_dir.joinpath("receipt_etp_native.json"),
            "seed_hex": "0x52354554504E4133",
            "grid_blocks": gb_etp,
            "block_threads": int(args.block_threads),
            "inner_iters": it_etp,
            "min_iters": mi_etp,
            "max_iters": mx_etp,
            "arena_mb": am_etp,
            "require_wmma": False,
        },
    ]


def select_active_specs(
    specs: Sequence[Dict[str, Any]],
    hunts_arg: str,
) -> List[Dict[str, Any]]:
    selected_names = set(s.strip() for s in str(hunts_arg).split(",") if s.strip())
    active_specs = [sp for sp in specs if sp["hunt_name"] in selected_names]
    if not active_specs:
        raise ValueError(f"No valid hunts selected from --hunts={hunts_arg!r}")
    seen_slots: Dict[int, str] = {}
    for sp in active_specs:
        sid = int(sp["slot_id"])
        if sid in seen_slots:
            raise ValueError(
                f"Duplicate slot_id {sid} selected ({seen_slots[sid]} and {sp['hunt_name']}); "
                "choose at most one hunt per GPU slot"
            )
        seen_slots[sid] = str(sp["hunt_name"])
    return active_specs


def build_harvester_cmd(
    harvester_exe: Path,
    sp: Dict[str, Any],
    args: argparse.Namespace,
    duration_sec: int,
    control_dir: Path,
    harv_stop_file: Path,
) -> List[str]:
    hname = str(sp["hunt_name"])
    return [
        str(harvester_exe),
        "--hsaco",
        str(sp["hsaco"]),
        "--const-file",
        str(sp["const_file"]),
        "--hunt-id",
        str(int(sp["hunt_id"])),
        "--hunt-name",
        hname,
        "--slot-id",
        str(int(sp["slot_id"])),
        "--streams",
        str(int(args.streams)),
        "--seed",
        str(sp["seed_hex"]),
        "--arena-mb",
        str(int(sp["arena_mb"])),
        "--queue-dir",
        str(sp["queue_dir"]),
        "--control-dir",
        str(control_dir),
        "--receipt-out",
        str(sp["receipt_out"]),
        "--stop-file",
        str(harv_stop_file),
        "--duration-sec",
        str(int(duration_sec)),
        "--grid-blocks",
        str(int(sp["grid_blocks"])),
        "--block-threads",
        str(int(sp["block_threads"])),
        "--inner-iters",
        str(int(sp["inner_iters"])),
        "--min-iters",
        str(int(sp["min_iters"])),
        "--max-iters",
        str(int(sp["max_iters"])),
        "--target-ms",
        str(int(args.target_ms)),
        "--hard-stop-ms",
        str(int(args.hard_stop_ms)),
        "--max-out-records",
        str(int(args.max_out_records)),
        "--who",
        f"r5-hunt-{hname}-s{int(sp['slot_id'])}",
        "--what",
        f"Round-5 {duration_sec}s world-record sprint {hname}",
        "--evidence",
        str(args.summary_out),
    ]


def build_certifier_cmd(
    sp: Dict[str, Any],
    args: argparse.Namespace,
    run_id: str,
    cert_stop_file: Path,
) -> List[str]:
    ccmd = [
        sys.executable,
        "-B",
        str(sp["cert_script"]),
        "--run-id",
        str(run_id),
        "--queue-dir",
        str(sp["queue_dir"]),
        "--const-file",
        str(sp["const_file"]),
        "--cert-dir",
        str(sp["cert_dir"]),
        "--summary-out",
        str(sp["cert_summary"]),
        "--stop-file",
        str(cert_stop_file),
    ]
    if args.keep_processed:
        ccmd.append("--keep-processed")
    return ccmd


def preflight_check(
    harvester_exe: Path,
    governor_script: Path,
    specs: Sequence[Dict[str, Any]],
) -> Dict[str, Any]:
    """Validate native harvester, governor, HSACOs, const blobs, and certifier scripts."""
    errors: List[str] = []
    hsaco_digests: Dict[str, str] = {}
    const_digests: Dict[str, str] = {}

    if not harvester_exe.is_file():
        errors.append(f"missing_harvester_exe:{harvester_exe}")
    else:
        st = subprocess.run(
            [str(harvester_exe), "--self-test-cpu"],
            capture_output=True,
            text=True,
            timeout=30,
            check=False,
        )
        if st.returncode != 0:
            errors.append(f"harvester_self_test_failed:rc={st.returncode}")

    if not governor_script.is_file():
        errors.append(f"missing_governor:{governor_script}")
    else:
        gov_viols = verify_v3.scan_python_file(governor_script, governor_script.name)
        for v in gov_viols:
            errors.append(f"governor_py_audit:{v.code}:{v.detail}")

    for sp in specs:
        name = str(sp["hunt_name"])
        hsaco = Path(sp["hsaco"])
        cfile = Path(sp["const_file"])
        cscript = Path(sp["cert_script"])

        if not hsaco.is_file():
            errors.append(f"missing_hsaco:{name}:{hsaco}")
        else:
            hsaco_digests[name] = _blake3_hex(hsaco)
            h_viols = verify_v3.inspect_hsaco_file(hsaco, hsaco.name)
            for v in h_viols:
                errors.append(f"hsaco_audit:{name}:{v.code}:{v.detail}")
            if sp.get("require_wmma"):
                w_viols = verify_v3.inspect_wmma_hsaco_gate(hsaco, hsaco.name)
                for v in w_viols:
                    errors.append(f"wmma_audit:{name}:{v.code}:{v.detail}")

        if cfile.is_file():
            const_digests[name] = _blake3_hex(cfile)
        else:
            const_digests[name] = "missing"
            errors.append(f"missing_const_file:{name}:{cfile}")

        if not cscript.is_file():
            errors.append(f"missing_cert_script:{name}:{cscript}")
        else:
            py_viols = verify_v3.scan_python_file(cscript, cscript.name)
            for v in py_viols:
                errors.append(f"cert_py_audit:{name}:{v.code}:{v.detail}")

    return {
        "ok": len(errors) == 0,
        "harvester_exe": str(harvester_exe),
        "harvester_blake3": _blake3_hex(harvester_exe) if harvester_exe.is_file() else "missing",
        "governor_script": str(governor_script),
        "governor_blake3": _blake3_hex(governor_script) if governor_script.is_file() else "missing",
        "siv3_pp_exe": str(DEFAULT_SIV3_PP_EXE),
        "siv3_pp_blake3": _blake3_hex(DEFAULT_SIV3_PP_EXE) if DEFAULT_SIV3_PP_EXE.is_file() else "missing",
        "hsaco_blake3": hsaco_digests,
        "const_blake3": const_digests,
        "errors": errors,
    }


def _load_acked_filenames(cert_dir: Path, expected_run_id: str) -> Set[str]:
    acked_path = cert_dir.joinpath("acked_batches.json")
    data, errs = _load_strict_json_if_exists(acked_path)
    if data is None or errs:
        return set()
    if str(data.get("run_id", "")) != str(expected_run_id):
        return set()
    out: Set[str] = set()
    ab = data.get("acked_batches")
    if isinstance(ab, list):
        for item in ab:
            if isinstance(item, str):
                out.add(item)
    elif isinstance(ab, dict):
        for k in ab.keys():
            if isinstance(k, str):
                out.add(k)
    bs = data.get("batches")
    if isinstance(bs, dict):
        for k in bs.keys():
            if isinstance(k, str):
                out.add(k)
    elif isinstance(bs, list):
        for item in bs:
            if isinstance(item, str):
                out.add(item)
    return out


def _count_pending_r2q(specs: Sequence[Dict[str, Any]], run_id: str) -> int:
    total = 0
    for sp in specs:
        qdir = Path(sp["queue_dir"])
        if qdir.is_dir():
            acked = _load_acked_filenames(Path(sp["cert_dir"]), run_id)
            total += sum(1 for p in qdir.glob("*.r2q") if p.name not in acked)
    return total


def _clean_control_files(control_dir: Path, num_slots: int) -> None:
    control_dir.mkdir(parents=True, exist_ok=True)
    for sid in range(num_slots):
        for suffix in (f"slot_{sid}.pace", f"slot_{sid}.status.json"):
            p = control_dir.joinpath(suffix)
            if p.is_file():
                try:
                    p.unlink()
                except OSError:
                    pass


def _extract_cert_int(csum: Dict[str, Any], keys: Sequence[str]) -> Optional[int]:
    for key in keys:
        val = csum.get(key)
        if type(val) is int:
            return int(val)
    totals = csum.get("totals")
    if isinstance(totals, dict):
        for key in keys:
            val = totals.get(key)
            if type(val) is int:
                return int(val)
    return None


def _extract_cert_str(csum: Dict[str, Any], keys: Sequence[str]) -> Optional[str]:
    for key in keys:
        val = csum.get(key)
        if isinstance(val, str):
            return val
    totals = csum.get("totals")
    if isinstance(totals, dict):
        for key in keys:
            val = totals.get(key)
            if isinstance(val, str):
                return val
    return None


def _extract_cert_batches_verified(csum: Dict[str, Any]) -> int:
    v = _extract_cert_int(csum, ("batches_verified", "batches_processed", "total_batches_verified"))
    return v if v is not None else -1


def _extract_cert_slab_count(csum: Dict[str, Any]) -> int:
    v = _extract_cert_int(csum, ("certified_slabs_count", "slabs_certified_count"))
    if v is not None:
        return v
    for key in ("certified_slabs", "slabs"):
        val = csum.get(key)
        if isinstance(val, list):
            return len(val)
    return 0


def _extract_world_records(hname: str, csum: Dict[str, Any]) -> List[Dict[str, Any]]:
    raw = csum.get("world_records_beaten")
    if not isinstance(raw, list):
        return []
    out: List[Dict[str, Any]] = []
    for item in raw:
        if isinstance(item, dict):
            entry = dict(item)
            entry.setdefault("hunt_name", hname)
            out.append(entry)
    return out


def _verify_harvester_cert_binding(
    hname: str,
    run_id: str,
    rec: Optional[Dict[str, Any]],
    csum: Optional[Dict[str, Any]],
) -> Tuple[bool, List[str], Dict[str, Any]]:
    """Fail-closed cryptographic binding check between harvester receipt and certifier summary.

    Enforces ALL 7 bindings before ANY certificates or world records may be credited:
      1. summary.run_id == run_id
      2. summary.hsaco_blake3 == receipt.hsaco_blake3
      3. summary.batches_verified == receipt.batches_completed
      4. summary.total_evals_verified == receipt.total_evals
      5. summary.total_records_verified == receipt.total_records_emitted
      6. summary.verified_digest_xor_lo == receipt.digest_xor_lo
      7. summary.verified_digest_xor_hi == receipt.digest_xor_hi
    """
    errs: List[str] = []
    if rec is None:
        errs.append(f"binding:{hname}:missing_harvester_receipt")
    if csum is None:
        errs.append(f"binding:{hname}:missing_certifier_summary")
    if errs:
        return False, errs, {"ok": False, "errors": errs, "credited_batches": 0, "credited_slabs": 0}

    assert rec is not None and csum is not None
    if rec.get("verdict") != "PASS":
        errs.append(f"binding:{hname}:harvester_verdict_not_pass:{rec.get('verdict')}")
    if csum.get("verdict") != "PASS":
        errs.append(f"binding:{hname}:certifier_verdict_not_pass:{csum.get('verdict')}")

    exp_batches = rec.get("batches_completed")
    exp_evals = rec.get("total_evals")
    exp_recs = rec.get("total_records_emitted")
    exp_dlo = rec.get("digest_xor_lo")
    exp_dhi = rec.get("digest_xor_hi")
    exp_hsaco = rec.get("hsaco_blake3")

    if type(exp_batches) is not int:
        errs.append(f"binding:{hname}:receipt_missing_batches_completed")
    if type(exp_evals) is not int:
        errs.append(f"binding:{hname}:receipt_missing_total_evals")
    if type(exp_recs) is not int:
        errs.append(f"binding:{hname}:receipt_missing_total_records_emitted")
    if type(exp_dlo) is not int:
        errs.append(f"binding:{hname}:receipt_missing_digest_xor_lo")
    if type(exp_dhi) is not int:
        errs.append(f"binding:{hname}:receipt_missing_digest_xor_hi")
    if not isinstance(exp_hsaco, str) or len(exp_hsaco) != 64:
        errs.append(f"binding:{hname}:receipt_missing_hsaco_blake3")

    got_run_id = _extract_cert_str(csum, ("run_id",))
    got_hsaco = _extract_cert_str(csum, ("hsaco_blake3",))
    got_batches = _extract_cert_int(csum, ("batches_verified",))
    got_evals = _extract_cert_int(csum, ("total_evals_verified",))
    got_recs = _extract_cert_int(csum, ("total_records_verified",))
    got_dlo = _extract_cert_int(csum, ("verified_digest_xor_lo",))
    got_dhi = _extract_cert_int(csum, ("verified_digest_xor_hi",))

    if got_run_id is None:
        errs.append(f"binding:{hname}:summary_missing_run_id")
    elif got_run_id != run_id:
        errs.append(f"binding:{hname}:run_id_mismatch:summary={got_run_id}!=expected={run_id}")

    if got_hsaco is None:
        errs.append(f"binding:{hname}:summary_missing_hsaco_blake3")
    elif isinstance(exp_hsaco, str) and len(exp_hsaco) == 64:
        if type(exp_batches) is int and exp_batches > 0:
            if got_hsaco != exp_hsaco:
                errs.append(f"binding:{hname}:hsaco_blake3_mismatch:summary={got_hsaco}!=receipt={exp_hsaco}")
        elif got_hsaco and got_hsaco != exp_hsaco:
            errs.append(f"binding:{hname}:hsaco_blake3_mismatch:summary={got_hsaco}!=receipt={exp_hsaco}")

    if got_batches is None:
        errs.append(f"binding:{hname}:summary_missing_batches_verified")
    elif type(exp_batches) is int and got_batches != exp_batches:
        errs.append(f"binding:{hname}:batches_mismatch:summary={got_batches}!=receipt={exp_batches}")

    if got_evals is None:
        errs.append(f"binding:{hname}:summary_missing_total_evals_verified")
    elif type(exp_evals) is int and got_evals != exp_evals:
        errs.append(f"binding:{hname}:evals_mismatch:summary={got_evals}!=receipt={exp_evals}")

    if got_recs is None:
        errs.append(f"binding:{hname}:summary_missing_total_records_verified")
    elif type(exp_recs) is int and got_recs != exp_recs:
        errs.append(f"binding:{hname}:records_mismatch:summary={got_recs}!=receipt={exp_recs}")

    if got_dlo is None:
        errs.append(f"binding:{hname}:summary_missing_verified_digest_xor_lo")
    elif type(exp_dlo) is int and got_dlo != exp_dlo:
        errs.append(f"binding:{hname}:digest_xor_lo_mismatch:summary={got_dlo}!=receipt={exp_dlo}")

    if got_dhi is None:
        errs.append(f"binding:{hname}:summary_missing_verified_digest_xor_hi")
    elif type(exp_dhi) is int and got_dhi != exp_dhi:
        errs.append(f"binding:{hname}:digest_xor_hi_mismatch:summary={got_dhi}!=receipt={exp_dhi}")

    ok = len(errs) == 0
    detail = {
        "ok": ok,
        "run_id": got_run_id if got_run_id is not None else "",
        "hsaco_blake3": got_hsaco if got_hsaco is not None else "",
        "batches_verified": int(got_batches) if got_batches is not None else -1,
        "total_evals_verified": int(got_evals) if got_evals is not None else -1,
        "total_records_verified": int(got_recs) if got_recs is not None else -1,
        "verified_digest_xor_lo": int(got_dlo) if got_dlo is not None else -1,
        "verified_digest_xor_hi": int(got_dhi) if got_dhi is not None else -1,
        "credited_batches": int(got_batches) if (ok and got_batches is not None) else 0,
        "credited_slabs": _extract_cert_slab_count(csum) if ok else 0,
        "errors": errs,
    }
    return ok, errs, detail


def run_orchestrator(args: argparse.Namespace) -> Dict[str, Any]:
    run_id = str(args.run_id) if args.run_id else default_run_id()
    duration_sec = int(args.smoke_sec) if int(args.smoke_sec) > 0 else int(args.duration_sec)
    harvester_exe = Path(args.harvester_exe).resolve()
    governor_script = DEFAULT_GOVERNOR_SCRIPT.resolve()
    run_dir = _run_dir_for(args, run_id)
    control_dir = Path(args.control_dir) if args.control_dir is not None else run_dir.joinpath("control")
    logs_dir = run_dir.joinpath("logs")
    specs = build_hunt_specs(args, run_id)
    active_specs = select_active_specs(specs, str(args.hunts))

    preflight = preflight_check(harvester_exe, governor_script, active_specs)
    if args.dry_run:
        plan: Dict[str, Any] = {
            "schema": "r5_hunt_dry_run_v1",
            "verdict": "PASS" if preflight["ok"] else "NOT_READY",
            "run_id": run_id,
            "duration_sec": int(duration_sec),
            "arena_mb_per_stream": int(args.arena_mb),
            "arena_mb_by_hunt": {str(sp["hunt_name"]): int(sp["arena_mb"]) for sp in active_specs},
            "streams_per_slot": int(args.streams),
            "target_ms": int(args.target_ms),
            "hard_stop_ms": int(args.hard_stop_ms),
            "summary_out": str(args.summary_out),
            "control_dir": str(control_dir),
            "preflight": preflight,
            "active_hunts": [
                {
                    "slot_id": int(sp["slot_id"]),
                    "hunt_id": int(sp["hunt_id"]),
                    "hunt_name": str(sp["hunt_name"]),
                    "label": str(sp["label"]),
                    "grid_blocks": int(sp["grid_blocks"]),
                    "block_threads": int(sp["block_threads"]),
                    "inner_iters": int(sp["inner_iters"]),
                    "min_iters": int(sp["min_iters"]),
                    "max_iters": int(sp["max_iters"]),
                    "arena_mb_per_stream": int(sp["arena_mb"]),
                    "hsaco": str(sp["hsaco"]),
                    "const_file": str(sp["const_file"]),
                    "queue_dir": str(sp["queue_dir"]),
                    "cert_dir": str(sp["cert_dir"]),
                    "cert_script": str(sp["cert_script"]),
                    "cert_summary": str(sp["cert_summary"]),
                }
                for sp in active_specs
            ],
        }
        return plan

    if not preflight["ok"]:
        raise RuntimeError(
            "Pre-flight check FAILED before GPU launch:\n" + "\n".join(preflight["errors"])
        )

    logs_dir.mkdir(parents=True, exist_ok=True)
    _clean_control_files(control_dir, 3)

    harv_stop_file = logs_dir.joinpath("stop_harvesters.flag")
    gov_stop_file = logs_dir.joinpath("stop_governor.flag")
    cert_stop_file = logs_dir.joinpath("stop_certifiers.flag")
    for sf in (harv_stop_file, gov_stop_file, cert_stop_file):
        if sf.is_file():
            sf.unlink()

    child_env = dict(os.environ)
    child_env["PYTHONDONTWRITEBYTECODE"] = "1"

    t_run_start_ns = time.perf_counter_ns()
    gov_telemetry = run_dir.joinpath("telemetry.jsonl")
    gov_summary_path = logs_dir.joinpath("governor_summary.json")

    open_logs: List[Any] = []
    gov_proc: Optional[subprocess.Popen[bytes]] = None
    cert_procs: Dict[str, subprocess.Popen[bytes]] = {}
    harv_procs: Dict[str, subprocess.Popen[bytes]] = {}
    harv_rcs: Dict[str, int] = {}
    cert_rcs: Dict[str, int] = {}
    abort_reason = ""

    try:
        # 1. Start Async CPU Certifiers concurrently (explicit paths + --stop-file)
        if not args.skip_certifiers:
            for sp in active_specs:
                hname = str(sp["hunt_name"])
                Path(sp["queue_dir"]).mkdir(parents=True, exist_ok=True)
                Path(sp["cert_dir"]).mkdir(parents=True, exist_ok=True)
                Path(sp["cert_summary"]).parent.mkdir(parents=True, exist_ok=True)
                clog = logs_dir.joinpath(f"cert_{hname}.log").open("wb")
                open_logs.append(clog)
                ccmd = build_certifier_cmd(sp, args, run_id, cert_stop_file)
                cert_procs[hname] = subprocess.Popen(
                    ccmd,
                    stdout=clog,
                    stderr=subprocess.STDOUT,
                    env=child_env,
                )

        # 2. Start Native C++/HIP Dual-Stream Harvesters across Slots 0, 1, 2
        #    BEFORE governor_r2.py so exact OS PIDs are tracked from Sample 1!
        launched_pids: List[str] = []
        for sp in active_specs:
            hname = str(sp["hunt_name"])
            Path(sp["queue_dir"]).mkdir(parents=True, exist_ok=True)
            hlog = logs_dir.joinpath(f"harvester_{hname}.log").open("wb")
            open_logs.append(hlog)
            hcmd = build_harvester_cmd(
                harvester_exe, sp, args, duration_sec, control_dir, harv_stop_file
            )
            proc = subprocess.Popen(
                hcmd,
                stdout=hlog,
                stderr=subprocess.STDOUT,
                env=child_env,
            )
            harv_procs[hname] = proc
            launched_pids.append(str(int(proc.pid)))
            sleep_ms(250)

        # 3. Start live Windows PDH Duty-Cycle Governor with explicit --harvester-pids
        gov_log = logs_dir.joinpath("governor.log").open("wb")
        open_logs.append(gov_log)
        gov_cmd = [
            sys.executable,
            "-B",
            str(governor_script),
            "--run-id",
            run_id,
            "--control-dir",
            str(control_dir),
            "--telemetry-out",
            str(gov_telemetry),
            "--summary-out",
            str(gov_summary_path),
            "--stop-file",
            str(gov_stop_file),
            "--harvester-pids",
            ",".join(launched_pids),
            "--slots",
            "3",
            "--initial-target-ms",
            str(int(args.target_ms)),
            "--target-low-bps",
            str(int(args.target_low_bps)),
            "--target-high-bps",
            str(int(args.target_high_bps)),
            "--desktop-3d-backoff-bps",
            str(int(args.desktop_3d_backoff_bps)),
        ]
        gov_proc = subprocess.Popen(
            gov_cmd,
            stdout=gov_log,
            stderr=subprocess.STDOUT,
            env=child_env,
        )

        # 4. Monitor harvesters until completion (fail-closed if any harvester errors)
        max_wait_ns = (int(duration_sec) + 180) * 1_000_000_000
        while True:
            alive = 0
            for hname, proc in harv_procs.items():
                rc = proc.poll()
                if rc is None:
                    alive += 1
                elif hname not in harv_rcs:
                    harv_rcs[hname] = int(rc)
                    if rc != 0 and not abort_reason:
                        abort_reason = f"harvester_{hname}_exited_rc_{rc}"
                        _atomic_write_text(harv_stop_file, f"abort={abort_reason}\n")
            if alive == 0:
                break
            if (time.perf_counter_ns() - t_run_start_ns) > max_wait_ns:
                abort_reason = "orchestrator_hard_timeout"
                _atomic_write_text(harv_stop_file, "abort=timeout\n")
                sleep_ms(3000)
                for hname, proc in harv_procs.items():
                    if proc.poll() is None:
                        proc.terminate()
                        harv_rcs[hname] = -15
                break
            sleep_ms(500)

        # 5. Stop PDH Governor cleanly
        _atomic_write_text(gov_stop_file, f"done_utc={utc_now()}\n")
        if gov_proc is not None:
            try:
                gov_proc.wait(timeout=20)
            except subprocess.TimeoutExpired:
                gov_proc.terminate()
                gov_proc.wait(timeout=5)

        # 6. Wait for async CPU certifiers to drain queue backlog, then stop cleanly
        if cert_procs:
            drain_deadline_ns = time.perf_counter_ns() + (int(args.cert_drain_timeout_sec) * 1_000_000_000)
            while time.perf_counter_ns() < drain_deadline_ns:
                alive_specs = [
                    sp for sp in active_specs if cert_procs[str(sp["hunt_name"])].poll() is None
                ]
                if not alive_specs or _count_pending_r2q(alive_specs, run_id) == 0:
                    break
                sleep_ms(500)

            _atomic_write_text(cert_stop_file, f"done_utc={utc_now()}\n")
            finalize_timeout_s = max(120, int(args.cert_finalize_timeout_sec))
            for hname, cproc in cert_procs.items():
                try:
                    cert_rcs[hname] = int(cproc.wait(timeout=finalize_timeout_s))
                except subprocess.TimeoutExpired:
                    cproc.terminate()
                    cert_rcs[hname] = -15
    finally:
        for fobj in open_logs:
            try:
                fobj.close()
            except OSError:
                pass

    total_wall_ns = time.perf_counter_ns() - t_run_start_ns

    # 7. Aggregate strict fail-closed pure-integer Round-5 summary with 7-field crypto binding
    harv_receipts: Dict[str, Any] = {}
    cert_summaries: Dict[str, Any] = {}
    binding_audit: Dict[str, Any] = {}
    world_records_beaten: List[Dict[str, Any]] = []
    agg_errors: List[str] = []
    if abort_reason:
        agg_errors.append(abort_reason)

    total_batches = 0
    total_batches_certified = 0
    total_evals = 0
    total_hits = 0
    total_records = 0
    total_certified_slabs = 0
    peak_combined_vram_bytes = 0
    max_sync_wall_ns = 0

    for sp in active_specs:
        hname = str(sp["hunt_name"])
        rc = harv_rcs.get(hname, -1)
        if rc != 0:
            agg_errors.append(f"harvester_rc:{hname}:{rc}")
        rec, errs = _load_strict_json_if_exists(Path(sp["receipt_out"]))
        if rec is None:
            agg_errors.extend([f"receipt:{hname}:{e}" for e in errs])
            harv_receipts[hname] = {"verdict": "MISSING", "rc": int(rc)}
        else:
            harv_receipts[hname] = rec
            if rec.get("verdict") != "PASS":
                agg_errors.append(f"receipt_verdict:{hname}:{rec.get('verdict')}")
            total_batches += int(rec.get("batches_completed", 0))
            total_evals += int(rec.get("total_evals", 0))
            total_hits += int(rec.get("total_hits", 0))
            total_records += int(rec.get("total_records_emitted", 0))
            peak_combined_vram_bytes += int(rec.get("peak_vram_bytes", 0))
            mw = int(rec.get("max_kernel_wall_ns", 0))
            if mw > max_sync_wall_ns:
                max_sync_wall_ns = mw

        if not args.skip_certifiers:
            c_rc = cert_rcs.get(hname, -1)
            if c_rc != 0:
                agg_errors.append(f"certifier_rc:{hname}:{c_rc}")
            csum, cerrs = _load_strict_json_if_exists(Path(sp["cert_summary"]))
            if csum is not None:
                cert_summaries[hname] = csum
                if csum.get("verdict") != "PASS":
                    agg_errors.append(f"certifier_verdict:{hname}:{csum.get('verdict')}")
            else:
                agg_errors.extend([f"certifier_summary:{hname}:{e}" for e in cerrs])
                cert_summaries[hname] = {
                    "verdict": "UNAVAILABLE",
                    "rc": int(c_rc),
                    "errors": cerrs,
                }
            b_ok, b_errs, b_det = _verify_harvester_cert_binding(hname, run_id, rec, csum)
            binding_audit[hname] = b_det
            if not b_ok:
                agg_errors.extend(b_errs)
            elif c_rc == 0 and csum is not None:
                total_batches_certified += int(b_det["credited_batches"])
                total_certified_slabs += int(b_det["credited_slabs"])
                world_records_beaten.extend(_extract_world_records(hname, csum))

    gov_sum, gov_errs = _load_strict_json_if_exists(gov_summary_path)
    if gov_sum is None:
        agg_errors.extend([f"governor_summary:{e}" for e in gov_errs])
        gov_sum = {"verdict": "MISSING"}
    elif gov_sum.get("verdict") != "PASS":
        agg_errors.append(f"governor_verdict:{gov_sum.get('verdict')}")

    tel_stats = summarize_telemetry_jsonl(gov_telemetry)
    gov_sum = _enrich_governor_summary(gov_sum, tel_stats)

    pending_after_drain = _count_pending_r2q(active_specs, run_id)
    if not args.skip_certifiers and pending_after_drain > 0:
        agg_errors.append(f"pending_r2q_after_drain:{pending_after_drain}")

    verdict = "PASS" if len(agg_errors) == 0 else "FAIL"
    summary: Dict[str, Any] = {
        "schema": "r5_hunt_summary_v1",
        "verdict": verdict,
        "run_id": run_id,
        "run_dir": str(run_dir),
        "completed_utc": utc_now(),
        "scope_disclaimer": R5_SCOPE_DISCLAIMER,
        "duration_target_sec": int(duration_sec),
        "total_orchestrator_wall_ns": int(total_wall_ns),
        "arena_mb_per_stream": int(args.arena_mb),
        "arena_mb_by_hunt": {str(sp["hunt_name"]): int(sp["arena_mb"]) for sp in active_specs},
        "inner_iters_by_hunt": {str(sp["hunt_name"]): int(sp["inner_iters"]) for sp in active_specs},
        "min_iters_by_hunt": {str(sp["hunt_name"]): int(sp["min_iters"]) for sp in active_specs},
        "max_iters_by_hunt": {str(sp["hunt_name"]): int(sp["max_iters"]) for sp in active_specs},
        "streams_per_slot": int(args.streams),
        "preflight": preflight,
        "aggregate_totals": {
            "total_batches": int(total_batches),
            "total_batches_certified": int(total_batches_certified),
            "total_evals": int(total_evals),
            "total_hits": int(total_hits),
            "total_records_emitted": int(total_records),
            "total_certified_slabs": int(total_certified_slabs),
            "total_world_records_beaten": int(len(world_records_beaten)),
            "peak_combined_vram_bytes": int(peak_combined_vram_bytes),
            "max_kernel_wall_ns": int(max_sync_wall_ns),
            "pending_r2q_after_drain": int(pending_after_drain),
        },
        "binding_audit": binding_audit,
        "world_records_beaten": world_records_beaten,
        "governor_summary": gov_sum,
        "telemetry_percentiles": tel_stats,
        "harvester_receipts": harv_receipts,
        "certifier_summaries": cert_summaries,
        "errors": agg_errors,
    }

    out_path = Path(args.summary_out)
    raw_json = json.dumps(summary, indent=2) + "\n"
    if len(raw_json.encode("utf-8")) >= 1_000_000:
        raise RuntimeError(f"Round-5 summary JSON exceeds 1 MB repo cap: {len(raw_json)} B")
    _, jviols = verify_v3.strict_json_loads(raw_json, out_path.name)
    if jviols:
        raise RuntimeError(f"Round-5 summary JSON violated zero-float rules: {jviols}")
    _atomic_write_text(out_path, raw_json)
    return summary


def merge_drained_summary(args: argparse.Namespace, run_id: str) -> Dict[str, Any]:
    """Finalize r5_summary.json after offline/async certifier drain with strict fail-closed checks."""
    out_path = Path(args.summary_out)
    existing, _ = _load_strict_json_if_exists(out_path)
    same_run_existing = (
        existing
        if isinstance(existing, dict) and str(existing.get("run_id", "")) == str(run_id)
        else None
    )
    specs = build_hunt_specs(args, run_id)
    active_specs = select_active_specs(specs, str(args.hunts))

    run_dir = _run_dir_for(args, run_id)
    logs_dir = run_dir.joinpath("logs")
    gov_telemetry = run_dir.joinpath("telemetry.jsonl")
    gov_summary_path = logs_dir.joinpath("governor_summary.json")

    agg_errors: List[str] = []
    harv_receipts: Dict[str, Any] = {}
    cert_summaries: Dict[str, Any] = {}
    binding_audit: Dict[str, Any] = {}
    world_records_beaten: List[Dict[str, Any]] = []

    total_batches = 0
    total_batches_certified = 0
    total_evals = 0
    total_hits = 0
    total_records = 0
    total_certified_slabs = 0
    peak_combined_vram_bytes = 0
    max_sync_wall_ns = 0

    for sp in active_specs:
        hname = str(sp["hunt_name"])
        rec, errs = _load_strict_json_if_exists(Path(sp["receipt_out"]))
        if rec is None:
            agg_errors.extend([f"receipt:{hname}:{e}" for e in errs])
            harv_receipts[hname] = {"verdict": "MISSING"}
        else:
            harv_receipts[hname] = rec
            if rec.get("verdict") != "PASS":
                agg_errors.append(f"receipt_verdict:{hname}:{rec.get('verdict')}")
            total_batches += int(rec.get("batches_completed", 0))
            total_evals += int(rec.get("total_evals", 0))
            total_hits += int(rec.get("total_hits", 0))
            total_records += int(rec.get("total_records_emitted", 0))
            peak_combined_vram_bytes += int(rec.get("peak_vram_bytes", 0))
            mw = int(rec.get("max_kernel_wall_ns", 0))
            if mw > max_sync_wall_ns:
                max_sync_wall_ns = mw

        csum, cerrs = _load_strict_json_if_exists(Path(sp["cert_summary"]))
        if csum is None:
            agg_errors.extend([f"certifier_summary:{hname}:{e}" for e in cerrs])
            cert_summaries[hname] = {"verdict": "MISSING", "errors": cerrs}
        else:
            cert_summaries[hname] = csum
            if csum.get("verdict") != "PASS":
                agg_errors.append(f"certifier_verdict:{hname}:{csum.get('verdict')}")

        b_ok, b_errs, b_det = _verify_harvester_cert_binding(hname, run_id, rec, csum)
        binding_audit[hname] = b_det
        if not b_ok:
            agg_errors.extend(b_errs)
        elif csum is not None:
            total_batches_certified += int(b_det["credited_batches"])
            total_certified_slabs += int(b_det["credited_slabs"])
            world_records_beaten.extend(_extract_world_records(hname, csum))

    gov_sum, gov_errs = _load_strict_json_if_exists(gov_summary_path)
    if gov_sum is None:
        agg_errors.extend([f"governor_summary:{e}" for e in gov_errs])
        gov_sum = {"verdict": "MISSING"}
    elif gov_sum.get("verdict") != "PASS":
        agg_errors.append(f"governor_verdict:{gov_sum.get('verdict')}")

    tel_stats = summarize_telemetry_jsonl(gov_telemetry)
    if not tel_stats.get("ok"):
        agg_errors.append(f"telemetry_audit_failed:{gov_telemetry}")
    else:
        gov_sum = _enrich_governor_summary(gov_sum, tel_stats)

    pending_after = _count_pending_r2q(active_specs, run_id)
    if pending_after > 0:
        agg_errors.append(f"pending_r2q_after_drain:{pending_after}")

    preflight_obj = same_run_existing.get("preflight", {}) if isinstance(same_run_existing, dict) else {}
    orch_wall_ns = (
        int(same_run_existing.get("total_orchestrator_wall_ns", 0))
        if isinstance(same_run_existing, dict)
        else 0
    )
    dur_target = (
        int(same_run_existing.get("duration_target_sec", args.duration_sec))
        if isinstance(same_run_existing, dict)
        else int(args.duration_sec)
    )
    arena_mb_preserved = (
        int(same_run_existing["arena_mb_per_stream"])
        if isinstance(same_run_existing, dict) and type(same_run_existing.get("arena_mb_per_stream")) is int
        else int(args.arena_mb)
    )
    streams_preserved = (
        int(same_run_existing["streams_per_slot"])
        if isinstance(same_run_existing, dict) and type(same_run_existing.get("streams_per_slot")) is int
        else int(args.streams)
    )
    arena_by_hunt_preserved = (
        dict(same_run_existing["arena_mb_by_hunt"])
        if isinstance(same_run_existing, dict) and isinstance(same_run_existing.get("arena_mb_by_hunt"), dict)
        else {str(sp["hunt_name"]): int(sp["arena_mb"]) for sp in active_specs}
    )
    inner_iters_preserved = (
        dict(same_run_existing["inner_iters_by_hunt"])
        if isinstance(same_run_existing, dict) and isinstance(same_run_existing.get("inner_iters_by_hunt"), dict)
        else {str(sp["hunt_name"]): int(sp["inner_iters"]) for sp in active_specs}
    )
    min_iters_preserved = (
        dict(same_run_existing["min_iters_by_hunt"])
        if isinstance(same_run_existing, dict) and isinstance(same_run_existing.get("min_iters_by_hunt"), dict)
        else {str(sp["hunt_name"]): int(sp["min_iters"]) for sp in active_specs}
    )
    max_iters_preserved = (
        dict(same_run_existing["max_iters_by_hunt"])
        if isinstance(same_run_existing, dict) and isinstance(same_run_existing.get("max_iters_by_hunt"), dict)
        else {str(sp["hunt_name"]): int(sp["max_iters"]) for sp in active_specs}
    )

    summary: Dict[str, Any] = {
        "schema": "r5_hunt_summary_v1",
        "verdict": "PASS" if len(agg_errors) == 0 else "FAIL",
        "run_id": run_id,
        "run_dir": str(run_dir),
        "completed_utc": utc_now(),
        "drain_finalized": True,
        "scope_disclaimer": R5_SCOPE_DISCLAIMER,
        "duration_target_sec": int(dur_target),
        "total_orchestrator_wall_ns": int(orch_wall_ns),
        "arena_mb_per_stream": int(arena_mb_preserved),
        "arena_mb_by_hunt": arena_by_hunt_preserved,
        "inner_iters_by_hunt": inner_iters_preserved,
        "min_iters_by_hunt": min_iters_preserved,
        "max_iters_by_hunt": max_iters_preserved,
        "streams_per_slot": int(streams_preserved),
        "preflight": preflight_obj,
        "aggregate_totals": {
            "total_batches": int(total_batches),
            "total_batches_certified": int(total_batches_certified),
            "total_evals": int(total_evals),
            "total_hits": int(total_hits),
            "total_records_emitted": int(total_records),
            "total_certified_slabs": int(total_certified_slabs),
            "total_world_records_beaten": int(len(world_records_beaten)),
            "peak_combined_vram_bytes": int(peak_combined_vram_bytes),
            "max_kernel_wall_ns": int(max_sync_wall_ns),
            "pending_r2q_after_drain": int(pending_after),
        },
        "binding_audit": binding_audit,
        "world_records_beaten": world_records_beaten,
        "governor_summary": gov_sum,
        "telemetry_percentiles": tel_stats,
        "harvester_receipts": harv_receipts,
        "certifier_summaries": cert_summaries,
        "errors": agg_errors,
    }

    raw_json = json.dumps(summary, indent=2) + "\n"
    if len(raw_json.encode("utf-8")) >= 1_000_000:
        raise RuntimeError(f"Merged Round-5 summary JSON exceeds 1 MB repo cap: {len(raw_json)} B")
    _, jviols = verify_v3.strict_json_loads(raw_json, out_path.name)
    if jviols:
        raise RuntimeError(f"Merged Round-5 summary JSON violated zero-float rules: {jviols}")
    _atomic_write_text(out_path, raw_json)
    return summary


def run_self_test_cross_run() -> Dict[str, Any]:
    """8-case negative & positive regression suite for Round-5 orchestrator hardening.

    Verifies:
      1. Strict per-run directory isolation (run_curr cannot see run_prev's 7-slab summary).
      2. Copying run_prev's 1-batch / 7-slab summary into run_curr's cert dir returns verdict=FAIL
         with 0 stolen certificates and 0 stolen world records (rejecting run_id, hsaco_blake3,
         digest_xor_lo/hi mismatches).
      3. Legacy summary omitting cryptographic binding fields returns verdict=FAIL with 0 stolen certs.
      4. Same run_id with 1-bit tampered digest_xor_lo returns verdict=FAIL with 0 stolen certs.
      5. Genuine cryptographically bound run with retained acked .r2q returns verdict=PASS with 3 certs
         and schema r5_hunt_summary_v1.
      6. Round-5 WDDM-balanced per-hunt defaults (grid 1024/1024/512, iters 12/8/3,
         min_iters 4/4/1, max_iters 48/16/4), CLI overrides (global & per-hunt), clamping
         (1 <= min_iters <= inner_iters <= max_iters), and harvester + certifier CLI wiring.
      7. Round-5 per-stream VRAM caps (arena_mb = 256/256/1536, all <= 1536, combined 3x2 = 4096 MiB)
         and --arena-mb harvester CLI wiring.
      8. --merge-drained-run preserves existing same-run metadata (arena_mb_per_stream,
         streams_per_slot, duration_target_sec, total_orchestrator_wall_ns, preflight) while
         refusing to leak metadata across distinct run_ids.
    """
    checks: List[Dict[str, Any]] = []
    hsaco_prev = "a" * 64
    hsaco_curr = "b" * 64

    def _make_base_run(runs_root: Path, rid: str, hsaco_hex: str, dlo: int, dhi: int) -> Path:
        rdir = runs_root.joinpath(rid)
        rdir.joinpath("logs").mkdir(parents=True, exist_ok=True)
        rdir.joinpath("queue", "ramsey_wr").mkdir(parents=True, exist_ok=True)
        rdir.joinpath("cert", "ramsey_wr").mkdir(parents=True, exist_ok=True)
        _atomic_write_text(
            rdir.joinpath("logs", "receipt_ramsey_wr.json"),
            json.dumps(
                {
                    "schema": "r2_harvester_receipt_v1",
                    "verdict": "PASS",
                    "hunt_id": 1,
                    "hunt_name": "ramsey_wr",
                    "hsaco_blake3": hsaco_hex,
                    "batches_completed": 1,
                    "total_evals": 1000000,
                    "total_hits": 12,
                    "total_records_emitted": 4,
                    "digest_xor_lo": dlo,
                    "digest_xor_hi": dhi,
                    "peak_vram_bytes": 1048576,
                    "max_kernel_wall_ns": 100000000,
                }
            )
            + "\n",
        )
        _atomic_write_text(
            rdir.joinpath("logs", "governor_summary.json"),
            json.dumps({"schema": "r2_governor_summary_v1", "verdict": "PASS", "samples": 1}) + "\n",
        )
        _atomic_write_text(
            rdir.joinpath("telemetry.jsonl"),
            json.dumps(
                {
                    "sample_idx": 1,
                    "pdh_ok": True,
                    "governed_duty_bps": 9000,
                    "effective_compute_bps": 9000,
                    "raw_compute_sum_bps": 9000,
                    "desktop_3d_bps": 100,
                    "system_3d_bps": 100,
                    "dedicated_vram_bytes": 1048576,
                    "action": "hold",
                }
            )
            + "\n",
        )
        return rdir

    def _make_args(runs_root: Path, summary_out: Path) -> argparse.Namespace:
        return argparse.Namespace(
            run_id="",
            duration_sec=15,
            smoke_sec=0,
            hunts="ramsey_wr",
            harvester_exe=DEFAULT_HARVESTER_EXE,
            runs_root=runs_root,
            control_dir=None,
            summary_out=summary_out,
            arena_mb=0,
            arena_mb_ramsey=0,
            arena_mb_sbox=0,
            arena_mb_etp=0,
            streams=2,
            grid_blocks=0,
            grid_ramsey=0,
            grid_sbox=0,
            grid_etp=0,
            block_threads=256,
            inner_iters=0,
            iters_ramsey=0,
            iters_sbox=0,
            iters_etp=0,
            min_iters=0,
            min_iters_ramsey=0,
            min_iters_sbox=0,
            min_iters_etp=0,
            max_iters=0,
            max_iters_ramsey=0,
            max_iters_sbox=0,
            max_iters_etp=0,
            target_ms=350,
            hard_stop_ms=1500,
            max_out_records=4096,
            target_low_bps=8500,
            target_high_bps=9300,
            desktop_3d_backoff_bps=2500,
            cert_drain_timeout_sec=30,
            cert_finalize_timeout_sec=360,
            skip_certifiers=False,
            keep_processed=False,
            dry_run=False,
            merge_drained_run="",
        )

    prev_summary_payload = {
        "schema": "r5_ramsey_wr_cert_summary_v1",
        "verdict": "PASS",
        "run_id": "run_prev",
        "hsaco_blake3": hsaco_prev,
        "batches_verified": 1,
        "total_evals_verified": 1000000,
        "total_records_verified": 4,
        "verified_digest_xor_lo": 0x1111222233334444,
        "verified_digest_xor_hi": 0x5555666677778888,
        "totals": {
            "batches_verified": 1,
            "total_evals_verified": 1000000,
            "total_records_verified": 4,
            "certified_slabs_count": 7,
        },
        "world_records_beaten": [{"target": "R(3,10)>=41", "n": 40, "E": 0}],
    }

    with tempfile.TemporaryDirectory() as td:
        runs_root = Path(td).joinpath("runs")
        r_prev = _make_base_run(runs_root, "run_prev", hsaco_prev, 0x1111222233334444, 0x5555666677778888)
        r_curr = _make_base_run(runs_root, "run_curr", hsaco_curr, 0x9999AAAABBBBCCCC, 0xDDDDEEEEFFFF0001)
        _atomic_write_text(
            r_prev.joinpath("cert", "ramsey_wr", "summary.json"),
            json.dumps(prev_summary_payload) + "\n",
        )

        # Case 1: Strict per-run directory isolation (run_curr has no summary while run_prev has 7 slabs)
        s1 = merge_drained_summary(_make_args(runs_root, Path(td).joinpath("out1.json")), "run_curr")
        ok1 = (
            s1["schema"] == "r5_hunt_summary_v1"
            and s1["verdict"] == "FAIL"
            and s1["aggregate_totals"]["total_certified_slabs"] == 0
            and s1["aggregate_totals"]["total_world_records_beaten"] == 0
        )
        checks.append(
            {
                "case": "1_per_run_dir_isolation",
                "ok": ok1,
                "verdict": s1["verdict"],
                "credited_slabs": s1["aggregate_totals"]["total_certified_slabs"],
            }
        )

        # Case 2: Exact 1-batch cross-run summary theft (run_prev summary placed into run_curr)
        _atomic_write_text(
            r_curr.joinpath("cert", "ramsey_wr", "summary.json"),
            json.dumps(prev_summary_payload) + "\n",
        )
        s2 = merge_drained_summary(_make_args(runs_root, Path(td).joinpath("out2.json")), "run_curr")
        err2_txt = " | ".join(s2["errors"])
        ok2 = (
            s2["verdict"] == "FAIL"
            and s2["aggregate_totals"]["total_certified_slabs"] == 0
            and s2["aggregate_totals"]["total_world_records_beaten"] == 0
            and "run_id_mismatch" in err2_txt
            and "hsaco_blake3_mismatch" in err2_txt
            and "digest_xor_lo_mismatch" in err2_txt
            and "digest_xor_hi_mismatch" in err2_txt
        )
        checks.append(
            {
                "case": "2_cross_run_1batch_theft_rejected",
                "ok": ok2,
                "verdict": s2["verdict"],
                "credited_slabs": s2["aggregate_totals"]["total_certified_slabs"],
                "errors": s2["errors"],
            }
        )

        # Case 3: Legacy summary missing binding fields (matching batches_verified == 1, 7 slabs)
        legacy_payload = {
            "schema": "r5_ramsey_wr_cert_summary_v1",
            "verdict": "PASS",
            "totals": {"batches_verified": 1, "certified_slabs_count": 7},
            "world_records_beaten": [{"target": "R(3,10)>=41", "n": 40, "E": 0}],
        }
        _atomic_write_text(r_curr.joinpath("cert", "ramsey_wr", "summary.json"), json.dumps(legacy_payload) + "\n")
        s3 = merge_drained_summary(_make_args(runs_root, Path(td).joinpath("out3.json")), "run_curr")
        ok3 = (
            s3["verdict"] == "FAIL"
            and s3["aggregate_totals"]["total_certified_slabs"] == 0
            and s3["aggregate_totals"]["total_world_records_beaten"] == 0
        )
        checks.append(
            {
                "case": "3_missing_binding_fields_rejected",
                "ok": ok3,
                "verdict": s3["verdict"],
                "credited_slabs": s3["aggregate_totals"]["total_certified_slabs"],
            }
        )

        # Case 4: Same run_id & hsaco & counts, 1-bit tampered digest_xor_lo
        tampered_payload = {
            "schema": "r5_ramsey_wr_cert_summary_v1",
            "verdict": "PASS",
            "run_id": "run_curr",
            "hsaco_blake3": hsaco_curr,
            "batches_verified": 1,
            "total_evals_verified": 1000000,
            "total_records_verified": 4,
            "verified_digest_xor_lo": 0x9999AAAABBBBCCCD,  # 1-bit flip
            "verified_digest_xor_hi": 0xDDDDEEEEFFFF0001,
            "totals": {"batches_verified": 1, "certified_slabs_count": 7},
        }
        _atomic_write_text(r_curr.joinpath("cert", "ramsey_wr", "summary.json"), json.dumps(tampered_payload) + "\n")
        s4 = merge_drained_summary(_make_args(runs_root, Path(td).joinpath("out4.json")), "run_curr")
        ok4 = (
            s4["verdict"] == "FAIL"
            and s4["aggregate_totals"]["total_certified_slabs"] == 0
            and any("digest_xor_lo_mismatch" in e for e in s4["errors"])
        )
        checks.append(
            {
                "case": "4_tampered_digest_xor_rejected",
                "ok": ok4,
                "verdict": s4["verdict"],
                "credited_slabs": s4["aggregate_totals"]["total_certified_slabs"],
            }
        )

        # Case 5: Positive control — genuine cryptographically bound run + retained acked .r2q file
        valid_payload = {
            "schema": "r5_ramsey_wr_cert_summary_v1",
            "verdict": "PASS",
            "run_id": "run_curr",
            "hsaco_blake3": hsaco_curr,
            "batches_verified": 1,
            "total_evals_verified": 1000000,
            "total_records_verified": 4,
            "verified_digest_xor_lo": 0x9999AAAABBBBCCCC,
            "verified_digest_xor_hi": 0xDDDDEEEEFFFF0001,
            "totals": {"batches_verified": 1, "certified_slabs_count": 3},
            "world_records_beaten": [{"target": "R(3,10)>=41", "n": 40, "E": 0}],
        }
        _atomic_write_text(r_curr.joinpath("cert", "ramsey_wr", "summary.json"), json.dumps(valid_payload) + "\n")
        r_curr.joinpath("queue", "ramsey_wr", "batch_00000001_s0.r2q").write_bytes(b"retained-r2q-placeholder")
        _atomic_write_text(
            r_curr.joinpath("cert", "ramsey_wr", "acked_batches.json"),
            json.dumps({"schema": "r5_acked_batches_v1", "run_id": "run_curr", "acked_batches": ["batch_00000001_s0.r2q"]}) + "\n",
        )
        s5 = merge_drained_summary(_make_args(runs_root, Path(td).joinpath("out5.json")), "run_curr")
        ok5 = (
            s5["schema"] == "r5_hunt_summary_v1"
            and s5["verdict"] == "PASS"
            and s5["aggregate_totals"]["pending_r2q_after_drain"] == 0
            and s5["aggregate_totals"]["total_certified_slabs"] == 3
            and s5["aggregate_totals"]["total_world_records_beaten"] == 1
            and s5["binding_audit"]["ramsey_wr"]["ok"] is True
        )
        checks.append(
            {
                "case": "5_valid_bound_run_with_acked_keep_processed",
                "ok": ok5,
                "verdict": s5["verdict"],
                "credited_slabs": s5["aggregate_totals"]["total_certified_slabs"],
                "world_records_beaten": s5["aggregate_totals"]["total_world_records_beaten"],
            }
        )

        # Case 6: Round-5 WDDM-balanced defaults, --min-iters / --max-iters CLI wiring & clamping
        parser = build_arg_parser()
        default_args = parser.parse_args(["--runs-root", str(runs_root), "--summary-out", str(Path(td).joinpath("out6.json"))])
        default_specs = {str(sp["hunt_name"]): sp for sp in build_hunt_specs(default_args, "run_curr")}
        exp_defaults = {
            "ramsey_wr": {"slot_id": 0, "hunt_id": 1, "grid_blocks": 1024, "block_threads": 256, "inner_iters": 12, "min_iters": 4, "max_iters": 48},
            "sbox_wr": {"slot_id": 1, "hunt_id": 2, "grid_blocks": 1024, "block_threads": 256, "inner_iters": 8, "min_iters": 4, "max_iters": 16},
            "etp_native": {"slot_id": 2, "hunt_id": 3, "grid_blocks": 512, "block_threads": 256, "inner_iters": 3, "min_iters": 1, "max_iters": 4},
        }
        ok6_defaults = (
            set(default_specs.keys()) == set(exp_defaults.keys())
            and all(
                all(int(default_specs[k][fld]) == val for fld, val in fields.items())
                for k, fields in exp_defaults.items()
            )
        )
        ok6_cmds = True
        for hname, fields in exp_defaults.items():
            hcmd = build_harvester_cmd(
                DEFAULT_HARVESTER_EXE,
                default_specs[hname],
                default_args,
                60,
                runs_root.joinpath("run_curr", "control"),
                runs_root.joinpath("run_curr", "logs", "stop.flag"),
            )
            for flag, key in (
                ("--grid-blocks", "grid_blocks"),
                ("--inner-iters", "inner_iters"),
                ("--min-iters", "min_iters"),
                ("--max-iters", "max_iters"),
            ):
                if flag not in hcmd:
                    ok6_cmds = False
                else:
                    idx = hcmd.index(flag)
                    if idx + 1 >= len(hcmd) or hcmd[idx + 1] != str(fields[key]):
                        ok6_cmds = False
            ccmd = build_certifier_cmd(
                default_specs[hname],
                default_args,
                "run_curr",
                runs_root.joinpath("run_curr", "logs", "stop_cert.flag"),
            )
            if "-B" not in ccmd or "--run-id" not in ccmd or "--const-file" not in ccmd or "--stop-file" not in ccmd:
                ok6_cmds = False
        ov_args = parser.parse_args(
            [
                "--runs-root",
                str(runs_root),
                "--min-iters-ramsey",
                "6",
                "--min-iters-sbox",
                "999",
                "--iters-etp",
                "6",
                "--max-iters-ramsey",
                "8",
                "--max-iters-sbox",
                "2",
                "--max-iters-etp",
                "12",
            ]
        )
        ov_specs = {str(sp["hunt_name"]): sp for sp in build_hunt_specs(ov_args, "run_curr")}
        glob_args = parser.parse_args(
            [
                "--runs-root",
                str(runs_root),
                "--min-iters",
                "6",
                "--max-iters",
                "10",
                "--iters-etp",
                "5",
                "--max-iters-etp",
                "2",
            ]
        )
        glob_specs = {str(sp["hunt_name"]): sp for sp in build_hunt_specs(glob_args, "run_curr")}
        iters_above_max_args = parser.parse_args(
            [
                "--runs-root",
                str(runs_root),
                "--iters-etp",
                "9",
            ]
        )
        iters_above_max_specs = {str(sp["hunt_name"]): sp for sp in build_hunt_specs(iters_above_max_args, "run_curr")}
        ok6_clamp = (
            int(ov_specs["ramsey_wr"]["min_iters"]) == 6
            and int(ov_specs["sbox_wr"]["min_iters"]) == 8  # clamped <= initial 8
            and int(ov_specs["etp_native"]["min_iters"]) == 1
            and int(ov_specs["ramsey_wr"]["max_iters"]) == 12  # 8 clamped >= initial 12
            and int(ov_specs["sbox_wr"]["max_iters"]) == 8  # 2 clamped >= min/initial 8
            and int(ov_specs["etp_native"]["max_iters"]) == 12
            and int(glob_specs["ramsey_wr"]["min_iters"]) == 6
            and int(glob_specs["sbox_wr"]["min_iters"]) == 6
            and int(glob_specs["etp_native"]["min_iters"]) == 5  # global 6 clamped <= --iters-etp 5
            and int(glob_specs["ramsey_wr"]["max_iters"]) == 12  # global 10 clamped >= initial 12
            and int(glob_specs["sbox_wr"]["max_iters"]) == 10
            and int(glob_specs["etp_native"]["max_iters"]) == 5  # per-hunt 2 clamped >= min/initial 5
            and int(iters_above_max_specs["etp_native"]["max_iters"]) == 9  # default 4 clamped >= --iters-etp 9
        )
        ok6 = ok6_defaults and ok6_cmds and ok6_clamp
        checks.append(
            {
                "case": "6_min_max_iters_cli_wiring_and_clamp",
                "ok": ok6,
                "defaults_ok": ok6_defaults,
                "cmds_ok": ok6_cmds,
                "clamp_ok": ok6_clamp,
            }
        )

        # Case 7: Default per-stream VRAM cap (arena_mb: 256 / 256 / 1536, all <= 1536, 3x2 total = 4096 MiB)
        exp_arena = {"ramsey_wr": 256, "sbox_wr": 256, "etp_native": 1536}
        ok7_vals = (
            all(
                int(default_specs[k]["arena_mb"]) == v and int(default_specs[k]["arena_mb"]) <= 1536
                for k, v in exp_arena.items()
            )
            and (sum(int(default_specs[k]["arena_mb"]) for k in exp_arena) * int(default_args.streams)) == 4096
        )
        ok7_cmd = True
        for hname, exp_am in exp_arena.items():
            cmd = build_harvester_cmd(
                DEFAULT_HARVESTER_EXE,
                default_specs[hname],
                default_args,
                60,
                runs_root.joinpath("run_curr", "control"),
                runs_root.joinpath("run_curr", "logs", "stop.flag"),
            )
            idx = cmd.index("--arena-mb")
            if cmd[idx + 1] != str(exp_am):
                ok7_cmd = False
        ok7 = ok7_vals and ok7_cmd
        checks.append(
            {
                "case": "7_default_arena_mb_vram_cap",
                "ok": ok7,
                "arena_mb_by_hunt": {k: int(default_specs[k]["arena_mb"]) for k in exp_arena},
                "combined_2stream_arena_mb": sum(int(default_specs[k]["arena_mb"]) for k in exp_arena) * 2,
            }
        )

        # Case 8: --merge-drained-run preserves same-run metadata & refuses cross-run metadata bleed
        out8_path = Path(td).joinpath("out8.json")
        _atomic_write_text(
            out8_path,
            json.dumps(
                {
                    "schema": "r5_hunt_summary_v1",
                    "verdict": "PASS",
                    "run_id": "run_curr",
                    "duration_target_sec": 1800,
                    "total_orchestrator_wall_ns": 1801234567890,
                    "arena_mb_per_stream": 1024,
                    "streams_per_slot": 1,
                    "preflight": {"ok": True},
                }
            )
            + "\n",
        )
        args8 = _make_args(runs_root, out8_path)
        args8.arena_mb = 0
        args8.streams = 2
        s8 = merge_drained_summary(args8, "run_curr")

        out8_other = Path(td).joinpath("out8_other.json")
        _atomic_write_text(
            out8_other,
            json.dumps(
                {
                    "schema": "r5_hunt_summary_v1",
                    "verdict": "PASS",
                    "run_id": "run_unrelated",
                    "duration_target_sec": 9999,
                    "total_orchestrator_wall_ns": 999999999,
                    "arena_mb_per_stream": 512,
                    "streams_per_slot": 1,
                    "preflight": {"ok": True, "stale": True},
                }
            )
            + "\n",
        )
        args8_other = _make_args(runs_root, out8_other)
        args8_other.duration_sec = 45
        args8_other.arena_mb = 0
        args8_other.streams = 2
        s8_other = merge_drained_summary(args8_other, "run_curr")

        ok8 = (
            s8["schema"] == "r5_hunt_summary_v1"
            and s8["verdict"] == "PASS"
            and s8["drain_finalized"] is True
            and s8["arena_mb_per_stream"] == 1024
            and s8["streams_per_slot"] == 1
            and s8["duration_target_sec"] == 1800
            and s8["total_orchestrator_wall_ns"] == 1801234567890
            and s8["preflight"] == {"ok": True}
            and s5["arena_mb_per_stream"] == 0
            and s5["streams_per_slot"] == 2
            and s8_other["duration_target_sec"] == 45
            and s8_other["arena_mb_per_stream"] == 0
            and s8_other["streams_per_slot"] == 2
            and s8_other["preflight"] == {}
        )
        checks.append(
            {
                "case": "8_merge_drained_preserves_metadata",
                "ok": ok8,
                "preserved_arena_mb": s8["arena_mb_per_stream"],
                "preserved_streams": s8["streams_per_slot"],
                "cross_run_metadata_isolated": s8_other["preflight"] == {},
            }
        )

    all_ok = all(bool(c["ok"]) for c in checks)
    return {
        "schema": "r5_hunt_cross_run_selftest_v1",
        "verdict": "PASS" if all_ok else "FAIL",
        "checks_passed": sum(1 for c in checks if c["ok"]),
        "checks_total": len(checks),
        "checks": checks,
    }


def build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description="Round-5 3-Slot 90%-Duty-Cycle World-Record Sprint Orchestrator")
    parser.add_argument("--run-id", type=str, default="")
    parser.add_argument("--duration-sec", type=int, default=1800, help="Hunt duration in seconds (default 1800)")
    parser.add_argument("--smoke-sec", type=int, default=0, help="Short smoke-test override (e.g. 20)")
    parser.add_argument(
        "--hunts",
        type=str,
        default="ramsey_wr,sbox_wr,etp_native",
        help="Comma-separated hunt subset (default: ramsey_wr,sbox_wr,etp_native)",
    )
    parser.add_argument("--harvester-exe", type=Path, default=DEFAULT_HARVESTER_EXE)
    parser.add_argument("--runs-root", type=Path, default=DEFAULT_RUNS_ROOT, help="Per-run isolation root dir")
    parser.add_argument("--control-dir", type=Path, default=None, help="Override control dir (default: <runs-root>/<run-id>/control)")
    parser.add_argument("--summary-out", type=Path, default=DEFAULT_SUMMARY_OUT)
    parser.add_argument(
        "--arena-mb",
        type=int,
        default=0,
        help="Global VRAM arena MiB/stream override (0 = per-hunt defaults: 256, 256, 1536)",
    )
    parser.add_argument("--arena-mb-ramsey", type=int, default=0, help="Slot 0 ramsey_wr arena MiB/stream (0 = global or default 256)")
    parser.add_argument("--arena-mb-sbox", type=int, default=0, help="Slot 1 sbox_wr arena MiB/stream (0 = global or default 256)")
    parser.add_argument("--arena-mb-etp", type=int, default=0, help="Slot 2 etp_native arena MiB/stream (0 = global or default 1536)")
    parser.add_argument("--streams", type=int, default=2, help="Async streams per slot (1 or 2)")
    parser.add_argument("--grid-blocks", type=int, default=0, help="Global override (0 = per-hunt defaults: 1024, 1024, 512)")
    parser.add_argument("--grid-ramsey", type=int, default=0, help="Slot 0 ramsey_wr grid blocks (default 1024)")
    parser.add_argument("--grid-sbox", type=int, default=0, help="Slot 1 sbox_wr grid blocks (default 1024)")
    parser.add_argument("--grid-etp", type=int, default=0, help="Slot 2 etp_native grid blocks (default 512)")
    parser.add_argument("--block-threads", type=int, default=256)
    parser.add_argument("--inner-iters", type=int, default=0, help="Global override (0 = per-hunt defaults: 12, 8, 3)")
    parser.add_argument("--iters-ramsey", type=int, default=0, help="Slot 0 ramsey_wr initial inner_iters (default 12)")
    parser.add_argument("--iters-sbox", type=int, default=0, help="Slot 1 sbox_wr initial inner_iters (default 8)")
    parser.add_argument("--iters-etp", type=int, default=0, help="Slot 2 etp_native initial inner_iters (default 3)")
    parser.add_argument("--min-iters", type=int, default=0, help="Global minimum inner_iters floor override (0 = per-hunt defaults: 4, 4, 1)")
    parser.add_argument("--min-iters-ramsey", type=int, default=0, help="Slot 0 ramsey_wr minimum inner_iters floor (0 = global/default 4, clamped <= initial)")
    parser.add_argument("--min-iters-sbox", type=int, default=0, help="Slot 1 sbox_wr minimum inner_iters floor (0 = global/default 4, clamped <= initial)")
    parser.add_argument("--min-iters-etp", type=int, default=0, help="Slot 2 etp_native minimum inner_iters floor (0 = global/default 1, clamped <= initial)")
    parser.add_argument("--max-iters", type=int, default=0, help="Global maximum inner_iters ceiling override (0 = per-hunt defaults: 48, 16, 4)")
    parser.add_argument("--max-iters-ramsey", type=int, default=0, help="Slot 0 ramsey_wr maximum inner_iters ceiling (0 = global/default 48, clamped >= max(min, initial))")
    parser.add_argument("--max-iters-sbox", type=int, default=0, help="Slot 1 sbox_wr maximum inner_iters ceiling (0 = global/default 16, clamped >= max(min, initial))")
    parser.add_argument("--max-iters-etp", type=int, default=0, help="Slot 2 etp_native maximum inner_iters ceiling (0 = global/default 4, clamped >= max(min, initial))")
    parser.add_argument("--target-ms", type=int, default=350)
    parser.add_argument("--hard-stop-ms", type=int, default=1500)
    parser.add_argument("--max-out-records", type=int, default=4096)
    parser.add_argument("--target-low-bps", type=int, default=8500)
    parser.add_argument("--target-high-bps", type=int, default=9300)
    parser.add_argument("--desktop-3d-backoff-bps", type=int, default=2500)
    parser.add_argument("--cert-drain-timeout-sec", type=int, default=180)
    parser.add_argument(
        "--cert-finalize-timeout-sec",
        type=int,
        default=360,
        help="Timeout (s) per certifier after stop-file for post-drain global-champion .slab certification (default 360)",
    )
    parser.add_argument("--skip-certifiers", action="store_true")
    parser.add_argument("--keep-processed", action="store_true")
    parser.add_argument("--dry-run", action="store_true", help="Run pre-flight checks and print plan without GPU launch")
    parser.add_argument("--merge-drained-run", type=str, default="", help="Finalize r5_summary.json after certifiers drain")
    parser.add_argument("--self-test-cross-run", action="store_true", help="Run Round-5 8-case cross-run binding & hardening regression suite")
    return parser


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = build_arg_parser()
    args = parser.parse_args(argv)

    if args.self_test_cross_run:
        res = run_self_test_cross_run()
        raw = json.dumps(res, indent=2) + "\n"
        _, jv = verify_v3.strict_json_loads(raw, "self_test_cross_run.json")
        if jv:
            raise RuntimeError(f"self-test JSON violated zero-float rules: {jv}")
        print(raw, end="")
        return 0 if res.get("verdict") == "PASS" else 1

    if args.merge_drained_run:
        result = merge_drained_summary(args, str(args.merge_drained_run))
        print(json.dumps(result, indent=2))
        return 0 if result.get("verdict") == "PASS" else 1

    result = run_orchestrator(args)
    print(json.dumps(result, indent=2))
    return 0 if result.get("verdict") == "PASS" else 1


if __name__ == "__main__":
    raise SystemExit(main())
