"""Turnkey 30-Minute 90%-Duty-Cycle Burn-In Orchestrator for Round 2 (`hunts_r2`).

Spawns and coordinates in parallel:
  * 3 native C++/HIP `r2_harvester.exe` processes (Slots 0, 1, 2; 2 overlapping
    `hipStreamNonBlocking` streams per slot = 6 concurrent async compute streams)
  * 3 async CPU certifiers (`cert_hunt_a.py`, `cert_hunt_b.py`, `cert_hunt_c.py`)
  * 1 live pure-integer Windows PDH GPU utilization governor (`governor_r2.py`)

Hard Cert-Plane & Safety Laws:
  * Strictly ZERO floats (`verify_v3` clean: no `float`, no `/`, no `time.perf_counter()`).
  * Always sets `PYTHONDONTWRITEBYTECODE=1` on every spawned Python child.
  * Pre-flight validates all binaries, `.hsaco` ISA audits (`0` FP / `0` scratch),
    and certifier scripts before touching the GPU.
  * Never modifies Windows TDR, driver, power, or display settings.
  * Produces pure-integer `evidence/hunts_r2/burnin_summary.json` with explicit
    scientific-honesty scope disclaimers (`AGENTS.md`).
"""

from __future__ import annotations

import argparse
import ctypes
import json
import os
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
HUNTS_R2_DIR = Path(__file__).resolve().parent
R2_OUT_ROOT = Path(r"E:\math-big-bang-v2\hunts_r2")
DEFAULT_HARVESTER_EXE = R2_OUT_ROOT.joinpath("bin", "r2_harvester.exe")
DEFAULT_CONTROL_DIR = R2_OUT_ROOT.joinpath("control")
DEFAULT_SUMMARY_OUT = REPO_ROOT.joinpath("evidence", "hunts_r2", "burnin_summary.json")

if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import verify_v3  # noqa: E402


def utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def default_run_id() -> str:
    return datetime.now(timezone.utc).strftime("r2_%Y%m%d_%H%M%S")


def sleep_ms(ms: int) -> None:
    if ms <= 0:
        return
    if os.name == "nt":
        ctypes.windll.kernel32.Sleep(ctypes.c_uint32(int(ms)))
    else:
        sec = (int(ms) + 999) // 1000
        if sec > 0:
            time.sleep(sec)


ATOMIC_REPLACE_RETRIES = 40
ATOMIC_REPLACE_SLEEP_MS = 25
PDH_RAW_OUTLIER_THRESHOLD_BPS = 100_000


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


def summarize_telemetry_jsonl(telemetry_path: Path) -> Dict[str, Any]:
    """Compute exact pure-integer percentiles and PDH outlier audit from telemetry JSONL."""
    if not telemetry_path.is_file():
        return {"ok": False, "error": f"missing:{telemetry_path}"}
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

    for ln in telemetry_path.read_text(encoding="utf-8").splitlines():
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


def _blake3_hex(path: Path) -> str:
    return verify_v3.blake3_hash(path.read_bytes()).hex()


def _load_strict_json_if_exists(path: Path) -> Tuple[Optional[Dict[str, Any]], List[str]]:
    if not path.is_file():
        return None, [f"missing:{path}"]
    try:
        raw = path.read_text(encoding="utf-8")
    except OSError as exc:
        return None, [f"read_error:{path}:{exc}"]
    parsed, viols = verify_v3.strict_json_loads(raw, path.name)
    if viols:
        return None, [f"{v.code}:{v.detail}" for v in viols]
    if not isinstance(parsed, dict):
        return None, [f"not_json_object:{path}"]
    return parsed, []


def build_hunt_specs(args: argparse.Namespace, run_id: str) -> List[Dict[str, Any]]:
    logs_dir = R2_OUT_ROOT.joinpath("logs", run_id)
    gb_a = int(args.grid_a) if int(args.grid_a) > 0 else (int(args.grid_blocks) if int(args.grid_blocks) > 0 else 2048)
    gb_b = int(args.grid_b) if int(args.grid_b) > 0 else (int(args.grid_blocks) if int(args.grid_blocks) > 0 else 2048)
    gb_c = int(args.grid_c) if int(args.grid_c) > 0 else (int(args.grid_blocks) if int(args.grid_blocks) > 0 else 4096)
    it_a = int(args.iters_a) if int(args.iters_a) > 0 else (int(args.inner_iters) if int(args.inner_iters) > 0 else 16)
    it_b = int(args.iters_b) if int(args.iters_b) > 0 else (int(args.inner_iters) if int(args.inner_iters) > 0 else 16)
    it_c = int(args.iters_c) if int(args.iters_c) > 0 else (int(args.inner_iters) if int(args.inner_iters) > 0 else 32)
    return [
        {
            "slot_id": 0,
            "hunt_id": 1,
            "hunt_name": "hunt_a",
            "label": "PvsNP B2/U2/Rung-4 Harvester",
            "hsaco": R2_OUT_ROOT.joinpath("hsaco", "r2_hunt_a_pvsnp.hsaco"),
            "const_file": R2_OUT_ROOT.joinpath("const", "hunt_a_const.bin"),
            "queue_dir": R2_OUT_ROOT.joinpath("queue", "hunt_a"),
            "cert_script": HUNTS_R2_DIR.joinpath("hunt_a_pvsnp", "cert_hunt_a.py"),
            "cert_summary": R2_OUT_ROOT.joinpath("cert", "hunt_a", "summary.json"),
            "receipt_out": logs_dir.joinpath("receipt_hunt_a.json"),
            "seed_hex": "0x523248554E544131",
            "grid_blocks": gb_a,
            "block_threads": int(args.block_threads),
            "inner_iters": it_a,
            "require_wmma": False,
        },
        {
            "slot_id": 1,
            "hunt_id": 2,
            "hunt_name": "hunt_b",
            "label": "RH-Min Carry/Beurling-16/Weil-512 Harvester",
            "hsaco": R2_OUT_ROOT.joinpath("hsaco", "r2_hunt_b_rhmin.hsaco"),
            "const_file": R2_OUT_ROOT.joinpath("const", "hunt_b_const.bin"),
            "queue_dir": R2_OUT_ROOT.joinpath("queue", "hunt_b"),
            "cert_script": HUNTS_R2_DIR.joinpath("hunt_b_rhmin", "cert_hunt_b.py"),
            "cert_summary": R2_OUT_ROOT.joinpath("cert", "hunt_b", "summary.json"),
            "receipt_out": logs_dir.joinpath("receipt_hunt_b.json"),
            "seed_hex": "0x523248554E544232",
            "grid_blocks": gb_b,
            "block_threads": int(args.block_threads),
            "inner_iters": it_b,
            "require_wmma": False,
        },
        {
            "slot_id": 2,
            "hunt_id": 3,
            "hunt_name": "hunt_c",
            "label": "Deep Alien 1M-Genome INT8 WMMA Harvester",
            "hsaco": R2_OUT_ROOT.joinpath("hsaco", "r2_hunt_c_alien.hsaco"),
            "const_file": R2_OUT_ROOT.joinpath("const", "hunt_c_const.bin"),
            "queue_dir": R2_OUT_ROOT.joinpath("queue", "hunt_c"),
            "cert_script": HUNTS_R2_DIR.joinpath("hunt_c_alien", "cert_hunt_c.py"),
            "cert_summary": R2_OUT_ROOT.joinpath("cert", "hunt_c", "summary.json"),
            "receipt_out": logs_dir.joinpath("receipt_hunt_c.json"),
            "seed_hex": "0x523248554E544333",
            "grid_blocks": gb_c,
            "block_threads": int(args.block_threads),
            "inner_iters": it_c,
            "require_wmma": True,
        },
    ]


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
        "hsaco_blake3": hsaco_digests,
        "const_blake3": const_digests,
        "errors": errors,
    }


def _count_pending_r2q(specs: Sequence[Dict[str, Any]]) -> int:
    total = 0
    for sp in specs:
        qdir = Path(sp["queue_dir"])
        if qdir.is_dir():
            total += sum(1 for _ in qdir.glob("*.r2q"))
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


def run_orchestrator(args: argparse.Namespace) -> Dict[str, Any]:
    run_id = str(args.run_id) if args.run_id else default_run_id()
    duration_sec = int(args.smoke_sec) if int(args.smoke_sec) > 0 else int(args.duration_sec)
    harvester_exe = Path(args.harvester_exe).resolve()
    governor_script = HUNTS_R2_DIR.joinpath("governor_r2.py")
    control_dir = Path(args.control_dir)
    logs_dir = R2_OUT_ROOT.joinpath("logs", run_id)
    specs = build_hunt_specs(args, run_id)

    selected_names = set(s.strip() for s in str(args.hunts).split(",") if s.strip())
    active_specs = [sp for sp in specs if sp["hunt_name"] in selected_names]
    if not active_specs:
        raise ValueError(f"No valid hunts selected from --hunts={args.hunts!r}")

    preflight = preflight_check(harvester_exe, governor_script, active_specs)
    if args.dry_run:
        plan: Dict[str, Any] = {
            "schema": "r2_burnin_dry_run_v1",
            "verdict": "PASS" if preflight["ok"] else "NOT_READY",
            "run_id": run_id,
            "duration_sec": int(duration_sec),
            "arena_mb_per_stream": int(args.arena_mb),
            "streams_per_slot": int(args.streams),
            "target_ms": int(args.target_ms),
            "hard_stop_ms": int(args.hard_stop_ms),
            "preflight": preflight,
            "active_hunts": [
                {
                    "slot_id": int(sp["slot_id"]),
                    "hunt_id": int(sp["hunt_id"]),
                    "hunt_name": str(sp["hunt_name"]),
                    "grid_blocks": int(sp["grid_blocks"]),
                    "block_threads": int(sp["block_threads"]),
                    "inner_iters": int(sp["inner_iters"]),
                    "hsaco": str(sp["hsaco"]),
                    "const_file": str(sp["const_file"]),
                    "queue_dir": str(sp["queue_dir"]),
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
    gov_telemetry = R2_OUT_ROOT.joinpath(f"telemetry_{run_id}.jsonl")
    gov_summary_path = logs_dir.joinpath("governor_summary.json")

    open_logs: List[Any] = []
    gov_proc: Optional[subprocess.Popen[bytes]] = None
    cert_procs: Dict[str, subprocess.Popen[bytes]] = {}
    harv_procs: Dict[str, subprocess.Popen[bytes]] = {}
    harv_rcs: Dict[str, int] = {}
    cert_rcs: Dict[str, int] = {}
    abort_reason = ""

    try:
        # 1. Start Async CPU Certifiers (polling queues concurrently)
        if not args.skip_certifiers:
            for sp in active_specs:
                hname = str(sp["hunt_name"])
                Path(sp["queue_dir"]).mkdir(parents=True, exist_ok=True)
                Path(sp["cert_summary"]).parent.mkdir(parents=True, exist_ok=True)
                clog = logs_dir.joinpath(f"cert_{hname}.log").open("wb")
                open_logs.append(clog)
                ccmd = [
                    sys.executable,
                    "-B",
                    str(sp["cert_script"]),
                    "--stop-file",
                    str(cert_stop_file),
                ]
                cert_procs[hname] = subprocess.Popen(
                    ccmd,
                    stdout=clog,
                    stderr=subprocess.STDOUT,
                    env=child_env,
                )

        # 2. Start Native C++/HIP Dual-Stream Harvesters across Slots 0, 1, 2
        #    BEFORE governor_r2.py so exact OS PIDs are passed on Sample 1!
        launched_pids: List[str] = []
        for sp in active_specs:
            hname = str(sp["hunt_name"])
            hlog = logs_dir.joinpath(f"harvester_{hname}.log").open("wb")
            open_logs.append(hlog)
            hcmd = [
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
                str(int(args.arena_mb)),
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
                "--target-ms",
                str(int(args.target_ms)),
                "--hard-stop-ms",
                str(int(args.hard_stop_ms)),
                "--max-out-records",
                str(int(args.max_out_records)),
                "--who",
                f"r2-burnin-{hname}-s{int(sp['slot_id'])}",
                "--what",
                f"Round-2 {duration_sec}s burn-in {hname}",
                "--evidence",
                str(args.summary_out),
            ]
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
                if _count_pending_r2q(active_specs) == 0:
                    break
                if all(p.poll() is not None for p in cert_procs.values()):
                    break
                sleep_ms(500)

            _atomic_write_text(cert_stop_file, f"done_utc={utc_now()}\n")
            for hname, cproc in cert_procs.items():
                try:
                    cert_rcs[hname] = int(cproc.wait(timeout=60))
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

    # 7. Aggregate exact pure-integer burn-in summary
    harv_receipts: Dict[str, Any] = {}
    cert_summaries: Dict[str, Any] = {}
    agg_errors: List[str] = []
    if abort_reason:
        agg_errors.append(abort_reason)

    total_batches = 0
    total_evals = 0
    total_hits = 0
    total_records = 0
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

    gov_sum, gov_errs = _load_strict_json_if_exists(gov_summary_path)
    if gov_sum is None:
        agg_errors.extend([f"governor_summary:{e}" for e in gov_errs])
        gov_sum = {"verdict": "MISSING"}
    elif gov_sum.get("verdict") != "PASS":
        agg_errors.append(f"governor_verdict:{gov_sum.get('verdict')}")

    pending_after_drain = _count_pending_r2q(active_specs)
    if not args.skip_certifiers and pending_after_drain > 0:
        agg_errors.append(f"pending_r2q_after_drain:{pending_after_drain}")

    verdict = "PASS" if len(agg_errors) == 0 else "FAIL"
    summary: Dict[str, Any] = {
        "schema": "r2_burnin_summary_v1",
        "verdict": verdict,
        "run_id": run_id,
        "completed_utc": utc_now(),
        "scope_disclaimer": (
            "No route to proving P!=NP or RH is claimed; finite-width Weil positivity, "
            "finite-n circuit lower bounds, and GPU search metrics say nothing beyond "
            "what is formally machine-checked by dual C99==Rust verifiers."
        ),
        "duration_target_sec": int(duration_sec),
        "total_orchestrator_wall_ns": int(total_wall_ns),
        "arena_mb_per_stream": int(args.arena_mb),
        "streams_per_slot": int(args.streams),
        "preflight": preflight,
        "aggregate_totals": {
            "total_batches": int(total_batches),
            "total_evals": int(total_evals),
            "total_hits": int(total_hits),
            "total_records_emitted": int(total_records),
            "peak_combined_vram_bytes": int(peak_combined_vram_bytes),
            "max_kernel_wall_ns": int(max_sync_wall_ns),
            "pending_r2q_after_drain": int(pending_after_drain),
        },
        "governor_summary": gov_sum,
        "telemetry_percentiles": summarize_telemetry_jsonl(gov_telemetry),
        "harvester_receipts": harv_receipts,
        "certifier_summaries": cert_summaries,
        "errors": agg_errors,
    }

    out_path = Path(args.summary_out)
    raw_json = json.dumps(summary, indent=2) + "\n"
    _, jviols = verify_v3.strict_json_loads(raw_json, out_path.name)
    if jviols:
        raise RuntimeError(f"Burn-in summary JSON violated zero-float rules: {jviols}")
    _atomic_write_text(out_path, raw_json)
    return summary


def _extract_cert_batches_verified(csum: Dict[str, Any]) -> int:
    totals = csum.get("totals")
    if isinstance(totals, dict):
        for key in ("batches_verified", "batches_processed", "total_batches_verified"):
            if isinstance(totals.get(key), int):
                return int(totals[key])
    for key in ("batches_verified", "batches_processed", "total_batches_verified"):
        if isinstance(csum.get(key), int):
            return int(csum[key])
    return -1


def merge_drained_summary(args: argparse.Namespace, run_id: str) -> Dict[str, Any]:
    """Finalize burnin_summary.json after offline/async certifier drain with strict fail-closed checks."""
    out_path = Path(args.summary_out)
    existing, _ = _load_strict_json_if_exists(out_path)
    specs = build_hunt_specs(args, run_id)
    selected_names = set(s.strip() for s in str(args.hunts).split(",") if s.strip())
    active_specs = [sp for sp in specs if sp["hunt_name"] in selected_names]

    logs_dir = R2_OUT_ROOT.joinpath("logs", run_id)
    gov_telemetry = R2_OUT_ROOT.joinpath(f"telemetry_{run_id}.jsonl")
    gov_summary_path = logs_dir.joinpath("governor_summary.json")

    agg_errors: List[str] = []
    harv_receipts: Dict[str, Any] = {}
    cert_summaries: Dict[str, Any] = {}

    total_batches = 0
    total_batches_certified = 0
    total_evals = 0
    total_hits = 0
    total_records = 0
    peak_combined_vram_bytes = 0
    max_sync_wall_ns = 0

    for sp in active_specs:
        hname = str(sp["hunt_name"])
        rec, errs = _load_strict_json_if_exists(Path(sp["receipt_out"]))
        if rec is None:
            agg_errors.extend([f"receipt:{hname}:{e}" for e in errs])
            harv_receipts[hname] = {"verdict": "MISSING"}
            exp_batches = 0
        else:
            harv_receipts[hname] = rec
            if rec.get("verdict") != "PASS":
                agg_errors.append(f"receipt_verdict:{hname}:{rec.get('verdict')}")
            exp_batches = int(rec.get("batches_completed", 0))
            total_batches += exp_batches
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
            got_batches = _extract_cert_batches_verified(csum)
            if got_batches >= 0:
                total_batches_certified += got_batches
            if exp_batches > 0 and got_batches != exp_batches:
                agg_errors.append(
                    f"certifier_batches_mismatch:{hname}:verified={got_batches}!=harvester={exp_batches}"
                )

    gov_sum, gov_errs = _load_strict_json_if_exists(gov_summary_path)
    if gov_sum is None:
        agg_errors.extend([f"governor_summary:{e}" for e in gov_errs])
        gov_sum = {"verdict": "MISSING"}

    tel_stats = summarize_telemetry_jsonl(gov_telemetry)
    if not tel_stats.get("ok"):
        agg_errors.append(f"telemetry_audit_failed:{gov_telemetry}")
    elif isinstance(gov_sum, dict) and gov_sum.get("verdict") == "PASS":
        # Enrich governor_summary with clean outlier-filtered raw compute stats & percentiles
        gov_sum = dict(gov_sum)
        gov_sum["pdh_outlier_samples"] = int(tel_stats["pdh_outlier_samples"])
        gov_sum["pdh_outlier_sample_indices"] = list(tel_stats["pdh_outlier_sample_indices"])
        gov_sum["pdh_outlier_max_raw_bps"] = int(tel_stats["pdh_outlier_max_raw_bps"])
        gov_sum["mean_raw_compute_sum_clean_bps"] = int(tel_stats["raw_compute_sum_clean_bps"]["mean"])
        gov_sum["p50_raw_compute_sum_clean_bps"] = int(tel_stats["raw_compute_sum_clean_bps"]["p50"])
        gov_sum["p90_raw_compute_sum_clean_bps"] = int(tel_stats["raw_compute_sum_clean_bps"]["p90"])
        gov_sum["p10_governed_duty_bps"] = int(tel_stats["governed_duty_bps"]["p10"])
        gov_sum["p50_governed_duty_bps"] = int(tel_stats["governed_duty_bps"]["p50"])
        gov_sum["p90_governed_duty_bps"] = int(tel_stats["governed_duty_bps"]["p90"])
        gov_sum["p50_effective_compute_bps"] = int(tel_stats["effective_compute_bps"]["p50"])
        gov_sum["p90_effective_compute_bps"] = int(tel_stats["effective_compute_bps"]["p90"])

    pending_after = _count_pending_r2q(active_specs)
    if pending_after > 0:
        agg_errors.append(f"pending_r2q_after_drain:{pending_after}")

    preflight_obj = existing.get("preflight", {}) if isinstance(existing, dict) else {}
    orch_wall_ns = int(existing.get("total_orchestrator_wall_ns", 0)) if isinstance(existing, dict) else 0
    dur_target = int(existing.get("duration_target_sec", args.duration_sec)) if isinstance(existing, dict) else int(args.duration_sec)

    summary: Dict[str, Any] = {
        "schema": "r2_burnin_summary_v1",
        "verdict": "PASS" if len(agg_errors) == 0 else "FAIL",
        "run_id": run_id,
        "completed_utc": utc_now(),
        "drain_finalized": True,
        "scope_disclaimer": (
            "No route to proving P!=NP or RH is claimed; finite-width Weil positivity, "
            "finite-n circuit lower bounds, and GPU search metrics say nothing beyond "
            "what is formally machine-checked by dual C99==Rust verifiers."
        ),
        "duration_target_sec": int(dur_target),
        "total_orchestrator_wall_ns": int(orch_wall_ns),
        "arena_mb_per_stream": int(args.arena_mb),
        "streams_per_slot": int(args.streams),
        "preflight": preflight_obj,
        "aggregate_totals": {
            "total_batches": int(total_batches),
            "total_batches_certified": int(total_batches_certified),
            "total_evals": int(total_evals),
            "total_hits": int(total_hits),
            "total_records_emitted": int(total_records),
            "peak_combined_vram_bytes": int(peak_combined_vram_bytes),
            "max_kernel_wall_ns": int(max_sync_wall_ns),
            "pending_r2q_after_drain": int(pending_after),
        },
        "governor_summary": gov_sum,
        "telemetry_percentiles": tel_stats,
        "harvester_receipts": harv_receipts,
        "certifier_summaries": cert_summaries,
        "errors": agg_errors,
    }

    raw_json = json.dumps(summary, indent=2) + "\n"
    if len(raw_json.encode("utf-8")) >= 1_000_000:
        raise RuntimeError(f"Merged burnin_summary.json exceeds 1 MB repo cap: {len(raw_json)} B")
    _, jviols = verify_v3.strict_json_loads(raw_json, out_path.name)
    if jviols:
        raise RuntimeError(f"Merged burnin_summary.json violated zero-float rules: {jviols}")
    _atomic_write_text(out_path, raw_json)
    return summary


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Round-2 30-Minute 90%-Duty-Cycle Burn-In Orchestrator")
    parser.add_argument("--run-id", type=str, default="")
    parser.add_argument("--duration-sec", type=int, default=1800, help="Burn-in duration in seconds (default 1800)")
    parser.add_argument("--smoke-sec", type=int, default=0, help="Short smoke-test override (e.g. 15)")
    parser.add_argument("--hunts", type=str, default="hunt_a,hunt_b,hunt_c", help="Comma-separated hunt subset")
    parser.add_argument("--harvester-exe", type=Path, default=DEFAULT_HARVESTER_EXE)
    parser.add_argument("--control-dir", type=Path, default=DEFAULT_CONTROL_DIR)
    parser.add_argument("--summary-out", type=Path, default=DEFAULT_SUMMARY_OUT)
    parser.add_argument("--arena-mb", type=int, default=1792, help="VRAM arena MiB per stream (default 1792)")
    parser.add_argument("--streams", type=int, default=2, help="Async streams per slot (1 or 2)")
    parser.add_argument("--grid-blocks", type=int, default=0, help="Global override (0 = per-hunt safe defaults)")
    parser.add_argument("--grid-a", type=int, default=0, help="Hunt A grid blocks (default 2048)")
    parser.add_argument("--grid-b", type=int, default=0, help="Hunt B grid blocks (default 2048)")
    parser.add_argument("--grid-c", type=int, default=0, help="Hunt C grid blocks (default 4096)")
    parser.add_argument("--block-threads", type=int, default=256)
    parser.add_argument("--inner-iters", type=int, default=0, help="Global override (0 = per-hunt safe defaults)")
    parser.add_argument("--iters-a", type=int, default=0, help="Hunt A initial inner_iters (default 16)")
    parser.add_argument("--iters-b", type=int, default=0, help="Hunt B initial inner_iters (default 16)")
    parser.add_argument("--iters-c", type=int, default=0, help="Hunt C initial inner_iters (default 32)")
    parser.add_argument("--target-ms", type=int, default=350)
    parser.add_argument("--hard-stop-ms", type=int, default=1500)
    parser.add_argument("--max-out-records", type=int, default=4096)
    parser.add_argument("--target-low-bps", type=int, default=8500)
    parser.add_argument("--target-high-bps", type=int, default=9300)
    parser.add_argument("--desktop-3d-backoff-bps", type=int, default=2500)
    parser.add_argument("--cert-drain-timeout-sec", type=int, default=180)
    parser.add_argument("--skip-certifiers", action="store_true")
    parser.add_argument("--dry-run", action="store_true", help="Run pre-flight checks and print plan without GPU launch")
    parser.add_argument("--merge-drained-run", type=str, default="", help="Finalize burnin_summary.json after certifiers drain")
    args = parser.parse_args(argv)

    if args.merge_drained_run:
        result = merge_drained_summary(args, str(args.merge_drained_run))
        print(json.dumps(result, indent=2))
        return 0 if result.get("verdict") == "PASS" else 1

    result = run_orchestrator(args)
    print(json.dumps(result, indent=2))
    return 0 if result.get("verdict") in ("PASS", "NOT_READY") and (args.dry_run or result.get("verdict") == "PASS") else 1


if __name__ == "__main__":
    raise SystemExit(main())
