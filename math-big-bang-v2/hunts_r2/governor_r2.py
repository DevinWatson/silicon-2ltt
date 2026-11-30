"""Pure-integer Windows PDH GPU Utilization Monitor & Closed-Loop Duty Governor (Round 2).

Targets 85%-93% combined RX 7900 XTX GPU duty cycle (`target_low_bps=8500`,
`target_high_bps=9300`) across 3 concurrent native C++/HIP harvester slots while
protecting desktop display responsiveness (`desktop_3d_bps > 2500` backoff).

Hard Cert-Plane Laws:
  * Strictly ZERO floats anywhere (no `float()`, no `/`, no `pow`, no float literals,
    no `time.perf_counter()`, no float-string metrics in telemetry JSONL/JSON).
  * Parses Windows PDH decimal percentage strings (e.g. `"88.420000"`) purely via
    integer string arithmetic (`parse_decimal_to_bps`).
  * Separates harvester PIDs (passed explicitly via `--harvester-pids` AND read
    from `slot_<id>.status.json`), Windows System/compositor/IDE background UI
    (`pid_4`, `dwm.exe`, `csrss.exe`, `explorer.exe`, `antigravity.exe`) whose
    WDDM frame timestamps stretch under 90% Compute load, and genuine user
    interactive `desktop_3d_bps` applications.
  * Never touches Windows TDR thresholds, driver, power, or display settings.
"""

from __future__ import annotations

import argparse
import csv
import ctypes
import ctypes.wintypes as wt
import io
import json
import os
import re
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
R2_OUT_ROOT = Path(r"E:\math-big-bang-v2\hunts_r2")
DEFAULT_CONTROL_DIR = R2_OUT_ROOT.joinpath("control")

if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import verify_v3  # noqa: E402


_LUID_RE = re.compile(r"(luid_0x[0-9A-Fa-f]+_0x[0-9A-Fa-f]+)")
_PID_RE = re.compile(r"pid_(\d+)_")

_PROCESS_QUERY_LIMITED_INFORMATION = 0x1000
_ERROR_ACCESS_DENIED = 5
MAX_PER_ENGINE_RAW_BPS = 100_000  # 1000% cap per PID/engine instance to reject Windows PDH 64-bit counter-wrap glitches
ATOMIC_REPLACE_RETRIES = 40
ATOMIC_REPLACE_SLEEP_MS = 25

SYSTEM_3D_BASENAMES: Set[str] = {
    "system",
    "protected_system",
    "dwm.exe",
    "csrss.exe",
    "explorer.exe",
    "antigravity.exe",
    "searchhost.exe",
    "shellexperiencehost.exe",
    "startmenuexperiencehost.exe",
}

_PID_NAME_CACHE: Dict[int, str] = {0: "idle", 4: "system"}


def utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def sleep_ms(ms: int) -> None:
    if ms <= 0:
        return
    if os.name == "nt":
        ctypes.windll.kernel32.Sleep(ctypes.c_uint32(int(ms)))
    else:
        sec = (int(ms) + 999) // 1000
        if sec > 0:
            time.sleep(sec)


def get_process_basename(pid: int) -> str:
    """Resolve lowercase executable basename for a Windows PID without subprocesses."""
    p = int(pid)
    if p in _PID_NAME_CACHE:
        return _PID_NAME_CACHE[p]
    if p <= 0:
        return "unknown"
    if os.name != "nt":
        return "unknown"
    k32 = ctypes.WinDLL("kernel32", use_last_error=True)
    k32.OpenProcess.argtypes = [wt.DWORD, wt.BOOL, wt.DWORD]
    k32.OpenProcess.restype = wt.HANDLE
    k32.QueryFullProcessImageNameW.argtypes = [
        wt.HANDLE,
        wt.DWORD,
        wt.LPWSTR,
        ctypes.POINTER(wt.DWORD),
    ]
    k32.QueryFullProcessImageNameW.restype = wt.BOOL
    k32.CloseHandle.argtypes = [wt.HANDLE]
    k32.CloseHandle.restype = wt.BOOL

    h = k32.OpenProcess(_PROCESS_QUERY_LIMITED_INFORMATION, False, wt.DWORD(p))
    if not h:
        err = ctypes.get_last_error()
        name = "protected_system" if err == _ERROR_ACCESS_DENIED else "unknown"
        if len(_PID_NAME_CACHE) > 2048:
            _PID_NAME_CACHE.clear()
            _PID_NAME_CACHE[0] = "idle"
            _PID_NAME_CACHE[4] = "system"
        _PID_NAME_CACHE[p] = name
        return name
    try:
        buf_len = wt.DWORD(512)
        buf = ctypes.create_unicode_buffer(512)
        ok = k32.QueryFullProcessImageNameW(h, 0, buf, ctypes.byref(buf_len))
        if ok and buf.value:
            name = Path(buf.value).name.lower()
        else:
            name = "unknown"
    finally:
        k32.CloseHandle(h)

    if len(_PID_NAME_CACHE) > 2048:
        _PID_NAME_CACHE.clear()
        _PID_NAME_CACHE[0] = "idle"
        _PID_NAME_CACHE[4] = "system"
    _PID_NAME_CACHE[p] = name
    return name


def parse_decimal_to_raw_bps(raw: str) -> int:
    """Parse a non-negative decimal percentage string into unclamped basis points (100% = 10000).

    100% pure integer string parsing: ZERO float() calls!
    """
    s = raw.strip().strip('"').strip()
    if not s or s.startswith("-"):
        return 0
    if s.startswith("+"):
        s = s[1:].strip()
    if not s:
        return 0

    if "." in s:
        parts = s.split(".", 1)
        whole_s = parts[0].strip()
        frac_s = parts[1].strip()
    else:
        whole_s = s
        frac_s = ""

    if whole_s and not whole_s.isdigit():
        return 0
    if frac_s and not frac_s.isdigit():
        return 0
    if not whole_s and not frac_s:
        return 0

    whole = int(whole_s) if whole_s else 0
    padded_frac = frac_s + "000"
    frac2 = int(padded_frac[:2])
    if padded_frac[2] >= "5":
        frac2 += 1
    bps = (whole * 100) + frac2
    if bps < 0:
        return 0
    return bps


def parse_decimal_to_bps(raw: str) -> int:
    """Parse a decimal percentage string (e.g. '88.420000') into clamped basis points [0..10000].

    100% pure integer string parsing: ZERO float() calls!
    """
    bps = parse_decimal_to_raw_bps(raw)
    if bps > 10000:
        return 10000
    return bps


def parse_decimal_to_int(raw: str) -> int:
    """Parse a non-negative decimal string (e.g. '4494757888.000000') to truncated int."""
    s = raw.strip().strip('"').strip()
    if not s or s.startswith("-"):
        return 0
    if s.startswith("+"):
        s = s[1:].strip()
    whole_s = s.split(".", 1)[0].strip()
    if not whole_s or not whole_s.isdigit():
        return 0
    return int(whole_s)


def parse_pid_list(raw: str) -> Set[int]:
    out: Set[int] = set()
    for tok in raw.split(","):
        s = tok.strip()
        if s.isdigit():
            val = int(s)
            if val > 0:
                out.add(val)
    return out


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
        return {"min": 0, "p10": 0, "p50": 0, "p90": 0, "max": 0, "mean": 0}
    s = sorted(int(v) for v in values)
    n = len(s)
    return {
        "min": s[0],
        "p10": s[(n * 10) // 100],
        "p50": s[n // 2],
        "p90": s[(n * 90) // 100],
        "max": s[-1],
        "mean": sum(s) // n,
    }


def read_slot_statuses(control_dir: Path, num_slots: int = 3) -> Dict[int, Dict[str, Any]]:
    """Read live slot_<id>.status.json files written by r2_harvester.exe instances."""
    out: Dict[int, Dict[str, Any]] = {}
    for sid in range(num_slots):
        p = control_dir.joinpath(f"slot_{sid}.status.json")
        if not p.is_file():
            continue
        try:
            raw = p.read_text(encoding="utf-8")
            parsed, viols = verify_v3.strict_json_loads(raw, p.name)
            if not viols and isinstance(parsed, dict):
                out[sid] = parsed
        except OSError:
            continue
    return out


def write_pace_files(
    control_dir: Path,
    num_slots: int,
    sleep_us: int,
    target_ms: int,
    stop_flag: int,
) -> None:
    """Atomically publish slot_<id>.pace files consumed by native r2_harvester.exe."""
    body = f"sleep_us={int(sleep_us)} target_ms={int(target_ms)} stop={int(stop_flag)}\n"
    for sid in range(num_slots):
        p = control_dir.joinpath(f"slot_{sid}.pace")
        _atomic_write_text(p, body)


def probe_gpu_pdh(
    harvester_pids: Optional[Set[int]] = None,
    preferred_luid: Optional[str] = None,
) -> Dict[str, Any]:
    """Query Windows PDH GPU Engine (Compute + 3D) and Adapter Memory via typeperf -sc 1.

    Uses pure integer string parsing with ZERO floats, separating harvester PIDs,
    Windows System/compositor/IDE background UI (`system_3d_bps`), and interactive
    user 3D apps (`desktop_3d_bps`).
    """
    t0 = time.perf_counter_ns()
    known_pids: Set[int] = set(harvester_pids) if harvester_pids else set()

    cmd = [
        "typeperf",
        r"\GPU Engine(*engtype_Compute*)\Utilization Percentage",
        r"\GPU Engine(*engtype_3D*)\Utilization Percentage",
        r"\GPU Adapter Memory(*)\Dedicated Usage",
        "-sc",
        "1",
    ]
    res = subprocess.run(
        cmd,
        capture_output=True,
        text=True,
        timeout=15,
        check=False,
    )
    elapsed_ns = time.perf_counter_ns() - t0

    if res.returncode != 0:
        return {
            "ok": False,
            "error": f"typeperf rc={res.returncode}: {res.stderr.strip()[:200]}",
            "probe_wall_ns": int(elapsed_ns),
            "primary_luid": preferred_luid or "unknown",
            "raw_compute_sum_bps": 0,
            "harvester_compute_bps": 0,
            "compute_bps": 0,
            "harvester_3d_bps": 0,
            "system_3d_bps": 0,
            "desktop_3d_bps": 0,
            "total_3d_bps": 0,
            "effective_compute_bps": 0,
            "combined_gpu_bps": 0,
            "top_3d_pid": 0,
            "top_3d_proc": "none",
            "top_3d_bps": 0,
            "dedicated_vram_bytes": 0,
            "active_compute_pids": 0,
            "pdh_outlier_columns": 0,
            "pdh_outlier_max_raw_bps": 0,
            "counter_columns": 0,
        }

    csv_lines: List[str] = [ln for ln in res.stdout.splitlines() if ln.strip().startswith('"')]
    if len(csv_lines) < 2:
        return {
            "ok": False,
            "error": f"typeperf produced {len(csv_lines)} CSV rows (expected >= 2)",
            "probe_wall_ns": int(elapsed_ns),
            "primary_luid": preferred_luid or "unknown",
            "raw_compute_sum_bps": 0,
            "harvester_compute_bps": 0,
            "compute_bps": 0,
            "harvester_3d_bps": 0,
            "system_3d_bps": 0,
            "desktop_3d_bps": 0,
            "total_3d_bps": 0,
            "effective_compute_bps": 0,
            "combined_gpu_bps": 0,
            "top_3d_pid": 0,
            "top_3d_proc": "none",
            "top_3d_bps": 0,
            "dedicated_vram_bytes": 0,
            "active_compute_pids": 0,
            "pdh_outlier_columns": 0,
            "pdh_outlier_max_raw_bps": 0,
            "counter_columns": 0,
        }

    reader = csv.reader(io.StringIO("\n".join(csv_lines[:2])))
    rows = list(reader)
    if len(rows) < 2:
        return {
            "ok": False,
            "error": "CSV parse returned fewer than 2 rows",
            "probe_wall_ns": int(elapsed_ns),
            "primary_luid": preferred_luid or "unknown",
            "raw_compute_sum_bps": 0,
            "harvester_compute_bps": 0,
            "compute_bps": 0,
            "harvester_3d_bps": 0,
            "system_3d_bps": 0,
            "desktop_3d_bps": 0,
            "total_3d_bps": 0,
            "effective_compute_bps": 0,
            "combined_gpu_bps": 0,
            "top_3d_pid": 0,
            "top_3d_proc": "none",
            "top_3d_bps": 0,
            "dedicated_vram_bytes": 0,
            "active_compute_pids": 0,
            "pdh_outlier_columns": 0,
            "pdh_outlier_max_raw_bps": 0,
            "counter_columns": 0,
        }

    headers = rows[0]
    values = rows[1]
    ncols = min(len(headers), len(values))

    luid_has_compute: Set[str] = set()
    luid_raw_compute_bps: Dict[str, int] = {}
    luid_harvester_compute_bps: Dict[str, int] = {}
    luid_harvester_3d_bps: Dict[str, int] = {}
    luid_system_3d_bps: Dict[str, int] = {}
    luid_desktop_3d_bps: Dict[str, int] = {}
    luid_top_3d: Dict[str, Tuple[int, int, str]] = {}
    luid_vram_bytes: Dict[str, int] = {}
    luid_active_compute_pids: Dict[str, Set[int]] = {}
    luid_outlier_cols: Dict[str, int] = {}
    luid_outlier_max: Dict[str, int] = {}

    for idx in range(1, ncols):
        col = headers[idx]
        val_s = values[idx]
        m_luid = _LUID_RE.search(col)
        if not m_luid:
            continue
        luid = m_luid.group(1)

        if "GPU Adapter Memory" in col and "Dedicated Usage" in col:
            vbytes = parse_decimal_to_int(val_s)
            prev = luid_vram_bytes.get(luid, 0)
            if vbytes > prev:
                luid_vram_bytes[luid] = vbytes
            continue

        if "GPU Engine" not in col:
            continue

        raw_bps = parse_decimal_to_raw_bps(val_s)
        m_pid = _PID_RE.search(col)
        pid_val = int(m_pid.group(1)) if m_pid else -1

        if "engtype_Compute" in col:
            luid_has_compute.add(luid)
            sanitized_bps = raw_bps
            if raw_bps > MAX_PER_ENGINE_RAW_BPS:
                luid_outlier_cols[luid] = luid_outlier_cols.get(luid, 0) + 1
                if raw_bps > luid_outlier_max.get(luid, 0):
                    luid_outlier_max[luid] = raw_bps
                sanitized_bps = MAX_PER_ENGINE_RAW_BPS
            luid_raw_compute_bps[luid] = luid_raw_compute_bps.get(luid, 0) + sanitized_bps
            if pid_val in known_pids:
                luid_harvester_compute_bps[luid] = luid_harvester_compute_bps.get(luid, 0) + sanitized_bps
            if sanitized_bps > 0 and pid_val > 0:
                luid_active_compute_pids.setdefault(luid, set()).add(pid_val)
        elif "engtype_3D" in col:
            if raw_bps <= 0:
                continue
            if raw_bps > MAX_PER_ENGINE_RAW_BPS:
                luid_outlier_cols[luid] = luid_outlier_cols.get(luid, 0) + 1
                if raw_bps > luid_outlier_max.get(luid, 0):
                    luid_outlier_max[luid] = raw_bps
            clamped_3d = min(10000, raw_bps)
            if pid_val in known_pids:
                luid_harvester_3d_bps[luid] = luid_harvester_3d_bps.get(luid, 0) + clamped_3d
                proc_nm = "r2_harvester.exe"
            else:
                proc_nm = get_process_basename(pid_val)
                if pid_val == 4 or proc_nm in SYSTEM_3D_BASENAMES:
                    luid_system_3d_bps[luid] = luid_system_3d_bps.get(luid, 0) + clamped_3d
                else:
                    luid_desktop_3d_bps[luid] = luid_desktop_3d_bps.get(luid, 0) + clamped_3d
            prev_top = luid_top_3d.get(luid, (0, 0, "none"))
            if clamped_3d > prev_top[0]:
                luid_top_3d[luid] = (clamped_3d, max(0, pid_val), proc_nm)

    primary = preferred_luid
    if not primary or (primary not in luid_has_compute and primary not in luid_vram_bytes):
        if luid_has_compute:
            primary = max(
                sorted(luid_has_compute),
                key=lambda k: (luid_vram_bytes.get(k, 0), luid_raw_compute_bps.get(k, 0)),
            )
        elif luid_vram_bytes:
            primary = max(sorted(luid_vram_bytes.keys()), key=lambda k: luid_vram_bytes.get(k, 0))
        else:
            primary = "unknown"

    raw_c = luid_raw_compute_bps.get(primary, 0)
    harv_c = luid_harvester_compute_bps.get(primary, 0)
    c_bps = min(10000, raw_c)
    h3d_bps = min(10000, luid_harvester_3d_bps.get(primary, 0))
    s3d_bps = min(10000, luid_system_3d_bps.get(primary, 0))
    d3d_bps = min(10000, luid_desktop_3d_bps.get(primary, 0))
    t3d_bps = min(10000, h3d_bps + s3d_bps + d3d_bps)
    eff_c_bps = min(10000, c_bps + h3d_bps)
    comb_bps = min(10000, c_bps + t3d_bps)
    top3_bps, top3_pid, top3_proc = luid_top_3d.get(primary, (0, 0, "none"))

    return {
        "ok": True,
        "error": "",
        "probe_wall_ns": int(elapsed_ns),
        "primary_luid": primary,
        "raw_compute_sum_bps": int(raw_c),
        "harvester_compute_bps": int(harv_c),
        "compute_bps": int(c_bps),
        "harvester_3d_bps": int(h3d_bps),
        "system_3d_bps": int(s3d_bps),
        "desktop_3d_bps": int(d3d_bps),
        "total_3d_bps": int(t3d_bps),
        "effective_compute_bps": int(eff_c_bps),
        "combined_gpu_bps": int(comb_bps),
        "top_3d_pid": int(top3_pid),
        "top_3d_proc": str(top3_proc),
        "top_3d_bps": int(top3_bps),
        "dedicated_vram_bytes": int(luid_vram_bytes.get(primary, 0)),
        "active_compute_pids": int(len(luid_active_compute_pids.get(primary, set()))),
        "pdh_outlier_columns": int(luid_outlier_cols.get(primary, 0)),
        "pdh_outlier_max_raw_bps": int(luid_outlier_max.get(primary, 0)),
        "counter_columns": int(ncols - 1),
    }


def compute_governor_step(
    avg_duty_bps: int,
    desktop_3d_bps: int,
    max_slot_wall_ns: int,
    cur_sleep_us: int,
    cur_target_ms: int,
    target_low_bps: int = 8500,
    target_high_bps: int = 9300,
    desktop_3d_backoff_bps: int = 2500,
    system_3d_bps: int = 0,
) -> Tuple[int, int, str]:
    """Pure-integer closed-loop duty-cycle control law returning (sleep_us, target_ms, action)."""
    sleep_us = int(cur_sleep_us)
    target_ms = int(cur_target_ms)

    # 1. Interactive user 3D responsiveness guard (> 25% non-harvester, non-system 3D load)
    if desktop_3d_bps > desktop_3d_backoff_bps:
        sleep_us = min(500_000, max(50_000, sleep_us + 50_000))
        target_ms = max(250, target_ms - 50)
        return sleep_us, target_ms, "backoff_desktop_3d"

    # 2. Extreme compositor wedge guard (> 95% system/DWM 3D saturation -> gentle breather)
    if system_3d_bps > 9500:
        sleep_us = min(100_000, sleep_us + 25_000)
        target_ms = max(250, target_ms - 25)
        return sleep_us, target_ms, "breather_system_3d"

    # 3. Sync latency headroom guard (keep every dispatch safely << 1500 ms hard stop)
    if max_slot_wall_ns > 850_000_000:
        target_ms = max(250, target_ms - 50)
        return sleep_us, target_ms, "trim_sync_headroom"

    # 4. Above high duty target (> 93%): gently pace dispatches
    if avg_duty_bps > target_high_bps:
        excess = avg_duty_bps - target_high_bps
        step_us = max(5_000, excess * 20)
        sleep_us = min(300_000, sleep_us + step_us)
        if sleep_us >= 100_000:
            target_ms = max(250, target_ms - 25)
        return sleep_us, target_ms, "throttle_high_duty"

    # 5. Below low duty target (< 85%) and desktop is quiet: release sleep / widen dispatch
    if avg_duty_bps < target_low_bps and desktop_3d_bps <= 2000:
        if sleep_us > 0:
            dec = max(10_000, sleep_us // 2)
            sleep_us = max(0, sleep_us - dec)
        elif target_ms < 500:
            target_ms = min(500, target_ms + 25)
        return sleep_us, target_ms, "boost_low_duty"

    return sleep_us, target_ms, "hold_in_band"


def run_probe_once() -> Dict[str, Any]:
    """Self-test parse_decimal_to_bps, control law, and execute one live Windows PDH probe."""
    parser_cases: List[Tuple[str, int]] = [
        ("0.000000", 0),
        ("0.005005", 1),
        ("2.240846", 224),
        ("88.42", 8842),
        ("88.425", 8843),
        ("93.000000", 9300),
        ("100.000000", 10000),
        ("105.50", 10000),
        ("-1.00", 0),
        ("", 0),
        (" ", 0),
    ]
    for raw, exp in parser_cases:
        got = parse_decimal_to_bps(raw)
        if got != exp:
            raise AssertionError(f"parse_decimal_to_bps({raw!r})={got} != {exp}")

    assert parse_decimal_to_raw_bps("200.184474") == 20018
    assert parse_decimal_to_int("4494757888.000000") == 4494757888
    assert parse_pid_list("100, 200,300") == {100, 200, 300}
    assert get_process_basename(4) == "system"

    # Control-law sanity checks
    s1, t1, a1 = compute_governor_step(9000, 3000, 350_000_000, 0, 350)
    assert a1 == "backoff_desktop_3d" and s1 >= 50_000 and t1 == 300
    s2, t2, a2 = compute_governor_step(9600, 200, 350_000_000, 0, 350)
    assert a2 == "throttle_high_duty" and s2 > 0
    s3, t3, a3 = compute_governor_step(7200, 200, 350_000_000, 40_000, 350)
    assert a3 == "boost_low_duty" and s3 < 40_000
    s4, t4, a4 = compute_governor_step(8900, 200, 350_000_000, 0, 350, system_3d_bps=6200)
    assert a4 == "hold_in_band" and s4 == 0 and t4 == 350
    s5, t5, a5 = compute_governor_step(8900, 200, 350_000_000, 0, 350, system_3d_bps=9800)
    assert a5 == "breather_system_3d" and s5 == 25_000

    sample = probe_gpu_pdh()
    result: Dict[str, Any] = {
        "schema": "r2_governor_probe_v1",
        "verdict": "PASS" if sample.get("ok") else "FAIL",
        "timestamp_utc": utc_now(),
        "parser_unit_cases_passed": len(parser_cases),
        "control_law_unit_cases_passed": 5,
        "pdh_sample": sample,
    }
    raw_json = json.dumps(result, indent=2)
    _, jviols = verify_v3.strict_json_loads(raw_json, "governor_probe")
    if jviols:
        raise RuntimeError(f"Governor probe JSON violated zero-float check: {jviols}")
    return result


def run_governor_loop(args: argparse.Namespace) -> Dict[str, Any]:
    control_dir = Path(args.control_dir)
    control_dir.mkdir(parents=True, exist_ok=True)
    telemetry_path = Path(args.telemetry_out)
    telemetry_path.parent.mkdir(parents=True, exist_ok=True)
    stop_file = Path(args.stop_file) if args.stop_file else None
    pinned_pids: Set[int] = parse_pid_list(str(args.harvester_pids))

    t_start_ns = time.perf_counter_ns()
    deadline_ns = (
        t_start_ns + (int(args.duration_sec) * 1_000_000_000)
        if int(args.duration_sec) > 0
        else 0
    )
    interval_ns = max(500, int(args.interval_ms)) * 1_000_000

    cur_sleep_us = 0
    cur_target_ms = int(args.initial_target_ms)
    preferred_luid: Optional[str] = None
    recent_duty_window: List[int] = []

    write_pace_files(control_dir, int(args.slots), cur_sleep_us, cur_target_ms, 0)

    samples_total = 0
    samples_ok = 0
    sum_raw_compute_bps = 0
    sum_compute_bps = 0
    sum_effective_bps = 0
    sum_governed_duty_bps = 0
    sum_desktop_3d_bps = 0
    sum_system_3d_bps = 0
    sum_combined_bps = 0
    min_effective_bps = 10000
    max_effective_bps = 0
    min_governed_bps = 10000
    max_governed_bps = 0
    in_band_samples = 0
    backoff_events = 0
    peak_vram_bytes = 0
    max_slot_wall_seen_ns = 0
    pdh_outlier_samples = 0
    pdh_outlier_columns_total = 0
    gov_duty_series: List[int] = []
    eff_comp_series: List[int] = []
    raw_comp_series: List[int] = []

    with telemetry_path.open("a", encoding="utf-8") as tf:
        while True:
            loop_t0 = time.perf_counter_ns()
            if stop_file is not None and stop_file.exists():
                break
            if deadline_ns > 0 and loop_t0 >= deadline_ns:
                break

            statuses = read_slot_statuses(control_dir, int(args.slots))
            harvester_pids: Set[int] = set(pinned_pids)
            active_slots = 0
            max_slot_wall_ns = 0
            sum_slot_duty_bps = 0
            sum_slot_recent_bps = 0
            recent_duty_slots = 0
            total_evals = 0
            total_batches = 0
            total_records = 0

            for st in statuses.values():
                pid_v = st.get("pid")
                if isinstance(pid_v, int) and pid_v > 0:
                    harvester_pids.add(pid_v)
                st_state = str(st.get("state", ""))
                if st_state in ("running", "initializing"):
                    active_slots += 1
                    sd = int(st.get("self_duty_bps", 0))
                    rd = int(st.get("recent_duty_bps", sd))
                    bc = int(st.get("batches_completed", 0))
                    sum_slot_duty_bps += sd
                    if rd > 0 and bc >= 3:
                        sum_slot_recent_bps += rd
                        recent_duty_slots += 1
                lw = int(st.get("last_kernel_wall_ns", 0))
                if lw > max_slot_wall_ns:
                    max_slot_wall_ns = lw
                if lw > max_slot_wall_seen_ns:
                    max_slot_wall_seen_ns = lw
                total_evals += int(st.get("evals_completed", 0))
                total_batches += int(st.get("batches_completed", 0))
                total_records += int(st.get("records_emitted", 0))

            pdh = probe_gpu_pdh(harvester_pids=harvester_pids, preferred_luid=preferred_luid)
            if pdh.get("ok") and pdh.get("primary_luid") != "unknown":
                preferred_luid = str(pdh["primary_luid"])

            samples_total += 1
            raw_c_bps = int(pdh.get("raw_compute_sum_bps", 0))
            comp_bps = int(pdh.get("compute_bps", 0))
            eff_bps = int(pdh.get("effective_compute_bps", 0))
            d3d_bps = int(pdh.get("desktop_3d_bps", 0))
            s3d_bps = int(pdh.get("system_3d_bps", 0))
            comb_bps = int(pdh.get("combined_gpu_bps", 0))
            vram_b = int(pdh.get("dedicated_vram_bytes", 0))

            mean_slot_duty_bps = (sum_slot_duty_bps // active_slots) if active_slots > 0 else 0
            mean_slot_recent_bps = (
                (sum_slot_recent_bps // recent_duty_slots) if recent_duty_slots > 0 else mean_slot_duty_bps
            )

            # True governed duty cycle (0..10000 bps):
            # When multi-stream PDH saturates at 10000 bps (raw_compute_sum_bps > 10000
            # across 6 streams), bound by live slot QPC busy-interval duty so 6-stream
            # PDH double-counting never over-throttles an 85%-93% GPU, while still
            # requiring live PDH confirmation (if PDH sees 0 compute, governed = 0).
            if recent_duty_slots > 0 and mean_slot_recent_bps > 0:
                governed_bps = min(eff_bps, mean_slot_recent_bps)
            else:
                governed_bps = eff_bps

            if pdh.get("ok"):
                samples_ok += 1
                sum_raw_compute_bps += raw_c_bps
                sum_compute_bps += comp_bps
                sum_effective_bps += eff_bps
                sum_governed_duty_bps += governed_bps
                sum_desktop_3d_bps += d3d_bps
                sum_system_3d_bps += s3d_bps
                sum_combined_bps += comb_bps
                gov_duty_series.append(governed_bps)
                eff_comp_series.append(eff_bps)
                raw_comp_series.append(raw_c_bps)
                out_cols = int(pdh.get("pdh_outlier_columns", 0))
                if out_cols > 0:
                    pdh_outlier_samples += 1
                    pdh_outlier_columns_total += out_cols
                if eff_bps < min_effective_bps:
                    min_effective_bps = eff_bps
                if eff_bps > max_effective_bps:
                    max_effective_bps = eff_bps
                if governed_bps < min_governed_bps:
                    min_governed_bps = governed_bps
                if governed_bps > max_governed_bps:
                    max_governed_bps = governed_bps
                if vram_b > peak_vram_bytes:
                    peak_vram_bytes = vram_b
                if int(args.target_low_bps) <= governed_bps <= int(args.target_high_bps):
                    in_band_samples += 1

                recent_duty_window.append(governed_bps)
                if len(recent_duty_window) > 3:
                    recent_duty_window.pop(0)
                avg_d = sum(recent_duty_window) // len(recent_duty_window)
            else:
                avg_d = governed_bps

            new_sleep, new_target, action = compute_governor_step(
                avg_duty_bps=avg_d,
                desktop_3d_bps=d3d_bps,
                max_slot_wall_ns=max_slot_wall_ns,
                cur_sleep_us=cur_sleep_us,
                cur_target_ms=cur_target_ms,
                target_low_bps=int(args.target_low_bps),
                target_high_bps=int(args.target_high_bps),
                desktop_3d_backoff_bps=int(args.desktop_3d_backoff_bps),
                system_3d_bps=s3d_bps,
            )
            if action == "backoff_desktop_3d":
                backoff_events += 1

            if new_sleep != cur_sleep_us or new_target != cur_target_ms:
                cur_sleep_us = new_sleep
                cur_target_ms = new_target
                write_pace_files(control_dir, int(args.slots), cur_sleep_us, cur_target_ms, 0)

            rec: Dict[str, Any] = {
                "schema": "r2_telemetry_sample_v1",
                "sample_idx": int(samples_total),
                "timestamp_utc": utc_now(),
                "elapsed_ns": int(time.perf_counter_ns() - t_start_ns),
                "pdh_ok": bool(pdh.get("ok")),
                "primary_luid": str(pdh.get("primary_luid", "unknown")),
                "raw_compute_sum_bps": int(raw_c_bps),
                "harvester_compute_bps": int(pdh.get("harvester_compute_bps", 0)),
                "compute_bps": int(comp_bps),
                "harvester_3d_bps": int(pdh.get("harvester_3d_bps", 0)),
                "system_3d_bps": int(s3d_bps),
                "desktop_3d_bps": int(d3d_bps),
                "total_3d_bps": int(pdh.get("total_3d_bps", 0)),
                "top_3d_pid": int(pdh.get("top_3d_pid", 0)),
                "top_3d_proc": str(pdh.get("top_3d_proc", "none")),
                "top_3d_bps": int(pdh.get("top_3d_bps", 0)),
                "effective_compute_bps": int(eff_bps),
                "governed_duty_bps": int(governed_bps),
                "avg3_duty_bps": int(avg_d),
                "combined_gpu_bps": int(comb_bps),
                "dedicated_vram_bytes": int(vram_b),
                "active_compute_pids": int(pdh.get("active_compute_pids", 0)),
                "known_harvester_pids": len(harvester_pids),
                "active_slots": int(active_slots),
                "mean_slot_self_duty_bps": int(mean_slot_duty_bps),
                "mean_slot_recent_duty_bps": int(mean_slot_recent_bps),
                "max_slot_wall_ns": int(max_slot_wall_ns),
                "agg_batches": int(total_batches),
                "agg_evals": int(total_evals),
                "agg_records": int(total_records),
                "cmd_sleep_us": int(cur_sleep_us),
                "cmd_target_ms": int(cur_target_ms),
                "action": action,
                "pdh_outlier_columns": int(pdh.get("pdh_outlier_columns", 0)),
                "pdh_outlier_max_raw_bps": int(pdh.get("pdh_outlier_max_raw_bps", 0)),
                "probe_wall_ns": int(pdh.get("probe_wall_ns", 0)),
            }
            tf.write(json.dumps(rec) + "\n")
            tf.flush()

            spent_ns = time.perf_counter_ns() - loop_t0
            rem_ns = interval_ns - spent_ns
            if rem_ns > 0:
                rem_ms = rem_ns // 1_000_000
                while rem_ms > 0:
                    if stop_file is not None and stop_file.exists():
                        break
                    chunk_ms = 200 if rem_ms > 200 else rem_ms
                    sleep_ms(chunk_ms)
                    rem_ms -= chunk_ms

    if args.propagate_stop:
        write_pace_files(control_dir, int(args.slots), cur_sleep_us, cur_target_ms, 1)

    total_wall_ns = time.perf_counter_ns() - t_start_ns
    gov_pcts = _int_percentiles(gov_duty_series)
    eff_pcts = _int_percentiles(eff_comp_series)
    raw_pcts = _int_percentiles(raw_comp_series)
    summary: Dict[str, Any] = {
        "schema": "r2_governor_summary_v1",
        "verdict": "PASS" if samples_ok > 0 or samples_total == 0 else "FAIL",
        "run_id": str(args.run_id),
        "completed_utc": utc_now(),
        "telemetry_path": str(telemetry_path),
        "primary_luid": preferred_luid or "unknown",
        "target_low_bps": int(args.target_low_bps),
        "target_high_bps": int(args.target_high_bps),
        "desktop_3d_backoff_bps": int(args.desktop_3d_backoff_bps),
        "max_per_engine_raw_bps": int(MAX_PER_ENGINE_RAW_BPS),
        "pinned_harvester_pids": sorted(pinned_pids),
        "total_wall_ns": int(total_wall_ns),
        "samples_total": int(samples_total),
        "samples_ok": int(samples_ok),
        "pdh_outlier_samples": int(pdh_outlier_samples),
        "pdh_outlier_columns_total": int(pdh_outlier_columns_total),
        "mean_raw_compute_sum_bps": int(sum_raw_compute_bps // samples_ok) if samples_ok > 0 else 0,
        "p50_raw_compute_sum_bps": int(raw_pcts["p50"]),
        "p90_raw_compute_sum_bps": int(raw_pcts["p90"]),
        "mean_compute_bps": int(sum_compute_bps // samples_ok) if samples_ok > 0 else 0,
        "mean_effective_compute_bps": int(sum_effective_bps // samples_ok) if samples_ok > 0 else 0,
        "p50_effective_compute_bps": int(eff_pcts["p50"]),
        "p90_effective_compute_bps": int(eff_pcts["p90"]),
        "mean_governed_duty_bps": int(sum_governed_duty_bps // samples_ok) if samples_ok > 0 else 0,
        "p10_governed_duty_bps": int(gov_pcts["p10"]),
        "p50_governed_duty_bps": int(gov_pcts["p50"]),
        "p90_governed_duty_bps": int(gov_pcts["p90"]),
        "min_governed_duty_bps": int(min_governed_bps) if samples_ok > 0 else 0,
        "max_governed_duty_bps": int(max_governed_bps) if samples_ok > 0 else 0,
        "mean_desktop_3d_bps": int(sum_desktop_3d_bps // samples_ok) if samples_ok > 0 else 0,
        "mean_system_3d_bps": int(sum_system_3d_bps // samples_ok) if samples_ok > 0 else 0,
        "mean_combined_gpu_bps": int(sum_combined_bps // samples_ok) if samples_ok > 0 else 0,
        "min_effective_compute_bps": int(min_effective_bps) if samples_ok > 0 else 0,
        "max_effective_compute_bps": int(max_effective_bps) if samples_ok > 0 else 0,
        "in_band_samples": int(in_band_samples),
        "desktop_3d_backoff_events": int(backoff_events),
        "peak_dedicated_vram_bytes": int(peak_vram_bytes),
        "max_slot_wall_seen_ns": int(max_slot_wall_seen_ns),
        "final_sleep_us": int(cur_sleep_us),
        "final_target_ms": int(cur_target_ms),
    }

    if args.summary_out:
        sp = Path(args.summary_out)
        raw_s = json.dumps(summary, indent=2) + "\n"
        _, jv = verify_v3.strict_json_loads(raw_s, sp.name)
        if jv:
            raise RuntimeError(f"Governor summary JSON violated zero-float rules: {jv}")
        _atomic_write_text(sp, raw_s)
    return summary


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Round-2 pure-integer Windows PDH GPU duty governor")
    parser.add_argument("--probe-once", action="store_true", help="Run parser self-test + 1 PDH probe and exit")
    parser.add_argument("--run-id", type=str, default="manual")
    parser.add_argument("--control-dir", type=Path, default=DEFAULT_CONTROL_DIR)
    parser.add_argument("--telemetry-out", type=Path, default=None)
    parser.add_argument("--summary-out", type=Path, default=None)
    parser.add_argument("--stop-file", type=Path, default=None)
    parser.add_argument("--harvester-pids", type=str, default="", help="Comma-separated harvester PIDs")
    parser.add_argument("--propagate-stop", action="store_true", help="Write stop=1 to .pace files on exit")
    parser.add_argument("--duration-sec", type=int, default=0, help="0 = run until stop-file")
    parser.add_argument("--interval-ms", type=int, default=2000)
    parser.add_argument("--slots", type=int, default=3)
    parser.add_argument("--initial-target-ms", type=int, default=350)
    parser.add_argument("--target-low-bps", type=int, default=8500)
    parser.add_argument("--target-high-bps", type=int, default=9300)
    parser.add_argument("--desktop-3d-backoff-bps", type=int, default=2500)
    args = parser.parse_args(argv)

    if args.probe_once:
        res = run_probe_once()
        print(json.dumps(res, indent=2))
        return 0 if res.get("verdict") == "PASS" else 1

    if args.telemetry_out is None:
        args.telemetry_out = R2_OUT_ROOT.joinpath(f"telemetry_{args.run_id}.jsonl")

    summary = run_governor_loop(args)
    print(json.dumps(summary, indent=2))
    return 0 if summary.get("verdict") == "PASS" else 1


if __name__ == "__main__":
    raise SystemExit(main())
