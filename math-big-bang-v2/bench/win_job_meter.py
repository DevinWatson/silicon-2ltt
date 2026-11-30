"""Exact Win32 Job-Object & Working-Set Process Meter (`bench/win_job_meter.py`).

Clean-Sheet Master Plan v3.3 (`Bench-v3-Alpha`, Phase 2A).
100% Zero-Float Cert-Plane Compliant:
  - Uses Win32 CreateProcessW(..., CREATE_SUSPENDED) -> CreateJobObjectW
    -> AssignProcessToJobObject -> SetProcessAffinityMask -> ResumeThread
    -> WaitForSingleObject -> QueryInformationJobObject(PeakJobMemoryUsed)
    + GetProcessMemoryInfo(PeakWorkingSetSize) + time.perf_counter_ns().
  - Runtime SHA-256 verification against `E:\\math-big-bang-v2\\bench_corpus\\MANIFEST.sha256`
    BEFORE every timed trial.
  - Pure-integer statistics (min, p25, median, p75, max, iqr, speedup_x100, ram_ratio_bps).
"""

from __future__ import annotations

import ctypes
import ctypes.wintypes as wt
import hashlib
import os
import subprocess
import sys
import threading
import time
from pathlib import Path
from typing import Any, Dict, Iterable, List, NamedTuple, Optional, Sequence, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from units import slir_v3 as M  # noqa: E402

CORPUS_ROOT: Path = Path(r"E:\math-big-bang-v2\bench_corpus")
MANIFEST_PATH: Path = CORPUS_ROOT.joinpath("MANIFEST.sha256")

C99_BIN: Path = Path(r"E:\math-big-bang-v2\bin\c99\siv3_check_gcc_o2.exe")
RUST_BIN: Path = Path(r"E:\math-big-bang-v2\cargo-target\release\siv3.exe")

LEAN_BIN_DIR: Path = Path(r"C:\Users\devin\.elan\toolchains\leanprover--lean4---v4.35.0\bin")
LEAN_EXE: Path = LEAN_BIN_DIR.joinpath("lean.exe")
LEAN_RUNTIME_DLLS: Tuple[Path, ...] = (
    LEAN_EXE,
    LEAN_BIN_DIR.joinpath("libleanshared.dll"),
    LEAN_BIN_DIR.joinpath("libleanshared_1.dll"),
    LEAN_BIN_DIR.joinpath("libleanshared_2.dll"),
    LEAN_BIN_DIR.joinpath("libInit_shared.dll"),
    LEAN_BIN_DIR.joinpath("libLake_shared.dll"),
)
CADICAL_EXE: Path = LEAN_BIN_DIR.joinpath("cadical.exe")
NANODA_EXE: Path = LEAN_BIN_DIR.joinpath("nanoda_bin.exe")
LEANEXPORT_EXE: Path = LEAN_BIN_DIR.joinpath("leanexport.exe")
V4CHECK_EXE: Path = Path(r"E:\silicon-big-bang-20261118\cargo_target\release\v4check.exe")

PHASE2A_MARKER: str = "# === PHASE 2A BENCHMARK ARTIFACTS (APPENDED) ==="

# ---------------------------------------------------------------------------
# Win32 Constants & Structures (x64-safe HANDLE/SIZE_T layouts)
# ---------------------------------------------------------------------------

CREATE_SUSPENDED: int = 0x00000004
CREATE_NO_WINDOW: int = 0x08000000
CREATE_UNICODE_ENVIRONMENT: int = 0x00000400
STARTF_USESTDHANDLES: int = 0x00000100
HANDLE_FLAG_INHERIT: int = 0x00000001
INFINITE_MS: int = 0xFFFFFFFF
WAIT_OBJECT_0: int = 0x00000000
JOB_OBJECT_EXTENDED_LIMIT_INFO: int = 9


class SECURITY_ATTRIBUTES(ctypes.Structure):
    _fields_ = [
        ("nLength", wt.DWORD),
        ("lpSecurityDescriptor", ctypes.c_void_p),
        ("bInheritHandle", wt.BOOL),
    ]


class STARTUPINFOW(ctypes.Structure):
    _fields_ = [
        ("cb", wt.DWORD),
        ("lpReserved", wt.LPWSTR),
        ("lpDesktop", wt.LPWSTR),
        ("lpTitle", wt.LPWSTR),
        ("dwX", wt.DWORD),
        ("dwY", wt.DWORD),
        ("dwXSize", wt.DWORD),
        ("dwYSize", wt.DWORD),
        ("dwXCountChars", wt.DWORD),
        ("dwYCountChars", wt.DWORD),
        ("dwFillAttribute", wt.DWORD),
        ("dwFlags", wt.DWORD),
        ("wShowWindow", wt.WORD),
        ("cbReserved2", wt.WORD),
        ("lpReserved2", ctypes.c_void_p),
        ("hStdInput", wt.HANDLE),
        ("hStdOutput", wt.HANDLE),
        ("hStdError", wt.HANDLE),
    ]


class PROCESS_INFORMATION(ctypes.Structure):
    _fields_ = [
        ("hProcess", wt.HANDLE),
        ("hThread", wt.HANDLE),
        ("dwProcessId", wt.DWORD),
        ("dwThreadId", wt.DWORD),
    ]


class IO_COUNTERS(ctypes.Structure):
    _fields_ = [
        ("ReadOperationCount", ctypes.c_uint64),
        ("WriteOperationCount", ctypes.c_uint64),
        ("OtherOperationCount", ctypes.c_uint64),
        ("ReadTransferCount", ctypes.c_uint64),
        ("WriteTransferCount", ctypes.c_uint64),
        ("OtherTransferCount", ctypes.c_uint64),
    ]


class JOBOBJECT_BASIC_LIMIT_INFORMATION(ctypes.Structure):
    _fields_ = [
        ("PerProcessUserTimeLimit", ctypes.c_int64),
        ("PerJobUserTimeLimit", ctypes.c_int64),
        ("LimitFlags", wt.DWORD),
        ("MinimumWorkingSetSize", ctypes.c_size_t),
        ("MaximumWorkingSetSize", ctypes.c_size_t),
        ("ActiveProcessLimit", wt.DWORD),
        ("Affinity", ctypes.c_size_t),
        ("PriorityClass", wt.DWORD),
        ("SchedulingClass", wt.DWORD),
    ]


class JOBOBJECT_EXTENDED_LIMIT_INFORMATION(ctypes.Structure):
    _fields_ = [
        ("BasicLimitInformation", JOBOBJECT_BASIC_LIMIT_INFORMATION),
        ("IoInfo", IO_COUNTERS),
        ("ProcessMemoryLimit", ctypes.c_size_t),
        ("JobMemoryLimit", ctypes.c_size_t),
        ("PeakProcessMemoryUsed", ctypes.c_size_t),
        ("PeakJobMemoryUsed", ctypes.c_size_t),
    ]


class PROCESS_MEMORY_COUNTERS_EX(ctypes.Structure):
    _fields_ = [
        ("cb", wt.DWORD),
        ("PageFaultCount", wt.DWORD),
        ("PeakWorkingSetSize", ctypes.c_size_t),
        ("WorkingSetSize", ctypes.c_size_t),
        ("QuotaPeakPagedPoolUsage", ctypes.c_size_t),
        ("QuotaPagedPoolUsage", ctypes.c_size_t),
        ("QuotaPeakNonPagedPoolUsage", ctypes.c_size_t),
        ("QuotaNonPagedPoolUsage", ctypes.c_size_t),
        ("PagefileUsage", ctypes.c_size_t),
        ("PeakPagefileUsage", ctypes.c_size_t),
        ("PrivateUsage", ctypes.c_size_t),
    ]


_kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
_psapi = ctypes.WinDLL("psapi", use_last_error=True)

_kernel32.CreateJobObjectW.argtypes = [ctypes.c_void_p, wt.LPCWSTR]
_kernel32.CreateJobObjectW.restype = wt.HANDLE

_kernel32.AssignProcessToJobObject.argtypes = [wt.HANDLE, wt.HANDLE]
_kernel32.AssignProcessToJobObject.restype = wt.BOOL

_kernel32.QueryInformationJobObject.argtypes = [
    wt.HANDLE,
    ctypes.c_int,
    ctypes.c_void_p,
    wt.DWORD,
    ctypes.POINTER(wt.DWORD),
]
_kernel32.QueryInformationJobObject.restype = wt.BOOL

_kernel32.CreatePipe.argtypes = [
    ctypes.POINTER(wt.HANDLE),
    ctypes.POINTER(wt.HANDLE),
    ctypes.POINTER(SECURITY_ATTRIBUTES),
    wt.DWORD,
]
_kernel32.CreatePipe.restype = wt.BOOL

_kernel32.SetHandleInformation.argtypes = [wt.HANDLE, wt.DWORD, wt.DWORD]
_kernel32.SetHandleInformation.restype = wt.BOOL

_kernel32.ReadFile.argtypes = [
    wt.HANDLE,
    ctypes.c_void_p,
    wt.DWORD,
    ctypes.POINTER(wt.DWORD),
    ctypes.c_void_p,
]
_kernel32.ReadFile.restype = wt.BOOL

_kernel32.CreateProcessW.argtypes = [
    wt.LPCWSTR,
    wt.LPWSTR,
    ctypes.c_void_p,
    ctypes.c_void_p,
    wt.BOOL,
    wt.DWORD,
    ctypes.c_void_p,
    wt.LPCWSTR,
    ctypes.POINTER(STARTUPINFOW),
    ctypes.POINTER(PROCESS_INFORMATION),
]
_kernel32.CreateProcessW.restype = wt.BOOL

_kernel32.SetProcessAffinityMask.argtypes = [wt.HANDLE, ctypes.c_size_t]
_kernel32.SetProcessAffinityMask.restype = wt.BOOL

_kernel32.ResumeThread.argtypes = [wt.HANDLE]
_kernel32.ResumeThread.restype = wt.DWORD

_kernel32.WaitForSingleObject.argtypes = [wt.HANDLE, wt.DWORD]
_kernel32.WaitForSingleObject.restype = wt.DWORD

_kernel32.TerminateProcess.argtypes = [wt.HANDLE, wt.UINT]
_kernel32.TerminateProcess.restype = wt.BOOL

_kernel32.GetExitCodeProcess.argtypes = [wt.HANDLE, ctypes.POINTER(wt.DWORD)]
_kernel32.GetExitCodeProcess.restype = wt.BOOL

_kernel32.CloseHandle.argtypes = [wt.HANDLE]
_kernel32.CloseHandle.restype = wt.BOOL

_kernel32.GetLogicalProcessorInformationEx.argtypes = [
    wt.DWORD,
    ctypes.c_void_p,
    ctypes.POINTER(wt.DWORD),
]
_kernel32.GetLogicalProcessorInformationEx.restype = wt.BOOL

_psapi.GetProcessMemoryInfo.argtypes = [
    wt.HANDLE,
    ctypes.POINTER(PROCESS_MEMORY_COUNTERS_EX),
    wt.DWORD,
]
_psapi.GetProcessMemoryInfo.restype = wt.BOOL


# ---------------------------------------------------------------------------
# Topology Discovery (Dynamic Physical Core & L3 CCX Masks)
# ---------------------------------------------------------------------------

def discover_l3_ccx_masks() -> List[int]:
    """Dynamically discover distinct L3 cache affinity masks via Win32 RelationCache."""
    relation_cache = 2
    buf_len = wt.DWORD(0)
    _kernel32.GetLogicalProcessorInformationEx(relation_cache, None, ctypes.byref(buf_len))
    if buf_len.value == 0:
        raise RuntimeError("GetLogicalProcessorInformationEx(RelationCache) returned 0 bytes")
    buf = ctypes.create_string_buffer(buf_len.value)
    if not _kernel32.GetLogicalProcessorInformationEx(relation_cache, buf, ctypes.byref(buf_len)):
        raise RuntimeError(f"GetLogicalProcessorInformationEx failed: err={ctypes.get_last_error()}")
    raw = buf.raw[: buf_len.value]
    masks: List[int] = []
    off = 0
    while off + 8 <= len(raw):
        rel = int.from_bytes(raw[off : off + 4], "little")
        sz = int.from_bytes(raw[off + 4 : off + 8], "little")
        if sz == 0 or off + sz > len(raw):
            break
        if rel == relation_cache and sz >= 48 and raw[off + 8] == 3:
            m = int.from_bytes(raw[off + 40 : off + 48], "little")
            if m != 0 and m not in masks:
                masks.append(m)
        off += sz
    if len(masks) < 2:
        raise RuntimeError(f"Expected >= 2 distinct L3 CCX masks, got {masks}")
    return masks


def discover_physical_core_masks() -> List[int]:
    """Return per-physical-core logical processor masks via Win32 RelationProcessorCore."""
    relation_core = 0
    buf_len = wt.DWORD(0)
    _kernel32.GetLogicalProcessorInformationEx(relation_core, None, ctypes.byref(buf_len))
    if buf_len.value == 0:
        raise RuntimeError("GetLogicalProcessorInformationEx(RelationProcessorCore) returned 0 bytes")
    buf = ctypes.create_string_buffer(buf_len.value)
    if not _kernel32.GetLogicalProcessorInformationEx(relation_core, buf, ctypes.byref(buf_len)):
        raise RuntimeError(f"GetLogicalProcessorInformationEx failed: err={ctypes.get_last_error()}")
    raw = buf.raw[: buf_len.value]
    core_masks: List[int] = []
    off = 0
    while off + 8 <= len(raw):
        rel = int.from_bytes(raw[off : off + 4], "little")
        sz = int.from_bytes(raw[off + 4 : off + 8], "little")
        if sz == 0 or off + sz > len(raw):
            break
        if rel == relation_core and sz >= 40:
            m = int.from_bytes(raw[off + 32 : off + 40], "little")
            if m != 0:
                core_masks.append(m)
        off += sz
    return core_masks


def affinity_mask_for_threads(threads: int) -> int:
    """Return exact affinity mask pinning `threads` distinct physical cores (1 LP/core)."""
    cores = discover_physical_core_masks()
    if threads <= 0 or threads > len(cores):
        raise ValueError(f"Unsupported thread count {threads} for {len(cores)} physical cores")
    mask = 0
    for c_mask in cores[:threads]:
        # Lowest set bit of each physical core (1 logical processor per physical core)
        lowest_lp = c_mask & (-c_mask)
        mask |= lowest_lp
    return mask


# ---------------------------------------------------------------------------
# Runtime SHA-256 Manifest Verification & Safe Append (Never Overwrites Existing 14!)
# ---------------------------------------------------------------------------

def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(1 << 18)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def blake3_file(path: Path) -> str:
    return M.blake3_hash(path.read_bytes()).hex()


def compute_tree_blake3(repo_root: Path = REPO_ROOT) -> str:
    """Exact match to verify_v3.compute_canonical_tree_blake3 (excludes .git/ and evidence/)."""
    entries: List[bytes] = []
    for p in sorted(repo_root.rglob("*"), key=lambda x: x.relative_to(repo_root).as_posix()):
        if not p.is_file():
            continue
        rel = p.relative_to(repo_root).as_posix()
        if rel == ".git" or rel.startswith(".git/") or rel == "evidence" or rel.startswith("evidence/"):
            continue
        if "__pycache__" in p.parts or p.suffix in (".pyc", ".pyo"):
            continue
        data = p.read_bytes()
        rel_b = rel.encode("utf-8")
        fh = M.blake3_derive_key("SLIR3:TREE_FILE", rel_b + b"\x00" + len(data).to_bytes(8, "little") + data)
        entries.append(rel_b + b"\x00" + fh)
    return M.blake3_derive_key("SLIR3:TREE_ROOT", b"".join(entries)).hex()


def _norm_win_path(p: Path) -> str:
    return os.path.normcase(os.path.abspath(str(p)))


def load_manifest(manifest_path: Path = MANIFEST_PATH) -> Dict[str, str]:
    """Parse MANIFEST.sha256 into normcase(abs_path) -> expected_sha256_hex."""
    if not manifest_path.is_file():
        raise FileNotFoundError(f"Benchmark SHA-256 manifest missing: {manifest_path}")
    mapping: Dict[str, str] = {}
    for raw_line in manifest_path.read_text(encoding="utf-8").splitlines():
        line = raw_line.strip()
        if not line or line.startswith("#") or line.startswith("MISSING_FOR_PHASE_2A"):
            continue
        parts = line.split("  ", 1)
        if len(parts) != 2:
            continue
        digest, fpath = parts[0].strip().lower(), parts[1].strip()
        if len(digest) == 64:
            mapping[_norm_win_path(Path(fpath))] = digest
    return mapping


def append_manifest_entries(
    labeled_paths: Sequence[Tuple[str, Path]],
    manifest_path: Path = MANIFEST_PATH,
) -> Dict[str, str]:
    """Append or update Phase-2A artifact hashes while NEVER modifying the original Step-1A lines."""
    if not manifest_path.is_file():
        raise FileNotFoundError(f"MANIFEST.sha256 missing: {manifest_path}")
    original = manifest_path.read_text(encoding="utf-8")
    if PHASE2A_MARKER in original:
        prefix, tail = original.split(PHASE2A_MARKER, 1)
    else:
        prefix = original.rstrip("\r\n") + "\n\n"
        tail = ""

    # Preserve any previously appended Phase-2A entries unless updated by path
    existing_phase2a: Dict[str, Tuple[str, str, str]] = {}
    cur_label = "phase2a_artifact"
    for line in tail.splitlines():
        s = line.strip()
        if s.startswith("# [") and "]" in s:
            cur_label = s[3 : s.index("]")]
        elif s and not s.startswith("#"):
            parts = s.split("  ", 1)
            if len(parts) == 2 and len(parts[0].strip()) == 64:
                p_str = parts[1].strip()
                existing_phase2a[_norm_win_path(Path(p_str))] = (cur_label, parts[0].strip().lower(), p_str)

    # Also read pinned Step-1A entries so we never duplicate an already-pinned host binary
    pinned_1a: Dict[str, str] = {}
    for line in prefix.splitlines():
        s = line.strip()
        if s and not s.startswith("#") and not s.startswith("MISSING_FOR_PHASE_2A"):
            parts = s.split("  ", 1)
            if len(parts) == 2 and len(parts[0].strip()) == 64:
                pinned_1a[_norm_win_path(Path(parts[1].strip()))] = parts[0].strip().lower()

    updated: Dict[str, str] = {}
    for label, p in labeled_paths:
        abs_p = p.resolve()
        if not abs_p.is_file():
            raise FileNotFoundError(f"Cannot pin missing artifact {label}: {abs_p}")
        digest = sha256_file(abs_p)
        nk = _norm_win_path(abs_p)
        updated[str(abs_p)] = digest
        if nk in pinned_1a:
            if pinned_1a[nk] != digest:
                raise RuntimeError(
                    f"Pinned Step-1A binary hash mismatch for {abs_p}: manifest={pinned_1a[nk]} live={digest}"
                )
            continue
        existing_phase2a[nk] = (label, digest, str(abs_p))

    out_lines: List[str] = [PHASE2A_MARKER]
    for _, (label, digest, p_str) in sorted(existing_phase2a.items(), key=lambda kv: (kv[1][0], kv[1][2])):
        p_obj = Path(p_str)
        if not p_obj.is_file():
            continue
        sz = p_obj.stat().st_size
        out_lines.append(f"# [{label}] ({sz} B)")
        out_lines.append(f"{digest}  {p_str}")
    new_text = prefix + "\n".join(out_lines) + "\n"
    manifest_path.write_text(new_text, encoding="utf-8")
    return updated


def verify_paths_against_manifest(
    paths: Iterable[Path],
    manifest_path: Path = MANIFEST_PATH,
    *,
    manifest_cache: Optional[Dict[str, str]] = None,
) -> Dict[str, str]:
    """Runtime SHA-256 check of every path against MANIFEST.sha256 BEFORE timing. Aborts on mismatch."""
    manifest = load_manifest(manifest_path) if manifest_cache is None else manifest_cache
    verified: Dict[str, str] = {}
    seen: set[str] = set()
    for p in paths:
        abs_p = p.resolve()
        nk = _norm_win_path(abs_p)
        if nk in seen:
            continue
        seen.add(nk)
        if nk not in manifest:
            raise RuntimeError(f"MANIFEST_UNPINNED: {abs_p} is not pinned in {manifest_path}")
        if not abs_p.is_file():
            raise FileNotFoundError(f"MANIFEST_MISSING_FILE: {abs_p}")
        live = sha256_file(abs_p)
        exp = manifest[nk]
        if live != exp:
            raise RuntimeError(
                f"MANIFEST_SHA256_MISMATCH on {abs_p}: expected={exp} live={live}"
            )
        verified[str(abs_p)] = live
    return verified


# ---------------------------------------------------------------------------
# Exact Win32 CREATE_SUSPENDED + Job Object + Working Set Process Runner
# ---------------------------------------------------------------------------

class MeteredRun(NamedTuple):
    exit_code: int
    duration_ns: int
    peak_job_memory_bytes: int
    peak_working_set_bytes: int
    stdout: str
    stderr: str
    os_cache_mode: str
    affinity_mask: int
    threads: int


def _drain_pipe(handle: wt.HANDLE, chunks: List[bytes]) -> None:
    buf = ctypes.create_string_buffer(65536)
    read_bytes = wt.DWORD(0)
    while True:
        ok = _kernel32.ReadFile(handle, buf, 65536, ctypes.byref(read_bytes), None)
        if not ok or read_bytes.value == 0:
            break
        chunks.append(buf.raw[: read_bytes.value])


def _make_unicode_env_block(env: Dict[str, str]) -> ctypes.Array:
    # Win32 CREATE_UNICODE_ENVIRONMENT block: sorted "KEY=VAL\0...\0\0"
    items = sorted(env.items(), key=lambda kv: kv[0].upper())
    joined = "\0".join(f"{k}={v}" for k, v in items) + "\0\0"
    return ctypes.create_unicode_buffer(joined)


def run_metered_process(
    cmd: Sequence[str],
    *,
    verify_files: Sequence[Path],
    os_cache_mode: str,
    threads: int = 1,
    affinity_mask: Optional[int] = None,
    cwd: Optional[Path] = None,
    env: Optional[Dict[str, str]] = None,
    timeout_ms: int = 300_000,
    manifest_path: Path = MANIFEST_PATH,
) -> MeteredRun:
    """Verify SHA-256 of all inputs/binaries, then execute under Win32 CREATE_SUSPENDED Job Object."""
    # Mandatory runtime SHA-256 verification BEFORE timing starts
    all_to_verify: List[Path] = [Path(cmd[0])]
    all_to_verify.extend(verify_files)
    verify_paths_against_manifest(all_to_verify, manifest_path)

    eff_mask = affinity_mask_for_threads(threads) if affinity_mask is None else int(affinity_mask)
    cmdline = subprocess.list2cmdline([str(x) for x in cmd])
    cmd_buf = ctypes.create_unicode_buffer(cmdline)

    sa = SECURITY_ATTRIBUTES()
    sa.nLength = ctypes.sizeof(sa)
    sa.lpSecurityDescriptor = None
    sa.bInheritHandle = True

    out_r = wt.HANDLE()
    out_w = wt.HANDLE()
    err_r = wt.HANDLE()
    err_w = wt.HANDLE()
    if not _kernel32.CreatePipe(ctypes.byref(out_r), ctypes.byref(out_w), ctypes.byref(sa), 0):
        raise OSError(f"CreatePipe(stdout) failed: {ctypes.get_last_error()}")
    if not _kernel32.CreatePipe(ctypes.byref(err_r), ctypes.byref(err_w), ctypes.byref(sa), 0):
        _kernel32.CloseHandle(out_r)
        _kernel32.CloseHandle(out_w)
        raise OSError(f"CreatePipe(stderr) failed: {ctypes.get_last_error()}")

    _kernel32.SetHandleInformation(out_r, HANDLE_FLAG_INHERIT, 0)
    _kernel32.SetHandleInformation(err_r, HANDLE_FLAG_INHERIT, 0)

    h_job = _kernel32.CreateJobObjectW(None, None)
    if not h_job:
        for h in (out_r, out_w, err_r, err_w):
            _kernel32.CloseHandle(h)
        raise OSError(f"CreateJobObjectW failed: {ctypes.get_last_error()}")

    si = STARTUPINFOW()
    si.cb = ctypes.sizeof(si)
    si.dwFlags = STARTF_USESTDHANDLES
    si.hStdInput = None
    si.hStdOutput = out_w
    si.hStdError = err_w

    pi = PROCESS_INFORMATION()
    creation_flags = CREATE_SUSPENDED | CREATE_NO_WINDOW
    env_block = None
    if env is not None:
        creation_flags |= CREATE_UNICODE_ENVIRONMENT
        env_block = _make_unicode_env_block(env)

    cwd_str = str(cwd) if cwd is not None else None
    created = _kernel32.CreateProcessW(
        None,
        cmd_buf,
        None,
        None,
        True,
        creation_flags,
        env_block,
        cwd_str,
        ctypes.byref(si),
        ctypes.byref(pi),
    )

    # Close child-side pipe write ends in parent immediately
    _kernel32.CloseHandle(out_w)
    _kernel32.CloseHandle(err_w)

    if not created:
        err_code = ctypes.get_last_error()
        _kernel32.CloseHandle(out_r)
        _kernel32.CloseHandle(err_r)
        _kernel32.CloseHandle(h_job)
        raise OSError(f"CreateProcessW failed (err={err_code}) for cmd={cmdline!r}")

    out_chunks: List[bytes] = []
    err_chunks: List[bytes] = []
    t_out = threading.Thread(target=_drain_pipe, args=(out_r, out_chunks), daemon=True)
    t_err = threading.Thread(target=_drain_pipe, args=(err_r, err_chunks), daemon=True)
    t_out.start()
    t_err.start()

    try:
        if not _kernel32.AssignProcessToJobObject(h_job, pi.hProcess):
            err_code = ctypes.get_last_error()
            _kernel32.TerminateProcess(pi.hProcess, 1)
            raise OSError(f"AssignProcessToJobObject failed: err={err_code}")

        if eff_mask != 0:
            if not _kernel32.SetProcessAffinityMask(pi.hProcess, ctypes.c_size_t(eff_mask)):
                err_code = ctypes.get_last_error()
                _kernel32.TerminateProcess(pi.hProcess, 1)
                raise OSError(f"SetProcessAffinityMask(0x{eff_mask:x}) failed: err={err_code}")

        t0_ns = time.perf_counter_ns()
        prev_susp = _kernel32.ResumeThread(pi.hThread)
        if prev_susp == 0xFFFFFFFF:
            err_code = ctypes.get_last_error()
            _kernel32.TerminateProcess(pi.hProcess, 1)
            raise OSError(f"ResumeThread failed: err={err_code}")

        wait_res = _kernel32.WaitForSingleObject(pi.hProcess, wt.DWORD(timeout_ms))
        t1_ns = time.perf_counter_ns()
        if wait_res != WAIT_OBJECT_0:
            _kernel32.TerminateProcess(pi.hProcess, 124)
            _kernel32.WaitForSingleObject(pi.hProcess, wt.DWORD(5000))
            raise TimeoutError(f"Process timed out after {timeout_ms} ms: {cmdline}")

        exit_code_dw = wt.DWORD(0)
        _kernel32.GetExitCodeProcess(pi.hProcess, ctypes.byref(exit_code_dw))

        jinfo = JOBOBJECT_EXTENDED_LIMIT_INFORMATION()
        ret_len = wt.DWORD(0)
        if not _kernel32.QueryInformationJobObject(
            h_job,
            JOB_OBJECT_EXTENDED_LIMIT_INFO,
            ctypes.byref(jinfo),
            ctypes.sizeof(jinfo),
            ctypes.byref(ret_len),
        ):
            raise OSError(f"QueryInformationJobObject failed: err={ctypes.get_last_error()}")

        pmc = PROCESS_MEMORY_COUNTERS_EX()
        pmc.cb = ctypes.sizeof(pmc)
        if not _psapi.GetProcessMemoryInfo(pi.hProcess, ctypes.byref(pmc), pmc.cb):
            raise OSError(f"GetProcessMemoryInfo failed: err={ctypes.get_last_error()}")

        t_out.join(timeout=30)
        t_err.join(timeout=30)

        return MeteredRun(
            exit_code=int(exit_code_dw.value),
            duration_ns=int(t1_ns - t0_ns),
            peak_job_memory_bytes=int(jinfo.PeakJobMemoryUsed),
            peak_working_set_bytes=int(pmc.PeakWorkingSetSize),
            stdout=b"".join(out_chunks).decode("utf-8", errors="replace"),
            stderr=b"".join(err_chunks).decode("utf-8", errors="replace"),
            os_cache_mode=os_cache_mode,
            affinity_mask=eff_mask,
            threads=threads,
        )
    finally:
        _kernel32.CloseHandle(out_r)
        _kernel32.CloseHandle(err_r)
        _kernel32.CloseHandle(pi.hThread)
        _kernel32.CloseHandle(pi.hProcess)
        _kernel32.CloseHandle(h_job)


def run_metered_pair_parallel(
    cmd_a: Sequence[str],
    verify_a: Sequence[Path],
    mask_a: int,
    cmd_b: Sequence[str],
    verify_b: Sequence[Path],
    mask_b: int,
    *,
    os_cache_mode: str,
    threads_per_side: int = 1,
    timeout_ms: int = 300_000,
    manifest_path: Path = MANIFEST_PATH,
) -> Tuple[MeteredRun, MeteredRun, int]:
    """Run two metered processes synchronously in parallel on distinct affinity masks.

    Returns (run_a, run_b, wall_ns).
    """
    results: List[Optional[MeteredRun]] = [None, None]
    errors: List[Optional[BaseException]] = [None, None]
    barrier = threading.Barrier(2)

    def _worker(idx: int, cmd: Sequence[str], vfiles: Sequence[Path], mask: int) -> None:
        try:
            barrier.wait(timeout=30)
            results[idx] = run_metered_process(
                cmd,
                verify_files=vfiles,
                os_cache_mode=os_cache_mode,
                threads=threads_per_side,
                affinity_mask=mask,
                timeout_ms=timeout_ms,
                manifest_path=manifest_path,
            )
        except BaseException as exc:  # pragma: no cover
            errors[idx] = exc

    ta = threading.Thread(target=_worker, args=(0, cmd_a, verify_a, mask_a))
    tb = threading.Thread(target=_worker, args=(1, cmd_b, verify_b, mask_b))
    t0 = time.perf_counter_ns()
    ta.start()
    tb.start()
    ta.join()
    tb.join()
    t1 = time.perf_counter_ns()
    if errors[0] is not None:
        raise errors[0]
    if errors[1] is not None:
        raise errors[1]
    assert results[0] is not None and results[1] is not None
    return (results[0], results[1], int(t1 - t0))


# ---------------------------------------------------------------------------
# Pure-Integer Benchmark Summary & Exact Ratio Helpers
# ---------------------------------------------------------------------------

def percentile_stats_ns(samples: Sequence[int]) -> Dict[str, Any]:
    """Compute exact integer [min, p25, median, p75, max, iqr] from integer nanosecond samples."""
    if not samples:
        raise ValueError("Empty sample list")
    s = sorted(int(x) for x in samples)
    n = len(s)
    p25 = s[n // 4]
    median = s[n // 2] if (n & 1) == 1 else (s[(n // 2) - 1] + s[n // 2]) // 2
    p75 = s[(3 * n) // 4]
    return {
        "runs": n,
        "per_run_ns": [int(x) for x in samples],
        "min_ns": s[0],
        "p25_ns": p25,
        "median_ns": median,
        "p75_ns": p75,
        "max_ns": s[-1],
        "iqr_ns": p75 - p25,
    }


def summarize_metered_runs(runs: Sequence[MeteredRun]) -> Dict[str, Any]:
    """Pure-integer summary of >= 1 MeteredRun samples (zero floats)."""
    if not runs:
        raise ValueError("No runs to summarize")
    tstats = percentile_stats_ns([r.duration_ns for r in runs])
    jobs = [r.peak_job_memory_bytes for r in runs]
    wss = [r.peak_working_set_bytes for r in runs]
    jobs_s = sorted(jobs)
    wss_s = sorted(wss)
    n = len(runs)
    job_med = jobs_s[n // 2] if (n & 1) == 1 else (jobs_s[(n // 2) - 1] + jobs_s[n // 2]) // 2
    ws_med = wss_s[n // 2] if (n & 1) == 1 else (wss_s[(n // 2) - 1] + wss_s[n // 2]) // 2
    return {
        "threads": runs[0].threads,
        "affinity_mask_hex": f"0x{runs[0].affinity_mask:04x}",
        "os_cache_mode": runs[0].os_cache_mode,
        "all_exit_zero": all(r.exit_code == 0 for r in runs),
        "timing": tstats,
        "peak_job_memory_bytes": {
            "per_run": jobs,
            "min": jobs_s[0],
            "median": job_med,
            "max": jobs_s[-1],
        },
        "peak_working_set_bytes": {
            "per_run": wss,
            "min": wss_s[0],
            "median": ws_med,
            "max": wss_s[-1],
        },
    }


def compute_exact_comparison(lean_summary: Dict[str, Any], siv3_summary: Dict[str, Any]) -> Dict[str, Any]:
    """Exact integer speedup and RAM ratio checks (zero floats, zero float-strings)."""
    lean_ns = int(lean_summary["timing"]["median_ns"])
    siv3_ns = int(siv3_summary["timing"]["median_ns"])
    lean_job = int(lean_summary["peak_job_memory_bytes"]["median"])
    siv3_job = int(siv3_summary["peak_job_memory_bytes"]["max"])
    lean_ws = int(lean_summary["peak_working_set_bytes"]["median"])
    siv3_ws = int(siv3_summary["peak_working_set_bytes"]["max"])

    safe_siv3_ns = siv3_ns if siv3_ns > 0 else 1
    safe_lean_job = lean_job if lean_job > 0 else 1
    safe_lean_ws = lean_ws if lean_ws > 0 else 1
    safe_siv3_job = siv3_job if siv3_job > 0 else 1
    safe_siv3_ws = siv3_ws if siv3_ws > 0 else 1

    speedup_gt_50x = lean_ns > 50 * siv3_ns
    job_lt_10pct = 10 * siv3_job < lean_job
    ws_lt_10pct = 10 * siv3_ws < lean_ws

    return {
        "lean_median_ns": lean_ns,
        "siv3_median_ns": siv3_ns,
        "speedup_numerator": lean_ns,
        "speedup_denominator": siv3_ns,
        "speedup_floor": lean_ns // safe_siv3_ns,
        "speedup_x100": (lean_ns * 100) // safe_siv3_ns,
        "pass_speedup_gt_50x": speedup_gt_50x,
        "lean_peak_job_bytes": lean_job,
        "siv3_peak_job_bytes": siv3_job,
        "job_ram_bps": (siv3_job * 10000) // safe_lean_job,
        "job_ram_reduction_x100": (lean_job * 100) // safe_siv3_job,
        "pass_job_ram_lt_10pct": job_lt_10pct,
        "lean_peak_ws_bytes": lean_ws,
        "siv3_peak_ws_bytes": siv3_ws,
        "ws_ram_bps": (siv3_ws * 10000) // safe_lean_ws,
        "ws_ram_reduction_x100": (lean_ws * 100) // safe_siv3_ws,
        "pass_ws_ram_lt_10pct": ws_lt_10pct,
        "pass_all": bool(speedup_gt_50x and job_lt_10pct and ws_lt_10pct),
    }


def parse_ok_line(stdout: str) -> Optional[Tuple[str, int, int]]:
    for ln in stdout.splitlines():
        parts = ln.strip().split()
        if len(parts) == 4 and parts[0] == "OK" and len(parts[1]) == 64:
            return (parts[1], int(parts[2]), int(parts[3]))
    return None


def verify_lean_no_sorry(stdout: str, stderr: str, expected_theorems: Sequence[str]) -> Dict[str, Any]:
    """Parse `#print axioms` output and confirm 0 `sorryAx` and 0 `Lean.ofReduceBool`."""
    combined = stdout + "\n" + stderr
    axioms_by_thm: Dict[str, List[str]] = {}
    has_sorry = False
    has_trust_compiler = False
    for line in combined.splitlines():
        s = line.strip()
        if "sorryAx" in s:
            has_sorry = True
        if "Lean.ofReduceBool" in s or "Lean.trustCompiler" in s:
            has_trust_compiler = True
        for thm in expected_theorems:
            if s.startswith(f"'{thm}' does not depend on any axioms"):
                axioms_by_thm[thm] = []
            elif s.startswith(f"'{thm}' depends on axioms:"):
                raw = s.split("[", 1)[1].rsplit("]", 1)[0] if "[" in s and "]" in s else ""
                axioms_by_thm[thm] = [x.strip() for x in raw.split(",") if x.strip()]
    missing = [t for t in expected_theorems if t not in axioms_by_thm]
    return {
        "axioms_by_theorem": axioms_by_thm,
        "missing_theorems": missing,
        "has_sorryAx": has_sorry,
        "has_trustCompiler": has_trust_compiler,
        "clean": (not has_sorry) and (not has_trust_compiler) and (not missing),
    }


def _self_test() -> None:
    ccx = discover_l3_ccx_masks()
    cores = discover_physical_core_masks()
    m1 = affinity_mask_for_threads(1)
    m8 = affinity_mask_for_threads(8)
    # Pin checker binaries into Phase-2A section (preserving all 14 Step-1A entries untouched)
    append_manifest_entries(
        [
            ("siv3_check_gcc_o2_exe", C99_BIN),
            ("siv3_rust_release_exe", RUST_BIN),
            ("golden_G049_slab", REPO_ROOT.joinpath("units", "golden", "G049.slab")),
        ]
    )
    g049 = REPO_ROOT.joinpath("units", "golden", "G049.slab")
    nonce = os.urandom(16).hex()
    r_c99 = run_metered_process(
        [str(C99_BIN), "verify", str(g049), "--nonce", nonce, "--ccx", f"0x{ccx[0]:x}", "--expect-ccx", f"0x{ccx[0]:x}"],
        verify_files=[g049],
        os_cache_mode="FILE_FLAG_NO_BUFFERING",
        threads=1,
        affinity_mask=ccx[0] & (-ccx[0]),
    )
    r_rust = run_metered_process(
        [str(RUST_BIN), "verify", str(g049), "--nonce", nonce, "--ccx", f"0x{ccx[1]:x}"],
        verify_files=[g049],
        os_cache_mode="FILE_FLAG_NO_BUFFERING",
        threads=1,
        affinity_mask=ccx[1] & (-ccx[1]),
    )
    ok_a = parse_ok_line(r_c99.stdout)
    ok_b = parse_ok_line(r_rust.stdout)
    assert r_c99.exit_code == 0 and r_rust.exit_code == 0
    assert ok_a is not None and ok_a == ok_b
    assert r_c99.peak_job_memory_bytes > 0 and r_c99.peak_working_set_bytes > 0
    assert r_rust.peak_job_memory_bytes > 0 and r_rust.peak_working_set_bytes > 0
    print(
        f"win_job_meter self-test PASS: ccx={[hex(x) for x in ccx]} cores={len(cores)} "
        f"T1=0x{m1:04x} T8=0x{m8:04x} "
        f"c99=({r_c99.duration_ns}ns, job={r_c99.peak_job_memory_bytes}B, ws={r_c99.peak_working_set_bytes}B) "
        f"rust=({r_rust.duration_ns}ns, job={r_rust.peak_job_memory_bytes}B, ws={r_rust.peak_working_set_bytes}B)"
    )


if __name__ == "__main__":
    _self_test()
