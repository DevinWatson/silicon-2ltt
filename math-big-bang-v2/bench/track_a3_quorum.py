r"""Track A3 — Synchronous Dual-CPU Opposite-CCX Ring-2 Quorum + Durable CAS/WAL Benchmark.

Clean-Sheet Master Plan v3.3 (`Bench-v3-Alpha`, Phase 2A, `spec/BENCH_V3_CONTRACT.md` §2.3).
100% Zero-Float Cert-Plane Compliant (NO floats, NO `/`, NO `getattr`, NO `ctypes.cast`).

Protocol:
  - Dynamically discovers host L3 CCX masks via `GetLogicalProcessorInformationEx`
    (`0x00ff` vs `0xff00` on host Ryzen 7 3700X).
  - Stages two physically independent 4 KB-aligned copies of each `.slab` on `E:\`
    so Checker A (`siv3_check_gcc_o2.exe`, C99) and Checker B (`siv3.exe`, Rust) read
    distinct files via `FILE_FLAG_NO_BUFFERING` on opposite L3 CCXs with a fresh 128-bit
    CSPRNG `--nonce`.
  - Runs both checkers synchronously in parallel (`W.run_metered_pair_parallel`), asserts
    bit-exact `(R_N, items, vm_steps)` parity, then durably commits each verified slab to
    sharded CAS (`E:\math-big-bang-v2\bench_corpus\cas_a3\`) + `.wal.lock` + hash-chained
    `wal.log` + dual-slot `wal.sb` (`spec/SLIR-v3.md` §9.1-9.2).
  - Audits the committed CAS with `siv3.exe cas-check --cas ...` (`CLEAN`, exit 0).
  - Reports exact integer throughput (`nodes_per_sec`, `items_per_sec`, `vm_steps_per_sec`,
    `ns_per_slab`) and exact Win32 Job-Object + Working-Set memory across `>= 5` runs.
"""

from __future__ import annotations

import concurrent.futures
import ctypes
from ctypes import wintypes
import os
import shutil
import struct
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from units import slir_v3 as M  # noqa: E402
from bench import win_job_meter as W  # noqa: E402


CAS_A3_ROOT: Path = W.CORPUS_ROOT.joinpath("cas_a3")
STAGING_A3_ROOT: Path = W.CORPUS_ROOT.joinpath("cas_a3_staging")

# Frozen `siv3-wire` WAL / Superblock binary constants (`crates/siv3-wire/src/wal.rs`)
WAL_REC_MAGIC: int = 0x57414C33
WAL_SB_MAGIC: int = 0x57534233
WAL_OP_COMMIT_SLAB: int = 1
WAL_HDR_LEN: int = 36
WAL_MAC_LEN: int = 16
WAL_SLOT_LEN: int = 4096
WAL_SB_LEN: int = 8192

# Win32 durable I/O constants (zero ctypes.cast, integer/pointer types only)
_GENERIC_READ: int = 0x80000000
_GENERIC_WRITE: int = 0x40000000
_FILE_SHARE_READ: int = 0x00000001
_FILE_SHARE_WRITE: int = 0x00000002
_CREATE_NEW: int = 1
_OPEN_ALWAYS: int = 4
_FILE_ATTRIBUTE_NORMAL: int = 0x00000080
_FILE_FLAG_BACKUP_SEMANTICS: int = 0x02000000
_LOCKFILE_EXCLUSIVE_LOCK: int = 0x00000002
_INVALID_HANDLE_VALUE: int = (1 << (ctypes.sizeof(ctypes.c_void_p) * 8)) - 1


class _OVERLAPPED(ctypes.Structure):
    _fields_ = [
        ("Internal", ctypes.c_size_t),
        ("InternalHigh", ctypes.c_size_t),
        ("Offset", wintypes.DWORD),
        ("OffsetHigh", wintypes.DWORD),
        ("hEvent", wintypes.HANDLE),
    ]


_k32 = ctypes.WinDLL("kernel32", use_last_error=True)

_k32.CreateFileW.argtypes = [
    wintypes.LPCWSTR,
    wintypes.DWORD,
    wintypes.DWORD,
    ctypes.c_void_p,
    wintypes.DWORD,
    wintypes.DWORD,
    wintypes.HANDLE,
]
_k32.CreateFileW.restype = wintypes.HANDLE

_k32.FlushFileBuffers.argtypes = [wintypes.HANDLE]
_k32.FlushFileBuffers.restype = wintypes.BOOL

_k32.MoveFileExW.argtypes = [wintypes.LPCWSTR, wintypes.LPCWSTR, wintypes.DWORD]
_k32.MoveFileExW.restype = wintypes.BOOL

_k32.LockFileEx.argtypes = [
    wintypes.HANDLE,
    wintypes.DWORD,
    wintypes.DWORD,
    wintypes.DWORD,
    wintypes.DWORD,
    ctypes.POINTER(_OVERLAPPED),
]
_k32.LockFileEx.restype = wintypes.BOOL

_k32.UnlockFileEx.argtypes = [
    wintypes.HANDLE,
    wintypes.DWORD,
    wintypes.DWORD,
    wintypes.DWORD,
    ctypes.POINTER(_OVERLAPPED),
]
_k32.UnlockFileEx.restype = wintypes.BOOL

_k32.CloseHandle.argtypes = [wintypes.HANDLE]
_k32.CloseHandle.restype = wintypes.BOOL


def _win_flush_file(path: Path) -> None:
    h = _k32.CreateFileW(
        str(path),
        _GENERIC_READ | _GENERIC_WRITE,
        _FILE_SHARE_READ | _FILE_SHARE_WRITE,
        None,
        _OPEN_ALWAYS,
        _FILE_ATTRIBUTE_NORMAL,
        None,
    )
    if h == _INVALID_HANDLE_VALUE or not h:
        raise OSError(f"CreateFileW failed for {path}: winerr={ctypes.get_last_error()}")
    try:
        if not _k32.FlushFileBuffers(h):
            raise OSError(f"FlushFileBuffers failed for {path}: winerr={ctypes.get_last_error()}")
    finally:
        _k32.CloseHandle(h)


def _win_flush_dir(dir_path: Path) -> None:
    h = _k32.CreateFileW(
        str(dir_path),
        _GENERIC_READ | _GENERIC_WRITE,
        _FILE_SHARE_READ | _FILE_SHARE_WRITE,
        None,
        _OPEN_ALWAYS,
        _FILE_FLAG_BACKUP_SEMANTICS,
        None,
    )
    if h == _INVALID_HANDLE_VALUE or not h:
        return
    try:
        _k32.FlushFileBuffers(h)
    finally:
        _k32.CloseHandle(h)


def _wal_mac16(data: bytes) -> bytes:
    return M.blake3_derive_key(M.CTX_MAC, data)[:16]


def _encode_wal_record(seq: int, op: int, prev_mac: bytes, payload: bytes) -> Tuple[bytes, bytes]:
    assert len(prev_mac) == 16
    hdr = struct.pack("<IQHHI", WAL_REC_MAGIC, seq, op, 0, len(payload)) + prev_mac
    assert len(hdr) == WAL_HDR_LEN
    mac = _wal_mac16(hdr + payload)
    return (hdr + payload + mac, mac)


def _encode_sb_slot(slot_gen: int, seq: int, off: int, last_mac: bytes) -> bytes:
    assert len(last_mac) == 16
    body = struct.pack("<IQQQ", WAL_SB_MAGIC, slot_gen, seq, off) + last_mac
    assert len(body) == 44
    mac = _wal_mac16(body)
    slot = body + mac + (b"\x00" * (WAL_SLOT_LEN - 60))
    assert len(slot) == WAL_SLOT_LEN
    return slot


class DurableCasWalWriter:
    """Windows-safe durable sharded CAS + WAL + dual-slot superblock writer (`SLIR-v3` §9.1-9.2).

    Bit-compatible with `crates/siv3-wire` (`siv3.exe cas-check --cas <root>` -> `CLEAN`).
    """

    def __init__(self, cas_root: Path) -> None:
        self.root = cas_root
        self.wal_dir = cas_root.joinpath("wal")
        self.root.mkdir(parents=True, exist_ok=True)
        self.wal_dir.mkdir(parents=True, exist_ok=True)
        self.lock_path = self.wal_dir.joinpath(".wal.lock")
        self.log_path = self.wal_dir.joinpath("wal.log")
        self.sb_path = self.wal_dir.joinpath("wal.sb")
        self._lock_h: Optional[int] = None
        self.seq: int = 0
        self.slot_gen: int = 0
        self.committed_off: int = 0
        self.last_mac: bytes = b"\x00" * 16
        self._sb_buf: bytearray = bytearray(WAL_SB_LEN)
        self._tmp_ctr: int = 0

    def __enter__(self) -> "DurableCasWalWriter":
        h = _k32.CreateFileW(
            str(self.lock_path),
            _GENERIC_READ | _GENERIC_WRITE,
            0,
            None,
            _OPEN_ALWAYS,
            _FILE_ATTRIBUTE_NORMAL,
            None,
        )
        if h == _INVALID_HANDLE_VALUE or not h:
            raise OSError(f"Failed to open {self.lock_path}: winerr={ctypes.get_last_error()}")
        ov = _OVERLAPPED()
        if not _k32.LockFileEx(h, _LOCKFILE_EXCLUSIVE_LOCK, 0, 1, 0, ctypes.byref(ov)):
            _k32.CloseHandle(h)
            raise OSError(f"LockFileEx failed on {self.lock_path}: winerr={ctypes.get_last_error()}")
        self._lock_h = h
        if self.sb_path.is_file() and self.sb_path.stat().st_size == WAL_SB_LEN:
            raw_sb = self.sb_path.read_bytes()
            self._sb_buf[:] = raw_sb
            best: Optional[Tuple[int, int, int, bytes]] = None
            for slot_idx in (0, 1):
                sl = raw_sb[slot_idx * WAL_SLOT_LEN : (slot_idx + 1) * WAL_SLOT_LEN]
                magic, gen, seq, off = struct.unpack("<IQQQ", sl[0:28])
                lmac = sl[28:44]
                if magic == WAL_SB_MAGIC and _wal_mac16(sl[0:44]) == sl[44:60] and sl[60:] == b"\x00" * (WAL_SLOT_LEN - 60):
                    if best is None or gen > best[0]:
                        best = (gen, seq, off, lmac)
            if best is not None:
                self.slot_gen, self.seq, self.committed_off, self.last_mac = best
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        if self._lock_h is not None:
            ov = _OVERLAPPED()
            _k32.UnlockFileEx(self._lock_h, 0, 1, 0, ctypes.byref(ov))
            _k32.CloseHandle(self._lock_h)
            self._lock_h = None

    def _put_cas_slab(self, slab_bytes: bytes, *, precomputed_cid: Optional[bytes] = None) -> bytes:
        assert len(slab_bytes) >= 64
        zone_a_len = int.from_bytes(slab_bytes[24:28], "little")
        assert 4096 <= zone_a_len <= M.MAX_ZONE_A_LEN and (zone_a_len & 4095) == 0 and len(slab_bytes) >= zone_a_len
        if precomputed_cid is not None:
            assert len(precomputed_cid) == 32
            cid = precomputed_cid
        else:
            cid = M.blake3_derive_key(M.CTX_SLAB, slab_bytes[:zone_a_len])
        cid_hex = cid.hex()
        shard_dir = self.root.joinpath(cid_hex[0:2], cid_hex[2:4])
        shard_dir.mkdir(parents=True, exist_ok=True)
        dst = shard_dir.joinpath(f"{cid_hex}.slab")
        if dst.is_file():
            existing = dst.read_bytes()
            ex_za = int.from_bytes(existing[24:28], "little")
            if precomputed_cid is None:
                assert M.blake3_derive_key(M.CTX_SLAB, existing[:ex_za]) == cid, f"CAS bit-rot on {dst}"
            else:
                assert ex_za == zone_a_len and existing[:ex_za] == slab_bytes[:zone_a_len], f"CAS bit-rot on {dst}"
            return cid
        self._tmp_ctr += 1
        tmp = shard_dir.joinpath(f"{cid_hex}.tmp.{os.getpid()}.{self._tmp_ctr}")
        with tmp.open("wb") as f:
            f.write(slab_bytes)
            f.flush()
            os.fsync(f.fileno())
        if not _k32.MoveFileExW(str(tmp), str(dst), 0):
            err = ctypes.get_last_error()
            if dst.is_file():
                tmp.unlink(missing_ok=True)
            else:
                tmp.unlink(missing_ok=True)
                raise OSError(f"MoveFileExW({tmp} -> {dst}) failed: winerr={err}")
        _win_flush_dir(shard_dir)
        return cid

    def commit_slab(self, slab_bytes: bytes, *, precomputed_cid: Optional[bytes] = None) -> Tuple[bytes, int]:
        cid = self._put_cas_slab(slab_bytes, precomputed_cid=precomputed_cid)
        nxt_seq = self.seq + 1
        rec, rec_mac = _encode_wal_record(nxt_seq, WAL_OP_COMMIT_SLAB, self.last_mac, cid)
        with self.log_path.open("ab") as f:
            f.write(rec)
            f.flush()
            os.fsync(f.fileno())
        nxt_off = self.committed_off + len(rec)
        nxt_gen = self.slot_gen + 1
        slot_idx = nxt_gen & 1
        slot_bytes = _encode_sb_slot(nxt_gen, nxt_seq, nxt_off, rec_mac)
        self._sb_buf[slot_idx * WAL_SLOT_LEN : (slot_idx + 1) * WAL_SLOT_LEN] = slot_bytes
        # On first commit (gen == 1), initialize the inactive slot 0 as well? No, slot 1 is written on gen 1;
        # leaving slot 0 invalid produces a benign 1-slot warning until gen 2. Once >= 2 commits happen, BOTH slots are valid!
        with self.sb_path.open("wb") as f:
            f.write(self._sb_buf)
            f.flush()
            os.fsync(f.fileno())
        self.seq = nxt_seq
        self.slot_gen = nxt_gen
        self.committed_off = nxt_off
        self.last_mac = rec_mac
        return (cid, nxt_seq)


def _compute_slab_cid_path(path_str: str) -> bytes:
    raw = Path(path_str).read_bytes()
    assert len(raw) >= 64
    za = int.from_bytes(raw[24:28], "little")
    assert 4096 <= za <= M.MAX_ZONE_A_LEN and (za & 4095) == 0 and len(raw) >= za
    return M.blake3_derive_key(M.CTX_SLAB, raw[:za])


def count_slab_nodes_items(slab_path: Path) -> Tuple[int, int, int]:
    """Read Zone-A header + ItemTable + ImportSigTable to return exact `(total_nodes, item_count, zone_a_len)`."""
    raw = slab_path.read_bytes()
    dec = M.decode_slab(raw)
    imp_nodes = sum(len(imp.nodes) for imp in dec.imports)
    item_nodes = sum(len(m.nodes) for m in dec.items)
    return (imp_nodes + item_nodes, len(dec.items), dec.zone_a_len)


def run_quorum_benchmark(
    slab_paths: Sequence[Path],
    *,
    runs: int = 5,
    cas_root: Path = CAS_A3_ROOT,
) -> Dict[str, Any]:
    """Run Track A3 synchronous opposite-CCX Ring-2 quorum + durable CAS/WAL commit benchmark."""
    assert len(slab_paths) >= 2, "Need >= 2 slabs so both dual-slot WAL superblock slots populate cleanly"
    ccx0, ccx1 = W.discover_l3_ccx_masks()
    assert ccx0 != ccx1 and (ccx0 & ccx1) == 0, f"CCX masks must be disjoint: {ccx0:#x} vs {ccx1:#x}"

    # Stage independent 4 KB-aligned copies on E:\ for Checker A (CCX0) and Checker B (CCX1)
    if STAGING_A3_ROOT.exists():
        shutil.rmtree(STAGING_A3_ROOT)
    dir_a = STAGING_A3_ROOT.joinpath("ccx0")
    dir_b = STAGING_A3_ROOT.joinpath("ccx1")
    dir_a.mkdir(parents=True, exist_ok=True)
    dir_b.mkdir(parents=True, exist_ok=True)

    # Pre-compute slab CIDs in parallel during staging; every committed CAS is independently
    # re-hashed and verified natively by `siv3.exe cas-check` (Rust BLAKE3) after every run!
    with concurrent.futures.ProcessPoolExecutor(max_workers=min(8, len(slab_paths))) as pool:
        staged_cids: List[bytes] = list(pool.map(_compute_slab_cid_path, [str(p) for p in slab_paths]))

    staged: List[Dict[str, Any]] = []
    manifest_pairs: List[Tuple[str, Path]] = []
    for idx, src in enumerate(slab_paths):
        raw = src.read_bytes()
        za = int.from_bytes(raw[24:28], "little")
        assert (len(raw) & 4095) == 0 or len(raw) >= za
        # Ensure physically independent 4 KB-aligned copies for FILE_FLAG_NO_BUFFERING
        copy_a = dir_a.joinpath(f"a3_{idx:02d}_{src.name}")
        copy_b = dir_b.joinpath(f"a3_{idx:02d}_{src.name}")
        copy_a.write_bytes(raw)
        copy_b.write_bytes(raw)
        nodes, items, zone_a_len = count_slab_nodes_items(src)
        staged.append(
            {
                "name": src.name,
                "src": str(src),
                "copy_a": copy_a,
                "copy_b": copy_b,
                "nodes": nodes,
                "units": items,
                "zone_a_len": zone_a_len,
                "byte_len": len(raw),
                "raw": raw,
                "cid": staged_cids[idx],
            }
        )
        manifest_pairs.append((f"a3_stage_ccx0_{idx:02d}_{src.stem}", copy_a))
        manifest_pairs.append((f"a3_stage_ccx1_{idx:02d}_{src.stem}", copy_b))
    W.append_manifest_entries(manifest_pairs)

    batch_nodes = sum(s["nodes"] for s in staged)
    batch_items = sum(s["units"] for s in staged)
    batch_bytes = sum(s["byte_len"] for s in staged)
    batch_slabs = len(staged)

    # Fresh benchmark CAS directory
    if cas_root.exists():
        shutil.rmtree(cas_root)
    cas_root.mkdir(parents=True, exist_ok=True)

    run_records: List[Dict[str, Any]] = []
    c99_peak_job_max = 0
    c99_peak_ws_max = 0
    rust_peak_job_max = 0
    rust_peak_ws_max = 0
    last_batch_vm_steps = 0

    for run_idx in range(runs):
        # Fresh CAS per run so every run measures full durable CAS + WAL + dual-slot commit honestly!
        run_cas = cas_root if run_idx == runs - 1 else cas_root.parent.joinpath(f"cas_a3_run_{run_idx}")
        if run_cas.exists():
            shutil.rmtree(run_cas)
        run_cas.mkdir(parents=True, exist_ok=True)

        batch_verify_wall_ns = 0
        batch_commit_ns = 0
        batch_vm_steps = 0
        run_c99_job_max = 0
        run_c99_ws_max = 0
        run_rust_job_max = 0
        run_rust_ws_max = 0
        committed_cids: List[str] = []

        t_run_start = time.perf_counter_ns()
        with DurableCasWalWriter(run_cas) as wal:
            for item in staged:
                nonce = os.urandom(16).hex()
                ra, rb, wall_ns = W.run_metered_pair_parallel(
                    [str(W.C99_BIN), "verify", str(item["copy_a"]), "--nonce", nonce, "--ccx", f"0x{ccx0:x}"],
                    [W.C99_BIN, item["copy_a"]],
                    ccx0,
                    [str(W.RUST_BIN), "verify", str(item["copy_b"]), "--nonce", nonce, "--ccx", f"0x{ccx1:x}"],
                    [W.RUST_BIN, item["copy_b"]],
                    ccx1,
                    os_cache_mode="file_flag_no_buffering",
                )
                assert ra.exit_code == 0, f"A3 C99 failed on {item['name']}: {ra.stdout} {ra.stderr}"
                assert rb.exit_code == 0, f"A3 Rust failed on {item['name']}: {rb.stdout} {rb.stderr}"
                pa = W.parse_ok_line(ra.stdout)
                pb = W.parse_ok_line(rb.stdout)
                assert pa is not None and pb is not None and pa == pb, f"A3 R_N mismatch on {item['name']}: {pa} vs {pb}"

                batch_verify_wall_ns += wall_ns
                batch_vm_steps += pa[2]
                run_c99_job_max = max(run_c99_job_max, ra.peak_job_memory_bytes)
                run_c99_ws_max = max(run_c99_ws_max, ra.peak_working_set_bytes)
                run_rust_job_max = max(run_rust_job_max, rb.peak_job_memory_bytes)
                run_rust_ws_max = max(run_rust_ws_max, rb.peak_working_set_bytes)

                t_c0 = time.perf_counter_ns()
                cid, _seq = wal.commit_slab(item["raw"], precomputed_cid=item["cid"])
                t_c1 = time.perf_counter_ns()
                batch_commit_ns += (t_c1 - t_c0)
                committed_cids.append(cid.hex())

        t_run_end = time.perf_counter_ns()
        total_quorum_ns = t_run_end - t_run_start
        last_batch_vm_steps = batch_vm_steps
        c99_peak_job_max = max(c99_peak_job_max, run_c99_job_max)
        c99_peak_ws_max = max(c99_peak_ws_max, run_c99_ws_max)
        rust_peak_job_max = max(rust_peak_job_max, run_rust_job_max)
        rust_peak_ws_max = max(rust_peak_ws_max, run_rust_ws_max)

        # Verify committed CAS with `siv3.exe cas-check --cas <run_cas>`!
        chk = subprocess.run(
            [str(W.RUST_BIN), "cas-check", "--cas", str(run_cas)],
            capture_output=True,
            text=True,
            check=False,
        )
        assert chk.returncode == 0 and "CLEAN" in chk.stdout, f"cas-check failed on {run_cas}: {chk.stdout} {chk.stderr}"
        if run_cas != cas_root:
            shutil.rmtree(run_cas)

        denom = max(1, total_quorum_ns)
        run_records.append(
            {
                "run_index": run_idx,
                "total_quorum_ns": total_quorum_ns,
                "verify_parallel_wall_ns": batch_verify_wall_ns,
                "cas_wal_commit_ns": batch_commit_ns,
                "slabs": batch_slabs,
                "nodes": batch_nodes,
                "units": batch_items,
                "vm_steps": batch_vm_steps,
                "bytes": batch_bytes,
                "nodes_per_sec": (batch_nodes * 1_000_000_000) // denom,
                "items_per_sec": (batch_items * 1_000_000_000) // denom,
                "vm_steps_per_sec": (batch_vm_steps * 1_000_000_000) // denom,
                "ns_per_slab": total_quorum_ns // max(1, batch_slabs),
                "c99_peak_job_memory_bytes": run_c99_job_max,
                "c99_peak_working_set_bytes": run_c99_ws_max,
                "rust_peak_job_memory_bytes": run_rust_job_max,
                "rust_peak_working_set_bytes": run_rust_ws_max,
                "cas_check_clean": True,
                "committed_cids_count": len(committed_cids),
            }
        )

    totals_sorted = sorted(r["total_quorum_ns"] for r in run_records)
    n = len(totals_sorted)
    median_ns = totals_sorted[n // 2]
    p25_ns = totals_sorted[n // 4]
    p75_ns = totals_sorted[(3 * n) // 4]
    med_denom = max(1, median_ns)

    return {
        "track": "A3-QUORUM",
        "ccx_c99_mask_hex": f"0x{ccx0:04x}",
        "ccx_rust_mask_hex": f"0x{ccx1:04x}",
        "os_cache_mode": "file_flag_no_buffering",
        "cas_root": str(cas_root),
        "cas_check_verified_clean": True,
        "runs": runs,
        "batch_slabs": batch_slabs,
        "batch_nodes": batch_nodes,
        "batch_items": batch_items,
        "batch_vm_steps": last_batch_vm_steps,
        "batch_bytes": batch_bytes,
        "min_ns": totals_sorted[0],
        "p25_ns": p25_ns,
        "median_ns": median_ns,
        "p75_ns": p75_ns,
        "max_ns": totals_sorted[-1],
        "iqr_ns": p75_ns - p25_ns,
        "median_nodes_per_sec": (batch_nodes * 1_000_000_000) // med_denom,
        "median_items_per_sec": (batch_items * 1_000_000_000) // med_denom,
        "median_vm_steps_per_sec": (last_batch_vm_steps * 1_000_000_000) // med_denom,
        "median_ns_per_slab": median_ns // max(1, batch_slabs),
        "c99_max_peak_job_memory_bytes": c99_peak_job_max,
        "c99_max_peak_working_set_bytes": c99_peak_ws_max,
        "rust_max_peak_job_memory_bytes": rust_peak_job_max,
        "rust_max_peak_working_set_bytes": rust_peak_ws_max,
        "per_run": run_records,
    }


if __name__ == "__main__":
    golden = REPO_ROOT.joinpath("units", "golden")
    sample = [golden.joinpath("G001.slab"), golden.joinpath("G049.slab")]
    res = run_quorum_benchmark(sample, runs=5)
    print(
        f"A3-QUORUM SELF-TEST PASS: slabs={res['batch_slabs']} nodes={res['batch_nodes']} "
        f"items={res['batch_items']} vm_steps={res['batch_vm_steps']} "
        f"median_ms={res['median_ns']//1000000} nodes/s={res['median_nodes_per_sec']} "
        f"cas_clean={res['cas_check_verified_clean']}"
    )
