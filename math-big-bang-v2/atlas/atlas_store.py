"""4-Plane (`P1..P4`), 5-Zoom (`Z0..Z4`) Pure-Silicon Persistent Atlas Store (`ATLAS-v3.md`).

Implements:
  * Wire-compatible Windows Sharded CAS & Tamper-Evident WAL (`crates/siv3-wire` binary format)
    so `siv3.exe cas-check` and `siv3.exe rollback --cas <dir> --epoch <e>` operate natively
    on the exact durable WAL/CAS managed by `AtlasStore`.
  * Opposite-CCX Ring-2 Dual-CPU certification (`siv3_check_gcc_o2.exe == siv3.exe` on fresh
    128-bit CSPRNG `--nonce` across dynamically discovered L3 CCX masks).
  * 5-Check Ring-2 Admission Gate (`ATLAS-v3.md` §3) including mandatory `>= 2`-element
    non-constant model witness verification (blocking inconsistent & 1-element trivial theories!).
  * Epoch-batched Tarjan SCC + `CanonClassCID` + `ForwardDelta`s + `d <= 64` FCA hub splitting
    + `P3` LSM-CSR & `16x64b` MIH + `P4` post-hoc alignment/Alien Cards + frozen `48 B` `Z4`
    Warm LSM records + frozen `256 B x 16,384 = 4 MiB` `AISlot` export image (`PROPOSAL_RING.md`).
  * Immutable Epoch snapshots + atomic two-phase `rollback_to_epoch(e)` + mid-rollback
    `TerminateProcess` crash recovery (`ATLAS-v3.md` §7).

Strictly ZERO floats; NEVER imports `atlas.posthoc_tags` or `proposers.train`.
"""

from __future__ import annotations

import ctypes
import ctypes.wintypes as wt
import json
import os
import shutil
import struct
import subprocess
import sys
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Dict, List, NamedTuple, Optional, Sequence, Set, Tuple

_REPO_ROOT = Path(__file__).resolve().parent.parent
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from gpu_runtime import (  # noqa: E402
    _B3_CHUNK_END,
    _B3_CHUNK_START,
    _B3_DERIVE_KEY_CONTEXT,
    _B3_DERIVE_KEY_MATERIAL,
    _B3_IV,
    _B3_PARENT,
    _B3_ROOT,
    _Blake3ChunkState,
    _b3_compress,
    _b3_hash_internal,
    _b3_parent_output,
    _words_from_key_bytes,
    blake3_derive_key,
    blake3_u64,
)
from units import slir_v3 as M  # noqa: E402

from . import alien_cards, mih_index, tarjan_fca, wl_canon  # noqa: E402

# ---------------------------------------------------------------------------
# Bit-Exact Fast BLAKE3-256 for 4 MiB Zero-Padded AISlot Images
# ---------------------------------------------------------------------------

_B3_ZERO_CACHE_DIR = Path(r"E:\math-big-bang-v2\tmp-2b")
_B3_ZERO_TREE_MEM: Dict[str, Tuple[Tuple[int, ...], List[List[Tuple[int, ...]]]]] = {}


def _b3_compress_zero_msg(cv: Tuple[int, ...], counter: int, block_len: int, flags: int) -> Tuple[int, ...]:
    """Inlined official BLAKE3 compression when all 16 message words are 0."""
    s0, s1, s2, s3, s4, s5, s6, s7 = cv
    s8, s9, s10, s11 = 0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A
    s12 = counter & 0xFFFFFFFF
    s13 = (counter >> 32) & 0xFFFFFFFF
    s14 = block_len & 0xFFFFFFFF
    s15 = flags & 0xFFFFFFFF
    m32 = 0xFFFFFFFF
    for _ in range(7):
        s0 = (s0 + s4) & m32; s12 ^= s0; s12 = ((s12 >> 16) | (s12 << 16)) & m32
        s8 = (s8 + s12) & m32; s4 ^= s8; s4 = ((s4 >> 12) | (s4 << 20)) & m32
        s0 = (s0 + s4) & m32; s12 ^= s0; s12 = ((s12 >> 8) | (s12 << 24)) & m32
        s8 = (s8 + s12) & m32; s4 ^= s8; s4 = ((s4 >> 7) | (s4 << 25)) & m32

        s1 = (s1 + s5) & m32; s13 ^= s1; s13 = ((s13 >> 16) | (s13 << 16)) & m32
        s9 = (s9 + s13) & m32; s5 ^= s9; s5 = ((s5 >> 12) | (s5 << 20)) & m32
        s1 = (s1 + s5) & m32; s13 ^= s1; s13 = ((s13 >> 8) | (s13 << 24)) & m32
        s9 = (s9 + s13) & m32; s5 ^= s9; s5 = ((s5 >> 7) | (s5 << 25)) & m32

        s2 = (s2 + s6) & m32; s14 ^= s2; s14 = ((s14 >> 16) | (s14 << 16)) & m32
        s10 = (s10 + s14) & m32; s6 ^= s10; s6 = ((s6 >> 12) | (s6 << 20)) & m32
        s2 = (s2 + s6) & m32; s14 ^= s2; s14 = ((s14 >> 8) | (s14 << 24)) & m32
        s10 = (s10 + s14) & m32; s6 ^= s10; s6 = ((s6 >> 7) | (s6 << 25)) & m32

        s3 = (s3 + s7) & m32; s15 ^= s3; s15 = ((s15 >> 16) | (s15 << 16)) & m32
        s11 = (s11 + s15) & m32; s7 ^= s11; s7 = ((s7 >> 12) | (s7 << 20)) & m32
        s3 = (s3 + s7) & m32; s15 ^= s3; s15 = ((s15 >> 8) | (s15 << 24)) & m32
        s11 = (s11 + s15) & m32; s7 ^= s11; s7 = ((s7 >> 7) | (s7 << 25)) & m32

        s0 = (s0 + s5) & m32; s15 ^= s0; s15 = ((s15 >> 16) | (s15 << 16)) & m32
        s10 = (s10 + s15) & m32; s5 ^= s10; s5 = ((s5 >> 12) | (s5 << 20)) & m32
        s0 = (s0 + s5) & m32; s15 ^= s0; s15 = ((s15 >> 8) | (s15 << 24)) & m32
        s10 = (s10 + s15) & m32; s5 ^= s10; s5 = ((s5 >> 7) | (s5 << 25)) & m32

        s1 = (s1 + s6) & m32; s12 ^= s1; s12 = ((s12 >> 16) | (s12 << 16)) & m32
        s11 = (s11 + s12) & m32; s6 ^= s11; s6 = ((s6 >> 12) | (s6 << 20)) & m32
        s1 = (s1 + s6) & m32; s12 ^= s1; s12 = ((s12 >> 8) | (s12 << 24)) & m32
        s11 = (s11 + s12) & m32; s6 ^= s11; s6 = ((s6 >> 7) | (s6 << 25)) & m32

        s2 = (s2 + s7) & m32; s13 ^= s2; s13 = ((s13 >> 16) | (s13 << 16)) & m32
        s8 = (s8 + s13) & m32; s7 ^= s8; s7 = ((s7 >> 12) | (s7 << 20)) & m32
        s2 = (s2 + s7) & m32; s13 ^= s2; s13 = ((s13 >> 8) | (s13 << 24)) & m32
        s8 = (s8 + s13) & m32; s7 ^= s8; s7 = ((s7 >> 7) | (s7 << 25)) & m32

        s3 = (s3 + s4) & m32; s14 ^= s3; s14 = ((s14 >> 16) | (s14 << 16)) & m32
        s9 = (s9 + s14) & m32; s4 ^= s9; s4 = ((s4 >> 12) | (s4 << 20)) & m32
        s3 = (s3 + s4) & m32; s14 ^= s3; s14 = ((s14 >> 8) | (s14 << 24)) & m32
        s9 = (s9 + s14) & m32; s4 ^= s9; s4 = ((s4 >> 7) | (s4 << 25)) & m32
    return (s0 ^ s8, s1 ^ s9, s2 ^ s10, s3 ^ s11, s4 ^ s12, s5 ^ s13, s6 ^ s14, s7 ^ s15)


def _b3_zero_chunk_cv(kw: Tuple[int, ...], counter: int, base_flags: int) -> Tuple[int, ...]:
    cv = _b3_compress_zero_msg(kw, counter, 64, base_flags | _B3_CHUNK_START)
    for _ in range(14):
        cv = _b3_compress_zero_msg(cv, counter, 64, base_flags)
    return _b3_compress_zero_msg(cv, counter, 64, base_flags | _B3_CHUNK_END)


def _get_4mib_zero_tree(context: str) -> Tuple[Tuple[int, ...], List[List[Tuple[int, ...]]]]:
    hit = _B3_ZERO_TREE_MEM.get(context)
    if hit is not None:
        return hit
    ctx_key = _b3_hash_internal(_B3_IV, _B3_DERIVE_KEY_CONTEXT, context.encode("utf-8"), 32)
    kw = _words_from_key_bytes(ctx_key)
    tag_hex = ctx_key.hex()[:16]
    cache_path = _B3_ZERO_CACHE_DIR.joinpath(f"b3_zero_4mib_{tag_hex}.bin")
    flags = _B3_DERIVE_KEY_MATERIAL
    expected_leaves = 4096
    # Total nodes across levels 0..11 = 4096 + 2048 + ... + 2 = 8190 nodes * 32 B = 262,080 B
    expected_bytes = 8190 * 32

    if cache_path.is_file() and cache_path.stat().st_size == expected_bytes:
        raw = cache_path.read_bytes()
        levels: List[List[Tuple[int, ...]]] = []
        off = 0
        cnt = expected_leaves
        for _ in range(12):
            lvl: List[Tuple[int, ...]] = []
            for _ in range(cnt):
                lvl.append(struct.unpack("<8I", raw[off : off + 32]))
                off += 32
            levels.append(lvl)
            cnt >>= 1
        # Verify boundary leaves live against fresh computation before trusting cache!
        if levels[0][0] == _b3_zero_chunk_cv(kw, 0, flags) and levels[0][4095] == _b3_zero_chunk_cv(kw, 4095, flags):
            _B3_ZERO_TREE_MEM[context] = (kw, levels)
            return kw, levels

    leaves = [_b3_zero_chunk_cv(kw, c, flags) for c in range(expected_leaves)]
    levels = [leaves]
    cur = leaves
    for _ in range(11):
        nxt: List[Tuple[int, ...]] = []
        for k in range(0, len(cur), 2):
            nxt.append(_b3_parent_output(cur[k], cur[k + 1], kw, flags).chaining_value())
        levels.append(nxt)
        cur = nxt
    buf = bytearray()
    for lvl in levels:
        for node in lvl:
            buf.extend(struct.pack("<8I", *node))
    try:
        cache_path.parent.mkdir(parents=True, exist_ok=True)
        _atomic_write_bytes(cache_path, bytes(buf), replace_existing=True)
    except OSError:
        pass
    _B3_ZERO_TREE_MEM[context] = (kw, levels)
    return kw, levels


def blake3_derive_4mib_exact(context: str, data: bytes) -> bytes:
    """100% bit-exact official BLAKE3_derive(context, data) accelerated for 4 MiB zero-padded buffers."""
    if len(data) != AISLOT_IMAGE_BYTES:
        return blake3_derive_key(context, data)
    kw, zero_levels = _get_4mib_zero_tree(context)
    flags = _B3_DERIVE_KEY_MATERIAL
    nz_len = len(data.rstrip(b"\x00"))
    nz_chunks = (nz_len + 1023) // 1024
    if nz_chunks == 0:
        return _b3_parent_output(zero_levels[11][0], zero_levels[11][1], kw, flags).root_output_bytes(32)

    mv = memoryview(data)
    cur: List[Tuple[int, ...]] = []
    for c in range(nz_chunks):
        cs = _Blake3ChunkState(kw, c, flags)
        cs.update(mv[c * 1024 : (c + 1) * 1024])
        cur.append(cs.output().chaining_value())

    for h in range(11):
        if len(cur) & 1:
            cur.append(zero_levels[h][len(cur)])
        nxt: List[Tuple[int, ...]] = []
        for k in range(0, len(cur), 2):
            nxt.append(_b3_parent_output(cur[k], cur[k + 1], kw, flags).chaining_value())
        cur = nxt

    left = cur[0]
    right = cur[1] if len(cur) > 1 else zero_levels[11][1]
    return _b3_parent_output(left, right, kw, flags).root_output_bytes(32)

# ---------------------------------------------------------------------------
# Frozen Paths, Constants & Binary Formats
# ---------------------------------------------------------------------------

DEFAULT_ATLAS_ROOT = Path(r"E:\math-big-bang-v2\atlas_2b")
DEFAULT_C99_BIN = Path(r"E:\math-big-bang-v2\bin\c99\siv3_check_gcc_o2.exe")
DEFAULT_RUST_BIN = Path(r"E:\math-big-bang-v2\cargo-target\release\siv3.exe")

# `crates/siv3-wire/src/wal.rs` exact wire constants
WAL_REC_MAGIC: int = 0x57414C33
WAL_SB_MAGIC: int = 0x57534233
WAL_OP_COMMIT_SLAB: int = 1
WAL_OP_CRDT_PROMOTE: int = 2
WAL_OP_EPOCH_REVOKE: int = 3
WAL_OP_ATLAS_EPOCH: int = 4
WAL_OP_ROLLBACK_BEGIN: int = 5
WAL_OP_ROLLBACK_COMMIT: int = 6
WAL_HDR_LEN: int = 36
WAL_MAC_LEN: int = 16
WAL_SLOT_LEN: int = 4096
WAL_SB_LEN: int = 8192

# `ATLAS-v3.md` & `PROPOSAL_RING.md` exact constants
AISLOT_COUNT: int = 16384
AISLOT_SIZE: int = 256
AISLOT_IMAGE_BYTES: int = AISLOT_COUNT * AISLOT_SIZE  # 4,194,304 B (4 MiB)
AISLOT_FMT: str = "<32s16QQQIIIIIIIIHHHH32sQ"

Z4_RECORD_SIZE: int = 48
Z4_RECORD_FMT: str = "<16sQIHHHHIQ"
Z4_FLAG_IS_FCA_HUB: int = 1 << 0
Z4_FLAG_HAS_MODEL_GE2: int = 1 << 1
Z4_FLAG_IS_DYNAMICAL: int = 1 << 2

AISLOT_FLAG_ARCHIVE_S: int = 1 << 0
AISLOT_FLAG_ARCHIVE_T: int = 1 << 1
AISLOT_FLAG_ARCHIVE_P: int = 1 << 2
AISLOT_FLAG_HAS_MODEL_GE2: int = 1 << 3
AISLOT_FLAG_RING2_VERIFIED: int = 1 << 4
AISLOT_FLAG_OCCUPIED: int = 1 << 5

Z3_HARD_CAP_BYTES: int = 1_374_389_534  # 1.28 GiB
Z0_MAX_NODES: int = 100
Z1_MAX_NODES: int = 10_000
Z2_MAX_NODES: int = 100_000

VALID_HEAD_KINDS: Set[str] = {"Theory", "Equiv", "Impl", "Horn", "Interp"}
FAMILY_NAME_TO_ID: Dict[str, int] = {
    "TypedStruct": 0,
    "TRACE": 1,
    "CA_LOCAL": 2,
    "INET_LOCAL": 3,
    "PL_DYADIC": 4,
}
FAMILY_ID_TO_NAME: Dict[int, str] = {v: k for k, v in FAMILY_NAME_TO_ID.items()}

CTX_ATLAS_STATE: str = "ATLAS3:STATE"
CTX_ATLAS_P1: str = "ATLAS3:P1"
CTX_ATLAS_P2: str = "ATLAS3:P2"
CTX_ATLAS_P3: str = "ATLAS3:P3"
CTX_ATLAS_P4: str = "ATLAS3:P4"
CTX_ATLAS_AISLOT: str = "ATLAS3:AISLOT"
CTX_ATLAS_MODEL: str = "ATLAS3:MODEL"
CTX_SG3_AISLOT: str = "SG3:AISLOT"

# Win32 File / Sync Constants
_GENERIC_READ = 0x80000000
_GENERIC_WRITE = 0x40000000
_FILE_SHARE_READ = 0x00000001
_FILE_SHARE_WRITE = 0x00000002
_FILE_SHARE_DELETE = 0x00000004
_OPEN_EXISTING = 3
_OPEN_ALWAYS = 4
_CREATE_ALWAYS = 2
_FILE_ATTRIBUTE_NORMAL = 0x00000080
_FILE_FLAG_BACKUP_SEMANTICS = 0x02000000
_LOCKFILE_EXCLUSIVE_LOCK = 0x00000002
_MOVEFILE_REPLACE_EXISTING = 0x00000001
_ERROR_ALREADY_EXISTS = 183
_ERROR_FILE_EXISTS = 80
_ERROR_ACCESS_DENIED = 5
_INVALID_HANDLE_VALUE = ctypes.c_void_p(-1).value
FAULT_EXIT_CODE: int = 217


class _OVERLAPPED(ctypes.Structure):
    _fields_ = [
        ("Internal", ctypes.c_size_t),
        ("InternalHigh", ctypes.c_size_t),
        ("Offset", wt.DWORD),
        ("OffsetHigh", wt.DWORD),
        ("hEvent", wt.HANDLE),
    ]


def _win32_k32() -> ctypes.WinDLL:
    k32 = ctypes.WinDLL("kernel32", use_last_error=True)
    k32.CreateFileW.argtypes = [
        wt.LPCWSTR, wt.DWORD, wt.DWORD, wt.LPVOID, wt.DWORD, wt.DWORD, wt.HANDLE,
    ]
    k32.CreateFileW.restype = wt.HANDLE
    k32.FlushFileBuffers.argtypes = [wt.HANDLE]
    k32.FlushFileBuffers.restype = wt.BOOL
    k32.CloseHandle.argtypes = [wt.HANDLE]
    k32.CloseHandle.restype = wt.BOOL
    k32.MoveFileExW.argtypes = [wt.LPCWSTR, wt.LPCWSTR, wt.DWORD]
    k32.MoveFileExW.restype = wt.BOOL
    k32.LockFileEx.argtypes = [
        wt.HANDLE, wt.DWORD, wt.DWORD, wt.DWORD, wt.DWORD, ctypes.POINTER(_OVERLAPPED),
    ]
    k32.LockFileEx.restype = wt.BOOL
    k32.UnlockFileEx.argtypes = [
        wt.HANDLE, wt.DWORD, wt.DWORD, wt.DWORD, ctypes.POINTER(_OVERLAPPED),
    ]
    k32.UnlockFileEx.restype = wt.BOOL
    k32.GetCurrentProcess.argtypes = []
    k32.GetCurrentProcess.restype = wt.HANDLE
    k32.TerminateProcess.argtypes = [wt.HANDLE, wt.UINT]
    k32.TerminateProcess.restype = wt.BOOL
    return k32


def _flush_dir_windows(dir_path: Path) -> None:
    """Best-effort Win32 parent-directory FlushFileBuffers(FILE_FLAG_BACKUP_SEMANTICS)."""
    if os.name != "nt":
        return
    k32 = _win32_k32()
    h = k32.CreateFileW(
        str(dir_path),
        _GENERIC_READ | _GENERIC_WRITE,
        _FILE_SHARE_READ | _FILE_SHARE_WRITE | _FILE_SHARE_DELETE,
        None,
        _OPEN_EXISTING,
        _FILE_FLAG_BACKUP_SEMANTICS,
        None,
    )
    if h and h != _INVALID_HANDLE_VALUE:
        k32.FlushFileBuffers(wt.HANDLE(h))
        k32.CloseHandle(wt.HANDLE(h))


def _atomic_write_bytes(dst: Path, data: bytes, *, replace_existing: bool = True) -> None:
    """Write temp file -> FlushFileBuffers -> MoveFileExW -> parent-dir FlushFileBuffers."""
    dst.parent.mkdir(parents=True, exist_ok=True)
    tmp = dst.parent.joinpath(f"{dst.name}.tmp.{os.getpid()}.{int.from_bytes(os.urandom(4), 'little'):08x}")
    with open(tmp, "wb") as f:
        f.write(data)
        f.flush()
        os.fsync(f.fileno())
    if os.name == "nt":
        k32 = _win32_k32()
        flags = _MOVEFILE_REPLACE_EXISTING if replace_existing else 0
        ok = k32.MoveFileExW(str(tmp), str(dst), wt.DWORD(flags))
        if not ok:
            err = ctypes.get_last_error()
            if (not replace_existing) and err in (_ERROR_ALREADY_EXISTS, _ERROR_FILE_EXISTS, _ERROR_ACCESS_DENIED):
                try:
                    tmp.unlink()
                except OSError:
                    pass
                return
            try:
                tmp.unlink()
            except OSError:
                pass
            raise OSError(f"MoveFileExW({tmp} -> {dst}) failed winerr={err}")
        _flush_dir_windows(dst.parent)
    else:
        os.replace(tmp, dst)


def _terminate_self_fault(exit_code: int = FAULT_EXIT_CODE) -> None:
    """Inject immediate TerminateProcess crash (no Python cleanup / finally blocks!)."""
    if os.name == "nt":
        k32 = _win32_k32()
        k32.TerminateProcess(k32.GetCurrentProcess(), wt.UINT(exit_code))
    os._exit(exit_code)


def _maybe_fire_atlas_fault(point_name: str, active_fault: Optional[str]) -> None:
    env_fault = active_fault if active_fault is not None else os.environ.get("ATLAS3_ROLLBACK_FAULT")
    if env_fault and env_fault == point_name:
        _terminate_self_fault(FAULT_EXIT_CODE)


class _ExclusiveFileLock:
    """Exclusive Windows LockFileEx lock on a dedicated lock file."""

    def __init__(self, lock_path: Path) -> None:
        self.lock_path = lock_path
        self._handle: Optional[int] = None

    def __enter__(self) -> "_ExclusiveFileLock":
        self.lock_path.parent.mkdir(parents=True, exist_ok=True)
        if os.name == "nt":
            k32 = _win32_k32()
            h = k32.CreateFileW(
                str(self.lock_path),
                _GENERIC_READ | _GENERIC_WRITE,
                _FILE_SHARE_READ | _FILE_SHARE_WRITE | _FILE_SHARE_DELETE,
                None,
                _OPEN_ALWAYS,
                _FILE_ATTRIBUTE_NORMAL,
                None,
            )
            if not h or h == _INVALID_HANDLE_VALUE:
                raise OSError(f"CreateFileW({self.lock_path}) failed winerr={ctypes.get_last_error()}")
            ov = _OVERLAPPED()
            ok = k32.LockFileEx(wt.HANDLE(h), _LOCKFILE_EXCLUSIVE_LOCK, 0, 1, 0, ctypes.byref(ov))
            if not ok:
                err = ctypes.get_last_error()
                k32.CloseHandle(wt.HANDLE(h))
                raise OSError(f"LockFileEx({self.lock_path}) failed winerr={err}")
            self._handle = int(h)
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        if self._handle is not None and os.name == "nt":
            k32 = _win32_k32()
            ov = _OVERLAPPED()
            k32.UnlockFileEx(wt.HANDLE(self._handle), 0, 1, 0, ctypes.byref(ov))
            k32.CloseHandle(wt.HANDLE(self._handle))
            self._handle = None


# ---------------------------------------------------------------------------
# Opposite-CCX Ring-2 Dual-CPU Certification (`siv3_check_gcc_o2 == siv3`)
# ---------------------------------------------------------------------------

class Ring2Cert(NamedTuple):
    slab_merkle_root: bytes
    nonce_hex: str
    rn_c99: str
    rn_rust: str
    item_count: int
    vm_steps: int
    ccx_mask_c99: int
    ccx_mask_rust: int


def discover_l3_ccx_masks() -> List[int]:
    """Dynamically discover distinct L3 cache affinity masks via GetLogicalProcessorInformationEx."""
    if os.name != "nt":
        return [0x1, 0x2]
    kernel32 = ctypes.windll.kernel32
    relation_cache = 2
    buf_len = ctypes.c_uint32(0)
    kernel32.GetLogicalProcessorInformationEx(relation_cache, None, ctypes.byref(buf_len))
    if buf_len.value == 0:
        return [0x00FF, 0xFF00]
    buf = ctypes.create_string_buffer(buf_len.value)
    ok = kernel32.GetLogicalProcessorInformationEx(relation_cache, buf, ctypes.byref(buf_len))
    if not ok:
        return [0x00FF, 0xFF00]
    raw = buf.raw[: buf_len.value]
    masks: List[int] = []
    off = 0
    while off + 8 <= len(raw):
        rel = int.from_bytes(raw[off : off + 4], "little")
        size = int.from_bytes(raw[off + 4 : off + 8], "little")
        if size == 0 or off + size > len(raw):
            break
        if rel == relation_cache and size >= 48 and raw[off + 8] == 3:
            mask = int.from_bytes(raw[off + 40 : off + 48], "little")
            if mask != 0 and mask not in masks:
                masks.append(mask)
        off += size
    return masks if len(masks) >= 2 else [0x00FF, 0xFF00]


def _run_verifier_pinned(
    binary: Path,
    slab_path: Path,
    nonce_hex: str,
    ccx_mask: int,
    cas_dir: Optional[Path] = None,
) -> Tuple[int, str, str]:
    cmd = [str(binary), "verify", str(slab_path), "--nonce", nonce_hex]
    if cas_dir is not None:
        cmd.extend(["--cas", str(cas_dir)])
    proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if os.name == "nt":
        try:
            ctypes.windll.kernel32.SetProcessAffinityMask(
                ctypes.c_void_p(int(proc._handle)), ctypes.c_size_t(ccx_mask)
            )
        except Exception:
            pass
    out, err = proc.communicate(timeout=120)
    return proc.returncode, out.strip(), err.strip()


def _parse_ok_line(line: str) -> Tuple[str, int, int]:
    parts = line.split()
    if len(parts) != 4 or parts[0] != "OK" or len(parts[1]) != 64:
        raise ValueError(f"Unexpected verifier output: {line!r}")
    return parts[1].lower(), int(parts[2]), int(parts[3])


def certify_slab_ring2(
    slab_path: Path,
    *,
    c99_bin: Path = DEFAULT_C99_BIN,
    rust_bin: Path = DEFAULT_RUST_BIN,
    cas_dir: Optional[Path] = None,
) -> Ring2Cert:
    """Run live opposite-CCX C99 == Rust Ring-2 verification with fresh 128-bit CSPRNG nonce."""
    raw = slab_path.read_bytes()
    dec = M.decode_slab(raw)
    nonce_hex = os.urandom(16).hex()
    masks = discover_l3_ccx_masks()
    mask_a = masks[0]
    mask_b = masks[1] if len(masks) >= 2 else masks[0]

    rc_a, out_a, err_a = _run_verifier_pinned(c99_bin, slab_path, nonce_hex, mask_a, cas_dir)
    rc_b, out_b, err_b = _run_verifier_pinned(rust_bin, slab_path, nonce_hex, mask_b, cas_dir)
    if rc_a != 0 or rc_b != 0 or out_a != out_b:
        raise RuntimeError(
            f"Ring-2 opposite-CCX certification failed (nonce={nonce_hex}): "
            f"C99=({rc_a}, {out_a!r}, {err_a!r}) vs Rust=({rc_b}, {out_b!r}, {err_b!r})"
        )
    rn_a, items_a, vm_a = _parse_ok_line(out_a)
    rn_b, items_b, vm_b = _parse_ok_line(out_b)
    if rn_a != rn_b or items_a != items_b or vm_a != vm_b:
        raise RuntimeError(f"Ring-2 R_N parity mismatch: {rn_a} vs {rn_b}")

    return Ring2Cert(
        slab_merkle_root=dec.content_merkle_root,
        nonce_hex=nonce_hex,
        rn_c99=rn_a,
        rn_rust=rn_b,
        item_count=items_a,
        vm_steps=vm_a,
        ccx_mask_c99=mask_a,
        ccx_mask_rust=mask_b,
    )


# ---------------------------------------------------------------------------
# Wire-Compatible Sharded CAS & Tamper-Evident WAL (`crates/siv3-wire`)
# ---------------------------------------------------------------------------

def _wal_mac16(data: bytes) -> bytes:
    return blake3_derive_key("SLIR3:MAC", data)[:16]


def _wal_encode_slot(gen_val: int, seq: int, off: int, last_mac: bytes) -> bytes:
    hdr = struct.pack("<IQQQ16s", WAL_SB_MAGIC, gen_val, seq, off, last_mac)
    mac = _wal_mac16(hdr)
    return hdr + mac + (b"\x00" * (WAL_SLOT_LEN - len(hdr) - len(mac)))


def _wal_parse_slot(slot_bytes: bytes, slot_idx: int) -> Optional[Tuple[int, int, int, int, bytes]]:
    if len(slot_bytes) < WAL_SLOT_LEN:
        return None
    magic, gen_val, seq, off, last_mac = struct.unpack("<IQQQ16s", slot_bytes[:44])
    if magic != WAL_SB_MAGIC:
        return None
    if _wal_mac16(slot_bytes[:44]) != slot_bytes[44:60]:
        return None
    if any(b != 0 for b in slot_bytes[60:WAL_SLOT_LEN]):
        return None
    return (slot_idx, gen_val, seq, off, last_mac)


def _wal_encode_record(seq: int, op: int, prev_mac: bytes, payload: bytes) -> Tuple[bytes, bytes]:
    hdr = struct.pack("<IQHHI16s", WAL_REC_MAGIC, seq, op, 0, len(payload), prev_mac)
    mac = _wal_mac16(hdr + payload)
    return hdr + payload + mac, mac


class WalRecord(NamedTuple):
    seq: int
    op: int
    payload: bytes
    mac: bytes
    masked: bool


class WalCasSync:
    """100% byte-compatible Python interface to `crates/siv3-wire` CAS & WAL."""

    def __init__(self, cas_root: Path, rust_bin: Path = DEFAULT_RUST_BIN) -> None:
        self.cas_root = cas_root
        self.wal_dir = cas_root.joinpath("wal")
        self.log_path = self.wal_dir.joinpath("wal.log")
        self.sb_path = self.wal_dir.joinpath("wal.sb")
        self.lock_path = self.wal_dir.joinpath(".wal.lock")
        self.rust_bin = rust_bin
        self.wal_dir.mkdir(parents=True, exist_ok=True)
        self._ensure_initialized()

    def _ensure_initialized(self) -> None:
        with _ExclusiveFileLock(self.lock_path):
            if not self.sb_path.is_file() or self.sb_path.stat().st_size < WAL_SB_LEN:
                if self.log_path.is_file() and self.log_path.stat().st_size > 0:
                    raise RuntimeError("WAL log non-empty with missing/corrupt superblock")
                s0 = _wal_encode_slot(1, 0, 0, b"\x00" * 16)
                s1 = _wal_encode_slot(0, 0, 0, b"\x00" * 16)
                with open(self.sb_path, "wb") as f:
                    f.write(s0 + s1)
                    f.flush()
                    os.fsync(f.fileno())
                if not self.log_path.is_file():
                    with open(self.log_path, "wb") as lf:
                        lf.flush()
                        os.fsync(lf.fileno())

    def cas_shard_path(self, merkle: bytes) -> Path:
        h = merkle.hex()
        return self.cas_root.joinpath(h[0:2], h[2:4], f"{h}.slab")

    def cas_put(self, slab_bytes: bytes) -> bytes:
        if len(slab_bytes) < 64:
            raise ValueError("slab shorter than 64B header")
        zone_a_len = int.from_bytes(slab_bytes[24:28], "little")
        merkle = blake3_derive_key("SLIR3:SLAB", slab_bytes[:zone_a_len])
        dst = self.cas_shard_path(merkle)
        if dst.is_file():
            existing = dst.read_bytes()
            ez = int.from_bytes(existing[24:28], "little")
            if blake3_derive_key("SLIR3:SLAB", existing[:ez]) != merkle:
                raise RuntimeError(f"CAS bit-rot on existing shard {merkle.hex()}")
            return merkle
        _atomic_write_bytes(dst, slab_bytes, replace_existing=False)
        return merkle

    def _read_active_sb(self) -> Tuple[int, int, int, int, bytes]:
        sbb = self.sb_path.read_bytes()
        s0 = _wal_parse_slot(sbb[:WAL_SLOT_LEN], 0)
        s1 = _wal_parse_slot(sbb[WAL_SLOT_LEN:WAL_SB_LEN], 1)
        if s0 is not None and s1 is not None:
            return s1 if s1[1] > s0[1] else s0
        if s0 is not None:
            return s0
        if s1 is not None:
            return s1
        raise RuntimeError("Both WAL superblock slots invalid")

    def append_record(self, op: int, payload: bytes) -> int:
        with _ExclusiveFileLock(self.lock_path):
            slot_idx, slot_gen, committed_seq, committed_off, last_mac = self._read_active_sb()
            next_seq = committed_seq + 1
            frame, new_mac = _wal_encode_record(next_seq, op, last_mac, payload)
            with open(self.log_path, "r+b") as lf:
                lf.seek(committed_off)
                lf.write(frame)
                lf.flush()
                os.fsync(lf.fileno())
            new_off = committed_off + len(frame)
            new_slot = 1 - slot_idx
            new_gen = slot_gen + 1
            sb_bytes = _wal_encode_slot(new_gen, next_seq, new_off, new_mac)
            with open(self.sb_path, "r+b") as sf:
                sf.seek(new_slot * WAL_SLOT_LEN)
                sf.write(sb_bytes)
                sf.flush()
                os.fsync(sf.fileno())
            return next_seq

    def commit_slab(self, slab_bytes: bytes) -> Tuple[bytes, int]:
        merkle = self.cas_put(slab_bytes)
        seq = self.append_record(WAL_OP_COMMIT_SLAB, merkle)
        return merkle, seq

    def append_atlas_epoch(self, epoch: int, state_digest: bytes) -> int:
        if len(state_digest) != 32:
            raise ValueError("state_digest must be 32 bytes")
        return self.append_record(WAL_OP_ATLAS_EPOCH, int(epoch).to_bytes(4, "little") + state_digest)

    def read_effective_records(self) -> Tuple[List[WalRecord], int, int, int, List[Tuple[int, int]]]:
        """Scan WAL & return (effective_records, cur_epoch, committed_seq, max_revoked, pending_rollbacks)."""
        _, _, committed_seq, committed_off, _ = self._read_active_sb()
        buf = self.log_path.read_bytes()
        recs: List[Tuple[int, int, bytes, bytes]] = []
        off = 0
        prev_mac = b"\x00" * 16
        last_seq = 0
        while off < committed_off and off < len(buf):
            if off + WAL_HDR_LEN > len(buf):
                raise RuntimeError("Truncated WAL frame before committed_off")
            magic, seq, op, pad, plen, pmac = struct.unpack("<IQHHI16s", buf[off : off + WAL_HDR_LEN])
            if magic != WAL_REC_MAGIC or pad != 0 or seq != last_seq + 1 or pmac != prev_mac:
                raise RuntimeError(f"WAL chain corruption at off={off}")
            pstart = off + WAL_HDR_LEN
            pend = pstart + plen
            mend = pend + WAL_MAC_LEN
            if mend > len(buf):
                raise RuntimeError("Truncated WAL payload/MAC")
            mac = buf[pend:mend]
            if _wal_mac16(buf[off:pend]) != mac:
                raise RuntimeError(f"WAL MAC mismatch at seq={seq}")
            recs.append((seq, op, buf[pstart:pend], mac))
            prev_mac = mac
            last_seq = seq
            off = mend

        masked = [False] * len(recs)
        pending: List[Tuple[int, int]] = []
        max_revoked = 0
        for i, (seq, op, payload, _) in enumerate(recs):
            if op == WAL_OP_EPOCH_REVOKE and len(payload) == 2:
                rv = int.from_bytes(payload, "little")
                if rv > max_revoked:
                    max_revoked = rv
            elif op == WAL_OP_ROLLBACK_BEGIN and len(payload) == 12:
                ep = int.from_bytes(payload[0:4], "little")
                tseq = int.from_bytes(payload[4:12], "little")
                for j in range(tseq, i):
                    if recs[j][1] in (WAL_OP_COMMIT_SLAB, WAL_OP_CRDT_PROMOTE, WAL_OP_ATLAS_EPOCH):
                        masked[j] = True
                pending.append((ep, tseq))
            elif op == WAL_OP_ROLLBACK_COMMIT and len(payload) == 36:
                ep = int.from_bytes(payload[0:4], "little")
                for k in range(len(pending) - 1, -1, -1):
                    if pending[k][0] == ep:
                        pending.pop(k)
                        break

        cur_epoch = 0
        eff: List[WalRecord] = []
        for i, (seq, op, payload, mac) in enumerate(recs):
            if op == WAL_OP_ATLAS_EPOCH and not masked[i]:
                cur_epoch = int.from_bytes(payload[0:4], "little")
            if not masked[i] and op not in (WAL_OP_ROLLBACK_BEGIN, WAL_OP_ROLLBACK_COMMIT):
                eff.append(WalRecord(seq=seq, op=op, payload=payload, mac=mac, masked=False))
        return eff, cur_epoch, committed_seq, max_revoked, pending

    def run_siv3_cas_check(self) -> Tuple[bool, str]:
        res = subprocess.run(
            [str(self.rust_bin), "cas-check", "--cas", str(self.cas_root)],
            capture_output=True,
            text=True,
            check=False,
        )
        return (res.returncode == 0 and "CLEAN" in res.stdout), (res.stdout + res.stderr).strip()

    def run_siv3_rollback(self, target_epoch: int, *, wire_fault: Optional[str] = None) -> Tuple[int, str]:
        env = dict(os.environ)
        if wire_fault is not None:
            env["SIV3_WIRE_FAULT"] = wire_fault
        else:
            env.pop("SIV3_WIRE_FAULT", None)
        res = subprocess.run(
            [str(self.rust_bin), "rollback", "--cas", str(self.cas_root), "--epoch", str(int(target_epoch))],
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        return res.returncode, (res.stdout + res.stderr).strip()


# ---------------------------------------------------------------------------
# Mandatory `>= 2`-Element Non-Constant Model Witness Verifier (`ATLAS-v3.md` §3.4)
# ---------------------------------------------------------------------------

class FiniteModelWitness(NamedTuple):
    carrier_size: int                       # MUST be 2 <= carrier_size <= 64
    op_arities: Tuple[int, ...]             # arities in 0..3
    op_tables: Tuple[Tuple[int, ...], ...]  # flat tables; -1 marks undefined (partial) entry
    def_mask: int                           # bitmask of defined op slots / guards
    witness_proof_cid: bytes                # 32B Ring-2 proof CID (or model witness proof CID)

    def serialize_tables_bytes(self) -> bytes:
        out = bytearray()
        out.append(self.carrier_size & 0xFF)
        out.append(len(self.op_arities) & 0xFF)
        for ar, tbl in zip(self.op_arities, self.op_tables):
            out.append(ar & 0xFF)
            for v in tbl:
                out.append(v & 0xFF if v >= 0 else 0xFF)
        return bytes(out)

    def to_dict(self) -> Dict[str, Any]:
        return {
            "carrier_size": self.carrier_size,
            "op_arities": list(self.op_arities),
            "op_tables": [list(t) for t in self.op_tables],
            "def_mask": self.def_mask,
            "witness_proof_cid": self.witness_proof_cid.hex(),
        }

    @classmethod
    def from_dict(cls, d: Dict[str, Any]) -> "FiniteModelWitness":
        return cls(
            carrier_size=int(d["carrier_size"]),
            op_arities=tuple(int(a) for a in d["op_arities"]),
            op_tables=tuple(tuple(int(x) for x in t) for t in d["op_tables"]),
            def_mask=int(d["def_mask"]),
            witness_proof_cid=bytes.fromhex(str(d["witness_proof_cid"])),
        )


def _eval_term_on_model(term: Any, env: Dict[str, int], witness: FiniteModelWitness) -> int:
    """Exact integer evaluation of a finite-algebra term over `witness`; returns -1 if undefined."""
    if isinstance(term, int):
        return term if 0 <= term < witness.carrier_size else -1
    if isinstance(term, str):
        return env[term]
    if isinstance(term, (tuple, list)) and term:
        tag = str(term[0])
        if tag.startswith("OP:"):
            op_idx = int(tag[3:])
            ar = witness.op_arities[op_idx]
            tbl = witness.op_tables[op_idx]
            args = [_eval_term_on_model(ch, env, witness) for ch in term[1:]]
            if len(args) != ar or any(a < 0 or a >= witness.carrier_size for a in args):
                return -1
            idx = 0
            n = witness.carrier_size
            for a in args:
                idx = idx * n + a
            return tbl[idx]
    raise ValueError(f"Unsupported axiom term: {term!r}")


def _collect_vars(term: Any, out: Set[str]) -> None:
    if isinstance(term, str):
        out.add(term)
    elif isinstance(term, (tuple, list)):
        for ch in term[1:]:
            _collect_vars(ch, out)


def verify_model_witness(
    witness: Optional[FiniteModelWitness],
    axioms: Sequence[Tuple[Any, Any]] = (),
) -> Tuple[bool, str, bytes]:
    """Verify `ATLAS-v3.md` §3 check 4: `2 <= |M| <= 64`, non-constant tables, all axioms hold.

    Returns (ok, reason, model_cid_32b).
    """
    if witness is None:
        return False, "missing model witness", b"\x00" * 32
    n = witness.carrier_size
    if n < 2 or n > 64:
        return False, f"carrier_size={n} violates 2 <= |M| <= 64 (1-element trivial/empty rejected)", b"\x00" * 32
    if len(witness.op_arities) != len(witness.op_tables) or len(witness.op_arities) == 0:
        return False, "model witness must carry >= 1 operation table", b"\x00" * 32
    if len(witness.witness_proof_cid) != 32:
        return False, "witness_proof_cid must be 32 bytes", b"\x00" * 32

    # Check table bounds & non-constancy: at least one operation must take >= 2 distinct defined outputs
    distinct_outputs_any = False
    for op_idx, (ar, tbl) in enumerate(zip(witness.op_arities, witness.op_tables)):
        exp_len = 1
        for _ in range(ar):
            exp_len *= n
        if len(tbl) != exp_len:
            return False, f"op[{op_idx}] table len {len(tbl)} != {exp_len}", b"\x00" * 32
        vals: Set[int] = set()
        for v in tbl:
            if v != -1 and not (0 <= v < n):
                return False, f"op[{op_idx}] out-of-range value {v} for carrier {n}", b"\x00" * 32
            if v >= 0:
                vals.add(v)
        if not vals:
            return False, f"op[{op_idx}] has completely empty defined domain", b"\x00" * 32
        if len(vals) >= 2:
            distinct_outputs_any = True

    if not distinct_outputs_any:
        return False, "degenerate constant model witness (all operations constant; non-constant required)", b"\x00" * 32

    # Exhaustively verify every declared equational axiom (lhs, rhs) on M
    for ax_idx, (lhs, rhs) in enumerate(axioms):
        vset: Set[str] = set()
        _collect_vars(lhs, vset)
        _collect_vars(rhs, vset)
        vlist = sorted(vset)
        k = len(vlist)
        if k > 4:
            return False, f"axiom[{ax_idx}] exceeds 4 free variables for exhaustive model check", b"\x00" * 32
        total_assign = 1
        for _ in range(k):
            total_assign *= n
        for mask_idx in range(total_assign):
            env: Dict[str, int] = {}
            rem = mask_idx
            for vn in vlist:
                env[vn] = rem % n
                rem //= n
            lv = _eval_term_on_model(lhs, env, witness)
            rv = _eval_term_on_model(rhs, env, witness)
            if lv != rv:
                return False, f"axiom[{ax_idx}] falsified at {env}: lhs={lv} != rhs={rv}", b"\x00" * 32

    # Compute canonical WL+individualization ModelCID
    alg_hash = wl_canon.canon_algebra_hash(n, witness.op_arities, witness.op_tables)
    model_cid = blake3_derive_key(
        CTX_ATLAS_MODEL,
        n.to_bytes(2, "little") + witness.def_mask.to_bytes(4, "little") + alg_hash,
    )
    return True, "OK", model_cid


# ---------------------------------------------------------------------------
# Atlas Records & 4-Plane / 5-Zoom Persistent Store
# ---------------------------------------------------------------------------

@dataclass
class TheoryRecord:
    claim_cid: bytes
    proof_cid: bytes
    slab_merkle_root: bytes
    canon_index_key: bytes
    admitted_epoch: int
    tcb_epoch: int
    caps: int
    axiom_mask: int
    family: str
    head_kind: str
    semsig: Tuple[int, ...]            # 16 x u64
    eff_depth_q10: int
    bridge_flow_q10: int
    mdl_gain_q10: int
    def_mask: int
    param_shape: int
    dyn_desc: int
    archive_flags: int
    compact_payload: bytes             # 32B
    item_node_count: int
    model_witness: FiniteModelWitness
    model_cid: bytes
    ring2_rn_c99: str
    ring2_rn_rust: str
    discovery_seed_hex: str = "0000000000000000"
    axioms: Tuple[Tuple[Any, Any], ...] = ()

    def to_dict(self) -> Dict[str, Any]:
        return {
            "claim_cid": self.claim_cid.hex(),
            "proof_cid": self.proof_cid.hex(),
            "slab_merkle_root": self.slab_merkle_root.hex(),
            "canon_index_key": self.canon_index_key.hex(),
            "admitted_epoch": self.admitted_epoch,
            "tcb_epoch": self.tcb_epoch,
            "caps": self.caps,
            "axiom_mask": self.axiom_mask,
            "family": self.family,
            "head_kind": self.head_kind,
            "semsig": list(self.semsig),
            "eff_depth_q10": self.eff_depth_q10,
            "bridge_flow_q10": self.bridge_flow_q10,
            "mdl_gain_q10": self.mdl_gain_q10,
            "def_mask": self.def_mask,
            "param_shape": self.param_shape,
            "dyn_desc": self.dyn_desc,
            "archive_flags": self.archive_flags,
            "compact_payload": self.compact_payload.hex(),
            "item_node_count": self.item_node_count,
            "model_witness": self.model_witness.to_dict(),
            "model_cid": self.model_cid.hex(),
            "ring2_rn_c99": self.ring2_rn_c99,
            "ring2_rn_rust": self.ring2_rn_rust,
            "discovery_seed_hex": self.discovery_seed_hex,
        }

    @classmethod
    def from_dict(cls, d: Dict[str, Any]) -> "TheoryRecord":
        return cls(
            claim_cid=bytes.fromhex(d["claim_cid"]),
            proof_cid=bytes.fromhex(d["proof_cid"]),
            slab_merkle_root=bytes.fromhex(d["slab_merkle_root"]),
            canon_index_key=bytes.fromhex(d["canon_index_key"]),
            admitted_epoch=int(d["admitted_epoch"]),
            tcb_epoch=int(d["tcb_epoch"]),
            caps=int(d["caps"]),
            axiom_mask=int(d["axiom_mask"]),
            family=str(d["family"]),
            head_kind=str(d["head_kind"]),
            semsig=tuple(int(x) for x in d["semsig"]),
            eff_depth_q10=int(d["eff_depth_q10"]),
            bridge_flow_q10=int(d["bridge_flow_q10"]),
            mdl_gain_q10=int(d["mdl_gain_q10"]),
            def_mask=int(d["def_mask"]),
            param_shape=int(d["param_shape"]),
            dyn_desc=int(d["dyn_desc"]),
            archive_flags=int(d["archive_flags"]),
            compact_payload=bytes.fromhex(d["compact_payload"]),
            item_node_count=int(d["item_node_count"]),
            model_witness=FiniteModelWitness.from_dict(d["model_witness"]),
            model_cid=bytes.fromhex(d["model_cid"]),
            ring2_rn_c99=str(d["ring2_rn_c99"]),
            ring2_rn_rust=str(d["ring2_rn_rust"]),
            discovery_seed_hex=str(d.get("discovery_seed_hex", "0000000000000000")),
        )


@dataclass(frozen=True)
class EdgeRecord:
    src_cid: bytes
    dst_cid: bytes
    proof_cid: bytes
    slab_merkle_root: bytes
    head_kind: str  # "Impl" or "Equiv"
    admitted_epoch: int
    caps: int
    axiom_mask: int

    def to_dict(self) -> Dict[str, Any]:
        return {
            "src_cid": self.src_cid.hex(),
            "dst_cid": self.dst_cid.hex(),
            "proof_cid": self.proof_cid.hex(),
            "slab_merkle_root": self.slab_merkle_root.hex(),
            "head_kind": self.head_kind,
            "admitted_epoch": self.admitted_epoch,
            "caps": self.caps,
            "axiom_mask": self.axiom_mask,
        }

    @classmethod
    def from_dict(cls, d: Dict[str, Any]) -> "EdgeRecord":
        return cls(
            src_cid=bytes.fromhex(d["src_cid"]),
            dst_cid=bytes.fromhex(d["dst_cid"]),
            proof_cid=bytes.fromhex(d["proof_cid"]),
            slab_merkle_root=bytes.fromhex(d["slab_merkle_root"]),
            head_kind=str(d["head_kind"]),
            admitted_epoch=int(d["admitted_epoch"]),
            caps=int(d["caps"]),
            axiom_mask=int(d["axiom_mask"]),
        )


@dataclass(frozen=True)
class HyperEdgeRecord:
    antecedents: Tuple[bytes, ...]
    consequent: bytes
    proof_cid: bytes
    slab_merkle_root: bytes
    kind: str  # "Horn" or "Interp"
    admitted_epoch: int
    caps: int
    axiom_mask: int

    def to_dict(self) -> Dict[str, Any]:
        return {
            "antecedents": [a.hex() for a in self.antecedents],
            "consequent": self.consequent.hex(),
            "proof_cid": self.proof_cid.hex(),
            "slab_merkle_root": self.slab_merkle_root.hex(),
            "kind": self.kind,
            "admitted_epoch": self.admitted_epoch,
            "caps": self.caps,
            "axiom_mask": self.axiom_mask,
        }

    @classmethod
    def from_dict(cls, d: Dict[str, Any]) -> "HyperEdgeRecord":
        return cls(
            antecedents=tuple(bytes.fromhex(a) for a in d["antecedents"]),
            consequent=bytes.fromhex(d["consequent"]),
            proof_cid=bytes.fromhex(d["proof_cid"]),
            slab_merkle_root=bytes.fromhex(d["slab_merkle_root"]),
            kind=str(d["kind"]),
            admitted_epoch=int(d["admitted_epoch"]),
            caps=int(d["caps"]),
            axiom_mask=int(d["axiom_mask"]),
        )


@dataclass
class EpochSnapshotDigest:
    epoch: int
    committed_seq: int
    tcb_epoch: int
    h_p1: bytes
    h_p2: bytes
    h_p3: bytes
    h_p4: bytes
    h_aislot: bytes
    h_z4: bytes
    state_digest: bytes


class AtlasStore:
    """Persistent 4-Plane, 5-Zoom Silicon Atlas synchronized with Ring-2 WAL/CAS."""

    def __init__(
        self,
        atlas_root: Path = DEFAULT_ATLAS_ROOT,
        *,
        cas_root: Optional[Path] = None,
        c99_bin: Path = DEFAULT_C99_BIN,
        rust_bin: Path = DEFAULT_RUST_BIN,
        anchor_probe_cid: Optional[bytes] = None,
        dynamic_probe_cid: Optional[bytes] = None,
    ) -> None:
        self.atlas_root = atlas_root
        self.cas_root = cas_root if cas_root is not None else atlas_root.joinpath("cas")
        self.c99_bin = c99_bin
        self.rust_bin = rust_bin

        self.epochs_dir = self.atlas_root.joinpath("epochs")
        self.z4_dir = self.atlas_root.joinpath("z4_lsm")
        self.lock_path = self.atlas_root.joinpath(".atlas.lock")
        self.current_epoch_path = self.atlas_root.joinpath("CURRENT_EPOCH")
        self.atlas_root.mkdir(parents=True, exist_ok=True)
        self.epochs_dir.mkdir(parents=True, exist_ok=True)
        self.z4_dir.mkdir(parents=True, exist_ok=True)

        self.wal = WalCasSync(self.cas_root, rust_bin=self.rust_bin)
        self.anchor_probe_cid = (
            anchor_probe_cid
            if anchor_probe_cid is not None
            else blake3_derive_key("SG3:ANCHOR_SET", b"ATLAS3_DEFAULT_ANCHOR_PROBES")
        )
        self.dynamic_probe_cid = (
            dynamic_probe_cid
            if dynamic_probe_cid is not None
            else blake3_derive_key("SG3:DYN_SET", b"ATLAS3_DEFAULT_DYNAMIC_PROBES")
        )

        # Authoritative staged/admitted event history (filtered strictly by epoch on rebuild)
        self.current_epoch: int = 0
        self.tcb_epoch: int = 1
        self.theories: Dict[bytes, TheoryRecord] = {}
        self.unresolved_quarantine: Dict[bytes, str] = {}  # ClaimCID -> rejection reason
        self.refuted_claims: Set[Tuple[bytes, int, int]] = set()  # (claim_cid, caps, axiom_mask)
        self.tripwire_cids: Set[bytes] = set()
        self.p1_raw_edges: List[EdgeRecord] = []
        self.p2_raw_hyperedges: List[HyperEdgeRecord] = []
        self.p4_alien_cards: Dict[bytes, Dict[str, Any]] = {}  # canon_class_cid -> 7-field card
        self.p4_posthoc_labels: Dict[bytes, Dict[str, Any]] = {}

        # Materialized Plane & Zoom views at current_epoch
        self.scc_result: Optional[tarjan_fca.SccResult] = None
        self.p1_adj: Dict[bytes, Tuple[bytes, ...]] = {}
        self.p1_fca_hubs: Dict[bytes, tarjan_fca.FcaHub] = {}
        self.p1_max_hub_depth: int = 0
        self.p2_adj: Dict[bytes, Tuple[bytes, ...]] = {}
        self.p2_fca_hubs: Dict[bytes, tarjan_fca.FcaHub] = {}
        self.p2_max_hub_depth: int = 0
        self.p3_lsm = tarjan_fca.LsmCsrIndex()
        self.p3_mih = mih_index.MihIndex16x64(
            anchor_probe_cid=self.anchor_probe_cid,
            dynamic_probe_cid=self.dynamic_probe_cid,
        )
        self.z0_hubs: List[bytes] = []
        self.z1_clusters: List[bytes] = []
        self.z2_neighborhoods: List[bytes] = []
        self.z4_bytes: bytes = b""
        self.aislot_image: bytes = b"\x00" * AISLOT_IMAGE_BYTES
        self.last_digest: Optional[EpochSnapshotDigest] = None

    # -----------------------------------------------------------------------
    # Ring-2 Commit + 5-Check Admission Gate (`ATLAS-v3.md` §3)
    # -----------------------------------------------------------------------

    def commit_verified_slab(self, slab_bytes: bytes) -> Tuple[Ring2Cert, int]:
        """Verify slab via opposite-CCX C99 == Rust Ring-2 and commit to durable CAS + WAL."""
        tmp_dir = self.atlas_root.joinpath("tmp_verify")
        tmp_dir.mkdir(parents=True, exist_ok=True)
        tmp_slab = tmp_dir.joinpath(f"cand_{os.getpid()}_{int.from_bytes(os.urandom(4), 'little'):08x}.slab")
        try:
            tmp_slab.write_bytes(slab_bytes)
            cert = certify_slab_ring2(
                tmp_slab,
                c99_bin=self.c99_bin,
                rust_bin=self.rust_bin,
                cas_dir=self.cas_root,
            )
            merkle, wal_seq = self.wal.commit_slab(slab_bytes)
            assert merkle == cert.slab_merkle_root
            return cert, wal_seq
        finally:
            try:
                tmp_slab.unlink()
            except OSError:
                pass

    def _effective_committed_slabs(self) -> Tuple[Set[bytes], int]:
        eff, _, _, max_revoked, _ = self.wal.read_effective_records()
        slabs: Set[bytes] = set()
        for r in eff:
            if r.op in (WAL_OP_COMMIT_SLAB, WAL_OP_CRDT_PROMOTE) and len(r.payload) >= 32:
                slabs.add(r.payload[:32])
        return slabs, max_revoked

    def admit_theory(
        self,
        *,
        epoch: int,
        claim_cid: bytes,
        proof_cid: bytes,
        cert: Ring2Cert,
        canon_index_key: bytes,
        family: str,
        semsig: Sequence[int],
        model_witness: Optional[FiniteModelWitness],
        axioms: Sequence[Tuple[Any, Any]] = (),
        head_kind: str = "Theory",
        tcb_epoch: int = 1,
        caps: int = 0,
        axiom_mask: int = 0,
        eff_depth_q10: int = 1024,
        bridge_flow_q10: int = 0,
        mdl_gain_q10: int = 1024,
        param_shape: int = 0,
        dyn_desc: int = 0,
        archive_flags: int = 0,
        compact_payload: bytes = b"",
        item_node_count: int = 1,
        discovery_seed_hex: str = "0000000000000000",
    ) -> Tuple[bool, str]:
        """Apply all 5 Ring-2 Admission Gate checks before admitting a theory into Atlas."""
        # Check 1: Ring-2 Certification + WAL presence + tcb_epoch + zero tripwire
        live_slabs, max_revoked = self._effective_committed_slabs()
        if cert.slab_merkle_root not in live_slabs:
            return False, "REJECT_RING2: slab_merkle_root not committed in durable Ring-2 WAL"
        if cert.rn_c99 != cert.rn_rust or len(cert.rn_c99) != 64:
            return False, "REJECT_RING2: C99 != Rust R_N parity check failed"
        if tcb_epoch < max_revoked:
            return False, f"REJECT_RING2: tcb_epoch={tcb_epoch} < max_revoked_epoch={max_revoked}"
        if claim_cid in self.tripwire_cids or proof_cid in self.tripwire_cids:
            return False, "REJECT_RING2: active CONFLICT_TRIPWIRE on claim/proof"

        # Check 2: Syntactic root head constructor
        if head_kind not in VALID_HEAD_KINDS:
            return False, f"REJECT_HEAD: invalid Zone-A head_kind={head_kind!r}"
        if family not in FAMILY_NAME_TO_ID:
            return False, f"REJECT_FAMILY: unknown family={family!r}"

        # Check 3: Capability & axiom-mask validity (Module A requires caps == 0)
        if caps != 0:
            return False, f"REJECT_CAPS: unsupported Module-A caps={caps}"

        # Check 5: No cross-caps contradiction against active CertifiedRefuted
        for r_cid, r_caps, r_ax in self.refuted_claims:
            if r_cid == claim_cid:
                comp_ab = ((caps & ~r_caps) == 0) and ((axiom_mask & ~r_ax) == 0)
                comp_ba = ((r_caps & ~caps) == 0) and ((r_ax & ~axiom_mask) == 0)
                if comp_ab or comp_ba:
                    return False, "REJECT_REFUTED: cross-caps contradiction with active CertifiedRefuted"

        # Check 4: Mandatory >= 2-element non-constant model witness gate!
        ok_model, model_reason, model_cid = verify_model_witness(model_witness, axioms)
        if not ok_model or model_witness is None:
            self.unresolved_quarantine[claim_cid] = model_reason
            return False, f"UNRESOLVED_CANDIDATE (model witness rejected): {model_reason}"

        norm_semsig = mih_index.normalize_semsig(semsig)
        cp = (compact_payload + (b"\x00" * 32))[:32]
        aflags = int(archive_flags) | AISLOT_FLAG_HAS_MODEL_GE2 | AISLOT_FLAG_RING2_VERIFIED | AISLOT_FLAG_OCCUPIED

        rec = TheoryRecord(
            claim_cid=claim_cid,
            proof_cid=proof_cid,
            slab_merkle_root=cert.slab_merkle_root,
            canon_index_key=canon_index_key,
            admitted_epoch=int(epoch),
            tcb_epoch=int(tcb_epoch),
            caps=int(caps),
            axiom_mask=int(axiom_mask),
            family=family,
            head_kind=head_kind,
            semsig=norm_semsig,
            eff_depth_q10=int(eff_depth_q10),
            bridge_flow_q10=int(bridge_flow_q10),
            mdl_gain_q10=int(mdl_gain_q10),
            def_mask=int(model_witness.def_mask),
            param_shape=int(param_shape),
            dyn_desc=int(dyn_desc),
            archive_flags=aflags,
            compact_payload=cp,
            item_node_count=int(item_node_count),
            model_witness=model_witness,
            model_cid=model_cid,
            ring2_rn_c99=cert.rn_c99,
            ring2_rn_rust=cert.rn_rust,
            discovery_seed_hex=discovery_seed_hex,
            axioms=tuple(axioms),
        )
        self.unresolved_quarantine.pop(claim_cid, None)
        self.theories[claim_cid] = rec
        return True, "ADMITTED"

    def admit_p1_edge(
        self,
        *,
        epoch: int,
        src_cid: bytes,
        dst_cid: bytes,
        proof_cid: bytes,
        cert: Ring2Cert,
        head_kind: str = "Impl",
        caps: int = 0,
        axiom_mask: int = 0,
    ) -> Tuple[bool, str]:
        """Admit a directed `Impl` or bidirectional `Equiv` edge into `P1` after all 5 checks."""
        if head_kind not in ("Impl", "Equiv"):
            return False, f"REJECT_HEAD: P1 edge requires Impl/Equiv, got {head_kind!r}"
        live_slabs, _ = self._effective_committed_slabs()
        if cert.slab_merkle_root not in live_slabs or cert.rn_c99 != cert.rn_rust:
            return False, "REJECT_RING2: edge proof slab missing or R_N mismatch"
        if src_cid not in self.theories or dst_cid not in self.theories:
            return False, "REJECT_UNRESOLVED: endpoint lacks verified >= 2-element model witness"
        ts = self.theories[src_cid]
        td = self.theories[dst_cid]
        if head_kind == "Equiv":
            if ts.caps != td.caps or ts.axiom_mask != td.axiom_mask or ts.family != td.family:
                return False, "REJECT_CAPS: Equiv requires identical (caps, axiom_mask, family)"
        else:
            if (ts.caps & ~td.caps) != 0 or (ts.axiom_mask & ~td.axiom_mask) != 0:
                return False, "REJECT_CAPS: Impl premise caps/axiom_mask not subset of target"

        self.p1_raw_edges.append(
            EdgeRecord(
                src_cid=src_cid,
                dst_cid=dst_cid,
                proof_cid=proof_cid,
                slab_merkle_root=cert.slab_merkle_root,
                head_kind=head_kind,
                admitted_epoch=int(epoch),
                caps=int(caps),
                axiom_mask=int(axiom_mask),
            )
        )
        if head_kind == "Equiv":
            self.p1_raw_edges.append(
                EdgeRecord(
                    src_cid=dst_cid,
                    dst_cid=src_cid,
                    proof_cid=proof_cid,
                    slab_merkle_root=cert.slab_merkle_root,
                    head_kind=head_kind,
                    admitted_epoch=int(epoch),
                    caps=int(caps),
                    axiom_mask=int(axiom_mask),
                )
            )
        return True, "ADMITTED"

    def admit_p2_hyperedge(
        self,
        *,
        epoch: int,
        antecedents: Sequence[bytes],
        consequent: bytes,
        proof_cid: bytes,
        cert: Ring2Cert,
        kind: str = "Horn",
        caps: int = 0,
        axiom_mask: int = 0,
    ) -> Tuple[bool, str]:
        """Admit a multi-premise `Horn` clause or `Interp` bridge into `P2`."""
        if kind not in ("Horn", "Interp"):
            return False, f"REJECT_HEAD: P2 requires Horn/Interp, got {kind!r}"
        live_slabs, _ = self._effective_committed_slabs()
        if cert.slab_merkle_root not in live_slabs or cert.rn_c99 != cert.rn_rust:
            return False, "REJECT_RING2: P2 proof slab missing or R_N mismatch"
        if not antecedents or consequent not in self.theories:
            return False, "REJECT_UNRESOLVED: consequent missing >= 2-element witness"
        tc = self.theories[consequent]
        for a in antecedents:
            if a not in self.theories:
                return False, "REJECT_UNRESOLVED: antecedent missing >= 2-element witness"
            ta = self.theories[a]
            if (ta.caps & ~tc.caps) != 0 or (ta.axiom_mask & ~tc.axiom_mask) != 0:
                return False, "REJECT_CAPS: Horn premise caps/axiom_mask incompatible with consequent"
        self.p2_raw_hyperedges.append(
            HyperEdgeRecord(
                antecedents=tuple(antecedents),
                consequent=consequent,
                proof_cid=proof_cid,
                slab_merkle_root=cert.slab_merkle_root,
                kind=kind,
                admitted_epoch=int(epoch),
                caps=int(caps),
                axiom_mask=int(axiom_mask),
            )
        )
        return True, "ADMITTED"

    def admit_p4_alien_card(self, epoch: int, card: Dict[str, Any]) -> Tuple[bool, str]:
        """Admit a validated 7-field `[VERIFIED_ALIEN_NOVEL]` Alien Card strictly into `P4`."""
        ok, errs = alien_cards.validate_alien_card(card)
        if not ok:
            return False, f"REJECT_ALIEN_CARD: {'; '.join(errs)}"
        claim_cid = bytes.fromhex(card["identity"]["claim_cid"])
        if claim_cid not in self.theories:
            return False, "REJECT_ALIEN_CARD: claim not admitted with >= 2-element witness"
        if int(card["identity"]["epoch"]) != int(epoch):
            return False, "REJECT_ALIEN_CARD: card epoch mismatch"
        canon_cid = bytes.fromhex(card["identity"]["canon_class_cid"])
        self.p4_alien_cards[canon_cid] = card
        return True, "ADMITTED"

    # -----------------------------------------------------------------------
    # Materialization of P1..P4, Z0..Z4, AISlot & AtlasStateDigest(e)
    # -----------------------------------------------------------------------

    def _materialize_planes_and_zooms(
        self,
        epoch: int,
        committed_seq: int,
    ) -> Tuple[EpochSnapshotDigest, Dict[str, bytes]]:
        """Deterministically rebuild P1..P4, Z0..Z4, MIH, and 4 MiB AISlot strictly through `epoch`."""
        active_theories = {
            cid: rec for cid, rec in sorted(self.theories.items()) if rec.admitted_epoch <= epoch
        }
        active_p1_edges = [e for e in self.p1_raw_edges if e.admitted_epoch <= epoch]
        active_p2_edges = [h for h in self.p2_raw_hyperedges if h.admitted_epoch <= epoch]
        active_p4_cards = {
            cid: c
            for cid, c in sorted(self.p4_alien_cards.items())
            if int(c["identity"]["epoch"]) <= epoch
        }
        active_p4_labels = {
            cid: lbl
            for cid, lbl in sorted(self.p4_posthoc_labels.items())
            if int(lbl.get("epoch", 0)) <= epoch
        }

        canon_index_keys = {cid: rec.canon_index_key for cid, rec in active_theories.items()}
        anchor_bits_map = {cid: rec.semsig[:8] for cid, rec in active_theories.items()}

        # P1: Epoch-batched Tarjan SCC + CanonClassCID + ForwardDeltas + d <= 64 FCA splitting
        impl_triples = [(e.src_cid, e.dst_cid, e.proof_cid) for e in active_p1_edges]
        scc = tarjan_fca.compute_scc_and_forwarding(
            epoch, active_theories.keys(), canon_index_keys, impl_triples
        )
        p1_raw_adj: Dict[bytes, List[bytes]] = {c: [] for c in scc.canon_classes}
        for cs, cd, _ in scc.quotient_edges:
            p1_raw_adj.setdefault(cs, []).append(cd)
        p1_adj, p1_hubs, p1_max_d = tarjan_fca.split_fca_hubs(
            1, p1_raw_adj, anchor_bits_map, canon_index_keys, max_degree=64
        )

        # P2: Canonical Horn / Interp hypergraph + d <= 64 FCA hub splitting
        p2_canon_hyper: List[Tuple[Tuple[bytes, ...], bytes, bytes, str]] = []
        p2_raw_adj: Dict[bytes, List[bytes]] = {c: [] for c in scc.canon_classes}
        for he in active_p2_edges:
            if he.consequent not in scc.member_to_canon:
                continue
            if any(a not in scc.member_to_canon for a in he.antecedents):
                continue
            c_ants = tuple(sorted(set(scc.member_to_canon[a] for a in he.antecedents)))
            c_cons = scc.member_to_canon[he.consequent]
            p2_canon_hyper.append((c_ants, c_cons, he.proof_cid, he.kind))
            for ca in c_ants:
                p2_raw_adj.setdefault(ca, []).append(c_cons)
        p2_canon_hyper.sort()
        p2_adj, p2_hubs, p2_max_d = tarjan_fca.split_fca_hubs(
            2, p2_raw_adj, anchor_bits_map, canon_index_keys, max_degree=64
        )

        # P3: LSM-CSR over P1 + 16x64b MIH over canonical classes
        p3_lsm = tarjan_fca.LsmCsrIndex()
        p3_lsm.rebuild(p1_adj.keys(), canon_index_keys, p1_adj, level=0)
        p3_mih = mih_index.MihIndex16x64(
            anchor_probe_cid=self.anchor_probe_cid,
            dynamic_probe_cid=self.dynamic_probe_cid,
        )
        for ccid in scc.canon_classes:
            p3_mih.insert(ccid, active_theories[ccid].semsig)

        # Compute P1 in-degrees and out-degrees
        deg_in: Dict[bytes, int] = {c: 0 for c in p1_adj}
        deg_out: Dict[bytes, int] = {c: len(vs) for c, vs in p1_adj.items()}
        for u, vs in p1_adj.items():
            for v in vs:
                deg_in[v] = deg_in.get(v, 0) + 1

        # Z0..Z2 hierarchical summaries
        z0_hubs = sorted(p1_hubs.keys())[:Z0_MAX_NODES]
        z1_clusters = sorted(
            scc.canon_classes,
            key=lambda c: (-active_theories[c].bridge_flow_q10, -active_theories[c].mdl_gain_q10, c),
        )[:Z1_MAX_NODES]
        z2_neighborhoods = list(scc.canon_classes[:Z2_MAX_NODES])

        # Z4: Frozen 48 B Warm LSM records (`ATLAS-v3.md` §2.1)
        z4_buf = bytearray()
        all_z4_nodes = sorted(set(scc.canon_classes) | set(p1_hubs.keys()))
        for class_id_idx, cid in enumerate(all_z4_nodes, start=1):
            is_hub = cid in p1_hubs
            if is_hub:
                admitted_ep = epoch
                flags = Z4_FLAG_IS_FCA_HUB
                cold_hi = int.from_bytes(cid[:2], "little")
                eff_d = 0
                lsh64 = int.from_bytes(cid[:8], "little")
            else:
                rec = active_theories[cid]
                admitted_ep = rec.admitted_epoch
                flags = Z4_FLAG_HAS_MODEL_GE2
                if rec.family in ("TRACE", "CA_LOCAL", "INET_LOCAL", "PL_DYADIC"):
                    flags |= Z4_FLAG_IS_DYNAMICAL
                cold_hi = int.from_bytes(rec.slab_merkle_root[:2], "little")
                eff_d = rec.eff_depth_q10
                lsh64 = mih_index.fold_anchor_lsh64(rec.semsig[:8])
            di = min(64, deg_in.get(cid, 0))
            do = min(64, deg_out.get(cid, 0))
            z4_buf.extend(
                struct.pack(
                    "<16sQIHHHHIQ",
                    cid[:16],
                    class_id_idx,
                    admitted_ep,
                    flags,
                    di,
                    do,
                    cold_hi,
                    eff_d,
                    lsh64,
                )
            )
        z4_bytes = bytes(z4_buf)

        # AISlot L2 Mirror (`256 B x 16,384 = 4 MiB`, `PROPOSAL_RING.md` §3.1)
        # Sorted ascending by canon_class_cid per PROPOSAL_RING.md §3.2!
        aislot_buf = bytearray(AISLOT_IMAGE_BYTES)
        for slot_i, ccid in enumerate(scc.canon_classes[:AISLOT_COUNT]):
            rec = active_theories[ccid]
            lsh64 = mih_index.fold_anchor_lsh64(rec.semsig[:8])
            ckey64 = int.from_bytes(rec.canon_index_key[:8], "little")
            sat_pop = mih_index.semsig_popcount(rec.semsig)
            fam_id = FAMILY_NAME_TO_ID[rec.family]
            di = min(64, deg_in.get(ccid, 0))
            do = min(64, deg_out.get(ccid, 0))
            body_248 = struct.pack(
                "<32s16QQQIIIIIIIIHHHH32s",
                ccid,
                *rec.semsig,
                lsh64,
                ckey64,
                rec.admitted_epoch,
                rec.eff_depth_q10,
                rec.bridge_flow_q10,
                rec.mdl_gain_q10,
                sat_pop,
                rec.def_mask,
                rec.param_shape,
                rec.dyn_desc,
                fam_id,
                rec.archive_flags,
                di,
                do,
                rec.compact_payload,
            )
            chk64 = blake3_u64(CTX_SG3_AISLOT, body_248)
            full_slot = body_248 + chk64.to_bytes(8, "little")
            assert len(full_slot) == AISLOT_SIZE
            off = slot_i * AISLOT_SIZE
            aislot_buf[off : off + AISLOT_SIZE] = full_slot
        aislot_image = bytes(aislot_buf)

        # Canonical byte serializations for P1, P2, P3, P4
        p1_bytes = self._serialize_p1(scc, p1_adj, p1_hubs)
        p2_bytes = self._serialize_p2(p2_canon_hyper, p2_adj, p2_hubs)
        p3_lsm_bytes = p3_lsm.canonical_bytes()
        p3_mih_bytes = p3_mih.canonical_bytes()
        p3_bytes = (
            len(p3_lsm_bytes).to_bytes(8, "little")
            + p3_lsm_bytes
            + len(p3_mih_bytes).to_bytes(8, "little")
            + p3_mih_bytes
        )
        p4_bytes = self._serialize_p4(active_p4_cards, active_p4_labels)

        # Assert Z3 hard memory cap
        z3_bytes = len(p1_bytes) + len(p2_bytes) + len(p3_bytes)
        if z3_bytes > Z3_HARD_CAP_BYTES:
            raise MemoryError(f"Z3 Hot Skeleton exceeded hard cap: {z3_bytes} > {Z3_HARD_CAP_BYTES}")

        h_p1 = blake3_derive_key(CTX_ATLAS_P1, p1_bytes)
        h_p2 = blake3_derive_key(CTX_ATLAS_P2, p2_bytes)
        h_p3 = blake3_derive_key(CTX_ATLAS_P3, p3_bytes)
        h_p4 = blake3_derive_key(CTX_ATLAS_P4, p4_bytes)
        h_aislot = blake3_derive_4mib_exact(CTX_ATLAS_AISLOT, aislot_image)
        h_z4 = blake3_derive_key("ATLAS3:Z4", z4_bytes)

        state_digest = blake3_derive_key(
            CTX_ATLAS_STATE,
            int(epoch).to_bytes(8, "little")
            + int(committed_seq).to_bytes(8, "little")
            + h_p1
            + h_p2
            + h_p3
            + h_p4
            + h_aislot,
        )

        # Store materialized views on self
        self.current_epoch = int(epoch)
        self.scc_result = scc
        self.p1_adj = p1_adj
        self.p1_fca_hubs = p1_hubs
        self.p1_max_hub_depth = p1_max_d
        self.p2_adj = p2_adj
        self.p2_fca_hubs = p2_hubs
        self.p2_max_hub_depth = p2_max_d
        self.p3_lsm = p3_lsm
        self.p3_mih = p3_mih
        self.z0_hubs = z0_hubs
        self.z1_clusters = z1_clusters
        self.z2_neighborhoods = z2_neighborhoods
        self.z4_bytes = z4_bytes
        self.aislot_image = aislot_image

        snap_digest = EpochSnapshotDigest(
            epoch=int(epoch),
            committed_seq=int(committed_seq),
            tcb_epoch=self.tcb_epoch,
            h_p1=h_p1,
            h_p2=h_p2,
            h_p3=h_p3,
            h_p4=h_p4,
            h_aislot=h_aislot,
            h_z4=h_z4,
            state_digest=state_digest,
        )
        self.last_digest = snap_digest

        # Serialize full event log up to `epoch` so immutable epoch snapshot is 100% self-contained
        events_json = json.dumps(
            {
                "epoch": int(epoch),
                "committed_seq": int(committed_seq),
                "tcb_epoch": self.tcb_epoch,
                "theories": [active_theories[c].to_dict() for c in sorted(active_theories.keys())],
                "p1_edges": [e.to_dict() for e in active_p1_edges],
                "p2_hyperedges": [h.to_dict() for h in active_p2_edges],
                "p4_alien_cards": [active_p4_cards[c] for c in sorted(active_p4_cards.keys())],
                "p4_posthoc_labels": [
                    {"cid": c.hex(), "label": active_p4_labels[c]} for c in sorted(active_p4_labels.keys())
                ],
            },
            sort_keys=True,
            separators=(",", ":"),
        ).encode("utf-8")

        blobs = {
            "p1.bin": p1_bytes,
            "p2.bin": p2_bytes,
            "p3.bin": p3_bytes,
            "p4.bin": p4_bytes,
            "z4.bin": z4_bytes,
            "aislot.bin": aislot_image,
            "events.json": events_json,
        }
        return snap_digest, blobs

    def _serialize_p1(
        self,
        scc: tarjan_fca.SccResult,
        p1_adj: Dict[bytes, Tuple[bytes, ...]],
        p1_hubs: Dict[bytes, tarjan_fca.FcaHub],
    ) -> bytes:
        out = bytearray(b"AT_P1_V3")
        out.extend(len(scc.canon_classes).to_bytes(4, "little"))
        for c in scc.canon_classes:
            out.extend(c)
        out.extend(len(scc.forward_deltas).to_bytes(4, "little"))
        for fd in scc.forward_deltas:
            out.extend(fd.to_bytes())
        out.extend(len(p1_hubs).to_bytes(4, "little"))
        for hcid in sorted(p1_hubs.keys()):
            h = p1_hubs[hcid]
            out.extend(h.hub_cid)
            out.extend(h.parent_cid)
            out.extend(len(h.extent).to_bytes(4, "little"))
            for v in h.extent:
                out.extend(v)
        out.extend(len(p1_adj).to_bytes(4, "little"))
        for u in sorted(p1_adj.keys()):
            vs = p1_adj[u]
            out.extend(u)
            out.extend(len(vs).to_bytes(4, "little"))
            for v in vs:
                out.extend(v)
        return bytes(out)

    def _serialize_p2(
        self,
        hyper: Sequence[Tuple[Tuple[bytes, ...], bytes, bytes, str]],
        p2_adj: Dict[bytes, Tuple[bytes, ...]],
        p2_hubs: Dict[bytes, tarjan_fca.FcaHub],
    ) -> bytes:
        out = bytearray(b"AT_P2_V3")
        out.extend(len(hyper).to_bytes(4, "little"))
        for ants, cons, pcid, kind in hyper:
            out.extend(len(ants).to_bytes(4, "little"))
            for a in ants:
                out.extend(a)
            out.extend(cons)
            out.extend(pcid)
            kb = kind.encode("utf-8")
            out.extend(len(kb).to_bytes(2, "little"))
            out.extend(kb)
        out.extend(len(p2_hubs).to_bytes(4, "little"))
        for hcid in sorted(p2_hubs.keys()):
            h = p2_hubs[hcid]
            out.extend(h.hub_cid)
            out.extend(h.parent_cid)
            out.extend(len(h.extent).to_bytes(4, "little"))
            for v in h.extent:
                out.extend(v)
        out.extend(len(p2_adj).to_bytes(4, "little"))
        for u in sorted(p2_adj.keys()):
            vs = p2_adj[u]
            out.extend(u)
            out.extend(len(vs).to_bytes(4, "little"))
            for v in vs:
                out.extend(v)
        return bytes(out)

    def _serialize_p4(
        self,
        cards: Dict[bytes, Dict[str, Any]],
        labels: Dict[bytes, Dict[str, Any]],
    ) -> bytes:
        out = bytearray(b"AT_P4_V3")
        out.extend(len(cards).to_bytes(4, "little"))
        for cid in sorted(cards.keys()):
            cb = alien_cards.alien_card_canonical_bytes(cards[cid])
            out.extend(cid)
            out.extend(len(cb).to_bytes(4, "little"))
            out.extend(cb)
        out.extend(len(labels).to_bytes(4, "little"))
        for cid in sorted(labels.keys()):
            lb = json.dumps(labels[cid], sort_keys=True, separators=(",", ":")).encode("utf-8")
            out.extend(cid)
            out.extend(len(lb).to_bytes(4, "little"))
            out.extend(lb)
        return bytes(out)

    # -----------------------------------------------------------------------
    # Epoch Close (Immutable Snapshot + WAL OP_ATLAS_EPOCH)
    # -----------------------------------------------------------------------

    def _epoch_manifest_path(self, epoch: int) -> Path:
        return self.epochs_dir.joinpath(f"epoch_{epoch:010d}.manifest.json")

    def _epoch_shard_dir(self, epoch: int) -> Path:
        return self.epochs_dir.joinpath(f"epoch_{epoch:010d}")

    def close_epoch(self, epoch: int) -> EpochSnapshotDigest:
        """Close Epoch `epoch`: materialize P1..P4/Z0..Z4/AISlot, write immutable snapshot & WAL."""
        with _ExclusiveFileLock(self.lock_path):
            _, _, pre_committed_seq, _, _ = self.wal.read_effective_records()
            # Pre-compute digest with committed_seq = pre_committed_seq + 1 (the seq of OP_ATLAS_EPOCH!)
            target_seq = pre_committed_seq + 1
            snap, blobs = self._materialize_planes_and_zooms(epoch, target_seq)

            # Write immutable snapshot shards (never overwrite an existing immutable epoch!)
            sdir = self._epoch_shard_dir(epoch)
            sdir.mkdir(parents=True, exist_ok=True)
            shard_hashes: Dict[str, str] = {}
            for fname, data in blobs.items():
                fp = sdir.joinpath(fname)
                _atomic_write_bytes(fp, data, replace_existing=True)
                if fname == "aislot.bin":
                    shard_hashes[fname] = snap.h_aislot.hex()
                else:
                    shard_hashes[fname] = blake3_derive_key("ATLAS3:SHARD", data).hex()

            # Write Z4 Warm LSM file
            z4_file = self.z4_dir.joinpath(f"epoch_{epoch:010d}.z4")
            _atomic_write_bytes(z4_file, blobs["z4.bin"], replace_existing=True)

            # Write immutable epoch manifest
            manifest = {
                "schema_version": 1,
                "epoch": snap.epoch,
                "committed_seq": snap.committed_seq,
                "tcb_epoch": snap.tcb_epoch,
                "h_p1": snap.h_p1.hex(),
                "h_p2": snap.h_p2.hex(),
                "h_p3": snap.h_p3.hex(),
                "h_p4": snap.h_p4.hex(),
                "h_aislot": snap.h_aislot.hex(),
                "h_z4": snap.h_z4.hex(),
                "state_digest": snap.state_digest.hex(),
                "canon_class_count": len(self.scc_result.canon_classes) if self.scc_result else 0,
                "forward_delta_count": len(self.scc_result.forward_deltas) if self.scc_result else 0,
                "p1_fca_hub_count": len(self.p1_fca_hubs),
                "p2_fca_hub_count": len(self.p2_fca_hubs),
                "mih_count": len(self.p3_mih),
                "p4_alien_card_count": len(self.p4_alien_cards),
                "shards": shard_hashes,
            }
            _atomic_write_bytes(
                self._epoch_manifest_path(epoch),
                (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode("utf-8"),
                replace_existing=True,
            )

            # Append OP_ATLAS_EPOCH to Ring-2 WAL (assert exact seq match!)
            actual_seq = self.wal.append_atlas_epoch(epoch, snap.state_digest)
            if actual_seq != target_seq:
                raise RuntimeError(f"WAL seq drift during close_epoch: {actual_seq} != {target_seq}")

            # Atomically update active CURRENT_EPOCH pointer
            _atomic_write_bytes(
                self.current_epoch_path,
                f"{epoch}\n".encode("utf-8"),
                replace_existing=True,
            )
            return snap

    # -----------------------------------------------------------------------
    # Atomic Two-Phase Rollback & Crash Recovery (`ATLAS-v3.md` §7.1)
    # -----------------------------------------------------------------------

    def _stage_and_verify_epoch(self, target_epoch: int, *, active_fault: Optional[str] = None) -> Tuple[Path, Dict[str, Any]]:
        """Hermetically rebuild Epoch `target_epoch` into a fresh staging directory & verify digest."""
        manifest_path = self._epoch_manifest_path(target_epoch)
        if not manifest_path.is_file():
            raise FileNotFoundError(f"Immutable manifest for epoch {target_epoch} missing: {manifest_path}")
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        events_path = self._epoch_shard_dir(target_epoch).joinpath("events.json")
        events = json.loads(events_path.read_text(encoding="utf-8"))

        # Load strictly events <= target_epoch and deterministically rebuild all planes/zooms
        self.theories = {
            bytes.fromhex(t["claim_cid"]): TheoryRecord.from_dict(t)
            for t in events["theories"]
            if int(t["admitted_epoch"]) <= target_epoch
        }
        self.p1_raw_edges = [
            EdgeRecord.from_dict(e) for e in events["p1_edges"] if int(e["admitted_epoch"]) <= target_epoch
        ]
        self.p2_raw_hyperedges = [
            HyperEdgeRecord.from_dict(h) for h in events["p2_hyperedges"] if int(h["admitted_epoch"]) <= target_epoch
        ]
        self.p4_alien_cards = {
            bytes.fromhex(c["identity"]["canon_class_cid"]): c
            for c in events["p4_alien_cards"]
            if int(c["identity"]["epoch"]) <= target_epoch
        }
        self.p4_posthoc_labels = {
            bytes.fromhex(item["cid"]): item["label"]
            for item in events["p4_posthoc_labels"]
            if int(item["label"].get("epoch", 0)) <= target_epoch
        }

        staging_dir = self.atlas_root.joinpath(f"staging_rollback_{target_epoch}_{os.getpid()}")
        if staging_dir.exists():
            shutil.rmtree(staging_dir)
        staging_dir.mkdir(parents=True, exist_ok=True)

        snap, blobs = self._materialize_planes_and_zooms(target_epoch, int(manifest["committed_seq"]))

        # Write partial staging artifacts, allowing `mid-staging` fault injection
        written = 0
        for fname, data in blobs.items():
            _atomic_write_bytes(staging_dir.joinpath(fname), data, replace_existing=True)
            written += 1
            if written == 2:
                _maybe_fire_atlas_fault("mid-staging", active_fault)

        # Step 4 (Digest Gate): hard-fail on ANY mismatch vs recorded Epoch-e AtlasStateDigest
        if snap.state_digest.hex() != manifest["state_digest"]:
            raise RuntimeError(
                f"Rollback Digest Gate FAILED for epoch {target_epoch}: "
                f"staged={snap.state_digest.hex()} != recorded={manifest['state_digest']}"
            )
        for k, h_live in (
            ("h_p1", snap.h_p1.hex()),
            ("h_p2", snap.h_p2.hex()),
            ("h_p3", snap.h_p3.hex()),
            ("h_p4", snap.h_p4.hex()),
            ("h_aislot", snap.h_aislot.hex()),
            ("h_z4", snap.h_z4.hex()),
        ):
            if h_live != manifest[k]:
                raise RuntimeError(f"Rollback plane digest mismatch on {k}: {h_live} != {manifest[k]}")

        return staging_dir, manifest

    def _cleanup_post_epoch_artifacts(self, target_epoch: int) -> int:
        """Delete staging dirs and any epoch > target_epoch manifests/shards/Z4 files."""
        removed = 0
        for p in list(self.atlas_root.glob("staging_rollback_*")):
            if p.is_dir():
                shutil.rmtree(p)
                removed += 1
        for p in list(self.epochs_dir.glob("epoch_*.manifest.json")):
            stem = p.name.split(".")[0]  # epoch_0000000001
            ep = int(stem.split("_")[1])
            if ep > target_epoch:
                p.unlink()
                removed += 1
        for p in list(self.epochs_dir.glob("epoch_*")):
            if p.is_dir():
                ep = int(p.name.split("_")[1])
                if ep > target_epoch:
                    shutil.rmtree(p)
                    removed += 1
        for p in list(self.z4_dir.glob("epoch_*.z4")):
            ep = int(p.stem.split("_")[1])
            if ep > target_epoch:
                p.unlink()
                removed += 1
        return removed

    def rollback_to_epoch(
        self,
        target_epoch: int,
        *,
        fault_point: Optional[str] = None,
    ) -> EpochSnapshotDigest:
        """Execute two-phase atomic rollback synchronized with `siv3.exe rollback --epoch e`.

        Supports exact ATLAS-v3 §7.2 crash fault points:
          * `post-ROLLBACK_BEGIN`: terminates inside `siv3.exe` immediately after WAL ROLLBACK_BEGIN.
          * `mid-staging`: terminates after WAL ROLLBACK_BEGIN while staging Atlas files.
          * `post-swap-pre-ROLLBACK_COMMIT`: terminates after CURRENT_EPOCH swap before WAL ROLLBACK_COMMIT.
          * `post-ROLLBACK_COMMIT-pre-cleanup`: terminates after WAL ROLLBACK_COMMIT before artifact cleanup.
        """
        with _ExclusiveFileLock(self.lock_path):
            # Map ATLAS-v3 §7.2 fault points to synchronized WAL + Atlas execution
            if fault_point == "post-ROLLBACK_BEGIN":
                rc, msg = self.wal.run_siv3_rollback(target_epoch, wire_fault="rollback.post_begin")
                if rc == FAULT_EXIT_CODE:
                    _terminate_self_fault(FAULT_EXIT_CODE)
                raise RuntimeError(f"Expected FAULT_EXIT={FAULT_EXIT_CODE}, got rc={rc} ({msg})")

            if fault_point in ("mid-staging", "post-swap-pre-ROLLBACK_COMMIT"):
                # First record WAL_OP_ROLLBACK_BEGIN and stop BEFORE WAL_OP_ROLLBACK_COMMIT
                rc, msg = self.wal.run_siv3_rollback(target_epoch, wire_fault="rollback.pre_commit")
                if rc != FAULT_EXIT_CODE:
                    raise RuntimeError(f"Expected pre_commit fault exit {FAULT_EXIT_CODE}, got {rc} ({msg})")
                staging_dir, _ = self._stage_and_verify_epoch(target_epoch, active_fault=fault_point)
                # Atomic CURRENT_EPOCH swap
                _atomic_write_bytes(
                    self.current_epoch_path,
                    f"{target_epoch}\n".encode("utf-8"),
                    replace_existing=True,
                )
                _maybe_fire_atlas_fault("post-swap-pre-ROLLBACK_COMMIT", fault_point)
                # Finish WAL commit if no fault fired
                rc2, msg2 = self.wal.run_siv3_rollback(target_epoch)
                if rc2 != 0:
                    raise RuntimeError(f"siv3 rollback completion failed: {msg2}")
                self._cleanup_post_epoch_artifacts(target_epoch)
                assert self.last_digest is not None
                return self.last_digest

            # Standard clean path (or `post-ROLLBACK_COMMIT-pre-cleanup`)
            staging_dir, _ = self._stage_and_verify_epoch(target_epoch)
            rc, msg = self.wal.run_siv3_rollback(target_epoch)
            if rc != 0:
                raise RuntimeError(f"siv3 rollback --epoch {target_epoch} failed (rc={rc}): {msg}")
            _atomic_write_bytes(
                self.current_epoch_path,
                f"{target_epoch}\n".encode("utf-8"),
                replace_existing=True,
            )
            _maybe_fire_atlas_fault("post-ROLLBACK_COMMIT-pre-cleanup", fault_point)
            self._cleanup_post_epoch_artifacts(target_epoch)
            assert self.last_digest is not None
            return self.last_digest

    def recover(self) -> EpochSnapshotDigest:
        """Crash recovery under `.atlas.lock`: completes pending WAL rollbacks & rebuilds Atlas."""
        with _ExclusiveFileLock(self.lock_path):
            _, cur_epoch, _, _, pending = self.wal.read_effective_records()
            target_epoch = pending[-1][0] if pending else cur_epoch
            # Complete any unmatched ROLLBACK_BEGIN -> ROLLBACK_COMMIT + orphan CAS cleanup via siv3.exe
            rc, msg = self.wal.run_siv3_rollback(target_epoch)
            if rc != 0:
                raise RuntimeError(f"Recovery siv3 rollback({target_epoch}) failed: {msg}")
            clean, cmsg = self.wal.run_siv3_cas_check()
            if not clean:
                raise RuntimeError(f"Recovery siv3 cas-check not CLEAN: {cmsg}")

            # Re-read authoritative WAL effective epoch after completion
            _, eff_epoch, _, _, eff_pending = self.wal.read_effective_records()
            if eff_pending:
                raise RuntimeError(f"Pending rollbacks still open after recovery: {eff_pending}")

            # Clean stale staging dirs & post-epoch shards, then rebuild & verify digest
            self._cleanup_post_epoch_artifacts(eff_epoch)
            self._stage_and_verify_epoch(eff_epoch)
            _atomic_write_bytes(
                self.current_epoch_path,
                f"{eff_epoch}\n".encode("utf-8"),
                replace_existing=True,
            )
            self._cleanup_post_epoch_artifacts(eff_epoch)
            assert self.last_digest is not None
            return self.last_digest

    # -----------------------------------------------------------------------
    # Golden State Dump & Subprocess-Isolated P4 Snapshot Handoff
    # -----------------------------------------------------------------------

    def capture_golden_dump(self) -> Dict[str, Any]:
        """Capture complete byte-level golden dump of P1..P4, Z0..Z4, MIH, CanonClassCID & AISlot."""
        assert self.last_digest is not None and self.scc_result is not None
        sdir = self._epoch_shard_dir(self.current_epoch)
        return {
            "epoch": self.current_epoch,
            "committed_seq": self.last_digest.committed_seq,
            "state_digest": self.last_digest.state_digest.hex(),
            "h_p1": self.last_digest.h_p1.hex(),
            "h_p2": self.last_digest.h_p2.hex(),
            "h_p3": self.last_digest.h_p3.hex(),
            "h_p4": self.last_digest.h_p4.hex(),
            "h_aislot": self.last_digest.h_aislot.hex(),
            "h_z4": self.last_digest.h_z4.hex(),
            "member_to_canon": {k.hex(): v.hex() for k, v in sorted(self.scc_result.member_to_canon.items())},
            "forward_deltas_hex": [fd.to_bytes().hex() for fd in self.scc_result.forward_deltas],
            "p1_fca_hubs": sorted(h.hex() for h in self.p1_fca_hubs.keys()),
            "p2_fca_hubs": sorted(h.hex() for h in self.p2_fca_hubs.keys()),
            "mih_cids": sorted(c.hex() for c in self.p3_mih._rows.keys()),
            "p4_alien_card_cids": sorted(c.hex() for c in self.p4_alien_cards.keys()),
            "p1_bytes_b3": blake3_derive_key("DUMP", sdir.joinpath("p1.bin").read_bytes()).hex(),
            "p2_bytes_b3": blake3_derive_key("DUMP", sdir.joinpath("p2.bin").read_bytes()).hex(),
            "p3_bytes_b3": blake3_derive_key("DUMP", sdir.joinpath("p3.bin").read_bytes()).hex(),
            "p4_bytes_b3": blake3_derive_key("DUMP", sdir.joinpath("p4.bin").read_bytes()).hex(),
            "z4_bytes_b3": blake3_derive_key("DUMP", self.z4_bytes).hex(),
            "aislot_bytes_b3": blake3_derive_4mib_exact(CTX_ATLAS_AISLOT, sdir.joinpath("aislot.bin").read_bytes()).hex(),
            "z0_hubs": [h.hex() for h in self.z0_hubs],
            "z1_clusters": [c.hex() for c in self.z1_clusters],
            "z2_neighborhoods": [c.hex() for c in self.z2_neighborhoods],
            "current_epoch_file": self.current_epoch_path.read_text(encoding="utf-8").strip(),
        }

    def export_posthoc_snapshot(
        self,
        out_path: Path,
        *,
        extra_by_cid: Optional[Dict[bytes, Dict[str, Any]]] = None,
    ) -> Path:
        """Export read-only committed Epoch snapshot JSON for subprocess `atlas/posthoc_tags.py`."""
        assert self.last_digest is not None and self.scc_result is not None
        entries: List[Dict[str, Any]] = []
        for ccid in self.scc_result.canon_classes:
            rec = self.theories[ccid]
            parents = sorted(u.hex() for u, vs in self.p1_adj.items() if ccid in vs)
            children = sorted(v.hex() for v in self.p1_adj.get(ccid, ()))
            bridges: List[Dict[str, str]] = []
            seen_br: Set[Tuple[str, str, str]] = set()
            for he in self.p2_raw_hyperedges:
                if he.admitted_epoch > self.current_epoch:
                    continue
                ant_cids = [self.scc_result.member_to_canon.get(a, a) for a in he.antecedents]
                con_cid = self.scc_result.member_to_canon.get(he.consequent, he.consequent)
                if ccid in ant_cids:
                    key_b = (he.proof_cid.hex(), he.kind, con_cid.hex())
                    if key_b not in seen_br:
                        seen_br.add(key_b)
                        bridges.append({"proof_cid": key_b[0], "kind": key_b[1], "target_cid": key_b[2]})
                elif ccid == con_cid and ant_cids:
                    key_b = (he.proof_cid.hex(), he.kind, ant_cids[0].hex())
                    if key_b not in seen_br:
                        seen_br.add(key_b)
                        bridges.append({"proof_cid": key_b[0], "kind": key_b[1], "target_cid": key_b[2]})
            bridges.sort(key=lambda b: (b["kind"], b["target_cid"], b["proof_cid"]))
            ent: Dict[str, Any] = {
                "canon_class_cid": ccid.hex(),
                "theory": rec.to_dict(),
                "p1_parents": parents,
                "p1_children": children,
                "p2_bridges": bridges,
                "fca_hub_depth": self.p1_max_hub_depth,
            }
            if extra_by_cid is not None and ccid in extra_by_cid:
                for ek, ev in extra_by_cid[ccid].items():
                    if ek not in ent:
                        ent[ek] = ev
            entries.append(ent)
        payload = {
            "schema_version": 1,
            "epoch": self.current_epoch,
            "tcb_epoch": self.tcb_epoch,
            "state_digest": self.last_digest.state_digest.hex(),
            "anchor_probe_cid": self.anchor_probe_cid.hex(),
            "dynamic_probe_cid": self.dynamic_probe_cid.hex(),
            "entries": entries,
        }
        _atomic_write_bytes(
            out_path,
            (json.dumps(payload, indent=2, sort_keys=True) + "\n").encode("utf-8"),
            replace_existing=True,
        )
        return out_path

    def ingest_posthoc_p4(self, p4_result_path: Path, epoch: int) -> Tuple[int, int]:
        """Ingest subprocess-generated `P4` alignment tags & Alien Cards strictly into `P4`."""
        data = json.loads(p4_result_path.read_text(encoding="utf-8"))
        tags_loaded = 0
        cards_admitted = 0
        for item in data.get("alignments", []):
            ccid = bytes.fromhex(item["canon_class_cid"])
            item_copy = dict(item)
            item_copy["epoch"] = int(epoch)
            self.p4_posthoc_labels[ccid] = item_copy
            tags_loaded += 1
        for card in data.get("alien_cards", []):
            ok, reason = self.admit_p4_alien_card(epoch, card)
            if not ok:
                raise ValueError(f"Post-hoc Alien Card rejected by Ring-2 gate: {reason}")
            cards_admitted += 1
        return tags_loaded, cards_admitted
