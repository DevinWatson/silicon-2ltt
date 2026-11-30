"""Zero-float Cert-Plane Windows GPU runtime for Math Big Bang v2 (Plan v3.3).

Enforces the AGENTS.md shared-slot GPU protocol and Plan v3.3 VerifyQA hardening:
  * Strictly ZERO floats anywhere in this module (no float/complex, no `/`, no `pow`,
    no `time.perf_counter()`, no `ctypes.c_double`, no `getattr`/`eval`). Integer ns
    timing (`time.perf_counter_ns()`) and integer division (`//`) only.
  * Pins `C:\\Windows\\System32\\amdhip64_6.dll` and lazy-loads it ONLY when acquiring a
    GPU runner context (`HipModuleRunner`), NEVER on module import.
  * `GpuSlotLease` acquires `Global\\CodexThetaDisplayRecoveryGPU-v1` mutex -> scans
    `E:\\math-big-bang-v2\\run\\slot_{0..2}.lock` for dead-PID crash leaks -> non-blocking
    `WaitForSingleObject(sem, 0)` on `Global\\CodexThetaDisplayGPU-slots-v1` (3 slots) ->
    locks an exclusive `LockFileEx` PID lease file -> releases mutex.
  * Idempotent once-release guard + `SetConsoleCtrlHandler` cleanup + `seek(0)` before
    `msvcrt.locking` on `c:\\Users\\devin\\Desktop\\math\\ai-council\\GPU-BOARD.md`.
  * Exposes `hipStreamNonBlocking`, `hipGraphLaunch` capture/exec wrapper, integer ns
    sync budget tracker (`<= 500_000_000 ns` target, logical halving hint `> 400_000_000 ns`
    decoupled from logical epoch/`work_id`, hard-stop `> 1_500_000_000 ns`), tracked
    `<= 6_442_450_944` B (`6 GiB`) VRAM pool accounting, and canonical pure-integer
    `SplitMix64(BLAKE3_u64("SG3:RNG", seed || epoch || kernel_id || work_id))`.
  * Never touches TDR thresholds, driver, power, or display settings.
"""

from __future__ import annotations

import ctypes
import ctypes.wintypes as wt
try:
    import msvcrt
except ImportError:  # pragma: no cover (non-Windows)
    msvcrt = None  # type: ignore[assignment]
import os
import struct
import sys
import tempfile
import threading
import time
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path
from typing import Callable, Dict, List, Optional, Sequence, Tuple

# ---------------------------------------------------------------------------
# Frozen Paths, Kernel Sync Objects, and Integer Resource Ceilings
# ---------------------------------------------------------------------------

BOARD_PATH = Path(r"c:\Users\devin\Desktop\math\ai-council\GPU-BOARD.md")
RUN_DIR = Path(r"E:\math-big-bang-v2\run")
AMD_HIP_DLL = r"C:\Windows\System32\amdhip64_6.dll"

SEM_NAME = r"Global\CodexThetaDisplayGPU-slots-v1"
MUTEX_NAME = r"Global\CodexThetaDisplayRecoveryGPU-v1"
NUM_SLOTS = 3

SLOT_VRAM_LIMIT_BYTES = 6_442_450_944  # 6 GiB per shared GPU slot
SYNC_HALVE_HINT_NS = 400_000_000  # 400 ms logical sub-launch halving hint
SYNC_TARGET_NS = 500_000_000  # 500 ms target sync envelope
SYNC_HARD_STOP_NS = 1_500_000_000  # 1500 ms hard stop (prevents Windows TDR)

DEFAULT_BLOCK_THREADS = 256

# Win32 constants
WAIT_OBJECT_0 = 0x00000000
WAIT_ABANDONED = 0x00000080
WAIT_TIMEOUT = 0x00000102

GENERIC_READ = 0x80000000
GENERIC_WRITE = 0x40000000
FILE_SHARE_READ = 0x00000001
FILE_SHARE_WRITE = 0x00000002
FILE_SHARE_DELETE = 0x00000004
OPEN_ALWAYS = 4
FILE_ATTRIBUTE_NORMAL = 0x00000080
FILE_BEGIN = 0
LOCKFILE_FAIL_IMMEDIATELY = 0x00000001
LOCKFILE_EXCLUSIVE_LOCK = 0x00000002
PROCESS_QUERY_LIMITED_INFORMATION = 0x00001000
STILL_ACTIVE = 259
ERROR_ACCESS_DENIED = 5
INVALID_HANDLE_VALUE = ctypes.c_void_p(-1).value

# HIP constants
HIP_STREAM_NON_BLOCKING = 1
HIP_STREAM_CAPTURE_MODE_THREAD_LOCAL = 1
HIP_MEMCPY_HOST_TO_DEVICE = 1
HIP_MEMCPY_DEVICE_TO_HOST = 2
HIP_MEMCPY_DEVICE_TO_DEVICE = 3

# ---------------------------------------------------------------------------
# Pure-Integer Official BLAKE3-256 (Zero External Dependencies)
# ---------------------------------------------------------------------------

_MASK32 = 0xFFFFFFFF
_MASK64 = 0xFFFFFFFFFFFFFFFF

_B3_IV = (
    0x6A09E667,
    0xBB67AE85,
    0x3C6EF372,
    0xA54FF53A,
    0x510E527F,
    0x9B05688C,
    0x1F83D9AB,
    0x5BE0CD19,
)

_B3_MSG_PERM = (2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8)

_B3_CHUNK_START = 1 << 0
_B3_CHUNK_END = 1 << 1
_B3_PARENT = 1 << 2
_B3_ROOT = 1 << 3
_B3_KEYED_HASH = 1 << 4
_B3_DERIVE_KEY_CONTEXT = 1 << 5
_B3_DERIVE_KEY_MATERIAL = 1 << 6

_B3_BLOCK_LEN = 64
_B3_CHUNK_LEN = 1024


def _rotr32(x: int, n: int) -> int:
    return ((x >> n) | ((x << (32 - n)) & _MASK32)) & _MASK32


def _b3_g(state: List[int], a: int, b: int, c: int, d: int, mx: int, my: int) -> None:
    sa = (state[a] + state[b] + mx) & _MASK32
    sd = _rotr32(state[d] ^ sa, 16)
    sc = (state[c] + sd) & _MASK32
    sb = _rotr32(state[b] ^ sc, 12)
    sa = (sa + sb + my) & _MASK32
    sd = _rotr32(sd ^ sa, 8)
    sc = (sc + sd) & _MASK32
    sb = _rotr32(sb ^ sc, 7)
    state[a] = sa
    state[b] = sb
    state[c] = sc
    state[d] = sd


def _b3_round(state: List[int], m: List[int]) -> None:
    _b3_g(state, 0, 4, 8, 12, m[0], m[1])
    _b3_g(state, 1, 5, 9, 13, m[2], m[3])
    _b3_g(state, 2, 6, 10, 14, m[4], m[5])
    _b3_g(state, 3, 7, 11, 15, m[6], m[7])
    _b3_g(state, 0, 5, 10, 15, m[8], m[9])
    _b3_g(state, 1, 6, 11, 12, m[10], m[11])
    _b3_g(state, 2, 7, 8, 13, m[12], m[13])
    _b3_g(state, 3, 4, 9, 14, m[14], m[15])


def _b3_compress(
    cv: Sequence[int],
    block_words: Sequence[int],
    counter: int,
    block_len: int,
    flags: int,
) -> List[int]:
    state = [
        cv[0],
        cv[1],
        cv[2],
        cv[3],
        cv[4],
        cv[5],
        cv[6],
        cv[7],
        _B3_IV[0],
        _B3_IV[1],
        _B3_IV[2],
        _B3_IV[3],
        counter & _MASK32,
        (counter >> 32) & _MASK32,
        block_len & _MASK32,
        flags & _MASK32,
    ]
    m = list(block_words)
    _b3_round(state, m)
    for _ in range(6):
        m = [m[p] for p in _B3_MSG_PERM]
        _b3_round(state, m)
    for i in range(8):
        state[i] ^= state[i + 8]
        state[i + 8] ^= cv[i]
    return state


def _words_from_le_bytes(data: bytes) -> List[int]:
    n = len(data)
    if n < 64:
        data = data + (b"\x00" * (64 - n))
    return list(struct.unpack("<16I", data[:64]))


def _words_from_key_bytes(key: bytes) -> Tuple[int, ...]:
    if len(key) != 32:
        raise ValueError(f"BLAKE3 key must be 32 bytes, got {len(key)}")
    return struct.unpack("<8I", key)


class _Blake3Output:
    __slots__ = ("input_cv", "block_words", "counter", "block_len", "flags")

    def __init__(
        self,
        input_cv: Tuple[int, ...],
        block_words: List[int],
        counter: int,
        block_len: int,
        flags: int,
    ) -> None:
        self.input_cv = input_cv
        self.block_words = block_words
        self.counter = counter
        self.block_len = block_len
        self.flags = flags

    def chaining_value(self) -> Tuple[int, ...]:
        out = _b3_compress(
            self.input_cv,
            self.block_words,
            self.counter,
            self.block_len,
            self.flags,
        )
        return tuple(out[:8])

    def root_output_bytes(self, out_len: int = 32) -> bytes:
        buf = bytearray()
        out_block_counter = 0
        while len(buf) < out_len:
            words = _b3_compress(
                self.input_cv,
                self.block_words,
                out_block_counter,
                self.block_len,
                self.flags | _B3_ROOT,
            )
            buf.extend(struct.pack("<16I", *words))
            out_block_counter += 1
        return bytes(buf[:out_len])


class _Blake3ChunkState:
    __slots__ = ("cv", "chunk_counter", "buf", "blocks_compressed", "flags")

    def __init__(self, key_words: Tuple[int, ...], chunk_counter: int, flags: int) -> None:
        self.cv = key_words
        self.chunk_counter = chunk_counter
        self.buf = bytearray()
        self.blocks_compressed = 0
        self.flags = flags

    def length(self) -> int:
        return (_B3_BLOCK_LEN * self.blocks_compressed) + len(self.buf)

    def _start_flag(self) -> int:
        return _B3_CHUNK_START if self.blocks_compressed == 0 else 0

    def update(self, data: memoryview) -> None:
        pos = 0
        total = len(data)
        while pos < total:
            if len(self.buf) == _B3_BLOCK_LEN:
                words = _words_from_le_bytes(bytes(self.buf))
                out = _b3_compress(
                    self.cv,
                    words,
                    self.chunk_counter,
                    _B3_BLOCK_LEN,
                    self.flags | self._start_flag(),
                )
                self.cv = tuple(out[:8])
                self.blocks_compressed += 1
                self.buf.clear()
            want = _B3_BLOCK_LEN - len(self.buf)
            take = want if want < (total - pos) else (total - pos)
            self.buf.extend(data[pos : pos + take])
            pos += take

    def output(self) -> _Blake3Output:
        words = _words_from_le_bytes(bytes(self.buf))
        return _Blake3Output(
            self.cv,
            words,
            self.chunk_counter,
            len(self.buf),
            self.flags | self._start_flag() | _B3_CHUNK_END,
        )


def _b3_parent_output(
    left_cv: Tuple[int, ...],
    right_cv: Tuple[int, ...],
    key_words: Tuple[int, ...],
    flags: int,
) -> _Blake3Output:
    block_words = list(left_cv) + list(right_cv)
    return _Blake3Output(key_words, block_words, 0, _B3_BLOCK_LEN, _B3_PARENT | flags)


def _b3_hash_internal(
    key_words: Tuple[int, ...],
    flags: int,
    data: bytes,
    out_len: int = 32,
) -> bytes:
    mv = memoryview(data)
    chunk_state = _Blake3ChunkState(key_words, 0, flags)
    cv_stack: List[Tuple[int, ...]] = []
    pos = 0
    total = len(mv)

    while pos < total:
        if chunk_state.length() == _B3_CHUNK_LEN:
            chunk_cv = chunk_state.output().chaining_value()
            total_chunks = chunk_state.chunk_counter + 1
            new_cv = chunk_cv
            tc = total_chunks
            while (tc & 1) == 0:
                left_cv = cv_stack.pop()
                new_cv = _b3_parent_output(left_cv, new_cv, key_words, flags).chaining_value()
                tc >>= 1
            cv_stack.append(new_cv)
            chunk_state = _Blake3ChunkState(key_words, total_chunks, flags)
        want = _B3_CHUNK_LEN - chunk_state.length()
        take = want if want < (total - pos) else (total - pos)
        chunk_state.update(mv[pos : pos + take])
        pos += take

    output = chunk_state.output()
    while cv_stack:
        left_cv = cv_stack.pop()
        output = _b3_parent_output(left_cv, output.chaining_value(), key_words, flags)
    return output.root_output_bytes(out_len)


def blake3_hash(data: bytes, out_len: int = 32) -> bytes:
    """Official unkeyed BLAKE3-256 hash."""
    return _b3_hash_internal(_B3_IV, 0, data, out_len)


def blake3_keyed_hash(key: bytes, data: bytes, out_len: int = 32) -> bytes:
    """Official keyed BLAKE3-256 MAC (32-byte key)."""
    return _b3_hash_internal(_words_from_key_bytes(key), _B3_KEYED_HASH, data, out_len)


def blake3_derive_key(context: str, key_material: bytes, out_len: int = 32) -> bytes:
    """Official BLAKE3 derive_key mode with UTF-8/ASCII domain separation context."""
    ctx_bytes = context.encode("utf-8")
    ctx_key = _b3_hash_internal(_B3_IV, _B3_DERIVE_KEY_CONTEXT, ctx_bytes, 32)
    ctx_words = _words_from_key_bytes(ctx_key)
    return _b3_hash_internal(ctx_words, _B3_DERIVE_KEY_MATERIAL, key_material, out_len)


def blake3_u64(context: str, data: bytes) -> int:
    """First 8 bytes of BLAKE3_derive(context, data) decoded as little-endian u64."""
    digest = blake3_derive_key(context, data, 32)
    return int.from_bytes(digest[:8], "little")


# ---------------------------------------------------------------------------
# Canonical Counter-PRNG: SplitMix64(BLAKE3_u64("SG3:RNG", ...))
# ---------------------------------------------------------------------------

SG3_RNG_CONTEXT = "SG3:RNG"
BENCH_SEED_CONTEXT = "BENCH_V3_ALPHA_SEED"


def splitmix64_mix(z: int) -> int:
    """Canonical SplitMix64 finalizer (Steele-Lea-Flood)."""
    z = z & _MASK64
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & _MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & _MASK64
    return (z ^ (z >> 31)) & _MASK64


def sg3_rng_seed(seed: int, epoch: int, kernel_id: int, work_id: int) -> int:
    """Compute collision-free u64 seed BLAKE3_u64('SG3:RNG', seed||epoch||kernel_id||work_id)."""
    payload = struct.pack(
        "<QQQQ",
        int(seed) & _MASK64,
        int(epoch) & _MASK64,
        int(kernel_id) & _MASK64,
        int(work_id) & _MASK64,
    )
    return blake3_u64(SG3_RNG_CONTEXT, payload)


def sg3_rng_u64(seed: int, epoch: int, kernel_id: int, work_id: int) -> int:
    """Single canonical SplitMix64(BLAKE3_u64('SG3:RNG', seed||epoch||kernel_id||work_id)) draw."""
    return splitmix64_mix(sg3_rng_seed(seed, epoch, kernel_id, work_id))


class SplitMix64:
    """Deterministic pure-integer SplitMix64 stream seeded from BLAKE3_u64('SG3:RNG', ...)."""

    __slots__ = ("state",)

    def __init__(self, initial_state: int) -> None:
        self.state = int(initial_state) & _MASK64

    @classmethod
    def for_work(cls, seed: int, epoch: int, kernel_id: int, work_id: int) -> "SplitMix64":
        return cls(sg3_rng_seed(seed, epoch, kernel_id, work_id))

    def next_u64(self) -> int:
        self.state = (self.state + 0x9E3779B97F4A7C15) & _MASK64
        return splitmix64_mix(self.state)


def bench_v3_alpha_seed(index: int) -> Tuple[str, int]:
    """Return (64-char hex digest, LE u64) for BLAKE3_derive('BENCH_V3_ALPHA_SEED', index:u64_le)."""
    if index < 0:
        raise ValueError(f"seed index must be non-negative, got {index}")
    digest = blake3_derive_key(BENCH_SEED_CONTEXT, struct.pack("<Q", int(index)), 32)
    return digest.hex(), int.from_bytes(digest[:8], "little")


# ---------------------------------------------------------------------------
# Pure-Integer Sync Budget & Tracked VRAM Pool Accounting
# ---------------------------------------------------------------------------


class GpuSyncHardStopError(RuntimeError):
    """Raised when a GPU sync exceeds SYNC_HARD_STOP_NS (1_500_000_000 ns)."""


class GpuVramLimitError(MemoryError):
    """Raised when an allocation would exceed the 6 GiB per-slot VRAM ceiling."""


@dataclass(frozen=True)
class SyncDecision:
    elapsed_ns: int
    over_target: bool
    halve_physical_sublaunch: bool
    suggested_chunk: int


class SyncBudgetTracker:
    """Tracks integer perf_counter_ns() wall-clock sync durations.

    Policy (Plan v3.3):
      * target_ns     =   500_000_000 ns (500 ms)
      * halve_hint_ns =   400_000_000 ns (400 ms) -> signals physical sub-launch halving ONLY,
                                                     strictly decoupled from logical epoch/work_id
      * hard_stop_ns  = 1_500_000_000 ns (1500 ms) -> raises GpuSyncHardStopError
    """

    def __init__(
        self,
        target_ns: int = SYNC_TARGET_NS,
        halve_hint_ns: int = SYNC_HALVE_HINT_NS,
        hard_stop_ns: int = SYNC_HARD_STOP_NS,
    ) -> None:
        self.target_ns = int(target_ns)
        self.halve_hint_ns = int(halve_hint_ns)
        self.hard_stop_ns = int(hard_stop_ns)
        self.total_syncs = 0
        self.total_ns = 0
        self.max_ns = 0
        self.halve_hint_count = 0
        self.over_target_count = 0

    def record_sync(self, elapsed_ns: int, current_chunk: int = 1) -> SyncDecision:
        ns = int(elapsed_ns)
        if ns < 0:
            ns = 0
        self.total_syncs += 1
        self.total_ns += ns
        if ns > self.max_ns:
            self.max_ns = ns
        if ns > self.hard_stop_ns:
            raise GpuSyncHardStopError(
                f"GPU sync wall time {ns} ns exceeded hard stop {self.hard_stop_ns} ns; run stopped"
            )
        halve = ns > self.halve_hint_ns
        over = ns > self.target_ns
        if halve:
            self.halve_hint_count += 1
        if over:
            self.over_target_count += 1
        cur = max(1, int(current_chunk))
        suggested = max(1, cur // 2) if halve else cur
        return SyncDecision(
            elapsed_ns=ns,
            over_target=over,
            halve_physical_sublaunch=halve,
            suggested_chunk=suggested,
        )


def split_logical_range(start_work_id: int, count: int, physical_chunk: int) -> List[Tuple[int, int]]:
    """Split [start_work_id, start_work_id + count) into physical sub-launch slices.

    Preserves exact logical work_id ordering regardless of physical_chunk halving.
    """
    if count < 0:
        raise ValueError(f"count must be >= 0, got {count}")
    chunk = max(1, int(physical_chunk))
    slices: List[Tuple[int, int]] = []
    cur = int(start_work_id)
    end = cur + int(count)
    while cur < end:
        step = chunk if (end - cur) >= chunk else (end - cur)
        slices.append((cur, step))
        cur += step
    return slices


class VramPoolTracker:
    """Exact byte-level VRAM pool accounting enforcing <= 6_442_450_944 B (6 GiB)."""

    def __init__(self, limit_bytes: int = SLOT_VRAM_LIMIT_BYTES) -> None:
        self.limit_bytes = int(limit_bytes)
        self.live_allocs: Dict[int, int] = {}
        self.live_bytes = 0
        self.peak_bytes = 0
        self.total_allocs = 0
        self.total_frees = 0

    def reserve_check(self, nbytes: int) -> int:
        req = max(1, int(nbytes))
        if (self.live_bytes + req) > self.limit_bytes:
            raise GpuVramLimitError(
                f"VRAM pool cap exceeded: live={self.live_bytes} + req={req} > limit={self.limit_bytes}"
            )
        return req

    def record_alloc(self, ptr_key: int, nbytes: int) -> None:
        req = self.reserve_check(nbytes)
        self.live_allocs[int(ptr_key)] = req
        self.live_bytes += req
        if self.live_bytes > self.peak_bytes:
            self.peak_bytes = self.live_bytes
        self.total_allocs += 1

    def record_free(self, ptr_key: int) -> int:
        freed = self.live_allocs.pop(int(ptr_key), 0)
        if freed > 0:
            self.live_bytes -= freed
            self.total_frees += 1
        return freed


# ---------------------------------------------------------------------------
# Windows Kernel32 Bindings, Board Locking & Hardened GpuSlotLease
# ---------------------------------------------------------------------------


class _OVERLAPPED(ctypes.Structure):
    _fields_ = [
        ("Internal", ctypes.c_size_t),
        ("InternalHigh", ctypes.c_size_t),
        ("Offset", wt.DWORD),
        ("OffsetHigh", wt.DWORD),
        ("hEvent", wt.HANDLE),
    ]


_CTRL_HANDLER_TYPE = ctypes.WINFUNCTYPE(wt.BOOL, wt.DWORD) if hasattr(ctypes, "WINFUNCTYPE") and wt is not None else None


def utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def _setup_kernel32() -> ctypes.WinDLL:
    k32 = ctypes.WinDLL("kernel32", use_last_error=True)

    k32.CreateMutexW.argtypes = [wt.LPVOID, wt.BOOL, wt.LPCWSTR]
    k32.CreateMutexW.restype = wt.HANDLE

    k32.CreateSemaphoreW.argtypes = [wt.LPVOID, wt.LONG, wt.LONG, wt.LPCWSTR]
    k32.CreateSemaphoreW.restype = wt.HANDLE

    k32.WaitForSingleObject.argtypes = [wt.HANDLE, wt.DWORD]
    k32.WaitForSingleObject.restype = wt.DWORD

    k32.ReleaseSemaphore.argtypes = [wt.HANDLE, wt.LONG, ctypes.POINTER(wt.LONG)]
    k32.ReleaseSemaphore.restype = wt.BOOL

    k32.ReleaseMutex.argtypes = [wt.HANDLE]
    k32.ReleaseMutex.restype = wt.BOOL

    k32.CloseHandle.argtypes = [wt.HANDLE]
    k32.CloseHandle.restype = wt.BOOL

    k32.Sleep.argtypes = [wt.DWORD]
    k32.Sleep.restype = None

    k32.CreateFileW.argtypes = [
        wt.LPCWSTR,
        wt.DWORD,
        wt.DWORD,
        wt.LPVOID,
        wt.DWORD,
        wt.DWORD,
        wt.HANDLE,
    ]
    k32.CreateFileW.restype = wt.HANDLE

    k32.LockFileEx.argtypes = [
        wt.HANDLE,
        wt.DWORD,
        wt.DWORD,
        wt.DWORD,
        wt.DWORD,
        ctypes.POINTER(_OVERLAPPED),
    ]
    k32.LockFileEx.restype = wt.BOOL

    k32.UnlockFileEx.argtypes = [
        wt.HANDLE,
        wt.DWORD,
        wt.DWORD,
        wt.DWORD,
        ctypes.POINTER(_OVERLAPPED),
    ]
    k32.UnlockFileEx.restype = wt.BOOL

    k32.ReadFile.argtypes = [
        wt.HANDLE,
        wt.LPVOID,
        wt.DWORD,
        ctypes.POINTER(wt.DWORD),
        wt.LPVOID,
    ]
    k32.ReadFile.restype = wt.BOOL

    k32.WriteFile.argtypes = [
        wt.HANDLE,
        wt.LPCVOID,
        wt.DWORD,
        ctypes.POINTER(wt.DWORD),
        wt.LPVOID,
    ]
    k32.WriteFile.restype = wt.BOOL

    k32.SetFilePointerEx.argtypes = [
        wt.HANDLE,
        ctypes.c_int64,
        ctypes.POINTER(ctypes.c_int64),
        wt.DWORD,
    ]
    k32.SetFilePointerEx.restype = wt.BOOL

    k32.SetEndOfFile.argtypes = [wt.HANDLE]
    k32.SetEndOfFile.restype = wt.BOOL

    k32.FlushFileBuffers.argtypes = [wt.HANDLE]
    k32.FlushFileBuffers.restype = wt.BOOL

    k32.OpenProcess.argtypes = [wt.DWORD, wt.BOOL, wt.DWORD]
    k32.OpenProcess.restype = wt.HANDLE

    k32.GetExitCodeProcess.argtypes = [wt.HANDLE, ctypes.POINTER(wt.DWORD)]
    k32.GetExitCodeProcess.restype = wt.BOOL

    k32.SetConsoleCtrlHandler.argtypes = [_CTRL_HANDLER_TYPE, wt.BOOL]
    k32.SetConsoleCtrlHandler.restype = wt.BOOL

    k32.GetModuleHandleW.argtypes = [wt.LPCWSTR]
    k32.GetModuleHandleW.restype = wt.HANDLE

    return k32


def _pid_is_alive(k32: ctypes.WinDLL, pid: int) -> bool:
    if pid <= 0:
        return False
    if pid == os.getpid():
        return True
    h = k32.OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, False, wt.DWORD(pid))
    if not h:
        err = ctypes.get_last_error()
        return err == ERROR_ACCESS_DENIED
    code = wt.DWORD(0)
    ok = k32.GetExitCodeProcess(h, ctypes.byref(code))
    k32.CloseHandle(h)
    return bool(ok and code.value == STILL_ACTIVE)


def _open_slot_file(k32: ctypes.WinDLL, path: Path) -> int:
    h = k32.CreateFileW(
        str(path),
        GENERIC_READ | GENERIC_WRITE,
        FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
        None,
        OPEN_ALWAYS,
        FILE_ATTRIBUTE_NORMAL,
        None,
    )
    if not h or h == INVALID_HANDLE_VALUE:
        raise OSError(f"CreateFileW({path}) failed: winerr={ctypes.get_last_error()}")
    return int(h)


def _try_lock_slot_file(k32: ctypes.WinDLL, handle: int) -> bool:
    ov = _OVERLAPPED()
    ok = k32.LockFileEx(
        wt.HANDLE(handle),
        LOCKFILE_EXCLUSIVE_LOCK | LOCKFILE_FAIL_IMMEDIATELY,
        0,
        1,
        0,
        ctypes.byref(ov),
    )
    return bool(ok)


def _unlock_slot_file(k32: ctypes.WinDLL, handle: int) -> None:
    ov = _OVERLAPPED()
    k32.UnlockFileEx(wt.HANDLE(handle), 0, 1, 0, ctypes.byref(ov))


def _read_slot_file(k32: ctypes.WinDLL, handle: int) -> str:
    k32.SetFilePointerEx(wt.HANDLE(handle), 0, None, FILE_BEGIN)
    buf = ctypes.create_string_buffer(512)
    nread = wt.DWORD(0)
    ok = k32.ReadFile(wt.HANDLE(handle), buf, 512, ctypes.byref(nread), None)
    if not ok:
        return ""
    return buf.raw[: nread.value].decode("utf-8", "replace")


def _write_slot_file(k32: ctypes.WinDLL, handle: int, text: str) -> None:
    raw = text.encode("utf-8")
    k32.SetFilePointerEx(wt.HANDLE(handle), 0, None, FILE_BEGIN)
    k32.SetEndOfFile(wt.HANDLE(handle))
    written = wt.DWORD(0)
    if raw:
        ok = k32.WriteFile(wt.HANDLE(handle), raw, len(raw), ctypes.byref(written), None)
        if not ok or written.value != len(raw):
            raise OSError(f"WriteFile on slot lease failed: winerr={ctypes.get_last_error()}")
    k32.FlushFileBuffers(wt.HANDLE(handle))


def _parse_active_pid(body: str) -> Optional[int]:
    """Parse 'state=ACTIVE pid=<int>' from a slot lease file."""
    state = ""
    pid_val: Optional[int] = None
    for tok in body.strip().split():
        if tok.startswith("state="):
            state = tok[6:]
        elif tok.startswith("pid="):
            s = tok[4:]
            if s.isdigit():
                pid_val = int(s)
    if state == "ACTIVE" and pid_val is not None:
        return pid_val
    return None


def append_board(line: str, board_path: Optional[Path] = BOARD_PATH, create_if_missing: bool = False) -> None:
    """Append one markdown table line to GPU-BOARD.md using seek(0) + msvcrt.locking."""
    if board_path is None:
        return
    if not board_path.exists():
        if not create_if_missing:
            return
        board_path.parent.mkdir(parents=True, exist_ok=True)
        board_path.write_bytes(b"")
    k32 = _setup_kernel32()
    payload = ("\n" + line.strip() + "\n").encode("utf-8")
    with open(board_path, "r+b") as f:
        fd = f.fileno()
        locked = False
        for _ in range(100):
            f.seek(0)
            try:
                msvcrt.locking(fd, msvcrt.LK_LOCK, 1)
                locked = True
                break
            except OSError:
                k32.Sleep(20)
        if not locked:
            raise TimeoutError(f"Timed out locking board file {board_path}")
        try:
            f.seek(0, os.SEEK_END)
            f.write(payload)
            f.flush()
            os.fsync(fd)
        finally:
            f.seek(0)
            msvcrt.locking(fd, msvcrt.LK_UNLCK, 1)


class GpuSlotLease:
    """Acquire 1 shared GPU slot backed by an exclusive LockFileEx PID lease file.

    Acquisition protocol:
      1. Acquire `Global\\CodexThetaDisplayRecoveryGPU-v1` mutex.
      2. Inspect `slot_{0..2}.lock` inside `run_dir`: if any slot file can be exclusively
         locked via `LockFileEx(..., LOCKFILE_FAIL_IMMEDIATELY)` while its recorded state
         is `ACTIVE` for a verified-dead PID, mark it `RECOVERED_STALE`, record the recovery
         note, and post 1 release to the semaphore (bounding crash-leak recovery cleanly).
      3. Perform non-blocking `WaitForSingleObject(sem, 0)` on `Global\\CodexThetaDisplayGPU-slots-v1`
         (NEVER blocks on semaphore while holding the exclusive mutex!).
      4. Lock an available `slot_{0..2}.lock`, write `state=ACTIVE pid=<pid> ...` + flush.
      5. Release mutex.
    Release protocol:
      * Idempotent once-release guard prevents double-release between `SetConsoleCtrlHandler`
        and `__exit__`.
    """

    def __init__(
        self,
        who: str,
        what: str,
        evidence: str,
        max_wait_ms: int = 600_000,
        poll_ms: int = 100,
        run_dir: Path = RUN_DIR,
        board_path: Optional[Path] = BOARD_PATH,
        sem_name: str = SEM_NAME,
        mutex_name: str = MUTEX_NAME,
        num_slots: int = NUM_SLOTS,
        register_ctrl_handler: bool = True,
    ) -> None:
        self.who = who
        self.what = what
        self.evidence = evidence
        self.max_wait_ns = int(max_wait_ms) * 1_000_000
        self.poll_ms = max(1, int(poll_ms))
        self.run_dir = Path(run_dir)
        self.board_path = board_path
        self.sem_name = sem_name
        self.mutex_name = mutex_name
        self.num_slots = int(num_slots)
        self.register_ctrl_handler = bool(register_ctrl_handler)

        self.k32 = _setup_kernel32()
        self.sem: Optional[int] = None
        self.mutex: Optional[int] = None
        self.slot_idx: Optional[int] = None
        self.slot_handle: Optional[int] = None
        self.slot_path: Optional[Path] = None
        self.held = False
        self._released = False
        self._release_lock = threading.Lock()
        self._ctrl_cb: Optional[_CTRL_HANDLER_TYPE] = None
        self._ctrl_registered = False

        self.t_start_ns = 0
        self.status = "stopped"
        self.note = "not started"
        self.wall_ms = 0
        self.stale_recoveries: List[str] = []

    def _scan_and_recover_stale_slots_locked(self) -> None:
        """Called ONLY while holding self.mutex. Recovers slots leaked by dead PIDs."""
        my_pid = os.getpid()
        for idx in range(self.num_slots):
            sp = self.run_dir.joinpath(f"slot_{idx}.lock")
            if not sp.exists():
                continue
            h = _open_slot_file(self.k32, sp)
            try:
                if not _try_lock_slot_file(self.k32, h):
                    continue
                try:
                    body = _read_slot_file(self.k32, h)
                    stale_pid = _parse_active_pid(body)
                    if stale_pid is not None and stale_pid != my_pid and not _pid_is_alive(self.k32, stale_pid):
                        rec_note = f"slot_{idx} recovered stale_pid={stale_pid} by pid={my_pid} at {utc_now()}"
                        _write_slot_file(
                            self.k32,
                            h,
                            f"state=RECOVERED_STALE old_pid={stale_pid} by_pid={my_pid} ts={utc_now()}\n",
                        )
                        if self.sem:
                            self.k32.ReleaseSemaphore(wt.HANDLE(self.sem), 1, None)
                        self.stale_recoveries.append(rec_note)
                finally:
                    _unlock_slot_file(self.k32, h)
            finally:
                self.k32.CloseHandle(wt.HANDLE(h))

    def _claim_slot_file_locked(self) -> Tuple[int, int, Path]:
        """Called ONLY while holding self.mutex and after acquiring 1 semaphore token."""
        my_pid = os.getpid()
        for idx in range(self.num_slots):
            sp = self.run_dir.joinpath(f"slot_{idx}.lock")
            h = _open_slot_file(self.k32, sp)
            if _try_lock_slot_file(self.k32, h):
                _write_slot_file(
                    self.k32,
                    h,
                    f"state=ACTIVE pid={my_pid} slot={idx} ts={utc_now()} who={self.who}\n",
                )
                return idx, h, sp
            self.k32.CloseHandle(wt.HANDLE(h))
        raise RuntimeError(f"Semaphore granted slot but all {self.num_slots} lock files in {self.run_dir} are busy")

    def _install_ctrl_handler(self) -> None:
        if not self.register_ctrl_handler or self._ctrl_registered:
            return

        def _handler(ctrl_type: int) -> bool:
            self._release_once(status="stopped", note=f"console ctrl event {int(ctrl_type)}")
            return False

        self._ctrl_cb = _CTRL_HANDLER_TYPE(_handler)
        if self.k32.SetConsoleCtrlHandler(self._ctrl_cb, True):
            self._ctrl_registered = True

    def _remove_ctrl_handler(self) -> None:
        if self._ctrl_registered and self._ctrl_cb is not None:
            self.k32.SetConsoleCtrlHandler(self._ctrl_cb, False)
            self._ctrl_registered = False
            self._ctrl_cb = None

    def _close_sync_handles(self) -> None:
        if self.sem:
            self.k32.CloseHandle(wt.HANDLE(self.sem))
            self.sem = None
        if self.mutex:
            self.k32.CloseHandle(wt.HANDLE(self.mutex))
            self.mutex = None

    def __enter__(self) -> "GpuSlotLease":
        self.run_dir.mkdir(parents=True, exist_ok=True)
        sem_h = self.k32.CreateSemaphoreW(None, self.num_slots, self.num_slots, self.sem_name)
        if not sem_h:
            raise RuntimeError(f"CreateSemaphoreW({self.sem_name}) failed: winerr={ctypes.get_last_error()}")
        self.sem = int(sem_h)

        mut_h = self.k32.CreateMutexW(None, False, self.mutex_name)
        if not mut_h:
            self._close_sync_handles()
            raise RuntimeError(f"CreateMutexW({self.mutex_name}) failed: winerr={ctypes.get_last_error()}")
        self.mutex = int(mut_h)

        deadline_ns = time.perf_counter_ns() + self.max_wait_ns
        while True:
            st_m = self.k32.WaitForSingleObject(wt.HANDLE(self.mutex), 250)
            if st_m in (WAIT_OBJECT_0, WAIT_ABANDONED):
                acquired_sem = False
                try:
                    self._scan_and_recover_stale_slots_locked()
                    st_s = self.k32.WaitForSingleObject(wt.HANDLE(self.sem), 0)
                    if st_s == WAIT_OBJECT_0:
                        acquired_sem = True
                        idx, h, sp = self._claim_slot_file_locked()
                        self.slot_idx = idx
                        self.slot_handle = h
                        self.slot_path = sp
                        self.held = True
                        self._released = False
                except BaseException:
                    if acquired_sem and self.sem:
                        self.k32.ReleaseSemaphore(wt.HANDLE(self.sem), 1, None)
                    self.k32.ReleaseMutex(wt.HANDLE(self.mutex))
                    self._close_sync_handles()
                    raise
                self.k32.ReleaseMutex(wt.HANDLE(self.mutex))
                if self.held:
                    break
            if time.perf_counter_ns() >= deadline_ns:
                self._close_sync_handles()
                raise TimeoutError(
                    f"Timed out waiting for GPU shared slot {self.sem_name} / mutex {self.mutex_name}"
                )
            self.k32.Sleep(self.poll_ms)

        self._install_ctrl_handler()
        self.t_start_ns = time.perf_counter_ns()
        stale_msg = ""
        if self.stale_recoveries:
            stale_msg = f"; recovered_stale={len(self.stale_recoveries)}"
        append_board(
            f"| {utc_now()} (UTC) | requesting shared slot | {self.who} | "
            f"{self.what}; holding slot_{self.slot_idx} of {self.sem_name}{stale_msg}; "
            f"stop on HIP/runtime error or mismatch; no TDR/driver/display changes | "
            f"evidence {self.evidence} |",
            board_path=self.board_path,
        )
        return self

    def set_outcome(self, status: str, note: str) -> None:
        self.status = status
        self.note = note

    def _release_once(self, status: Optional[str] = None, note: Optional[str] = None) -> None:
        with self._release_lock:
            if self._released:
                return
            self._released = True
            was_held = self.held
            self.held = False

        if status is not None:
            self.status = status
        if note is not None:
            self.note = note
        self.wall_ms = (
            (time.perf_counter_ns() - self.t_start_ns) // 1_000_000 if self.t_start_ns else 0
        )

        slot_tag = f"slot_{self.slot_idx}" if self.slot_idx is not None else "slot_none"
        if self.slot_handle is not None:
            try:
                _write_slot_file(
                    self.k32,
                    self.slot_handle,
                    f"state=RELEASED pid={os.getpid()} slot={self.slot_idx} ts={utc_now()}\n",
                )
            except OSError:
                pass
            try:
                _unlock_slot_file(self.k32, self.slot_handle)
            except OSError:
                pass
            self.k32.CloseHandle(wt.HANDLE(self.slot_handle))
            self.slot_handle = None

        if was_held and self.sem:
            self.k32.ReleaseSemaphore(wt.HANDLE(self.sem), 1, None)

        self._remove_ctrl_handler()
        self._close_sync_handles()

        if was_held:
            append_board(
                f"| {utc_now()} (UTC) | {self.status} | {self.who} | "
                f"{self.what}: {self.note}, wall_ms={self.wall_ms}; {slot_tag} released; "
                f"no TDR/driver/display changes | evidence {self.evidence} |",
                board_path=self.board_path,
            )

    def release(self) -> None:
        """Idempotent manual release hook."""
        self._release_once()

    def __exit__(self, exc_type, exc_val, exc_tb) -> None:
        if exc_type is not None:
            self._release_once(status="stopped", note=f"{exc_type.__name__}: {exc_val}")
        else:
            self._release_once()


# ---------------------------------------------------------------------------
# Lazy-Loaded AMD HIP Runner (`hipStreamNonBlocking`, `hipGraphLaunch`, 6 GiB Cap)
# ---------------------------------------------------------------------------


def is_hip_dll_loaded() -> bool:
    """Return True iff amdhip64_6.dll is currently mapped into this process."""
    k32 = _setup_kernel32()
    return bool(k32.GetModuleHandleW("amdhip64_6.dll"))


class HipGraphExec:
    """Handle wrapping a captured and instantiated HIP graph executable."""

    __slots__ = ("_runner", "graph_exec", "closed")

    def __init__(self, runner: "HipModuleRunner", graph_exec: ctypes.c_void_p) -> None:
        self._runner = runner
        self.graph_exec = graph_exec
        self.closed = False

    def launch(self, current_chunk: int = 1) -> SyncDecision:
        if self.closed:
            raise RuntimeError("HipGraphExec already destroyed")
        return self._runner.launch_graph(self.graph_exec, current_chunk=current_chunk)

    def close(self) -> None:
        if not self.closed and self.graph_exec and self.graph_exec.value:
            self.closed = True
            self._runner._destroy_graph_exec(self.graph_exec)
            self.graph_exec = ctypes.c_void_p()


class HipModuleRunner:
    """Lazy-loaded `amdhip64_6.dll` runner with non-blocking stream, graph launch, and 6 GiB cap."""

    def __init__(
        self,
        hsaco_path: Optional[Path] = None,
        vram_limit_bytes: int = SLOT_VRAM_LIMIT_BYTES,
        sync_target_ns: int = SYNC_TARGET_NS,
        sync_halve_hint_ns: int = SYNC_HALVE_HINT_NS,
        sync_hard_stop_ns: int = SYNC_HARD_STOP_NS,
    ) -> None:
        self.dll = ctypes.CDLL(AMD_HIP_DLL)
        self._bind()

        self.module = ctypes.c_void_p()
        self.stream = ctypes.c_void_p()
        self.funcs: Dict[str, ctypes.c_void_p] = {}
        self.live_ptrs: Dict[int, ctypes.c_void_p] = {}
        self.vram_pool = VramPoolTracker(limit_bytes=vram_limit_bytes)
        self.sync_tracker = SyncBudgetTracker(
            target_ns=sync_target_ns,
            halve_hint_ns=sync_halve_hint_ns,
            hard_stop_ns=sync_hard_stop_ns,
        )

        self._check(self.dll.hipInit(0), "hipInit")
        self._check(self.dll.hipSetDevice(0), "hipSetDevice")

        nm = ctypes.create_string_buffer(256)
        self._check(self.dll.hipDeviceGetName(nm, 256, 0), "hipDeviceGetName")
        self.device_name = nm.value.decode("utf-8", "replace")

        ver = ctypes.c_int()
        self._check(self.dll.hipRuntimeGetVersion(ctypes.byref(ver)), "hipRuntimeGetVersion")
        self.runtime_ver = int(ver.value)

        free_b = ctypes.c_size_t()
        total_b = ctypes.c_size_t()
        self._check(self.dll.hipMemGetInfo(ctypes.byref(free_b), ctypes.byref(total_b)), "hipMemGetInfo")
        self.free_bytes_at_init = int(free_b.value)
        self.total_bytes_at_init = int(total_b.value)

        self._check(
            self.dll.hipStreamCreateWithFlags(ctypes.byref(self.stream), HIP_STREAM_NON_BLOCKING),
            "hipStreamCreateWithFlags(hipStreamNonBlocking)",
        )

        self._hsaco: Optional[bytes] = None
        if hsaco_path is not None:
            data = Path(hsaco_path).read_bytes()
            if not data:
                raise RuntimeError(f"Empty HSACO at {hsaco_path}")
            self._hsaco = data
            self._check(
                self.dll.hipModuleLoadData(ctypes.byref(self.module), self._hsaco),
                "hipModuleLoadData",
            )

    def _bind(self) -> None:
        H = ctypes.c_void_p
        PH = ctypes.POINTER(H)
        d = self.dll

        d.hipInit.argtypes = [ctypes.c_uint32]
        d.hipInit.restype = ctypes.c_int

        d.hipSetDevice.argtypes = [ctypes.c_int]
        d.hipSetDevice.restype = ctypes.c_int

        d.hipDeviceGetName.argtypes = [ctypes.c_char_p, ctypes.c_int, ctypes.c_int]
        d.hipDeviceGetName.restype = ctypes.c_int

        d.hipRuntimeGetVersion.argtypes = [ctypes.POINTER(ctypes.c_int)]
        d.hipRuntimeGetVersion.restype = ctypes.c_int

        d.hipMemGetInfo.argtypes = [ctypes.POINTER(ctypes.c_size_t), ctypes.POINTER(ctypes.c_size_t)]
        d.hipMemGetInfo.restype = ctypes.c_int

        d.hipStreamCreateWithFlags.argtypes = [PH, ctypes.c_uint32]
        d.hipStreamCreateWithFlags.restype = ctypes.c_int

        d.hipStreamDestroy.argtypes = [H]
        d.hipStreamDestroy.restype = ctypes.c_int

        d.hipStreamSynchronize.argtypes = [H]
        d.hipStreamSynchronize.restype = ctypes.c_int

        d.hipStreamBeginCapture.argtypes = [H, ctypes.c_int]
        d.hipStreamBeginCapture.restype = ctypes.c_int

        d.hipStreamEndCapture.argtypes = [H, PH]
        d.hipStreamEndCapture.restype = ctypes.c_int

        d.hipGraphInstantiate.argtypes = [PH, H, PH, ctypes.c_char_p, ctypes.c_size_t]
        d.hipGraphInstantiate.restype = ctypes.c_int

        d.hipGraphLaunch.argtypes = [H, H]
        d.hipGraphLaunch.restype = ctypes.c_int

        d.hipGraphExecDestroy.argtypes = [H]
        d.hipGraphExecDestroy.restype = ctypes.c_int

        d.hipGraphDestroy.argtypes = [H]
        d.hipGraphDestroy.restype = ctypes.c_int

        d.hipMalloc.argtypes = [PH, ctypes.c_size_t]
        d.hipMalloc.restype = ctypes.c_int

        d.hipFree.argtypes = [H]
        d.hipFree.restype = ctypes.c_int

        d.hipMemcpy.argtypes = [H, ctypes.c_void_p, ctypes.c_size_t, ctypes.c_int]
        d.hipMemcpy.restype = ctypes.c_int

        d.hipMemcpyAsync.argtypes = [H, ctypes.c_void_p, ctypes.c_size_t, ctypes.c_int, H]
        d.hipMemcpyAsync.restype = ctypes.c_int

        d.hipMemset.argtypes = [H, ctypes.c_int, ctypes.c_size_t]
        d.hipMemset.restype = ctypes.c_int

        d.hipMemsetAsync.argtypes = [H, ctypes.c_int, ctypes.c_size_t, H]
        d.hipMemsetAsync.restype = ctypes.c_int

        d.hipModuleLoadData.argtypes = [PH, ctypes.c_void_p]
        d.hipModuleLoadData.restype = ctypes.c_int

        d.hipModuleUnload.argtypes = [H]
        d.hipModuleUnload.restype = ctypes.c_int

        d.hipModuleGetFunction.argtypes = [PH, H, ctypes.c_char_p]
        d.hipModuleGetFunction.restype = ctypes.c_int

        d.hipModuleLaunchKernel.argtypes = [
            H,
            ctypes.c_uint32,
            ctypes.c_uint32,
            ctypes.c_uint32,
            ctypes.c_uint32,
            ctypes.c_uint32,
            ctypes.c_uint32,
            ctypes.c_uint32,
            H,
            PH,
            PH,
        ]
        d.hipModuleLaunchKernel.restype = ctypes.c_int

        d.hipDeviceSynchronize.argtypes = []
        d.hipDeviceSynchronize.restype = ctypes.c_int

    @staticmethod
    def _check(code: int, op: str) -> None:
        if code != 0:
            raise RuntimeError(f"HIP_RUNTIME_ERROR {op}: code={code}; run stopped")

    def get_func(self, name: str) -> ctypes.c_void_p:
        if name not in self.funcs:
            fn = ctypes.c_void_p()
            self._check(
                self.dll.hipModuleGetFunction(ctypes.byref(fn), self.module, name.encode("ascii")),
                f"hipModuleGetFunction({name})",
            )
            self.funcs[name] = fn
        return self.funcs[name]

    def alloc(self, nbytes: int) -> ctypes.c_void_p:
        req = self.vram_pool.reserve_check(nbytes)
        ptr = ctypes.c_void_p()
        self._check(self.dll.hipMalloc(ctypes.byref(ptr), req), "hipMalloc")
        key = int(ptr.value)
        self.vram_pool.record_alloc(key, req)
        self.live_ptrs[key] = ptr
        return ptr

    def free(self, ptr: Optional[ctypes.c_void_p]) -> None:
        if ptr is not None and ptr.value:
            key = int(ptr.value)
            self.live_ptrs.pop(key, None)
            self.vram_pool.record_free(key)
            self._check(self.dll.hipFree(ptr), "hipFree")

    def free_all(self) -> None:
        for p in list(self.live_ptrs.values()):
            self.free(p)

    def memset_async(self, dst: ctypes.c_void_p, byte_val: int, nbytes: int) -> None:
        self._check(
            self.dll.hipMemsetAsync(dst, int(byte_val) & 0xFF, int(nbytes), self.stream),
            "hipMemsetAsync",
        )

    def zeros(self, nbytes: int) -> ctypes.c_void_p:
        ptr = self.alloc(nbytes)
        self.memset_async(ptr, 0, max(1, int(nbytes)))
        self.sync_stream()
        return ptr

    def upload_bytes(self, data: bytes) -> ctypes.c_void_p:
        mv = memoryview(data)
        if mv.format not in ("B", "b", "H", "h", "I", "i", "L", "l", "Q", "q"):
            raise TypeError(f"Only integer buffers permitted on Cert Plane, got format={mv.format!r}")
        if not mv.c_contiguous:
            raise TypeError("Buffer must be C-contiguous")
        raw = bytes(mv)
        nbytes = len(raw)
        ptr = self.alloc(max(1, nbytes))
        if nbytes > 0:
            buf = (ctypes.c_uint8 * nbytes).from_buffer_copy(raw)
            self._check(
                self.dll.hipMemcpyAsync(
                    ptr,
                    ctypes.byref(buf),
                    nbytes,
                    HIP_MEMCPY_HOST_TO_DEVICE,
                    self.stream,
                ),
                "hipMemcpyAsync H2D",
            )
            self.sync_stream()
        return ptr

    def download_bytes(self, ptr: ctypes.c_void_p, nbytes: int) -> bytes:
        n = int(nbytes)
        if n <= 0:
            return b""
        buf = (ctypes.c_uint8 * n)()
        self._check(
            self.dll.hipMemcpyAsync(
                ctypes.byref(buf),
                ptr,
                n,
                HIP_MEMCPY_DEVICE_TO_HOST,
                self.stream,
            ),
            "hipMemcpyAsync D2H",
        )
        self.sync_stream()
        return bytes(buf)

    def enqueue_kernel(
        self,
        fn_name: str,
        total_threads: int,
        args: Sequence,
        block_x: int = DEFAULT_BLOCK_THREADS,
        shared_mem_bytes: int = 0,
    ) -> None:
        fn = self.get_func(fn_name)
        bx = max(1, int(block_x))
        grid_x = max(1, (int(total_threads) + bx - 1) // bx)
        argv = (ctypes.c_void_p * len(args))(*[ctypes.addressof(a) for a in args])
        self._check(
            self.dll.hipModuleLaunchKernel(
                fn,
                grid_x,
                1,
                1,
                bx,
                1,
                1,
                int(shared_mem_bytes),
                self.stream,
                argv,
                None,
            ),
            f"hipModuleLaunchKernel({fn_name})",
        )

    def sync_stream(self, current_chunk: int = 1) -> SyncDecision:
        t0 = time.perf_counter_ns()
        self._check(self.dll.hipStreamSynchronize(self.stream), "hipStreamSynchronize")
        elapsed_ns = time.perf_counter_ns() - t0
        return self.sync_tracker.record_sync(elapsed_ns, current_chunk=current_chunk)

    def launch(
        self,
        fn_name: str,
        total_threads: int,
        args: Sequence,
        block_x: int = DEFAULT_BLOCK_THREADS,
        shared_mem_bytes: int = 0,
        current_chunk: int = 1,
    ) -> SyncDecision:
        t0 = time.perf_counter_ns()
        self.enqueue_kernel(
            fn_name=fn_name,
            total_threads=total_threads,
            args=args,
            block_x=block_x,
            shared_mem_bytes=shared_mem_bytes,
        )
        self._check(self.dll.hipStreamSynchronize(self.stream), "hipStreamSynchronize")
        elapsed_ns = time.perf_counter_ns() - t0
        return self.sync_tracker.record_sync(elapsed_ns, current_chunk=current_chunk)

    def capture_graph(self, record_fn: Callable[["HipModuleRunner"], None]) -> HipGraphExec:
        graph = ctypes.c_void_p()
        graph_exec = ctypes.c_void_p()
        self._check(
            self.dll.hipStreamBeginCapture(self.stream, HIP_STREAM_CAPTURE_MODE_THREAD_LOCAL),
            "hipStreamBeginCapture",
        )
        try:
            record_fn(self)
        except BaseException:
            self.dll.hipStreamEndCapture(self.stream, ctypes.byref(graph))
            if graph.value:
                self.dll.hipGraphDestroy(graph)
            raise
        self._check(
            self.dll.hipStreamEndCapture(self.stream, ctypes.byref(graph)),
            "hipStreamEndCapture",
        )
        try:
            self._check(
                self.dll.hipGraphInstantiate(ctypes.byref(graph_exec), graph, None, None, 0),
                "hipGraphInstantiate",
            )
        except BaseException:
            if graph.value:
                self.dll.hipGraphDestroy(graph)
            raise
        if graph.value:
            self._check(self.dll.hipGraphDestroy(graph), "hipGraphDestroy")
        return HipGraphExec(self, graph_exec)

    def launch_graph(self, graph_exec: ctypes.c_void_p, current_chunk: int = 1) -> SyncDecision:
        t0 = time.perf_counter_ns()
        self._check(self.dll.hipGraphLaunch(graph_exec, self.stream), "hipGraphLaunch")
        self._check(self.dll.hipStreamSynchronize(self.stream), "hipStreamSynchronize(graph)")
        elapsed_ns = time.perf_counter_ns() - t0
        return self.sync_tracker.record_sync(elapsed_ns, current_chunk=current_chunk)

    def _destroy_graph_exec(self, graph_exec: ctypes.c_void_p) -> None:
        self._check(self.dll.hipGraphExecDestroy(graph_exec), "hipGraphExecDestroy")

    def close(self) -> None:
        self.free_all()
        if self.module and self.module.value:
            self._check(self.dll.hipModuleUnload(self.module), "hipModuleUnload")
            self.module = ctypes.c_void_p()
        if self.stream and self.stream.value:
            self._check(self.dll.hipStreamDestroy(self.stream), "hipStreamDestroy")
            self.stream = ctypes.c_void_p()


def u32(v: int) -> ctypes.c_uint32:
    return ctypes.c_uint32(int(v) & _MASK32)


def u64(v: int) -> ctypes.c_uint64:
    return ctypes.c_uint64(int(v) & _MASK64)


# ---------------------------------------------------------------------------
# Hermetic Self-Test (Zero GPU Launches, Zero Production GPU-BOARD Writes)
# ---------------------------------------------------------------------------

_OFFICIAL_BLAKE3_VECTORS = (
    (
        0,
        "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262",
        "92b2b75604ed3c761f9d6f62392c8a9227ad0ea3f09573e783f1498a4ed60d26",
        "2cc39783c223154fea8dfb7c1b1660f2ac2dcbd1c1de8277b0b0dd39b7e50d7d",
    ),
    (
        1,
        "2d3adedff11b61f14c886e35afa036736dcd87a74d27b5c1510225d0f592e213",
        "6d7878dfff2f485635d39013278ae14f1454b8c0a3a2d34bc1ab38228a80c95b",
        "b3e2e340a117a499c6cf2398a19ee0d29cca2bb7404c73063382693bf66cb06c",
    ),
    (
        64,
        "4eed7141ea4a5cd4b788606bd23f46e212af9cacebacdc7d1f4c6dc7f2511b98",
        "ba8ced36f327700d213f120b1a207a3b8c04330528586f414d09f2f7d9ccb7e6",
        "a5c4a7053fa86b64746d4bb688d06ad1f02a18fce9afd3e818fefaa7126bf73e",
    ),
    (
        65,
        "de1e5fa0be70df6d2be8fffd0e99ceaa8eb6e8c93a63f2d8d1c30ecb6b263dee",
        "c0a4edefa2d2accb9277c371ac12fcdbb52988a86edc54f0716e1591b4326e72",
        "51fd05c3c1cfbc8ed67d139ad76f5cf8236cd2acd26627a30c104dfd9d3ff8a8",
    ),
    (
        1024,
        "42214739f095a406f3fc83deb889744ac00df831c10daa55189b5d121c855af7",
        "75c46f6f3d9eb4f55ecaaee480db732e6c2105546f1e675003687c31719c7ba4",
        "7356cd7720d5b66b6d0697eb3177d9f8d73a4a5c5e968896eb6a689684302706",
    ),
    (
        1025,
        "d00278ae47eb27b34faecf67b4fe263f82d5412916c1ffd97c8cb7fb814b8444",
        "357dc55de0c7e382c900fd6e320acc04146be01db6a8ce7210b7189bd664ea69",
        "effaa245f065fbf82ac186839a249707c3bddf6d3fdda22d1b95a3c970379bcb",
    ),
    (
        2048,
        "e776b6028c7cd22a4d0ba182a8bf62205d2ef576467e838ed6f2529b85fba24a",
        "879cf1fa2ea0e79126cb1063617a05b6ad9d0b696d0d757cf053439f60a99dd1",
        "7b2945cb4fef70885cc5d78a87bf6f6207dd901ff239201351ffac04e1088a23",
    ),
    (
        2049,
        "5f4d72f40d7a5f82b15ca2b2e44b1de3c2ef86c426c95c1af0b6879522563030",
        "9f29700902f7c86e514ddc4df1e3049f258b2472b6dd5267f61bf13983b78dd5",
        "2ea477c5515cc3dd606512ee72bb3e0e758cfae7232826f35fb98ca1bcbdf273",
    ),
    (
        102400,
        "bc3e3d41a1146b069abffad3c0d44860cf664390afce4d9661f7902e7943e085",
        "1c35d1a5811083fd7119f5d5d1ba027b4d01c0c6c49fb6ff2cf75393ea5db4a7",
        "4652cff7a3f385a6103b5c260fc1593e13c778dbe608efb092fe7ee69df6e9c6",
    ),
)

_EXPECTED_BENCH_SEEDS = (
    (0, "94406ab46284ffac6f8d5430101796b888a021337b3fd2a23d3e9d30209f5778", 0xACFF8462B46A4094),
    (1, "1e3eb375a11f62d9abcb29cab1eb29aea20957190cf8d0ea78a51c6020d4964f", 0xD9621FA175B33E1E),
    (2, "90da5d1679f048625dfb348fd37cba972db78e230dad6fa355fe6e650170af7c", 0x6248F079165DDA90),
    (3, "4c0a882d84b1f873f2a7ee7645bb49a72864d678695fe48f40481750a3d5833a", 0x73F8B1842D880A4C),
    (4, "a5f863f3c5390baf8c0c5036c5adb6300a85523d1d9c0a724889acc9ee3c48a8", 0xAF0B39C5F363F8A5),
)


def _run_self_test() -> int:
    # 1. Confirm lazy-load invariant: amdhip64_6.dll MUST NOT be loaded.
    if is_hip_dll_loaded():
        raise AssertionError("amdhip64_6.dll was loaded on import; lazy-load violated")

    # 2. Official multi-chunk BLAKE3-256 vectors (hash, keyed_hash, derive_key).
    test_ctx = "BLAKE3 2019-12-27 16:29:52 test vectors context"
    test_key = b"whats the Elvish word for friend"
    max_buf = bytes(i % 251 for i in range(102400))
    for length, exp_h, exp_k, exp_d in _OFFICIAL_BLAKE3_VECTORS:
        chunk = max_buf[:length]
        got_h = blake3_hash(chunk).hex()
        got_k = blake3_keyed_hash(test_key, chunk).hex()
        got_d = blake3_derive_key(test_ctx, chunk).hex()
        assert got_h == exp_h, f"BLAKE3 hash mismatch at len={length}: {got_h} != {exp_h}"
        assert got_k == exp_k, f"BLAKE3 keyed mismatch at len={length}: {got_k} != {exp_k}"
        assert got_d == exp_d, f"BLAKE3 derive mismatch at len={length}: {got_d} != {exp_d}"

    # 3. Pre-registered BENCH_V3_ALPHA_SEED verification.
    for idx, exp_hex, exp_u64 in _EXPECTED_BENCH_SEEDS:
        got_hex, got_u64 = bench_v3_alpha_seed(idx)
        assert got_hex == exp_hex, f"BENCH seed {idx} hex mismatch: {got_hex}"
        assert got_u64 == exp_u64, f"BENCH seed {idx} u64 mismatch: {got_u64:#x}"

    # 4. Collision-free SplitMix64(BLAKE3_u64("SG3:RNG", ...)).
    s_a = sg3_rng_u64(0x1234, 1, 2, 3)
    s_b = sg3_rng_u64(0x1234, 2, 1, 3)
    s_c = sg3_rng_u64(0x1234, 1, 1, 0)
    s_d = sg3_rng_u64(0x1234, 0, 0, 0)
    assert len({s_a, s_b, s_c, s_d}) == 4, "SG3 RNG collision detected"
    assert s_a == sg3_rng_u64(0x1234, 1, 2, 3), "SG3 RNG not deterministic"
    rng1 = SplitMix64.for_work(0x1234, 1, 2, 3)
    rng2 = SplitMix64.for_work(0x1234, 1, 2, 3)
    assert [rng1.next_u64() for _ in range(8)] == [rng2.next_u64() for _ in range(8)]

    # 5. SyncBudgetTracker thresholds & logical chunk invariance.
    tr = SyncBudgetTracker()
    d1 = tr.record_sync(399_999_999, current_chunk=1024)
    assert (not d1.halve_physical_sublaunch) and (not d1.over_target) and d1.suggested_chunk == 1024
    d2 = tr.record_sync(400_000_001, current_chunk=1024)
    assert d2.halve_physical_sublaunch and (not d2.over_target) and d2.suggested_chunk == 512
    d3 = tr.record_sync(500_000_001, current_chunk=512)
    assert d3.halve_physical_sublaunch and d3.over_target and d3.suggested_chunk == 256
    hard_stopped = False
    try:
        tr.record_sync(1_500_000_001, current_chunk=256)
    except GpuSyncHardStopError:
        hard_stopped = True
    assert hard_stopped, "SyncBudgetTracker failed to hard-stop > 1_500_000_000 ns"

    # Logical range invariance across B vs B // 4 physical chunking
    w_full = [w for s, c in split_logical_range(100, 1000, 256) for w in range(s, s + c)]
    w_qtr = [w for s, c in split_logical_range(100, 1000, 64) for w in range(s, s + c)]
    assert w_full == w_qtr == list(range(100, 1100))

    # 6. VramPoolTracker 6 GiB enforcement.
    vp = VramPoolTracker()
    vp.record_alloc(1, SLOT_VRAM_LIMIT_BYTES)
    rejected = False
    try:
        vp.reserve_check(1)
    except GpuVramLimitError:
        rejected = True
    assert rejected, "VramPoolTracker allowed > 6 GiB"
    assert vp.record_free(1) == SLOT_VRAM_LIMIT_BYTES
    assert vp.live_bytes == 0 and vp.peak_bytes == SLOT_VRAM_LIMIT_BYTES

    # 7. Hermetic GpuSlotLease PID-lease locking, once-release guard, stale-PID recovery,
    #    and seek(0) board locking inside a tempdir (zero production side effects).
    pid = os.getpid()
    test_sem = f"Local\\SG3SelfTestSem_{pid}"
    test_mut = f"Local\\SG3SelfTestMut_{pid}"
    with tempfile.TemporaryDirectory(prefix="sg3_gpu_rt_test_") as td:
        tdir = Path(td)
        tboard = tdir.joinpath("TEMP_GPU_BOARD.md")
        tboard.write_text("# temp board\n", encoding="utf-8")

        # Seed a simulated dead-PID stale slot file (PID 99999999 does not exist)
        # AND simulate a leaked semaphore token by decrementing test_sem by 1 first.
        stale_file = tdir.joinpath("slot_0.lock")
        stale_file.write_text("state=ACTIVE pid=99999999 slot=0 ts=2026-01-01T00:00:00Z who=crashed\n", encoding="utf-8")
        k32_test = _setup_kernel32()
        leak_sem_h = k32_test.CreateSemaphoreW(None, 3, 3, test_sem)
        assert leak_sem_h, "Failed to create self-test semaphore"
        assert k32_test.WaitForSingleObject(wt.HANDLE(leak_sem_h), 0) == WAIT_OBJECT_0
        # Keep leak_sem_h open until leases finish so the named semaphore persists with count=2

        try:
            with GpuSlotLease(
                who="self-test",
                what="hermetic lease check",
                evidence="none",
                max_wait_ms=5000,
                poll_ms=10,
                run_dir=tdir,
                board_path=tboard,
                sem_name=test_sem,
                mutex_name=test_mut,
                num_slots=3,
                register_ctrl_handler=False,
            ) as lease:
                assert lease.held and lease.slot_idx == 0
                assert len(lease.stale_recoveries) == 1
                lease.set_outcome("completed", "ok")
                # Test idempotent once-release guard explicitly
                lease.release()
                lease.release()
                assert not lease.held

            lines = [ln for ln in tboard.read_text(encoding="utf-8").splitlines() if ln.startswith("|")]
            assert len(lines) == 2, f"Expected exactly 2 board lines (start+stop), got {len(lines)}"
            assert "requesting shared slot" in lines[0] and "recovered_stale=1" in lines[0]
            assert "completed" in lines[1] and "slot_0 released" in lines[1]

            # Test concurrent multi-slot acquisition up to 3 slots (ONLY passes if leaked token was recovered!)
            # and timeout on 4th
            leases: List[GpuSlotLease] = []
            try:
                for i in range(3):
                    l = GpuSlotLease(
                        who=f"slot-holder-{i}",
                        what="multi-slot test",
                        evidence="none",
                        max_wait_ms=2000,
                        poll_ms=10,
                        run_dir=tdir,
                        board_path=None,
                        sem_name=test_sem,
                        mutex_name=test_mut,
                        num_slots=3,
                        register_ctrl_handler=False,
                    )
                    l.__enter__()
                    leases.append(l)
                assert sorted(l.slot_idx for l in leases) == [0, 1, 2]

                timed_out = False
                try:
                    l4 = GpuSlotLease(
                        who="slot-holder-4",
                        what="overflow test",
                        evidence="none",
                        max_wait_ms=150,
                        poll_ms=20,
                        run_dir=tdir,
                        board_path=None,
                        sem_name=test_sem,
                        mutex_name=test_mut,
                        num_slots=3,
                        register_ctrl_handler=False,
                    )
                    l4.__enter__()
                except TimeoutError:
                    timed_out = True
                assert timed_out, "4th concurrent slot holder should time out"
            finally:
                for l in leases:
                    l.release()
        finally:
            k32_test.CloseHandle(wt.HANDLE(leak_sem_h))

    # 8. capture_graph must NOT mask record_fn exceptions if hipStreamEndCapture fails.
    class _FakeHipDll:
        def __init__(self) -> None:
            self.calls: List[str] = []

        def hipStreamBeginCapture(self, stream, mode) -> int:
            self.calls.append("begin")
            return 0

        def hipStreamEndCapture(self, stream, out_graph_ptr) -> int:
            self.calls.append("end")
            return 99

        def hipGraphDestroy(self, graph) -> int:
            self.calls.append("destroy")
            return 0

    fake_runner = HipModuleRunner.__new__(HipModuleRunner)
    fake_runner.dll = _FakeHipDll()
    fake_runner.stream = ctypes.c_void_p(1)

    def _boom(_runner: HipModuleRunner) -> None:
        raise ValueError("record_fn boom")

    caught_val_err = False
    try:
        fake_runner.capture_graph(_boom)
    except ValueError as exc:
        caught_val_err = str(exc) == "record_fn boom"
    assert caught_val_err, "capture_graph masked record_fn exception"
    assert fake_runner.dll.calls == ["begin", "end"], f"Unexpected calls: {fake_runner.dll.calls}"

    if is_hip_dll_loaded():
        raise AssertionError("amdhip64_6.dll was loaded during --self-test")

    print(
        "GPU_RUNTIME_SELF_TEST PASS "
        f"blake3_vectors={len(_OFFICIAL_BLAKE3_VECTORS)} "
        f"bench_seeds={len(_EXPECTED_BENCH_SEEDS)} "
        f"vram_limit_bytes={SLOT_VRAM_LIMIT_BYTES} "
        "hip_dll_loaded=False"
    )
    return 0


def main(argv: Sequence[str]) -> int:
    if "--self-test" in argv:
        return _run_self_test()
    print("Usage: python gpu_runtime.py --self-test")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
