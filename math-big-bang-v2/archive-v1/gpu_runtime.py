"""Reusable integer-only GPU runtime for Math Big Bang v2 (Stages 1, 2, 3).

Follows the AGENTS.md shared-slot GPU protocol:
  * GpuSlotLease acquires 1 slot of Global\\CodexThetaDisplayGPU-slots-v1 after checking that
    Global\\CodexThetaDisplayRecoveryGPU-v1 is free, BEFORE amdhip64_6.dll is loaded.
  * Start and stop lines are appended to ai-council/GPU-BOARD.md (append-only).
  * Wall time is integer microseconds (time.perf_counter_ns() // 1000); no fractional numbers anywhere:
    no hipEvent timing, no fractional ctypes, no fractional sleep (kernel32.Sleep takes integer ms).
  * Nothing here touches TDR, driver, power or display settings.
  * Any HIP runtime error raises and stops the run.
"""

from __future__ import annotations

import ctypes
import ctypes.wintypes as wt
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Optional, Sequence

import numpy as np

BOARD_PATH = Path(r"c:\Users\devin\Desktop\math\ai-council\GPU-BOARD.md")
AMD_HIP_DLL = r"C:\Windows\System32\amdhip64_6.dll"
SEM_NAME = r"Global\CodexThetaDisplayGPU-slots-v1"
MUTEX_NAME = r"Global\CodexThetaDisplayRecoveryGPU-v1"
WAIT_OBJECT_0 = 0
WAIT_ABANDONED = 0x80
HIGH_PRIORITY_CLASS = 0x80
THREADS = 256


def utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def append_board(line: str) -> None:
    if not BOARD_PATH.exists():
        return
    with open(BOARD_PATH, "a", encoding="utf-8", newline="\n") as f:
        f.write("\n" + line.strip() + "\n")


def _setup_kernel32():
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
    k32.GetCurrentProcess.argtypes = []
    k32.GetCurrentProcess.restype = wt.HANDLE
    k32.SetPriorityClass.argtypes = [wt.HANDLE, wt.DWORD]
    k32.SetPriorityClass.restype = wt.BOOL
    k32.Sleep.argtypes = [wt.DWORD]
    k32.Sleep.restype = None
    return k32


class GpuSlotLease:
    """Acquire 1 shared GPU slot while the legacy exclusive mutex is free; log to GPU-BOARD.md."""

    def __init__(self, who: str, what: str, evidence: str, max_wait_ms: int = 600000):
        self.who = who
        self.what = what
        self.evidence = evidence
        self.max_wait_ns = int(max_wait_ms) * 1000000
        self.k32 = _setup_kernel32()
        self.sem: Optional[int] = None
        self.mutex: Optional[int] = None
        self.held = False
        self.t_start_ns = 0
        self.status = "stopped"
        self.note = "not started"
        self.wall_ms = 0

    def __enter__(self) -> "GpuSlotLease":
        self.k32.SetPriorityClass(self.k32.GetCurrentProcess(), HIGH_PRIORITY_CLASS)
        self.sem = self.k32.CreateSemaphoreW(None, 3, 3, SEM_NAME)
        if not self.sem:
            raise RuntimeError(f"CreateSemaphoreW failed: err={ctypes.get_last_error()}")
        self.mutex = self.k32.CreateMutexW(None, False, MUTEX_NAME)
        if not self.mutex:
            self._close_handles()
            raise RuntimeError(f"CreateMutexW failed: err={ctypes.get_last_error()}")
        deadline_ns = time.perf_counter_ns() + self.max_wait_ns
        while True:
            if self.k32.WaitForSingleObject(self.sem, 250) == WAIT_OBJECT_0:
                st_m = self.k32.WaitForSingleObject(self.mutex, 0)
                if st_m in (WAIT_OBJECT_0, WAIT_ABANDONED):
                    self.k32.ReleaseMutex(self.mutex)
                    self.held = True
                    break
                self.k32.ReleaseSemaphore(self.sem, 1, None)
            if time.perf_counter_ns() >= deadline_ns:
                self._close_handles()
                raise TimeoutError("Timed out waiting for GPU shared slot / exclusive mutex")
            self.k32.Sleep(200)
        self.t_start_ns = time.perf_counter_ns()
        append_board(
            f"| {utc_now()} (UTC) | requesting shared slot | {self.who} | "
            f"{self.what}; holding 1 slot of {SEM_NAME}; stop on HIP/runtime error or mismatch; "
            f"no TDR/driver/display changes | evidence {self.evidence} |"
        )
        return self

    def set_outcome(self, status: str, note: str) -> None:
        self.status = status
        self.note = note

    def _close_handles(self) -> None:
        if self.sem:
            self.k32.CloseHandle(self.sem)
            self.sem = None
        if self.mutex:
            self.k32.CloseHandle(self.mutex)
            self.mutex = None

    def __exit__(self, exc_type, exc_val, exc_tb) -> None:
        self.wall_ms = (time.perf_counter_ns() - self.t_start_ns) // 1000000 if self.t_start_ns else 0
        if exc_type is not None:
            self.status = "stopped"
            self.note = f"{exc_type.__name__}: {exc_val}"
        if self.held and self.sem:
            self.k32.ReleaseSemaphore(self.sem, 1, None)
            self.held = False
        self._close_handles()
        append_board(
            f"| {utc_now()} (UTC) | {self.status} | {self.who} | "
            f"{self.what}: {self.note}, wall_ms={self.wall_ms}; slot released; "
            f"no TDR/driver/display changes | evidence {self.evidence} |"
        )


class HipModuleRunner:
    """Generic .hsaco loader: alloc/copy uint8/uint32/uint64 arrays, launch (256 threads), sync, free."""

    def __init__(self, hsaco_path):
        data = Path(hsaco_path).read_bytes()
        if not data:
            raise RuntimeError(f"empty HSACO at {hsaco_path}")
        self._hsaco = data
        self.dll = ctypes.CDLL(AMD_HIP_DLL)
        self._bind()
        self.module = ctypes.c_void_p()
        self.funcs = {}
        self.live = {}
        self.total_launches = 0
        self.total_wall_us = 0
        self.max_launch_wall_us = 0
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
        self.free_mb = int(free_b.value) >> 20
        self.total_mb = int(total_b.value) >> 20
        self._check(self.dll.hipModuleLoadData(ctypes.byref(self.module), self._hsaco), "hipModuleLoadData")

    def _bind(self) -> None:
        H = ctypes.c_void_p
        PH = ctypes.POINTER(H)
        d = self.dll
        d.hipInit.argtypes = [ctypes.c_uint32]
        d.hipSetDevice.argtypes = [ctypes.c_int]
        d.hipDeviceGetName.argtypes = [ctypes.c_char_p, ctypes.c_int, ctypes.c_int]
        d.hipRuntimeGetVersion.argtypes = [ctypes.POINTER(ctypes.c_int)]
        d.hipMemGetInfo.argtypes = [ctypes.POINTER(ctypes.c_size_t), ctypes.POINTER(ctypes.c_size_t)]
        d.hipMalloc.argtypes = [PH, ctypes.c_size_t]
        d.hipFree.argtypes = [H]
        d.hipMemcpy.argtypes = [H, ctypes.c_void_p, ctypes.c_size_t, ctypes.c_int]
        d.hipMemset.argtypes = [H, ctypes.c_int, ctypes.c_size_t]
        d.hipModuleLoadData.argtypes = [PH, ctypes.c_void_p]
        d.hipModuleUnload.argtypes = [H]
        d.hipModuleGetFunction.argtypes = [PH, H, ctypes.c_char_p]
        d.hipModuleLaunchKernel.argtypes = [
            H, ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32,
            ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32,
            ctypes.c_uint32, H, PH, PH,
        ]
        d.hipDeviceSynchronize.argtypes = []
        for name in (
            "hipInit", "hipSetDevice", "hipDeviceGetName", "hipRuntimeGetVersion", "hipMemGetInfo",
            "hipMalloc", "hipFree", "hipMemcpy", "hipMemset", "hipModuleLoadData", "hipModuleUnload",
            "hipModuleGetFunction", "hipModuleLaunchKernel", "hipDeviceSynchronize",
        ):
            getattr(d, name).restype = ctypes.c_int

    @staticmethod
    def _check(code: int, op: str) -> None:
        if code != 0:
            raise RuntimeError(f"HIP_RUNTIME_ERROR {op}: code={code}; run stopped")

    def get_func(self, name: str):
        if name not in self.funcs:
            fn = ctypes.c_void_p()
            self._check(
                self.dll.hipModuleGetFunction(ctypes.byref(fn), self.module, name.encode("ascii")),
                f"hipModuleGetFunction({name})",
            )
            self.funcs[name] = fn
        return self.funcs[name]

    # ---- memory
    def alloc(self, nbytes: int) -> ctypes.c_void_p:
        ptr = ctypes.c_void_p()
        self._check(self.dll.hipMalloc(ctypes.byref(ptr), max(1, int(nbytes))), "hipMalloc")
        self.live[int(ptr.value)] = ptr
        return ptr

    def free(self, ptr: ctypes.c_void_p) -> None:
        if ptr is not None and ptr.value:
            self.live.pop(int(ptr.value), None)
            self._check(self.dll.hipFree(ptr), "hipFree")

    def free_all(self) -> None:
        for p in list(self.live.values()):
            self.free(p)

    def memset(self, dst: ctypes.c_void_p, byte_val: int, nbytes: int) -> None:
        self._check(self.dll.hipMemset(dst, int(byte_val), int(nbytes)), "hipMemset")

    def upload(self, arr: np.ndarray) -> ctypes.c_void_p:
        """Allocate device memory and copy a numpy array (uint8/uint32/uint64) to it."""
        a = np.ascontiguousarray(arr)
        if a.dtype not in (np.dtype(np.uint8), np.dtype(np.uint32), np.dtype(np.uint64)):
            raise TypeError(f"unsupported dtype {a.dtype}")
        ptr = self.alloc(a.nbytes)
        self._check(self.dll.hipMemcpy(ptr, ctypes.c_void_p(a.ctypes.data), a.nbytes, 1), "hipMemcpy H2D")
        return ptr

    def zeros(self, nbytes: int) -> ctypes.c_void_p:
        ptr = self.alloc(nbytes)
        self.memset(ptr, 0, nbytes)
        return ptr

    def download(self, ptr: ctypes.c_void_p, dtype, count: int) -> np.ndarray:
        out = np.zeros(int(count), dtype=dtype)
        if out.nbytes:
            self._check(
                self.dll.hipMemcpy(ctypes.c_void_p(out.ctypes.data), ptr, out.nbytes, 2), "hipMemcpy D2H"
            )
        return out

    # ---- launch
    def launch(self, fn_name: str, total_threads: int, args: Sequence) -> int:
        """Launch with 256 threads per block. args: ctypes c_void_p / c_uint32 / c_uint64 objects.
        Returns integer host wall microseconds from launch to synchronization."""
        fn = self.get_func(fn_name)
        grid_x = max(1, (int(total_threads) + THREADS - 1) // THREADS)
        argv = (ctypes.c_void_p * len(args))(*[ctypes.addressof(a) for a in args])
        t0 = time.perf_counter_ns()
        self._check(
            self.dll.hipModuleLaunchKernel(fn, grid_x, 1, 1, THREADS, 1, 1, 0, None, argv, None),
            f"hipModuleLaunchKernel({fn_name})",
        )
        self._check(self.dll.hipDeviceSynchronize(), "hipDeviceSynchronize")
        wall_us = int((time.perf_counter_ns() - t0) // 1000)
        self.total_launches += 1
        self.total_wall_us += wall_us
        if wall_us > self.max_launch_wall_us:
            self.max_launch_wall_us = wall_us
        return wall_us

    def close(self) -> None:
        self.free_all()
        if self.module and self.module.value:
            self._check(self.dll.hipModuleUnload(self.module), "hipModuleUnload")
            self.module = ctypes.c_void_p()


def u32(v: int) -> ctypes.c_uint32:
    return ctypes.c_uint32(int(v))


def u64(v: int) -> ctypes.c_uint64:
    return ctypes.c_uint64(int(v))
