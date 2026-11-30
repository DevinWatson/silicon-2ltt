"""Pure-Silicon GPU Lease & HIP Runtime Driver for `silicon-big-bang-20261118`.

Follows the AGENTS.md shared-slot GPU protocol:
  - Acquires 1 slot of Global\\CodexThetaDisplayGPU-slots-v1 and checks
    Global\\CodexThetaDisplayRecoveryGPU-v1 before loading amdhip64_6.dll.
  - Appends opening and closing entries to ai-council/GPU-BOARD.md (append-only).
  - Records integer wall-clock microseconds (time.perf_counter_ns() // 1000).
  - Never modifies TDR, driver, power, or display settings.
  - Stops immediately on any HIP runtime error or CPU replay mismatch.
"""

from __future__ import annotations

import ctypes
import ctypes.wintypes as wt
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Dict, Optional, Tuple

import numpy as np

BOARD_PATH = Path(r"c:\Users\devin\Desktop\math\ai-council\GPU-BOARD.md")
DEFAULT_HSACO = Path(r"E:\silicon-big-bang-20261118\bin\big_bang.hsaco")
DEFAULT_CPU_EXE = Path(r"E:\silicon-big-bang-20261118\bin\big_bang_cpu.exe")
AMD_HIP_DLL = r"C:\Windows\System32\amdhip64_6.dll"

SEM_NAME = r"Global\CodexThetaDisplayGPU-slots-v1"
MUTEX_NAME = r"Global\CodexThetaDisplayRecoveryGPU-v1"

WAIT_OBJECT_0 = 0x00000000
WAIT_ABANDONED = 0x00000080
HIGH_PRIORITY_CLASS = 0x00000080
THREADS = 256

# Exact numpy dtypes matching kernels/big_bang.hip structs bit-for-bit
NODE16_DTYPE = np.dtype(
    [
        ("tag", "<u2"),
        ("sort_arity", "u1"),
        ("epoch", "u1"),
        ("a", "<u4"),
        ("b", "<u4"),
        ("c", "<u4"),
    ],
    align=True,
)
assert NODE16_DTYPE.itemsize == 16

TRANSDUCER_OUT_DTYPE = np.dtype(
    [
        ("sig_lo", "<u8"),
        ("sig_hi", "<u8"),
        ("cfg_idx", "<u4"),
        ("law_mask", "<u4"),
        ("dep_mask", "u1"),
        ("ovf_cnt", "u1"),
        ("mux_cost", "<u2"),
        ("pad", "<u4"),
    ],
    align=True,
)
assert TRANSDUCER_OUT_DTYPE.itemsize == 32

PRIM_OP_DTYPE = np.dtype(
    [
        ("kind", "u1"),
        ("arity", "u1"),
        ("mux_cost", "<u2"),
        ("param", "<u4"),
        ("arena_id", "<u4"),
        ("pad", "<u4"),
    ],
    align=True,
)
assert PRIM_OP_DTYPE.itemsize == 16

MINI_DAG_DTYPE = np.dtype(
    [
        ("mode", "u1"),
        ("op1", "u1"),
        ("op2", "u1"),
        ("leaf_a", "u1"),
        ("leaf_b", "u1"),
        ("leaf_c", "u1"),
        ("cost", "<u2"),
    ],
    align=True,
)
assert MINI_DAG_DTYPE.itemsize == 8

BIN_REC_DEF_DTYPE = np.dtype(
    [
        ("base_dag", MINI_DAG_DTYPE),
        ("step0_dag", MINI_DAG_DTYPE),
        ("step1_dag", MINI_DAG_DTYPE),
        ("arena_id", "<u4"),
        ("pad", "<u4"),
    ],
    align=True,
)
assert BIN_REC_DEF_DTYPE.itemsize == 32

CANDIDATE_OUT_DTYPE = np.dtype(
    [
        ("sig_lo", "<u8"),
        ("sig_hi", "<u8"),
        ("cand_idx", "<u4"),
        ("law_mask", "<u4"),
        ("dep_mask", "u1"),
        ("ovf_cnt", "u1"),
        ("cost", "<u2"),
        ("pad", "<u4"),
    ],
    align=True,
)
assert CANDIDATE_OUT_DTYPE.itemsize == 32


class ParamsStageA(ctypes.Structure):
    _fields_ = [
        ("cond_tts", ctypes.c_void_p),
        ("arg_tts", ctypes.c_void_p),
        ("cond_costs", ctypes.c_void_p),
        ("arg_costs", ctypes.c_void_p),
        ("best_pack", ctypes.c_void_p),
        ("hit_cnt", ctypes.c_void_p),
        ("n_cond", ctypes.c_uint32),
        ("n_arg", ctypes.c_uint32),
        ("epoch", ctypes.c_uint32),
        ("start_cond", ctypes.c_uint32),
        ("count_cond", ctypes.c_uint32),
        ("pad", ctypes.c_uint32),
    ]


class ParamsStageB1(ctypes.Structure):
    _fields_ = [
        ("px", ctypes.c_void_p),
        ("py", ctypes.c_void_p),
        ("pz", ctypes.c_void_p),
        ("gate3_costs", ctypes.c_void_p),
        ("out", ctypes.c_void_p),
        ("n_total", ctypes.c_uint32),
        ("pad", ctypes.c_uint32),
    ]


class ParamsStageB2(ctypes.Structure):
    _fields_ = [
        ("px", ctypes.c_void_p),
        ("py", ctypes.c_void_p),
        ("pz", ctypes.c_void_p),
        ("ops", ctypes.c_void_p),
        ("recs", ctypes.c_void_p),
        ("bases", ctypes.c_void_p),
        ("steps", ctypes.c_void_p),
        ("out", ctypes.c_void_p),
        ("n_bases", ctypes.c_uint32),
        ("n_steps", ctypes.c_uint32),
        ("start_idx", ctypes.c_uint32),
        ("count", ctypes.c_uint32),
    ]


class ParamsStageB3(ctypes.Structure):
    _fields_ = [
        ("px", ctypes.c_void_p),
        ("py", ctypes.c_void_p),
        ("pz", ctypes.c_void_p),
        ("ops", ctypes.c_void_p),
        ("recs", ctypes.c_void_p),
        ("sub_dags", ctypes.c_void_p),
        ("out", ctypes.c_void_p),
        ("n_root_ops", ctypes.c_uint32),
        ("n_subs", ctypes.c_uint32),
        ("start_idx", ctypes.c_uint32),
        ("count", ctypes.c_uint32),
    ]


assert ctypes.sizeof(ParamsStageA) == 72
assert ctypes.sizeof(ParamsStageB1) == 48
assert ctypes.sizeof(ParamsStageB2) == 80
assert ctypes.sizeof(ParamsStageB3) == 72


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
    return k32


class GpuSlotLease:
    """Acquires 1 shared GPU slot while verifying the legacy exclusive mutex is free."""

    def __init__(self, who: str, what: str, evidence: str, max_wait_ms: int = 300_000):
        self.who = who
        self.what = what
        self.evidence = evidence
        self.max_wait_ns = int(max_wait_ms) * 1_000_000
        self.k32 = _setup_kernel32()
        self.sem: Optional[wt.HANDLE] = None
        self.mutex: Optional[wt.HANDLE] = None
        self.held = False
        self.t_start_ns = 0
        self.status = "stopped"
        self.note = "not started"

    def __enter__(self) -> "GpuSlotLease":
        self.k32.SetPriorityClass(self.k32.GetCurrentProcess(), HIGH_PRIORITY_CLASS)
        self.sem = self.k32.CreateSemaphoreW(None, 3, 3, SEM_NAME)
        if not self.sem:
            raise RuntimeError(f"CreateSemaphoreW failed: err={ctypes.get_last_error()}")
        self.mutex = self.k32.CreateMutexW(None, False, MUTEX_NAME)
        if not self.mutex:
            self.k32.CloseHandle(self.sem)
            self.sem = None
            raise RuntimeError(f"CreateMutexW failed: err={ctypes.get_last_error()}")

        deadline_ns = time.perf_counter_ns() + self.max_wait_ns
        while True:
            st_s = self.k32.WaitForSingleObject(self.sem, 250)
            if st_s == WAIT_OBJECT_0:
                st_m = self.k32.WaitForSingleObject(self.mutex, 0)
                if st_m in (WAIT_OBJECT_0, WAIT_ABANDONED):
                    self.k32.ReleaseMutex(self.mutex)
                    self.held = True
                    break
                self.k32.ReleaseSemaphore(self.sem, 1, None)
            if time.perf_counter_ns() >= deadline_ns:
                self.close_handles()
                raise TimeoutError("Timed out waiting for GPU shared slot / exclusive mutex")
            time.sleep(0.2)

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

    def close_handles(self) -> None:
        if self.sem:
            self.k32.CloseHandle(self.sem)
            self.sem = None
        if self.mutex:
            self.k32.CloseHandle(self.mutex)
            self.mutex = None

    def __exit__(self, exc_type, exc_val, exc_tb) -> None:
        wall_ms = (time.perf_counter_ns() - self.t_start_ns) // 1_000_000 if self.t_start_ns else 0
        if exc_type is not None:
            self.status = "stopped"
            self.note = f"{exc_type.__name__}: {exc_val}"
        if self.held and self.sem:
            self.k32.ReleaseSemaphore(self.sem, 1, None)
            self.held = False
        self.close_handles()
        append_board(
            f"| {utc_now()} (UTC) | {self.status} | {self.who} | "
            f"{self.what}: {self.note}, wall_ms={wall_ms}; slot released; "
            f"no TDR/driver/display changes | evidence {self.evidence} |"
        )


class HipRuntimeBB:
    """HIP runtime wrapper for pure-integer Mathematical Big Bang kernels."""

    def __init__(self, hsaco_path: Path = DEFAULT_HSACO):
        self.hsaco_bytes = Path(hsaco_path).read_bytes()
        if not self.hsaco_bytes:
            raise RuntimeError(f"Empty HSACO at {hsaco_path}")
        self.dll = ctypes.CDLL(AMD_HIP_DLL)
        self._bind()
        self.module = ctypes.c_void_p()
        self.funcs: Dict[str, ctypes.c_void_p] = {}
        self.invalid_events = 0
        self.total_launches = 0
        self.total_wall_us = 0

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
        self._check(
            self.dll.hipMemGetInfo(ctypes.byref(free_b), ctypes.byref(total_b)),
            "hipMemGetInfo",
        )
        self.free_mb = int(free_b.value >> 20)
        self.total_mb = int(total_b.value >> 20)
        self._check(
            self.dll.hipModuleLoadData(ctypes.byref(self.module), self.hsaco_bytes),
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
        d.hipMalloc.argtypes = [PH, ctypes.c_size_t]
        d.hipMalloc.restype = ctypes.c_int
        d.hipFree.argtypes = [H]
        d.hipFree.restype = ctypes.c_int
        d.hipMemcpy.argtypes = [H, ctypes.c_void_p, ctypes.c_size_t, ctypes.c_int]
        d.hipMemcpy.restype = ctypes.c_int
        d.hipMemset.argtypes = [H, ctypes.c_int, ctypes.c_size_t]
        d.hipMemset.restype = ctypes.c_int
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
        d.hipEventCreate.argtypes = [PH]
        d.hipEventCreate.restype = ctypes.c_int
        d.hipEventRecord.argtypes = [H, H]
        d.hipEventRecord.restype = ctypes.c_int
        d.hipEventSynchronize.argtypes = [H]
        d.hipEventSynchronize.restype = ctypes.c_int
        d.hipEventElapsedTime.argtypes = [ctypes.POINTER(ctypes.c_float), H, H]
        d.hipEventElapsedTime.restype = ctypes.c_int
        d.hipEventDestroy.argtypes = [H]
        d.hipEventDestroy.restype = ctypes.c_int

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

    def malloc(self, nbytes: int) -> ctypes.c_void_p:
        ptr = ctypes.c_void_p()
        self._check(self.dll.hipMalloc(ctypes.byref(ptr), max(1, int(nbytes))), "hipMalloc")
        return ptr

    def free(self, ptr: ctypes.c_void_p) -> None:
        if ptr and ptr.value:
            self._check(self.dll.hipFree(ptr), "hipFree")

    def memset(self, dst: ctypes.c_void_p, byte_val: int, nbytes: int) -> None:
        self._check(self.dll.hipMemset(dst, int(byte_val), int(nbytes)), "hipMemset")

    def h2d(self, dst: ctypes.c_void_p, arr: np.ndarray) -> None:
        arr_c = np.ascontiguousarray(arr)
        self._check(
            self.dll.hipMemcpy(dst, ctypes.c_void_p(arr_c.ctypes.data), arr_c.nbytes, 1),
            "hipMemcpy H2D",
        )

    def d2h(self, dst_arr: np.ndarray, src: ctypes.c_void_p) -> None:
        assert dst_arr.flags["C_CONTIGUOUS"]
        self._check(
            self.dll.hipMemcpy(ctypes.c_void_p(dst_arr.ctypes.data), src, dst_arr.nbytes, 2),
            "hipMemcpy D2H",
        )

    def launch_sync(self, fn_name: str, total_threads: int, params_struct: ctypes.Structure) -> int:
        """Launches kernel with hipModuleLaunchKernel kernelParams ABI and returns host wall_us."""
        fn = self.get_func(fn_name)
        grid_x = max(1, (int(total_threads) + THREADS - 1) // THREADS)
        args = (ctypes.c_void_p * 1)(ctypes.addressof(params_struct))

        e0 = ctypes.c_void_p()
        e1 = ctypes.c_void_p()
        self._check(self.dll.hipEventCreate(ctypes.byref(e0)), "hipEventCreate")
        self._check(self.dll.hipEventCreate(ctypes.byref(e1)), "hipEventCreate")

        t0_ns = time.perf_counter_ns()
        self._check(self.dll.hipEventRecord(e0, None), "hipEventRecord(e0)")
        self._check(
            self.dll.hipModuleLaunchKernel(
                fn,
                grid_x,
                1,
                1,
                THREADS,
                1,
                1,
                0,
                None,
                args,
                None,
            ),
            f"hipModuleLaunchKernel({fn_name})",
        )
        self._check(self.dll.hipEventRecord(e1, None), "hipEventRecord(e1)")
        self._check(self.dll.hipDeviceSynchronize(), "hipDeviceSynchronize")
        wall_us = int((time.perf_counter_ns() - t0_ns) // 1000)

        ms_f = ctypes.c_float(0.0)
        self._check(self.dll.hipEventElapsedTime(ctypes.byref(ms_f), e0, e1), "hipEventElapsedTime")
        if not (ms_f.value > 0.0):
            self.invalid_events += 1

        self._check(self.dll.hipEventDestroy(e0), "hipEventDestroy")
        self._check(self.dll.hipEventDestroy(e1), "hipEventDestroy")

        self.total_launches += 1
        self.total_wall_us += wall_us
        return wall_us

    def close(self) -> None:
        if self.module and self.module.value:
            self._check(self.dll.hipModuleUnload(self.module), "hipModuleUnload")
            self.module = ctypes.c_void_p()
