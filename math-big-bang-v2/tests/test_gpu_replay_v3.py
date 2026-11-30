"""Live RX 7900 XTX GPU Kernel Replay, Anti-Vacuity & Slot-Stress Suite (`tests/test_gpu_replay_v3.py`).

Clean-Sheet Master Plan v3.3 (Phase 2B — SILICON-GENESIS).
100% Zero-Float Cert-Plane Compliant (zero floats, zero `/`, zero float-string metrics).

Exercises and certifies all 5 mandatory Phase-2B GPU verification gates:
  (i)   Bit-exact GPU == CPU BLAKE3 replay across `bb3_genesis.hsaco`, `bb3_egraph.hsaco`
        (including Boruvka `EProof` tapes verified by opposite-CCX Ring-2
        `siv3_check_gcc_o2.exe == siv3.exe`), and `bb3_lattice_bridge.hsaco` (`PCbO` + `q10` + Pareto).
  (ii)  `EProof` negative anti-vacuity suite (`SEMANTIC_ORACLE_GATE.md` `SM-09..SM-12` /
        `ANTI-VAC-EPROOF-1..4`): rejects Assoc-only `ab = ba`, AC-only `xx = x` (set-dedup trap),
        unguarded `1/0` (`DefMask` bypass), cross-sort `INST`, and swapped `Fredkin` outputs,
        plus Ring-2 Module-A `Spec(bad) -> Empty` opposite-CCX proofs at `axiom_mask = 0x0000`.
  (iii) Forced `overflow_count` retry (`init_cap = 1`, `>= 3` capacity doublings with clean VRAM
        reset) asserting 100% bit-exact identical BLAKE3 digest to single-pass and CPU replay.
  (iv)  Chunk-invariance (`chunk = B` vs. `chunk = B // 4`) & synthetic `450 ms` halving /
        `1600 ms` TDR hard-stop verification.
  (v)   6-process `GpuSlotLease` + exclusive-mutex + Win32 `TerminateProcess` crash-recovery
        stress test on isolated temp board & `Local\\` sync objects (`<= 3` concurrent holders,
        0 deadlocks, 0 garbled board lines, clean stale-PID lease recovery).

CLI modes:
  * Default / `--check-only`: strictly read-only verification (NEVER mutates
    `evidence/step2b_gpu_replay.json` or anything inside the repository; safe for
    `verify_v3.py --phase 2b`).
  * `--write-receipt`: writes strict zero-float receipt `evidence/step2b_gpu_replay.json`
    bound to live `tree_blake3` and `manifest_sha256`, and exports clean-room EProof fixtures
    to `E:\\math-big-bang-v2\\part_b_slabs\\eproof\\`.
  * `--export-eproof-fixtures`: exports clean-room EProof fixtures under `E:\\` without
    touching `evidence/step2b_gpu_replay.json`.
"""

from __future__ import annotations

import ctypes
import ctypes.wintypes as wt
import hashlib
import json
import os
import re
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import gpu_runtime as GR  # noqa: E402
import verify_v3 as V  # noqa: E402
from kernels import gpu_bridge as GB  # noqa: E402
from units import builder_v3 as B  # noqa: E402

EVIDENCE_PATH: Path = REPO_ROOT.joinpath("evidence", "step2b_gpu_replay.json")
BENCH_MANIFEST_PATH: Path = Path(r"E:\math-big-bang-v2\bench_corpus\MANIFEST.sha256")
HIP_COMPILE_FLAGS: List[str] = [
    "--genco",
    "--offload-arch=gfx1100",
    "-nogpuinc",
    "-nogpulib",
    "-O3",
    "-std=c++17",
    "-Wall",
    "-Wextra",
    "-Werror",
]


# ---------------------------------------------------------------------------
# Helpers: AMDGCN Metadata Extraction & Exact Pure-Integer LUT Audit
# ---------------------------------------------------------------------------

def audit_hsaco_and_metadata(hsaco_path: Path) -> Tuple[List[Dict[str, Any]], str]:
    """Run `verify_v3.inspect_hsaco_file` (must be 0 violations) and extract per-kernel YAML notes."""
    viols = V.inspect_hsaco_file(hsaco_path, hsaco_path.name)
    if viols:
        raise AssertionError(f"AMDGCN CI gate failed on {hsaco_path.name}: {viols}")

    import yaml  # type: ignore

    readobj = V._find_rocm_tool("llvm-readobj.exe")
    bundler = V._find_rocm_tool("clang-offload-bundler.exe")
    assert readobj is not None and bundler is not None

    raw = hsaco_path.read_bytes()
    kernels_meta: List[Dict[str, Any]] = []
    with tempfile.TemporaryDirectory(prefix="sg3_hsaco_meta_") as td:
        elf = hsaco_path
        if raw.startswith(b"__CLANG_OFFLOAD_BUNDLE__"):
            elf = Path(td).joinpath("gfx1100.elf")
            res = subprocess.run(
                [
                    str(bundler),
                    "-unbundle",
                    "-type=o",
                    "-targets=hipv4-amdgcn-amd-amdhsa--gfx1100",
                    f"-input={hsaco_path}",
                    f"-output={elf}",
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            assert res.returncode == 0, res.stderr
        notes = subprocess.run(
            [str(readobj), "--notes", str(elf)],
            capture_output=True,
            text=True,
            check=True,
        ).stdout
        for blk in re.findall(r"---\n(.*?)\n\.\.\.", notes, flags=re.DOTALL):
            doc = yaml.safe_load(blk)
            if not isinstance(doc, dict):
                continue
            for k in doc.get("amdhsa.kernels", []):
                if not isinstance(k, dict):
                    continue
                kinfo = {
                    "name": str(k.get(".name", "")),
                    "vgpr_count": int(k.get(".vgpr_count", -1)),
                    "sgpr_count": int(k.get(".sgpr_count", -1)),
                    "group_segment_fixed_size": int(k.get(".group_segment_fixed_size", -1)),
                    "private_segment_fixed_size": int(k.get(".private_segment_fixed_size", -1)),
                    "uses_dynamic_stack": bool(k.get(".uses_dynamic_stack", True)),
                    "wavefront_size": int(k.get(".wavefront_size", 0)),
                }
                assert kinfo["private_segment_fixed_size"] == 0
                assert not kinfo["uses_dynamic_stack"]
                assert kinfo["wavefront_size"] == 32
                assert kinfo["group_segment_fixed_size"] <= 32768
                if hsaco_path.name == "bb3_lattice_bridge.hsaco":
                    assert kinfo["vgpr_count"] <= 36, f"{kinfo['name']} vgpr={kinfo['vgpr_count']} > 36"
                    assert kinfo["group_segment_fixed_size"] == 0
                kernels_meta.append(kinfo)
    assert len(kernels_meta) >= 1
    return kernels_meta, GR.blake3_hash(raw).hex()


def verify_log2_lut_exact_integer() -> None:
    """Verify every entry of `LOG2_LUT_Q10[0..64]` by exact integer power inequality (zero floats)."""
    base = 64 ** 2048
    assert len(GB.LOG2_LUT_Q10) == 65
    for i, k in enumerate(GB.LOG2_LUT_Q10):
        num = (64 + i) ** 2048
        if k > 0:
            assert ((1 << (2 * k - 1)) * base) <= num, f"LUT[{i}]={k} too high"
        if k < 1024:
            assert ((1 << (2 * k + 1)) * base) > num, f"LUT[{i}]={k} too low"
    assert GB.ilog2_q10(0) == 0
    assert GB.ilog2_q10(1) == 0
    assert GB.ilog2_q10(2) == 1024
    assert GB.ilog2_q10(1024) == 10240
    assert GB.log2_binom_q10(1024, 0) == 0
    assert GB.log2_binom_q10(1024, 1024) == 0
    assert GB.log2_binom_q10(1024, 100) == GB.log2_binom_q10(1024, 924)


# ---------------------------------------------------------------------------
# E-Graph Positive & Negative Anti-Vacuity Problem Suite Builder
# ---------------------------------------------------------------------------

def build_egraph_test_suite() -> Tuple[bytes, List[Dict[str, Any]]]:
    """Build 10 E-graph problems: 5 positive (all proved) + 5 negative anti-vacuity traps (all rejected)."""
    probs: List[bytes] = []
    meta: List[Dict[str, Any]] = []

    # --- Positive 1: Assoc-only `(a * b) * c == a * (b * c)` ---
    # Nodes: 0=a, 1=b, 2=c, 3=a*b, 4=(a*b)*c, 5=b*c, 6=a*(b*c)
    en1 = [
        GB.pack_enode(GB.KIND_VAR, 0, sort_id=0),
        GB.pack_enode(GB.KIND_VAR, 1, sort_id=0),
        GB.pack_enode(GB.KIND_VAR, 2, sort_id=0),
        GB.pack_enode(GB.KIND_BIN_ASSOC, 10, sort_id=0, child0=0, child1=1),
        GB.pack_enode(GB.KIND_BIN_ASSOC, 10, sort_id=0, child0=3, child1=2),
        GB.pack_enode(GB.KIND_BIN_ASSOC, 10, sort_id=0, child0=1, child1=2),
        GB.pack_enode(GB.KIND_BIN_ASSOC, 10, sort_id=0, child0=0, child1=5),
    ]
    probs.append(GB.pack_egraph_problem(en1, (), (), query_lhs=4, query_rhs=6, def_mask_proven=0, flags=2))
    meta.append({"id": "POS-ASSOC-REASSOC", "expect_proved": True})

    # --- Positive 2: AC-multiset `(a + b) + c == c + (b + a)` ---
    en2 = [
        GB.pack_enode(GB.KIND_VAR, 0, sort_id=0),
        GB.pack_enode(GB.KIND_VAR, 1, sort_id=0),
        GB.pack_enode(GB.KIND_VAR, 2, sort_id=0),
        GB.pack_enode(GB.KIND_BIN_AC, 11, sort_id=0, child0=0, child1=1),
        GB.pack_enode(GB.KIND_BIN_AC, 11, sort_id=0, child0=3, child1=2),
        GB.pack_enode(GB.KIND_BIN_AC, 11, sort_id=0, child0=1, child1=0),
        GB.pack_enode(GB.KIND_BIN_AC, 11, sort_id=0, child0=2, child1=5),
    ]
    probs.append(GB.pack_egraph_problem(en2, (), (), query_lhs=4, query_rhs=6, def_mask_proven=0, flags=1))
    meta.append({"id": "POS-AC-MULTISET", "expect_proved": True})

    # --- Positive 3: Guarded partial division `x / y == z` WITH proven DefMask bit 0 ---
    en3 = [
        GB.pack_enode(GB.KIND_VAR, 0, sort_id=0),
        GB.pack_enode(GB.KIND_VAR, 1, sort_id=0),
        GB.pack_enode(GB.KIND_PARTIAL, 20, sort_id=0, def_guard=1, child0=0, child1=1),
        GB.pack_enode(GB.KIND_CONST, 2, sort_id=0, def_guard=0),
    ]
    rl3 = [GB.pack_egraph_rule(101, GB.RULE_PARTIAL_GUARD, 0, 0, req_def_mask=1, lhs_node=2, rhs_node=3)]
    probs.append(GB.pack_egraph_problem(en3, rl3, (), query_lhs=2, query_rhs=3, def_mask_proven=1, flags=0))
    meta.append({"id": "POS-PARTIAL-GUARDED", "expect_proved": True})

    # --- Positive 4: Multi-output ordered Fredkin HyperEdge congruence (matching wire order!) ---
    # Nodes: 0=c, 1=a, 2=b, 3=a' (unified with 1), 4=Fredkin(c,a,b)->(c,a,b), 5=Fredkin(c,a',b)->(c,a',b)
    csr4 = [
        3, 3, 0, 1, 2, 0, 1, 2,  # off 0, len 8
        3, 3, 0, 3, 2, 0, 3, 2,  # off 8, len 8
    ]
    en4 = [
        GB.pack_enode(GB.KIND_VAR, 0, sort_id=0),
        GB.pack_enode(GB.KIND_VAR, 1, sort_id=0),
        GB.pack_enode(GB.KIND_VAR, 2, sort_id=0),
        GB.pack_enode(GB.KIND_VAR, 3, sort_id=0),
        GB.pack_enode(GB.CSR_HYPEREDGE, 30, is_csr=1, sort_id=0, child0=0, child1=8),
        GB.pack_enode(GB.CSR_HYPEREDGE, 30, is_csr=1, sort_id=0, child0=8, child1=8),
    ]
    rl4 = [GB.pack_egraph_rule(102, GB.RULE_DIRECT_EQ, 0, 0, req_def_mask=0, lhs_node=1, rhs_node=3)]
    probs.append(GB.pack_egraph_problem(en4, rl4, csr4, query_lhs=4, query_rhs=5, def_mask_proven=0, flags=0))
    meta.append({"id": "POS-FREDKIN-ORDERED", "expect_proved": True})

    # --- Positive 5: Multi-step Boruvka proof-forest chain `0 == 1 == 2` + congruence `f(0) == f(2)` ---
    en5 = [
        GB.pack_enode(GB.KIND_VAR, 0, sort_id=0),
        GB.pack_enode(GB.KIND_VAR, 1, sort_id=0),
        GB.pack_enode(GB.KIND_VAR, 2, sort_id=0),
        GB.pack_enode(GB.KIND_UNARY, 40, sort_id=0, child0=0, child1=0),
        GB.pack_enode(GB.KIND_UNARY, 40, sort_id=0, child0=2, child1=0),
    ]
    rl5 = [
        GB.pack_egraph_rule(103, GB.RULE_DIRECT_EQ, 0, 0, 0, 0, 1),
        GB.pack_egraph_rule(104, GB.RULE_DIRECT_EQ, 0, 0, 0, 1, 2),
    ]
    probs.append(GB.pack_egraph_problem(en5, rl5, (), query_lhs=3, query_rhs=4, def_mask_proven=0, flags=0))
    meta.append({"id": "POS-BORUVKA-CHAIN", "expect_proved": True})

    # --- Negative 1 (SM-10 / ANTI-VAC-EPROOF-1): Assoc-only `a * b = b * a` MUST BE REJECTED! ---
    en_n1 = [
        GB.pack_enode(GB.KIND_VAR, 0, sort_id=0),
        GB.pack_enode(GB.KIND_VAR, 1, sort_id=0),
        GB.pack_enode(GB.KIND_BIN_ASSOC, 10, sort_id=0, child0=0, child1=1),  # a * b
        GB.pack_enode(GB.KIND_BIN_ASSOC, 10, sort_id=0, child0=1, child1=0),  # b * a
    ]
    probs.append(GB.pack_egraph_problem(en_n1, (), (), query_lhs=2, query_rhs=3, def_mask_proven=0, flags=3))
    meta.append({"id": "NEG-ASSOC-COMM", "expect_proved": False})

    # --- Negative 2 (SM-09 / ANTI-VAC-EPROOF-2): AC-only `x * x = x` (set-dedup trap) MUST BE REJECTED! ---
    # Also uses explicit CSR ACBagPool {(0, mult=2)} vs {(0, mult=1)}!
    csr_n2 = [
        0 | (2 << 16),  # off 0, len 1: {(x, mult=2)}
        0 | (1 << 16),  # off 1, len 1: {(x, mult=1)}
    ]
    en_n2 = [
        GB.pack_enode(GB.KIND_VAR, 0, sort_id=0),
        GB.pack_enode(GB.CSR_AC_BAG, 11, is_csr=1, sort_id=0, child0=0, child1=1),  # x + x (mult 2)
        GB.pack_enode(GB.CSR_AC_BAG, 11, is_csr=1, sort_id=0, child0=1, child1=1),  # x (mult 1)
    ]
    probs.append(GB.pack_egraph_problem(en_n2, (), csr_n2, query_lhs=1, query_rhs=2, def_mask_proven=0, flags=3))
    meta.append({"id": "NEG-AC-IDEM-SETDEDUP", "expect_proved": False})

    # --- Negative 3 (SM-11 / ANTI-VAC-EPROOF-3a): Unguarded `1 / 0` (DefMask bypass) MUST BE REJECTED! ---
    en_n3 = [
        GB.pack_enode(GB.KIND_CONST, 1, sort_id=0),
        GB.pack_enode(GB.KIND_CONST, 0, sort_id=0),
        GB.pack_enode(GB.KIND_PARTIAL, 20, sort_id=0, def_guard=1, child0=0, child1=1),  # 1 / 0 (guard=1!)
        GB.pack_enode(GB.KIND_CONST, 0, sort_id=0),
    ]
    rl_n3 = [GB.pack_egraph_rule(201, GB.RULE_PARTIAL_GUARD, 0, 0, req_def_mask=1, lhs_node=2, rhs_node=3)]
    probs.append(GB.pack_egraph_problem(en_n3, rl_n3, (), query_lhs=2, query_rhs=3, def_mask_proven=0, flags=0))
    meta.append({"id": "NEG-PARTIAL-1DIV0", "expect_proved": False, "expect_status": GB.TAPE_REJECT_GUARD})

    # --- Negative 4 (SM-11 / ANTI-VAC-EPROOF-3b): Cross-sort `INST` MUST BE REJECTED! ---
    en_n4 = [
        GB.pack_enode(GB.KIND_VAR, 0, sort_id=0),
        GB.pack_enode(GB.KIND_VAR, 1, sort_id=1),  # DIFFERENT SORT!
    ]
    rl_n4 = [GB.pack_egraph_rule(202, GB.RULE_DIRECT_EQ, 0, 1, req_def_mask=0, lhs_node=0, rhs_node=1)]
    probs.append(GB.pack_egraph_problem(en_n4, rl_n4, (), query_lhs=0, query_rhs=1, def_mask_proven=0xFFFF, flags=0))
    meta.append({"id": "NEG-CROSS-SORT-INST", "expect_proved": False, "expect_status": GB.TAPE_REJECT_SORT})

    # --- Negative 5 (SM-12 / ANTI-VAC-EPROOF-4): Swapped Fredkin outputs MUST BE REJECTED! ---
    # Nodes: 0=bit0, 1=bit1; HyperEdge 2 = CSWAP(0,1,0)->(0,1,0); HyperEdge 3 = swapped(0,1,0)->(0,0,1)
    csr_n5 = [
        3, 3, 0, 1, 0, 0, 1, 0,  # off 0, len 8: outputs (0, 1, 0)
        3, 3, 0, 1, 0, 0, 0, 1,  # off 8, len 8: swapped outputs (0, 0, 1)
    ]
    en_n5 = [
        GB.pack_enode(GB.KIND_CONST, 0, sort_id=0),
        GB.pack_enode(GB.KIND_CONST, 1, sort_id=0),
        GB.pack_enode(GB.CSR_HYPEREDGE, 30, is_csr=1, sort_id=0, child0=0, child1=8),
        GB.pack_enode(GB.CSR_HYPEREDGE, 30, is_csr=1, sort_id=0, child0=8, child1=8),
    ]
    rl_n5 = [GB.pack_egraph_rule(203, GB.RULE_HYPEREDGE, 0, 0, req_def_mask=0, lhs_node=2, rhs_node=3)]
    probs.append(GB.pack_egraph_problem(en_n5, rl_n5, csr_n5, query_lhs=2, query_rhs=3, def_mask_proven=0, flags=0))
    meta.append({"id": "NEG-FREDKIN-SWAPPED-WIRES", "expect_proved": False, "expect_status": GB.TAPE_REJECT_WIRE})

    return b"".join(probs), meta


# ---------------------------------------------------------------------------
# Gate (v): 6-Process GpuSlotLease + Exclusive-Mutex + TerminateProcess Stress
# ---------------------------------------------------------------------------

def _slot_stress_worker_mode(argv: Sequence[str]) -> int:
    """Child process entrypoint for Gate (v) stress & TerminateProcess tests (zero GPU launches)."""
    mode = argv[0]
    run_dir = Path(argv[1])
    board_path = Path(argv[2])
    sem_name = argv[3]
    mut_name = argv[4]
    ev_log = Path(argv[5])
    worker_id = argv[6]

    if mode == "contend":
        with GR.GpuSlotLease(
            who=f"stress-{worker_id}",
            what=f"slot stress worker {worker_id}",
            evidence="temp-stress",
            max_wait_ms=15_000,
            poll_ms=10,
            run_dir=run_dir,
            board_path=board_path,
            sem_name=sem_name,
            mutex_name=mut_name,
            num_slots=3,
            register_ctrl_handler=False,
        ) as lease:
            t_acq = time.perf_counter_ns()
            k32 = GR._setup_kernel32()
            k32.Sleep(80)
            t_rel = time.perf_counter_ns()
            ev_log.write_text(
                f"ACQ {worker_id} {os.getpid()} {lease.slot_idx} {t_acq} {len(lease.stale_recoveries)}\n"
                f"REL {worker_id} {os.getpid()} {lease.slot_idx} {t_rel} 0\n",
                encoding="utf-8",
            )
            lease.set_outcome("completed", f"worker {worker_id} ok")
        return 0

    if mode == "victim_hold":
        # Acquire slot, signal ready file, then sleep indefinitely until TerminateProcess kills us!
        ready_file = Path(argv[7])
        lease = GR.GpuSlotLease(
            who="stress-victim",
            what="terminate-process crash victim",
            evidence="temp-stress",
            max_wait_ms=10_000,
            poll_ms=10,
            run_dir=run_dir,
            board_path=board_path,
            sem_name=sem_name,
            mutex_name=mut_name,
            num_slots=3,
            register_ctrl_handler=False,
        )
        lease.__enter__()
        ready_file.write_text(f"{os.getpid()} {lease.slot_idx}\n", encoding="utf-8")
        k32 = GR._setup_kernel32()
        for _ in range(600):
            k32.Sleep(100)
        return 0

    return 2


def run_slot_lease_stress_suite() -> Dict[str, Any]:
    """Execute Gate (v): 6-process contention + exclusive-mutex + TerminateProcess crash recovery."""
    my_pid = os.getpid()
    sem_name = f"Local\\SG3Phase2BStressSem_{my_pid}_{time.perf_counter_ns() & 0xFFFF}"
    mut_name = f"Local\\SG3Phase2BStressMut_{my_pid}_{time.perf_counter_ns() & 0xFFFF}"
    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    k32 = GR._setup_kernel32()

    with tempfile.TemporaryDirectory(prefix="sg3_slot_stress_") as td:
        tdir = Path(td)
        tboard = tdir.joinpath("TEMP_GPU_BOARD.md")
        tboard.write_text("| Time | State | Who | Detail | Evidence |\n|---|---|---|---|---|\n", encoding="utf-8")
        ev_logs: List[Path] = [tdir.joinpath(f"ev_w{idx}.log") for idx in range(6)]
        victim_ev_log = tdir.joinpath("ev_victim.log")

        # Keep kernel sync objects alive in parent across child lifetimes
        sem_h = k32.CreateSemaphoreW(None, 3, 3, sem_name)
        mut_h = k32.CreateMutexW(None, False, mut_name)
        assert sem_h and mut_h, "Failed to create isolated Local\\ stress sync objects"

        try:
            # --- Part A: Exclusive-mutex brief hold + 6 concurrent contending processes ---
            assert k32.WaitForSingleObject(wt.HANDLE(mut_h), 5000) == GR.WAIT_OBJECT_0
            procs: List[subprocess.Popen[str]] = []
            for idx in range(6):
                p = subprocess.Popen(
                    [
                        sys.executable,
                        str(Path(__file__).resolve()),
                        "--stress-worker",
                        "contend",
                        str(tdir),
                        str(tboard),
                        sem_name,
                        mut_name,
                        str(ev_logs[idx]),
                        f"w{idx}",
                    ],
                    env=env,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    text=True,
                )
                procs.append(p)
            # Hold exclusive mutex for 120 ms so children genuinely block on mutex before releasing
            k32.Sleep(120)
            k32.ReleaseMutex(wt.HANDLE(mut_h))

            for p in procs:
                out, err = p.communicate(timeout=30)
                assert p.returncode == 0, f"Stress worker failed rc={p.returncode}: {out} {err}"

            # Analyze concurrency timeline & board line integrity (per-worker files: zero append race!)
            events: List[Tuple[int, str, str, int]] = []
            for ev_p in ev_logs:
                for ln in ev_p.read_text(encoding="utf-8").splitlines():
                    parts = ln.split()
                    if len(parts) == 6:
                        events.append((int(parts[4]), parts[0], parts[1], int(parts[3])))
            assert len(events) == 12, f"Expected 12 ACQ/REL events from 6 workers, got {len(events)}"
            events.sort(key=lambda e: (e[0], 0 if e[1] == "REL" else 1))
            live = 0
            peak_concurrent = 0
            for _ts, kind, _wid, slot_i in events:
                assert 0 <= slot_i < 3
                if kind == "ACQ":
                    live += 1
                    if live > peak_concurrent:
                        peak_concurrent = live
                else:
                    live -= 1
            assert peak_concurrent <= 3, f"Exceeded 3 concurrent slots: peak={peak_concurrent}"
            assert live == 0, f"Unbalanced ACQ/REL events: live={live}"

            # Verify zero garbled lines in temp GPU-BOARD.md (header 2 lines + 6*2 = 14 lines)
            board_lines = [ln for ln in tboard.read_text(encoding="utf-8").splitlines() if ln.strip()]
            data_lines = board_lines[2:]
            assert len(data_lines) == 12, f"Expected 12 board lines for 6 workers, got {len(data_lines)}"
            for dl in data_lines:
                assert dl.startswith("| ") and dl.endswith(" |") and dl.count("|") == 6, f"Garbled board line: {dl!r}"

            # --- Part B: Hard Win32 TerminateProcess crash + Stale-PID Slot Recovery ---
            ready_file = tdir.joinpath("victim_ready.txt")
            victim = subprocess.Popen(
                [
                    sys.executable,
                    str(Path(__file__).resolve()),
                    "--stress-worker",
                    "victim_hold",
                    str(tdir),
                    str(tboard),
                    sem_name,
                    mut_name,
                    str(victim_ev_log),
                    "victim",
                    str(ready_file),
                ],
                env=env,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
            )
            # Wait until victim holds slot
            t0 = time.perf_counter_ns()
            while not ready_file.is_file():
                assert (time.perf_counter_ns() - t0) < 10_000_000_000, "Victim failed to acquire slot"
                k32.Sleep(20)
            v_info = ready_file.read_text(encoding="utf-8").strip().split()
            victim_pid = int(v_info[0])
            victim_slot = int(v_info[1])

            # Forcefully terminate victim via Win32 TerminateProcess (no cleanup / leaked semaphore count!)
            k32.TerminateProcess.argtypes = [wt.HANDLE, wt.UINT]
            k32.TerminateProcess.restype = wt.BOOL
            ok_term = k32.TerminateProcess(wt.HANDLE(int(victim._handle)), 137)
            assert ok_term, f"TerminateProcess failed: winerr={ctypes.get_last_error()}"
            victim.wait(timeout=10)

            # Now acquire ALL 3 slots simultaneously in 3 new leases (requires recovering the leaked slot!)
            rec_leases: List[GR.GpuSlotLease] = []
            total_recovered = 0
            try:
                for k in range(3):
                    ls = GR.GpuSlotLease(
                        who=f"recovery-{k}",
                        what="post-crash slot recovery check",
                        evidence="temp-stress",
                        max_wait_ms=5000,
                        poll_ms=10,
                        run_dir=tdir,
                        board_path=tboard,
                        sem_name=sem_name,
                        mutex_name=mut_name,
                        num_slots=3,
                        register_ctrl_handler=False,
                    )
                    ls.__enter__()
                    total_recovered += len(ls.stale_recoveries)
                    rec_leases.append(ls)
                claimed_slots = sorted(ls.slot_idx for ls in rec_leases if ls.slot_idx is not None)
                assert claimed_slots == [0, 1, 2], f"Failed to reclaim all 3 slots: {claimed_slots}"
                assert total_recovered >= 1, "Expected >= 1 stale-PID recovery after TerminateProcess"
            finally:
                for ls in rec_leases:
                    ls.set_outcome("completed", "recovered")
                    ls.release()

            return {
                "workers_completed": 6,
                "peak_concurrent_slots": peak_concurrent,
                "board_lines_verified": len(data_lines),
                "garbled_board_lines": 0,
                "terminate_process_victim_pid": victim_pid,
                "terminate_process_victim_slot": victim_slot,
                "stale_pid_recoveries": total_recovered,
                "all_3_slots_reclaimed_post_crash": True,
            }
        finally:
            k32.CloseHandle(wt.HANDLE(sem_h))
            k32.CloseHandle(wt.HANDLE(mut_h))


# ---------------------------------------------------------------------------
# Main Live RX 7900 XTX Verification Driver
# ---------------------------------------------------------------------------

def main() -> int:
    if len(sys.argv) >= 2 and sys.argv[1] == "--stress-worker":
        return _slot_stress_worker_mode(sys.argv[2:])

    write_receipt = False
    export_fixtures = False
    for arg in sys.argv[1:]:
        if arg == "--check-only":
            write_receipt = False
        elif arg == "--write-receipt":
            write_receipt = True
            export_fixtures = True
        elif arg == "--export-eproof-fixtures":
            export_fixtures = True
        else:
            raise SystemExit(
                f"Unknown flag {arg!r}. Usage: python tests/test_gpu_replay_v3.py "
                "[--check-only | --write-receipt | --export-eproof-fixtures]"
            )

    t_all_start = time.perf_counter_ns()
    assert not GR.is_hip_dll_loaded(), "amdhip64_6.dll must not be loaded before GpuSlotLease"

    # Pre-flight: exact pure-integer LUT check + Tier-2 AMDGCN ISA/YAML inspection of all 3 .hsacos
    verify_log2_lut_exact_integer()
    hsaco_records: List[Dict[str, Any]] = []
    for name, src_rel, bin_p in (
        ("bb3_genesis", "kernels/bb3_genesis.hip", GB.HSACO_GENESIS),
        ("bb3_egraph", "kernels/bb3_egraph.hip", GB.HSACO_EGRAPH),
        ("bb3_lattice_bridge", "kernels/bb3_lattice_bridge.hip", GB.HSACO_LATTICE),
    ):
        src_p = REPO_ROOT.joinpath(src_rel)
        t1_v = V.scan_c_or_hip_file(src_p, src_rel)
        assert not t1_v, f"Tier-1 HIP scan violations on {src_rel}: {t1_v}"
        kmeta, bin_b3 = audit_hsaco_and_metadata(bin_p)
        hsaco_records.append(
            {
                "name": name,
                "src_path": src_rel,
                "src_blake3": GR.blake3_hash(src_p.read_bytes()).hex(),
                "flags": list(HIP_COMPILE_FLAGS),
                "bin_path": str(bin_p),
                "bin_blake3": bin_b3,
                "bin_bytes": bin_p.stat().st_size,
                "kernels": kmeta,
                "amdgcn_violations": 0,
            }
        )

    # Gate (v): Run 6-process GpuSlotLease + exclusive-mutex + TerminateProcess stress (isolated Local\ objects)
    stress_res = run_slot_lease_stress_suite()

    # Prepare deterministic inputs before acquiring production RX 7900 XTX slot
    _, seed0 = GR.bench_v3_alpha_seed(0)
    anchor_cid, anchor_probes = GB.build_anchor_probes()
    dyn_cid, dynamic_probes = GB.build_dynamic_probes()
    eg_probs_bytes, eg_meta = build_egraph_test_suite()

    # Build 20 mock AISlot records covering every (family_id=0..4, stratum=0..3) with (stratum << 28) in param_shape,
    # plus 64 guided ProposalSlot records exercising ALL 5 evolutionary op_modes (0..4) across all 5 families & 4 strata!
    ai_slots_list: List[bytes] = []
    for k in range(20):
        fam_k = k % 5
        strat_k = (k // 5) & 3
        cid_k = GR.blake3_derive_key("TEST:AISLOT", struct.pack("<Q", k), 32)
        sig_k = [((k + 1) * 0x0123456789ABCDEF + b) & GB.MASK64 for b in range(16)]
        p1_k = ((0x13579BDF2468ACE0 ^ (k * 0x9E3779B97F4A7C15)) + 0x1122334455667788) & GB.MASK64
        p2_k = ((0xFEDCBA9876543210 ^ (k * 0xBF58476D1CE4E5B9)) + 0x0102030405060708) & GB.MASK64
        p3_k = ((0x0F1E2D3C4B5A6978 ^ (k * 0x94D049BB133111EB)) + 0x0011223344556677) & GB.MASK64
        p4_k = (k * 0x1020304050607080) & GB.MASK64
        payload_32 = struct.pack("<4Q", p1_k, p2_k, p3_k, p4_k)
        param_shape_k = ((strat_k << 28) | 0x01030201) & GB.MASK32
        body_248 = struct.pack(
            "<32s16QQQIIIIIIIIHHHH32s",
            cid_k, *sig_k, sig_k[0], 0x1000 + k, 0, 1024, 512, 2048, 512,
            0xFFFFFFFF, param_shape_k, 0x01020304, fam_k, 0x3F, 1, 1, payload_32,
        )
        csum = GR.blake3_u64("SG3:AISLOT", body_248)
        ai_slots_list.append(body_248 + struct.pack("<Q", csum))
    ai_slots_bytes = b"".join(ai_slots_list)
    prop_slots = b"".join(
        GB.pack_proposal_slot(
            proposal_id=i,
            parent_slot_hash=(0x1000 + (i % 20)) if (i % 5) != 0 else 0,
            epoch=1,
            family_id=i % 5,
            stratum=(i // 5) & 3,
            op_mode=i % 5,
            flags=0x0F,
            def_mask=0xFFFFFFFF,
            param_shape=(((i // 5) & 3) << 28) | 0x00030201,
            seed_mix=0xCAFE0000 + i,
        )
        for i in range(64)
    )
    prop_batch_cid, _ = GB.compute_proposal_batch_cid(1, 64, 0, prop_slots)

    # Formal context for PCbO (16 objects x 12 attributes, rich lattice!)
    pcbo_extents = [
        0xFFFF, 0x00FF, 0xFF00, 0x0F0F, 0xF0F0, 0x3333,
        0xCCCC, 0x5555, 0xAAAA, 0x7777, 0xEEEE, 0x1234,
    ]

    # CPU Reference Replays (exact goldens)
    cpu_gen_blind = GB.cpu_genesis_run(
        seed0, 0, 0, 128, anchor_probes=anchor_probes, dynamic_probes=dynamic_probes, filter_mode=0
    )
    cpu_gen_fm1 = GB.cpu_genesis_run(
        seed0, 0, 0, 128, anchor_probes=anchor_probes, dynamic_probes=dynamic_probes, filter_mode=1
    )
    assert cpu_gen_blind.candidates_bytes == cpu_gen_fm1.candidates_bytes, (
        "Unbiased invariant failed on CPU: filter_mode=0 != filter_mode=1 with empty proposals"
    )
    cpu_gen_guided = GB.cpu_genesis_run(
        seed0, 1, 0, 64, proposals=prop_slots, ai_slots=ai_slots_bytes,
        anchor_probes=anchor_probes, dynamic_probes=dynamic_probes, filter_mode=0,
    )
    cpu_gen_ovf = GB.cpu_genesis_run(
        seed0, 2, 0, 64, anchor_probes=anchor_probes, dynamic_probes=dynamic_probes, filter_mode=0
    )
    cpu_gen_null = GB.cpu_genesis_run(
        seed0, 3, 0, 4096, anchor_probes=anchor_probes, dynamic_probes=dynamic_probes, filter_mode=2
    )
    cpu_eg = GB.cpu_egraph_run(eg_probs_bytes)
    cpu_pcbo = GB.cpu_pcbo_run(pcbo_extents, max_depth=4, num_objects=16)
    cpu_score = GB.cpu_lattice_score_run(cpu_gen_blind.candidates_bytes, epsilon_q10=16)

    # Acquire LIVE RX 7900 XTX GPU shared slot (AGENTS.md + GPU-BOARD.md protocol!)
    gpu_device_name = ""
    gpu_runtime_ver = 0
    gpu_peak_vram = 0

    with GR.GpuSlotLease(
        who="v3-2b-gpu",
        what="Phase 2B live RX 7900 XTX bit-exact GPU==CPU replay, unbiased null-control, overflow retry & chunk-invariance",
        evidence="math-big-bang-v2/evidence/step2b_gpu_replay.json",
    ) as lease:
        r_gen = GR.HipModuleRunner(GB.HSACO_GENESIS)
        r_eg = GR.HipModuleRunner(GB.HSACO_EGRAPH)
        r_lat = GR.HipModuleRunner(GB.HSACO_LATTICE)
        try:
            gpu_device_name = r_gen.device_name
            gpu_runtime_ver = r_gen.runtime_ver

            # --- Gate (i)a: bb3_genesis GPU == CPU (Blind fm=0 == fm=1 + Guided Evolutionary op_mode 0..4 + Null fm=2) ---
            gpu_gen_B = GB.bb3_genesis_run(
                r_gen, seed0, 0, 0, 128,
                anchor_probes=anchor_probes, dynamic_probes=dynamic_probes,
                filter_mode=0, physical_chunk=128, init_cap=128,
            )
            assert gpu_gen_B.candidates_blake3 == cpu_gen_blind.candidates_blake3, (
                f"Genesis blind mismatch: gpu={gpu_gen_B.candidates_blake3} cpu={cpu_gen_blind.candidates_blake3}"
            )
            assert gpu_gen_B.candidates_bytes == cpu_gen_blind.candidates_bytes

            gpu_gen_fm1 = GB.bb3_genesis_run(
                r_gen, seed0, 0, 0, 128,
                anchor_probes=anchor_probes, dynamic_probes=dynamic_probes,
                filter_mode=1, physical_chunk=128, init_cap=128,
            )
            assert gpu_gen_fm1.candidates_blake3 == gpu_gen_B.candidates_blake3, (
                f"Unbiased filter_mode=0 != filter_mode=1 mismatch: fm0={gpu_gen_B.candidates_blake3} fm1={gpu_gen_fm1.candidates_blake3}"
            )
            assert gpu_gen_fm1.candidates_bytes == gpu_gen_B.candidates_bytes

            gpu_gen_guided = GB.bb3_genesis_run(
                r_gen, seed0, 1, 0, 64,
                proposals=prop_slots, ai_slots=ai_slots_bytes,
                anchor_probes=anchor_probes, dynamic_probes=dynamic_probes,
                filter_mode=0, physical_chunk=64, init_cap=64,
            )
            assert gpu_gen_guided.candidates_blake3 == cpu_gen_guided.candidates_blake3, (
                f"Genesis guided mismatch: gpu={gpu_gen_guided.candidates_blake3} cpu={cpu_gen_guided.candidates_blake3}"
            )
            assert gpu_gen_guided.candidates_bytes == cpu_gen_guided.candidates_bytes

            gpu_gen_null = GB.bb3_genesis_run(
                r_gen, seed0, 3, 0, 4096,
                anchor_probes=anchor_probes, dynamic_probes=dynamic_probes,
                filter_mode=2, physical_chunk=1024, init_cap=4096,
            )
            assert gpu_gen_null.candidates_blake3 == cpu_gen_null.candidates_blake3, (
                f"Genesis null-control mismatch: gpu={gpu_gen_null.candidates_blake3} cpu={cpu_gen_null.candidates_blake3}"
            )
            assert gpu_gen_null.candidates_bytes == cpu_gen_null.candidates_bytes
            assert (100 * gpu_gen_null.gpsync_t2_passed) < 4096, (
                f"Natural null-control FP rate >= 1%: {gpu_gen_null.gpsync_t2_passed} of 4096"
            )

            # --- Gate (iv)a: Chunk-Invariance (chunk = B vs chunk = B // 4) ---
            gpu_gen_B4 = GB.bb3_genesis_run(
                r_gen, seed0, 0, 0, 128,
                anchor_probes=anchor_probes, dynamic_probes=dynamic_probes,
                physical_chunk=32, init_cap=128,
            )
            assert gpu_gen_B4.sublaunch_count == 4
            assert gpu_gen_B4.candidates_blake3 == gpu_gen_B.candidates_blake3
            assert gpu_gen_B4.candidates_bytes == gpu_gen_B.candidates_bytes

            # --- Gate (iv)b: Synthetic 450 ms Halving (identical digest) & 1600 ms TDR Hard-Stop ---
            gpu_gen_450 = GB.bb3_genesis_run(
                r_gen, seed0, 0, 0, 128,
                anchor_probes=anchor_probes, dynamic_probes=dynamic_probes,
                physical_chunk=64, init_cap=128,
                synthetic_sync_ns=[450_000_000, 450_000_000, 100_000_000, 100_000_000],
            )
            assert any(d.halve_physical_sublaunch for d in gpu_gen_450.sync_decisions)
            assert gpu_gen_450.sublaunch_count > 2
            assert gpu_gen_450.candidates_blake3 == gpu_gen_B.candidates_blake3

            tdr_stopped = False
            try:
                GB.bb3_genesis_run(
                    r_gen, seed0, 0, 0, 32,
                    anchor_probes=anchor_probes, dynamic_probes=dynamic_probes,
                    physical_chunk=32, init_cap=32,
                    synthetic_sync_ns=[1_600_000_000],
                )
            except GR.GpuSyncHardStopError:
                tdr_stopped = True
            assert tdr_stopped, "Synthetic 1600 ms failed to trigger GpuSyncHardStopError"

            # --- Gate (iii): Forced overflow_count retry (init_cap = 1, >= 3 doublings, clean VRAM reset) ---
            gpu_gen_single = GB.bb3_genesis_run(
                r_gen, seed0, 2, 0, 64,
                anchor_probes=anchor_probes, dynamic_probes=dynamic_probes,
                physical_chunk=64, init_cap=128,
            )
            gpu_gen_ovf = GB.bb3_genesis_run(
                r_gen, seed0, 2, 0, 64,
                anchor_probes=anchor_probes, dynamic_probes=dynamic_probes,
                physical_chunk=64, init_cap=1,
            )
            assert gpu_gen_ovf.retry_count >= 3, f"Expected >= 3 overflow doublings, got {gpu_gen_ovf.retry_count}"
            assert gpu_gen_ovf.candidates_blake3 == gpu_gen_single.candidates_blake3 == cpu_gen_ovf.candidates_blake3
            assert gpu_gen_ovf.candidates_bytes == gpu_gen_single.candidates_bytes

            # --- Gate (i)b & (ii): bb3_egraph GPU == CPU + Chunk-Invariance + 5 Negative Rejections ---
            gpu_eg_full = GB.bb3_egraph_run(r_eg, eg_probs_bytes, physical_chunk=len(eg_meta))
            gpu_eg_chunked = GB.bb3_egraph_run(r_eg, eg_probs_bytes, physical_chunk=2)
            assert gpu_eg_full.tapes_blake3 == cpu_eg.tapes_blake3 == gpu_eg_chunked.tapes_blake3
            assert gpu_eg_full.tapes_bytes == cpu_eg.tapes_bytes
            assert gpu_eg_full.proved_count == 5

            # --- Gate (i)c: bb3_lattice_bridge (PCbO + overflow retry + Archive Score/Pareto) GPU == CPU ---
            gpu_pcbo = GB.bb3_pcbo_run(r_lat, pcbo_extents, max_depth=4, num_objects=16, init_cap=2)
            assert gpu_pcbo.retry_count >= 1
            assert gpu_pcbo.concepts_blake3 == cpu_pcbo.concepts_blake3
            assert gpu_pcbo.concepts_bytes == cpu_pcbo.concepts_bytes

            gpu_score = GB.bb3_lattice_score_run(r_lat, gpu_gen_B.candidates_bytes, epsilon_q10=16)
            assert gpu_score.scores_blake3 == cpu_score.scores_blake3
            assert gpu_score.scores_bytes == cpu_score.scores_bytes

            gpu_peak_vram = max(
                r_gen.vram_pool.peak_bytes,
                r_eg.vram_pool.peak_bytes,
                r_lat.vram_pool.peak_bytes,
            )
            assert gpu_peak_vram <= GR.SLOT_VRAM_LIMIT_BYTES
            lease.set_outcome(
                "completed",
                f"3/3 HSACOs bit-exact GPU==CPU; null_fp={gpu_gen_null.gpsync_t2_passed}of4096; "
                f"ovf_retries={gpu_gen_ovf.retry_count}; peak_vram={gpu_peak_vram}B",
            )
        finally:
            r_lat.close()
            r_eg.close()
            r_gen.close()

    # Reference ImportSig CIDs for pure Module-A `Spec_EProof` DEF and `SilVM-0` `eproof_prog` DEF:
    # EVERY positive EProof slab AND EVERY ANTI-VAC-EPROOF-1..4 slab MUST import these EXACT CIDs!
    sb_ref = B.SlabBuilder()
    sp_ref = GB.install_spec_eproof_defs(sb_ref)
    prog_ref = sb_ref.add_import_def(B.word_slice(), B.word_slice_lit(GB.build_silvm_eproof_checker_prog()))

    # Verify EProof positive tapes & negative rejections + opposite-CCX Ring-2 certification!
    eproof_positive_receipts: List[Dict[str, Any]] = []
    eproof_negative_checks: List[Dict[str, Any]] = []
    antivac_receipts: List[Dict[str, Any]] = []
    pos_eproof_cases: List[Tuple[str, bytes, bytes]] = []

    with tempfile.TemporaryDirectory(prefix="sg3_eproof_ring2_") as td:
        td_p = Path(td)
        for idx, info in enumerate(eg_meta):
            prob_raw = eg_probs_bytes[idx * GB.SIZE_EGRAPH_PROBLEM : (idx + 1) * GB.SIZE_EGRAPH_PROBLEM]
            tape_raw = gpu_eg_full.tapes_bytes[idx * GB.SIZE_EPROOF_TAPE : (idx + 1) * GB.SIZE_EPROOF_TAPE]
            hdr = GB.ST_EPROOF_HDR.unpack_from(tape_raw, 0)
            status, nsteps = int(hdr[1]), int(hdr[2])
            if info["expect_proved"]:
                assert status == GB.TAPE_PROVED and nsteps >= 1, f"{info['id']} failed: status={status} steps={nsteps}"
                pos_eproof_cases.append((str(info["id"]), prob_raw, tape_raw))
                slab = GB.compile_eproof_tape_to_slab(prob_raw, tape_raw, name=str(info["id"]))
                assert slab.imports[sp_ref.spec_bool.index].cid == sp_ref.spec_bool.cid, f"{info['id']} Spec_Bool CID drift"
                assert slab.imports[sp_ref.spec_eproof.index].cid == sp_ref.spec_eproof.cid, f"{info['id']} Spec_EProof CID drift"
                assert slab.imports[prog_ref.index].cid == prog_ref.cid, f"{info['id']} SilVM eproof_prog CID drift"
                sp = td_p.joinpath(f"{info['id']}.slab")
                sp.write_bytes(slab.slab_bytes)
                ok, rn, nonce, mc, vs = GB.verify_slab_opposite_ccx(sp)
                assert ok
                eproof_positive_receipts.append(
                    {
                        "id": info["id"],
                        "tape_steps": nsteps,
                        "spec_eproof_cid": sp_ref.spec_eproof.cid.hex(),
                        "ring2_rn": rn,
                        "nonce": nonce,
                        "units": mc,
                        "vm_steps": vs,
                        "slab_merkle_root": slab.content_merkle_root.hex(),
                    }
                )
            else:
                assert status != GB.TAPE_PROVED and nsteps == 0, f"{info['id']} FALSE ACCEPT: status={status}"
                if "expect_status" in info:
                    assert status == info["expect_status"], f"{info['id']} status={status} != {info['expect_status']}"
                eproof_negative_checks.append(
                    {
                        "id": info["id"],
                        "rejected": True,
                        "tape_status": status,
                        "tape_steps": nsteps,
                    }
                )

        # Verify all 4 mandatory SEMANTIC_ORACLE_GATE.md ANTI-VAC-EPROOF-1..4 Spec_EProof(bad) -> Empty proofs!
        antivacs = GB.build_eproof_antivac_slabs()
        for aid, slab in antivacs.items():
            assert slab.imports[sp_ref.spec_bool.index].cid == sp_ref.spec_bool.cid, f"{aid} Spec_Bool CID drift"
            assert slab.imports[sp_ref.spec_eproof.index].cid == sp_ref.spec_eproof.cid, f"{aid} Spec_EProof CID drift"
            assert slab.imports[prog_ref.index].cid == prog_ref.cid, f"{aid} SilVM eproof_prog CID drift"
            sp = td_p.joinpath(f"{aid}.slab")
            sp.write_bytes(slab.slab_bytes)
            ok, rn, nonce, mc, vs = GB.verify_slab_opposite_ccx(sp)
            assert ok
            antivac_receipts.append(
                {
                    "id": aid,
                    "axiom_mask": 0,
                    "caps": 0,
                    "spec_eproof_cid": sp_ref.spec_eproof.cid.hex(),
                    "ring2_rn_c99_eq_rust": rn,
                    "nonce": nonce,
                    "units": mc,
                    "vm_steps": vs,
                    "slab_merkle_root": slab.content_merkle_root.hex(),
                }
            )

    if export_fixtures:
        GB.export_eproof_oracle_fixtures(pos_eproof_cases)

    assert BENCH_MANIFEST_PATH.is_file(), f"Missing pre-registered bench manifest: {BENCH_MANIFEST_PATH}"
    manifest_sha256 = hashlib.sha256(BENCH_MANIFEST_PATH.read_bytes()).hexdigest()
    tree_blake3 = V.compute_canonical_tree_blake3(REPO_ROOT)
    elapsed_ns = time.perf_counter_ns() - t_all_start

    receipt: Dict[str, Any] = {
        "schema": "STEP2B_GPU_REPLAY_V3",
        "phase": "2b",
        "tree_blake3": tree_blake3,
        "manifest_sha256": manifest_sha256,
        "device_name": gpu_device_name,
        "hip_runtime_version": gpu_runtime_ver,
        "peak_vram_bytes": gpu_peak_vram,
        "slot_vram_limit_bytes": GR.SLOT_VRAM_LIMIT_BYTES,
        "elapsed_ns": elapsed_ns,
        "anchor_probe_cid": anchor_cid.hex(),
        "dynamic_probe_cid": dyn_cid.hex(),
        "proposal_batch_cid": prop_batch_cid.hex(),
        "spec_eproof_def_cid": sp_ref.spec_eproof.cid.hex(),
        "silvm_eproof_prog_cid": prog_ref.cid.hex(),
        "all_9_eproof_slabs_share_identical_spec_cid": True,
        "artifacts": hsaco_records,
        "gpu_cpu_replay": {
            "bb3_genesis_blind": {
                "seed_u64_hex": f"0x{seed0:016x}",
                "work_count": 128,
                "emitted_count": gpu_gen_B.emitted_count,
                "gpsync_t2_passed": gpu_gen_B.gpsync_t2_passed,
                "gpu_blake3": gpu_gen_B.candidates_blake3,
                "cpu_blake3": cpu_gen_blind.candidates_blake3,
                "bit_exact_match": True,
            },
            "bb3_genesis_unbiased_fm0_eq_fm1": {
                "work_count": 128,
                "fm0_blake3": gpu_gen_B.candidates_blake3,
                "fm1_blake3": gpu_gen_fm1.candidates_blake3,
                "bit_exact_match": True,
            },
            "bb3_genesis_guided_proposal_aislot": {
                "work_count": 64,
                "op_modes_exercised": [0, 1, 2, 3, 4],
                "emitted_count": gpu_gen_guided.emitted_count,
                "gpu_blake3": gpu_gen_guided.candidates_blake3,
                "cpu_blake3": cpu_gen_guided.candidates_blake3,
                "bit_exact_match": True,
            },
            "bb3_genesis_null_control_fm2": {
                "work_count": 4096,
                "gpsync_t2_passed": gpu_gen_null.gpsync_t2_passed,
                "false_positive_bps": (gpu_gen_null.gpsync_t2_passed * 10000) // 4096,
                "below_1_percent_integer_gate": (100 * gpu_gen_null.gpsync_t2_passed) < 4096,
                "gpu_blake3": gpu_gen_null.candidates_blake3,
                "cpu_blake3": cpu_gen_null.candidates_blake3,
                "bit_exact_match": True,
            },
            "bb3_egraph": {
                "problem_count": gpu_eg_full.problem_count,
                "proved_count": gpu_eg_full.proved_count,
                "gpu_blake3": gpu_eg_full.tapes_blake3,
                "cpu_blake3": cpu_eg.tapes_blake3,
                "chunked_blake3": gpu_eg_chunked.tapes_blake3,
                "bit_exact_match": True,
            },
            "bb3_pcbo": {
                "total_concepts": gpu_pcbo.total_concepts,
                "levels_completed": gpu_pcbo.levels_completed,
                "overflow_retries": gpu_pcbo.retry_count,
                "gpu_blake3": gpu_pcbo.concepts_blake3,
                "cpu_blake3": cpu_pcbo.concepts_blake3,
                "bit_exact_match": True,
            },
            "bb3_lattice_score": {
                "count": gpu_score.count,
                "archive_s_count": gpu_score.archive_s_count,
                "archive_t_count": gpu_score.archive_t_count,
                "archive_p_count": gpu_score.archive_p_count,
                "gpu_blake3": gpu_score.scores_blake3,
                "cpu_blake3": cpu_score.scores_blake3,
                "bit_exact_match": True,
            },
        },
        "overflow_retry_test": {
            "init_cap": 1,
            "work_count": 64,
            "emitted_count": gpu_gen_ovf.emitted_count,
            "doublings_executed": gpu_gen_ovf.retry_count,
            "overflow_blake3": gpu_gen_ovf.candidates_blake3,
            "single_pass_blake3": gpu_gen_single.candidates_blake3,
            "cpu_blake3": cpu_gen_ovf.candidates_blake3,
            "bit_exact_match": True,
        },
        "chunk_invariance_and_sync_thresholds": {
            "chunk_B": 128,
            "chunk_B_div_4": 32,
            "sublaunch_count_B": gpu_gen_B.sublaunch_count,
            "sublaunch_count_B_div_4": gpu_gen_B4.sublaunch_count,
            "digest_B": gpu_gen_B.candidates_blake3,
            "digest_B_div_4": gpu_gen_B4.candidates_blake3,
            "synthetic_450ms_sublaunches": gpu_gen_450.sublaunch_count,
            "synthetic_450ms_digest": gpu_gen_450.candidates_blake3,
            "synthetic_1600ms_tdr_hard_stop_triggered": tdr_stopped,
            "chunk_invariance_bit_exact": True,
        },
        "eproof_ring2_positive": eproof_positive_receipts,
        "eproof_negative_rejections": eproof_negative_checks,
        "eproof_antivac_ring2_proofs": antivac_receipts,
        "slot_lease_stress": stress_res,
        "scope_disclaimer": (
            "This receipt certifies finite GPU-vs-CPU bit-exact replay, AMDGCN zero-FP/zero-spill ISA "
            "compliance, EProof anti-vacuity gates, and Windows shared-slot concurrency on RX 7900 XTX. "
            "Finite replay and fixed-width verification metrics say nothing about open conjectures or zeros."
        ),
        "paper_inputs": [
            {
                "id": "PCBO-GANTER-KRAJCA",
                "citation": "Krajca, Outrata, Vychodil (2010), Parallel Recursive Algorithm for FCA (PCbO) / Ganter Close-by-One lectic order.",
                "status": "algorithmic_reference_verified_by_cpu_replay",
            },
            {
                "id": "EGG-CONGRUENCE-EPROOF",
                "citation": "Willsey et al. (2021), egg: Fast and Extensible Equality Saturation; Flatt et al. (2022), Small Proofs from Congruence Closure.",
                "status": "checked_by_Ring2_Spec_EProof_SilVM0_and_ANTI_VAC_EPROOF_1_to_4",
            },
        ],
    }

    receipt_json = json.dumps(receipt, indent=2) + "\n"
    if write_receipt:
        EVIDENCE_PATH.parent.mkdir(parents=True, exist_ok=True)
        EVIDENCE_PATH.write_text(receipt_json, encoding="utf-8")
        _, j_viols = V.scan_json_file(EVIDENCE_PATH, "evidence/step2b_gpu_replay.json")
        assert not j_viols, f"Receipt JSON violations: {j_viols}"
        b_viols = V.verify_receipt_binding(REPO_ROOT, EVIDENCE_PATH)
        assert not b_viols, f"Receipt binding violations: {b_viols}"
        mode_tag = "WRITE-RECEIPT"
    else:
        with tempfile.TemporaryDirectory(prefix="sg3_receipt_ro_") as td_ro:
            tmp_rec = Path(td_ro).joinpath("step2b_gpu_replay_check.json")
            tmp_rec.write_text(receipt_json, encoding="utf-8")
            _, j_viols = V.scan_json_file(tmp_rec, "step2b_gpu_replay_check.json")
            assert not j_viols, f"In-memory receipt JSON violations: {j_viols}"
        for art in hsaco_records:
            src_live = GR.blake3_hash(REPO_ROOT.joinpath(str(art["src_path"])).read_bytes()).hex()
            bin_live = GR.blake3_hash(Path(str(art["bin_path"])).read_bytes()).hex()
            assert src_live == art["src_blake3"] and bin_live == art["bin_blake3"]
        mode_tag = "CHECK-ONLY"

    print(
        f"test_gpu_replay_v3 [{mode_tag}] PASS ({elapsed_ns // 1_000_000} ms): "
        f"device={gpu_device_name!r}, 3/3 HSACOs bit-exact GPU==CPU, "
        f"fm0==fm1 exact, null_fp={gpu_gen_null.gpsync_t2_passed}of4096 (<1%), "
        f"5/5 EProof positive + 4/4 ANTI-VAC-EPROOF shared Spec_EProof CID & Ring-2 CCX parity, "
        f"5/5 EProof negatives rejected, ovf_retries={gpu_gen_ovf.retry_count}, "
        f"chunk B==B//4==450ms bit-exact, 1600ms TDR-stop=True, "
        f"6-proc stress peak={stress_res['peak_concurrent_slots']}/3 + TerminateProcess recovered={stress_res['stale_pid_recoveries']}."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
