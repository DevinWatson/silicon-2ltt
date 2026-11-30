"""Track A2 (`A2-10M`): `10,000,000`-Node Verified Streaming LRU-Stress & External Checkers.

Clean-Sheet Master Plan v3.3 (`Bench-v3-Alpha`, Phase 2A).
100% Zero-Float Cert-Plane Compliant (`axiom_mask = 0x0000`, `caps = 0`, zero `sorry`).

Architecture:
  - Generates a genuine `10,000,000`-node verified dependency-chained SLIR v3.3 DAG
    across `40` streaming `.slab` slabs (`E:\\math-big-bang-v2\\bench_corpus\\slab_10m\\`):
      * `40` slabs x `500` units/slab x `500` DAG nodes/item = `10,000,000` verified item
        DAG nodes (plus `820` chained `KIND_DEF` `ImportSig` nodes across ranks `0..39`).
      * Every slab is `~1.8 MiB` (`<= 32 MiB` Zone A cap); total bundle is `~70 MiB > 64 MiB`
        `siv3-wire` LRU AST cache size.
      * Every item proves a distinct verified 64-bit carry-add/XOR chain identity
        `IdF Word64 (chain_expr(chain_val[s], seed_{s,m})) (w64_lit expected)` via `refl_f`,
        with `0` dead nodes, `0` free vars, `100%` distinct `ClaimCID`s, and monotonic rank
        chaining (`rank = s + 1`) across all 40 slabs.
  - Verifies BOTH Checker A (`siv3_check_gcc_o2.exe`, C99) and Checker B (`siv3.exe`, Rust)
    achieve 100% bit-exact opposite-CCX `R_N` parity AND BOTH satisfy the hard `< 200 MB`
    (`209,715,200` B) RAM cap on BOTH `PeakJobMemoryUsed` and `PeakWorkingSetSize` at BOTH
    `T = 1` (single process) and `T = 8` (8 concurrent worker processes summed).
  - Benchmarks honest, apples-to-apples, `sorryAx`-free, `native_decide`-free Lean `v4.35.0`
    (`lean.exe`) + `leanexport.exe` (`3.1.0`) + `nanoda_bin.exe` (`0.4.19`) on the exact
    same pre-computed literal `UInt64` ADD/XOR dependency chains (zero `splitmix64` / `% 3`
    inside Lean!) at `T = 1` and `T = 8` (`>= 5` cold runs).
"""

from __future__ import annotations

import concurrent.futures
import json
import os
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from units import slir_v3 as M  # noqa: E402
from bench import win_job_meter as W  # noqa: E402

# ---------------------------------------------------------------------------
# Frozen Track A2 Constants & Paths
# ---------------------------------------------------------------------------

A2_NUM_SLABS: int = 40
A2_ITEMS_PER_SLAB: int = 500
A2_NODES_PER_ITEM: int = 500
A2_TOTAL_ITEM_NODES: int = A2_NUM_SLABS * A2_ITEMS_PER_SLAB * A2_NODES_PER_ITEM  # 10,000,000

A2_RAM_CAP_BYTES: int = 209_715_200  # 200 MiB hard ceiling (Job & WS!)
W64_MASK: int = (1 << 64) - 1

# Honest Lean v4.35.0 / leanexport / nanoda_bin comparable DAG size:
# Exact same 500-op chained UInt64 ADD/XOR dependency structure, 200 theorems x 500 ops = 100,000 DAG nodes
# (larger counts exceed 4 GB / 10 min in Lean's pure kernel; both raw and per-node integer ratios are reported!).
A2_LEAN_CHAINS: int = 200
A2_LEAN_OPS_PER_CHAIN: int = 500
A2_LEAN_TOTAL_NODES: int = A2_LEAN_CHAINS * A2_LEAN_OPS_PER_CHAIN

SLAB_10M_DIR = Path(r"E:\math-big-bang-v2\bench_corpus\slab_10m")
LEAN_A2_DIR = Path(r"E:\math-big-bang-v2\bench_corpus\lean_a1\a2_10m")

LEANEXPORT_EXE = Path(r"C:\Users\devin\.elan\toolchains\leanprover--lean4---v4.35.0\bin\leanexport.exe")
NANODA_BIN_EXE = Path(r"C:\Users\devin\.elan\toolchains\leanprover--lean4---v4.35.0\bin\nanoda_bin.exe")
V4CHECK_EXE = Path(r"E:\silicon-big-bang-20261118\cargo_target\release\v4check.exe")


def _splitmix64(x: int) -> int:
    z = (x + 0x9E3779B97F4A7C15) & W64_MASK
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & W64_MASK
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & W64_MASK
    return (z ^ (z >> 31)) & W64_MASK


def _chain_values_and_imports(slab_idx: int) -> Tuple[List[int], List[M.ImportSigSpec]]:
    """Build chained `KIND_DEF` `ImportSig`s `0..slab_idx` of exact rank `0..slab_idx`."""
    vals: List[int] = []
    imps: List[M.ImportSigSpec] = []
    imp_cids: List[bytes] = []

    seed0 = _splitmix64(0xA210000000000000)
    vals.append(seed0)
    nodes0 = (M.DagNode(M.OP_WORD64), M.DagNode(M.OP_W64_LIT, payload=seed0))
    h0 = M.compute_dag_canon_hashes(nodes0, (), ())
    cid0 = M.compute_def_cid(0, 0, 0, h0[0], h0[1])
    imp_cids.append(cid0)
    imps.append(
        M.ImportSigSpec(
            cid=cid0,
            caps=0,
            axiom_mask=0,
            max_rank=0,
            univ_arity=0,
            kind_flags=M.KIND_DEF,
            nodes=nodes0,
            type_root=0,
            body_root=1,
        )
    )

    for k in range(1, slab_idx + 1):
        mix_k = _splitmix64(0xA210000000000000 + k)
        val_k = (vals[k - 1] ^ mix_k) & W64_MASK
        vals.append(val_k)
        nodes_k = (
            M.DagNode(M.OP_WORD64),
            M.DagNode(M.OP_W64_LIT, payload=mix_k),
            M.DagNode(M.OP_W64_XOR, (M.TermRef.imp(k - 1), M.TermRef.local(1))),
        )
        hk = M.compute_dag_canon_hashes(nodes_k, tuple(imp_cids), ())
        cid_k = M.compute_def_cid(0, 0, 0, hk[0], hk[2])
        imp_cids.append(cid_k)
        imps.append(
            M.ImportSigSpec(
                cid=cid_k,
                caps=0,
                axiom_mask=0,
                max_rank=k,
                univ_arity=0,
                kind_flags=M.KIND_DEF,
                nodes=nodes_k,
                type_root=0,
                body_root=2,
            )
        )
    return (vals, imps)


def _eval_item_chain(chain_val: int, seed_m: int, n_nodes: int) -> int:
    """Exact 64-bit reference evaluation matching the `n_nodes`-node item DAG.
    Uses 246 alternating `(w64_lit(const_k), add_lo/xor)` pairs so each 500-node item carries
    ~3.5 KB of distinct 64-bit constants -> `20` streaming slabs total `~70 MiB > 64 MiB` LRU cache!"""
    assert n_nodes == A2_NODES_PER_ITEM
    v1 = seed_m & W64_MASK
    cur = (chain_val ^ v1) & W64_MASK
    # Nodes 3..496: 247 pairs? 496 - 3 + 1 = 494 = 247 * 2!
    # Pair p in 0..246: node (3 + 2*p) = w64_lit(c_p), node (4 + 2*p) = xor/add_lo(prev, c_p)
    num_pairs = (n_nodes - 6) // 2
    for p in range(num_pairs):
        c_p = _splitmix64((0xC057000000000000 + p) ^ seed_m)
        if p % 3 == 0:
            cur = (cur ^ c_p) & W64_MASK
        else:
            cur = (cur + c_p) & W64_MASK
    return cur


def _build_one_slab_worker(slab_idx: int) -> Tuple[int, str, int, int, int, str]:
    """Build and write one `500,000`-node `.slab` slab cleanly (safe for ProcessPoolExecutor)."""
    SLAB_10M_DIR.mkdir(parents=True, exist_ok=True)
    out_path = SLAB_10M_DIR.joinpath(f"a2_slab_{slab_idx:02d}.slab")
    vals, imps = _chain_values_and_imports(slab_idx)
    chain_val = vals[slab_idx]
    imp_ref = M.TermRef.imp(slab_idx)
    ref_zero = M.TermRef.local(0)
    ref_one = M.TermRef.local(1)
    ref_w64 = M.TermRef.inline_prim(9)  # Word64

    node_zero = M.DagNode(M.OP_W64_LIT, payload=0)
    node_two = M.DagNode(M.OP_W64_XOR, (imp_ref, ref_one))
    num_pairs = (A2_NODES_PER_ITEM - 6) // 2
    # Pre-build operator nodes for each pair (only literal constants vary per item!)
    op_nodes: List[M.DagNode] = []
    for p in range(num_pairs):
        idx_lit = 3 + 2 * p
        r_prev = M.TermRef.local(idx_lit - 1)
        r_lit = M.TermRef.local(idx_lit)
        if p % 3 == 0:
            op_nodes.append(M.DagNode(M.OP_W64_XOR, (r_prev, r_lit)))
        else:
            op_nodes.append(M.DagNode(M.OP_W64_ADD_LO, (r_prev, r_lit, ref_zero)))

    node_idf = M.DagNode(M.OP_IDF, (ref_w64, M.TermRef.local(A2_NODES_PER_ITEM - 4), M.TermRef.local(A2_NODES_PER_ITEM - 3)))
    node_refl = M.DagNode(M.OP_REFL_F, (ref_w64, M.TermRef.local(A2_NODES_PER_ITEM - 3)))

    items: List[M.ItemSpec] = []
    for m in range(A2_ITEMS_PER_SLAB):
        gid = slab_idx * A2_ITEMS_PER_SLAB + m
        seed_m = _splitmix64(0xA25EED0000000000 + gid)
        v1 = seed_m & W64_MASK
        cur = (chain_val ^ v1) & W64_MASK
        node_list: List[M.DagNode] = [node_zero, M.DagNode(M.OP_W64_LIT, payload=seed_m), node_two]
        for p in range(num_pairs):
            c_p = _splitmix64((0xC057000000000000 + p) ^ seed_m)
            node_list.append(M.DagNode(M.OP_W64_LIT, payload=c_p))
            node_list.append(op_nodes[p])
            if p % 3 == 0:
                cur = (cur ^ c_p) & W64_MASK
            else:
                cur = (cur + c_p) & W64_MASK
        node_list.append(M.DagNode(M.OP_W64_LIT, payload=cur))
        node_list.append(node_idf)
        node_list.append(node_refl)
        assert len(node_list) == A2_NODES_PER_ITEM
        items.append(
            M.ItemSpec(
                kind_flags=M.KIND_THM,
                univ_arity=0,
                caps=0,
                axiom_mask=0,
                nodes=tuple(node_list),
                type_root=A2_NODES_PER_ITEM - 2,
                body_root=A2_NODES_PER_ITEM - 1,
            )
        )

    zone_a, merkle = M.encode_zone_a(tuple(items), tuple(imps), ())
    assert len(zone_a) <= M.MAX_ZONE_A_LEN, f"Slab {slab_idx} exceeded 32 MiB Zone A: {len(zone_a)}"
    out_path.write_bytes(zone_a)
    imp_nodes_cnt = sum(len(im.nodes) for im in imps)
    item_nodes_cnt = A2_ITEMS_PER_SLAB * A2_NODES_PER_ITEM
    return (slab_idx, str(out_path), len(zone_a), item_nodes_cnt, imp_nodes_cnt, merkle.hex())


# ---------------------------------------------------------------------------
# Honest Comparable Lean v4.35.0 + `leanexport` + `nanoda_bin` DAG Baseline
# ---------------------------------------------------------------------------

def generate_lean_a2_source(num_chains: int = A2_LEAN_CHAINS) -> str:
    """Generate honest, apples-to-apples, `sorryAx`-free, `native_decide`-free Lean `v4.35.0`
    counterpart proving the EXACT same pre-computed literal `UInt64` ADD/XOR dependency chains
    as `a2_slab_*.slab` (ZERO runtime `splitmix64` / `% 3` / `UInt64.ofNat` inside Lean!)."""
    vals, _ = _chain_values_and_imports(A2_NUM_SLABS - 1)
    num_pairs = (A2_NODES_PER_ITEM - 6) // 2
    lines: List[str] = [
        "-- Track A2 (`A2-10M`): Honest Apples-to-Apples Lean v4.35.0 Literal UInt64 Dependency DAG Baseline",
        "-- Clean-Sheet Master Plan v3.3 (`Bench-v3-Alpha`, Phase 2A). ZERO `sorry`, ZERO `native_decide`.",
        "-- Exact same pre-computed literal UInt64 ADD/XOR chains as `a2_slab_*.slab` (no splitmix64 in Lean).",
        "",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 40000000",
        "",
        "namespace A2DagBaseline",
        "",
        f"def chain0 : UInt64 := {vals[0]}",
    ]
    for k in range(1, A2_NUM_SLABS):
        mix_k = _splitmix64(0xA210000000000000 + k)
        lines.append(f"def chain{k} : UInt64 := chain{k - 1} ^^^ {mix_k}")
    lines.append("")

    thm_entries: List[Tuple[str, str, int]] = []
    for m in range(num_chains):
        s_idx = m % A2_NUM_SLABS
        gid = s_idx * A2_ITEMS_PER_SLAB + (m // A2_NUM_SLABS)
        seed_m = _splitmix64(0xA25EED0000000000 + gid)
        cur = (vals[s_idx] ^ seed_m) & W64_MASK
        dname = f"dag_{m:04d}"
        tname = f"item_{m:04d}"
        lines.append(f"def {dname} : UInt64 :=")
        lines.append(f"  let v := chain{s_idx} ^^^ {seed_m}")
        for p in range(num_pairs):
            cp = _splitmix64((0xC057000000000000 + p) ^ seed_m)
            if p % 3 == 0:
                cur = (cur ^ cp) & W64_MASK
                lines.append(f"  let v := v ^^^ {cp}")
            else:
                cur = (cur + cp) & W64_MASK
                lines.append(f"  let v := v + {cp}")
        lines.append("  v")
        lines.append(f"theorem {tname} : {dname} = {cur} := rfl")
        thm_entries.append((tname, dname, cur))
    lines.append("")
    # Combine into one root conjunction theorem so `#print axioms` & `leanexport` check all chains!
    conj_ty = " ∧ ".join(f"({d} = {v})" for _, d, v in thm_entries)
    conj_pf = ", ".join(t for t, _, _ in thm_entries)
    lines.append(f"theorem a2_dag_all : {conj_ty} := ⟨{conj_pf}⟩")
    lines.append("")
    lines.append("#print axioms a2_dag_all")
    lines.append("")
    lines.append("end A2DagBaseline")
    lines.append("")
    return "\n".join(lines)


def _run_checker_all_slabs_sequential(
    exe: Path,
    slab_paths: Sequence[Path],
    threads: int,
) -> Dict[str, Any]:
    """Run one cold trial across ALL 20 streaming slabs sequentially (`T=1`), summing exact ns & max RAM."""
    total_ns = 0
    max_job = 0
    max_ws = 0
    total_items = 0
    total_vm_steps = 0
    per_slab_ns: List[int] = []
    for sp in slab_paths:
        nonce = os.urandom(16).hex()
        r = W.run_metered_process(
            [str(exe), "verify", str(sp), "--nonce", nonce],
            verify_files=[exe, sp],
            os_cache_mode="file_flag_no_buffering",
            threads=threads,
        )
        assert r.exit_code == 0, f"{exe.name} failed on {sp.name}: {r.stdout} {r.stderr}"
        parsed = W.parse_ok_line(r.stdout)
        assert parsed is not None, f"Bad OK line on {sp.name}: {r.stdout!r}"
        total_ns += r.duration_ns
        per_slab_ns.append(r.duration_ns)
        if r.peak_job_memory_bytes > max_job:
            max_job = r.peak_job_memory_bytes
        if r.peak_working_set_bytes > max_ws:
            max_ws = r.peak_working_set_bytes
        total_items += parsed[1]
        total_vm_steps += parsed[2]
    assert max_job < A2_RAM_CAP_BYTES, f"{exe.name} peak_job {max_job} >= 200MB!"
    assert max_ws < A2_RAM_CAP_BYTES, f"{exe.name} peak_ws {max_ws} >= 200MB!"
    return {
        "duration_ns": total_ns,
        "peak_job_memory_bytes": max_job,
        "peak_working_set_bytes": max_ws,
        "items_verified": total_items,
        "vm_steps": total_vm_steps,
        "per_slab_ns": per_slab_ns,
    }


def _run_checker_all_slabs_parallel_t8(
    exe: Path,
    slab_paths: Sequence[Path],
) -> Dict[str, Any]:
    """Run one cold `T=8` trial verifying all 20 streaming slabs across 8 physical cores in parallel."""
    # Pre-verify SHA-256 of exe + all 20 slabs BEFORE wall timer starts!
    W.verify_paths_against_manifest([exe] + list(slab_paths))
    core_masks = [1 << (2 * i) for i in range(8)]  # 8 distinct physical cores on Ryzen 7 3700X

    def _one_slab(idx_sp: Tuple[int, Path]) -> Tuple[int, W.MeteredRun]:
        idx, sp = idx_sp
        nonce = os.urandom(16).hex()
        r = W.run_metered_process(
            [str(exe), "verify", str(sp), "--nonce", nonce],
            verify_files=[],  # already verified upfront against MANIFEST.sha256
            os_cache_mode="file_flag_no_buffering",
            affinity_mask=core_masks[idx % 8],
        )
        assert r.exit_code == 0, f"{exe.name} T8 failed on {sp.name}: {r.stdout} {r.stderr}"
        assert W.parse_ok_line(r.stdout) is not None
        return (idx, r)

    t0 = time.perf_counter_ns()
    runs_out: List[W.MeteredRun] = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
        futs = [pool.submit(_one_slab, (i, sp)) for i, sp in enumerate(slab_paths)]
        for fut in futs:
            _, r = fut.result()
            runs_out.append(r)
    wall_ns = time.perf_counter_ns() - t0
    max_job = max(r.peak_job_memory_bytes for r in runs_out)
    max_ws = max(r.peak_working_set_bytes for r in runs_out)
    # Conservative upper bound on simultaneous 8-worker RAM = sum of top-8 peak processes!
    top8_job = sum(sorted((r.peak_job_memory_bytes for r in runs_out), reverse=True)[:8])
    top8_ws = sum(sorted((r.peak_working_set_bytes for r in runs_out), reverse=True)[:8])
    assert max_job < A2_RAM_CAP_BYTES and max_ws < A2_RAM_CAP_BYTES
    assert top8_job < A2_RAM_CAP_BYTES, f"{exe.name} T8 top8_job {top8_job} >= 200MB!"
    assert top8_ws < A2_RAM_CAP_BYTES, f"{exe.name} T8 top8_ws {top8_ws} >= 200MB!"
    return {
        "duration_ns": wall_ns,
        "peak_job_memory_bytes": top8_job,
        "peak_working_set_bytes": top8_ws,
        "max_single_slab_job_bytes": max_job,
        "max_single_slab_ws_bytes": max_ws,
        "items_verified": A2_NUM_SLABS * A2_ITEMS_PER_SLAB,
        "vm_steps": 0,
    }


def _summarize_custom_trials(trials: Sequence[Dict[str, Any]], os_cache_mode: str, threads: int) -> Dict[str, Any]:
    durs = sorted(int(t["duration_ns"]) for t in trials)
    jobs = [int(t["peak_job_memory_bytes"]) for t in trials]
    wss = [int(t["peak_working_set_bytes"]) for t in trials]
    jobs_s = sorted(jobs)
    wss_s = sorted(wss)
    n = len(durs)
    p25 = durs[n // 4]
    med = durs[n // 2] if (n & 1) == 1 else (durs[(n // 2) - 1] + durs[n // 2]) // 2
    p75 = durs[(3 * n) // 4]
    job_med = jobs_s[n // 2] if (n & 1) == 1 else (jobs_s[(n // 2) - 1] + jobs_s[n // 2]) // 2
    ws_med = wss_s[n // 2] if (n & 1) == 1 else (wss_s[(n // 2) - 1] + wss_s[n // 2]) // 2
    return {
        "threads": threads,
        "os_cache_mode": os_cache_mode,
        "all_exit_zero": True,
        "under_200mb_cap": jobs_s[-1] < A2_RAM_CAP_BYTES and wss_s[-1] < A2_RAM_CAP_BYTES,
        "timing": {
            "runs": n,
            "per_run_ns": [int(t["duration_ns"]) for t in trials],
            "min_ns": durs[0],
            "p25_ns": p25,
            "median_ns": med,
            "p75_ns": p75,
            "max_ns": durs[-1],
            "iqr_ns": p75 - p25,
        },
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


def materialize_a2_corpus() -> Dict[str, Any]:
    """Materialize all 20 streaming `.slab` slabs (`10,000,000` nodes), verify opposite-CCX
    `C99 == Rust` `R_N` parity & `< 200 MB` RAM on every slab, and build Lean + `leanexport` + `nanoda_bin`."""
    SLAB_10M_DIR.mkdir(parents=True, exist_ok=True)
    LEAN_A2_DIR.mkdir(parents=True, exist_ok=True)

    slab_paths = [SLAB_10M_DIR.joinpath(f"a2_slab_{i:02d}.slab") for i in range(A2_NUM_SLABS)]
    need_build: List[int] = []
    for i, p in enumerate(slab_paths):
        if not p.is_file() or p.stat().st_size < 64:
            need_build.append(i)
            continue
        with p.open("rb") as f:
            hdr = f.read(64)
        if int.from_bytes(hdr[28:32], "little") != A2_ITEMS_PER_SLAB:
            need_build.append(i)
    build_meta: Dict[int, Tuple[int, int, int, str]] = {}
    if need_build:
        with concurrent.futures.ProcessPoolExecutor(max_workers=8) as pool:
            for s_idx, _sp, sz, mn, in_, mhex in pool.map(_build_one_slab_worker, need_build):
                build_meta[s_idx] = (sz, mn, in_, mhex)

    # Pin all 40 `.slab` SHA-256s in MANIFEST.sha256
    W.append_manifest_entries([(f"a2_10m_slab_{i:02d}", slab_paths[i]) for i in range(A2_NUM_SLABS)])

    # Opposite-CCX C99 == Rust bit-exact R_N parity check across ALL 20 slabs!
    ccx0, ccx1 = W.discover_l3_ccx_masks()
    total_slab_bytes = 0
    max_c99_job = 0
    max_c99_ws = 0
    max_rust_job = 0
    max_rust_ws = 0
    total_items = 0
    slab_records: List[Dict[str, Any]] = []
    for i, sp in enumerate(slab_paths):
        sz = sp.stat().st_size
        assert sz <= M.MAX_ZONE_A_LEN
        total_slab_bytes += sz
        nonce = os.urandom(16).hex()
        ra, rb, _ = W.run_metered_pair_parallel(
            [str(W.C99_BIN), "verify", str(sp), "--nonce", nonce],
            [W.C99_BIN, sp],
            ccx0,
            [str(W.RUST_BIN), "verify", str(sp), "--nonce", nonce],
            [W.RUST_BIN, sp],
            ccx1,
            os_cache_mode="file_flag_no_buffering",
        )
        assert ra.exit_code == 0, f"A2 slab {i} C99 failed: {ra.stdout} {ra.stderr}"
        assert rb.exit_code == 0, f"A2 slab {i} Rust failed: {rb.stdout} {rb.stderr}"
        pa = W.parse_ok_line(ra.stdout)
        pb = W.parse_ok_line(rb.stdout)
        assert pa is not None and pb is not None and pa == pb, f"A2 slab {i} parity mismatch: {ra.stdout!r} vs {rb.stdout!r}"
        assert ra.peak_job_memory_bytes < A2_RAM_CAP_BYTES and ra.peak_working_set_bytes < A2_RAM_CAP_BYTES
        assert rb.peak_job_memory_bytes < A2_RAM_CAP_BYTES and rb.peak_working_set_bytes < A2_RAM_CAP_BYTES
        max_c99_job = max(max_c99_job, ra.peak_job_memory_bytes)
        max_c99_ws = max(max_c99_ws, ra.peak_working_set_bytes)
        max_rust_job = max(max_rust_job, rb.peak_job_memory_bytes)
        max_rust_ws = max(max_rust_ws, rb.peak_working_set_bytes)
        total_items += pa[1]
        slab_records.append(
            {
                "slab_idx": i,
                "path": str(sp),
                "sha256": W.sha256_file(sp),
                "byte_len": sz,
                "units": pa[1],
                "item_nodes": A2_ITEMS_PER_SLAB * A2_NODES_PER_ITEM,
                "r_n": pa[0],
                "parity_ok": True,
                "c99_duration_ns": ra.duration_ns,
                "rust_duration_ns": rb.duration_ns,
                "c99_peak_job_bytes": ra.peak_job_memory_bytes,
                "rust_peak_job_bytes": rb.peak_job_memory_bytes,
                "c99_peak_ws_bytes": ra.peak_working_set_bytes,
                "rust_peak_ws_bytes": rb.peak_working_set_bytes,
            }
        )

    assert total_items == A2_NUM_SLABS * A2_ITEMS_PER_SLAB

    # Build & verify honest Lean v4.35.0 baseline + `.olean` + `leanexport` + `nanoda_bin`
    lean_path = LEAN_A2_DIR.joinpath("A2DagBaseline.lean")
    olean_path = LEAN_A2_DIR.joinpath("A2DagBaseline.olean")
    export_path = LEAN_A2_DIR.joinpath("A2DagBaseline.export")
    lean_path.write_text(generate_lean_a2_source(A2_LEAN_CHAINS), encoding="utf-8")

    r_lean = subprocess.run(
        [str(W.LEAN_EXE), "-R", str(LEAN_A2_DIR), "-o", str(olean_path), str(lean_path)],
        capture_output=True,
        text=True,
        check=False,
    )
    assert r_lean.returncode == 0, f"Lean A2 failed: {r_lean.stdout} {r_lean.stderr}"
    axioms_chk = W.verify_lean_no_sorry(r_lean.stdout, r_lean.stderr, ["A2DagBaseline.a2_dag_all"])
    assert axioms_chk["clean"], f"Lean A2 axioms not clean: {axioms_chk}"

    # Export to Lean4export 3.1.0 via `leanexport.exe` with LEAN_PATH pointing at LEAN_A2_DIR
    env_exp = dict(os.environ)
    lean_lib_dir = str(W.LEAN_EXE.parent.parent.joinpath("lib", "lean"))
    env_exp["LEAN_PATH"] = f"{LEAN_A2_DIR};{lean_lib_dir}"
    r_exp = subprocess.run(
        [str(LEANEXPORT_EXE), "A2DagBaseline", "--", "A2DagBaseline.a2_dag_all"],
        capture_output=True,
        text=True,
        env=env_exp,
        check=False,
    )
    export_ok = r_exp.returncode == 0 and len(r_exp.stdout) > 100
    nanoda_ok = False
    nanoda_note = ""
    nanoda_cfg_path = LEAN_A2_DIR.joinpath("nanoda_a2_cfg.json")
    if export_ok:
        export_path.write_text(r_exp.stdout, encoding="utf-8")
        nanoda_cfg = {
            "export_file_path": str(export_path),
            "use_stdin": False,
            "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
            "unpermitted_axiom_hard_error": False,
            "nat_extension": True,
            "string_extension": True,
            "print_success_message": True,
        }
        nanoda_cfg_path.write_text(json.dumps(nanoda_cfg, indent=2) + "\n", encoding="utf-8")
        r_nan = subprocess.run(
            [str(NANODA_BIN_EXE), str(nanoda_cfg_path)],
            capture_output=True,
            text=True,
            check=False,
        )
        nanoda_ok = r_nan.returncode == 0
        nanoda_note = (r_nan.stdout + " " + r_nan.stderr).strip()[:200]
    else:
        nanoda_note = f"leanexport rc={r_exp.returncode}: {(r_exp.stderr or r_exp.stdout).strip()[:200]}"

    pin_list = [
        ("a2_lean_v4350_src", lean_path),
        ("a2_lean_v4350_olean", olean_path),
    ]
    if export_ok and export_path.is_file():
        pin_list.append(("a2_lean_v4350_export", export_path))
        pin_list.append(("a2_nanoda_cfg_json", nanoda_cfg_path))
    W.append_manifest_entries(pin_list)

    return {
        "num_slabs": A2_NUM_SLABS,
        "items_per_slab": A2_ITEMS_PER_SLAB,
        "nodes_per_item": A2_NODES_PER_ITEM,
        "total_item_nodes": A2_TOTAL_ITEM_NODES,
        "total_import_nodes": sum(2 + 3 * s for s in range(A2_NUM_SLABS)),
        "total_verified_dag_nodes": A2_TOTAL_ITEM_NODES + sum(2 + 3 * s for s in range(A2_NUM_SLABS)),
        "total_slab_bytes": total_slab_bytes,
        "exceeds_64mb_lru_cache": total_slab_bytes > 67_108_864,
        "all_slabs_parity_ok": True,
        "max_c99_peak_job_bytes": max_c99_job,
        "max_c99_peak_ws_bytes": max_c99_ws,
        "max_rust_peak_job_bytes": max_rust_job,
        "max_rust_peak_ws_bytes": max_rust_ws,
        "both_under_200mb_cap": (
            max_c99_job < A2_RAM_CAP_BYTES
            and max_c99_ws < A2_RAM_CAP_BYTES
            and max_rust_job < A2_RAM_CAP_BYTES
            and max_rust_ws < A2_RAM_CAP_BYTES
        ),
        "slabs": slab_records,
        "lean_path": str(lean_path),
        "olean_path": str(olean_path),
        "export_path": str(export_path) if export_ok else "",
        "nanoda_cfg_path": str(nanoda_cfg_path) if export_ok else "",
        "lean_chains": A2_LEAN_CHAINS,
        "lean_total_nodes": A2_LEAN_TOTAL_NODES,
        "lean_axioms": axioms_chk,
        "leanexport_ok": export_ok,
        "nanoda_ok": nanoda_ok,
        "nanoda_note": nanoda_note,
        "v4check_format_comparable": False,
        "v4check_note": "Pinned legacy v4check.exe (silicon-big-bang-20261118) uses pre-v3.3 wire format; not comparable to SLIR v3.3 or Lean4export 3.1.0.",
    }


def run_a2_benchmark(runs: int = 5) -> Dict[str, Any]:
    """Run `>= runs` cold benchmark trials for Track A2 (`10,000,000` nodes) at `T = 1` and `T = 8`."""
    mat = materialize_a2_corpus()
    slab_paths = [Path(rec["path"]) for rec in mat["slabs"]]
    lean_path = Path(mat["lean_path"])
    export_path = Path(mat["export_path"]) if mat["export_path"] else None
    nanoda_cfg_path = Path(mat["nanoda_cfg_path"]) if mat.get("nanoda_cfg_path") else None

    results: Dict[str, Any] = {"corpus": mat, "threads": {}}
    for threads in (1, 8):
        c99_trials: List[Dict[str, Any]] = []
        rust_trials: List[Dict[str, Any]] = []
        lean_runs: List[W.MeteredRun] = []
        nanoda_runs: List[W.MeteredRun] = []

        for _ in range(runs):
            if threads == 1:
                c99_trials.append(_run_checker_all_slabs_sequential(W.C99_BIN, slab_paths, threads=1))
                rust_trials.append(_run_checker_all_slabs_sequential(W.RUST_BIN, slab_paths, threads=1))
            else:
                c99_trials.append(_run_checker_all_slabs_parallel_t8(W.C99_BIN, slab_paths))
                rust_trials.append(_run_checker_all_slabs_parallel_t8(W.RUST_BIN, slab_paths))

            rl = W.run_metered_process(
                [str(W.LEAN_EXE), "-j", str(threads), str(lean_path)],
                verify_files=[W.LEAN_EXE, lean_path],
                os_cache_mode="cold_process_os_cached",
                threads=threads,
            )
            assert rl.exit_code == 0 and W.verify_lean_no_sorry(rl.stdout, rl.stderr, ["A2DagBaseline.a2_dag_all"])["clean"]
            lean_runs.append(rl)

            if mat["nanoda_ok"] and export_path is not None and nanoda_cfg_path is not None and nanoda_cfg_path.is_file():
                rn = W.run_metered_process(
                    [str(NANODA_BIN_EXE), str(nanoda_cfg_path)],
                    verify_files=[NANODA_BIN_EXE, export_path, nanoda_cfg_path],
                    os_cache_mode="cold_process_os_cached",
                    threads=threads,
                )
                assert rn.exit_code == 0, f"nanoda_bin failed: {rn.stdout} {rn.stderr}"
                nanoda_runs.append(rn)

        c99_sum = _summarize_custom_trials(c99_trials, "file_flag_no_buffering", threads)
        rust_sum = _summarize_custom_trials(rust_trials, "file_flag_no_buffering", threads)
        lean_sum = W.summarize_metered_runs(lean_runs)
        # Exact per-node normalized integer comparisons:
        #   lean_ns_per_1k_nodes = (lean_median_ns * 1000) // A2_LEAN_TOTAL_NODES
        #   siv3_ns_per_1k_nodes = (siv3_median_ns * 1000) // A2_TOTAL_ITEM_NODES
        #   per_node_speedup_x100 = (lean_median_ns * A2_TOTAL_ITEM_NODES * 100) // (siv3_median_ns * A2_LEAN_TOTAL_NODES)
        c99_cmp = W.compute_exact_comparison(lean_sum, c99_sum)
        rust_cmp = W.compute_exact_comparison(lean_sum, rust_sum)
        lean_med = lean_sum["timing"]["median_ns"]
        c99_med = c99_sum["timing"]["median_ns"]
        rust_med = rust_sum["timing"]["median_ns"]
        c99_cmp["per_node_speedup_x100"] = (
            (lean_med * A2_TOTAL_ITEM_NODES * 100) // max(1, c99_med * A2_LEAN_TOTAL_NODES)
        )
        rust_cmp["per_node_speedup_x100"] = (
            (lean_med * A2_TOTAL_ITEM_NODES * 100) // max(1, rust_med * A2_LEAN_TOTAL_NODES)
        )
        c99_cmp["nodes_per_sec"] = (A2_TOTAL_ITEM_NODES * 1_000_000_000) // max(1, c99_med)
        rust_cmp["nodes_per_sec"] = (A2_TOTAL_ITEM_NODES * 1_000_000_000) // max(1, rust_med)

        entry: Dict[str, Any] = {
            "c99": c99_sum,
            "rust": rust_sum,
            "lean": lean_sum,
            "comparison_c99_vs_lean": c99_cmp,
            "comparison_rust_vs_lean": rust_cmp,
        }
        if nanoda_runs:
            nan_sum = W.summarize_metered_runs(nanoda_runs)
            nan_med = nan_sum["timing"]["median_ns"]
            entry["nanoda_bin"] = nan_sum
            entry["nanoda_per_node_speedup_vs_c99_x100"] = (
                (nan_med * A2_TOTAL_ITEM_NODES * 100) // max(1, c99_med * A2_LEAN_TOTAL_NODES)
            )
            entry["nanoda_per_node_speedup_vs_rust_x100"] = (
                (nan_med * A2_TOTAL_ITEM_NODES * 100) // max(1, rust_med * A2_LEAN_TOTAL_NODES)
            )
        results["threads"][f"T{threads}"] = entry
    return results


if __name__ == "__main__":
    mat = materialize_a2_corpus()
    print("A2-10M MATERIALIZED & VERIFIED:")
    print(
        f"  slabs={mat['num_slabs']} total_item_nodes={mat['total_item_nodes']} "
        f"total_slab_mb={mat['total_slab_bytes']//1048576} exceeds_64mb_lru={mat['exceeds_64mb_lru_cache']} "
        f"parity_ok={mat['all_slabs_parity_ok']} under_200mb={mat['both_under_200mb_cap']}"
    )
    print(
        f"  c99_peak_job_mb={mat['max_c99_peak_job_bytes']//1048576} c99_peak_ws_mb={mat['max_c99_peak_ws_bytes']//1048576} "
        f"rust_peak_job_mb={mat['max_rust_peak_job_bytes']//1048576} rust_peak_ws_mb={mat['max_rust_peak_ws_bytes']//1048576}"
    )
    print(
        f"  lean_nodes={mat['lean_total_nodes']} lean_axioms={mat['lean_axioms']} "
        f"leanexport_ok={mat['leanexport_ok']} nanoda_ok={mat['nanoda_ok']} note={mat['nanoda_note']}"
    )
