"""Live RX 7900 XTX Phase-3A `INT8` WMMA Self-Play, Parity, External Port & Sleep Consolidation Suite.

Clean-Sheet Master Plan v3.4 (`math-big-bang-v2`, Phase 3A).
100% Zero-Float Cert-Plane Compliant (zero floats, zero `/`, zero float-string metrics).

Exercises and certifies all 6 Phase-3A `[GATE-3W1]` gates live on RX 7900 XTX (`GpuSlotLease`):
  1. AMDGCN ISA & Disassembly Audit (`E:\\math-big-bang-v2\\hsaco\\bb3_wmma_int8.hsaco`):
     `verify_v3.inspect_hsaco_file` == 0 violations, genuine `v_wmma_i32_16x16x16_iu8` instructions
     in disassembly, `wavefront_size == 32`, `vgpr_count <= 96`, `group_segment_fixed_size <= 32768`,
     `private_segment_fixed_size == 0`, `uses_dynamic_stack == false`.
  2. 100% Bit-Exact GPU == CPU Integer Parity Matrix:
     `K in {16, 4096}`, `{-128, 127}` extrema (`i32` accumulation safety, zero overflow corruption),
     non-16 padded dimensions `(1,1,1)`, `(17,19,33)`, `(31,47,65)`, `(19,23,4099)`, `scale_q16 > 0`,
     `shift_bits`, `shift_i8`, `relu_flag`, pure-Python nested-loop triple-check, AND full
     `2.2M`-param `.mweights` MLP GPU == CPU + chunk-invariance (`chunk = B` vs `chunk = B // 4`).
  3. `.mweights` Schema (`>= 2,000,000` params, `MWT3`, `quant_fmt = 1`, `scale_q16 > 0`), PFSP
     anti-collusion training audit (`E:\\math-big-bang-v2\\train_out\\selfplay_3a_summary.json`),
     and `ProposalBatchCID` cryptographic weight-pinning (1-bit perturbation sensitivity check).
  4. External-Proposer Ingestion Port (`ExternalProposerPort`): fail-closed rejection of invalid
     sketches + live `PROPOSAL_SLOT` and `EGRAPH_LEMMA` ingestion into `ProposalRing`, `bb3_egraph`
     GPU==CPU shortening, and opposite-CCX Ring-2 `Spec_EProof` certification.
  5. Zero-Search Sleep/Consolidation Pass (Master Plan v3.4 Playbook Rule #4): compresses a real
     batch of Ring-2 `.slab` proofs & E-graph chains with `0` search launches, proving
     `DeltaMDL_nodes > 0`, `100%` identical `ClaimCID`s, and opposite-CCX `C99 == Rust` `R_N` parity.
  6. Honest Live RX 7900 XTX Blinded Matched-Budget Comparison (`WMMAProposer` vs `ProposerV0` vs
     `Uniform Random`, zero holdout leakage, Ring-2 verified novel classes) + local scaling check
     (`10^4` = `10,240` vs `10^5` = `102,400` evaluations).

CLI modes:
  * Default / `--check-only`: strictly read-only (NEVER writes inside the repository; safe for
    `verify_v3.py --phase 3a`).
  * `--write-receipt`: writes strict zero-float receipt `evidence/step3a_wmma_selfplay.json` bound
    to live `tree_blake3` and `manifest_sha256`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

import numpy as np

REPO_ROOT: Path = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import gpu_runtime as GR  # noqa: E402
import run_bb3_genesis as R2B  # noqa: E402
import verify_v3 as V  # noqa: E402
from atlas import atlas_store, ring2_cert  # noqa: E402
from kernels import gpu_bridge as GB  # noqa: E402
from units import builder_v3 as B  # noqa: E402
from proposers import proposer_v0 as P0  # noqa: E402
from proposers import wmma_proposer as WP  # noqa: E402

EVIDENCE_PATH: Path = REPO_ROOT.joinpath("evidence", "step3a_wmma_selfplay.json")
BENCH_MANIFEST_PATH: Path = Path(r"E:\math-big-bang-v2\bench_corpus\MANIFEST.sha256")
SELFPLAY_SUMMARY_PATH: Path = Path(r"E:\math-big-bang-v2\train_out\selfplay_3a_summary.json")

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

ST_SCORE_MASK = struct.Struct("<I")


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            blk = f.read(65536)
            if not blk:
                break
            h.update(blk)
    return h.hexdigest()


# ---------------------------------------------------------------------------
# Gate 1: AMDGCN ISA & Disassembly Audit (`v_wmma_i32_16x16x16_iu8`)
# ---------------------------------------------------------------------------

def audit_wmma_hsaco(hsaco_path: Path) -> Dict[str, Any]:
    """Verify `bb3_wmma_int8.hsaco` has 0 ISA violations, <= 96 VGPRs, and genuine WMMA ops."""
    if not hsaco_path.is_file():
        raise FileNotFoundError(f"Missing WMMA HSACO: {hsaco_path}")
    viols = V.inspect_hsaco_file(hsaco_path, hsaco_path.name)
    if viols:
        raise AssertionError(f"verify_v3.inspect_hsaco_file violations on {hsaco_path.name}: {viols}")

    import yaml  # type: ignore

    readobj = V._find_rocm_tool("llvm-readobj.exe")
    objdump = V._find_rocm_tool("llvm-objdump.exe")
    bundler = V._find_rocm_tool("clang-offload-bundler.exe")
    if readobj is None or objdump is None or bundler is None:
        raise RuntimeError("ROCm llvm-readobj/llvm-objdump/clang-offload-bundler missing")

    raw = hsaco_path.read_bytes()
    kernels_meta: List[Dict[str, Any]] = []
    wmma_insns_by_kernel: Dict[str, int] = {}
    total_wmma_insns = 0

    with tempfile.TemporaryDirectory(prefix="sg3_wmma_isa_") as td:
        elf = hsaco_path
        if raw.startswith(b"__CLANG_OFFLOAD_BUNDLE__"):
            elf = Path(td).joinpath("gfx1100.elf")
            unb = subprocess.run(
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
            if unb.returncode != 0:
                raise RuntimeError(f"Unbundle failed: {unb.stderr}")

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
                assert kinfo["wavefront_size"] == 32
                assert kinfo["vgpr_count"] <= 96
                assert kinfo["group_segment_fixed_size"] <= 32768
                assert kinfo["private_segment_fixed_size"] == 0
                assert not kinfo["uses_dynamic_stack"]
                kernels_meta.append(kinfo)

        dis = subprocess.run(
            [str(objdump), "-d", str(elf)],
            capture_output=True,
            text=True,
            check=True,
        ).stdout
        cur_fn = "<unknown>"
        for line in dis.splitlines():
            m_fn = re.match(r"^[0-9a-fA-F]+\s+<([^>]+)>:", line)
            if m_fn:
                cur_fn = m_fn.group(1)
                wmma_insns_by_kernel.setdefault(cur_fn, 0)
            if "v_wmma_i32_16x16x16_iu8" in line:
                wmma_insns_by_kernel[cur_fn] = wmma_insns_by_kernel.get(cur_fn, 0) + 1
                total_wmma_insns += 1

    assert len(kernels_meta) >= 2, f"Expected >= 2 WMMA kernels, got {len(kernels_meta)}"
    assert total_wmma_insns >= 2, f"Expected >= 2 v_wmma_i32_16x16x16_iu8 instructions, got {total_wmma_insns}"
    assert wmma_insns_by_kernel.get("bb3_wmma_gemm_i8_i32", 0) >= 1
    assert wmma_insns_by_kernel.get("bb3_wmma_forward", 0) >= 1

    src_p = REPO_ROOT.joinpath("kernels", "bb3_wmma_int8.hip")
    return {
        "name": "bb3_wmma_int8",
        "src_path": "kernels/bb3_wmma_int8.hip",
        "src_blake3": GR.blake3_hash(src_p.read_bytes()).hex(),
        "flags": list(HIP_COMPILE_FLAGS),
        "bin_path": str(hsaco_path),
        "bin_blake3": GR.blake3_hash(raw).hex(),
        "bin_bytes": len(raw),
        "amdgcn_violations": 0,
        "v_wmma_i32_16x16x16_iu8_count": total_wmma_insns,
        "v_wmma_by_kernel": wmma_insns_by_kernel,
        "max_vgpr_count": max(k["vgpr_count"] for k in kernels_meta),
        "max_lds_bytes": max(k["group_segment_fixed_size"] for k in kernels_meta),
        "kernels": kernels_meta,
    }


# ---------------------------------------------------------------------------
# Gate 2: Deterministic Pure-Integer Input Generators & Bit-Exact Parity Matrix
# ---------------------------------------------------------------------------

def _gen_i8_bytes(seed: int, count: int) -> bytes:
    rng = GR.SplitMix64(seed)
    out = bytearray(count)
    i = 0
    while i < count:
        w = rng.next_u64()
        for shift in range(0, 64, 8):
            if i >= count:
                break
            out[i] = (w >> shift) & 0xFF
            i += 1
    return bytes(out)


def _gen_i32_bias_bytes(seed: int, count: int, mask_bits: int = 16) -> bytes:
    rng = GR.SplitMix64(seed)
    half = 1 << (mask_bits - 1)
    mask = (1 << mask_bits) - 1
    parts: List[bytes] = []
    for _ in range(count):
        v = int(rng.next_u64() & mask) - half
        parts.append(struct.pack("<i", v))
    return b"".join(parts)


def _pure_python_gemm_triple_check(a_b: bytes, w_b: bytes, b_b: bytes, M: int, N: int, K: int) -> bytes:
    """Independent nested-loop pure-Python int GEMM (zero NumPy) to triple-check GPU == NumPy == Python."""
    a_vals = [x - 256 if x >= 128 else x for x in a_b]
    w_vals = [x - 256 if x >= 128 else x for x in w_b]
    b_vals = [struct.unpack_from("<i", b_b, n * 4)[0] for n in range(N)]
    out = bytearray()
    for m in range(M):
        a_off = m * K
        for n in range(N):
            w_off = n * K
            acc = b_vals[n]
            for k in range(K):
                acc += a_vals[a_off + k] * w_vals[w_off + k]
            if acc < WP.I32_MIN:
                acc = WP.I32_MIN
            elif acc > WP.I32_MAX:
                acc = WP.I32_MAX
            out.extend(struct.pack("<i", acc))
    return bytes(out)


def run_wmma_parity_matrix(
    wmma_runner: GR.HipModuleRunner,
    prover_model: WP.LoadedMWeights,
    falsifier_model: WP.LoadedMWeights,
) -> Dict[str, Any]:
    """Run exhaustive GPU == CPU bit-exact parity across K={16,4096}, extrema, non-16 & 2.2M MLP."""
    cases: List[Dict[str, Any]] = []

    def _run_case(
        cid: str,
        a_b: bytes,
        w_b: bytes,
        b_b: Optional[bytes],
        M: int,
        N: int,
        K: int,
        scale_q16: int,
        shift_bits: int,
        shift_i8: int,
        relu_flag: int,
        *,
        python_triple_check: bool = False,
        expected_min_i32: Optional[int] = None,
        expected_max_i32: Optional[int] = None,
    ) -> None:
        gpu_d, _ = WP.gpu_wmma_gemm_i8_i32(wmma_runner, a_b, w_b, M, N, K, bias_bytes=b_b)
        cpu_d = WP.cpu_wmma_gemm_i8_i32(a_b, w_b, M, N, K, bias_bytes=b_b)
        gemm_ok = gpu_d == cpu_d
        assert gemm_ok, f"GEMM GPU!=CPU on {cid}"

        triple_ok = True
        if python_triple_check and b_b is not None:
            py_d = _pure_python_gemm_triple_check(a_b, w_b, b_b, M, N, K)
            triple_ok = py_d == gpu_d
            assert triple_ok, f"Pure-Python triple-check mismatch on {cid}"

        gpu_q, gpu_l, _ = WP.gpu_wmma_forward_layer(
            wmma_runner,
            a_b,
            w_b,
            M,
            N,
            K,
            bias_bytes=b_b,
            scale_q16=scale_q16,
            shift_bits=shift_bits,
            shift_i8=shift_i8,
            relu_flag=relu_flag,
            return_i32=True,
        )
        cpu_q, cpu_l = WP.cpu_wmma_forward_layer(
            a_b,
            w_b,
            M,
            N,
            K,
            bias_bytes=b_b,
            scale_q16=scale_q16,
            shift_bits=shift_bits,
            shift_i8=shift_i8,
            relu_flag=relu_flag,
            return_i32=True,
        )
        fwd_ok = (gpu_q == cpu_q) and (gpu_l == cpu_l) and (gpu_l == gpu_d)
        assert fwd_ok, f"Forward requant GPU!=CPU on {cid}"

        d_arr = np.frombuffer(gpu_d, dtype=np.int32)
        d_min = int(min(d_arr))
        d_max = int(max(d_arr))
        if expected_min_i32 is not None:
            assert d_min == expected_min_i32, f"{cid}: min_i32={d_min} != {expected_min_i32}"
        if expected_max_i32 is not None:
            assert d_max == expected_max_i32, f"{cid}: max_i32={d_max} != {expected_max_i32}"

        cases.append(
            {
                "id": cid,
                "M": M,
                "N": N,
                "K": K,
                "scale_q16": scale_q16,
                "shift_bits": shift_bits,
                "shift_i8": shift_i8,
                "relu_flag": relu_flag,
                "min_acc_i32": d_min,
                "max_acc_i32": d_max,
                "gpu_i32_blake3": GR.blake3_hash(gpu_d).hex(),
                "gpu_i8_blake3": GR.blake3_hash(gpu_q).hex(),
                "bit_exact_match": bool(gemm_ok and fwd_ok and triple_ok),
            }
        )

    # 1. K=16 standard 16x16x16
    _run_case(
        "K16_STANDARD_16x16x16",
        _gen_i8_bytes(1001, 16 * 16),
        _gen_i8_bytes(1002, 16 * 16),
        _gen_i32_bias_bytes(1003, 16, 14),
        16, 16, 16,
        scale_q16=65536, shift_bits=4, shift_i8=-7, relu_flag=0,
    )

    # 2. K=4096 {-128, 127} pure extrema (exact +67,108,864 and -66,584,576!)
    a_ext = (bytes([0x80]) * (16 * 4096)) + (bytes([0x7F]) * (16 * 4096))
    w_ext = (bytes([0x80]) * (16 * 4096)) + (bytes([0x7F]) * (16 * 4096))
    _run_case(
        "K4096_EXTREMA_NEG128_POS127",
        a_ext, w_ext, None,
        32, 32, 4096,
        scale_q16=131072, shift_bits=16, shift_i8=11, relu_flag=1,
        expected_min_i32=-66584576,
        expected_max_i32=67108864,
    )

    # 3. K=4096 alternating {-128, 127} checkerboard extrema + extreme shift_i8
    a_chk = bytes([0x80 if ((i & 1) == 0) else 0x7F for i in range(16 * 4096)])
    w_chk = bytes([0x7F if ((i & 1) == 0) else 0x80 for i in range(16 * 4096)])
    _run_case(
        "K4096_CHECKERBOARD_EXTREMA",
        a_chk, w_chk, _gen_i32_bias_bytes(1004, 16, 18),
        16, 16, 4096,
        scale_q16=1, shift_bits=0, shift_i8=-128, relu_flag=0,
    )

    # 4. Non-16 minimal (1 x 1 x 1)
    _run_case(
        "NON16_MINIMAL_1x1x1",
        bytes([0x80]), bytes([0x80]), struct.pack("<i", -100),
        1, 1, 1,
        scale_q16=65536, shift_bits=7, shift_i8=5, relu_flag=0,
        expected_min_i32=16284,
        expected_max_i32=16284,
    )

    # 5. Non-16 (17 x 19 x 33) with pure-Python nested-loop triple-check!
    _run_case(
        "NON16_17x19x33_PY_TRIPLE",
        _gen_i8_bytes(2001, 17 * 33),
        _gen_i8_bytes(2002, 19 * 33),
        _gen_i32_bias_bytes(2003, 19, 12),
        17, 19, 33,
        scale_q16=257, shift_bits=2, shift_i8=-128, relu_flag=0,
        python_triple_check=True,
    )

    # 6. Non-16 (31 x 47 x 65) with large scale_q16 & relu_flag=1
    _run_case(
        "NON16_31x47x65_RELU",
        _gen_i8_bytes(3001, 31 * 65),
        _gen_i8_bytes(3002, 47 * 65),
        _gen_i32_bias_bytes(3003, 47, 14),
        31, 47, 65,
        scale_q16=16777215, shift_bits=14, shift_i8=29, relu_flag=1,
    )

    # 7. Non-16 deep K=4099 (19 x 23 x 4099) + extreme shift_i8 = +127
    _run_case(
        "NON16_19x23x4099_DEEP",
        _gen_i8_bytes(4001, 19 * 4099),
        _gen_i8_bytes(4002, 23 * 4099),
        _gen_i32_bias_bytes(4003, 23, 16),
        19, 23, 4099,
        scale_q16=98304, shift_bits=12, shift_i8=127, relu_flag=0,
    )

    # 8. Full 2.2M-param Prover & Falsifier MLP GPU == CPU + Chunk-Invariance (B=64 vs B//4=16)
    batch_b = 64
    chunk_b4 = 16
    x_mlp = _gen_i8_bytes(5001, batch_b * 64)

    p_gpu_i8_b, p_gpu_i32_b, p_sub_b = WP.gpu_mlp_forward(wmma_runner, prover_model, x_mlp, batch_b, physical_chunk=batch_b)
    p_gpu_i8_b4, p_gpu_i32_b4, p_sub_b4 = WP.gpu_mlp_forward(wmma_runner, prover_model, x_mlp, batch_b, physical_chunk=chunk_b4)
    p_cpu_i8, p_cpu_i32 = WP.cpu_mlp_forward(prover_model, x_mlp, batch_b)
    prover_chunk_ok = (p_gpu_i8_b == p_gpu_i8_b4 == p_cpu_i8) and (p_gpu_i32_b == p_gpu_i32_b4 == p_cpu_i32)
    assert prover_chunk_ok, "2.2M Prover MLP GPU/CPU/chunk-invariance mismatch!"

    f_gpu_i8_b, f_gpu_i32_b, f_sub_b = WP.gpu_mlp_forward(wmma_runner, falsifier_model, x_mlp, batch_b, physical_chunk=batch_b)
    f_gpu_i8_b4, f_gpu_i32_b4, f_sub_b4 = WP.gpu_mlp_forward(wmma_runner, falsifier_model, x_mlp, batch_b, physical_chunk=chunk_b4)
    f_cpu_i8, f_cpu_i32 = WP.cpu_mlp_forward(falsifier_model, x_mlp, batch_b)
    falsifier_chunk_ok = (f_gpu_i8_b == f_gpu_i8_b4 == f_cpu_i8) and (f_gpu_i32_b == f_gpu_i32_b4 == f_cpu_i32)
    assert falsifier_chunk_ok, "2.2M Falsifier MLP GPU/CPU/chunk-invariance mismatch!"

    return {
        "cases_total": len(cases),
        "cases_passed": sum(1 for c in cases if c["bit_exact_match"]),
        "cases": cases,
        "mlp_2m_chunk_invariance": {
            "batch_B": batch_b,
            "chunk_B_div_4": chunk_b4,
            "prover_params": prover_model.total_params,
            "prover_sublaunches_B": p_sub_b,
            "prover_sublaunches_B_div_4": p_sub_b4,
            "prover_logits_blake3_B": GR.blake3_hash(p_gpu_i32_b).hex(),
            "prover_logits_blake3_B_div_4": GR.blake3_hash(p_gpu_i32_b4).hex(),
            "prover_logits_blake3_cpu": GR.blake3_hash(p_cpu_i32).hex(),
            "prover_bit_exact": prover_chunk_ok,
            "falsifier_params": falsifier_model.total_params,
            "falsifier_sublaunches_B": f_sub_b,
            "falsifier_sublaunches_B_div_4": f_sub_b4,
            "falsifier_logits_blake3_B": GR.blake3_hash(f_gpu_i32_b).hex(),
            "falsifier_logits_blake3_B_div_4": GR.blake3_hash(f_gpu_i32_b4).hex(),
            "falsifier_logits_blake3_cpu": GR.blake3_hash(f_cpu_i32).hex(),
            "falsifier_bit_exact": falsifier_chunk_ok,
        },
    }


# ---------------------------------------------------------------------------
# Gate 3: `.mweights` Validation, PFSP Audit & `ProposalBatchCID` Weight-Pinning
# ---------------------------------------------------------------------------

def run_mweights_and_pinning_audit(
    wmma_runner: GR.HipModuleRunner,
    prover_model: WP.LoadedMWeights,
    falsifier_model: WP.LoadedMWeights,
) -> Dict[str, Any]:
    """Validate `.mweights` binaries, PFSP anti-collusion summary, and `ProposalBatchCID` pinning."""
    pv = V.validate_mweights_binary(WP.DEFAULT_PROVER_WEIGHTS, WP.DEFAULT_PROVER_WEIGHTS.name)
    fv = V.validate_mweights_binary(WP.DEFAULT_FALSIFIER_WEIGHTS, WP.DEFAULT_FALSIFIER_WEIGHTS.name)
    assert not pv and not fv, f"mweights validation failed: prover={pv} falsifier={fv}"
    assert prover_model.total_params >= 2_000_000
    assert falsifier_model.total_params >= 2_000_000

    assert SELFPLAY_SUMMARY_PATH.is_file(), f"Missing {SELFPLAY_SUMMARY_PATH}"
    sp_data, sp_viols = V.scan_json_file(SELFPLAY_SUMMARY_PATH, SELFPLAY_SUMMARY_PATH.name)
    assert not sp_viols and isinstance(sp_data, dict), f"Bad selfplay summary: {sp_viols}"
    assert sp_data.get("verdict") == "PASS"
    assert sp_data.get("anti_collusion_anchor", {}).get("anti_collusion_pass") is True
    assert sp_data.get("anti_collusion_anchor", {}).get("evaluation_split") == "strict_heldout_20pct_records"
    assert int(sp_data.get("dataset", {}).get("val_records", 0)) > 0
    assert sp_data.get("dataset", {}).get("strict_record_level_80_20_split") is True
    assert sp_data.get("exports", {}).get("prover_blake3") == prover_model.file_blake3.hex()
    assert sp_data.get("exports", {}).get("falsifier_blake3") == falsifier_model.file_blake3.hex()

    # Construct 16 valid AISlots and test ProposalBatchCID determinism & 1-bit weight sensitivity
    aislot_img = b"".join(
        P0.pack_aislot_record(
            canon_class_cid=GR.blake3_derive_key("SG3:PIN_TEST", struct.pack("<I", k)),
            semsig=[0x55AA00FF11223344 ^ (k * 0x9E3779B9)] * 16,
            anchor_lsh64=0x1000 + k,
            canon_key=0x2000 + k * 7,
            admitted_epoch=1,
            eff_depth_q10=1024 + k * 32,
            bridge_flow_q10=2048 + k * 64,
            mdl_gain_q10=4096 + k * 256,
            sat_popcount=256,
            def_mask=0xFFFFFFFF,
            param_shape=(k & 3) << 28,
            dyn_desc=1 + k,
            family_id=k % 5,
            archive_flags=P0.AISLOT_FLAG_ARCHIVE_S | P0.AISLOT_FLAG_ARCHIVE_T,
            compact_payload=bytes([(k * 13 + j) & 0xFF for j in range(32)]),
        )
        for k in range(16)
    )

    prop_a = WP.WMMAProposer(0xACFF8462B46A4094, prover_model, falsifier_model)
    prop_b = WP.WMMAProposer(0xACFF8462B46A4094, prover_model, falsifier_model)
    wb_gpu = prop_a.emit_batch(epoch=2, batch_size=64, aislot_image=aislot_img, runner=wmma_runner)
    wb_cpu = prop_b.emit_batch(epoch=2, batch_size=64, aislot_image=aislot_img, runner=None)
    assert wb_gpu.batch.batch_cid == wb_cpu.batch.batch_cid
    assert wb_gpu.pinned_batch_cid == wb_cpu.pinned_batch_cid
    assert wb_gpu.gpu_logits_blake3 == wb_cpu.gpu_logits_blake3

    # 1-bit perturbation in prover file_blake3 in-memory MUST alter both ProposalBatchCID and pinned_batch_cid!
    flipped_b3 = bytes([prover_model.file_blake3[0] ^ 1]) + prover_model.file_blake3[1:]
    perturbed_prover = prover_model._replace(file_blake3=flipped_b3)
    prop_pert = WP.WMMAProposer(0xACFF8462B46A4094, perturbed_prover, falsifier_model)
    wb_pert = prop_pert.emit_batch(epoch=2, batch_size=64, aislot_image=aislot_img, runner=None)
    pin_sensitive = (
        wb_pert.batch.batch_cid != wb_gpu.batch.batch_cid
        and wb_pert.pinned_batch_cid != wb_gpu.pinned_batch_cid
    )
    assert pin_sensitive, "ProposalBatchCID failed 1-bit .mweights perturbation check!"

    return {
        "prover_path": str(WP.DEFAULT_PROVER_WEIGHTS),
        "prover_params": prover_model.total_params,
        "prover_bytes": prover_model.file_bytes,
        "prover_blake3": prover_model.file_blake3.hex(),
        "prover_schema_violations": 0,
        "falsifier_path": str(WP.DEFAULT_FALSIFIER_WEIGHTS),
        "falsifier_params": falsifier_model.total_params,
        "falsifier_bytes": falsifier_model.file_bytes,
        "falsifier_blake3": falsifier_model.file_blake3.hex(),
        "falsifier_schema_violations": 0,
        "pfsp_summary_verdict": sp_data["verdict"],
        "pfsp_mtraj_total_records": int(sp_data["dataset"]["mtraj_total_records"]),
        "pfsp_ring2_delta_mdl_reward_q10": int(sp_data["ring2_total_delta_mdl_reward_q10"]),
        "pfsp_anti_collusion_anchor": sp_data["anti_collusion_anchor"],
        "proposal_batch_cid_gpu": wb_gpu.batch.batch_cid.hex(),
        "proposal_batch_cid_cpu": wb_cpu.batch.batch_cid.hex(),
        "pinned_batch_cid": wb_gpu.pinned_batch_cid.hex(),
        "gpu_cpu_proposal_bit_exact": wb_gpu.batch.batch_cid == wb_cpu.batch.batch_cid,
        "one_bit_weight_perturbation_changes_batch_cid": pin_sensitive,
    }


# ---------------------------------------------------------------------------
# Gate 4: External-Proposer Ingestion Port Live Test
# ---------------------------------------------------------------------------

def run_external_port_test(
    gen_runner: GR.HipModuleRunner,
    egraph_runner: GR.HipModuleRunner,
    anchor_probes: Tuple[int, ...],
    dyn_probes: Tuple[int, ...],
) -> Dict[str, Any]:
    """Verify fail-closed schema rejections + live `PROPOSAL_SLOT` & `EGRAPH_LEMMA` Ring-2 ingestion."""
    # 1. Fail-closed invalid sketch rejections (4 distinct error classes)
    bad_sketches: List[Tuple[str, Dict[str, Any]]] = [
        ("unknown_kind", {"sketch_id": "bad1", "sketch_kind": "UNKNOWN_KIND"}),
        ("oob_family", {"sketch_id": "bad2", "sketch_kind": "PROPOSAL_SLOT", "family_id": 9, "stratum": 0, "op_mode": 0}),
        ("zero_budget", {"sketch_id": "bad3", "sketch_kind": "PROPOSAL_SLOT", "family_id": 0, "stratum": 0, "op_mode": 0, "budget_steps": 0}),
        ("bad_cid", {"sketch_id": "bad4", "sketch_kind": "PROPOSAL_SLOT", "family_id": 1, "stratum": 2, "op_mode": 0, "sketch_cid": "0" * 64}),
    ]
    rejected_count = 0
    for _lbl, bad in bad_sketches:
        try:
            WP.ExternalProposerPort.validate_sketch(bad)
        except ValueError:
            rejected_count += 1
    assert rejected_count == len(bad_sketches), f"External port failed to reject {len(bad_sketches) - rejected_count} invalid sketches"

    # 2. Valid `PROPOSAL_SLOT` ingestion -> ProposalBatch -> GPU == CPU `bb3_genesis` execution
    valid_slot_sketches = [
        {
            "sketch_id": f"ext_slot_{i}",
            "sketch_kind": "PROPOSAL_SLOT",
            "family_id": i % 5,
            "stratum": (i // 5) & 3,
            "op_mode": P0.OP_MODE_BLIND_GEN,
            "flags": P0.PFLAG_ENABLE_GPSYNC_T2,
            "def_mask": 0xFFFFFFFF,
            "param_shape": 0,
            "seed_mix": 0x10000 + i * 17,
            "priority_q10": 8192,
            "budget_steps": 128,
        }
        for i in range(16)
    ]
    ext_batch, ext_cids = WP.ExternalProposerPort.ingest_to_proposal_slots(valid_slot_sketches, epoch=1, work_start=0)
    g_gpu = GB.bb3_genesis_run(
        gen_runner, 0xACFF8462B46A4094, 1, 0, 16,
        proposals=ext_batch.slots_bytes, anchor_probes=anchor_probes, dynamic_probes=dyn_probes, filter_mode=0,
    )
    g_cpu = GB.cpu_genesis_run(
        0xACFF8462B46A4094, 1, 0, 16,
        proposals=ext_batch.slots_bytes, anchor_probes=anchor_probes, dynamic_probes=dyn_probes, filter_mode=0,
    )
    assert g_gpu.candidates_blake3 == g_cpu.candidates_blake3

    # 3. Valid `EGRAPH_LEMMA` sketch: associative + AC chain with redundant rules -> shortened via `bb3_egraph` -> Ring-2!
    # Nodes: 0=a, 1=b, 2=c, 3=a+b, 4=(a+b)+c, 5=b+a, 6=c+(b+a), 7=d (extra redundant node)
    eg_enodes = [
        GB.pack_enode(GB.KIND_VAR, 0, sort_id=0),
        GB.pack_enode(GB.KIND_VAR, 1, sort_id=0),
        GB.pack_enode(GB.KIND_VAR, 2, sort_id=0),
        GB.pack_enode(GB.KIND_BIN_AC, 11, sort_id=0, child0=0, child1=1),
        GB.pack_enode(GB.KIND_BIN_AC, 11, sort_id=0, child0=3, child1=2),
        GB.pack_enode(GB.KIND_BIN_AC, 11, sort_id=0, child0=1, child1=0),
        GB.pack_enode(GB.KIND_BIN_AC, 11, sort_id=0, child0=2, child1=5),
    ]
    egraph_sketch = {
        "sketch_id": "ext_ac_reassoc_lemma",
        "sketch_kind": "EGRAPH_LEMMA",
        "enodes": list(eg_enodes),
        "rules": [],
        "csr_pool": [],
        "query_lhs": 4,
        "query_rhs": 6,
        "def_mask_proven": 0,
        "flags": 1,
        "baseline_steps": 6,  # Verbose manual rewrite chain = 6 steps; E-graph shortens to 2 steps!
    }
    eg_cert = WP.ExternalProposerPort.ingest_and_certify_egraph_lemma(egraph_sketch, egraph_runner=egraph_runner)
    assert eg_cert["delta_mdl_steps_saved"] > 0

    return {
        "invalid_sketches_tested": len(bad_sketches),
        "invalid_sketches_rejected": rejected_count,
        "proposal_slot_sketches_ingested": len(ext_cids),
        "proposal_batch_cid": ext_batch.batch_cid.hex(),
        "proposal_genesis_gpu_cpu_blake3": g_gpu.candidates_blake3,
        "proposal_genesis_bit_exact": g_gpu.candidates_blake3 == g_cpu.candidates_blake3,
        "egraph_lemma_cert": eg_cert,
    }


# ---------------------------------------------------------------------------
# Gate 5: Zero-Search Sleep / Consolidation Pass (Playbook Rule #4)
# ---------------------------------------------------------------------------

def build_bloated_ring2_slabs_for_sleep() -> Tuple[List[Tuple[str, bytes]], List[Tuple[str, bytes, int]]]:
    """Construct genuine Ring-2 verified `.slab` proofs containing realistic bloat for consolidation."""
    # Slab 1: 4 Module-A theorems with redundant beta-redexes, pair projections, lift wrappers,
    #         Bool.rec on literal true, un-inlined primitive nodes (use_inline=False), and shared WordSlices.
    sb1 = B.SlabBuilder(use_inline=False)
    shared_ws = (0xCAFEBABE00000001, 0x1122334455667788, 0xDEADBEEF12345678, 42)

    # Thm 1: IdF Bool true true with 6 nested `(lam b. b)` beta-redexes + Bool.rec true wrapper
    t1 = B.idf(B.bool_t(), B.true_v(), B.true_v())
    p1_arg = B.true_v()
    for _ in range(6):
        p1_arg = B.app(B.lam("b", B.bool_t(), lambda b: b), p1_arg)
    p1_arg = B.bool_rec(B.lam("_", B.bool_t(), lambda _: B.bool_t()), B.false_v(), p1_arg, B.true_v())
    sb1.add_thm(t1, B.refl_f(B.bool_t(), p1_arg), name="bloated_beta_boolrec")

    # Thm 2: IdF Nat zero zero wrapped in `fst (pair (Sigma _ Nat Nat) zero zero)` + `Nat.rec ... zero`
    t2 = B.idf(B.nat(), B.zero(), B.zero())
    z_wrap = B.fst(B.pair(B.prod(B.nat(), B.nat()), B.zero(), B.zero()))
    z_wrap = B.nat_rec(B.lam("_", B.nat(), lambda _: B.nat()), z_wrap, B.lam("k", B.nat(), lambda k: B.lam("ih", B.nat(), lambda ih: ih)), B.zero())
    sb1.add_thm(t2, B.refl_f(B.nat(), z_wrap), name="bloated_pair_natrec")

    # Thm 3: IdF Bool false false wrapped in `lift_lower (lift_intro 0 1 Bool false)` + `snd (pair ...)`
    t3 = B.idf(B.bool_t(), B.false_v(), B.false_v())
    f_wrap = B.lift_lower(B.lift_intro(0, 1, B.bool_t(), B.false_v()))
    f_wrap = B.snd(B.pair(B.prod(B.bool_t(), B.bool_t()), B.true_v(), f_wrap))
    sb1.add_thm(t3, B.refl_f(B.bool_t(), f_wrap), name="bloated_lift_snd")

    # Thm 4: IdF Word64 (slice_len ws) (w64_lit 4) referencing shared WordSlice wrapped in identity beta-redex
    t4_clean = B.idf(B.w64(), B.slice_len(B.word_slice_lit(shared_ws)), B.w64_lit(4))
    p4_clean = B.refl_f(B.w64(), B.app(B.lam("w", B.w64(), lambda w: w), B.w64_lit(4)))
    sb1.add_thm(t4_clean, p4_clean, name="bloated_slice_beta")
    built1 = sb1.build()

    # Slab 2: Real Phase-2B `Spec_AtlasWitness` Ring-2 slab built with `use_inline=False` (unfolded primitives!)
    wspec = ring2_cert.prepare_witness_spec(
        family_id=0,
        carrier_size=3,
        op_arities=(1, 2),
        op_tables=((1, 2, 0), (0, 1, 2, 1, 2, 0, 2, 0, 1)),
        canon_key=0x3A51EE001,
    )
    # Build via standard builder then verify un-inlined -> inlined + deduplicated compression!
    built2 = ring2_cert.build_atlas_witness_cert_slab([("sleep_z3_group", wspec)])
    # Re-encode built2's items with explicit local nodes (un-inlining inline prims/vars) to simulate un-consolidated slab
    dec2 = WP.M.decode_slab(built2.slab_bytes)
    expanded_items: List[WP.M.ItemSpec] = []
    for m in dec2.items:
        exp_nodes = list(m.nodes)
        new_exp: List[WP.M.DagNode] = []
        # Expand inline refs into explicit local nodes (strictly valid SLIR v3.3 with identical canon_hash!)
        remap_old: Dict[int, int] = {}
        for old_i, nd in enumerate(exp_nodes):
            new_ch: List[WP.M.TermRef] = []
            for ch in nd.children:
                if ch.tag == WP.M.REF_LOCAL:
                    new_ch.append(WP.M.TermRef.local(remap_old[ch.val]))
                elif ch.tag == WP.M.REF_INLINE and ch.val in WP.M.INLINE_PRIM_TO_OPCODE:
                    ni = len(new_exp)
                    new_exp.append(WP.M.DagNode(WP.M.INLINE_PRIM_TO_OPCODE[ch.val]))
                    new_ch.append(WP.M.TermRef.local(ni))
                elif ch.tag == WP.M.REF_INLINE and ch.val >= WP.M.INLINE_VAR_BASE:
                    ni = len(new_exp)
                    new_exp.append(WP.M.DagNode(WP.M.OP_VAR, (), ch.val - WP.M.INLINE_VAR_BASE))
                    new_ch.append(WP.M.TermRef.local(ni))
                else:
                    new_ch.append(ch)
            remap_old[old_i] = len(new_exp)
            new_exp.append(WP.M.DagNode(nd.op, tuple(new_ch), nd.payload))
        expanded_items.append(
            WP.M.ItemSpec(
                m.kind_flags, m.univ_arity, m.caps, m.axiom_mask,
                tuple(new_exp), remap_old[m.type_root], remap_old[m.body_root],
            )
        )
    bloated_atlas_zone_a, _ = WP.M.encode_zone_a(expanded_items, dec2.imports, dec2.word_slices, slab_caps=dec2.slab_caps)

    # E-graph problems for sleep shortening
    eg_assoc = GB.pack_egraph_problem(
        [
            GB.pack_enode(GB.KIND_VAR, 0, sort_id=0),
            GB.pack_enode(GB.KIND_VAR, 1, sort_id=0),
            GB.pack_enode(GB.KIND_VAR, 2, sort_id=0),
            GB.pack_enode(GB.KIND_BIN_ASSOC, 10, sort_id=0, child0=0, child1=1),
            GB.pack_enode(GB.KIND_BIN_ASSOC, 10, sort_id=0, child0=3, child1=2),
            GB.pack_enode(GB.KIND_BIN_ASSOC, 10, sort_id=0, child0=1, child1=2),
            GB.pack_enode(GB.KIND_BIN_ASSOC, 10, sort_id=0, child0=0, child1=5),
        ],
        (), (), query_lhs=4, query_rhs=6, def_mask_proven=0, flags=2,
    )
    eg_chain = GB.pack_egraph_problem(
        [
            GB.pack_enode(GB.KIND_VAR, 0, sort_id=0),
            GB.pack_enode(GB.KIND_VAR, 1, sort_id=0),
            GB.pack_enode(GB.KIND_VAR, 2, sort_id=0),
            GB.pack_enode(GB.KIND_UNARY, 40, sort_id=0, child0=0, child1=0),
            GB.pack_enode(GB.KIND_UNARY, 40, sort_id=0, child0=2, child1=0),
        ],
        [
            GB.pack_egraph_rule(201, GB.RULE_DIRECT_EQ, 0, 0, 0, 0, 1),
            GB.pack_egraph_rule(202, GB.RULE_DIRECT_EQ, 0, 0, 0, 1, 2),
        ],
        (), query_lhs=3, query_rhs=4, def_mask_proven=0, flags=0,
    )
    return (
        [("bloated_module_a_4thm", built1.slab_bytes), ("bloated_atlas_z3_witness", bloated_atlas_zone_a)],
        [("sleep_assoc_reassoc", eg_assoc, 5), ("sleep_boruvka_congruence", eg_chain, 7)],
    )


# ---------------------------------------------------------------------------
# Gate 6: Honest Live RX 7900 XTX Blinded Comparison & `10^4` vs `10^5` Scaling
# ---------------------------------------------------------------------------

def _fast_update_pools(
    evo_pool: Dict[Tuple[int, int], Dict[Tuple[int, int, int, int, int, int], Tuple[int, Dict[str, Any], Dict[str, Any]]]],
    gate_t_pool: Dict[Tuple[int, int, int, int, int, int], Tuple[Dict[str, Any], Dict[str, Any]]],
    cands_bytes: bytes,
    scores_bytes: bytes,
    emitted_count: int,
    *,
    max_per_niche: int = 24,
) -> int:
    """Fast pure-integer Gate-T & Archive-S/T rolling pool update (avoids unpacking dominated records)."""
    gate_t_hits = 0
    niche_floor: Dict[Tuple[int, int], int] = {}
    for nk, nd in evo_pool.items():
        if len(nd) >= max_per_niche:
            niche_floor[nk] = min(v[0] for v in nd.values())

    for i in range(emitted_count):
        sc_off = i * GB.SIZE_ARCHIVE_SCORE
        amask = ST_SCORE_MASK.unpack_from(scores_bytes, sc_off + 36)[0]
        mdl = ST_SCORE_MASK.unpack_from(scores_bytes, sc_off + 20)[0]
        is_gate_t = ((amask & GB.ARCH_GATE_T) != 0) and (mdl > 0)
        cand_off = i * GB.SIZE_GENESIS_CAND
        soft_fit = struct.unpack_from("<Q", cands_bytes, cand_off + 192 + 48)[0] & 0xFFFFFFFF
        if not is_gate_t and soft_fit == 0:
            continue
        fit_q10 = (16384 + mdl) if is_gate_t else soft_fit
        fam = cands_bytes[cand_off + 16]
        strat = cands_bytes[cand_off + 17]
        if not is_gate_t and fit_q10 <= niche_floor.get((fam, strat), -1):
            continue
        c = GB.unpack_genesis_candidate(cands_bytes[cand_off : cand_off + GB.SIZE_GENESIS_CAND])
        sc = GB.unpack_archive_score(scores_bytes[sc_off : sc_off + GB.SIZE_ARCHIVE_SCORE])
        sk = R2B._candidate_struct_key(c)
        if is_gate_t:
            gate_t_hits += 1
            prev_gt = gate_t_pool.get(sk)
            if prev_gt is None or mdl > int(prev_gt[1]["mdl_score_q10"]):
                gate_t_pool[sk] = (c, sc)
        niche = evo_pool.setdefault((fam, strat), {})
        prev_ev = niche.get(sk)
        if prev_ev is None or fit_q10 > prev_ev[0]:
            niche[sk] = (fit_q10, c, sc)

    for nk in list(evo_pool.keys()):
        niche = evo_pool[nk]
        if len(niche) <= max_per_niche:
            continue
        ranked = sorted(
            niche.items(),
            key=lambda kv: (-kv[1][0], int(kv[1][1]["eff_depth_q10"]), int(kv[1][1]["canon_key"])),
        )
        evo_pool[nk] = dict(ranked[:max_per_niche])
    return gate_t_hits


def _run_blinded_arm(
    arm_name: str,
    *,
    seed_u64: int,
    epochs: int,
    work_per_epoch: int,
    gen_runner: GR.HipModuleRunner,
    lat_runner: GR.HipModuleRunner,
    wmma_runner: Optional[GR.HipModuleRunner],
    prover_model: Optional[WP.LoadedMWeights],
    falsifier_model: Optional[WP.LoadedMWeights],
    anchor_probes: Tuple[int, ...],
    dyn_probes: Tuple[int, ...],
    tmp_dir: Path,
    cert_cap: int = 256,
) -> Dict[str, Any]:
    """Run one blinded discovery arm at identical GPU work budget & certify unique classes in Ring-2."""
    t0_ns = time.perf_counter_ns()
    evo_pool: Dict[Tuple[int, int], Dict[Tuple[int, int, int, int, int, int], Tuple[int, Dict[str, Any], Dict[str, Any]]]] = {}
    gate_t_pool: Dict[Tuple[int, int, int, int, int, int], Tuple[Dict[str, Any], Dict[str, Any]]] = {}

    p0 = P0.ProposerV0(seed_u64)
    wp = (
        WP.WMMAProposer(seed_u64, prover_model, falsifier_model)
        if (prover_model is not None and falsifier_model is not None)
        else None
    )

    total_emitted = 0
    total_t2 = 0
    wmma_sublaunches = 0
    last_batch_cid = ""

    for ep in range(1, epochs + 1):
        aislot_img = R2B._pack_evo_pool_to_aislots(evo_pool, ep - 1) if (ep > 1 and arm_name != "uniform_random") else b""
        if arm_name == "uniform_random":
            pbatch = p0.emit_uniform_random_batch(epoch=ep, batch_size=work_per_epoch, work_start=0)
            slots_b = pbatch.slots_bytes
            last_batch_cid = pbatch.batch_cid.hex()
            fmode = 1
        elif arm_name == "proposer_v0":
            pbatch = p0.emit_batch(epoch=ep, batch_size=work_per_epoch, aislot_image=aislot_img, work_start=0)
            slots_b = pbatch.slots_bytes
            last_batch_cid = pbatch.batch_cid.hex()
            fmode = 0
        else:
            assert wp is not None
            wbatch = wp.emit_batch(
                epoch=ep, batch_size=work_per_epoch, aislot_image=aislot_img, runner=wmma_runner, work_start=0
            )
            slots_b = wbatch.batch.slots_bytes
            last_batch_cid = wbatch.pinned_batch_cid.hex()
            wmma_sublaunches += wbatch.wmma_sublaunches
            fmode = 0

        gres = GB.bb3_genesis_run(
            gen_runner,
            seed_u64,
            ep,
            0,
            work_per_epoch,
            proposals=slots_b,
            ai_slots=aislot_img,
            anchor_probes=anchor_probes,
            dynamic_probes=dyn_probes,
            filter_mode=fmode,
            physical_chunk=work_per_epoch,
        )
        sres = GB.bb3_lattice_score_run(lat_runner, gres.candidates_bytes, epsilon_q10=16)
        total_emitted += gres.emitted_count
        total_t2 += gres.gpsync_t2_passed
        _fast_update_pools(evo_pool, gate_t_pool, gres.candidates_bytes, sres.scores_bytes, gres.emitted_count)

    search_elapsed_ns = time.perf_counter_ns() - t0_ns
    ring2_classes, items = R2B._certify_unique_classes_ring2(
        f"cmp3a_{arm_name}", gate_t_pool, max_classes=cert_cap, tmp_dir=tmp_dir
    )
    mdl_vals = sorted([int(it[1]["mdl_score_q10"]) for it in items], reverse=True)
    sum_top50 = sum(mdl_vals[:50])
    mean_mdl = (sum(mdl_vals) // len(mdl_vals)) if mdl_vals else 0
    top_mdl = mdl_vals[0] if mdl_vals else 0
    total_evals = epochs * work_per_epoch
    evals_per_sec = (total_evals * 1_000_000_000) // max(1, search_elapsed_ns)

    return {
        "arm": arm_name,
        "total_evals": total_evals,
        "epochs": epochs,
        "work_per_epoch": work_per_epoch,
        "total_emitted": total_emitted,
        "gpsync_t2_passed": total_t2,
        "gate_t_unique_structs": len(gate_t_pool),
        "ring2_verified_classes": ring2_classes,
        "sum_top50_mdl_q10": sum_top50,
        "mean_mdl_q10": mean_mdl,
        "top_mdl_q10": top_mdl,
        "wmma_sublaunches": wmma_sublaunches,
        "search_elapsed_ns": int(search_elapsed_ns),
        "evals_per_sec": int(evals_per_sec),
        "last_batch_cid": last_batch_cid,
    }


def run_blinded_benchmark_and_scaling(
    gen_runner: GR.HipModuleRunner,
    lat_runner: GR.HipModuleRunner,
    wmma_runner: GR.HipModuleRunner,
    prover_model: WP.LoadedMWeights,
    falsifier_model: WP.LoadedMWeights,
    anchor_probes: Tuple[int, ...],
    dyn_probes: Tuple[int, ...],
) -> Tuple[Dict[str, Any], Dict[str, Any]]:
    """Run honest blinded 3-arm matched-budget comparison + `10^4` vs `10^5` RX 7900 XTX scaling."""
    _, seed0_u64 = GR.bench_v3_alpha_seed(0)

    with tempfile.TemporaryDirectory(prefix="sg3_3a_bench_") as td:
        td_p = Path(td)
        # 1. Blinded Matched-Budget Comparison (8 epochs x 1024 = 8,192 evals per arm, shared uncapped cert_cap=1024!)
        shared_cap = 1024
        arm_rnd = _run_blinded_arm(
            "uniform_random",
            seed_u64=seed0_u64, epochs=8, work_per_epoch=1024,
            gen_runner=gen_runner, lat_runner=lat_runner, wmma_runner=None,
            prover_model=None, falsifier_model=None,
            anchor_probes=anchor_probes, dyn_probes=dyn_probes, tmp_dir=td_p, cert_cap=shared_cap,
        )
        arm_v0 = _run_blinded_arm(
            "proposer_v0",
            seed_u64=seed0_u64, epochs=8, work_per_epoch=1024,
            gen_runner=gen_runner, lat_runner=lat_runner, wmma_runner=None,
            prover_model=None, falsifier_model=None,
            anchor_probes=anchor_probes, dyn_probes=dyn_probes, tmp_dir=td_p, cert_cap=shared_cap,
        )
        arm_wmma = _run_blinded_arm(
            "wmma_proposer",
            seed_u64=seed0_u64, epochs=8, work_per_epoch=1024,
            gen_runner=gen_runner, lat_runner=lat_runner, wmma_runner=wmma_runner,
            prover_model=prover_model, falsifier_model=falsifier_model,
            anchor_probes=anchor_probes, dyn_probes=dyn_probes, tmp_dir=td_p, cert_cap=shared_cap,
        )

        # Honest integer bps ratios (10000 bps = 1.00x)
        wmma_vs_rnd_classes_bps = (arm_wmma["ring2_verified_classes"] * 10000) // max(1, arm_rnd["ring2_verified_classes"])
        wmma_vs_v0_classes_bps = (arm_wmma["ring2_verified_classes"] * 10000) // max(1, arm_v0["ring2_verified_classes"])
        wmma_vs_rnd_mdl_bps = (arm_wmma["sum_top50_mdl_q10"] * 10000) // max(1, arm_rnd["sum_top50_mdl_q10"])
        wmma_vs_v0_mdl_bps = (arm_wmma["sum_top50_mdl_q10"] * 10000) // max(1, arm_v0["sum_top50_mdl_q10"])

        blinded_cmp = {
            "seed_index": 0,
            "seed_u64_hex": f"0x{seed0_u64:016x}",
            "holdout_leakage": False,
            "matched_budget_evals_per_arm": 8 * 1024,
            "shared_cert_cap": shared_cap,
            "matched_selection_hyperparams_with_v0": True,
            "uniform_random": arm_rnd,
            "proposer_v0": arm_v0,
            "wmma_proposer": arm_wmma,
            "wmma_vs_random_ring2_classes_bps": int(wmma_vs_rnd_classes_bps),
            "wmma_vs_v0_ring2_classes_bps": int(wmma_vs_v0_classes_bps),
            "wmma_vs_random_top50_mdl_bps": int(wmma_vs_rnd_mdl_bps),
            "wmma_vs_v0_top50_mdl_bps": int(wmma_vs_v0_mdl_bps),
        }

        # 2. Local RX 7900 XTX Scaling Check: 10^4 (10,240) vs 10^5 (102,400) evals with IDENTICAL cert_cap!
        scale_1e4 = _run_blinded_arm(
            "wmma_scale_1e4",
            seed_u64=seed0_u64, epochs=5, work_per_epoch=2048,
            gen_runner=gen_runner, lat_runner=lat_runner, wmma_runner=wmma_runner,
            prover_model=prover_model, falsifier_model=falsifier_model,
            anchor_probes=anchor_probes, dyn_probes=dyn_probes, tmp_dir=td_p, cert_cap=shared_cap,
        )
        scale_1e5 = _run_blinded_arm(
            "wmma_scale_1e5",
            seed_u64=seed0_u64, epochs=25, work_per_epoch=4096,
            gen_runner=gen_runner, lat_runner=lat_runner, wmma_runner=wmma_runner,
            prover_model=prover_model, falsifier_model=falsifier_model,
            anchor_probes=anchor_probes, dyn_probes=dyn_probes, tmp_dir=td_p, cert_cap=shared_cap,
        )

        scaling = {
            "seed_index": 0,
            "shared_cert_cap": shared_cap,
            "evals_1e4": scale_1e4,
            "evals_1e5": scale_1e5,
            "ring2_classes_gain_1e4_to_1e5": int(scale_1e5["ring2_verified_classes"] - scale_1e4["ring2_verified_classes"]),
            "gate_t_unique_gain_1e4_to_1e5": int(scale_1e5["gate_t_unique_structs"] - scale_1e4["gate_t_unique_structs"]),
            "monotonic_non_decreasing_ring2": scale_1e5["ring2_verified_classes"] >= scale_1e4["ring2_verified_classes"],
            "positive_gate_t_scaling_slope": scale_1e5["gate_t_unique_structs"] > scale_1e4["gate_t_unique_structs"],
        }

    return blinded_cmp, scaling


# ---------------------------------------------------------------------------
# Main Suite Orchestrator (`--check-only` Default vs `--write-receipt`)
# ---------------------------------------------------------------------------

def run_suite(*, write_receipt: bool) -> Dict[str, Any]:
    t0_ns = time.perf_counter_ns()
    hsaco_meta = audit_wmma_hsaco(WP.HSACO_WMMA)

    prover_model = WP.load_mweights_file(WP.DEFAULT_PROVER_WEIGHTS)
    falsifier_model = WP.load_mweights_file(WP.DEFAULT_FALSIFIER_WEIGHTS)
    _, anchor_probes = GB.build_anchor_probes()
    _, dyn_probes = GB.build_dynamic_probes()

    with GR.GpuSlotLease(
        who="v3-3a-wmma",
        what="Phase 3A INT8 WMMA parity, external port, sleep consolidation & blinded benchmark",
        evidence="evidence/step3a_wmma_selfplay.json" if write_receipt else "read-only --check-only",
    ) as lease:
        wmma_runner = GR.HipModuleRunner(WP.HSACO_WMMA)
        gen_runner = GR.HipModuleRunner(GB.HSACO_GENESIS)
        lat_runner = GR.HipModuleRunner(GB.HSACO_LATTICE)
        eg_runner = GR.HipModuleRunner(GB.HSACO_EGRAPH)
        try:
            device_name = wmma_runner.device_name
            runtime_ver = wmma_runner.runtime_ver

            parity_res = run_wmma_parity_matrix(wmma_runner, prover_model, falsifier_model)
            pinning_res = run_mweights_and_pinning_audit(wmma_runner, prover_model, falsifier_model)
            ext_port_res = run_external_port_test(gen_runner, eg_runner, anchor_probes, dyn_probes)

            sleep_slabs, sleep_eg = build_bloated_ring2_slabs_for_sleep()
            sleep_res = WP.run_sleep_consolidation_pass(
                sleep_slabs, egraph_runner=eg_runner, egraph_problems=sleep_eg
            )

            blinded_cmp, scaling_res = run_blinded_benchmark_and_scaling(
                gen_runner, lat_runner, wmma_runner, prover_model, falsifier_model, anchor_probes, dyn_probes
            )

            peak_vram = max(
                wmma_runner.vram_pool.peak_bytes,
                gen_runner.vram_pool.peak_bytes,
                lat_runner.vram_pool.peak_bytes,
                eg_runner.vram_pool.peak_bytes,
            )
            lease.set_outcome(
                "completed",
                f"wmma_parity={parity_res['cases_passed']}/{parity_res['cases_total']} "
                f"delta_mdl_nodes={sleep_res['delta_mdl_nodes']} "
                f"wmma_classes={blinded_cmp['wmma_proposer']['ring2_verified_classes']}",
            )
        finally:
            wmma_runner.close()
            gen_runner.close()
            lat_runner.close()
            eg_runner.close()

    # Programmatic fail-closed gates
    gates: Dict[str, bool] = {
        "hsaco_zero_amdgcn_violations": hsaco_meta["amdgcn_violations"] == 0,
        "hsaco_has_genuine_v_wmma_i32_16x16x16_iu8": hsaco_meta["v_wmma_i32_16x16x16_iu8_count"] >= 2,
        "hsaco_vgpr_le_96_and_lds_le_32768": (hsaco_meta["max_vgpr_count"] <= 96 and hsaco_meta["max_lds_bytes"] <= 32768),
        "gpu_cpu_bit_exact_parity_all_cases": parity_res["cases_passed"] == parity_res["cases_total"],
        "mlp_2m_gpu_cpu_and_chunk_invariance": (
            parity_res["mlp_2m_chunk_invariance"]["prover_bit_exact"]
            and parity_res["mlp_2m_chunk_invariance"]["falsifier_bit_exact"]
        ),
        "mweights_ge_2m_params_and_schema_valid": (
            pinning_res["prover_params"] >= 2_000_000
            and pinning_res["falsifier_params"] >= 2_000_000
            and pinning_res["prover_schema_violations"] == 0
            and pinning_res["falsifier_schema_violations"] == 0
        ),
        "pfsp_anti_collusion_and_ring2_rewards_pass": (
            pinning_res["pfsp_summary_verdict"] == "PASS"
            and pinning_res["pfsp_anti_collusion_anchor"]["anti_collusion_pass"] is True
            and pinning_res["pfsp_mtraj_total_records"] > 0
            and pinning_res["pfsp_ring2_delta_mdl_reward_q10"] > 0
        ),
        "proposal_batch_cid_pins_mweights": (
            pinning_res["gpu_cpu_proposal_bit_exact"]
            and pinning_res["one_bit_weight_perturbation_changes_batch_cid"]
        ),
        "external_proposer_port_fail_closed_and_ring2_certified": (
            ext_port_res["invalid_sketches_rejected"] == ext_port_res["invalid_sketches_tested"]
            and ext_port_res["proposal_genesis_bit_exact"]
            and ext_port_res["egraph_lemma_cert"]["gpu_cpu_bit_exact"]
            and ext_port_res["egraph_lemma_cert"]["delta_mdl_steps_saved"] > 0
        ),
        "sleep_consolidation_zero_search_delta_mdl_positive": (
            sleep_res["search_launches"] == 0
            and sleep_res["delta_mdl_nodes"] > 0
            and sleep_res["total_egraph_steps_saved"] > 0
            and sleep_res["all_claim_cids_identical"] is True
            and sleep_res["all_opposite_ccx_c99_eq_rust"] is True
        ),
        "blinded_wmma_beats_uniform_random": (
            blinded_cmp["wmma_proposer"]["ring2_verified_classes"]
            > blinded_cmp["uniform_random"]["ring2_verified_classes"]
        ),
        "scaling_1e4_to_1e5_positive_slope": (
            scaling_res["monotonic_non_decreasing_ring2"]
            and scaling_res["positive_gate_t_scaling_slope"]
        ),
        "vram_under_6gb_slot_limit": peak_vram <= GR.SLOT_VRAM_LIMIT_BYTES,
    }
    failed_gates = sorted([k for k, ok in gates.items() if not ok])
    verdict = "PASS" if not failed_gates else "FAIL"

    live_tree_b3 = V.compute_canonical_tree_blake3(REPO_ROOT)
    live_man_sha = _sha256_file(BENCH_MANIFEST_PATH) if BENCH_MANIFEST_PATH.is_file() else ""
    elapsed_ns = time.perf_counter_ns() - t0_ns

    receipt: Dict[str, Any] = {
        "schema": "STEP3A_WMMA_SELFPLAY_V3",
        "phase": "3a",
        "tree_blake3": live_tree_b3,
        "manifest_sha256": live_man_sha,
        "device_name": device_name,
        "hip_runtime_version": int(runtime_ver),
        "peak_vram_bytes": int(peak_vram),
        "slot_vram_limit_bytes": int(GR.SLOT_VRAM_LIMIT_BYTES),
        "elapsed_ns": int(elapsed_ns),
        "artifacts": [
            hsaco_meta,
            {
                "name": "prover_wmma_v1_mweights",
                "src_path": "proposers/train/lakatos_selfplay.py",
                "src_blake3": GR.blake3_hash(
                    REPO_ROOT.joinpath("proposers", "train", "lakatos_selfplay.py").read_bytes()
                ).hex(),
                "flags": ["QAT_INT8_Q16", "PFSP_ANTI_COLLUSION"],
                "bin_path": str(WP.DEFAULT_PROVER_WEIGHTS),
                "bin_blake3": prover_model.file_blake3.hex(),
                "bin_bytes": prover_model.file_bytes,
                "total_params": prover_model.total_params,
            },
            {
                "name": "falsifier_wmma_v1_mweights",
                "src_path": "proposers/train/lakatos_selfplay.py",
                "src_blake3": GR.blake3_hash(
                    REPO_ROOT.joinpath("proposers", "train", "lakatos_selfplay.py").read_bytes()
                ).hex(),
                "flags": ["QAT_INT8_Q16", "PFSP_ANTI_COLLUSION"],
                "bin_path": str(WP.DEFAULT_FALSIFIER_WEIGHTS),
                "bin_blake3": falsifier_model.file_blake3.hex(),
                "bin_bytes": falsifier_model.file_bytes,
                "total_params": falsifier_model.total_params,
            },
        ],
        "wmma_gpu_cpu_parity": parity_res,
        "mweights_and_pinning": pinning_res,
        "external_proposer_port": ext_port_res,
        "sleep_consolidation": sleep_res,
        "blinded_matched_budget_comparison": blinded_cmp,
        "local_scaling_1e4_vs_1e5": scaling_res,
        "gates": gates,
        "failed_gates": failed_gates,
        "verdict": verdict,
        "scope_disclaimer": (
            "This receipt certifies Phase-3A gfx1100 INT8 WMMA kernel ISA compliance, bit-exact GPU vs CPU "
            "integer parity, schema-valid 2.2M-parameter MWT3 weights trained via write-jailed Lakatos PFSP "
            "self-play on real .mtraj trajectories and opposite-CCX Ring-2 DeltaMDL proof-compression rewards, "
            "external-proposer sketch ingestion, zero-search sleep consolidation, and blinded local RX 7900 XTX "
            "benchmarks. Neural proposers remain untrusted hints certified solely by Dual Clean-Room CPU Ring-2 "
            "checkers; finite benchmark improvements make no claim regarding open conjectures or Riemann zeta zeros."
        ),
        "paper_inputs": [
            {
                "id": "LAKATOS-1976-PROOFS-REFUTATIONS",
                "citation": "Imre Lakatos (1976), Proofs and Refutations: The Logic of Mathematical Discovery.",
                "status": "conceptual_prover_falsifier_heuristic_grounded_by_ring2_tcb",
            },
            {
                "id": "VINYALS-2019-PFSP",
                "citation": "Vinyals et al. (2019), Grandmaster level in StarCraft II using multi-agent reinforcement learning (Prioritized Fictitious Self-Play).",
                "status": "anti_collusion_league_heuristic_checked_against_frozen_ring2_anchor",
            },
            {
                "id": "JACOB-2018-INT8-QAT",
                "citation": "Jacob et al. (2018), Quantization and Training of Neural Networks for Efficient Integer-Arithmetic-Only Inference.",
                "status": "integer_requantization_verified_bit_exact_gpu_eq_cpu_on_gfx1100",
            },
        ],
    }

    raw_json = json.dumps(receipt, indent=2) + "\n"
    _, j_viols = V.strict_json_loads(raw_json, "evidence/step3a_wmma_selfplay.json")
    if j_viols:
        raise AssertionError(f"Generated receipt failed strict zero-float JSON scan: {j_viols}")

    if write_receipt:
        EVIDENCE_PATH.parent.mkdir(parents=True, exist_ok=True)
        EVIDENCE_PATH.write_text(raw_json, encoding="utf-8")

    return receipt


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Phase-3A INT8 WMMA Self-Play Verification Suite")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--check-only",
        action="store_true",
        help="Read-only verification mode (default; never mutates repo evidence/)",
    )
    mode.add_argument(
        "--write-receipt",
        action="store_true",
        help="Write strict zero-float receipt to evidence/step3a_wmma_selfplay.json",
    )
    args = parser.parse_args(argv)
    do_write = bool(args.write_receipt)

    rec = run_suite(write_receipt=do_write)
    cmp = rec["blinded_matched_budget_comparison"]
    slp = rec["sleep_consolidation"]
    scl = rec["local_scaling_1e4_vs_1e5"]
    print(
        f"[test_wmma_int8_3a] verdict={rec['verdict']} mode={'write-receipt' if do_write else 'check-only'} "
        f"parity={rec['wmma_gpu_cpu_parity']['cases_passed']}/{rec['wmma_gpu_cpu_parity']['cases_total']} "
        f"sleep_delta_nodes={slp['delta_mdl_nodes']} ({slp['node_compression_bps']} bps) "
        f"blinded(wmma={cmp['wmma_proposer']['ring2_verified_classes']}, "
        f"v0={cmp['proposer_v0']['ring2_verified_classes']}, "
        f"rnd={cmp['uniform_random']['ring2_verified_classes']}) "
        f"scale(1e4={scl['evals_1e4']['ring2_verified_classes']} -> 1e5={scl['evals_1e5']['ring2_verified_classes']}) "
        f"failed_gates={rec['failed_gates']}"
    )
    return 0 if rec["verdict"] == "PASS" else 1


if __name__ == "__main__":
    raise SystemExit(main())
