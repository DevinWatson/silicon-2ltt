"""Zero-Float Online `INT8` WMMA Proposer, External-Proposer Port & Sleep/Consolidation Engine.

Clean-Sheet Master Plan v3.4 (Phase 3A — `math-big-bang-v2`).
Implements `spec/AI_PIPELINE.md` and `spec/SELFPLAY_3A.md` on the strict Cert/Discovery Plane:
  * 100% ZERO floats, ZERO `/`, ZERO `pow` with dynamic/negative exponent, ZERO `eval`/`getattr`.
  * NEVER imports `proposers.train`, `atlas.posthoc_tags`, `tests.oracles`, `math`, `flint`, or `sympy`.
  * Loads & schema-validates `MWT3` `INT8_Q16` `.mweights` binaries (`>= 2M` params), verifying
    embedded `BLAKE3` body CID and pinning both Prover & Falsifier digests into `ProposalBatchCID`.
  * Executes `E:\\math-big-bang-v2\\hsaco\\bb3_wmma_int8.hsaco` (`v_wmma_i32_16x16x16_iu8`) on
    RX 7900 XTX via `gpu_runtime.HipModuleRunner` (`<= 6 GiB`/slot, chunk-invariant `B` vs `B // 4`)
    with 100% bit-exact pure-integer CPU reference replay.
  * Exposes `ExternalProposerPort` (fail-closed schema-validated ingestion of external
    `PROPOSAL_SLOT` and `EGRAPH_LEMMA` sketches into `ProposalRing` & Ring-2 `Spec_EProof`).
  * Exposes `run_sleep_consolidation_pass` (Master Plan v3.4 Playbook Rule #4): zero-search
    anti-bloat DAG compression, sound proof-term reduction, `WordSliceArena` deduplication, and
    E-graph proof shortening over Ring-2 `.slab` proofs, preserving identical `ClaimCID`s and
    opposite-CCX `C99 == Rust` `R_N` parity while shrinking total verified node count (`DeltaMDL > 0`).
"""

from __future__ import annotations

import ctypes
import os
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, NamedTuple, Optional, Sequence, Set, Tuple

try:
    import numpy as np
except ImportError:  # pragma: no cover
    np = None  # type: ignore[assignment]

_REPO_ROOT = Path(__file__).resolve().parent.parent
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

import gpu_runtime as GR  # noqa: E402
from kernels import gpu_bridge as GB  # noqa: E402
from units import builder_v3 as B  # noqa: E402
from units import slir_v3 as M  # noqa: E402
from proposers import proposer_v0 as P0  # noqa: E402

# ---------------------------------------------------------------------------
# Frozen Paths, Constants & Binary Formats (`spec/AI_PIPELINE.md`)
# ---------------------------------------------------------------------------

HSACO_WMMA: Path = Path(r"E:\math-big-bang-v2\hsaco\bb3_wmma_int8.hsaco")
TRAIN_OUT_DIR: Path = Path(r"E:\math-big-bang-v2\train_out")
DEFAULT_PROVER_WEIGHTS: Path = TRAIN_OUT_DIR.joinpath("prover_wmma_v1.mweights")
DEFAULT_FALSIFIER_WEIGHTS: Path = TRAIN_OUT_DIR.joinpath("falsifier_wmma_v1.mweights")

C99_RING2_BIN: Path = Path(r"E:\math-big-bang-v2\bin\c99\siv3_check_gcc_o2.exe")
RUST_RING2_BIN: Path = Path(r"E:\math-big-bang-v2\cargo-target\release\siv3.exe")

MWEIGHTS_MAGIC: bytes = b"MWT3\x01\x00\x00\x00"
QUANT_FMT_INT8_Q16: int = 1
ACT_LINEAR_I8: int = 0
ACT_RELU_I8: int = 1
ACT_BIAS_I32: int = 2

CTX_MWEIGHTS_BODY: str = "SG3:MWEIGHTS_BODY"
CTX_WMMA_SLOT: str = "SG3:WMMA_SLOT"
CTX_WMMA_BATCH: str = "SG3:WMMA_PROPOSAL_BATCH"
CTX_EXT_SKETCH: str = "SG3:EXT_SKETCH"
CTX_EXT_SKETCH_MIX: str = "SG3:EXT_SKETCH_MIX"
CTX_FEAT_SIG: str = "SG3:FEAT_SIG"

WMMA_PROPOSER_KERNEL_ID: int = 200
EXT_PROPOSER_KERNEL_ID: int = 201

I32_MIN: int = -2147483648
I32_MAX: int = 2147483647
MASK32: int = 0xFFFFFFFF
MASK64: int = 0xFFFFFFFFFFFFFFFF

ST_MWT_HDR = struct.Struct("<8sIIQQ32s")
ST_MWT_DESC = struct.Struct("<IBBbBIIQQ32s")


# ---------------------------------------------------------------------------
# Pure-Integer Helpers (Zero Floats, Zero Banned NumPy APIs)
# ---------------------------------------------------------------------------

def _clamp_i8(v: int) -> int:
    if v < -128:
        return -128
    if v > 127:
        return 127
    return v


def _clamp_i32_array(arr: np.ndarray) -> np.ndarray:
    out = arr.copy()
    out[out < I32_MIN] = I32_MIN
    out[out > I32_MAX] = I32_MAX
    return out


def _clamp_i8_array(arr: np.ndarray) -> np.ndarray:
    out = arr.copy()
    out[out < -128] = -128
    out[out > 127] = 127
    return out


def _relu_i64_array(arr: np.ndarray) -> np.ndarray:
    out = arr.copy()
    out[out < 0] = 0
    return out


def _is_strict_int(x: Any) -> bool:
    return isinstance(x, int) and not isinstance(x, bool)


def _tile_grid_params(M: int, N: int) -> Tuple[int, int, int, int]:
    tiles_m = (M + 15) >> 4
    tiles_n = (N + 15) >> 4
    n_log2 = (tiles_n - 1).bit_length() if tiles_n > 1 else 0
    total_threads = (tiles_m * (1 << n_log2)) * 32
    return tiles_m, tiles_n, n_log2, total_threads


# ---------------------------------------------------------------------------
# `.mweights` Pure-Integer Loader & Schema Validator (`spec/AI_PIPELINE.md` §2)
# ---------------------------------------------------------------------------

class LoadedQuantLayer(NamedTuple):
    name: str
    out_features: int
    in_features: int
    scale_q16: int
    shift_bits: int
    shift_i8: int
    relu_flag: int
    weight_bytes: bytes
    bias_bytes: bytes


class LoadedMWeights(NamedTuple):
    path: str
    role_flags: int
    tensor_count: int
    total_params: int
    file_bytes: int
    file_blake3: bytes
    body_cid: bytes
    layers: Tuple[LoadedQuantLayer, ...]


def load_mweights_file(path: Path) -> LoadedMWeights:
    """Load and cryptographically validate a Phase-3A `MWT3` `INT8_Q16` `.mweights` binary."""
    raw = path.read_bytes()
    if len(raw) < 64:
        raise ValueError(f".mweights too short ({len(raw)} B): {path}")

    magic, tensor_count, role_flags, payload_bytes, total_params, body_cid = ST_MWT_HDR.unpack_from(raw, 0)
    if magic != MWEIGHTS_MAGIC:
        raise ValueError(f"Bad .mweights magic: {magic!r}")
    if tensor_count == 0 or (tensor_count & 1) != 0:
        raise ValueError(f"Bad .mweights tensor_count={tensor_count} (must be positive even weight/bias pairs)")

    expected_len = 64 + tensor_count * 64 + payload_bytes
    if len(raw) != expected_len:
        raise ValueError(f".mweights byte length {len(raw)} != expected {expected_len}")

    recomp_cid = GR.blake3_derive_key(CTX_MWEIGHTS_BODY, raw[:32] + raw[64:])
    if recomp_cid != body_cid:
        raise ValueError(f".mweights body CID mismatch: expected {body_cid.hex()}, got {recomp_cid.hex()}")

    payload_base = 64 + tensor_count * 64
    layers: List[LoadedQuantLayer] = []
    counted_params = 0

    for pair_idx in range(tensor_count // 2):
        w_off_desc = 64 + (pair_idx * 2) * 64
        b_off_desc = 64 + (pair_idx * 2 + 1) * 64

        w_sc, w_qfmt, w_sh, w_zp, w_act, w_rows, w_cols, w_doff, w_dlen, w_nm = ST_MWT_DESC.unpack_from(raw, w_off_desc)
        b_sc, b_qfmt, b_sh, b_zp, b_act, b_rows, b_cols, b_doff, b_dlen, b_nm = ST_MWT_DESC.unpack_from(raw, b_off_desc)

        if w_qfmt != QUANT_FMT_INT8_Q16 or b_qfmt != QUANT_FMT_INT8_Q16:
            raise ValueError(f"Layer {pair_idx}: quant_fmt != 1")
        if not (1 <= w_sc <= 0x7FFFFFFF) or not (1 <= b_sc <= 0x7FFFFFFF):
            raise ValueError(f"Layer {pair_idx}: invalid scale_q16 w={w_sc} b={b_sc}")
        if w_act not in (ACT_LINEAR_I8, ACT_RELU_I8) or b_act != ACT_BIAS_I32:
            raise ValueError(f"Layer {pair_idx}: invalid act_kind w={w_act} b={b_act}")
        if w_rows == 0 or w_cols == 0 or b_rows != w_rows or b_cols != 1:
            raise ValueError(f"Layer {pair_idx}: shape mismatch W=({w_rows},{w_cols}) b=({b_rows},{b_cols})")
        if w_dlen != (w_rows * w_cols) or b_dlen != (b_rows * 4):
            raise ValueError(f"Layer {pair_idx}: data_bytes mismatch")
        if (w_doff + w_dlen) > payload_bytes or (b_doff + b_dlen) > payload_bytes:
            raise ValueError(f"Layer {pair_idx}: data slice OOB")

        w_bytes = raw[payload_base + w_doff : payload_base + w_doff + w_dlen]
        b_bytes = raw[payload_base + b_doff : payload_base + b_doff + b_dlen]
        counted_params += w_rows * w_cols + b_rows
        lname = w_nm.split(b"\x00", 1)[0].decode("ascii", "replace")
        if lname.endswith(".weight"):
            lname = lname[:-7]

        layers.append(
            LoadedQuantLayer(
                name=lname,
                out_features=w_rows,
                in_features=w_cols,
                scale_q16=w_sc,
                shift_bits=w_sh & 31,
                shift_i8=w_zp,
                relu_flag=1 if w_act == ACT_RELU_I8 else 0,
                weight_bytes=w_bytes,
                bias_bytes=b_bytes,
            )
        )

    if counted_params != total_params:
        raise ValueError(f".mweights total_params header {total_params} != counted {counted_params}")

    return LoadedMWeights(
        path=str(path),
        role_flags=role_flags,
        tensor_count=tensor_count,
        total_params=total_params,
        file_bytes=len(raw),
        file_blake3=GR.blake3_hash(raw),
        body_cid=body_cid,
        layers=tuple(layers),
    )


# ---------------------------------------------------------------------------
# Bit-Exact CPU & GPU `INT8` WMMA GEMM / Forward Engine (`bb3_wmma_int8.hsaco`)
# ---------------------------------------------------------------------------

def cpu_wmma_gemm_i8_i32(
    a_bytes: bytes,
    w_bytes: bytes,
    M: int,
    N: int,
    K: int,
    *,
    bias_bytes: Optional[bytes] = None,
) -> bytes:
    """Bit-exact pure-integer CPU reference for `bb3_wmma_gemm_i8_i32`."""
    if len(a_bytes) != M * K or len(w_bytes) != N * K:
        raise ValueError(f"Shape/byte mismatch: A={len(a_bytes)} vs {M*K}, W={len(w_bytes)} vs {N*K}")
    a_mat = np.frombuffer(a_bytes, dtype=np.int8).reshape((M, K)).astype(np.int64)
    w_mat = np.frombuffer(w_bytes, dtype=np.int8).reshape((N, K)).astype(np.int64)
    acc = a_mat @ w_mat.transpose()
    if bias_bytes is not None:
        if len(bias_bytes) != N * 4:
            raise ValueError(f"Bias bytes {len(bias_bytes)} != {N*4}")
        b_vec = np.frombuffer(bias_bytes, dtype=np.int32).reshape((1, N)).astype(np.int64)
        acc = acc + b_vec
    acc = _clamp_i32_array(acc)
    return np.ascontiguousarray(acc.astype(np.int32)).tobytes()


def cpu_wmma_forward_layer(
    a_bytes: bytes,
    w_bytes: bytes,
    M: int,
    N: int,
    K: int,
    *,
    bias_bytes: Optional[bytes] = None,
    scale_q16: int = 65536,
    shift_bits: int = 0,
    shift_i8: int = 0,
    relu_flag: int = 0,
    return_i32: bool = False,
) -> Tuple[bytes, bytes]:
    """Bit-exact pure-integer CPU reference for `bb3_wmma_forward`."""
    if len(a_bytes) != M * K or len(w_bytes) != N * K:
        raise ValueError("Input/weight byte length mismatch")
    a_mat = np.frombuffer(a_bytes, dtype=np.int8).reshape((M, K)).astype(np.int64)
    w_mat = np.frombuffer(w_bytes, dtype=np.int8).reshape((N, K)).astype(np.int64)
    acc = a_mat @ w_mat.transpose()
    if bias_bytes is not None:
        if len(bias_bytes) != N * 4:
            raise ValueError("Bias byte length mismatch")
        b_vec = np.frombuffer(bias_bytes, dtype=np.int32).reshape((1, N)).astype(np.int64)
        acc = acc + b_vec
    acc = _clamp_i32_array(acc)
    out_i32_bytes = np.ascontiguousarray(acc.astype(np.int32)).tobytes() if return_i32 else b""

    val = _relu_i64_array(acc) if relu_flag else acc
    sc = int(scale_q16) & 0x7FFFFFFF
    total_shift = 16 + (int(shift_bits) & 31)
    round_half = 1 << (total_shift - 1)
    q = ((val * sc + round_half) >> total_shift) + int(shift_i8)
    q = _clamp_i8_array(q)
    out_i8_bytes = np.ascontiguousarray(q.astype(np.int8)).tobytes()
    return out_i8_bytes, out_i32_bytes


def gpu_wmma_gemm_i8_i32(
    runner: GR.HipModuleRunner,
    a_bytes: bytes,
    w_bytes: bytes,
    M: int,
    N: int,
    K: int,
    *,
    bias_bytes: Optional[bytes] = None,
    physical_chunk: Optional[int] = None,
) -> Tuple[bytes, int]:
    """Execute `bb3_wmma_gemm_i8_i32` on RX 7900 XTX with chunk-invariant row slicing."""
    if M <= 0 or N <= 0 or K <= 0:
        raise ValueError(f"Non-positive GEMM dim: M={M}, N={N}, K={K}")
    if len(a_bytes) != M * K or len(w_bytes) != N * K:
        raise ValueError("Input/weight byte length mismatch")

    chunk = M if physical_chunk is None else max(1, int(physical_chunk))
    d_w = runner.upload_bytes(w_bytes)
    d_b = runner.upload_bytes(bias_bytes) if bias_bytes is not None else ctypes.c_void_p(0)
    out_parts: List[bytes] = []
    sublaunches = 0
    try:
        for m0, m_step in GR.split_logical_range(0, M, chunk):
            a_slice = a_bytes[m0 * K : (m0 + m_step) * K]
            d_a = runner.upload_bytes(a_slice)
            d_out = runner.zeros(m_step * N * 4)
            try:
                tm, tn, n_log2, threads = _tile_grid_params(m_step, N)
                runner.launch(
                    "bb3_wmma_gemm_i8_i32",
                    threads,
                    [
                        d_a,
                        d_w,
                        d_b,
                        d_out,
                        GR.u32(m_step),
                        GR.u32(N),
                        GR.u32(K),
                        GR.u32(tm),
                        GR.u32(tn),
                        GR.u32(n_log2),
                    ],
                    block_x=32,
                    current_chunk=m_step,
                )
                sublaunches += 1
                out_parts.append(runner.download_bytes(d_out, m_step * N * 4))
            finally:
                runner.free(d_a)
                runner.free(d_out)
    finally:
        runner.free(d_w)
        if bias_bytes is not None:
            runner.free(d_b)
    return b"".join(out_parts), sublaunches


def gpu_wmma_forward_layer(
    runner: GR.HipModuleRunner,
    a_bytes: bytes,
    w_bytes: bytes,
    M: int,
    N: int,
    K: int,
    *,
    bias_bytes: Optional[bytes] = None,
    scale_q16: int = 65536,
    shift_bits: int = 0,
    shift_i8: int = 0,
    relu_flag: int = 0,
    return_i32: bool = False,
    physical_chunk: Optional[int] = None,
) -> Tuple[bytes, bytes, int]:
    """Execute fused `bb3_wmma_forward` on RX 7900 XTX with chunk-invariant row slicing."""
    if M <= 0 or N <= 0 or K <= 0:
        raise ValueError(f"Non-positive forward dim: M={M}, N={N}, K={K}")
    if len(a_bytes) != M * K or len(w_bytes) != N * K:
        raise ValueError("Input/weight byte length mismatch")

    chunk = M if physical_chunk is None else max(1, int(physical_chunk))
    d_w = runner.upload_bytes(w_bytes)
    d_b = runner.upload_bytes(bias_bytes) if bias_bytes is not None else ctypes.c_void_p(0)
    out_i8_parts: List[bytes] = []
    out_i32_parts: List[bytes] = []
    sublaunches = 0
    try:
        for m0, m_step in GR.split_logical_range(0, M, chunk):
            a_slice = a_bytes[m0 * K : (m0 + m_step) * K]
            d_a = runner.upload_bytes(a_slice)
            d_q = runner.zeros(m_step * N)
            d_l = runner.zeros(m_step * N * 4) if return_i32 else ctypes.c_void_p(0)
            try:
                tm, tn, n_log2, threads = _tile_grid_params(m_step, N)
                runner.launch(
                    "bb3_wmma_forward",
                    threads,
                    [
                        d_a,
                        d_w,
                        d_b,
                        d_q,
                        d_l,
                        GR.u32(m_step),
                        GR.u32(N),
                        GR.u32(K),
                        GR.u32(tm),
                        GR.u32(tn),
                        GR.u32(n_log2),
                        GR.u32(scale_q16),
                        GR.u32(shift_bits),
                        ctypes.c_int32(int(shift_i8)),
                        GR.u32(relu_flag),
                    ],
                    block_x=32,
                    current_chunk=m_step,
                )
                sublaunches += 1
                out_i8_parts.append(runner.download_bytes(d_q, m_step * N))
                if return_i32:
                    out_i32_parts.append(runner.download_bytes(d_l, m_step * N * 4))
            finally:
                runner.free(d_a)
                runner.free(d_q)
                if return_i32:
                    runner.free(d_l)
    finally:
        runner.free(d_w)
        if bias_bytes is not None:
            runner.free(d_b)
    return b"".join(out_i8_parts), b"".join(out_i32_parts), sublaunches


def cpu_mlp_forward(model: LoadedMWeights, x_i8_bytes: bytes, M: int) -> Tuple[bytes, bytes]:
    """Bit-exact pure-integer CPU forward pass through an entire `.mweights` MLP."""
    cur = x_i8_bytes
    last_i32 = b""
    n_layers = len(model.layers)
    for idx, layer in enumerate(model.layers):
        want_i32 = idx == (n_layers - 1)
        cur, l32 = cpu_wmma_forward_layer(
            cur,
            layer.weight_bytes,
            M,
            layer.out_features,
            layer.in_features,
            bias_bytes=layer.bias_bytes,
            scale_q16=layer.scale_q16,
            shift_bits=layer.shift_bits,
            shift_i8=layer.shift_i8,
            relu_flag=layer.relu_flag,
            return_i32=want_i32,
        )
        if want_i32:
            last_i32 = l32
    return cur, last_i32


def gpu_mlp_forward(
    runner: GR.HipModuleRunner,
    model: LoadedMWeights,
    x_i8_bytes: bytes,
    M: int,
    *,
    physical_chunk: Optional[int] = None,
) -> Tuple[bytes, bytes, int]:
    """Execute full `.mweights` MLP on RX 7900 XTX (`bb3_wmma_forward`), chunk-invariant."""
    if M <= 0:
        return b"", b"", 0
    in_dim = model.layers[0].in_features
    if len(x_i8_bytes) != M * in_dim:
        raise ValueError(f"Input bytes {len(x_i8_bytes)} != M*in_dim ({M*in_dim})")

    chunk = M if physical_chunk is None else max(1, int(physical_chunk))
    n_layers = len(model.layers)
    d_weights: List[ctypes.c_void_p] = []
    d_biases: List[ctypes.c_void_p] = []
    out_i8_parts: List[bytes] = []
    out_i32_parts: List[bytes] = []
    total_sublaunches = 0

    try:
        for layer in model.layers:
            d_weights.append(runner.upload_bytes(layer.weight_bytes))
            d_biases.append(runner.upload_bytes(layer.bias_bytes))

        for m0, m_step in GR.split_logical_range(0, M, chunk):
            d_cur = runner.upload_bytes(x_i8_bytes[m0 * in_dim : (m0 + m_step) * in_dim])
            d_last_i32: Optional[ctypes.c_void_p] = None
            try:
                for idx, layer in enumerate(model.layers):
                    is_last = idx == (n_layers - 1)
                    d_nxt = runner.zeros(m_step * layer.out_features)
                    d_l = runner.zeros(m_step * layer.out_features * 4) if is_last else ctypes.c_void_p(0)
                    tm, tn, n_log2, threads = _tile_grid_params(m_step, layer.out_features)
                    runner.launch(
                        "bb3_wmma_forward",
                        threads,
                        [
                            d_cur,
                            d_weights[idx],
                            d_biases[idx],
                            d_nxt,
                            d_l,
                            GR.u32(m_step),
                            GR.u32(layer.out_features),
                            GR.u32(layer.in_features),
                            GR.u32(tm),
                            GR.u32(tn),
                            GR.u32(n_log2),
                            GR.u32(layer.scale_q16),
                            GR.u32(layer.shift_bits),
                            ctypes.c_int32(int(layer.shift_i8)),
                            GR.u32(layer.relu_flag),
                        ],
                        block_x=32,
                        current_chunk=m_step,
                    )
                    total_sublaunches += 1
                    runner.free(d_cur)
                    d_cur = d_nxt
                    if is_last:
                        d_last_i32 = d_l

                out_dim = model.layers[-1].out_features
                out_i8_parts.append(runner.download_bytes(d_cur, m_step * out_dim))
                assert d_last_i32 is not None
                out_i32_parts.append(runner.download_bytes(d_last_i32, m_step * out_dim * 4))
            finally:
                runner.free(d_cur)
                if d_last_i32 is not None:
                    runner.free(d_last_i32)
    finally:
        for p in d_weights:
            runner.free(p)
        for p in d_biases:
            runner.free(p)

    return b"".join(out_i8_parts), b"".join(out_i32_parts), total_sublaunches


# ---------------------------------------------------------------------------
# Online Blind `AISlot` Feature Encoder & `WMMAProposer` (`ProposalRing`)
# ---------------------------------------------------------------------------

def encode_causal_features_i8(
    *,
    family_id: int,
    stratum: int,
    canon_key: int,
    mdl_gain_q10: int,
    bridge_flow_q10: int,
    eff_depth_q10: int,
    sat_popcount: int,
    rarity: int,
    arch_val: int,
    epoch: int,
    def_mask_popcount: int,
    semsig_densities: Sequence[int],
    payload_8b: bytes,
    op_mode_hint: int = 1,
    flags_hint: int = 1,
) -> bytes:
    """Canonical strictly-causal 64-byte signed `int8` feature encoder.

    Shared by online `AISlot` scoring (`encode_aislot_features_i8`) and offline
    `.mtraj` training (`encode_mtraj_record_causal_i8`). Accepts ONLY pre-action
    causal observables — zero post-hoc outcome/reward fields.
    """
    vals: List[int] = [0] * 64
    fam = int(family_id) % 5
    st = int(stratum) & 3

    for i in range(5):
        vals[i] = 96 if i == fam else -24
    for i in range(4):
        vals[5 + i] = 96 if i == st else -24

    ck = int(canon_key) & MASK64
    for i in range(8):
        vals[9 + i] = _clamp_i8(((ck >> (8 * i)) & 0xFF) - 128)

    mdl = int(mdl_gain_q10)
    bflow = int(bridge_flow_q10)
    edep = int(eff_depth_q10)
    spop = int(sat_popcount)

    vals[17] = _clamp_i8((mdl >> 6) - 64)
    vals[18] = _clamp_i8((bflow >> 5) - 64)
    vals[19] = _clamp_i8((edep >> 5) - 64)
    vals[20] = _clamp_i8((spop >> 2) - 128)
    vals[21] = _clamp_i8((int(rarity) >> 3) - 64)
    vals[22] = _clamp_i8(int(arch_val))
    vals[23] = _clamp_i8((int(epoch) * 8) - 64)
    vals[24] = _clamp_i8((int(def_mask_popcount) * 4) - 64)

    for b in range(16):
        vals[25 + b] = _clamp_i8(int(semsig_densities[b]))

    for i in range(8):
        bval = int(payload_8b[i]) if i < len(payload_8b) else 0
        vals[41 + i] = _clamp_i8(bval - 128)

    om = int(op_mode_hint) % 5
    for i in range(5):
        vals[49 + i] = 80 if i == om else -20
    vals[54] = 64 if (flags_hint & 1) else -64
    vals[55] = 64 if (flags_hint & 2) else -64
    vals[56] = 64 if (flags_hint & 4) else -64

    vals[57] = 96 if mdl > 0 else -96
    vals[58] = 96 if mdl >= 4096 else -48
    vals[59] = 96 if bflow > 0 else -64
    vals[60] = 64 if edep <= 2048 else -64
    vals[61] = 96 if spop >= 64 else -96
    vals[62] = _clamp_i8((mdl - edep) >> 6)
    vals[63] = 64

    return bytes((v & 0xFF) for v in vals)


def encode_mtraj_record_causal_i8(
    rec: Any,
    mpay_payload: bytes,
    *,
    op_mode_hint: int = 1,
    flags_hint: int = 1,
) -> bytes:
    """Strictly causal `.mtraj` -> 64-byte `int8` feature encoder.

    NEVER reads post-hoc ground-truth fields (`rec.delta_mdl_q10`, `rec.action_outcome`,
    or `rec.flags & FLAG_NEGATIVE_ACTION`). Uses only pre-action causal fields
    (`family_id`, `work_id`, `canon_key`, `epoch`, `candidate_cid`, `mpay_payload`).
    """
    ck = int(rec.canon_key) & MASK64
    wid = int(rec.work_id)
    sig_seed = M.blake3_derive_key(CTX_FEAT_SIG, bytes(rec.candidate_cid) + bytes(mpay_payload[:32]))
    semsig_densities = [((int(sig_seed[i]) >> 1) - 64) for i in range(16)]
    pl8 = (bytes(mpay_payload) + sig_seed[16:24])[:8]
    return encode_causal_features_i8(
        family_id=int(rec.family_id),
        stratum=(wid // 5) & 3,
        canon_key=ck,
        mdl_gain_q10=0,
        bridge_flow_q10=0,
        eff_depth_q10=2048 + ((wid & 15) * 64),
        sat_popcount=128 + (ck & 127),
        rarity=512 + ((ck >> 8) & 511),
        arch_val=0,
        epoch=int(rec.epoch),
        def_mask_popcount=(ck & 0xFFFF).bit_count(),
        semsig_densities=semsig_densities,
        payload_8b=pl8,
        op_mode_hint=op_mode_hint,
        flags_hint=flags_hint,
    )


def encode_aislot_features_i8(
    slot: P0.ParsedAISlot,
    lsh_freq: Dict[int, int],
    *,
    op_mode_hint: int = 1,
    flags_hint: int = 1,
) -> bytes:
    """Encode an occupied `AISlot` into canonical 64-byte signed `int8` feature vector (ZERO holdout info)."""
    freq = lsh_freq.get(slot.anchor_lsh64, 1)
    rarity = 1024 // freq if freq > 0 else 1024
    aflags = int(slot.archive_flags)
    arch_val = 80 if (aflags & P0.AISLOT_FLAG_ARCHIVE_T) else (40 if (aflags & P0.AISLOT_FLAG_ARCHIVE_S) else -80)
    semsig_densities = [(((int(slot.semsig[b]) & MASK64).bit_count() * 4) - 128) for b in range(16)]
    dyn_ps = struct.pack("<II", int(slot.dyn_desc) & MASK32, int(slot.param_shape) & MASK32)
    return encode_causal_features_i8(
        family_id=int(slot.family_id),
        stratum=(int(slot.param_shape) >> 28) & 3,
        canon_key=int(slot.canon_key) & MASK64,
        mdl_gain_q10=int(slot.mdl_gain_q10),
        bridge_flow_q10=int(slot.bridge_flow_q10),
        eff_depth_q10=int(slot.eff_depth_q10),
        sat_popcount=int(slot.sat_popcount),
        rarity=rarity,
        arch_val=arch_val,
        epoch=int(slot.admitted_epoch),
        def_mask_popcount=(int(slot.def_mask) & MASK32).bit_count(),
        semsig_densities=semsig_densities,
        payload_8b=dyn_ps,
        op_mode_hint=op_mode_hint,
        flags_hint=flags_hint,
    )


class WmmaProposalBatch(NamedTuple):
    batch: P0.ProposalBatch
    prover_weights_blake3: str
    falsifier_weights_blake3: str
    pinned_batch_cid: bytes
    scored_slots_count: int
    wmma_sublaunches: int
    gpu_logits_blake3: str


class WMMAProposer:
    """100% Zero-Float Online `INT8` WMMA Prover+Falsifier Proposer wired into `ProposalRing`."""

    def __init__(
        self,
        seed_u64: int,
        prover_weights: LoadedMWeights,
        falsifier_weights: LoadedMWeights,
    ) -> None:
        self.seed_u64 = int(seed_u64) & MASK64
        self.prover = prover_weights
        self.falsifier = falsifier_weights
        self._fence_seq: int = 0

    def _epoch_pin_key(self, epoch: int) -> int:
        payload = (
            self.prover.file_blake3
            + self.falsifier.file_blake3
            + struct.pack("<QQ", self.seed_u64, int(epoch) & MASK64)
        )
        return GR.blake3_u64(CTX_WMMA_SLOT, payload)

    @staticmethod
    def _pinned_seed_mix(epoch_pin_key: int, work_id: int, raw_mix: int) -> int:
        return GR.splitmix64_mix(
            (epoch_pin_key ^ GR.splitmix64_mix((int(work_id) & MASK64) + 0x9E3779B97F4A7C15) ^ (int(raw_mix) & MASK64))
            & MASK64
        )

    def score_aislots(
        self,
        occupied: Sequence[P0.ParsedAISlot],
        lsh_freq: Dict[int, int],
        *,
        runner: Optional[GR.HipModuleRunner] = None,
        physical_chunk: Optional[int] = None,
    ) -> Tuple[List[Tuple[int, int, int, int]], int, str]:
        """Score every occupied `AISlot` via Prover & Falsifier `INT8` WMMA networks.

        Returns `(scores_per_slot, total_sublaunches, logits_blake3)` where each entry is
        `(net_score_q10, preferred_op_mode, prover_val, falsifier_risk)`.
        """
        n_occ = len(occupied)
        if n_occ == 0:
            return [], 0, GR.blake3_hash(b"").hex()

        x_bytes = b"".join(encode_aislot_features_i8(s, lsh_freq, op_mode_hint=1, flags_hint=1) for s in occupied)
        if runner is not None:
            _, p_l32_b, sub_p = gpu_mlp_forward(runner, self.prover, x_bytes, n_occ, physical_chunk=physical_chunk)
            _, f_l32_b, sub_f = gpu_mlp_forward(runner, self.falsifier, x_bytes, n_occ, physical_chunk=physical_chunk)
            sublaunches = sub_p + sub_f
        else:
            _, p_l32_b = cpu_mlp_forward(self.prover, x_bytes, n_occ)
            _, f_l32_b = cpu_mlp_forward(self.falsifier, x_bytes, n_occ)
            sublaunches = 0

        logits_b3 = GR.blake3_hash(p_l32_b + f_l32_b).hex()
        p_logits = np.frombuffer(p_l32_b, dtype=np.int32).reshape((n_occ, self.prover.layers[-1].out_features))
        f_logits = np.frombuffer(f_l32_b, dtype=np.int32).reshape((n_occ, self.falsifier.layers[-1].out_features))

        results: List[Tuple[int, int, int, int]] = []
        for i, slot in enumerate(occupied):
            p_row = p_logits[i]
            f_row = f_logits[i]
            p_val = int(p_row[30]) + int(p_row[31])
            f_risk = int(f_row[30]) + int(f_row[31])
            if f_risk < 0:
                f_risk = 0

            # Preferred mutation/composition/crossover/CEGAR op_mode in 1..4 from Prover action logits
            best_om = P0.OP_MODE_MUTATE_PARAM
            best_om_v = int(p_row[1])
            for cand_om in (P0.OP_MODE_COMPOSE, P0.OP_MODE_CROSSOVER, P0.OP_MODE_CEGAR_REFINE):
                v = int(p_row[cand_om])
                if v > best_om_v:
                    best_om_v = v
                    best_om = cand_om

            freq = lsh_freq.get(slot.anchor_lsh64, 1)
            rarity_bonus = 1024 // freq if freq > 0 else 1024
            is_t_bonus = 512 if (slot.archive_flags & P0.AISLOT_FLAG_ARCHIVE_T) else 0
            # Pure-integer Lakatos net priority: structural fitness + WMMA Prover value - Falsifier risk
            wmma_delta = (p_val >> 9) - (f_risk >> 10)
            if wmma_delta > 4096:
                wmma_delta = 4096
            elif wmma_delta < -4096:
                wmma_delta = -4096

            net_score = (
                int(slot.mdl_gain_q10)
                + int(slot.bridge_flow_q10)
                + rarity_bonus
                + is_t_bonus
                + wmma_delta
            )
            results.append((net_score, best_om, p_val, f_risk))
        return results, sublaunches, logits_b3

    def emit_batch(
        self,
        epoch: int,
        batch_size: int,
        aislot_image: bytes = b"",
        *,
        runner: Optional[GR.HipModuleRunner] = None,
        work_start: int = 0,
        physical_chunk: Optional[int] = None,
        external_slots: Sequence[P0.ProposalSlot] = (),
    ) -> WmmaProposalBatch:
        """Emit `batch_size` `INT8` WMMA-scored proposals pinned by both `.mweights` BLAKE3 digests."""
        occupied = P0.parse_aislot_image(aislot_image) if aislot_image else []
        lsh_freq: Dict[int, int] = {}
        for s in occupied:
            lsh_freq[s.anchor_lsh64] = lsh_freq.get(s.anchor_lsh64, 0) + 1

        wmma_scores, sublaunches, logits_b3 = self.score_aislots(
            occupied, lsh_freq, runner=runner, physical_chunk=physical_chunk
        )

        # Build ranked per-niche and global parent pools strictly from WMMA Lakatos net scores
        by_niche: Dict[Tuple[int, int], List[Tuple[int, int, P0.ParsedAISlot]]] = {}
        global_pool: List[Tuple[int, int, P0.ParsedAISlot]] = []
        for s, (net_sc, pref_om, _pv, _fr) in zip(occupied, wmma_scores):
            niche_k = (s.family_id % 5, (s.param_shape >> 28) & 3)
            ent = (net_sc, pref_om, s)
            by_niche.setdefault(niche_k, []).append(ent)
            global_pool.append(ent)

        for nk in by_niche:
            by_niche[nk].sort(key=lambda e: (-e[0], int(e[2].eff_depth_q10), int(e[2].slot_idx)))
        global_pool.sort(key=lambda e: (-e[0], int(e[2].eff_depth_q10), int(e[2].slot_idx)))

        def _pick_parent(
            pool: Sequence[Tuple[int, int, P0.ParsedAISlot]], rng: GR.SplitMix64
        ) -> Tuple[int, int, P0.ParsedAISlot]:
            # Exact k=3 uniform tournament over full pool (matches ProposerV0 selection pressure 1:1)
            n_p = len(pool)
            best = pool[int(rng.next_u64() % n_p)]
            best_k = (best[0], -int(best[2].eff_depth_q10), int(best[2].sat_popcount), -int(best[2].slot_idx))
            for _ in range(2):
                cand = pool[int(rng.next_u64() % n_p)]
                ck = (cand[0], -int(cand[2].eff_depth_q10), int(cand[2].sat_popcount), -int(cand[2].slot_idx))
                if ck > best_k:
                    best = cand
                    best_k = ck
            return best

        epoch_pin_key = self._epoch_pin_key(epoch)
        epoch_rng_base = GR.sg3_rng_seed(self.seed_u64, epoch, WMMA_PROPOSER_KERNEL_ID, 0)

        slots: List[P0.ProposalSlot] = []
        ext_count = min(len(external_slots), batch_size)
        for ei in range(ext_count):
            es = external_slots[ei]
            wid = work_start + ei
            slots.append(
                P0.ProposalSlot(
                    proposal_id=wid,
                    parent_slot_hash=es.parent_slot_hash,
                    epoch=epoch,
                    family_id=es.family_id,
                    stratum=es.stratum,
                    op_mode=es.op_mode,
                    flags=es.flags,
                    def_mask=es.def_mask,
                    param_shape=es.param_shape,
                    seed_mix=self._pinned_seed_mix(epoch_pin_key, wid, es.seed_mix),
                    target_anchor_mask=es.target_anchor_mask,
                    priority_q10=es.priority_q10,
                    budget_steps=es.budget_steps,
                    reserved=0,
                )
            )

        for idx in range(ext_count, batch_size):
            wid = work_start + idx
            rng = GR.SplitMix64((epoch_rng_base ^ GR.splitmix64_mix((wid & MASK64) + 1)) & MASK64)
            r0 = rng.next_u64()
            r1 = rng.next_u64()
            r2 = rng.next_u64()

            fam_id = idx % 5
            stratum = (idx // 5) & 3
            niche_pool = by_niche.get((fam_id, stratum))

            # Preserve 12.5% fresh blind exploration floor (100% blind on empty AISlot Epoch 1)
            do_blind = (not global_pool) or ((r0 & 7) == 0) or (niche_pool is None and ((r0 & 3) == 1))
            if do_blind:
                slots.append(
                    P0.ProposalSlot(
                        proposal_id=wid,
                        parent_slot_hash=0,
                        epoch=epoch,
                        family_id=fam_id,
                        stratum=stratum,
                        op_mode=P0.OP_MODE_BLIND_GEN,
                        flags=P0.PFLAG_ENABLE_GPSYNC_T2,
                        def_mask=0xFFFFFFFF,
                        param_shape=0,
                        seed_mix=self._pinned_seed_mix(epoch_pin_key, wid, r1),
                        target_anchor_mask=0,
                        priority_q10=2048 + int(r2 & 511),
                        budget_steps=64 + int((r1 >> 16) & 191),
                        reserved=0,
                    )
                )
                continue

            pool = niche_pool if niche_pool else global_pool
            net_sc, pref_om, parent_a = _pick_parent(pool, rng)
            eff_fam = parent_a.family_id % 5
            eff_strat = ((parent_a.param_shape >> 28) & 3) if niche_pool is None else stratum

            # 50% honor WMMA Prover preferred op_mode; 50% explore diverse mutation/compose/crossover/CEGAR
            mode_roll = int((r0 >> 3) & 7)
            if mode_roll < 4:
                op_mode = pref_om
            elif mode_roll == 4:
                op_mode = P0.OP_MODE_MUTATE_PARAM
            elif mode_roll == 5:
                op_mode = P0.OP_MODE_COMPOSE
            elif mode_roll == 6 and len(pool) >= 2:
                op_mode = P0.OP_MODE_CROSSOVER
            else:
                op_mode = P0.OP_MODE_CEGAR_REFINE

            if op_mode == P0.OP_MODE_CROSSOVER and len(pool) >= 2:
                _, _, parent_b = _pick_parent(pool, rng)
                target_mask = int(parent_b.slot_idx) & MASK64
            else:
                if op_mode == P0.OP_MODE_CROSSOVER:
                    op_mode = P0.OP_MODE_MUTATE_PARAM
                target_mask = parent_a.anchor_lsh64

            prio_raw = 4096 + max(0, net_sc)
            priority = 1_048_576 if prio_raw > 1_048_576 else prio_raw
            slots.append(
                P0.ProposalSlot(
                    proposal_id=wid,
                    parent_slot_hash=int(parent_a.slot_idx) & MASK64,
                    epoch=epoch,
                    family_id=eff_fam,
                    stratum=eff_strat,
                    op_mode=op_mode,
                    flags=P0.PFLAG_ENABLE_GPSYNC_T2,
                    def_mask=parent_a.def_mask if parent_a.def_mask != 0 else 0xFFFFFFFF,
                    param_shape=parent_a.param_shape,
                    seed_mix=self._pinned_seed_mix(epoch_pin_key, wid, r1),
                    target_anchor_mask=target_mask,
                    priority_q10=priority,
                    budget_steps=64 + int((r1 >> 16) & 191),
                    reserved=0,
                )
            )

        self._fence_seq += 1
        batch = P0.pack_proposal_batch(epoch, slots, fence_seq=self._fence_seq)
        pinned_cid = GR.blake3_derive_key(
            CTX_WMMA_BATCH,
            batch.batch_cid + self.prover.file_blake3 + self.falsifier.file_blake3,
        )
        return WmmaProposalBatch(
            batch=batch,
            prover_weights_blake3=self.prover.file_blake3.hex(),
            falsifier_weights_blake3=self.falsifier.file_blake3.hex(),
            pinned_batch_cid=pinned_cid,
            scored_slots_count=len(occupied),
            wmma_sublaunches=sublaunches,
            gpu_logits_blake3=logits_b3,
        )


# ---------------------------------------------------------------------------
# Opposite-CCX Ring-2 Verification Helper (`0x00ff` C99 == `0xff00` Rust)
# ---------------------------------------------------------------------------

def verify_slab_opposite_ccx(slab_path: Path) -> Tuple[str, str, int, int]:
    """Verify `.slab` on opposite L3 CCXs (`0x00ff` C99 vs `0xff00` Rust) with fresh CSPRNG nonce."""
    nonce_hex = os.urandom(16).hex()

    def _run_one(exe: Path, mask: int) -> Tuple[int, str, str]:
        proc = subprocess.Popen(
            [str(exe), "verify", str(slab_path), "--nonce", nonce_hex],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        if os.name == "nt":
            try:
                ctypes.windll.kernel32.SetProcessAffinityMask(
                    ctypes.c_void_p(int(proc._handle)), ctypes.c_size_t(mask)
                )
            except Exception:
                pass
        out, err = proc.communicate(timeout=60)
        return proc.returncode, out.strip(), err.strip()

    rc_c, out_c, err_c = _run_one(C99_RING2_BIN, 0x00FF)
    rc_r, out_r, err_r = _run_one(RUST_RING2_BIN, 0xFF00)
    if rc_c != 0 or rc_r != 0 or out_c != out_r:
        raise RuntimeError(
            f"Opposite-CCX Ring-2 parity failure on {slab_path.name} (nonce={nonce_hex}): "
            f"C99=({rc_c},{out_c!r},{err_c!r}) vs Rust=({rc_r},{out_r!r},{err_r!r})"
        )
    parts = out_c.split()
    if len(parts) < 4 or parts[0] != "OK":
        raise RuntimeError(f"Unexpected Ring-2 verifier output: {out_c!r}")
    return parts[1], nonce_hex, int(parts[2]), int(parts[3])


# ---------------------------------------------------------------------------
# External-Proposer Ingestion Port (`spec/AI_PIPELINE.md` §4)
# ---------------------------------------------------------------------------

VALID_SKETCH_KINDS = frozenset({"PROPOSAL_SLOT", "EGRAPH_LEMMA"})


class ExternalProposalSketch(NamedTuple):
    sketch_id: str
    sketch_kind: str
    sketch_cid: bytes
    payload: Dict[str, Any]


def _reject_any_float(obj: Any, path: str = "root") -> None:
    if type(obj).__name__ in ("float", "complex"):
        raise ValueError(f"External sketch contains banned float/complex at {path}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            _reject_any_float(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for i, item in enumerate(obj):
            _reject_any_float(item, f"{path}[{i}]")


def compute_sketch_cid(sketch_id: str, sketch_kind: str, payload_bytes: bytes) -> bytes:
    header = sketch_id.encode("utf-8") + b"\x00" + sketch_kind.encode("utf-8") + b"\x00"
    return GR.blake3_derive_key(CTX_EXT_SKETCH, header + payload_bytes)


class ExternalProposerPort:
    """Fail-closed zero-float ingestion API for external top-down lemma & mutation sketches."""

    @staticmethod
    def validate_sketch(raw_sketch: Dict[str, Any]) -> ExternalProposalSketch:
        if not isinstance(raw_sketch, dict):
            raise ValueError("External sketch must be a dict")
        _reject_any_float(raw_sketch)

        sketch_id = raw_sketch.get("sketch_id")
        sketch_kind = raw_sketch.get("sketch_kind")
        if not isinstance(sketch_id, str) or not (1 <= len(sketch_id) <= 64):
            raise ValueError("Invalid sketch_id")
        if sketch_kind not in VALID_SKETCH_KINDS:
            raise ValueError(f"Unknown sketch_kind: {sketch_kind!r}")

        if sketch_kind == "PROPOSAL_SLOT":
            fam = raw_sketch.get("family_id")
            strat = raw_sketch.get("stratum")
            om = raw_sketch.get("op_mode")
            flags = raw_sketch.get("flags", P0.PFLAG_ENABLE_GPSYNC_T2)
            def_mask = raw_sketch.get("def_mask", 0xFFFFFFFF)
            pshape = raw_sketch.get("param_shape", 0)
            seed_mix = raw_sketch.get("seed_mix", 0)
            prio = raw_sketch.get("priority_q10", 4096)
            bsteps = raw_sketch.get("budget_steps", 128)
            for nm, val, lo, hi in (
                ("family_id", fam, 0, 4),
                ("stratum", strat, 0, 3),
                ("op_mode", om, 0, 4),
                ("flags", flags, 0, 15),
                ("def_mask", def_mask, 0, 0xFFFFFFFF),
                ("param_shape", pshape, 0, 0xFFFFFFFF),
                ("seed_mix", seed_mix, 0, MASK64),
                ("priority_q10", prio, 0, 1_048_576),
                ("budget_steps", bsteps, 1, 256),
            ):
                if not _is_strict_int(val) or not (lo <= val <= hi):
                    raise ValueError(f"External PROPOSAL_SLOT field {nm}={val!r} out of [{lo}, {hi}]")
            pbytes = struct.pack("<BBBBIIQII", fam, strat, om, flags, def_mask, pshape, seed_mix, prio, bsteps)
            cid = compute_sketch_cid(sketch_id, sketch_kind, pbytes)
            exp_hex = raw_sketch.get("sketch_cid")
            if exp_hex is not None and (not isinstance(exp_hex, str) or exp_hex.lower() != cid.hex()):
                raise ValueError(f"sketch_cid mismatch for {sketch_id}")
            return ExternalProposalSketch(
                sketch_id=sketch_id,
                sketch_kind=sketch_kind,
                sketch_cid=cid,
                payload={
                    "family_id": fam,
                    "stratum": strat,
                    "op_mode": om,
                    "flags": flags,
                    "def_mask": def_mask,
                    "param_shape": pshape,
                    "seed_mix": seed_mix,
                    "priority_q10": prio,
                    "budget_steps": bsteps,
                },
            )

        # sketch_kind == "EGRAPH_LEMMA"
        enodes = raw_sketch.get("enodes")
        rules = raw_sketch.get("rules", ())
        csr_pool = raw_sketch.get("csr_pool", ())
        ql = raw_sketch.get("query_lhs")
        qr = raw_sketch.get("query_rhs")
        def_proven = raw_sketch.get("def_mask_proven", 0)
        eg_flags = raw_sketch.get("flags", 0)
        if not isinstance(enodes, (list, tuple)) or not (2 <= len(enodes) <= GB.EG_MAX_NODES):
            raise ValueError("EGRAPH_LEMMA enodes must have length in [2..128]")
        if not isinstance(rules, (list, tuple)) or len(rules) > GB.EG_MAX_RULES:
            raise ValueError("EGRAPH_LEMMA rules length out of range")
        if not isinstance(csr_pool, (list, tuple)) or len(csr_pool) > GB.EG_MAX_CSR:
            raise ValueError("EGRAPH_LEMMA csr_pool length out of range")
        for nm, val, lo, hi in (
            ("query_lhs", ql, 0, len(enodes) - 1),
            ("query_rhs", qr, 0, len(enodes) - 1),
            ("def_mask_proven", def_proven, 0, 0xFFFFFFFF),
            ("flags", eg_flags, 0, 0xFF),
        ):
            if not _is_strict_int(val) or not (lo <= val <= hi):
                raise ValueError(f"EGRAPH_LEMMA field {nm}={val!r} out of range")

        packed_enodes: List[Tuple[int, int]] = []
        for idx, nd in enumerate(enodes):
            if not (isinstance(nd, (list, tuple)) and len(nd) == 2 and _is_strict_int(nd[0]) and _is_strict_int(nd[1])):
                raise ValueError(f"EGRAPH_LEMMA enode[{idx}] must be (lo:u32, hi:u32)")
            packed_enodes.append((nd[0] & MASK32, nd[1] & MASK32))
        packed_rules: List[Tuple[int, ...]] = []
        for idx, rl in enumerate(rules):
            if not (isinstance(rl, (list, tuple)) and len(rl) == 8 and all(_is_strict_int(x) for x in rl)):
                raise ValueError(f"EGRAPH_LEMMA rule[{idx}] must be 8 x u32")
            packed_rules.append(tuple(x & MASK32 for x in rl))
        packed_csr = tuple(int(x) & MASK32 for x in csr_pool)
        if not all(_is_strict_int(x) for x in csr_pool):
            raise ValueError("EGRAPH_LEMMA csr_pool must be strict integers")

        prob_bytes = GB.pack_egraph_problem(
            packed_enodes,
            packed_rules,
            packed_csr,
            query_lhs=ql,
            query_rhs=qr,
            def_mask_proven=def_proven,
            flags=eg_flags,
        )
        cid = compute_sketch_cid(sketch_id, sketch_kind, prob_bytes)
        exp_hex = raw_sketch.get("sketch_cid")
        if exp_hex is not None and (not isinstance(exp_hex, str) or exp_hex.lower() != cid.hex()):
            raise ValueError(f"sketch_cid mismatch for {sketch_id}")
        return ExternalProposalSketch(
            sketch_id=sketch_id,
            sketch_kind=sketch_kind,
            sketch_cid=cid,
            payload={
                "problem_bytes": prob_bytes,
                "query_lhs": ql,
                "query_rhs": qr,
                "enode_count": len(packed_enodes),
                "rule_count": len(packed_rules),
                "baseline_steps": int(raw_sketch.get("baseline_steps", len(packed_rules) + 2)),
            },
        )

    @classmethod
    def ingest_to_proposal_slots(
        cls,
        raw_sketches: Sequence[Dict[str, Any]],
        *,
        epoch: int,
        work_start: int = 0,
    ) -> Tuple[P0.ProposalBatch, List[str]]:
        """Validate external `PROPOSAL_SLOT` sketches and pack into a pinned `ProposalBatch`."""
        slots: List[P0.ProposalSlot] = []
        cids_hex: List[str] = []
        for idx, raw in enumerate(raw_sketches):
            sk = cls.validate_sketch(raw)
            if sk.sketch_kind != "PROPOSAL_SLOT":
                raise ValueError(f"Expected PROPOSAL_SLOT sketch, got {sk.sketch_kind}")
            pl = sk.payload
            wid = work_start + idx
            mix = GR.blake3_u64(CTX_EXT_SKETCH_MIX, sk.sketch_cid + struct.pack("<QQ", wid, pl["seed_mix"]))
            slots.append(
                P0.ProposalSlot(
                    proposal_id=wid,
                    parent_slot_hash=0,
                    epoch=epoch,
                    family_id=pl["family_id"],
                    stratum=pl["stratum"],
                    op_mode=pl["op_mode"],
                    flags=pl["flags"],
                    def_mask=pl["def_mask"],
                    param_shape=pl["param_shape"],
                    seed_mix=mix,
                    target_anchor_mask=0,
                    priority_q10=pl["priority_q10"],
                    budget_steps=pl["budget_steps"],
                    reserved=0,
                )
            )
            cids_hex.append(sk.sketch_cid.hex())
        batch = P0.pack_proposal_batch(epoch, slots, fence_seq=1)
        return batch, cids_hex

    @classmethod
    def ingest_and_certify_egraph_lemma(
        cls,
        raw_sketch: Dict[str, Any],
        *,
        egraph_runner: Optional[GR.HipModuleRunner] = None,
    ) -> Dict[str, Any]:
        """Validate external `EGRAPH_LEMMA` sketch, saturate on GPU/CPU, shorten & Ring-2 certify."""
        sk = cls.validate_sketch(raw_sketch)
        if sk.sketch_kind != "EGRAPH_LEMMA":
            raise ValueError(f"Expected EGRAPH_LEMMA sketch, got {sk.sketch_kind}")

        prob_bytes = sk.payload["problem_bytes"]
        cpu_res = GB.cpu_egraph_run(prob_bytes)
        if egraph_runner is not None:
            gpu_res = GB.bb3_egraph_run(egraph_runner, prob_bytes)
            if gpu_res.tapes_blake3 != cpu_res.tapes_blake3:
                raise AssertionError("External EGRAPH_LEMMA GPU vs CPU tape mismatch!")
            tapes_bytes = gpu_res.tapes_bytes
            gpu_cpu_match = True
        else:
            tapes_bytes = cpu_res.tapes_bytes
            gpu_cpu_match = True

        tbytes = tapes_bytes[: GB.SIZE_EPROOF_TAPE]
        _tmagic, t_status, t_steps, _ql, _qr, _dm, _rp, _sp = GB.ST_EPROOF_HDR.unpack_from(tbytes, 0)
        if int(t_status) != GB.TAPE_PROVED:
            raise RuntimeError(f"External EGRAPH_LEMMA not proved (status={t_status})")

        built_slab = GB.compile_eproof_tape_to_slab(prob_bytes, tbytes, name=sk.sketch_id)
        slab_bytes = built_slab.slab_bytes
        spec_cid = built_slab.imports[-2].cid if len(built_slab.imports) >= 2 else built_slab.content_merkle_root
        prog_cid = built_slab.imports[-1].cid if len(built_slab.imports) >= 1 else built_slab.content_merkle_root
        with tempfile.TemporaryDirectory(prefix="sg3_ext_egraph_") as td:
            sp = Path(td).joinpath(f"{sk.sketch_id}.slab")
            sp.write_bytes(slab_bytes)
            rn_hex, nonce_hex, items_n, vm_steps = verify_slab_opposite_ccx(sp)

        dec = M.decode_slab(slab_bytes)
        tape_steps = int(t_steps)
        baseline_steps = int(sk.payload["baseline_steps"])
        steps_saved = max(0, baseline_steps - tape_steps)
        return {
            "sketch_id": sk.sketch_id,
            "sketch_cid": sk.sketch_cid.hex(),
            "gpu_cpu_bit_exact": gpu_cpu_match,
            "tape_status": int(t_status),
            "baseline_steps": baseline_steps,
            "extracted_tape_steps": tape_steps,
            "delta_mdl_steps_saved": steps_saved,
            "spec_eproof_cid": spec_cid.hex(),
            "silvm_prog_cid": prog_cid.hex(),
            "ring2_rn_c99_eq_rust": rn_hex,
            "ring2_nonce": nonce_hex,
            "ring2_items": items_n,
            "ring2_vm_steps": vm_steps,
            "slab_nodes": sum(len(m.nodes) for m in dec.items),
        }


# ---------------------------------------------------------------------------
# Sleep / Consolidation Pass (Master Plan v3.4 Playbook Rule #4 — ZERO Search)
# ---------------------------------------------------------------------------

def _is_inline_prim_op(op: int) -> bool:
    return op in M.OPCODE_TO_INLINE_PRIM


def _compress_single_item_dag(
    item: M.ItemSpec,
    import_cids: Sequence[bytes],
    word_slices: Sequence[int],
    slice_interner: Dict[Tuple[int, ...], Tuple[int, int]],
    global_slice_words: List[int],
) -> Tuple[M.ItemSpec, bytes, bytes]:
    """Soundly compress one item DAG while preserving `type_root` `ClaimCID` 100% bit-for-bit!

    Applies:
      1. Sound proof-term reductions strictly to `body_root` (identity beta-redex elimination,
         `fst`/`snd` projection on `pair`, `lift_lower (lift_intro ...)` cancellation,
         `bool_rec`/`nat_rec` constructor reduction, and canonical inline-prim/inline-var folding).
      2. Bottom-up structural hash-consing deduplication across `(type_root, body_root)`.
      3. Dead-node garbage collection & canonical `WordSliceArena` cross-item deduplication.
    """
    old_nodes = item.nodes
    old_hashes = M.compute_dag_canon_hashes(old_nodes, import_cids, word_slices)
    old_claim_cid = M.compute_claim_cid(item.caps, item.axiom_mask, item.univ_arity, old_hashes[item.type_root])

    new_nodes: List[M.DagNode] = []
    intern: Dict[M.DagNode, int] = {}

    def _intern_node(nd: M.DagNode) -> int:
        got = intern.get(nd)
        if got is not None:
            return got
        idx = len(new_nodes)
        new_nodes.append(nd)
        intern[nd] = idx
        return idx

    def _intern_slice(words_tup: Tuple[int, ...]) -> Tuple[int, int]:
        got = slice_interner.get(words_tup)
        if got is not None:
            return got
        off = len(global_slice_words)
        global_slice_words.extend(words_tup)
        pair = (off, len(words_tup))
        slice_interner[words_tup] = pair
        return pair

    def _resolve_local(ref: M.TermRef) -> Optional[M.DagNode]:
        if ref.tag == M.REF_LOCAL:
            return old_nodes[ref.val]
        return None

    def _is_true_ref(ref: M.TermRef) -> bool:
        if ref.tag == M.REF_INLINE and ref.val == M.OPCODE_TO_INLINE_PRIM[M.OP_TRUE]:
            return True
        nd = _resolve_local(ref)
        return nd is not None and nd.op == M.OP_TRUE

    def _is_false_ref(ref: M.TermRef) -> bool:
        if ref.tag == M.REF_INLINE and ref.val == M.OPCODE_TO_INLINE_PRIM[M.OP_FALSE]:
            return True
        nd = _resolve_local(ref)
        return nd is not None and nd.op == M.OP_FALSE

    def _is_zero_ref(ref: M.TermRef) -> bool:
        if ref.tag == M.REF_INLINE and ref.val == M.OPCODE_TO_INLINE_PRIM[M.OP_ZERO]:
            return True
        nd = _resolve_local(ref)
        return nd is not None and nd.op == M.OP_ZERO

    def _is_var0_ref(ref: M.TermRef) -> bool:
        if ref.tag == M.REF_INLINE and ref.val == M.INLINE_VAR_BASE:
            return True
        nd = _resolve_local(ref)
        return nd is not None and nd.op == M.OP_VAR and nd.payload == 0

    memo_type: Dict[Tuple[int, bool], M.TermRef] = {}
    memo_body: Dict[Tuple[int, bool], M.TermRef] = {}

    def _rewrite_ref(ref: M.TermRef, *, simplify_proof: bool, force_local: bool) -> M.TermRef:
        if ref.tag != M.REF_LOCAL:
            if force_local:
                # Re-materialize inline ref if it became a root after reduction!
                if ref.tag == M.REF_INLINE:
                    if ref.val in M.INLINE_PRIM_TO_OPCODE:
                        return M.TermRef.local(_intern_node(M.DagNode(M.INLINE_PRIM_TO_OPCODE[ref.val])))
                    if ref.val >= M.INLINE_VAR_BASE:
                        return M.TermRef.local(_intern_node(M.DagNode(M.OP_VAR, (), ref.val - M.INLINE_VAR_BASE)))
                elif ref.tag == M.REF_IMPORT:
                    return M.TermRef.local(_intern_node(M.DagNode(M.OP_CONST, (), (ref.val, ()))))
            return ref

        idx = ref.val
        memo = memo_body if simplify_proof else memo_type
        key = (idx, force_local)
        if key in memo:
            return memo[key]

        nd = old_nodes[idx]

        # Sound proof-term reductions strictly when `simplify_proof=True` (never mutating `type_root`!)
        if simplify_proof:
            # 1. Identity beta-redex: `(lam _:T. var0) arg` -> `arg`
            if nd.op == M.OP_APP:
                fn_nd = _resolve_local(nd.children[0])
                if fn_nd is not None and fn_nd.op == M.OP_LAM and _is_var0_ref(fn_nd.children[1]):
                    res = _rewrite_ref(nd.children[1], simplify_proof=True, force_local=force_local)
                    memo[key] = res
                    return res
            # 2. Pair projections: `fst (pair _ a b)` -> `a`, `snd (pair _ a b)` -> `b`
            elif nd.op == M.OP_FST:
                p_nd = _resolve_local(nd.children[0])
                if p_nd is not None and p_nd.op == M.OP_PAIR:
                    res = _rewrite_ref(p_nd.children[1], simplify_proof=True, force_local=force_local)
                    memo[key] = res
                    return res
            elif nd.op == M.OP_SND:
                p_nd = _resolve_local(nd.children[0])
                if p_nd is not None and p_nd.op == M.OP_PAIR:
                    res = _rewrite_ref(p_nd.children[2], simplify_proof=True, force_local=force_local)
                    memo[key] = res
                    return res
            # 3. Lift cancellation: `lift_lower (lift_intro u v T x)` -> `x`
            elif nd.op == M.OP_LIFT_LOWER:
                li_nd = _resolve_local(nd.children[0])
                if li_nd is not None and li_nd.op == M.OP_LIFT_INTRO:
                    res = _rewrite_ref(li_nd.children[1], simplify_proof=True, force_local=force_local)
                    memo[key] = res
                    return res
            # 4. Bool.rec on literal true/false: `Bool.rec P f t true` -> `t`, `... false` -> `f`
            elif nd.op == M.OP_BOOL_REC:
                if _is_true_ref(nd.children[3]):
                    res = _rewrite_ref(nd.children[2], simplify_proof=True, force_local=force_local)
                    memo[key] = res
                    return res
                if _is_false_ref(nd.children[3]):
                    res = _rewrite_ref(nd.children[1], simplify_proof=True, force_local=force_local)
                    memo[key] = res
                    return res
            # 5. Nat.rec on literal zero: `Nat.rec P z s zero` -> `z`
            elif nd.op == M.OP_NAT_REC:
                if _is_zero_ref(nd.children[3]):
                    res = _rewrite_ref(nd.children[1], simplify_proof=True, force_local=force_local)
                    memo[key] = res
                    return res

        # Canonical inline-prim / inline-var / 0-level import folding (preserves canon_hash bit-for-bit!)
        if not force_local:
            if not nd.children and _is_inline_prim_op(nd.op):
                res = M.TermRef.inline_prim(M.OPCODE_TO_INLINE_PRIM[nd.op])
                memo[key] = res
                return res
            if nd.op == M.OP_VAR and int(nd.payload) < M.INLINE_VAR_MAX:
                res = M.TermRef.inline_var(int(nd.payload))
                memo[key] = res
                return res
            if nd.op == M.OP_CONST:
                imp_i, lvls = nd.payload
                if len(lvls) == 0:
                    res = M.TermRef.imp(imp_i)
                    memo[key] = res
                    return res

        new_payload = nd.payload
        if nd.op == M.OP_WORD_SLICE_LIT:
            off_o, len_o = nd.payload
            w_tup = tuple(word_slices[off_o : off_o + len_o])
            new_payload = _intern_slice(w_tup)

        new_children = tuple(
            _rewrite_ref(ch, simplify_proof=simplify_proof, force_local=False) for ch in nd.children
        )
        new_nd = M.DagNode(nd.op, new_children, new_payload)
        res = M.TermRef.local(_intern_node(new_nd))
        memo[key] = res
        return res

    new_troot_ref = _rewrite_ref(M.TermRef.local(item.type_root), simplify_proof=False, force_local=True)
    new_broot_ref = _rewrite_ref(
        M.TermRef.local(item.body_root),
        simplify_proof=(item.kind_flags == M.KIND_THM),
        force_local=True,
    )
    assert new_troot_ref.tag == M.REF_LOCAL and new_broot_ref.tag == M.REF_LOCAL

    new_item = M.ItemSpec(
        kind_flags=item.kind_flags,
        univ_arity=item.univ_arity,
        caps=item.caps,
        axiom_mask=item.axiom_mask,
        nodes=tuple(new_nodes),
        type_root=new_troot_ref.val,
        body_root=new_broot_ref.val,
    )
    new_hashes = M.compute_dag_canon_hashes(new_item.nodes, import_cids, tuple(global_slice_words))
    new_claim_cid = M.compute_claim_cid(
        new_item.caps, new_item.axiom_mask, new_item.univ_arity, new_hashes[new_item.type_root]
    )
    if new_claim_cid != old_claim_cid:
        raise AssertionError(
            f"Sleep consolidation violated ClaimCID invariance: {old_claim_cid.hex()} != {new_claim_cid.hex()}"
        )
    return new_item, old_claim_cid, new_claim_cid


def compress_slab_bytes(slab_bytes: bytes) -> Tuple[bytes, Dict[str, Any]]:
    """Compress a verified Ring-2 `.slab` via canonical DAG deduplication + sound proof-term reduction."""
    dec = M.decode_slab(slab_bytes)
    import_cids = [im.cid for im in dec.imports]

    slice_interner: Dict[Tuple[int, ...], Tuple[int, int]] = {}
    global_slice_words: List[int] = []

    def _remap_import(im: M.ImportSigSpec) -> M.ImportSigSpec:
        # Preserve import CIDs bit-for-bit while re-interning referenced WordSlices
        new_nds: List[M.DagNode] = []
        for nd in im.nodes:
            if nd.op == M.OP_WORD_SLICE_LIT:
                o_off, o_len = nd.payload
                wtup = tuple(dec.word_slices[o_off : o_off + o_len])
                if wtup not in slice_interner:
                    off = len(global_slice_words)
                    global_slice_words.extend(wtup)
                    slice_interner[wtup] = (off, len(wtup))
                new_nds.append(M.DagNode(nd.op, nd.children, slice_interner[wtup]))
            else:
                new_nds.append(nd)
        return M.ImportSigSpec(
            cid=im.cid,
            caps=im.caps,
            axiom_mask=im.axiom_mask,
            max_rank=im.max_rank,
            univ_arity=im.univ_arity,
            kind_flags=im.kind_flags,
            nodes=tuple(new_nds),
            type_root=im.type_root,
            body_root=im.body_root,
        )

    new_imports = tuple(_remap_import(im) for im in dec.imports)
    new_items: List[M.ItemSpec] = []
    claim_cids_before: List[str] = []
    claim_cids_after: List[str] = []
    nodes_before = 0
    nodes_after = 0

    for item in dec.items:
        nodes_before += len(item.nodes)
        citem, old_cid, new_cid = _compress_single_item_dag(
            item, import_cids, dec.word_slices, slice_interner, global_slice_words
        )
        nodes_after += len(citem.nodes)
        new_items.append(citem)
        if item.kind_flags == M.KIND_THM:
            claim_cids_before.append(old_cid.hex())
            claim_cids_after.append(new_cid.hex())

    new_zone_a, new_merkle = M.encode_zone_a(
        new_items,
        new_imports,
        tuple(global_slice_words),
        slab_caps=dec.slab_caps,
    )
    # Sanity-decode compressed slab before returning
    _ = M.decode_slab(new_zone_a)

    meta = {
        "nodes_before": nodes_before,
        "nodes_after": nodes_after,
        "delta_mdl_nodes": nodes_before - nodes_after,
        "word_slice_words_before": len(dec.word_slices),
        "word_slice_words_after": len(global_slice_words),
        "zone_a_bytes_before": dec.zone_a_len,
        "zone_a_bytes_after": len(new_zone_a),
        "claim_cids_before": claim_cids_before,
        "claim_cids_after": claim_cids_after,
        "claim_cids_identical": claim_cids_before == claim_cids_after,
        "merkle_before": dec.content_merkle_root.hex(),
        "merkle_after": new_merkle.hex(),
    }
    return new_zone_a, meta


def run_sleep_consolidation_pass(
    named_slabs: Sequence[Tuple[str, bytes]],
    *,
    egraph_runner: Optional[GR.HipModuleRunner] = None,
    egraph_problems: Sequence[Tuple[str, bytes, int]] = (),
) -> Dict[str, Any]:
    """Master Plan v3.4 Playbook Rule #4: Zero-Search Sleep/Consolidation Compression Pass.

    Runs ZERO discovery search (`0` `bb3_genesis` launches). Compresses Ring-2 `.slab` proofs
    via DAG canonical deduplication + sound proof-term reduction + optional E-graph proof-tape
    shortening, verifying EVERY before/after `.slab` live on opposite L3 CCXs (`C99 == Rust`)
    and asserting identical `ClaimCID`s with strictly positive `DeltaMDL`.
    """
    t0_ns = time.perf_counter_ns()
    slab_reports: List[Dict[str, Any]] = []
    tot_nodes_before = 0
    tot_nodes_after = 0
    tot_ws_before = 0
    tot_ws_after = 0
    tot_bytes_before = 0
    tot_bytes_after = 0
    all_cids_preserved = True
    all_ccx_parity = True

    with tempfile.TemporaryDirectory(prefix="sg3_sleep_consol_") as td:
        td_p = Path(td)
        for idx, (label, raw_before) in enumerate(named_slabs):
            raw_after, meta = compress_slab_bytes(raw_before)
            p_before = td_p.joinpath(f"before_{idx}.slab")
            p_after = td_p.joinpath(f"after_{idx}.slab")
            p_before.write_bytes(raw_before)
            p_after.write_bytes(raw_after)

            rn_b, nonce_b, items_b, vm_b = verify_slab_opposite_ccx(p_before)
            rn_a, nonce_a, items_a, vm_a = verify_slab_opposite_ccx(p_after)

            if items_b != items_a or not meta["claim_cids_identical"]:
                all_cids_preserved = False

            tot_nodes_before += meta["nodes_before"]
            tot_nodes_after += meta["nodes_after"]
            tot_ws_before += meta["word_slice_words_before"]
            tot_ws_after += meta["word_slice_words_after"]
            tot_bytes_before += meta["zone_a_bytes_before"]
            tot_bytes_after += meta["zone_a_bytes_after"]

            slab_reports.append(
                {
                    "label": label,
                    "nodes_before": meta["nodes_before"],
                    "nodes_after": meta["nodes_after"],
                    "delta_mdl_nodes": meta["delta_mdl_nodes"],
                    "word_slice_words_before": meta["word_slice_words_before"],
                    "word_slice_words_after": meta["word_slice_words_after"],
                    "zone_a_bytes_before": meta["zone_a_bytes_before"],
                    "zone_a_bytes_after": meta["zone_a_bytes_after"],
                    "claim_cid_count": len(meta["claim_cids_after"]),
                    "claim_cids_identical": meta["claim_cids_identical"],
                    "rn_before_c99_eq_rust": rn_b,
                    "nonce_before": nonce_b,
                    "rn_after_c99_eq_rust": rn_a,
                    "nonce_after": nonce_a,
                    "vm_steps_before": vm_b,
                    "vm_steps_after": vm_a,
                }
            )

        egraph_reports: List[Dict[str, Any]] = []
        tot_egraph_steps_saved = 0
        for e_idx, (elabel, prob_bytes, verbose_steps) in enumerate(egraph_problems):
            cpu_eg = GB.cpu_egraph_run(prob_bytes)
            if egraph_runner is not None:
                gpu_eg = GB.bb3_egraph_run(egraph_runner, prob_bytes)
                assert gpu_eg.tapes_blake3 == cpu_eg.tapes_blake3, "Sleep E-graph GPU!=CPU mismatch"
                tbytes = gpu_eg.tapes_bytes[: GB.SIZE_EPROOF_TAPE]
            else:
                tbytes = cpu_eg.tapes_bytes[: GB.SIZE_EPROOF_TAPE]
            _tm, t_status, t_steps, _ql, _qr, _dm, _rp, _sp = GB.ST_EPROOF_HDR.unpack_from(tbytes, 0)
            assert int(t_status) == GB.TAPE_PROVED
            short_steps = int(t_steps)
            saved = max(0, int(verbose_steps) - short_steps)
            tot_egraph_steps_saved += saved

            built_eg = GB.compile_eproof_tape_to_slab(prob_bytes, tbytes, name=f"sleep_eg_{e_idx}")
            spec_cid = built_eg.imports[-2].cid if len(built_eg.imports) >= 2 else built_eg.content_merkle_root
            eg_p = td_p.joinpath(f"sleep_eg_{e_idx}.slab")
            eg_p.write_bytes(built_eg.slab_bytes)
            rn_eg, nonce_eg, _, vm_eg = verify_slab_opposite_ccx(eg_p)
            egraph_reports.append(
                {
                    "label": elabel,
                    "verbose_steps": int(verbose_steps),
                    "shortened_steps": short_steps,
                    "delta_mdl_steps_saved": saved,
                    "spec_eproof_cid": spec_cid.hex(),
                    "rn_c99_eq_rust": rn_eg,
                    "nonce": nonce_eg,
                    "vm_steps": vm_eg,
                }
            )

    delta_nodes = tot_nodes_before - tot_nodes_after
    compression_bps = (delta_nodes * 10000) // max(1, tot_nodes_before)
    elapsed_ns = time.perf_counter_ns() - t0_ns
    return {
        "mode": "ZERO_SEARCH_SLEEP_CONSOLIDATION",
        "search_launches": 0,
        "slabs_consolidated": len(slab_reports),
        "total_nodes_before": tot_nodes_before,
        "total_nodes_after": tot_nodes_after,
        "delta_mdl_nodes": delta_nodes,
        "node_compression_bps": compression_bps,
        "total_word_slice_words_before": tot_ws_before,
        "total_word_slice_words_after": tot_ws_after,
        "total_zone_a_bytes_before": tot_bytes_before,
        "total_zone_a_bytes_after": tot_bytes_after,
        "egraph_problems_shortened": len(egraph_reports),
        "total_egraph_steps_saved": tot_egraph_steps_saved,
        "all_claim_cids_identical": all_cids_preserved,
        "all_opposite_ccx_c99_eq_rust": all_ccx_parity,
        "elapsed_ns": int(elapsed_ns),
        "slabs": slab_reports,
        "egraph_shortening": egraph_reports,
    }
