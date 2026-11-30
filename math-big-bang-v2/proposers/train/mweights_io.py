"""Write-jailed MWT3 INT8_Q16 binary weight exporter & quantized inference verifier.

All outputs are strictly written beneath E:\\math-big-bang-v2\\train_out\\.
"""

from __future__ import annotations

import struct
import sys
from pathlib import Path
from typing import List, NamedTuple, Sequence, Tuple

try:
    import numpy as np
except ImportError:  # pragma: no cover
    np = None  # type: ignore[assignment]

_REPO_ROOT = Path(__file__).resolve().parent.parent.parent
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from gpu_runtime import blake3_derive_key, blake3_hash  # noqa: E402

MWEIGHTS_MAGIC: bytes = b"MWT3\x01\x00\x00\x00"
QUANT_FMT_INT8_Q16: int = 1

ACT_LINEAR_I8: int = 0
ACT_RELU_I8: int = 1
ACT_BIAS_I32: int = 2

ROLE_FLAG_PROVER: int = 0x00000100
ROLE_FLAG_FALSIFIER: int = 0x00000101

CTX_MWEIGHTS_BODY: str = "SG3:MWEIGHTS_BODY"


class QuantLayerExport(NamedTuple):
    name: str
    weight_i8: np.ndarray     # shape (N, K), dtype int8
    bias_i32: np.ndarray      # shape (N,), dtype int32
    scale_q16: int            # 1..0x7FFFFFFF
    shift_bits: int           # 0..31
    shift_i8: int             # -128..127
    relu_flag: int            # 0 or 1


def _align64(n: int) -> int:
    rem = n & 63
    return n if rem == 0 else (n + (64 - rem))


def pack_mweights_bytes(
    layers: Sequence[QuantLayerExport],
    *,
    role_flags: int,
) -> Tuple[bytes, int, str]:
    """Serialize quantized layers into canonical MWT3 binary format.

    Returns (raw_bytes, total_params, blake3_hex).
    """
    descriptors: List[bytes] = []
    payload_parts: List[bytes] = []
    cur_off = 0
    total_params = 0

    for layer in layers:
        w = np.ascontiguousarray(layer.weight_i8, dtype=np.int8)
        b = np.ascontiguousarray(layer.bias_i32, dtype=np.int32)
        if w.ndim != 2 or b.ndim != 1 or w.shape[0] != b.shape[0]:
            raise ValueError(f"Bad layer shapes for {layer.name}: W={w.shape}, b={b.shape}")
        rows, cols = int(w.shape[0]), int(w.shape[1])
        total_params += rows * cols + rows

        sc = int(layer.scale_q16)
        if not (1 <= sc <= 0x7FFFFFFF):
            raise ValueError(f"scale_q16 out of range [1..0x7FFFFFFF]: {sc}")
        sh = int(layer.shift_bits) & 31
        zp = int(layer.shift_i8)
        if not (-128 <= zp <= 127):
            raise ValueError(f"shift_i8 out of range [-128..127]: {zp}")
        act_w = ACT_RELU_I8 if layer.relu_flag else ACT_LINEAR_I8

        # 1. Weight tensor descriptor & 64-byte aligned payload
        w_bytes = w.tobytes()
        w_off = _align64(cur_off)
        if w_off > cur_off:
            payload_parts.append(b"\x00" * (w_off - cur_off))
            cur_off = w_off
        w_name = f"{layer.name}.weight".encode("ascii")[:32].ljust(32, b"\x00")
        descriptors.append(
            struct.pack(
                "<IBBbBIIQQ32s",
                sc,
                QUANT_FMT_INT8_Q16,
                sh,
                zp,
                act_w,
                rows,
                cols,
                cur_off,
                len(w_bytes),
                w_name,
            )
        )
        payload_parts.append(w_bytes)
        cur_off += len(w_bytes)

        # 2. Bias tensor descriptor & 64-byte aligned payload
        b_bytes = b.tobytes()
        b_off = _align64(cur_off)
        if b_off > cur_off:
            payload_parts.append(b"\x00" * (b_off - cur_off))
            cur_off = b_off
        b_name = f"{layer.name}.bias".encode("ascii")[:32].ljust(32, b"\x00")
        descriptors.append(
            struct.pack(
                "<IBBbBIIQQ32s",
                1,
                QUANT_FMT_INT8_Q16,
                0,
                0,
                ACT_BIAS_I32,
                rows,
                1,
                cur_off,
                len(b_bytes),
                b_name,
            )
        )
        payload_parts.append(b_bytes)
        cur_off += len(b_bytes)

    final_pad = _align64(cur_off) - cur_off
    if final_pad > 0:
        payload_parts.append(b"\x00" * final_pad)
        cur_off += final_pad

    desc_blob = b"".join(descriptors)
    payload_blob = b"".join(payload_parts)
    tensor_count = len(descriptors)
    assert len(desc_blob) == tensor_count * 64
    assert len(payload_blob) == cur_off

    hdr_prefix = struct.pack(
        "<8sIIQQ",
        MWEIGHTS_MAGIC,
        tensor_count,
        int(role_flags) & 0xFFFFFFFF,
        cur_off,
        total_params,
    )
    assert len(hdr_prefix) == 32
    body_cid = blake3_derive_key(CTX_MWEIGHTS_BODY, hdr_prefix + desc_blob + payload_blob)
    full = hdr_prefix + body_cid + desc_blob + payload_blob
    assert len(full) == 64 + tensor_count * 64 + cur_off
    return full, total_params, blake3_hash(full).hex()


def write_mweights_to_train_out(
    rel_filename: str,
    layers: Sequence[QuantLayerExport],
    *,
    role_flags: int,
) -> Tuple[Path, int, str]:
    """Write MWT3 binary strictly inside E:\\math-big-bang-v2\\train_out\\."""
    if "/" in rel_filename or "\\" in rel_filename or ".." in rel_filename:
        raise ValueError(f"rel_filename must be a flat file name: {rel_filename!r}")
    raw, total_params, digest_hex = pack_mweights_bytes(layers, role_flags=role_flags)
    Path(r"E:\math-big-bang-v2\train_out").mkdir(parents=True, exist_ok=True)
    Path(r"E:\math-big-bang-v2\train_out").joinpath(rel_filename).write_bytes(raw)
    out_p = Path(r"E:\math-big-bang-v2\train_out").joinpath(rel_filename)
    return out_p, total_params, digest_hex


def eval_quantized_layers_int(
    layers: Sequence[QuantLayerExport],
    x_i8: np.ndarray,
) -> Tuple[np.ndarray, np.ndarray]:
    """Exact bit-identical integer simulation matching bb3_wmma_int8.hip."""
    cur = np.ascontiguousarray(x_i8, dtype=np.int8)
    last_i32 = np.zeros((cur.shape[0], 1), dtype=np.int32)
    for layer in layers:
        acc = cur.astype(np.int64) @ layer.weight_i8.astype(np.int64).T
        acc = acc + layer.bias_i32.astype(np.int64)[None, :]
        acc = np.clip(acc, -2147483648, 2147483647)
        last_i32 = acc.astype(np.int32)
        val = np.maximum(acc, 0) if layer.relu_flag else acc
        sh = 16 + (int(layer.shift_bits) & 31)
        half = 1 << (sh - 1)
        prod = val * (int(layer.scale_q16) & 0x7FFFFFFF)
        q = ((prod + half) >> sh) + int(layer.shift_i8)
        cur = np.clip(q, -128, 127).astype(np.int8)
    return cur, last_i32
