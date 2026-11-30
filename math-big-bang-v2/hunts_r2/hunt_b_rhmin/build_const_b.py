r"""Pure-Integer Zero-Float Constant Table Builder & Loader for Round-2 Hunt B (`RH-Min`).

Invokes the isolated off-Cert-Plane clean-room oracle (`tests/oracles/oracle_hunt_b_r2.py`) as a
child subprocess to generate exact `flint.arb`-quantized `HBCONST1` tables (`45,184 B`), then
independently validates BLAKE3-256 integrity and structural mathematical invariants in pure integer
arithmetic (ZERO floats, ZERO `flint`/`sympy`/`tests.oracles` imports in `hunts_r2/`!).

Scope Disclaimer (`AGENTS.md`):
  NO route to proving or disproving the Riemann Hypothesis is claimed and none is known.
  Finite-width Weil matrices (`N = 512, 1024`) and 16-Beurling `k = 64` falsification tables are
  finite laboratory data and say NOTHING about the location of Riemann zeta zeros.
"""

from __future__ import annotations

import argparse
import json
import os
import struct
import subprocess
import sys
from pathlib import Path
from typing import Any, Dict, List, NamedTuple, Sequence, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import gpu_runtime as GR  # noqa: E402

DEFAULT_CONST_OUT: Path = Path(r"E:\math-big-bang-v2\hunts_r2\const\hunt_b_const.bin")
DEFAULT_MANIFEST_OUT: Path = Path(r"E:\math-big-bang-v2\hunts_r2\const\hunt_b_const_manifest.json")
ORACLE_SCRIPT: Path = REPO_ROOT.joinpath("tests", "oracles", "oracle_hunt_b_r2.py")

HB_CONST_MAGIC: int = 0x3154534E4F434248  # "HBCONST1"
HB_CONST_VERSION: int = 1
HB_NUM_SYSTEMS: int = 18
HB_LI_K_MAX: int = 64
HB_WEIL_SMALL_N: int = 32
HB_WEIL_512_N: int = 512
HB_WEIL_1024_N: int = 1024
HB_NUM_PRIMES: int = 256
HB_CONST_TOTAL_BYTES: int = 45_184

ST_HDR = struct.Struct("<Q12IQ32s4Q")
assert ST_HDR.size == 128


class HuntBConstTable(NamedTuple):
    total_bytes: int
    file_blake3_hex: str
    payload_blake3_hex: str
    li_scale_pow2: int
    w32_scale_pow2: int
    schur_scale_pow2: int
    w512_scale_pow2: int
    w1024_scale_pow2: int
    li_table: Tuple[Tuple[int, ...], ...]       # [18][64]
    w32_table: Tuple[Tuple[int, ...], ...]      # [18][32]
    schur32_table: Tuple[Tuple[int, ...], ...]  # [18][32]
    w512: Tuple[int, ...]                       # [512]
    d512_ref: Tuple[int, ...]                   # [512]
    w1024: Tuple[int, ...]                      # [1024]
    d1024_ref: Tuple[int, ...]                  # [1024]
    primes_256: Tuple[int, ...]                 # [256]
    ln_primes_q24: Tuple[int, ...]              # [256]
    raw_bytes: bytes


def load_and_verify_const_b(const_path: Path = DEFAULT_CONST_OUT) -> HuntBConstTable:
    """Load `hunt_b_const.bin` and verify magic, exact BLAKE3-256, and structural bounds in pure ints."""
    raw = const_path.read_bytes()
    assert len(raw) == HB_CONST_TOTAL_BYTES, f"Bad const size {len(raw)} != {HB_CONST_TOTAL_BYTES}"
    unpacked = ST_HDR.unpack_from(raw, 0)
    (
        magic,
        version,
        num_sys,
        li_k_max,
        w_small_n,
        w_512_n,
        w_1024_n,
        li_sc,
        w32_sc,
        sch_sc,
        w512_sc,
        w1024_sc,
        n_primes,
        total_b,
        payload_b3,
        r0,
        r1,
        r2,
        r3,
    ) = unpacked
    assert magic == HB_CONST_MAGIC, f"Bad magic: {hex(magic)}"
    assert version == HB_CONST_VERSION
    assert num_sys == HB_NUM_SYSTEMS and li_k_max == HB_LI_K_MAX
    assert w_small_n == HB_WEIL_SMALL_N and w_512_n == HB_WEIL_512_N and w_1024_n == HB_WEIL_1024_N
    assert n_primes == HB_NUM_PRIMES and total_b == HB_CONST_TOTAL_BYTES
    assert (r0 | r1 | r2 | r3) == 0

    payload = raw[128:]
    actual_payload_b3 = GR.blake3_hash(payload)
    assert actual_payload_b3 == payload_b3, (
        f"Const payload BLAKE3 mismatch: {actual_payload_b3.hex()} != {payload_b3.hex()}"
    )
    file_b3 = GR.blake3_hash(raw)

    off = 128
    li_rows: List[Tuple[int, ...]] = []
    for _ in range(HB_NUM_SYSTEMS):
        li_rows.append(struct.unpack_from("<64q", raw, off))
        off += 64 * 8
    w32_rows: List[Tuple[int, ...]] = []
    for _ in range(HB_NUM_SYSTEMS):
        w32_rows.append(struct.unpack_from("<32q", raw, off))
        off += 32 * 8
    schur32_rows: List[Tuple[int, ...]] = []
    for _ in range(HB_NUM_SYSTEMS):
        schur32_rows.append(struct.unpack_from("<32q", raw, off))
        off += 32 * 8
    w512 = struct.unpack_from("<512q", raw, off)
    off += 512 * 8
    d512_ref = struct.unpack_from("<512q", raw, off)
    off += 512 * 8
    w1024 = struct.unpack_from("<1024q", raw, off)
    off += 1024 * 8
    d1024_ref = struct.unpack_from("<1024q", raw, off)
    off += 1024 * 8
    primes_256 = struct.unpack_from("<256I", raw, off)
    off += 256 * 4
    ln_primes_q24 = struct.unpack_from("<256I", raw, off)
    off += 256 * 4
    assert off == HB_CONST_TOTAL_BYTES

    # Pure-integer structural invariants:
    # F_2 (0) and Z (1) strictly positive on all 64 Li and all 32 Schur pivots
    for sys_idx in (0, 1):
        assert all(v > 0 for v in li_rows[sys_idx]), f"sys {sys_idx} Li not all positive!"
        assert all(v > 0 for v in schur32_rows[sys_idx]), f"sys {sys_idx} Schur not all positive!"
        assert w32_rows[sys_idx][0] > 0

    # All 16 Beurling systems (2..17) fool Li_1 > 0 & W_00 > 0, yet fail in Li_1..64 AND Schur_32!
    for b_idx in range(2, HB_NUM_SYSTEMS):
        assert li_rows[b_idx][0] > 0, f"Beurling sys {b_idx} failed to fool Li_1!"
        assert any(v < 0 for v in li_rows[b_idx]), f"Beurling sys {b_idx} has no negative Li in 1..64!"
        assert w32_rows[b_idx][0] > 0, f"Beurling sys {b_idx} failed to keep W_00 > 0!"
        assert any(v <= 0 for v in schur32_rows[b_idx]), f"Beurling sys {b_idx} has no non-positive Schur pivot!"

    assert 0 < w512[0] < (1 << 30) and all(v > 0 for v in d512_ref)
    assert 0 < w1024[0] < (1 << 30) and all(v > 0 for v in d1024_ref)
    assert primes_256[0] == 2 and primes_256[1] == 3 and primes_256[2] == 5 and primes_256[3] == 7

    return HuntBConstTable(
        total_bytes=HB_CONST_TOTAL_BYTES,
        file_blake3_hex=file_b3.hex(),
        payload_blake3_hex=payload_b3.hex(),
        li_scale_pow2=li_sc,
        w32_scale_pow2=w32_sc,
        schur_scale_pow2=sch_sc,
        w512_scale_pow2=w512_sc,
        w1024_scale_pow2=w1024_sc,
        li_table=tuple(li_rows),
        w32_table=tuple(w32_rows),
        schur32_table=tuple(schur32_rows),
        w512=w512,
        d512_ref=d512_ref,
        w1024=w1024,
        d1024_ref=d1024_ref,
        primes_256=primes_256,
        ln_primes_q24=ln_primes_q24,
        raw_bytes=raw,
    )


def build_const_b(
    const_out: Path = DEFAULT_CONST_OUT,
    manifest_out: Path = DEFAULT_MANIFEST_OUT,
) -> Dict[str, Any]:
    """Invoke clean-room oracle subprocess to emit `hunt_b_const.bin`, then independently verify."""
    assert ORACLE_SCRIPT.is_file(), f"Missing oracle script: {ORACLE_SCRIPT}"
    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    cmd = [
        sys.executable,
        "-B",
        str(ORACLE_SCRIPT),
        "--emit-const",
        str(const_out),
        "--manifest-out",
        str(manifest_out),
    ]
    res = subprocess.run(cmd, env=env, capture_output=True, text=True, check=False, timeout=180)
    if res.returncode != 0:
        raise RuntimeError(f"oracle_hunt_b_r2.py failed (rc={res.returncode}):\n{res.stderr}\n{res.stdout}")
    tbl = load_and_verify_const_b(const_out)
    man = json.loads(manifest_out.read_text(encoding="utf-8"))
    assert man["file_blake3"] == tbl.file_blake3_hex
    assert man["payload_blake3"] == tbl.payload_blake3_hex
    return man


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Build & verify Round-2 Hunt B binary constant table (HBCONST1)")
    ap.add_argument("--out", type=str, default=str(DEFAULT_CONST_OUT))
    ap.add_argument("--manifest", type=str, default=str(DEFAULT_MANIFEST_OUT))
    ap.add_argument("--verify-only", action="store_true")
    args = ap.parse_args(argv)

    out_p = Path(args.out)
    man_p = Path(args.manifest)
    if args.verify_only:
        tbl = load_and_verify_const_b(out_p)
        print(
            f"[build_const_b] VERIFIED OK bytes={tbl.total_bytes} "
            f"file_b3={tbl.file_blake3_hex} payload_b3={tbl.payload_blake3_hex}"
        )
        return 0

    man = build_const_b(out_p, man_p)
    print(
        f"[build_const_b] BUILT & VERIFIED OK bytes={man['total_bytes']} "
        f"file_b3={man['file_blake3']} fools_li16={man['fools_li_16_count']}/16 "
        f"fools_li32={man['fools_li_32_count']}/16 wall_ms={man['build_wall_ns'] // 1_000_000}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
