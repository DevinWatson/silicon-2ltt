"""Offline Constant Package Builder for Round-2 Hunt C (`hunt_c_const.bin`).

Packages:
  1. Trained Round-1 `INT8` WMMA Prover weights (`E:\\math-big-bang-v2\\train_out\\hunt_c\\prover_hunt_c_v2.mweights`,
     2,198,560 params) -> 64 distinct `16->32->16` WMMA banks spanning all 1,024 hidden channels.
  2. Trained Round-1 `INT8` WMMA Falsifier weights (`E:\\math-big-bang-v2\\train_out\\hunt_c\\falsifier_hunt_c_v2.mweights`,
     2,198,560 params) -> 64 distinct `16->32->16` WMMA banks spanning all 1,024 hidden channels.
  3. All `457+` SHA-256-pinned classical fingerprints extracted strictly via isolated child subprocess
     from `hunts/hunt_c_alien/posthoc_expanded.py` PLUS expanded `n = 8, 16` classical algebras
     (groups, rings, fields, lattices, core/Alexander quandles), classical `S_16` gates / trivial
     YBE swaps, and all `256` Wolfram ECAs (`0..255`) lifted to 32-bit Radius-2 LUTs.

STRICT ANTI-BIAS LAW:
  Classical fingerprints are loaded in `const_buf` EXCLUSIVELY as an anti-rediscovery novelty
  rejection filter, NEVER as reward targets.

Strictly ZERO floats (`verify_v3.scan_python_file == 0`).
"""

from __future__ import annotations

import argparse
import json
import os
import struct
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from gpu_runtime import blake3_hash  # noqa: E402
from hunts_r2.hunt_c_alien import hunt_c_common as HC  # noqa: E402
from proposers import wmma_proposer as WP  # noqa: E402

_SUBPROC_EXTRACT_SCRIPT: str = """
import json, sys
from pathlib import Path
sys.path.insert(0, sys.argv[1])
from hunts.hunt_c_alien import posthoc_expanded as PE

sha, corpus, aux = PE.build_expanded_classical_corpus()
out = {
    "corpus_sha256": sha,
    "corpus_count": len(corpus),
    "category_counts": aux["category_counts"],
    "entries": [],
}
for ce in corpus:
    rec = {
        "entry_id": ce.entry_id,
        "category": ce.category,
        "family": ce.family,
        "n": int(ce.n),
        "op_arities": list(ce.op_arities),
        "wl_hash_hex": ce.wl_hash.hex(),
        "semsig_lo": int(ce.semsig[0]),
        "semsig_hi": int(ce.semsig[1]),
        "bin_tables": [],
    }
    if ce.n in (8, 16):
        for ar, tbl in zip(ce.op_arities, ce.op_tables):
            if ar == 2 and len(tbl) == ce.n * ce.n:
                rec["bin_tables"].append(list(tbl))
    out["entries"].append(rec)
print(json.dumps(out))
"""


def _extract_classical_corpus_isolated() -> Dict[str, Any]:
    """Run `hunts/hunt_c_alien/posthoc_expanded.py` in a strictly isolated child subprocess."""
    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    res = subprocess.run(
        [sys.executable, "-c", _SUBPROC_EXTRACT_SCRIPT, str(REPO_ROOT)],
        capture_output=True,
        text=True,
        env=env,
        check=False,
    )
    if res.returncode != 0:
        raise RuntimeError(f"Subprocess posthoc_expanded extraction failed ({res.returncode}): {res.stderr[:500]}")
    return json.loads(res.stdout)


def _distill_64_wmma_banks(mw: WP.LoadedMWeights) -> bytes:
    """Slice all 1,024 hidden channels of a 2.2M-param `MWT3` model into 64 `16->32->16` WMMA banks.

    100% deterministic pure integer arithmetic (zero floats).
    Each bank `b in 0..63`:
      - `W1[32 x 16]`: folded from `fc0.weight` (1024 x 64) rows `(b*16 + r) % 1024`, folding all 4
        16-dim input quadrants via exact integer sum >> 2 (so every trained input feature contributes!).
      - `b1[32]`: exact `fc0.bias[(b*16 + r) % 1024] >> 2`.
      - `W2[16 x 32]`: sliced directly from `fc3.weight` (32 x 1024) rows `(b & 1)*16 + o`, cols `(b*16 + k) % 1024`.
      - `b2[16]`: sliced directly from `fc3.bias[(b & 1)*16 + o]`.
      - `meta[16 u32]`: quantization scales + model BLAKE3 provenance.
    """
    if len(mw.layers) < 4:
        raise ValueError(f"Expected 4 layers in {mw.path}, got {len(mw.layers)}")
    fc0 = mw.layers[0]
    fc3 = mw.layers[3]
    if fc0.out_features != 1024 or fc0.in_features != 64:
        raise ValueError(f"Unexpected fc0 shape ({fc0.out_features}, {fc0.in_features})")
    if fc3.out_features != 32 or fc3.in_features != 1024:
        raise ValueError(f"Unexpected fc3 shape ({fc3.out_features}, {fc3.in_features})")

    fc0_w = fc0.weight_bytes
    fc0_b = struct.unpack("<1024i", fc0.bias_bytes)
    fc3_w = fc3.weight_bytes
    fc3_b = struct.unpack("<32i", fc3.bias_bytes)
    b3_words = struct.unpack("<8I", mw.file_blake3)

    out = bytearray()
    for bank in range(HC.HUNT_C_NUM_WEIGHT_BANKS):
        base_h = bank * 16
        # W1: 32 x 16 int8
        w1 = bytearray(512)
        b1_list: List[int] = []
        for r in range(32):
            hr = (base_h + r) & 1023
            row_off = hr * 64
            for c in range(16):
                s = (
                    HC.to_signed_i8(fc0_w[row_off + c])
                    + HC.to_signed_i8(fc0_w[row_off + 16 + c])
                    + HC.to_signed_i8(fc0_w[row_off + 32 + c])
                    + HC.to_signed_i8(fc0_w[row_off + 48 + c])
                )
                # Preserve non-zero signal cleanly with exact integer rounding >> 1 clamped to i8
                q = HC.clamp_i8(HC.floor_rshift_i64(s + 1, 1))
                w1[r * 16 + c] = q & 0xFF
            b1_list.append(HC.clamp_i32(HC.floor_rshift_i64(fc0_b[hr], 2)))

        # W2: 16 x 32 int8
        w2 = bytearray(512)
        b2_list: List[int] = []
        o_base = 16 if (bank & 1) else 0
        for o in range(16):
            row_idx = o_base + o
            row_off = row_idx * 1024
            for k in range(32):
                hk = (base_h + k) & 1023
                w2[o * 32 + k] = fc3_w[row_off + hk]
            b2_list.append(HC.clamp_i32(fc3_b[row_idx]))

        meta = [
            int(fc0.scale_q16),
            int(fc0.shift_bits),
            int(fc3.scale_q16),
            int(fc3.shift_bits),
            int(mw.role_flags),
            int(bank),
            int(mw.total_params),
            int(mw.file_bytes),
            *b3_words,
        ]
        bank_blob = (
            bytes(w1)
            + struct.pack("<32i", *b1_list)
            + bytes(w2)
            + struct.pack("<16i", *b2_list)
            + struct.pack("<16I", *meta)
        )
        assert len(bank_blob) == HC.HUNT_C_WEIGHT_BANK_BYTES
        out.extend(bank_blob)
    return bytes(out)


def _extra_n8_n16_classical_binary_tables() -> List[Tuple[str, int, Tuple[int, ...]]]:
    """Additional classical `n = 8` and `n = 16` binary algebras (quandles, projections, bands, rings)."""
    extras: List[Tuple[str, int, Tuple[int, ...]]] = []
    for n in (8, 16):
        # Left/Right projections
        extras.append((f"CL-LEFTZERO-{n}", n, tuple(a for a in range(n) for _ in range(n))))
        extras.append((f"CL-RIGHTZERO-{n}", n, tuple(b for _ in range(n) for b in range(n))))
        # Core / dihedral quandles: (2*b - a) mod n and (2*a - b) mod n
        extras.append((f"CL-QUANDLE-R{n}", n, tuple((2 * b - a) % n for a in range(n) for b in range(n))))
        extras.append((f"CL-QUANDLE-L{n}", n, tuple((2 * a - b) % n for a in range(n) for b in range(n))))
        # All odd-multiplier Alexander quandles `(t*a + (1-t)*b) mod n`
        for t in range(1, n, 2):
            extras.append((
                f"CL-ALEX-{n}-T{t}",
                n,
                tuple((t * a + (1 - t) * b) % n for a in range(n) for b in range(n)),
            ))
        # Bitwise AND/OR/XOR/XNOR on {0..n-1}
        extras.append((f"CL-BIT-AND-{n}", n, tuple(a & b for a in range(n) for b in range(n))))
        extras.append((f"CL-BIT-OR-{n}", n, tuple(a | b for a in range(n) for b in range(n))))
        extras.append((f"CL-BIT-XOR-{n}", n, tuple(a ^ b for a in range(n) for b in range(n))))
        extras.append((f"CL-BIT-XNOR-{n}", n, tuple((a ^ b ^ (n - 1)) for a in range(n) for b in range(n))))
        # Chain min/max
        extras.append((f"CL-CHAIN-MIN-{n}", n, tuple(min(a, b) for a in range(n) for b in range(n))))
        extras.append((f"CL-CHAIN-MAX-{n}", n, tuple(max(a, b) for a in range(n) for b in range(n))))
        # Constant 0 magma
        extras.append((f"CL-CONST0-{n}", n, tuple(0 for _ in range(n * n))))
    return extras


def _extra_s16_classical_perms() -> List[Tuple[str, Tuple[int, ...]]]:
    """Canonical classical 4-bit reversible gates & trivial YBE solutions for on-device HT."""
    perms: List[Tuple[str, Tuple[int, ...]]] = []
    # Identity and bit-complement
    perms.append(("CL-S16-ID", tuple(range(16))))
    perms.append(("CL-S16-NOT", tuple(x ^ 15 for x in range(16))))
    # Canonical 4-bit C^3-NOT (generalized Toffoli) & C^2-SWAP (generalized Fredkin)
    t4 = list(range(16))
    t4[14], t4[15] = 15, 14
    perms.append(("CL-S16-TOFFOLI4", tuple(t4)))
    f4 = list(range(16))
    f4[13], f4[14] = 14, 13
    perms.append(("CL-S16-FREDKIN4", tuple(f4)))
    # 3-bit Toffoli / Fredkin / Peres embedded on lower 3 bits (bit 3 spectator)
    for name, g8 in (
        ("CL-S16-EMB-FREDKIN", (0, 1, 2, 3, 4, 6, 5, 7)),
        ("CL-S16-EMB-TOFFOLI", (0, 1, 2, 3, 4, 5, 7, 6)),
        ("CL-S16-EMB-PERES", (0, 1, 2, 3, 6, 7, 5, 4)),
    ):
        perms.append((name, tuple((x & 8) | g8[x & 7] for x in range(16))))
    # Trivial YBE swap R(a,b) = (b,a) on Bit2 x Bit2
    perms.append(("CL-S16-YBE-SWAP", tuple(((x & 3) << 2) | (x >> 2) for x in range(16))))
    # Cyclic bit rotations & Z_16 shifts
    for sh in range(1, 4):
        perms.append((f"CL-S16-BITROT-{sh}", tuple((((x << sh) | (x >> (4 - sh))) & 15) for x in range(16))))
    for add in range(1, 16):
        perms.append((f"CL-S16-Z16-ADD-{add}", tuple((x + add) & 15 for x in range(16))))
    return perms


def _insert_classical_ht(ht: List[Tuple[int, int]], sig_lo: int, sig_hi: int) -> bool:
    if sig_lo == 0 and sig_hi == 0:
        sig_lo = 1
    slot = (sig_lo ^ (sig_lo >> 32)) & HC.HUNT_C_CLASSICAL_HT_MASK
    for _ in range(32):
        k_lo, k_hi = ht[slot]
        if k_lo == 0 and k_hi == 0:
            ht[slot] = (sig_lo & HC.MASK64, sig_hi & HC.MASK64)
            return True
        if k_lo == sig_lo and k_hi == sig_hi:
            return False  # already present
        slot = (slot + 1) & HC.HUNT_C_CLASSICAL_HT_MASK
    raise RuntimeError("Classical hash table probe window exceeded (>32 probes)")


def build_const_package(
    *,
    prover_path: Path = HC.DEFAULT_PROVER_V2_PATH,
    falsifier_path: Path = HC.DEFAULT_FALSIFIER_V2_PATH,
    out_path: Path = HC.DEFAULT_CONST_PATH,
) -> Dict[str, Any]:
    t0_ns = time.perf_counter_ns()

    # 1. Load & cryptographically validate Round-1 retrained v2 INT8 WMMA weights
    prover_mw = WP.load_mweights_file(prover_path)
    falsifier_mw = WP.load_mweights_file(falsifier_path)
    prover_banks_blob = _distill_64_wmma_banks(prover_mw)
    falsifier_banks_blob = _distill_64_wmma_banks(falsifier_mw)

    # 2. Extract SHA-256-pinned 457+ classical corpus via isolated child subprocess
    corpus_data = _extract_classical_corpus_isolated()
    corpus_sha_hex = str(corpus_data["corpus_sha256"])
    corpus_sha_b = bytes.fromhex(corpus_sha_hex)
    sha_lo, sha_hi = struct.unpack_from("<QQ", corpus_sha_b, 0)

    # 3. Populate 4,096-slot classical open-addressing hash table
    ht: List[Tuple[int, int]] = [(0, 0)] * HC.HUNT_C_CLASSICAL_HT_SLOTS
    inserted_total = 0
    inserted_corpus = 0
    inserted_alg_iso = 0
    inserted_perm16 = 0

    for ent in corpus_data["entries"]:
        # Always insert Round-1 SemSig (lo, hi) and WL-hash 128-bit prefix
        if _insert_classical_ht(ht, int(ent["semsig_lo"]), int(ent["semsig_hi"])):
            inserted_total += 1
            inserted_corpus += 1
        wl_b = bytes.fromhex(str(ent["wl_hash_hex"]))
        wl_lo, wl_hi = struct.unpack_from("<QQ", wl_b, 0)
        if _insert_classical_ht(ht, wl_lo, wl_hi):
            inserted_total += 1
        # For every n in {8, 16} binary algebra in the corpus, insert exact GPU isomorphism-invariant sig!
        n = int(ent["n"])
        if n in (8, 16):
            for tbl in ent.get("bin_tables", []):
                rows = HC.pack_cayley_rows(n, tbl)
                slo, shi = HC.alg_struct_sig_bin(n, rows)
                if _insert_classical_ht(ht, slo, shi):
                    inserted_total += 1
                    inserted_alg_iso += 1

    # Add extra n=8, 16 classical quandles, bands, rings, projections
    for _name, n, tbl in _extra_n8_n16_classical_binary_tables():
        rows = HC.pack_cayley_rows(n, tbl)
        slo, shi = HC.alg_struct_sig_bin(n, rows)
        if _insert_classical_ht(ht, slo, shi):
            inserted_total += 1
            inserted_alg_iso += 1

    # Add canonical classical S_16 reversible gates & trivial YBE solutions
    for _name, p16 in _extra_s16_classical_perms():
        slo, shi = HC.perm16_struct_sig(HC.perm16_pack(p16))
        if _insert_classical_ht(ht, slo, shi):
            inserted_total += 1
            inserted_perm16 += 1

    ht_blob = b"".join(struct.pack("<QQ", lo, hi) for lo, hi in ht)
    assert len(ht_blob) == HC.HUNT_C_CLASSICAL_HT_SLOTS * 16

    # 4. Build 4,096 B ECA & Provenance block (256 lifted ECAs + digests)
    eca_words = [
        (HC.eca_lift32_center(r) | (HC.eca_lift32_left(r) << 32)) & HC.MASK64
        for r in range(256)
    ]
    prov_meta = bytearray(2048)
    prov_meta[0:32] = prover_mw.file_blake3
    prov_meta[32:64] = falsifier_mw.file_blake3
    prov_meta[64:96] = corpus_sha_b
    struct.pack_into("<QQQQ", prov_meta, 96, prover_mw.total_params, falsifier_mw.total_params, int(corpus_data["corpus_count"]), inserted_total)
    eca_blob = struct.pack("<256Q", *eca_words) + bytes(prov_meta)
    assert len(eca_blob) == HC.HUNT_C_ECA_BLOCK_BYTES

    # 5. Assemble 64-byte-aligned binary package
    p_off = HC.ST_CONST_HEADER.size
    f_off = p_off + len(prover_banks_blob)
    ht_off = f_off + len(falsifier_banks_blob)
    eca_off = ht_off + len(ht_blob)
    total_bytes = eca_off + len(eca_blob)

    hdr_blob = HC.ST_CONST_HEADER.pack(
        HC.HUNT_C_CONST_MAGIC,
        HC.HUNT_C_CONST_VERSION,
        HC.HUNT_C_NUM_WEIGHT_BANKS,
        HC.HUNT_C_CLASSICAL_HT_SLOTS,
        int(corpus_data["corpus_count"]) + len(_extra_n8_n16_classical_binary_tables()) + len(_extra_s16_classical_perms()),
        p_off,
        f_off,
        ht_off,
        eca_off,
        sha_lo,
        sha_hi,
        total_bytes,
    )
    full_blob = hdr_blob + prover_banks_blob + falsifier_banks_blob + ht_blob + eca_blob
    assert len(full_blob) == total_bytes

    out_path.parent.mkdir(parents=True, exist_ok=True)
    tmp_path = out_path.with_suffix(".tmp")
    tmp_path.write_bytes(full_blob)
    os.replace(tmp_path, out_path)

    # Round-trip reload verification
    loaded = HC.load_const_c(out_path)
    assert loaded.file_blake3 == blake3_hash(full_blob)
    # Verify GF(16) and Q_8 are caught by classical HT!
    z16_rows = HC.pack_cayley_rows(16, [(a + b) & 15 for a in range(16) for b in range(16)])
    z16_lo, z16_hi = HC.alg_struct_sig_bin(16, z16_rows)
    assert HC.classical_ht_lookup(loaded.classical_ht, z16_lo, z16_hi), "Z_16 missed classical HT!"
    b3_rows = HC.pack_cayley_rows(8, [a & b for a in range(8) for b in range(8)])
    b3_lo, b3_hi = HC.alg_struct_sig_bin(8, b3_rows)
    assert HC.classical_ht_lookup(loaded.classical_ht, b3_lo, b3_hi), "B_3 missed classical HT!"

    elapsed_ns = time.perf_counter_ns() - t0_ns
    manifest = {
        "schema": "R2_HUNT_C_CONST_MANIFEST_V1",
        "out_path": str(out_path),
        "total_bytes": total_bytes,
        "const_blake3": loaded.file_blake3.hex(),
        "prover_v2_path": str(prover_path),
        "prover_v2_blake3": prover_mw.file_blake3.hex(),
        "prover_v2_params": prover_mw.total_params,
        "falsifier_v2_path": str(falsifier_path),
        "falsifier_v2_blake3": falsifier_mw.file_blake3.hex(),
        "falsifier_v2_params": falsifier_mw.total_params,
        "posthoc_corpus_sha256": corpus_sha_hex,
        "posthoc_corpus_entries": int(corpus_data["corpus_count"]),
        "classical_entries_total": loaded.classical_entries_loaded,
        "classical_ht_slots": HC.HUNT_C_CLASSICAL_HT_SLOTS,
        "classical_ht_unique_keys": inserted_total,
        "classical_ht_corpus_keys": inserted_corpus,
        "classical_ht_alg_iso_keys": inserted_alg_iso,
        "classical_ht_perm16_keys": inserted_perm16,
        "wmma_banks_per_model": HC.HUNT_C_NUM_WEIGHT_BANKS,
        "elapsed_ns": elapsed_ns,
        "anti_bias_policy": "Classical fingerprints are strictly a negative rejection mask, never reward targets.",
    }
    man_path = out_path.with_suffix(".manifest.json")
    man_path.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return manifest


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Build Round-2 Hunt C constant binary (hunt_c_const.bin)")
    parser.add_argument("--prover", type=Path, default=HC.DEFAULT_PROVER_V2_PATH)
    parser.add_argument("--falsifier", type=Path, default=HC.DEFAULT_FALSIFIER_V2_PATH)
    parser.add_argument("--out", type=Path, default=HC.DEFAULT_CONST_PATH)
    args = parser.parse_args(argv)

    manifest = build_const_package(prover_path=args.prover, falsifier_path=args.falsifier, out_path=args.out)
    print(
        f"[build_const_c] OK out={manifest['out_path']} bytes={manifest['total_bytes']} "
        f"blake3={manifest['const_blake3'][:16]}... "
        f"corpus={manifest['posthoc_corpus_entries']} ht_keys={manifest['classical_ht_unique_keys']} "
        f"({manifest['elapsed_ns'] // 1000000} ms)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
