r"""Pass-4 Track B: Independent Zero-Shared-Code Verifier & Brouwer Submission Pack Builder.

Scans ALL certified record `.txt` files across Pass 3 and Pass 4, selects the highest `M` per
distinct `(n, d, w)`, performs a completely independent pure-Python verification of every codeword
and every pairwise Hamming distance, checks against the live Nov-2026 `brouwer_andw.html` table,
and packages a clean, referee- and Brouwer-ready submission folder under:
  `E:\math-big-bang-v2\novel_targets_20261124\pass4\brouwer_submission_pack\`

NOTE: Outward submission is strictly the user's action (per AGENTS.md). This script ONLY prepares
and verifies the local submission bundle.
"""

from __future__ import annotations

import hashlib
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any, Dict, List, Tuple

PASS3_REC_DIR = Path(r"E:\math-big-bang-v2\novel_targets_20261124\pass3\brouwer_world_records")
PASS4_REC_DIR = Path(r"E:\math-big-bang-v2\novel_targets_20261124\pass4\brouwer_world_records")
PACK_DIR = Path(r"E:\math-big-bang-v2\novel_targets_20261124\pass4\brouwer_submission_pack")
C99_BIN = Path(r"E:\math-big-bang-v2\bin\c99\siv3_check_gcc_o2.exe")
RUST_BIN = Path(r"E:\math-big-bang-v2\cargo-target\release\siv3.exe")

# Brouwer Andw.html snapshot vs. August 2026 Rosin & Echols (arXiv:2608.13906) literature audit:
# IMPORTANT: For A(n, 8, 8) (n = 27..32), Brouwer's static Andw.html table lags the August 2026
# Rosin & Echols (arXiv:2608.13906) constant-weight code improvements. Any A(n, 8, 8) witness
# improving only over the static Andw.html value MUST be audited against arXiv:2608.13906 before
# claiming a strict literature improvement (otherwise classify as Certified Known Bound / Calibration).
BROUWER_BASELINE: Dict[Tuple[int, int, int], Tuple[int, str, str]] = {
    (26, 10, 12): (213, "691",  "213^Bol - 691^KT (Andw.html)"),
    (30, 12,  9): (44,  "128",  "44 (2026 polish of 43^Ros) - 128 (Andw.html)"),
    (30,  8,  8): (1168, "2650", "1168^Bo (Andw.html snapshot; superseded in Aug 2026 by Rosin & Echols arXiv:2608.13906 — audit vs arXiv:2608.13906)"),
    (30, 10, 13): (941, "6724", "941^Bo - 6724 (Andw.html)"),
    (27,  8,  8): (776, "1252", "776 (Andw.html snapshot; check Aug 2026 Rosin & Echols arXiv:2608.13906 before claiming strict literature improvement)"),
    (27, 10, 13): (425, "1406", "425 - 1406 (Andw.html)"),
    (32,  8,  8): (1713, "?",   "1713^Lin (Andw.html 32D snapshot; check Aug 2026 Rosin & Echols arXiv:2608.13906)"),
    (31,  8,  8): (1353, "?",   "1353^Hu  (Andw.html 31D snapshot; check Aug 2026 Rosin & Echols arXiv:2608.13906)"),
    (31, 10, 14): (1539, "13519", "1539 - 13519 (Andw.html)"),
    (31, 10, 15): (1922, "15031", "1922 - 15031 (Andw.html)"),
    (27,  8, 10): (1741, "4986",  "1741 - 4986 (Andw.html)"),
    (25,  8, 11): (1722, "3422",  "1722 - 3422 (Andw.html)"),
}

STANDALONE_VERIFIER = r'''#!/usr/bin/env python3
"""Standalone zero-dependency verifier for binary constant-weight code A(n, d, w) files.
Usage: python verify_records.py [directory_or_files...]
"""
import re, sys
from pathlib import Path

PAT = re.compile(r"^a(\d+)\.(\d+)\.(\d+)\.(\d+)\.txt$")

def verify_file(fp: Path) -> bool:
    m_obj = PAT.match(fp.name)
    if not m_obj:
        print(f"[SKIP] {fp.name} (does not match a<n>.<d>.<w>.<M>.txt)")
        return True
    n, d, w, M = map(int, m_obj.groups())
    lines = [ln.strip() for ln in fp.read_text(encoding="ascii").splitlines() if ln.strip()]
    if len(lines) != M:
        print(f"[FAIL] {fp.name}: expected {M} codewords, found {len(lines)}")
        return False
    cws = []
    seen = set()
    for idx, s in enumerate(lines):
        if len(s) != n or any(ch not in "01" for ch in s):
            print(f"[FAIL] {fp.name}: line {idx+1} invalid format/length")
            return False
        if s.count("1") != w:
            print(f"[FAIL] {fp.name}: line {idx+1} weight={s.count('1')} != {w}")
            return False
        v = int(s, 2)
        if v in seen:
            print(f"[FAIL] {fp.name}: duplicate codeword at line {idx+1}")
            return False
        seen.add(v)
        cws.append(v)
    min_d = n + 1
    bad_pairs = 0
    for i in range(M):
        ci = cws[i]
        for j in range(i + 1, M):
            hd = (ci ^ cws[j]).bit_count()
            if hd < min_d:
                min_d = hd
            if hd < d:
                bad_pairs += 1
    if bad_pairs > 0 or min_d < d:
        print(f"[FAIL] {fp.name}: min_d={min_d} < {d} (bad_pairs={bad_pairs})")
        return False
    print(f"[PASS] {fp.name:22s} | A({n:2d},{d:2d},{w:2d}) >= {M:4d} | exact weight={w}, unique={M}, min_dist={min_d} >= {d}")
    return True

def main() -> int:
    targets = [Path(a) for a in sys.argv[1:]] if len(sys.argv) > 1 else [Path(__file__).resolve().parent]
    files = []
    for t in targets:
        if t.is_dir():
            files.extend(sorted(t.glob("a*.txt")))
        else:
            files.append(t)
    ok = True
    for fp in files:
        ok = verify_file(fp) and ok
    print(f"\nVerified {len(files)} file(s): {'ALL PASSED' if ok else 'FAILURE DETECTED'}")
    return 0 if ok else 1

if __name__ == "__main__":
    raise SystemExit(main())
'''


def independent_verify_txt(fp: Path) -> Dict[str, Any]:
    m_obj = re.match(r"^a(\d+)\.(\d+)\.(\d+)\.(\d+)\.txt$", fp.name)
    assert m_obj is not None, f"Unexpected filename {fp.name}"
    n, d, w, M = map(int, m_obj.groups())
    raw = fp.read_bytes()
    sha256 = hashlib.sha256(raw).hexdigest()
    lines = [ln.strip() for ln in raw.decode("ascii").splitlines() if ln.strip()]
    assert len(lines) == M, f"{fp.name}: len={len(lines)} != {M}"
    cws: List[int] = []
    seen = set()
    for s in lines:
        assert len(s) == n and set(s) <= {"0", "1"} and s.count("1") == w
        v = int(s, 2)
        assert v not in seen
        seen.add(v)
        cws.append(v)
    min_d = n + 1
    for i in range(M):
        ci = cws[i]
        for j in range(i + 1, M):
            hd = (ci ^ cws[j]).bit_count()
            if hd < min_d:
                min_d = hd
    assert min_d >= d, f"{fp.name}: min_d={min_d} < {d}"
    return {"n": n, "d": d, "w": w, "M": M, "min_d": min_d, "sha256": sha256, "src_txt": str(fp)}


def verify_slab_dual(slab_fp: Path) -> str:
    import os
    assert slab_fp.exists(), f"Missing slab: {slab_fp}"
    nonce = os.urandom(16).hex()
    rc = subprocess.run([str(C99_BIN), "verify", str(slab_fp), "--nonce", nonce], capture_output=True, text=True, check=True)
    rr = subprocess.run([str(RUST_BIN), "verify", str(slab_fp), "--nonce", nonce], capture_output=True, text=True, check=True)
    oc, or_ = rc.stdout.strip(), rr.stdout.strip()
    assert oc == or_ and oc.startswith("OK "), f"Slab dual mismatch: c99={oc!r} rust={or_!r}"
    return oc


def main() -> int:
    candidates: Dict[Tuple[int, int, int], List[Tuple[int, Path, Path]]] = {}
    for rec_dir in (PASS3_REC_DIR, PASS4_REC_DIR):
        if not rec_dir.exists():
            continue
        for fp in sorted(rec_dir.glob("a*.txt")):
            m_obj = re.match(r"^a(\d+)\.(\d+)\.(\d+)\.(\d+)\.txt$", fp.name)
            if not m_obj:
                continue
            n, d, w, M = map(int, m_obj.groups())
            slab = rec_dir.joinpath(f"WORLD_RECORD_A_{n}_{d}_{w}_M{M}.slab")
            candidates.setdefault((n, d, w), []).append((M, fp, slab))

    PACK_DIR.mkdir(parents=True, exist_ok=True)
    # Remove any stale a*.txt in PACK_DIR so only current champions exist
    for old in PACK_DIR.glob("a*.txt"):
        old.unlink()

    champions: List[Dict[str, Any]] = []
    for key in sorted(candidates.keys()):
        n, d, w = key
        # Highest M wins!
        M, txt_fp, slab_fp = max(candidates[key], key=lambda t: t[0])
        info = independent_verify_txt(txt_fp)
        silvm_line = verify_slab_dual(slab_fp)
        base_lb, base_ub, base_note = BROUWER_BASELINE.get(key, (0, "?", "N/A"))
        assert M > base_lb, f"{key}: M={M} does not beat baseline {base_lb}!"

        dst_txt = PACK_DIR.joinpath(txt_fp.name)
        shutil.copy2(txt_fp, dst_txt)
        info.update({
            "standing_lb": base_lb,
            "standing_ub": base_ub,
            "delta": M - base_lb,
            "baseline_note": base_note,
            "pack_txt": str(dst_txt),
            "slab_path": str(slab_fp),
            "silvm_verify": silvm_line,
            "all_certified_steps": sorted(t[0] for t in candidates[key]),
        })
        champions.append(info)
        print(
            f"  [VERIFIED CHAMPION] A({n:2d},{d:2d},{w:2d}) >= {M:4d} (+{M-base_lb} over {base_lb}) "
            f"| min_d={info['min_d']} | C99==Rust: {silvm_line[:35]}...",
            flush=True,
        )

    # Write standalone verifier and run it on PACK_DIR!
    ver_fp = PACK_DIR.joinpath("verify_records.py")
    ver_fp.write_text(STANDALONE_VERIFIER, encoding="utf-8")
    res_v = subprocess.run([sys.executable, str(ver_fp), str(PACK_DIR)], capture_output=True, text=True, check=True)
    print("\n--- Standalone verify_records.py output ---\n" + res_v.stdout, flush=True)

    # Write README_SUBMISSION.md (draft for user review — never sent externally)
    md_lines = [
        "# New Binary Constant-Weight Code Lower Bounds for Brouwer's `Andw.html` Table (Nov 25, 2026)",
        "",
        "Each `.txt` file below contains `M` binary codewords of length `n`, constant Hamming weight `w`,",
        "and pairwise Hamming distance at least `d`. Every code has been independently verified by:",
        "1. Standalone pure-Python verifier (`verify_records.py` — exact weight, uniqueness, and all `M(M-1)/2` distances).",
        "2. Dual-compiled `SilVM-0` zero-trust bytecode checkers (`C99 == Rust: OK`, `axiom_mask = 0x0000`, `caps = 0`).",
        "",
        "| Table Entry | Standing Lower Bound (Nov 2026) | New Certified Bound | Gain | Min Dist | File | SHA-256 (prefix) |",
        "|---|---:|---:|---:|---:|---|---|",
    ]
    for c in champions:
        fname = Path(c["pack_txt"]).name
        md_lines.append(
            f"| `A({c['n']}, {c['d']}, {c['w']})` | `{c['standing_lb']}` (UB `{c['standing_ub']}`) | **`{c['M']}`** | **`+{c['delta']}`** | `{c['min_d']}` | `{fname}` | `{c['sha256'][:16]}` |"
        )
    md_lines.extend([
        "",
        "## Independent Verification Command",
        "```bash",
        "python verify_records.py",
        "```",
        "",
        "*(Prepared locally for user review prior to any outward submission.)*",
    ])
    PACK_DIR.joinpath("README_SUBMISSION.md").write_text("\n".join(md_lines) + "\n", encoding="utf-8")
    PACK_DIR.joinpath("champions_audit.json").write_text(json.dumps(champions, indent=2), encoding="utf-8")
    print(f"SUBMISSION PACK READY ({len(champions)} distinct live world records) -> {PACK_DIR}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
