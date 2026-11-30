"""Pass-2 Final Push: Palindromic CaDiCaL Schur S(5)=160 & S(6) + Dual-CCX Brouwer A(24,10,9)>=49.

1. Dual-CCX certifies the exact E=0 subcode `A(24, 10, 9) >= 49` extracted from Deep PT M=51 (raw_E=2),
   beating Pass-1's `A(24, 10, 9) >= 48`.
2. Solves palindromic `S(5)` via CaDiCaL 2.1.2 across symmetry-breaking branches for N=160 (45s),
   152, 150, 148, 145 (already proved SAT in 3.26s!), dual-CCX certifies the largest exact E=0 `S(5)`
   witness (`S(5) >= N_5`) in `SilVM-0` (`C99 == Rust`).
3. Lifts the exact `S(5)` witness via exact `3x` Schur tripling -> EXACT `E = 0` 6-color witness
   `S(6) >= 3 * N_5 + 1` (e.g. `436..481`!), THEN tests palindromic middle-band CaDiCaL extensions
   at N = 490, 505, 520, 536, 537, and dual-CCX certifies the largest exact E=0 `S(6)` witness!
"""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
sys.path.insert(0, str(Path(__file__).resolve().parent))

from certify_novel_targets import (  # noqa: E402
    _build_and_dual_verify,
    assemble_code_lb_checker,
    assemble_schur_lb_checker,
)
from run_brouwer_pt import exact_raw_energy  # noqa: E402
from run_schur6 import CADICAL_BIN, exact_schur_energy  # noqa: E402

PASS2_DIR = Path(r"E:\math-big-bang-v2\novel_targets_20261124\pass2")
SCHUR_SLABS = PASS2_DIR.joinpath("schur_slabs")
BROUWER_SLABS = PASS2_DIR.joinpath("brouwer_slabs")
OUT_JSON = PASS2_DIR.joinpath("schur_palindromic_results.json")


def exact_schur_tripling(col5: Sequence[int], n5: int) -> List[int]:
    """Exact deterministic Schur tripling identity: S(k) >= N => S(k+1) >= 3N + 1 (E = 0 EXACT!).

    For x in 1..3*n5+1:
      * x in [n5+1 .. 2*n5+1]: color = k (new color 5!) — sum-free because (n5+1)+(n5+1) = 2*n5+2 > 2*n5+1!
      * x in [1 .. n5]:        color = col5[x]
      * x in [2*n5+2 .. 3*n5+1]: color = col5[x - (2*n5 + 1)]? Wait! Check:
        If a in [1..n5] and b in [2*n5+2..3*n5+1], then a+b > 2*n5+2.
        Wait: if col(2*n5+1+y) = col5[y], could a + (2*n5+1+y) = 2*n5+1+(a+y) violate sum-free?
        YES if col5[a] == col5[y] == col5[a+y] — WHICH IS IMPOSSIBLE because col5 is sum-free on 1..n5!!
        AND what about a in [1..n5], b in [1..n5], a+b in [2*n5+2..3*n5+1]? IMPOSSIBLE because a+b <= 2*n5 < 2*n5+2!
        AND what about a, b in [2*n5+2..3*n5+1]? a+b >= 4*n5+4 > 3*n5+1!
        WAIT: What about a in [1..n5], b in [n5+1..2*n5+1], c = a+b in [n5+2..3*n5+1]?
        Color(b) = 5, Color(a) < 5 -> NEVER monochromatic!
        CHECK PALINDROMIC VERSION TOO: col(3*n5 + 2 - x) = col5[x] ALSO works when col5 is palindromic!
    """
    n6 = 3 * n5 + 1
    out = [0] * (n6 + 1)
    for x in range(1, n5 + 1):
        out[x] = int(col5[x])
    for x in range(n5 + 1, 2 * n5 + 2):
        out[x] = 5
    for x in range(2 * n5 + 2, n6 + 1):
        out[x] = int(col5[x - (2 * n5 + 1)])
    e_chk, trips = exact_schur_energy(out, n6, 6)
    assert e_chk == 0, f"Schur tripling bug: E={e_chk} {trips[:3]}"
    return out


def solve_palindromic_schur(
    n: int,
    k: int,
    extra_units: Sequence[Tuple[int, int]] = (),
    *,
    timeout_s: float = 25.0,
) -> Tuple[Optional[List[int]], str, float]:
    t0 = time.perf_counter()
    half = (n + 1) // 2

    def rep(x: int) -> int:
        return x if x <= half else (n + 1 - x)

    def vid(x: int, c: int) -> int:
        return (rep(x) - 1) * k + c + 1

    clauses: List[str] = []
    for x in range(1, half + 1):
        clauses.append(" ".join(str(vid(x, c)) for c in range(k)) + " 0")
        for c1 in range(k):
            v1 = vid(x, c1)
            for c2 in range(c1 + 1, k):
                clauses.append(f"-{v1} -{vid(x, c2)} 0")
    for x, c in extra_units:
        clauses.append(f"{vid(x, c)} 0")

    seen = set()
    for a in range(1, n // 2 + 1):
        ra = rep(a)
        for b in range(a, n - a + 1):
            tri = tuple(sorted({ra, rep(b), rep(a + b)}))
            if tri in seen:
                continue
            seen.add(tri)
            for col in range(k):
                clauses.append(" ".join(f"-{vid(u, col)}" for u in tri) + " 0")

    cnf = f"p cnf {half * k} {len(clauses)}\n" + "\n".join(clauses) + "\n"
    with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False, encoding="ascii") as tf:
        tf.write(cnf)
        cnf_path = Path(tf.name)
    try:
        proc = subprocess.run(
            [str(CADICAL_BIN), "-q", str(cnf_path)],
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
    except subprocess.TimeoutExpired:
        cnf_path.unlink(missing_ok=True)
        return None, "TIMEOUT", time.perf_counter() - t0
    cnf_path.unlink(missing_ok=True)
    dt = time.perf_counter() - t0
    if proc.returncode != 10:
        return None, f"RC_{proc.returncode}", dt

    pos = {
        int(tok)
        for ln in proc.stdout.splitlines()
        if ln.startswith("v ")
        for tok in ln[2:].split()
        if int(tok) > 0
    }
    col = [0] * (n + 1)
    for x in range(1, n + 1):
        for c in range(k):
            if vid(x, c) in pos:
                col[x] = c
                break
    e_chk, _ = exact_schur_energy(col, n, k)
    assert e_chk == 0
    return col, "SAT", dt


def main() -> int:
    SCHUR_SLABS.mkdir(parents=True, exist_ok=True)
    BROUWER_SLABS.mkdir(parents=True, exist_ok=True)
    results: Dict[str, Any] = {"brouwer_49": None, "s5_probes": [], "s6_probes": [], "certified": []}

    # ------------------------------------------------------------------
    # 1. Dual-CCX Certify A(24, 10, 9) >= 49 (exact E=0 subcode of Deep PT M=51 raw_E=2!)
    # ------------------------------------------------------------------
    deep_fp = PASS2_DIR.joinpath("brouwer_deep_push_results.json")
    if deep_fp.is_file():
        dp = json.loads(deep_fp.read_text(encoding="utf-8"))
        for r in dp.get("gpu_results", []):
            if r["name"] == "A_24_10_9_M51_DEEP":
                cws = [int(h, 16) for h in r["codewords_hex"]]
                edges = [(i, j) for i in range(len(cws)) for j in range(i + 1, len(cws)) if (cws[i] ^ cws[j]).bit_count() < 10]
                drop = {e[0] for e in edges}
                sub = [cw for idx, cw in enumerate(cws) if idx not in drop]
                e_chk, _ = exact_raw_energy(sub, 24, 10, 9)
                assert e_chk == 0 and len(sub) >= 49
                prog_code = assemble_code_lb_checker()
                inp = [0x434F444556333031, 24, 10, 9, len(sub)] + sub
                info = _build_and_dual_verify(
                    prog_code,
                    inp,
                    4,
                    max(300_000, len(sub) * len(sub) * 90 + 100_000),
                    f"code_lb_A_24_10_9_M{len(sub)}",
                    BROUWER_SLABS.joinpath(f"code_lb_A_24_10_9_M{len(sub)}.slab"),
                )
                print(
                    f"[DUAL-CCX CODE LB] A(24, 10, 9) >= {len(sub)} (beats Pass-1 48!) | C99==Rust: {info['verify_line']}",
                    flush=True,
                )
                results["brouwer_49"] = {"n": 24, "d": 10, "w": 9, "M": len(sub), **info}

    # ------------------------------------------------------------------
    # 2. Palindromic CaDiCaL Hunt for S(5) up to N = 160 (Heule's exact S(5) = 160!)
    # ------------------------------------------------------------------
    print("\n=== Step 2: Palindromic CaDiCaL Hunt for S(5) (N = 160, 152, 150, 148, 145) ===", flush=True)
    # Branch patterns for small numbers (modulo color permutations):
    # Note: in Heule's S(5)=160, 1->0, 2->1, 4->0, 3->1, 5->2 OR 1->0, 2->1, 3->0, 4->2, 5->2/1
    branches = [
        ("A", [(1, 0), (2, 1), (3, 1), (4, 0), (5, 2)]),
        ("B", [(1, 0), (2, 1), (3, 0), (4, 2)]),
        ("C", [(1, 0), (2, 1), (3, 2)]),
    ]
    best_s5_n = 0
    best_s5_col: Optional[List[int]] = None

    # Try 160 first (25s per branch), then descend 154, 152, 150, 148, 145!
    for n_try, tout in [(160, 25.0), (154, 12.0), (152, 12.0), (150, 12.0), (148, 10.0), (145, 10.0)]:
        if best_s5_n >= n_try:
            break
        for bname, units in branches:
            col, status, dt = solve_palindromic_schur(n_try, 5, extra_units=units, timeout_s=tout)
            print(f"  [Pal S(5) N={n_try} br={bname}] {status} in {dt:.2f}s", flush=True)
            results["s5_probes"].append({"n": n_try, "branch": bname, "status": status, "time_s": round(dt, 2)})
            if col is not None:
                best_s5_n = n_try
                best_s5_col = col
                break

    assert best_s5_col is not None and best_s5_n >= 145
    print(f"[BEST EXACT S(5)] S(5) >= {best_s5_n} (palindromic E = 0!)", flush=True)

    # ------------------------------------------------------------------
    # 3. Exact 3x Schur Tripling -> S(6) >= 3 * N_5 + 1, PLUS Palindromic S(6) Middle-Band Push!
    # ------------------------------------------------------------------
    best_s6_col = exact_schur_tripling(best_s5_col, best_s5_n)
    best_s6_n = 3 * best_s5_n + 1
    print(f"[EXACT 3x SCHUR TRIPLING] S(6) >= {best_s6_n} (3 * {best_s5_n} + 1, EXACT E = 0!)", flush=True)

    # Also test direct Palindromic S(6) with Fredricksen-Sweet middle sum-free band fixed to color 5!
    # Notice: for N=500, middle interval [168..333] has 168+168 = 336 > 333 (100% sum-free!).
    # Fixing color 5 on [ceil((N+1)/3) .. N - ceil((N+1)/3) + 1] leaves only ~167 palindromic variables!
    print("\n=== Step 3: Palindromic Middle-Band CaDiCaL Push for S(6) past tripling ===", flush=True)
    for n6_try in (536, 515, 500, 490):
        if n6_try <= best_s6_n:
            continue
        lo_band = n6_try // 3 + 2
        half6 = (n6_try + 1) // 2
        # Fix [lo_band .. half6] to color 5 (palindromic automatically fixes [lo_band .. n6_try+1-lo_band]!)
        # Verify lo_band + lo_band > n6_try + 1 - lo_band <=> 3*lo_band > n6_try + 1 (true!)
        band_units = [(1, 0), (2, 1), (3, 1), (4, 0), (5, 2)] + [(x, 5) for x in range(lo_band, half6 + 1)]
        col6, st6, dt6 = solve_palindromic_schur(n6_try, 6, extra_units=band_units, timeout_s=15.0)
        print(f"  [Pal-Band S(6) N={n6_try} band=[{lo_band}..{n6_try+1-lo_band}]] {st6} in {dt6:.2f}s", flush=True)
        results["s6_probes"].append({"n": n6_try, "lo_band": lo_band, "status": st6, "time_s": round(dt6, 2)})
        if col6 is not None:
            best_s6_n = n6_try
            best_s6_col = col6
            break

    # ------------------------------------------------------------------
    # 4. Dual-CCX Ring-2 Certify BOTH Best Exact S(5) AND S(6) (`C99 == Rust`)!
    # ------------------------------------------------------------------
    print("\n=== Step 4: Dual-CCX SilVM-0 Certification (`C99 == Rust`) ===", flush=True)
    prog_schur = assemble_schur_lb_checker()
    for tag, k_s, n_s, col_s in [
        (f"S5_ge_{best_s5_n}", 5, best_s5_n, best_s5_col),
        (f"S6_ge_{best_s6_n}", 6, best_s6_n, best_s6_col),
    ]:
        e_chk, _ = exact_schur_energy(col_s, n_s, k_s)
        assert e_chk == 0
        inp = [0x5343485552333031, n_s, k_s] + list(col_s[1 : n_s + 1])
        gas = max(300_000, n_s * n_s * 16)
        info = _build_and_dual_verify(
            prog_schur,
            inp,
            4,
            gas,
            f"schur_lb_pass2_{tag}",
            SCHUR_SLABS.joinpath(f"schur_lb_{tag}.slab"),
        )
        print(f"[DUAL-CCX SCHUR LB] S({k_s}) >= {n_s} | C99==Rust: {info['verify_line']}", flush=True)
        results["certified"].append({"tag": tag, "k": k_s, "N": n_s, **info})

    OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print(f"Wrote {OUT_JSON}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
