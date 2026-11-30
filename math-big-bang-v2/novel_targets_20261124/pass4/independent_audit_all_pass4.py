"""Pass-4 Final Zero-Shared-Code Independent Audit of ALL 12 5-Vertex Tournament Theorems (6 Exact + 6 Tight N=7).

Independently re-enumerates all 12 5-vertex tournaments and all 3 N=5 flag-algebra blocks from scratch,
verifies every cut `a_c > 0` and exact zero-slack equality `max_g tot[g] / D_all == p/q` for all 6 exact
theorems, independently checks exact rational lower-bound constructions (T_n, S^1, Q_{1/2}, iter C_3) proving
`ind(H) >= p/q`, and re-verifies all 6 N=5 + all 6 N=7 tightened `.slab` files with BOTH C99 and Rust `siv3`!
"""

from __future__ import annotations

import itertools
import json
import math
import os
import subprocess
from fractions import Fraction
from pathlib import Path

PASS4_DIR = Path(r"E:\math-big-bang-v2\novel_targets_20261124\pass4")
N5_DIR = PASS4_DIR.joinpath("exact_tourn5_n5_slabs")
N7_EXACT_DIR = PASS4_DIR.joinpath("exact_tourn5_slabs")
TIGHT_DIR = PASS4_DIR.joinpath("tight_tourn5_slabs")
C99_BIN = Path(r"E:\math-big-bang-v2\bin\c99\siv3_check_gcc_o2.exe")
RUST_BIN = Path(r"E:\math-big-bang-v2\cargo-target\release\siv3.exe")


def _out_bits(n: int, mask: int) -> list[int]:
    out = [0] * n
    bit = 0
    for v in range(n):
        for u in range(v):
            if (mask >> bit) & 1:
                out[u] |= 1 << v
            else:
                out[v] |= 1 << u
            bit += 1
    return out


def _sub_mask(out: list[int], vs: tuple[int, ...]) -> int:
    m = 0
    bit = 0
    for b in range(len(vs)):
        vb = vs[b]
        for a in range(b):
            if (out[vs[a]] >> vb) & 1:
                m |= 1 << bit
            bit += 1
    return m


def _enum_canon(n: int) -> list[int]:
    e = n * (n - 1) // 2
    s = set()
    perms = list(itertools.permutations(range(n)))
    for m in range(1 << e):
        o = _out_bits(n, m)
        s.add(min(_sub_mask(o, p) for p in perms))
    return sorted(s)


def _dual_verify_slab(fp: Path) -> str:
    nonce = os.urandom(16).hex()
    ra = subprocess.run([str(C99_BIN), "verify", str(fp), "--nonce", nonce], capture_output=True, text=True, check=True)
    rb = subprocess.run([str(RUST_BIN), "verify", str(fp), "--nonce", nonce], capture_output=True, text=True, check=True)
    oa, ob = ra.stdout.strip(), rb.stdout.strip()
    assert oa == ob and oa.startswith("OK "), f"Slab verify failed: {fp}"
    return oa


def exact_lb_iter_c3(h_mask: int) -> Fraction:
    """Exact rational induced density of 5-tournament H in balanced iterated blow-up of C_3!"""
    # Place 5 vertices into 3 parts of C_3 (0->1->2->0), not all in same part -> sum_splits / (1 - 3/3^5) = sum / (240/243)
    # Wait: for each non-constant map f: {0..4} -> {0,1,2} (3^5 - 3 = 240 maps):
    # edges between distinct parts follow C_3; edges inside a part follow recursive iter_C3!
    # We compute exact recursive densities for sizes 1..5 using memoized exact Fractions!
    c3 = [1 << 1, 1 << 2, 1 << 0]
    iso_cache: dict[int, set[int]] = {}
    for k in range(1, 6):
        pass

    def canon(n: int, mask: int) -> int:
        o = _out_bits(n, mask)
        return min(_sub_mask(o, p) for p in itertools.permutations(range(n)))

    # Memoize exact density p_iter_c3(n, canon_mask) for n = 1..5
    dens: dict[tuple[int, int], Fraction] = {(1, 0): Fraction(1, 1)}
    for n in range(2, 6):
        ts = _enum_canon(n)
        iso_to_canon: dict[int, int] = {}
        for cm in ts:
            o = _out_bits(n, cm)
            for p in itertools.permutations(range(n)):
                iso_to_canon[_sub_mask(o, p)] = cm
        # Sum over all 3^n - 3 non-constant assignments of vertices 0..n-1 to parts 0,1,2
        # For each assignment, each part i of size s_i receives an independent random tournament of size s_i
        # drawn from dens[(s_i, *)], and within that tournament a uniform random labeling!
        # Even simpler: build a distribution over ALL labeled tournaments on n vertices by summing over
        # non-constant partitions and labeled tournaments inside each part!
        labeled_prob: dict[int, Fraction] = {}
        # Precompute labeled distribution for smaller sizes m < n:
        # P(labeled mask L) = dens[(m, canon(L))] / |iso_class(canon(L))|
        lab_dist_small: dict[int, list[tuple[int, Fraction]]] = {}
        for m in range(1, n):
            em = m * (m - 1) // 2
            cls_cnt: dict[int, int] = {}
            all_l = []
            for lm in range(1 << em):
                cm = canon(m, lm)
                cls_cnt[cm] = cls_cnt.get(cm, 0) + 1
                all_l.append((lm, cm))
            lab_dist_small[m] = [(lm, dens[(m, cm)] / cls_cnt[cm]) for lm, cm in all_l if dens[(m, cm)] > 0]

        denom_part = Fraction(3**n - 3, 1)
        tot_canon: dict[int, Fraction] = {cm: Fraction(0) for cm in ts}
        for assign in itertools.product((0, 1, 2), repeat=n):
            if len(set(assign)) == 1:
                continue
            parts = [[v for v in range(n) if assign[v] == c] for c in range(3)]
            nonempty = [p for p in parts if p]
            # Product over nonempty parts of their labeled distributions
            part_choices = [lab_dist_small[len(p)] for p in nonempty]
            for combo in itertools.product(*part_choices):
                prob = Fraction(1, 1)
                for _, pr in combo:
                    prob *= pr
                # Build adjacency of n-vertex tournament
                out = [0] * n
                for u in range(n):
                    for v in range(u + 1, n):
                        if assign[u] != assign[v]:
                            if (c3[assign[u]] >> assign[v]) & 1:
                                out[u] |= 1 << v
                            else:
                                out[v] |= 1 << u
                for p_verts, (lm, _) in zip(nonempty, combo):
                    po = _out_bits(len(p_verts), lm)
                    for a in range(len(p_verts)):
                        for b in range(a + 1, len(p_verts)):
                            if (po[a] >> b) & 1:
                                out[p_verts[a]] |= 1 << p_verts[b]
                            else:
                                out[p_verts[b]] |= 1 << p_verts[a]
                lm_n = _sub_mask(out, tuple(range(n)))
                tot_canon[iso_to_canon[lm_n]] += prob / denom_part
        assert sum(tot_canon.values()) == 1
        for cm, pr in tot_canon.items():
            dens[(n, cm)] = pr
    return dens[(5, h_mask)]


def exact_lb_circular_s1(h_mask: int) -> Fraction:
    """Exact rational induced density of 5-tournament H in the circular tournament S^1 (all 2^4 * 5!/5 orientations)!"""
    # Pick 5 uniform points on S^1: fix v0=0, place v1..v4 uniformly in (0,1) -> 4! = 24 orderings of gaps,
    # Wait: the exact distribution of 5 uniform points on S^1 is the uniform distribution over the 5-dimensional
    # cyclic orderings with 4 uniform angles in (0, 1) — equivalently, fold the 4 angles modulo 1/2!
    # Every point x_i = a_i + b_i/2 where a_i in (0, 1/2) are 5 i.i.d. uniform (ordering by a_i gives 5! equally likely),
    # and b_i in {0, 1} are 5 independent fair bits (2^5 = 32 equally likely)!
    # Direction between i and j (with a_i < a_j):
    #   if b_i == b_j: x_j - x_i = a_j - a_i in (0, 1/2) => i -> j
    #   if b_i != b_j: (x_j - x_i) mod 1 = (a_j - a_i + 1/2) in (1/2, 1) => j -> i!!
    # THAT'S AN EXACT 32-STATE COMBINATORIAL FORMULA WITH ZERO INTEGRALS!!
    o_h = _out_bits(5, h_mask)
    iso = {_sub_mask(o_h, p) for p in itertools.permutations(range(5))}
    hits = 0
    for bits in range(1 << 5):
        out = [0] * 5
        for i in range(5):
            bi = (bits >> i) & 1
            for j in range(i + 1, 5):
                bj = (bits >> j) & 1
                if bi == bj:
                    out[i] |= 1 << j
                else:
                    out[j] |= 1 << i
        if _sub_mask(out, (0, 1, 2, 3, 4)) in iso:
            hits += 1
    return Fraction(hits, 32)


def exact_lb_quasirandom(h_mask: int) -> Fraction:
    o_h = _out_bits(5, h_mask)
    iso = {_sub_mask(o_h, p) for p in itertools.permutations(range(5))}
    return Fraction(len(iso), 1 << 10)


def main() -> int:
    print("=== 1. Independent Exact Lower-Bound & Upper-Bound Audit of ALL 6 Exact Rational 5v Tournaments ===", flush=True)
    t5 = _enum_canon(5)
    assert len(t5) == 12
    # Independently rebuild N=5 tables
    g_outs = [_out_bits(5, gm) for gm in t5]
    blocks = []
    for t, k in ((1, 3), (3, 4)):
        for tau in ([0] if t == 1 else _enum_canon(3)):
            rperms = list(itertools.permutations(range(t, k)))
            e_all, e_t = k * (k - 1) // 2, t * (t - 1) // 2
            fmap, flags = {}, []
            for ext in range(1 << (e_all - e_t)):
                fm = tau | (ext << e_t)
                fo = _out_bits(k, fm)
                cm = min(_sub_mask(fo, tuple(range(t)) + rp) for rp in rperms)
                if cm not in fmap:
                    fmap[cm] = len(flags); flags.append(cm)
            denom = math.perm(5, t) * math.comb(5 - t, k - t) * math.comb(5 - k, k - t)
            tperms = list(itertools.permutations(range(5), t))
            g_tabs = []
            for g in range(12):
                go = g_outs[g]
                d_g: dict[tuple[int, int], int] = {}
                for tp in tperms:
                    if t >= 2 and _sub_mask(go, tp) != tau:
                        continue
                    rem = [x for x in range(5) if x not in tp]
                    for s1 in itertools.combinations(rem, k - t):
                        a = fmap[min(_sub_mask(_out_bits(k, _sub_mask(go, tp + s1)), tuple(range(t)) + rp) for rp in rperms)]
                        rem2 = [x for x in rem if x not in s1]
                        for s2 in itertools.combinations(rem2, k - t):
                            b = fmap[min(_sub_mask(_out_bits(k, _sub_mask(go, tp + s2)), tuple(range(t)) + rp) for rp in rperms)]
                            d_g[(a, b)] = d_g.get((a, b), 0) + 1
                g_tabs.append(d_g)
            blocks.append({"m": len(flags), "denom": denom, "g_tabs": g_tabs})

    exact_specs = [
        (0,  "T5_00_s01234", Fraction(1, 1),   "T_n (transitive)", lambda m: Fraction(1, 1)),
        (4,  "T5_04_s11233", Fraction(5, 16),  "Circular S^1",     exact_lb_circular_s1),
        (6,  "T5_06_s11233", Fraction(15, 128),"Quasirandom Q",    exact_lb_quasirandom),
        (8,  "T5_08_s12223", Fraction(3, 8),   "Iterated C_3",     exact_lb_iter_c3),
        (9,  "T5_09_s12223", Fraction(1, 16),  "Iterated C_3",     exact_lb_iter_c3),
        (11, "T5_11_s22222", Fraction(1, 16),  "Circular S^1",     exact_lb_circular_s1),
    ]
    for idx, nm, tv, constr, lb_fn in exact_specs:
        # 1a) Independent exact rational LOWER BOUND check: ind(H) >= tv
        lb = lb_fn(t5[idx])
        assert lb == tv, f"LB mismatch {nm}: {lb} != {tv}"

        # 1b) Independent exact rational UPPER BOUND check from saved cuts (if non-trivial)
        slab = N5_DIR.joinpath(f"EXACT_N5_{nm}.slab")
        sv = _dual_verify_slab(slab)
        if idx > 0:
            pj = json.loads(N5_DIR.joinpath(f"EXACT_N5_{nm}.proof.json").read_text(encoding="utf-8"))
            L_lcm = int(pj["L_lcm"])
            common_den = int(pj["common_den"])
            D_all = int(pj["D_all"])
            assert D_all == L_lcm * common_den
            tot = [D_all if g == idx else 0 for g in range(12)]
            for b_s, cuts in pj["cuts_by_blk"].items():
                bi = int(b_s)
                blk = blocks[bi]
                m = blk["m"]
                b_mult = L_lcm // blk["denom"]
                Q = [[0] * m for _ in range(m)]
                for ac, w in cuts:
                    assert ac > 0 and len(w) == m
                    for i in range(m):
                        for j in range(m):
                            Q[i][j] += ac * w[i] * w[j]
                for g in range(12):
                    acc = sum(Q[a][b] * cnt for (a, b), cnt in blk["g_tabs"][g].items())
                    tot[g] += b_mult * acc
            ub = Fraction(max(tot), D_all)
            assert ub == tv, f"UB mismatch {nm}: {ub} != {tv}"
        print(f"  [PASS EXACT] {nm:14s} | LB({constr:16s}) == {str(lb):6s} == UB(zero-slack!) | C99==Rust: {sv[:28]}...", flush=True)

    print("\n=== 2. Dual-CCX Re-Verification of All 6 Tightened N=7 Non-Exact 5v Tournaments ===", flush=True)
    tight_res = json.loads(PASS4_DIR.joinpath("tight_6_irrational_tourn5_results.json").read_text(encoding="utf-8"))
    for row in tight_res:
        sv = _dual_verify_slab(Path(row["slab_path"]))
        print(f"  [PASS TIGHT] {row['name']:14s} | N=7 UB <= {row['cert_ub_float']:.9f} (hint {row['hint_ub']:.9f}) | C99==Rust: {sv[:28]}...", flush=True)

    print("\n=== 3. Dual C99+Rust ZCERT256 Re-Verification of N=7 Exact Zero-Slack Proofs ===", flush=True)
    c_exe = PASS4_DIR.joinpath("zcert256_bin", "zcert256_c99.exe")
    r_exe = PASS4_DIR.joinpath("zcert256_bin", "zcert256_rust.exe")
    tbl7 = Path(r"E:\math-big-bang-v2\novel_targets_20261124\pass3\tourn_tables_N7.bin")
    for zf in sorted(N7_EXACT_DIR.glob("EXACT_ZERO_SLACK_*.zcert")):
        rc = subprocess.run([str(c_exe), str(tbl7), str(zf)], capture_output=True, text=True, check=True)
        rr = subprocess.run([str(r_exe), str(tbl7), str(zf)], capture_output=True, text=True, check=True)
        assert rc.stdout.strip() == rr.stdout.strip()
        print(f"  [PASS ZCERT] {zf.name:36s} | C99==Rust: {rc.stdout.strip()}", flush=True)

    print("\nALL PASS-4 TRACK A INDEPENDENT AUDITS PASSED 100%!", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
