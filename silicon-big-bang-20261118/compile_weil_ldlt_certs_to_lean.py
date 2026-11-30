r"""Pure-Silicon Mathematical "Big Bang" — Apex 1B Concrete Weil & Dirichlet `LDL^T`
Zero-Residual Sum-of-Squares Certificate Compiler (`compile_weil_ldlt_certs_to_lean.py`
-> `lean/Apex1ConcreteWeilLDLTVerify.lean`, Epochs 75..76, `TAG_LEAN_WEIL_CERT = 78`).

Constructs 4 concrete explicit-formula lower-bound matrices (`4x4` `zeta(s)`, `6x6`
`zeta(s)`, `6x6` `L(s, chi_4)`, and `8x8` `zeta(s)` reaching `p^m <= 53`), decomposes
each into an EXACT zero-residual integer Gram Sum-of-Squares `W_lo == sum_r w_r phi_r phi_r^T`
with strictly positive coordinate-coercive prefix `D'_0, ..., D'_{N-1} >= 1`, and emits
`lean/Apex1ConcreteWeilLDLTVerify.lean` where the zero-dependency Lean 4 kernel verifies:
  1. Exact entry-by-entry matrix equivalence `BMatEquiv (bgram_sum_mat d rows) W_lo` (`rfl`!),
  2. Universal strict positivity `∀ c ≠ 0, 1 <= bquad_form_eval W_lo c`!

HONEST SCOPE (clarified by Summit 4): the matrices come from the Apex 1 assembly with the Sobolev H^1 majorant
`t^2 + 1/4` (diagonal `+2/h`) standing in for the true Barner-Weil digamma archimedean functional, and each Lean
certificate decomposes the ENTRYWISE LOWER BOUND `W_lo` of that surrogate (not a sound enclosure of the interval
matrix by itself).  They therefore certify a regularised surrogate, NOT the Weil explicit-formula operator.  The true
Barner-Weil matrices are certified in `run_summit4_real_barner_weil_gershgorin.py` with the Gershgorin interval-radius
bridge of `lean/Summit4MatrixResidualBridgeVerify.lean`.
"""

from __future__ import annotations

import json
import math
import os
import subprocess
import sys
import time
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Tuple

from compile_arena_to_lean import BIN_DIR, EVIDENCE_DIR, LEAN_DIR, LEAN_EXE, int_to_lean_bbin
from run_apex1_s1024_weil128 import TAG_LEAN_WEIL_CERT, TAG_NAMES_A1, exp_rat_enclosure_432, isqrt_iv_432, log_iv_432, tent_spline_iv_432
from run_horizon3_s512_dirichlet_weil64 import DIRICHLET_TABLES
from run_wave13_grobner_tropical import load_arena_json

SH_INTER = 432
# Integer scale of the entrywise lower-bound matrix W_lo is 2^APEX1_SCALE_SHIFT.  Kept small (2^16) so that every
# concrete certificate theorem emits well under atom-emit's 12,000,000-node cap (was 2^20 / 2^22: weil8 capped).
APEX1_SCALE_SHIFT = int(os.environ.get("BB_A1_SCALE_SHIFT", "16"))
# Olean output dir (default: the shared bin dir); a private dir lets parallel workers avoid racing on bin/*.olean.
A1_OLEAN_DIR = Path(os.environ.get("BB_A1_OLEAN_DIR", str(BIN_DIR)))


def int_to_bpos_str(v: int) -> str:
    assert v >= 1
    if v == 1:
        return "BPos.one"
    sub = int_to_bpos_str(v >> 1)
    return f"(BPos.x1 {sub})" if (v & 1) else f"(BPos.x0 {sub})"


def int_to_bsign_str(v: int) -> str:
    if v == 0:
        return "bsign_zero"
    if v > 0:
        return f"(bsign_nonneg_of {int_to_lean_bbin(v)})"
    return f"(bsign_neg (bsign_nonneg_of {int_to_lean_bbin(-v)}))"


def vec_to_lean(vals: List[int]) -> str:
    res = "BVec.vnil"
    for x in reversed(vals):
        res = f"(BVec.vcons {int_to_bsign_str(x)} {res})"
    return res


def mat_to_lean(rows: List[List[int]]) -> str:
    res = "BMat.mnil"
    for r in reversed(rows):
        res = f"(BMat.mcons {vec_to_lean(r)} {res})"
    return res


def build_scaled_weil_lo_matrix(dim: int, h: Fraction, q: int, scale_mul: int) -> Tuple[List[List[int]], Dict[str, Any]]:
    primes = [n for n in range(2, 60) if all(n % d != 0 for d in range(2, math.isqrt(n) + 1))]
    pps = sorted((p**m, p, m) for p in primes for m in range(1, 7) if p**m <= 59)
    ln_p = {p: log_iv_432(p) for p in primes}
    ir_pm = {pm: isqrt_iv_432(pm) for pm, _, _ in pps}
    lq0, _ = (0, 0) if q == 1 else log_iv_432(q)
    tab = DIRICHLET_TABLES[q]

    h_num, h_den = h.numerator, h.denominator
    max_supp = (dim + 1) * h
    max_supp_lo = (max_supp.numerator << SH_INTER) // max_supp.denominator
    max_supp_hi = -((-(max_supp.numerator << SH_INTER)) // max_supp.denominator)
    peak_hi = tent_spline_iv_432(0, h_num, h_den)[1]

    eh0, eh1 = exp_rat_enclosure_432(h / 4)
    em0, em1 = exp_rat_enclosure_432(-h / 4)
    bf0 = (Fraction(4, 1) / h) * max(Fraction(0), eh0 - em1) ** 2
    bf2_0 = bf0 * bf0

    in_supp = [pm for pm, p, m in pps if m * ln_p[p][0] < max_supp_lo]

    lags_lo: List[int] = []
    for d in range(dim):
        dl_lo = (d * h_num << SH_INTER) // h_den
        dl_hi = -((-(d * h_num << SH_INTER)) // h_den)
        s0, s1 = 0, 0
        for pm, p, m in pps:
            ch = tab[pm % q]
            if ch == 0:
                continue
            lp0, lp1 = ln_p[p]
            x0, x1 = m * lp0, m * lp1
            if x0 >= max_supp_hi:
                continue
            ir0, ir1 = ir_pm[pm]
            w0 = (lp0 * ir0) >> SH_INTER
            w1 = -((-(lp1 * ir1)) >> SH_INTER)

            u0, u1 = x0 - dl_hi, x1 - dl_lo
            v00, v01 = tent_spline_iv_432(u0, h_num, h_den)
            v10, v11 = tent_spline_iv_432(u1, h_num, h_den)
            cp0, cp1 = min(v00, v10), max(v01, v11)
            if u0 <= 0 <= u1:
                cp1 = max(cp1, peak_hi)

            nu0, nu1 = -x1 - dl_hi, -x0 - dl_lo
            nv00, nv01 = tent_spline_iv_432(nu0, h_num, h_den)
            nv10, nv11 = tent_spline_iv_432(nu1, h_num, h_den)
            cn0, cn1 = min(nv00, nv10), max(nv01, nv11)
            if nu0 <= 0 <= nu1:
                cn1 = max(cn1, peak_hi)

            t0_v = (w0 * (cp0 + cn0)) >> SH_INTER
            t1_v = -((-(w1 * (cp1 + cn1))) >> SH_INTER)
            if ch == 1:
                s0 += t0_v
                s1 += t1_v
            else:
                s0 -= t1_v
                s1 -= t0_v

        if d == 0:
            mt = Fraction(2, 1) / h + Fraction(1, 6) * h
            phi0 = Fraction(2, 3) * h
        elif d == 1:
            mt = Fraction(-1, 1) / h + Fraction(1, 24) * h
            phi0 = Fraction(1, 6) * h
        else:
            mt = Fraction(0)
            phi0 = Fraction(0)

        mt0 = (mt.numerator << SH_INTER) // mt.denominator
        if q == 1:
            ep0, _ = exp_rat_enclosure_432(Fraction(d, 2) * h)
            en0, _ = exp_rat_enclosure_432(Fraction(-d, 2) * h)
            pl_f = bf2_0 * (ep0 + en0)
            pl0 = (pl_f.numerator << SH_INTER) // pl_f.denominator
        else:
            pl0 = (lq0 * phi0.numerator) // phi0.denominator

        v0_432 = mt0 + pl0 - s1
        lags_lo.append((v0_432 * scale_mul) >> SH_INTER)

    mat = [[lags_lo[abs(j - k)] for k in range(dim)] for j in range(dim)]
    return mat, {
        "dim": dim,
        "modulus_q": q,
        "step_h": f"{h.numerator}/{h.denominator}",
        "scale_mul": scale_mul,
        "prime_powers_in_support": len(in_supp),
        "max_prime_power_in_support": max(in_supp),
    }


def synthesize_exact_integer_sos_cert(W: List[List[int]]) -> Tuple[List[int], List[List[int]], List[int], List[List[int]]]:
    """Synthesizes an EXACT zero-residual integer Gram SOS certificate:
      `W == sum_{j=0}^{N-1} D'_j e_j e_j^T + sum_{r} w_r phi_r phi_r^T`
    with `D'_j >= 1` for all `j = 0..N-1` and `w_r >= 1` (`0` floats: pure Fraction `LDL^T`!)"""
    N = len(W)
    for M in (256, 512, 1024):
      for delta_div in (12, 16, 24, 32, 48, 64):
        delta = max(4, W[0][0] // delta_div)
        # Exact rational `LDL^T` of `W - delta * I`!
        A = [[Fraction(W[i][j] - (delta if i == j else 0)) for j in range(N)] for i in range(N)]
        L = [[Fraction(1 if i == j else 0) for j in range(N)] for i in range(N)]
        piv = [Fraction(0)] * N
        pd_ok = True
        for k in range(N):
            d = A[k][k]
            if d <= 0:
                pd_ok = False
                break
            piv[k] = d
            for i in range(k + 1, N):
                L[i][k] = A[i][k] / d
                for j in range(k + 1, i + 1):
                    A[i][j] -= L[i][k] * L[j][k] * d
        if not pd_ok:
            continue

        # Scale `W` by `M^2`? No: keep `wk = 1` by absorbing `sqrt`? Even cleaner:
        # `wk * (M * L)^2 ≈ piv[k]` => scale `W` or use `wk = round(piv[k] * S / M^2)`!
        # Notice: if `scale_mul >= 65536`, `piv[k] ~ 350,000` and `M = 256` => `M^2 = 65,536` => `wk` is small,
        # OR choose `M = 64` and `scale_mul = 65536` (`piv[k] / 4096 ~ 90`, `delta ~ 20,000`, `|R_ij| < 600`!!)!
        sos_w: List[int] = []
        sos_v: List[List[int]] = []
        G0 = [[0] * N for _ in range(N)]

        for k in range(N):
            phi = [0] * N
            for j in range(k, N):
                val = L[j][k] * M
                phi[j] = (2 * val.numerator + val.denominator) // (2 * val.denominator) if val >= 0 else -((2 * (-val.numerator) + val.denominator) // (2 * val.denominator))
            wk = max(0, int((2 * piv[k].numerator + piv[k].denominator * M * M) // (2 * piv[k].denominator * M * M)))
            if wk > 0:
                sos_w.append(wk)
                sos_v.append(phi)
                for a in range(N):
                    for b in range(N):
                        G0[a][b] += wk * phi[a] * phi[b]

        R = [[W[a][b] - G0[a][b] for b in range(N)] for a in range(N)]
        diag_rem = [R[i][i] for i in range(N)]
        tail_w: List[int] = []
        tail_v: List[List[int]] = []
        for i in range(N):
            for j in range(i + 1, N):
                rij = R[i][j]
                if rij == 0:
                    continue
                ar = abs(rij)
                diag_rem[i] -= ar
                diag_rem[j] -= ar
                v = [0] * N
                v[i] = 1
                v[j] = 1 if rij > 0 else -1
                tail_w.append(ar)
                tail_v.append(v)

        if all(x >= 1 for x in diag_rem):
            tail_w.extend(sos_w)
            tail_v.extend(sos_v)
            recon = [[0] * N for _ in range(N)]
            for i in range(N):
                recon[i][i] += diag_rem[i]
            for w, v in zip(tail_w, tail_v):
                for a in range(N):
                    for b in range(N):
                        recon[a][b] += w * v[a] * v[b]
            assert recon == W
            return diag_rem, [[1 if b == a else 0 for b in range(N)] for a in range(N)], tail_w, tail_v
    raise AssertionError("Could not find diagonal cushion — increase scale_mul!")


def main() -> None:
    t0 = time.perf_counter()
    targets = [
        ("weil4_zeta", 4, Fraction(3, 8), 1, 1 << APEX1_SCALE_SHIFT),
        ("weil6_zeta", 6, Fraction(3, 8), 1, 1 << APEX1_SCALE_SHIFT),
        ("weil6_chi4", 6, Fraction(3, 8), 4, 1 << APEX1_SCALE_SHIFT),
        ("weil8_zeta", 8, Fraction(9, 20), 1, 1 << APEX1_SCALE_SHIFT),
    ]

    lines: List[str] = [
        "/-",
        "  AUTO-GENERATED BY `compile_weil_ldlt_certs_to_lean.py` — DO NOT HAND-EDIT.",
        "  Pure-Silicon Mathematical \"Big Bang\" — Apex 1B Concrete Weil & Dirichlet",
        "  Zero-Residual Gram Sum-of-Squares Positivity Certificates Checked Inside Lean 4",
        "  (`lean/Apex1ConcreteWeilLDLTVerify.lean`, Epochs 75..76).",
        "",
        "  NO Mathlib. NO built-in `Nat`, `Int`, `Rat`, `Real`, or `Bool` arithmetic.",
        "",
        "  HONEST SCOPE (clarified by Summit 4): the matrices checked here come from the Apex 1 assembly whose",
        "  archimedean term is the Sobolev H^1 majorant t^2 + 1/4 (diagonal +2/h), NOT the true Barner-Weil digamma",
        "  functional, and each certificate is a zero-residual Gram decomposition of the ENTRYWISE LOWER BOUND `W_lo`",
        "  of that surrogate (an entrywise lower bound is not by itself a sound enclosure of the interval matrix).",
        "  So these theorems do not certify the Weil explicit-formula operator. The true Barner-Weil matrices are",
        "  certified through the sound Gershgorin interval-radius bridge in `lean/Summit4MatrixResidualBridgeVerify.lean`",
        "  and `evidence/summit4_real_barner_weil_receipt.json`.",
        "",
        "  Mandatory Scope Note: Fixed-width / bounded-prime-power Weil or Dirichlet positivity",
        "  certificates say nothing about the zeros of zeta(s) or L(s, chi) over Q.",
        "-/",
        "",
        "import BigBangScratchVerify",
        "import Frontier3LDLTCheckerVerify",
        "import Horizon2ExplicitRobinCriteriaVerify",
        "",
        "namespace SiliconBigBang",
        "",
        "-- NOTE: all four constructor pairs are listed explicitly (no `_` wildcard row), so Lean emits no `_sparseCasesOn`",
        "-- auxiliary (which would pull `Nat.land` / `Nat.shiftRight` / `Nat.bitwise` into the .sat4 dependency closure).",
        "def bvec_equiv : BVec → BVec → Prop",
        "  | BVec.vnil,       BVec.vnil       => True",
        "  | BVec.vnil,       BVec.vcons _ _  => False",
        "  | BVec.vcons _ _,  BVec.vnil       => False",
        "  | BVec.vcons x xs, BVec.vcons y ys => bsign_equiv x y ∧ bvec_equiv xs ys",
        "",
        "def BMatEquiv : BMat → BMat → Prop",
        "  | BMat.mnil,       BMat.mnil       => True",
        "  | BMat.mnil,       BMat.mcons _ _  => False",
        "  | BMat.mcons _ _,  BMat.mnil       => False",
        "  | BMat.mcons r rs, BMat.mcons s ss => bvec_equiv r s ∧ BMatEquiv rs ss",
        "",
        "theorem bvec_dot_congr_left {r s : BVec} (c : BVec) (h : bvec_equiv r s) :",
        "    bsign_equiv (bvec_dot r c) (bvec_dot s c) := by",
        "  induction r generalizing s c with",
        "  | vnil => cases s with | vnil => exact bsign_equiv_refl _ | vcons _ _ => cases h",
        "  | vcons x xs ih =>",
        "    cases s with",
        "    | vnil => cases h",
        "    | vcons y ys =>",
        "      cases c with",
        "      | vnil => exact bsign_equiv_refl _",
        "      | vcons z zs =>",
        "        dsimp only [bvec_dot]",
        "        exact bsign_add_congr _ _ _ _ (bsign_mul_congr _ _ _ _ h.1 (bsign_equiv_refl z)) (ih zs h.2)",
        "",
        "theorem bquad_row_eval_congr {A B : BMat} (u c : BVec) (h : BMatEquiv A B) :",
        "    bsign_equiv (bquad_row_eval A u c) (bquad_row_eval B u c) := by",
        "  induction A generalizing B u with",
        "  | mnil => cases B with | mnil => exact bsign_equiv_refl _ | mcons _ _ => cases h",
        "  | mcons r rs ih =>",
        "    cases B with",
        "    | mnil => cases h",
        "    | mcons s ss =>",
        "      cases u with",
        "      | vnil => exact bsign_equiv_refl _",
        "      | vcons x xs =>",
        "        dsimp only [bquad_row_eval]",
        "        exact bsign_add_congr _ _ _ _",
        "          (bsign_mul_congr _ _ _ _ (bsign_equiv_refl x) (bvec_dot_congr_left c h.1))",
        "          (ih xs h.2)",
        "",
        "theorem bquad_form_eval_congr {A B : BMat} (c : BVec) (h : BMatEquiv A B) :",
        "    bsign_equiv (bquad_form_eval A c) (bquad_form_eval B c) :=",
        "  bquad_row_eval_congr c c h",
        "",
        "def bvec_append : BVec → BVec → BVec",
        "  | BVec.vnil,       ys => ys",
        "  | BVec.vcons x xs, ys => BVec.vcons x (bvec_append xs ys)",
        "",
        "def bmat_append : BMat → BMat → BMat",
        "  | BMat.mnil,       B => B",
        "  | BMat.mcons r rs, B => BMat.mcons r (bmat_append rs B)",
        "",
        "def bdiag_sq_eval : BVec → BVec → BSignPair",
        "  | BVec.vnil,        _               => bsign_zero",
        "  | _,                BVec.vnil       => bsign_zero",
        "  | BVec.vcons dk ds, BVec.vcons ck cs =>",
        "      bsign_add (bsign_mul dk (bsign_mul ck ck)) (bdiag_sq_eval ds cs)",
        "",
        "theorem bdiag_sq_nonneg (d c : BVec) (hd : bvec_all_pos d) :",
        "    bsign_le bsign_zero (bdiag_sq_eval d c) := by",
        "  induction d generalizing c with",
        "  | vnil => exact bsign_le_refl bsign_zero",
        "  | vcons dk ds ih =>",
        "    cases c with",
        "    | vnil => exact bsign_le_refl bsign_zero",
        "    | vcons ck cs =>",
        "      rcases hd with ⟨⟨p, hp⟩, hds⟩",
        "      dsimp only [bdiag_sq_eval]",
        "      have hm := bsign_mul_nonneg_mono (BBin.pos p) bsign_zero (bsign_mul ck ck) (bsign_sq_nonneg ck)",
        "      have hz : bsign_mul (bsign_nonneg_of (BBin.pos p)) bsign_zero = bsign_zero := rfl",
        "      rw [hz] at hm",
        "      have hh := bsign_le_congr_both (bsign_equiv_refl _) (bsign_mul_congr _ _ _ _ (bsign_equiv_symm _ _ hp) (bsign_equiv_refl _)) hm",
        "      have hs := bsign_le_add_mono _ _ _ _ hh (ih cs hds)",
        "      rw [bsign_add_zero_right] at hs; exact hs",
        "",
        "theorem bdiag_sq_strict_pos (d c : BVec) (hlen : BSameVecLen d c)",
        "    (hd : bvec_all_pos d) (hnz : ¬ bvec_all_zero c) :",
        "    bsign_le bsign_one (bdiag_sq_eval d c) := by",
        "  induction hlen with",
        "  | nil => exact absurd trivial hnz",
        "  | @cons dk ck ds cs hsub ih =>",
        "    rcases hd with ⟨⟨p, hp⟩, hds⟩",
        "    dsimp only [bdiag_sq_eval]",
        "    rcases bvec_zero_decidable cs with hcs0 | hcs_nz",
        "    · have hck_nz : ¬ bsign_equiv ck bsign_zero := fun hc0 => hnz ⟨hc0, hcs0⟩",
        "      rcases bsign_sq_pos_of_ne_zero ck hck_nz with ⟨q, hq⟩",
        "      have hpr : bsign_equiv (bsign_mul dk (bsign_mul ck ck)) (bsign_nonneg_of (BBin.pos (bpos_mul p q))) := by",
        "        have hm := bsign_mul_congr _ _ _ _ hp hq; rw [bsign_nonneg_mul] at hm; exact hm",
        "      have hh := bsign_le_congr_both (bsign_equiv_refl _) (bsign_equiv_symm _ _ hpr) (bsign_pos_ge_one (bpos_mul p q))",
        "      have hs := bsign_le_add_mono _ _ _ _ hh (bdiag_sq_nonneg ds cs hds)",
        "      rw [bsign_add_zero_right] at hs; exact hs",
        "    · have ht := ih hds hcs_nz",
        "      have hm := bsign_mul_nonneg_mono (BBin.pos p) bsign_zero (bsign_mul ck ck) (bsign_sq_nonneg ck)",
        "      have hz : bsign_mul (bsign_nonneg_of (BBin.pos p)) bsign_zero = bsign_zero := rfl",
        "      rw [hz] at hm",
        "      have hh := bsign_le_congr_both (bsign_equiv_refl _) (bsign_mul_congr _ _ _ _ (bsign_equiv_symm _ _ hp) (bsign_equiv_refl _)) hm",
        "      have hs := bsign_le_add_mono _ _ _ _ hh ht",
        "      rw [bsign_add_zero_left] at hs; exact hs",
        "",
        "def bmat_diag_from_vec : BVec → BMat",
        "  | BVec.vnil       => BMat.mnil",
        "  | BVec.vcons d ds => BMat.mcons (BVec.vcons d BVec.vnil) (bmat_add (BMat.mcons BVec.vnil BMat.mnil) BMat.mnil)",
        "",
    ]

    # Wait: even simpler than `bmat_diag_from_vec` — just split `W_lo` directly as
    # `BMatEquiv (bmat_add D_mat (bgram_sum_mat d_tail rows_tail)) W_lo` where `D_mat` has
    # row `j` equal to `d_j * e_j`!!
    # Look how clean `bquad_form_eval D_mat c = bdiag_sq_eval d_pos c` is when we define `bunit_diag_mat`:
    # Replace the draft `bmat_diag_from_vec` lines with the exact `bprepend_zero_rows` constructor!
    lines = lines[:-4]
    lines.extend(
        [
            "def bmat_prepend_zero_col : BMat → BMat",
            "  | BMat.mnil       => BMat.mnil",
            "  | BMat.mcons r rs => BMat.mcons (BVec.vcons bsign_zero r) (bmat_prepend_zero_col rs)",
            "",
            "def bdiag_mat : BVec → BMat",
            "  | BVec.vnil       => BMat.mnil",
            "  | BVec.vcons d ds => BMat.mcons (BVec.vcons d BVec.vnil) (bmat_prepend_zero_col (bdiag_mat ds))",
            "",
            "theorem bquad_row_prepend_zero (M : BMat) (xs : BVec) (ck : BSignPair) (cs : BVec) :",
            "    bquad_row_eval (bmat_prepend_zero_col M) xs (BVec.vcons ck cs) = bquad_row_eval M xs cs := by",
            "  induction M generalizing xs with",
            "  | mnil => rfl",
            "  | mcons r rs ih =>",
            "    cases xs with",
            "    | vnil => rfl",
            "    | vcons x xs =>",
            "      dsimp only [bmat_prepend_zero_col, bquad_row_eval, bvec_dot]",
            "      rw [bsign_mul_zero_left, bsign_add_zero_left, ih xs]",
            "",
            "theorem bquad_form_diag_eq (d c : BVec) :",
            "    bquad_form_eval (bdiag_mat d) c = bdiag_sq_eval d c := by",
            "  unfold bquad_form_eval",
            "  induction d generalizing c with",
            "  | vnil => rfl",
            "  | vcons dk ds ih =>",
            "    cases c with",
            "    | vnil => rfl",
            "    | vcons ck cs =>",
            "      dsimp only [bdiag_mat, bquad_row_eval, bvec_dot, bdiag_sq_eval]",
            "      rw [bsign_add_zero_right, bquad_row_prepend_zero, ih cs, bsign_mul_comm ck (bsign_mul dk ck),",
            "          bsign_mul_assoc dk ck ck]",
            "",
            "-- Universal Concrete Weil Certificate Theorem:",
            "-- Whenever `BMatEquiv (bmat_add (bdiag_mat d_pos) (bgram_sum_mat d_tail rows_tail)) W_lo` holds,",
            "-- `W_lo` is strictly positive definite (`1 <= Q(c)` and `Q(c) != 0`) for ALL `c != 0`!",
            "theorem bconcrete_weil_sos_cert_sound",
            "    (W_lo : BMat) (d_pos d_tail : BVec) (rows_tail : BMat) (c : BVec)",
            "    (heq  : BMatEquiv (bmat_add (bdiag_mat d_pos) (bgram_sum_mat d_tail rows_tail)) W_lo)",
            "    (hd   : bvec_all_pos d_pos)",
            "    (ht   : bvec_all_nonneg d_tail)",
            "    (hlen : BSameVecLen d_pos c)",
            "    (hnz  : ¬ bvec_all_zero c) :",
            "    bsign_le bsign_one (bquad_form_eval W_lo c) ∧",
            "    ¬ bsign_equiv (bquad_form_eval W_lo c) bsign_zero := by",
            "  have hcongr := bquad_form_eval_congr c heq",
            "  unfold bquad_form_eval at hcongr",
            "  rw [bquad_row_eval_add] at hcongr",
            "  change bsign_equiv (bsign_add (bquad_form_eval (bdiag_mat d_pos) c)",
            "                                (bquad_form_eval (bgram_sum_mat d_tail rows_tail) c))",
            "                     (bquad_form_eval W_lo c) at hcongr",
            "  rw [bquad_form_diag_eq] at hcongr",
            "  have h1 := bdiag_sq_strict_pos d_pos c hlen hd hnz",
            "  have h2 := bbochner_weil_gram_nonneg d_tail rows_tail c ht",
            "  have hsum := bsign_le_add_mono _ _ _ _ h1 h2",
            "  rw [bsign_add_zero_right] at hsum",
            "  have hge1 := bsign_le_congr_both (bsign_equiv_refl _) hcongr hsum",
            "  exact ⟨hge1, fun hz => bsign_pos_not_le_zero BPos.one (bsign_le_congr_both (bsign_equiv_refl _) hz hge1)⟩",
            "",
        ]
    )

    cert_summaries: List[Dict[str, Any]] = []
    for name, dim, h, q, smul in targets:
        W_lo, m_info = build_scaled_weil_lo_matrix(dim, h, q, smul)
        diag_rem, _, tail_w, tail_v = synthesize_exact_integer_sos_cert(W_lo)

        pos_prf = "trivial"
        for v in reversed(diag_rem):
            pos_prf = f"⟨⟨{int_to_bpos_str(v)}, rfl⟩, {pos_prf}⟩"
        nn_prf = "trivial"
        for v in reversed(tail_w):
            nn_prf = f"⟨⟨{int_to_lean_bbin(v)}, rfl⟩, {nn_prf}⟩"
        eq_prf = "trivial"
        for row in reversed(W_lo):
            row_prf = "trivial"
            for _ in reversed(row):
                row_prf = f"⟨rfl, {row_prf}⟩"
            eq_prf = f"⟨{row_prf}, {eq_prf}⟩"

        lines.extend(
            [
                f"-- Concrete Certificate `{name}` (`{dim}x{dim}`, `q = {q}`, `p^m <= {m_info['max_prime_power_in_support']}`)",
                f"def {name}_mat : BMat := {mat_to_lean(W_lo)}",
                f"def {name}_dpos : BVec := {vec_to_lean(diag_rem)}",
                f"def {name}_dtail : BVec := {vec_to_lean(tail_w)}",
                f"def {name}_rtail : BMat := {mat_to_lean(tail_v)}",
                f"theorem {name}_strict_pos_universal (c : BVec)",
                f"    (hlen : BSameVecLen {name}_dpos c) (hnz : ¬ bvec_all_zero c) :",
                f"    bsign_le bsign_one (bquad_form_eval {name}_mat c) ∧",
                f"    ¬ bsign_equiv (bquad_form_eval {name}_mat c) bsign_zero :=",
                f"  bconcrete_weil_sos_cert_sound {name}_mat {name}_dpos {name}_dtail {name}_rtail c",
                f"    {eq_prf} {pos_prf} {nn_prf} hlen hnz",
                "",
            ]
        )
        m_info.update(
            {
                "name": name,
                "min_coercive_diag_weight": min(diag_rem),
                "sos_rank1_modes_count": len(tail_w),
            }
        )
        cert_summaries.append(m_info)

    lines.append("end SiliconBigBang")
    lines.append("")

    out_lean = LEAN_DIR / "Apex1ConcreteWeilLDLTVerify.lean"
    out_lean.write_text("\n".join(lines), encoding="utf-8")
    assert out_lean.stat().st_size < 900_000

    BIN_DIR.mkdir(parents=True, exist_ok=True)
    A1_OLEAN_DIR.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ)
    env["LEAN_PATH"] = str(A1_OLEAN_DIR) if A1_OLEAN_DIR == BIN_DIR else f"{A1_OLEAN_DIR};{BIN_DIR}"
    t_l0 = time.perf_counter()
    res = subprocess.run(
        [str(LEAN_EXE), "-o", str(A1_OLEAN_DIR / f"{out_lean.stem}.olean"), str(out_lean)],
        capture_output=True,
        text=True,
        env=env,
    )
    lean_ms = int((time.perf_counter() - t_l0) * 1000)
    if res.returncode != 0 or res.stdout.strip() or res.stderr.strip():
        raise RuntimeError(f"Lean check failed on {out_lean.name}:\n{res.stdout}\n{res.stderr}")
    print(
        f"[LEAN-PASS] {out_lean.name} verified by Lean 4 kernel in {lean_ms:,} ms "
        f"(4 concrete Weil/Dirichlet matrices up to 8x8 & p^m <= 53, 0 errors, 0 warnings)!",
        flush=True,
    )

    if "--lean-only" in sys.argv:
        # Regenerate + kernel-check the Lean file only; leave arena_epoch76 / apex1 receipts untouched.
        print("[LEAN-ONLY] arena and receipts not rewritten", flush=True)
        return

    # Extend `arena_epoch75.json` (784 nodes) -> `arena_epoch76.json` (786 nodes) & update Apex 1 receipt!
    arena, raw75 = load_arena_json(EVIDENCE_DIR / "arena_epoch75.json")
    assert len(arena.rows) == 784
    c_nodes = dict(raw75["carrier_nodes"])
    id_a1 = int(c_nodes["Apex1_S1024_Weil128x128_Dirichlet_pm32768"])
    id_h2 = int(c_nodes["Horizon2_Formal_Criteria_Lagarias_Bochner"])

    n_cert4 = arena.add(TAG_LEAN_WEIL_CERT, sort=2, arity=2, epoch=75, a=4,  b=id_a1,   c=id_h2)
    n_cert8 = arena.add(TAG_LEAN_WEIL_CERT, sort=2, arity=2, epoch=76, a=53, b=n_cert4, c=id_a1)
    assert len(arena.rows) == 786

    tag_hist: Dict[str, int] = defaultdict(int)
    for r in arena.rows:
        tag_hist[TAG_NAMES_A1[r[0]]] += 1

    c_nodes["Apex1B_Lean4_Concrete_Weil_SOS_Certificates"] = int(n_cert8)
    (EVIDENCE_DIR / "arena_epoch76.json").write_text(
        json.dumps(
            {
                "arena_rows": [list(r) for r in arena.rows],
                "carrier_nodes": c_nodes,
                "theory_nodes": raw75.get("theory_nodes", {}),
                "tag_histogram": dict(tag_hist),
            },
            indent=2,
        ),
        encoding="utf-8",
    )

    r_path = EVIDENCE_DIR / "apex1_s1024_weil128_receipt.json"
    receipt = json.loads(r_path.read_text(encoding="utf-8"))
    receipt["unified_arena_nodes_total"] = len(arena.rows)
    receipt["apex1b_lean4_concrete_weil_certificates"] = {
        "lean_file": "lean/Apex1ConcreteWeilLDLTVerify.lean",
        "lean_kernel_exit_code": 0,
        "lean_kernel_check_ms": lean_ms,
        "concrete_matrices_certified_in_lean4": cert_summaries,
        "node_ids": [n_cert4, n_cert8],
        "compile_wall_ms": int((time.perf_counter() - t0) * 1000),
    }
    r_path.write_text(json.dumps(receipt, indent=2), encoding="utf-8")
    print(f"[PASS] Apex 1B COMPLETE! Arena -> {len(arena.rows)} nodes.", flush=True)


if __name__ == "__main__":
    main()
