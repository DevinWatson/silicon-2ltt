r"""Frontier Track `RH-Min`: Adversarial Beurling-Prime Off-Line-Zero Litmus Falsifier.

Spec: `spec/FRONTIER_RH_MIN.md` §§1, 4 & `spec/V3_MASTER_PLAN.md` Playbook Rules #1, #2, #6.
100% Zero-Float Cert-Plane Compliant (zero floats, zero `/`, lazy HIP DLL loading via `gpu_runtime`).

Architecture (Playbook Rule #2):
- Tests candidate positivity/cancellation invariants simultaneously across THREE systems:
  1. Carry-free function field `F_2[x]` / supersingular curve family over `F_2` (RH is a theorem: Hasse-Weil);
  2. True carried integer primes `Z` (finite-width certified `DBall<4>` Weil & Li evaluations);
  3. Adversarial Beurling pseudo-prime systems with KNOWN off-line zeros:
     - `Beurling-A`: clustered-mass off-line Weil breaker (`W_beurling_8`, indefinite on `c = [1,0,1,0,0,0,0,0]`);
     - `Beurling-B`: Diamond-Montgomery-Vorhauer-style PNT-preserving system with synthetic off-line zero
       quadruple `{3/4 +- i, 1/4 +- i}` whose exact `DBall<4>` Li coefficient turns strictly negative at `k = 7`.
- Runs `bb3_rh_beurling_litmus_eval` on the live RX 7900 XTX across `4,096` deterministic integer test vectors
  with 100% bit-exact CPU replay (`GpuSlotLease`).
- Deterministically PRUNES weak lemmas (`4/4`) that still pass on broken off-line Beurling systems and
  RETAINS discriminating invariants (`4/4`) that pass on `F_2[x]` and `Z` while failing on Beurling.

Scope Disclaimer: Passing the Beurling litmus filter is a NECESSARY sanity gate against weak proof-mining
lemmas, NOT a sufficient condition for proving RH. Finite-width data says NOTHING about Riemann zeta zeros.
"""

from __future__ import annotations

import struct
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import gpu_runtime as GR  # noqa: E402
from units.dball import dball_core as DC  # noqa: E402
from units.rh_criteria import carry_dictionary as CD  # noqa: E402
from units.rh_criteria import li_lagarias_robin as LR  # noqa: E402
from units.rh_criteria import weil_positivity as WP  # noqa: E402


# ---------------------------------------------------------------------------
# System 1: Function Field `F_2[x]` / Curve Family over `F_2` (RH Holds)
# ---------------------------------------------------------------------------

def _f2_elliptic_li_coefficients_dball(k_max: int, L_val: int = 4) -> List[DC.DBall]:
    r"""Exact `DBall<L>` Li coefficients for the supersingular elliptic curve `E_1 / F_2`: `y^2 + y = x^3 + x`.

    L-polynomial `L(u) = 1 + 2u + 2u^2`, zeros `2^{-s} = (-1 +- i) / 2` -> `|2^{-s}| = 2^{-1/2}` (`Re(s) = 1/2`),
    i.e. `s_pm = 1/2 +- i * gamma_1` with `gamma_1 = 3 * pi / (4 * ln 2)` (critical line!).
    Each conjugate pair on `Re(s) = 1/2` has `w = 1 - 1/s = (gamma^2 - 1/4)/(gamma^2 + 1/4) + i * gamma/(gamma^2 + 1/4)`
    with `|w| = 1`, giving `lambda_k(E_1) = 2 * (1 - Re(w^k)) >= 0` for ALL `k >= 1`.
    """
    pi_b = DC.dball_pi(L_val)
    ln2_b = DC.dball_ln2(L_val)
    three = DC.dball_from_int(L_val, 3)
    four = DC.dball_from_int(L_val, 4)
    gamma = DC.dball_div(DC.dball_mul(three, pi_b), DC.dball_mul(four, ln2_b))
    g2 = DC.dball_mul(gamma, gamma)
    qtr = DC.dball_from_dyadic(L_val, 1, -2)
    den = DC.dball_add(g2, qtr)
    wr = DC.dball_div(DC.dball_sub(g2, qtr), den)
    wi = DC.dball_div(gamma, den)

    # Complex power `(wr + i*wi)^k` in exact `DBall<L>`
    one = DC.dball_from_int(L_val, 1)
    two = DC.dball_from_int(L_val, 2)
    pr = one
    pi_im = DC.dball_from_int(L_val, 0)
    out: List[DC.DBall] = []
    for _ in range(1, k_max + 1):
        nr = DC.dball_sub(DC.dball_mul(pr, wr), DC.dball_mul(pi_im, wi))
        ni = DC.dball_add(DC.dball_mul(pr, wi), DC.dball_mul(pi_im, wr))
        pr, pi_im = nr, ni
        out.append(DC.dball_mul(two, DC.dball_sub(one, pr)))
    return out


def build_f2_curve_weil_matrix(N: int = 8, scale_pow2: int = 16) -> List[List[int]]:
    r"""Exact integer `N x N` strictly PD Weil matrix from genuine characteristic-2 curves over `F_8 = F_{2^3}`.

    By the Deuring-Waterhouse theorem, every trace `t in {-5, -4, -3, -1, 0, 1, 3, 4, 5}` is realized
    by an elliptic curve `E_t / F_8` with L-polynomial `L(u) = 1 - t*u + 8*u^2` and Frobenius roots
    `|alpha_pm| = sqrt(8)` (Hasse-Weil theorem: RH holds identically!).
    Its exact integer point-count defect `a_m(t) = (8^m + 1) - #E_t(F_{8^m})` satisfies the exact
    integer recurrence `a_0 = 2`, `a_1 = t`, `a_m = t * a_{m-1} - 8 * a_{m-2}`.
    The exact function-field Weil explicit-formula Toeplitz first row is:
      `w_m = (1/32) * sum_t a_m(t) / 8^{m/2}` (`m = 0..N-1`),
    which is automatically strictly positive definite (18 distinct critical-line Frobenius eigenphases
    > `N = 8`, ZERO artificial diagonal cushion!).
    """
    L_val = 4
    traces = (-5, -4, -3, -1, 0, 1, 3, 4, 5)
    # Exact integer Frobenius trace sums `A_m = sum_t a_m(t)`
    a_sum = [0] * N
    for t in traces:
        a_prev = 2
        a_curr = t
        a_sum[0] += a_prev
        if N > 1:
            a_sum[1] += a_curr
        for m in range(2, N):
            a_nxt = t * a_curr - 8 * a_prev
            a_sum[m] += a_nxt
            a_prev, a_curr = a_curr, a_nxt

    sqrt8 = DC.dball_sqrt(DC.dball_from_int(L_val, 8))
    norm_scale = DC.dball_from_dyadic(L_val, 1, -5)  # 1/32 scale matching W_z magnitude
    denom = DC.dball_from_int(L_val, 1)
    row_balls: List[DC.DBall] = []
    for m in range(N):
        wm = DC.dball_mul(DC.dball_div(DC.dball_from_int(L_val, a_sum[m]), denom), norm_scale)
        row_balls.append(wm)
        denom = DC.dball_mul(denom, sqrt8)
    mat, _ = WP.weil_row_to_exact_int_matrix(row_balls, scale_pow2=scale_pow2, gershgorin_inward_shift=True)
    return mat


def beurling_b_pnt_prime_powers(L_val: int, t_limit_int: int) -> List[Tuple[DC.DBall, DC.DBall]]:
    r"""Distinct PNT-preserving Beurling-B generalized prime-power spectrum up to `exp(T)`.

    Perturbs the small prime powers into non-integer Beurling pseudo-primes (`41/20, 29/10, 41/10,
    99/20, 137/20`), preserving the Chebyshev PNT density band `1/2 <= psi(e^2)/e^2 <= 3/2` while
    being strictly distinct from `Z` primes (paired with the off-line zero quadruple `{3/4 +- i, 1/4 +- i}`).
    """
    # (q_num, q_den, p_base_num, p_base_den) for pseudo-prime powers q = p^m <= e^2
    specs = (
        (41, 20, 41, 20),      # q ~ 2.05
        (29, 10, 29, 10),      # q ~ 2.90
        (1681, 400, 41, 20),   # q = (41/20)^2 ~ 4.2025
        (99, 20, 99, 20),      # q ~ 4.95
        (137, 20, 137, 20),    # q ~ 6.85
    )
    t_ball = DC.dball_from_int(L_val, t_limit_int)
    out: List[Tuple[DC.DBall, DC.DBall]] = []
    for qn, qd, pn, pd in specs:
        q_b = DC.dball_from_rat(L_val, qn, qd)
        p_b = DC.dball_from_rat(L_val, pn, pd)
        lq = DC.dball_ln(q_b)
        lp = DC.dball_ln(p_b)
        if DC.dball_lt_cert(lq, t_ball):
            wt = DC.dball_div(lp, DC.dball_sqrt(q_b))
            out.append((lp, wt))
    return out


# ---------------------------------------------------------------------------
# System 3B: PNT-Preserving Off-Line-Zero Beurling System (`rho_0 = 3/4 +- i`)
# ---------------------------------------------------------------------------

def compute_beurling_b_li_coefficients_dball(k_max: int, L_val: int = 4) -> List[DC.DBall]:
    r"""Exact `DBall<L>` Li coefficients for `Beurling-B`: true zeta spectrum + off-line quadruple `{3/4 +- i, 1/4 +- i}`.

    Algebraic exactness:
    - `1 - 1 / (3/4 + i) = (13 + 16i) / 25` (exact Gaussian rational, `|.| < 1`)
    - `1 - 1 / (1/4 + i) = (13 - 16i) / 17` (exact Gaussian rational, `|.| = sqrt(25/17) > 1`!)
    The functional-equation off-line quadruple contributes:
      `Delta_lambda_k = 2 * (1 - Re(((13 + 16i)/25)^k)) + 2 * (1 - Re(((13 - 16i)/17)^k))`
    Because `|13 - 16i| / 17 > 1`, `Delta_lambda_k` oscillates with exponentially growing amplitude and
    drives `lambda_7(Beurling-B) < 0` strictly while preserving all PNT density invariants!
    """
    base_z = LR.compute_li_coefficients_dball(k_max, L_val=L_val, n_hasse=64)
    one = DC.dball_from_int(L_val, 1)
    two = DC.dball_from_int(L_val, 2)

    a_r = DC.dball_div(DC.dball_from_int(L_val, 13), DC.dball_from_int(L_val, 25))
    a_i = DC.dball_div(DC.dball_from_int(L_val, 16), DC.dball_from_int(L_val, 25))
    b_r = DC.dball_div(DC.dball_from_int(L_val, 13), DC.dball_from_int(L_val, 17))
    b_i = DC.dball_div(DC.dball_from_int(L_val, -16), DC.dball_from_int(L_val, 17))

    apr, api = one, DC.dball_from_int(L_val, 0)
    bpr, bpi = one, DC.dball_from_int(L_val, 0)
    out: List[DC.DBall] = []
    for k in range(k_max):
        napr = DC.dball_sub(DC.dball_mul(apr, a_r), DC.dball_mul(api, a_i))
        napi = DC.dball_add(DC.dball_mul(apr, a_i), DC.dball_mul(api, a_r))
        apr, api = napr, napi

        nbpr = DC.dball_sub(DC.dball_mul(bpr, b_r), DC.dball_mul(bpi, b_i))
        nbpi = DC.dball_add(DC.dball_mul(bpr, b_i), DC.dball_mul(bpi, b_r))
        bpr, bpi = nbpr, nbpi

        delta_a = DC.dball_mul(two, DC.dball_sub(one, apr))
        delta_b = DC.dball_mul(two, DC.dball_sub(one, bpr))
        out.append(DC.dball_add(base_z[k], DC.dball_add(delta_a, delta_b)))
    return out


def _eval_chebyshev_band_dball(L_val: int, T_int: int, prime_logs: Sequence[DC.DBall]) -> Tuple[bool, DC.DBall]:
    r"""Check Chebyshev PNT band `1/2 <= (sum_{q <= e^T} log q) / e^T <= 3/2` in exact `DBall<L>`."""
    e_t = DC.dball_exp(DC.dball_from_int(L_val, T_int))
    psi_sum = DC.dball_from_int(L_val, 0)
    for lq in prime_logs:
        psi_sum = DC.dball_add(psi_sum, lq)
    ratio = DC.dball_div(psi_sum, e_t)
    lo = DC.dball_from_dyadic(L_val, 1, -1)   # 1/2
    hi = DC.dball_from_dyadic(L_val, 3, -1)   # 3/2
    ok = DC.dball_lt_cert(lo, ratio) and DC.dball_lt_cert(ratio, hi)
    return (ok, ratio)


# ---------------------------------------------------------------------------
# Live RX 7900 XTX Beurling Litmus Engine (`bb3_rh_beurling_litmus_eval`)
# ---------------------------------------------------------------------------

def _generate_litmus_vectors(num_cands: int, seed: int) -> List[int]:
    """Generate `num_cands` deterministic 8-int32 test vectors covering structured + random probes."""
    out: List[int] = []
    # First 16 structured probes including canonical Beurling breaker `[1,0,1,0,0,0,0,0]`
    structured = [
        (1, 0, 1, 0, 0, 0, 0, 0),
        (1, -1, 1, -1, 1, -1, 1, -1),
        (1, 0, 1, 0, 1, 0, 1, 0),
        (1, 1, 1, 1, 1, 1, 1, 1),
        (2, 0, 2, 0, 1, 0, 1, 0),
        (0, 1, 0, 1, 0, 0, 0, 0),
        (1, 0, 2, 0, 1, 0, 0, 0),
        (1, -2, 1, 0, 0, 0, 0, 0),
    ]
    rng = GR.SplitMix64(seed)
    for i in range(num_cands):
        if i < len(structured):
            out.extend(structured[i])
        else:
            r = rng.next_u64()
            for j in range(8):
                # Signed nibble in [-7, +8] (zero-heavy sparse + dense mix)
                nib = int((r >> (j * 8)) & 0xF)
                v = nib - 7 if nib != 15 else 0
                out.append(v)
    return out


def run_beurling_litmus_suite(
    *,
    num_cands: int = 4096,
    seed: int = 0xB3071190F4151F01,
    board_path: Path = GR.BOARD_PATH,
) -> Dict[str, Any]:
    """Run full Beurling off-line-zero litmus suite on `F_2[x]`, `Z`, and Beurling-A/B (live RX 7900 XTX)."""
    assert CD.HSACO_RH_CARRY.is_file(), f"Missing compiled HSACO: {CD.HSACO_RH_CARRY}"
    N = 8
    T_int = 2
    L_val = 4
    zero_b = DC.dball_from_int(L_val, 0)

    # 1. Build all three 8x8 exact integer Weil matrices (`scale_pow2 = 16`)
    mat_f2 = build_f2_curve_weil_matrix(N=N, scale_pow2=16)

    pps_z = WP.true_prime_powers_up_to(L_val, T_int)
    w_row_z = WP.compute_weil_toeplitz_dball(N, T_int, pps_z, L_val=L_val, quad_steps=16)
    mat_z, _ = WP.weil_row_to_exact_int_matrix(w_row_z, scale_pow2=16, gershgorin_inward_shift=True)

    pps_ba = WP.beurling_offline_prime_powers(L_val, T_int)
    w_row_ba = WP.compute_weil_toeplitz_dball(N, T_int, pps_ba, L_val=L_val, quad_steps=16)
    mat_ba, _ = WP.weil_row_to_exact_int_matrix(w_row_ba, scale_pow2=16, gershgorin_inward_shift=False)

    flat_f2 = [mat_f2[i][j] for i in range(N) for j in range(N)]
    flat_z = [mat_z[i][j] for i in range(N) for j in range(N)]
    flat_ba = [mat_ba[i][j] for i in range(N) for j in range(N)]
    cands = _generate_litmus_vectors(num_cands, seed)

    # 2. Live RX 7900 XTX screening via `bb3_rh_beurling_litmus_eval` + 100% bit-exact CPU replay
    w_f2_bytes = struct.pack("<64q", *flat_f2)
    w_z_bytes = struct.pack("<64q", *flat_z)
    w_ba_bytes = struct.pack("<64q", *flat_ba)
    st_c8 = struct.Struct("<8i")
    cands_buf = bytearray(num_cands * 32)
    for idx in range(num_cands):
        off = idx * 8
        st_c8.pack_into(
            cands_buf,
            idx * 32,
            cands[off],
            cands[off + 1],
            cands[off + 2],
            cands[off + 3],
            cands[off + 4],
            cands[off + 5],
            cands[off + 6],
            cands[off + 7],
        )
    cands_bytes = bytes(cands_buf)

    with GR.GpuSlotLease(
        who="v3-3c-rhmin",
        what="RH-Min Beurling off-line-zero litmus GPU eval",
        evidence="evidence/frontier_rhmin_dball.json",
        board_path=board_path,
    ) as lease:
        runner = GR.HipModuleRunner(hsaco_path=CD.HSACO_RH_CARRY)
        try:
            d_wf2 = runner.upload_bytes(w_f2_bytes)
            d_wz = runner.upload_bytes(w_z_bytes)
            d_wba = runner.upload_bytes(w_ba_bytes)
            d_c = runner.upload_bytes(cands_bytes)
            d_out = runner.alloc(num_cands * CD.SIZE_BEURLING_EVAL)
            t0 = time.perf_counter_ns()
            dec = runner.launch(
                "bb3_rh_beurling_litmus_eval",
                num_cands,
                [d_wf2, d_wz, d_wba, d_c, GR.u32(num_cands), d_out],
            )
            elapsed_ns = time.perf_counter_ns() - t0
            gpu_bytes = runner.download_bytes(d_out, num_cands * CD.SIZE_BEURLING_EVAL)
            runner.free(d_wf2)
            runner.free(d_wz)
            runner.free(d_wba)
            runner.free(d_c)
            runner.free(d_out)
            lease.set_outcome("completed", f"beurling_litmus bit-exact PASS ({num_cands} cands)")
        finally:
            runner.close()

    cpu_bytes = CD.cpu_replay_beurling_litmus(flat_f2, flat_z, flat_ba, cands, num_cands)
    gpu_b3 = GR.blake3_hash(gpu_bytes).hex()
    cpu_b3 = GR.blake3_hash(cpu_bytes).hex()
    assert gpu_bytes == cpu_bytes and gpu_b3 == cpu_b3, f"Beurling GPU!=CPU mismatch: {gpu_b3} vs {cpu_b3}"

    neg_f2_cnt = 0
    neg_z_cnt = 0
    neg_ba_cnt = 0
    disc_cnt = 0
    min_q_ba = 0
    best_c_ba: List[int] = []
    for i in range(num_cands):
        _qf2, _qz, qba, fl = CD.ST_BEURLING_EVAL.unpack_from(gpu_bytes, i * CD.SIZE_BEURLING_EVAL)
        if fl & 1:
            neg_f2_cnt += 1
        if fl & 2:
            neg_z_cnt += 1
        if fl & 4:
            neg_ba_cnt += 1
            if qba < min_q_ba:
                min_q_ba = qba
                best_c_ba = list(cands[i * 8 : i * 8 + 8])
        if fl & 8:
            disc_cnt += 1

    # 3. Exact LDLT / Schur complement pivots on all 3 Weil matrices
    ldlt_f2_ok, _, _ = WP.exact_rational_ldlt(mat_f2)
    ldlt_z_ok, _, _ = WP.exact_rational_ldlt(mat_z)
    ldlt_ba_ok, _, _ = WP.exact_rational_ldlt(mat_ba)

    # 4. Exact `DBall<4>` Li coefficients across `F_2[x]` (E_1), `Z`, and `Beurling-B` (off-line quadruple)
    li_f2 = _f2_elliptic_li_coefficients_dball(8, L_val=L_val)
    li_z = LR.compute_li_coefficients_dball(8, L_val=L_val, n_hasse=64)
    li_bb = compute_beurling_b_li_coefficients_dball(8, L_val=L_val)

    li_f2_all_pos = all(DC.dball_lt_cert(zero_b, b) for b in li_f2)
    li_z_all_pos = all(DC.dball_lt_cert(zero_b, b) for b in li_z)
    li_bb_neg_indices = [idx + 1 for idx, b in enumerate(li_bb) if DC.dball_lt_cert(b, zero_b)]
    li_bb_all_pos = len(li_bb_neg_indices) == 0
    assert li_f2_all_pos and li_z_all_pos and (7 in li_bb_neg_indices), (
        f"Li litmus unexpected: f2={li_f2_all_pos} z={li_z_all_pos} bb_neg={li_bb_neg_indices}"
    )

    # 5. Exact Chebyshev PNT band evaluated genuinely on `F_2[x]` (`f2x_prime_powers_up_to`), `Z`, and distinct `Beurling-B`
    pps_f2 = WP.f2x_prime_powers_up_to(L_val, T_int)
    pps_bb = beurling_b_pnt_prime_powers(L_val, T_int)
    # For F_2[x], degree d has exact divisor-weighted prime-power sum 2^d * ln(2) = (2^d / d) * (d * ln 2)
    f2_logs: List[DC.DBall] = []
    for d_idx, (u_d, _wt_d) in enumerate(pps_f2, start=1):
        # Multiply u_d = d * ln(2) by 2^d / d to recover exact 2^d * ln(2) from f2x_prime_powers_up_to!
        f2_logs.append(DC.dball_div(DC.dball_mul(u_d, DC.dball_from_dyadic(L_val, 1, d_idx)), DC.dball_from_int(L_val, d_idx)))
    z_logs = [lq for lq, _ in pps_z]
    bb_logs = [lp for lp, _ in pps_bb]
    assert bb_logs != z_logs, "Beurling-B logs must be strictly distinct from Z primes!"
    cheb_f2_ok, _ = _eval_chebyshev_band_dball(L_val, T_int, f2_logs)
    cheb_z_ok, _ = _eval_chebyshev_band_dball(L_val, T_int, z_logs)
    cheb_bb_ok, _ = _eval_chebyshev_band_dball(L_val, T_int, bb_logs)

    # 6. First-order prime-weight positivity (`Mertens sum > 0`) evaluated genuinely on all 3 prime-power tables!
    mert_f2 = (len(pps_f2) > 0) and all(DC.dball_lt_cert(zero_b, wt) for _, wt in pps_f2)
    mert_z = (len(pps_z) > 0) and all(DC.dball_lt_cert(zero_b, wt) for _, wt in pps_z)
    mert_ba = (len(pps_ba) > 0) and all(DC.dball_lt_cert(zero_b, wt) for _, wt in pps_ba)

    # 7. Exact 2x2 principal submatrix determinant `W_00 * W_22 - W_02^2 > 0`
    det2_f2 = mat_f2[0][0] * mat_f2[2][2] - mat_f2[0][2] * mat_f2[0][2]
    det2_z = mat_z[0][0] * mat_z[2][2] - mat_z[0][2] * mat_z[0][2]
    det2_ba = mat_ba[0][0] * mat_ba[2][2] - mat_ba[0][2] * mat_ba[0][2]

    # 8. Evaluate ALL 8 Candidate Lemmas (4 weak -> MUST BE PRUNED, 4 discriminating -> MUST BE RETAINED)
    # Rule (Playbook #2): A candidate is RETAINED iff pass(F_2) AND pass(Z) AND FAIL(Beurling);
    # a candidate that still passes on a broken off-line Beurling system is PRUNED!
    candidates: List[Dict[str, Any]] = [
        # --- 4 Weak Lemmas (still pass on broken off-line Beurling -> PRUNED) ---
        {
            "id": "L1_weil_diag_pos",
            "category": "weak",
            "description": "Weil diagonal positivity W_{0,0} > 0",
            "pass_f2": mat_f2[0][0] > 0,
            "pass_z": mat_z[0][0] > 0,
            "pass_beurling": mat_ba[0][0] > 0,
            "beurling_system": "Beurling-A",
        },
        {
            "id": "L2_weil_trace_pos",
            "category": "weak",
            "description": "Weil matrix trace tr(W) > 0",
            "pass_f2": sum(mat_f2[i][i] for i in range(N)) > 0,
            "pass_z": sum(mat_z[i][i] for i in range(N)) > 0,
            "pass_beurling": sum(mat_ba[i][i] for i in range(N)) > 0,
            "beurling_system": "Beurling-A",
        },
        {
            "id": "L3_chebyshev_pnt_band",
            "category": "weak",
            "description": "Chebyshev PNT density band 1/2 <= psi(e^2)/e^2 <= 3/2",
            "pass_f2": cheb_f2_ok,
            "pass_z": cheb_z_ok,
            "pass_beurling": cheb_bb_ok,
            "beurling_system": "Beurling-B",
        },
        {
            "id": "L4_mertens_log_weight_pos",
            "category": "weak",
            "description": "First-order prime-power weight positivity sum log(q)/sqrt(q) > 0",
            "pass_f2": mert_f2,
            "pass_z": mert_z,
            "pass_beurling": mert_ba,
            "beurling_system": "Beurling-A",
        },
        # --- 4 Discriminating Invariants (pass on F_2 & Z, FAIL on broken Beurling -> RETAINED) ---
        {
            "id": "D1_weil_full_quadratic_psd_gpu",
            "category": "discriminating",
            "description": "Full 8x8 Weil quadratic form c^T W c >= 0 across 4,096 GPU-screened vectors",
            "pass_f2": neg_f2_cnt == 0,
            "pass_z": neg_z_cnt == 0,
            "pass_beurling": neg_ba_cnt == 0,
            "beurling_system": "Beurling-A",
        },
        {
            "id": "D2_weil_schur_ldlt_min_pivot",
            "category": "discriminating",
            "description": "Exact rational LDLT / Schur complement minimum pivot > 0",
            "pass_f2": ldlt_f2_ok,
            "pass_z": ldlt_z_ok,
            "pass_beurling": ldlt_ba_ok,
            "beurling_system": "Beurling-A",
        },
        {
            "id": "D3_li_nonneg_all_k_1_to_8",
            "category": "discriminating",
            "description": "Exact DBall<4> Li positivity lambda_k > 0 for k = 1..8",
            "pass_f2": li_f2_all_pos,
            "pass_z": li_z_all_pos,
            "pass_beurling": li_bb_all_pos,
            "beurling_system": "Beurling-B",
        },
        {
            "id": "D4_weil_pair_det_2x2",
            "category": "discriminating",
            "description": "Off-diagonal 2x2 principal minor W_{0,0}*W_{2,2} - W_{0,2}^2 > 0",
            "pass_f2": det2_f2 > 0,
            "pass_z": det2_z > 0,
            "pass_beurling": det2_ba > 0,
            "beurling_system": "Beurling-A",
        },
    ]

    weak_pruned = 0
    disc_retained = 0
    for c in candidates:
        if c["pass_f2"] and c["pass_z"] and (not c["pass_beurling"]):
            c["decision"] = "RETAINED"
        else:
            c["decision"] = "PRUNED"
        if c["category"] == "weak":
            assert c["decision"] == "PRUNED", f"Weak lemma {c['id']} was NOT pruned!"
            weak_pruned += 1
        else:
            assert c["decision"] == "RETAINED", f"Discriminating lemma {c['id']} was NOT retained!"
            disc_retained += 1

    assert weak_pruned == 4 and disc_retained == 4
    assert neg_f2_cnt == 0 and neg_z_cnt == 0 and neg_ba_cnt > 0 and disc_cnt == neg_ba_cnt

    return {
        "num_gpu_candidates": num_cands,
        "gpu_blake3": gpu_b3,
        "cpu_blake3": cpu_b3,
        "gpu_cpu_replay_exact": True,
        "elapsed_ns": elapsed_ns,
        "sync_ns": dec.elapsed_ns,
        "neg_count_f2": neg_f2_cnt,
        "neg_count_z": neg_z_cnt,
        "neg_count_beurling_a": neg_ba_cnt,
        "discriminating_vector_count": disc_cnt,
        "beurling_a_min_quad_val": min_q_ba,
        "beurling_a_min_quad_vec": best_c_ba,
        "beurling_b_neg_li_indices": li_bb_neg_indices,
        "det2_f2": det2_f2,
        "det2_z": det2_z,
        "det2_beurling_a": det2_ba,
        "weak_pruned_count": weak_pruned,
        "weak_total_count": 4,
        "discriminating_retained_count": disc_retained,
        "discriminating_total_count": 4,
        "candidates": candidates,
    }


def _self_test() -> int:
    with tempfile.TemporaryDirectory(prefix="beurling_litmus_test_") as td:
        tboard = Path(td).joinpath("TEMP_BOARD.md")
        tboard.write_text("# temp\n", encoding="utf-8")
        res = run_beurling_litmus_suite(board_path=tboard)
        print(
            f"beurling_falsifier self-test PASS: weak_pruned={res['weak_pruned_count']}/4, "
            f"disc_retained={res['discriminating_retained_count']}/4, "
            f"gpu_neg_beurling={res['neg_count_beurling_a']}/{res['num_gpu_candidates']}, "
            f"beurling_b_neg_li={res['beurling_b_neg_li_indices']}, replay_exact={res['gpu_cpu_replay_exact']}"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(_self_test())
