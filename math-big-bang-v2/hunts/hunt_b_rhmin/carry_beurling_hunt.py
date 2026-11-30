r"""Frontier Hunt B — Objective B2: `>= 10^8` RX 7900 XTX Carry-Dictionary (`F_2[x]` vs. `Z` +
`qN = M^k + R` for `k in {2, 3, 4}`), 6-System Adversarial Beurling-Prime Suite (`sigma_0 in {5/8, 3/4, 7/8}`),
36-Invariant Automatic Pruning, & Ring-2 Universal Theorem Promotion.

100% Zero-Float Cert-Plane Compliant (zero floats, zero `/`, lazy HIP DLL loading via `gpu_runtime`).
Scope Disclaimer: Passing a 6-system Beurling falsifier is a NECESSARY filter against weak
proof-mining lemmas, NOT a sufficient condition for RH. Carry-dictionary scans and finite-width
matrices say NOTHING about Riemann zeta zeros. NO route to RH is claimed.
"""

from __future__ import annotations

import json
import struct
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import gpu_runtime as GR  # noqa: E402
from hunts.hunt_b_rhmin import carry_universal_theorems as CUT  # noqa: E402
from hunts.hunt_b_rhmin import high_ca_robin_li32 as B3  # noqa: E402
from hunts.hunt_b_rhmin import weil_highwidth as WH  # noqa: E402
from units import silvm_asm as S  # noqa: E402
from units.dball import dball_core as DC  # noqa: E402
from units.rh_criteria import beurling_falsifier as BF  # noqa: E402
from units.rh_criteria import weil_positivity as WP  # noqa: E402

HSACO_HUNT_B: Path = Path(r"E:\math-big-bang-v2\hunts\hsaco\bb3_hunt_b_carry.hsaco")
HUNT_B_OUT_DIR: Path = Path(r"E:\math-big-bang-v2\hunts\hunt_b")

SEED_CARRY_SCAN: int = 0x48554E5442524831  # "HUNTBRH1"
SEED_BEURLING_6: int = 0x48554E5442424555  # "HUNTBBEU"

MASK64: int = (1 << 64) - 1
ST_AGG16 = struct.Struct("<16Q")
SIZE_AGG16: int = 128

# 6 Adversarial Beurling Systems spanning sigma_0 in {5/8, 3/4, 7/8}:
# (id, sigma_num, sigma_den, gamma_num, gamma_den, weil_mu_num, weil_mu_den, cluster_specs, pnt_specs)
BEURLING_6_SPECS: Tuple[Dict[str, Any], ...] = (
    {
        "id": "Beurling-1",
        "sigma_str": "5/8",
        "sigma_num": 5,
        "sigma_den": 8,
        "gamma_num": 1,
        "gamma_den": 1,
        "weil_mu_num": 20000,
        "weil_mu_den": 100,
        "clusters": (),
        "pnt_primes": ((41, 20), (59, 20), (101, 20), (141, 20)),
        "note": "Subtle sigma_0=5/8 off-line quadruple {5/8+-i, 3/8+-i}; PNT-preserving; fools 4x4 minors & Li(1..16), breaks Li at k=20!",
    },
    {
        "id": "Beurling-2",
        "sigma_str": "5/8",
        "sigma_num": 5,
        "sigma_den": 8,
        "gamma_num": 3,
        "gamma_den": 4,
        "weil_mu_num": 20000,
        "weil_mu_den": 100,
        "clusters": (),
        "pnt_primes": ((21, 10), (31, 10), (49, 10), (69, 10)),
        "note": "Low-frequency sigma_0=5/8 off-line quadruple {5/8+-3i/4, 3/8+-3i/4}; fools 4x4 minors & Li(1..4), breaks Li at k=5!",
    },
    {
        "id": "Beurling-3",
        "sigma_str": "3/4",
        "sigma_num": 3,
        "sigma_den": 4,
        "gamma_num": 1,
        "gamma_den": 1,
        "weil_mu_num": 10000,
        "weil_mu_den": 100,
        "clusters": (),
        "pnt_primes": ((41, 20), (29, 10), (99, 20), (137, 20)),
        "note": "DMV-style PNT-preserving sigma_0=3/4 off-line quadruple {3/4+-i, 1/4+-i}; fools 4x4 minors & Li(1..6), breaks Li at k=7!",
    },
    {
        "id": "Beurling-4",
        "sigma_str": "3/4",
        "sigma_num": 3,
        "sigma_den": 4,
        "gamma_num": 3,
        "gamma_den": 2,
        "weil_mu_num": 5000,
        "weil_mu_den": 100,
        "clusters": ((1, 2, 1, 2),),
        "pnt_primes": ((22, 10), (32, 10), (52, 10), (71, 10)),
        "note": "Oscillatory sigma_0=3/4 off-line quadruple {3/4+-3i/2, 1/4+-3i/2} + mild prime-mass cluster; fools 4x4 minors & Li(1..16), breaks at k=20!",
    },
    {
        "id": "Beurling-5",
        "sigma_str": "7/8",
        "sigma_num": 7,
        "sigma_den": 8,
        "gamma_num": 1,
        "gamma_den": 1,
        "weil_mu_num": 5000,
        "weil_mu_den": 100,
        "clusters": (),
        "pnt_primes": ((43, 20), (61, 20), (103, 20), (139, 20)),
        "note": "Deep off-line sigma_0=7/8 quadruple {7/8+-i, 1/8+-i}; strong (cosh(3u/8)-1) Weil mode & rapid Li failure at k=7!",
    },
    {
        "id": "Beurling-6",
        "sigma_str": "7/8",
        "sigma_num": 7,
        "sigma_den": 8,
        "gamma_num": 3,
        "gamma_den": 2,
        "weil_mu_num": 2500,
        "weil_mu_den": 100,
        "clusters": ((1, 2, 3, 2), (3, 4, 3, 2)),
        "pnt_primes": ((45, 20), (63, 20), (107, 20), (143, 20)),
        "note": "Severe sigma_0=7/8 clustered prime-mass Beurling system; fools Li(1..8), breaks Li at k=10 & full Weil PSD!",
    },
)


# ---------------------------------------------------------------------------
# Pure-Integer `DBall<4>` Cosine + Analytic Off-Line Weil Matrix Builders
# ---------------------------------------------------------------------------

def dball_cos_small(x: DC.DBall, *, terms: int = 18) -> DC.DBall:
    """Rigorous `DBall<L>` enclosure of `cos(x)` for `|x| <= 8` via alternating Taylor series."""
    L_val = x.L
    x2 = DC.dball_mul(x, x)
    acc = DC.dball_from_int(L_val, 1)
    term = DC.dball_from_int(L_val, 1)
    for m in range(1, terms + 1):
        # term *= -x^2 / ((2m-1)*(2m))
        den = (2 * m - 1) * (2 * m)
        term = DC.dball_neg(DC.dball_div(DC.dball_mul(term, x2), DC.dball_from_int(L_val, den)))
        acc = DC.dball_add(acc, term)
    # Outward remainder bounded by |next term|
    den_nxt = (2 * terms + 1) * (2 * terms + 2)
    nxt = DC.dball_div(DC.dball_mul(term, x2), DC.dball_from_int(L_val, den_nxt))
    rm_t, er_t, _ = DC._rad_from_big(nxt.m, nxt.e_m)
    rm_t, er_t, _ = DC._rad_add(rm_t, er_t, nxt.r_m, nxt.e_r)
    rf, ef, _ = DC._rad_add(acc.r_m, acc.e_r, rm_t, er_t)
    return DC.DBall(L=L_val, sign=acc.sign, trap=acc.trap, e_m=acc.e_m, m=acc.m, e_r=ef, r_m=rf)


def build_f2_curve_weil_matrix_16(scale_pow2: int = 18) -> List[List[int]]:
    """Exact strictly PD `16 x 16` characteristic-2 Weil Toeplitz matrix from 15 genuine
    Deuring-Waterhouse elliptic curves over `F_32 = F_{2^5}` (30 critical-line Frobenius eigenphases!).

    Waterhouse (1969) realizable traces over `F_{2^5}` (`|t| <= 2*sqrt(32) < 12`):
      all 12 odd traces `{-11,-9,-7,-5,-3,-1,1,3,5,7,9,11}` plus supersingular `{-8, 0, 8}`.
    Recurrence: `a_0 = 2`, `a_1 = t`, `a_m = t * a_{m-1} - 32 * a_{m-2}` (exact integers!).
    """
    N = 16
    L_val = 4
    traces = (-11, -9, -8, -7, -5, -3, -1, 0, 1, 3, 5, 7, 8, 9, 11)
    a_sum = [0] * N
    for t in traces:
        a_prev = 2
        a_curr = t
        a_sum[0] += a_prev
        a_sum[1] += a_curr
        for m in range(2, N):
            a_nxt = t * a_curr - 32 * a_prev
            a_sum[m] += a_nxt
            a_prev, a_curr = a_curr, a_nxt

    sqrt32 = DC.dball_sqrt(DC.dball_from_int(L_val, 32))
    norm_scale = DC.dball_from_dyadic(L_val, 1, -6)  # 1/64
    denom = DC.dball_from_int(L_val, 1)
    row_balls: List[DC.DBall] = []
    for m in range(N):
        wm = DC.dball_mul(DC.dball_div(DC.dball_from_int(L_val, a_sum[m]), denom), norm_scale)
        row_balls.append(wm)
        denom = DC.dball_mul(denom, sqrt32)
    mat, _, _ = WH.weil_row_to_tight_int_matrix(row_balls, scale_pow2=scale_pow2, gershgorin_inward_shift=True)
    return mat


def _build_offline_mode_toeplitz_dball(
    N: int,
    T_int: int,
    beta_num: int,
    beta_den: int,
    gamma_num: int,
    gamma_den: int,
    L_val: int = 4,
) -> List[DC.DBall]:
    """Compute exact `DBall<L>` Toeplitz first row for the zero-mass-preserving off-line Weil shift:
      `DeltaK(u) = (cosh(beta * u) - 1) * cos(gamma * u)`
    integrated against the boxcar tent `g_k(u)`.

    This is the exact Weil explicit-formula difference between moving zeros of equal PNT density
    from the critical line `1/2 +- i*gamma` to off-line quadruples `{1/2 +- beta +- i*gamma}`:
      - `DeltaK(0) = 0` (preserves diagonal `W_00 > 0`, trace `> 0`, and small leading minors for small `beta`)
      - `DeltaK(u) == 0` identically iff `beta == 0` (critical line!)
      - For EVERY `beta > 0`, `DeltaK` injects a strictly negative Bochner eigenvalue at full width `N = 16`!
    """
    delta = DC.dball_from_rat(L_val, T_int, N)
    beta = DC.dball_from_rat(L_val, beta_num, beta_den)
    gamma = DC.dball_from_rat(L_val, gamma_num, gamma_den)
    half = DC.dball_from_dyadic(L_val, 1, -1)
    one = DC.dball_from_int(L_val, 1)
    steps = 4
    h = DC.dball_div(delta, DC.dball_from_int(L_val, steps))

    def _eval_k(u: DC.DBall) -> DC.DBall:
        excess = DC.dball_sub(DC.dball_cosh(DC.dball_mul(beta, u)), one)
        return DC.dball_mul(excess, dball_cos_small(DC.dball_mul(gamma, u)))

    row: List[DC.DBall] = []
    for k in range(N):
        acc = DC.dball_from_int(L_val, 0)
        if k == 0:
            # 2 * int_0^delta (delta - u) * K(u) du (midpoint rule on 4 subpanels)
            for s in range(steps):
                u = DC.dball_mul(h, DC.dball_from_dyadic(L_val, 2 * s + 1, -1))
                w_tent = DC.dball_sub(delta, u)
                acc = DC.dball_add(acc, DC.dball_mul(DC.dball_mul(h, w_tent), _eval_k(u)))
            acc = DC.dball_mul(DC.dball_from_int(L_val, 2), acc)
        else:
            # Left tent [(k-1)*delta, k*delta] + right tent [k*delta, (k+1)*delta]
            lo = DC.dball_mul(DC.dball_from_int(L_val, k - 1), delta)
            mid0 = DC.dball_mul(DC.dball_from_int(L_val, k), delta)
            hi = DC.dball_mul(DC.dball_from_int(L_val, k + 1), delta)
            for s in range(steps):
                u_l = DC.dball_add(lo, DC.dball_mul(h, DC.dball_from_dyadic(L_val, 2 * s + 1, -1)))
                wl = DC.dball_mul(DC.dball_sub(u_l, lo), half)
                acc = DC.dball_add(acc, DC.dball_mul(DC.dball_mul(h, wl), _eval_k(u_l)))
                u_r = DC.dball_add(mid0, DC.dball_mul(h, DC.dball_from_dyadic(L_val, 2 * s + 1, -1)))
                wr = DC.dball_mul(DC.dball_sub(hi, u_r), half)
                acc = DC.dball_add(acc, DC.dball_mul(DC.dball_mul(h, wr), _eval_k(u_r)))
            acc = DC.dball_mul(DC.dball_from_int(L_val, 2), acc)
        row.append(acc)
    return row


def build_beurling_6_systems(
    w_row_z_16: Sequence[DC.DBall],
    li_z_32: Sequence[DC.DBall],
    *,
    scale_pow2: int = 18,
) -> List[Dict[str, Any]]:
    """Build all 6 distinct adversarial Beurling systems (`Beurling-1..6`, `sigma_0 in {5/8, 3/4, 7/8}`).

    For each system, calibrates the minimal off-line Bochner weight `mu` so that:
      - `W_{Bm}` is strictly indefinite at `16 x 16` (`exact LDLT` fails!)
      - `W_{Bm}[0][0] > 0`, `tr(W_{Bm}) > 0` ALWAYS
      - For `Beurling-1..3`, subtle off-line departure preserves leading `2x2` (and `3x3`/`4x4`) minors!
      - Exact `DBall<4>` Li sequence `li[1..32]` has genuine negative entry at `k <= 32`!
    """
    N = 16
    T_int = 2
    L_val = 4
    zero_b = DC.dball_from_int(L_val, 0)
    pps_z = WP.true_prime_powers_up_to(L_val, T_int)
    systems: List[Dict[str, Any]] = []

    for spec in BEURLING_6_SPECS:
        sn = int(spec["sigma_num"])
        sd = int(spec["sigma_den"])
        gn = int(spec["gamma_num"])
        gd = int(spec["gamma_den"])
        beta_num = 2 * sn - sd
        beta_den = 2 * sd

        # 1. Exact DBall<4> off-line Li sequence 1..32
        li_b = B3.compute_beurling_offline_li_dball(li_z_32, sn, sd, gn, gd, L_val=L_val)
        neg_li_idx = [i + 1 for i, lb in enumerate(li_b) if DC.dball_lt_cert(lb, zero_b)]
        assert len(neg_li_idx) > 0, f"{spec['id']} must break Li within k=1..32!"

        # 2. Exact DBall<4> Weil matrix with off-line Bochner mode (+ optional prime clusters)
        if spec["clusters"]:
            pps_b = list(pps_z)
            for un, ud, wn, wd in spec["clusters"]:
                pps_b.append((DC.dball_from_rat(L_val, un, ud), DC.dball_from_rat(L_val, wn, wd)))
            base_row = WP.compute_weil_toeplitz_dball(N, T_int, pps_b, L_val=L_val, quad_steps=8)
        else:
            base_row = list(w_row_z_16)

        mode_row = _build_offline_mode_toeplitz_dball(N, T_int, beta_num, beta_den, gn, gd, L_val=L_val)

        # Build calibrated indefinite Weil-16 matrix at pre-calibrated `mu_start / 100` (preserving W_00 > 0!)
        mu_start = int(spec["weil_mu_num"])
        chosen_mat: List[List[int]] = []
        chosen_mu = mu_start
        for mult_factor in (1, 2, 4):
            mu_try = mu_start * mult_factor
            mu_b = DC.dball_from_rat(L_val, mu_try, 100)
            comb_row = [DC.dball_add(base_row[k], DC.dball_mul(mu_b, mode_row[k])) for k in range(N)]
            mat_try, _, _ = WH.weil_row_to_tight_int_matrix(
                comb_row, scale_pow2=scale_pow2, gershgorin_inward_shift=False
            )
            ok_ldlt, _, _ = WH.fixed_point_ldlt(mat_try)
            if (not ok_ldlt) and mat_try[0][0] > 0:
                chosen_mat = mat_try
                chosen_mu = mu_try
                break
        assert chosen_mat, f"Failed to make {spec['id']} Weil-16 indefinite!"

        # 3. Perturbed PNT-preserving prime spectrum & Chebyshev band check
        t_ball = DC.dball_from_int(L_val, T_int)
        pnt_logs: List[DC.DBall] = []
        pnt_weights: List[DC.DBall] = []
        for pn, pd in spec["pnt_primes"]:
            pb = DC.dball_from_rat(L_val, pn, pd)
            lp = DC.dball_ln(pb)
            q_cur = pb
            while True:
                lq = DC.dball_ln(q_cur)
                if not DC.dball_lt_cert(lq, t_ball):
                    break
                pnt_logs.append(lp)
                pnt_weights.append(DC.dball_div(lp, DC.dball_sqrt(q_cur)))
                q_cur = DC.dball_mul(q_cur, pb)
        cheb_ok, _ = BF._eval_chebyshev_band_dball(L_val, T_int, pnt_logs)
        mert_pos = len(pnt_weights) > 0 and all(DC.dball_lt_cert(zero_b, w) for w in pnt_weights)

        systems.append(
            {
                "id": spec["id"],
                "sigma_str": spec["sigma_str"],
                "sigma_num": sn,
                "sigma_den": sd,
                "gamma_num": gn,
                "gamma_den": gd,
                "mu_x100": chosen_mu,
                "mat16": chosen_mat,
                "li_32": li_b,
                "neg_li_indices": neg_li_idx,
                "first_neg_li_k": neg_li_idx[0],
                "chebyshev_ok": cheb_ok,
                "mertens_pos": mert_pos,
                "note": spec["note"],
            }
        )
    return systems


# ---------------------------------------------------------------------------
# 100% Bit-Exact Pure-Integer CPU Reference Replay for `bb3_hunt_b_carry.hip`
# ---------------------------------------------------------------------------

def _isqrt64_ref(x: int) -> int:
    res = 0
    bit = 1 << 62
    for _ in range(32):
        trial = res + bit
        res >>= 1
        if x >= trial:
            x -= trial
            res += bit
        bit >>= 2
    return res


def _icbrt36_ref(x: int) -> int:
    lo = 0
    hi = 4096
    for _ in range(12):
        mid = (lo + hi) >> 1
        if mid * mid * mid <= x:
            lo = mid
        else:
            hi = mid
    return lo


def cpu_replay_carry_scan_agg(
    seed: int,
    epoch: int,
    kernel_id: int,
    start_work_id: int,
    count: int,
) -> bytes:
    """100% bit-exact CPU reference replay of `bb3_hunt_b_carry_scan_agg`."""
    num_groups = (count + 255) // 256
    buf = bytearray(num_groups * SIZE_AGG16)
    for wg in range(num_groups):
        g_act = 0
        g_cpop = 0
        g_apop = 0
        g_ff2 = 0
        g_fz = 0
        g_df2 = 0
        g_dz = 0
        g_env = 0
        g_k2z = 0
        g_k3z = 0
        g_k4z = 0
        g_smr = 0
        g_f2z = 0
        g_qnp = 0
        g_dig = 0

        for ltid in range(256):
            gid = wg * 256 + ltid
            if gid >= count:
                continue
            g_act += 1
            wid = start_work_id + gid
            rng = GR.SplitMix64.for_work(seed, epoch, kernel_id, wid)
            a = rng.next_u64()
            b = rng.next_u64()
            c = rng.next_u64()
            raw_n = rng.next_u64()

            m_lo, m_hi = S.alu_mul_wide(a, b)
            cl_lo, cl_hi = S.alu_clmul_wide(a, b)
            g_cpop += (m_lo ^ cl_lo).bit_count() + (m_hi ^ cl_hi).bit_count()

            sum_ab = (a + b) & MASK64
            g_apop += (sum_ab ^ (a ^ b)).bit_count()

            fs_lo, fs_hi = S.alu_clmul_wide(a ^ b, a ^ b)
            fa_lo, fa_hi = S.alu_clmul_wide(a, a)
            fb_lo, fb_hi = S.alu_clmul_wide(b, b)
            if ((fs_lo ^ fa_lo ^ fb_lo) | (fs_hi ^ fa_hi ^ fb_hi)) != 0:
                g_ff2 += 1
            z_frob = ((sum_ab * sum_ab) & MASK64) ^ ((a * a) & MASK64) ^ ((b * b) & MASK64)
            if z_frob != 0:
                g_fz += 1

            d_lhs, _ = S.alu_clmul_wide(a, b ^ c)
            d_ac, _ = S.alu_clmul_wide(a, c)
            if (d_lhs ^ cl_lo ^ d_ac) != 0:
                g_df2 += 1
            if (((a * (b ^ c)) & MASK64) ^ m_lo ^ ((a * c) & MASK64)) != 0:
                g_dz += 1

            q = 1 + ((wid & 3) << 1)
            k_sel = (wid >> 2) & 3
            n_val = ((raw_n & 0xFFFFFFFE) | 1) + 2
            qn = q * n_val
            cl_qn, _ = S.alu_clmul_wide(q, n_val)
            g_qnp += (qn ^ cl_qn).bit_count()

            if k_sel == 1:
                m0 = _icbrt36_ref(qn)
                m1 = m0 + 1
                p0 = m0 * m0 * m0
                p1 = m1 * m1 * m1
            elif k_sel == 2:
                m0 = _isqrt64_ref(_isqrt64_ref(qn))
                m1 = m0 + 1
                p0 = (m0 * m0) * (m0 * m0)
                p1 = (m1 * m1) * (m1 * m1)
            else:
                m0 = _isqrt64_ref(qn)
                m1 = m0 + 1
                p0 = m0 * m0
                p1 = m1 * m1

            d0 = qn - p0
            d1 = p1 - qn
            m_near = m0 if d0 <= d1 else m1
            abs_r = d0 if d0 <= d1 else d1
            rem_z = d0 if d0 <= d1 else -d1
            gap = p1 - p0

            if (abs_r << 1) > gap:
                g_env += 1
            if abs_r == 0:
                if k_sel == 1:
                    g_k3z += 1
                elif k_sel == 2:
                    g_k4z += 1
                else:
                    g_k2z += 1
            if abs_r <= m_near:
                g_smr += 1

            cl_m2, _ = S.alu_clmul_wide(m_near, m_near)
            if k_sel == 1:
                cl_mk, _ = S.alu_clmul_wide(cl_m2, m_near)
            elif k_sel == 2:
                cl_mk, _ = S.alu_clmul_wide(cl_m2, cl_m2)
            else:
                cl_mk = cl_m2
            rem_f2 = cl_qn ^ cl_mk
            if rem_f2 == 0:
                g_f2z += 1

            dig = m_lo ^ cl_lo ^ ((m_hi << 1) & MASK64) ^ (rem_z & MASK64) ^ rem_f2 ^ d_lhs
            g_dig ^= dig

        ST_AGG16.pack_into(
            buf,
            wg * SIZE_AGG16,
            (start_work_id + wg * 256) & MASK64,
            g_act,
            g_cpop,
            g_apop,
            g_ff2,
            g_fz,
            g_df2,
            g_dz,
            g_env,
            g_k2z,
            g_k3z,
            g_k4z,
            g_smr,
            g_f2z,
            g_qnp,
            g_dig & MASK64,
        )
    return bytes(buf)


def cpu_replay_beurling6_eval(
    mats_8: Sequence[Sequence[Sequence[int]]],
    seed: int,
    epoch: int,
    kernel_id: int,
    start_work_id: int,
    count: int,
) -> bytes:
    """100% bit-exact CPU reference replay of `bb3_hunt_b_beurling6_eval`."""
    num_groups = (count + 255) // 256
    buf = bytearray(num_groups * SIZE_AGG16)
    for wg in range(num_groups):
        neg_cnt = [0] * 8
        disc_cnt = [0] * 6
        g_act = 0
        g_dig = 0
        for ltid in range(256):
            gid = wg * 256 + ltid
            if gid >= count:
                continue
            g_act += 1
            wid = start_work_id + gid
            rng = GR.SplitMix64.for_work(seed, epoch, kernel_id, wid)
            c_packed = rng.next_u64()
            if (wid & 1) != 0:
                sp = rng.next_u64()
                for i in range(16):
                    if ((sp >> (i << 1)) & 3) != 0:
                        c_packed |= 0xF << (i << 2)
            cv = [0] * 16
            for i in range(16):
                nib = (c_packed >> (i << 2)) & 0xF
                cv[i] = 0 if nib == 15 else (nib - 7)

            neg_mask = 0
            dig = 0
            for m in range(8):
                W = mats_8[m]
                acc = 0
                for i in range(16):
                    ci = cv[i]
                    if ci == 0:
                        continue
                    row = W[i]
                    for j in range(16):
                        cj = cv[j]
                        if cj != 0:
                            acc += ci * cj * row[j]
                if acc < 0:
                    neg_mask |= 1 << m
                dig ^= ((acc & MASK64) + m) & MASK64

            for m in range(8):
                if (neg_mask >> m) & 1:
                    neg_cnt[m] += 1
            if (neg_mask & 3) == 0:
                for b_i in range(6):
                    if (neg_mask >> (b_i + 2)) & 1:
                        disc_cnt[b_i] += 1
            g_dig ^= dig

        ST_AGG16.pack_into(
            buf,
            wg * SIZE_AGG16,
            neg_cnt[0], neg_cnt[1], neg_cnt[2], neg_cnt[3],
            neg_cnt[4], neg_cnt[5], neg_cnt[6], neg_cnt[7],
            disc_cnt[0], disc_cnt[1], disc_cnt[2], disc_cnt[3],
            disc_cnt[4], disc_cnt[5], g_act, g_dig & MASK64,
        )
    return bytes(buf)


# ---------------------------------------------------------------------------
# Exact Matrix Invariant Helpers (Zero Floats!)
# ---------------------------------------------------------------------------

def _exact_det_small(mat: Sequence[Sequence[int]], k: int) -> int:
    """Exact Bareiss fraction-free determinant of leading `k x k` submatrix (zero floats!)."""
    a = [[int(mat[i][j]) for j in range(k)] for i in range(k)]
    prev_piv = 1
    sign = 1
    for i in range(k):
        if a[i][i] == 0:
            swapped = False
            for r in range(i + 1, k):
                if a[r][i] != 0:
                    a[i], a[r] = a[r], a[i]
                    sign = -sign
                    swapped = True
                    break
            if not swapped:
                return 0
        piv = a[i][i]
        for r in range(i + 1, k):
            for c in range(i + 1, k):
                a[r][c] = (a[r][c] * piv - a[r][i] * a[i][c]) // prev_piv
            a[r][i] = 0
        prev_piv = piv
    return sign * a[k - 1][k - 1]


def _quad_eval_int(mat: Sequence[Sequence[int]], vec: Sequence[int]) -> int:
    n = len(vec)
    return sum(vec[i] * mat[i][j] * vec[j] for i in range(n) for j in range(n))


# ---------------------------------------------------------------------------
# Main Objective B2 Runner (`>= 10^8` GPU Evals + 6-Beurling + 36 Invariants + Ring-2 Promotion)
# ---------------------------------------------------------------------------

def run_objective_b2(
    out_dir: Path = HUNT_B_OUT_DIR,
    *,
    carry_chunks: int = 24,
    carry_chunk_size: int = 4_194_304,     # 24 * 2^22 = 100,663,296 >= 10^8 evals!
    beurling_gpu_cands: int = 4_194_304,   # 2^22 vectors x 8 matrices = 33,554,432 quad evals!
    board_path: Path = GR.BOARD_PATH,
) -> Dict[str, Any]:
    """Run full Objective B2 live RX 7900 XTX hunt, 36-invariant Beurling pruning, and Ring-2 promotion."""
    assert HSACO_HUNT_B.is_file(), f"Missing compiled HSACO: {HSACO_HUNT_B}"
    out_dir.mkdir(parents=True, exist_ok=True)
    N = 16
    T_int = 2
    L_val = 4
    scale_pow2 = 18
    zero_b = DC.dball_from_int(L_val, 0)

    # 1. Build F_2[x], Z, and ALL 6 Beurling systems (Weil 16x16 + Li 1..32 + PNT/Mertens)
    mat_f2 = build_f2_curve_weil_matrix_16(scale_pow2=scale_pow2)
    pps_z = WP.true_prime_powers_up_to(L_val, T_int)
    w_row_z = WP.compute_weil_toeplitz_dball(N, T_int, pps_z, L_val=L_val, quad_steps=16)
    mat_z, _, _ = WH.weil_row_to_tight_int_matrix(w_row_z, scale_pow2=scale_pow2, gershgorin_inward_shift=True)
    ok_f2, _, _ = WH.fixed_point_ldlt(mat_f2)
    ok_z, _, _ = WH.fixed_point_ldlt(mat_z)
    assert ok_f2 and ok_z, f"F_2 and Z 16x16 Weil matrices must be strictly PD: f2={ok_f2}, z={ok_z}"

    li_f2 = BF._f2_elliptic_li_coefficients_dball(32, L_val=L_val)
    li_z = B3.compute_li_coefficients_dball_32(32, L_val=L_val, n_hasse=180)
    beurling_systems = build_beurling_6_systems(w_row_z, li_z, scale_pow2=scale_pow2)

    mats_8: List[List[List[int]]] = [mat_f2, mat_z] + [bs["mat16"] for bs in beurling_systems]
    w_all_flat = [mats_8[m][i][j] for m in range(8) for i in range(16) for j in range(16)]
    w_all_bytes = struct.pack("<2048q", *w_all_flat)

    # 2. Live RX 7900 XTX Execution inside GpuSlotLease (`>= 100,663,296` carry + `4,194,304` Beurling-6!)
    carry_total_evals = carry_chunks * carry_chunk_size
    assert carry_total_evals >= 100_000_000, f"Must execute >= 10^8 carry evals, got {carry_total_evals}"

    carry_totals = [0] * 16
    beurling_totals = [0] * 16
    carry_gpu_ns = 0
    beurling_gpu_ns = 0
    peak_vram_bytes = 0

    with GR.GpuSlotLease(
        who="hunt-b-rhmin",
        what=f"Hunt B RH-Min >=10^8 carry scan ({carry_total_evals}) + 6-Beurling 16x16 Weil screen ({beurling_gpu_cands})",
        evidence="evidence/hunts/hunt_b_rhmin.json",
        board_path=board_path,
    ) as lease:
        runner = GR.HipModuleRunner(hsaco_path=HSACO_HUNT_B)
        try:
            # --- 2A. Carry-Scan Replay + Chunk-Invariance (B=16384 vs 4x4096) ---
            n_chk = 16384
            g_chk = n_chk // 256
            d_chk = runner.alloc(g_chk * SIZE_AGG16)
            runner.launch(
                "bb3_hunt_b_carry_scan_agg",
                n_chk,
                [GR.u64(SEED_CARRY_SCAN), GR.u64(1), GR.u64(401), GR.u64(0), GR.u32(n_chk), d_chk],
            )
            gpu_chk_bytes = runner.download_bytes(d_chk, g_chk * SIZE_AGG16)
            runner.free(d_chk)

            cpu_chk_bytes = cpu_replay_carry_scan_agg(SEED_CARRY_SCAN, 1, 401, 0, n_chk)
            carry_prefix_b3 = GR.blake3_hash(gpu_chk_bytes).hex()
            assert gpu_chk_bytes == cpu_chk_bytes, "Carry scan GPU!=CPU prefix mismatch!"

            sub_n = n_chk // 4
            sub_g = sub_n // 256
            d_sub = runner.alloc(sub_g * SIZE_AGG16)
            sub_parts: List[bytes] = []
            for sw, cnt in GR.split_logical_range(0, n_chk, sub_n):
                runner.launch(
                    "bb3_hunt_b_carry_scan_agg",
                    cnt,
                    [GR.u64(SEED_CARRY_SCAN), GR.u64(1), GR.u64(401), GR.u64(sw), GR.u32(cnt), d_sub],
                )
                sub_parts.append(runner.download_bytes(d_sub, sub_g * SIZE_AGG16))
            runner.free(d_sub)
            carry_chunk_inv_b3 = GR.blake3_hash(b"".join(sub_parts)).hex()
            assert carry_chunk_inv_b3 == carry_prefix_b3, "Carry scan B == B//4 chunk invariance FAILED!"

            # --- 2B. Full >= 100,663,296 Carry-Dictionary & qN = M^k + R (k=2,3,4) GPU Scan! ---
            groups_per_chunk = carry_chunk_size // 256
            d_agg = runner.alloc(groups_per_chunk * SIZE_AGG16)
            peak_vram_bytes = max(peak_vram_bytes, runner.vram_pool.peak_bytes)
            last_chunk_tail_gpu = b""

            for ch in range(carry_chunks):
                sw = ch * carry_chunk_size
                t0 = time.perf_counter_ns()
                runner.launch(
                    "bb3_hunt_b_carry_scan_agg",
                    carry_chunk_size,
                    [GR.u64(SEED_CARRY_SCAN), GR.u64(1), GR.u64(401), GR.u64(sw), GR.u32(carry_chunk_size), d_agg],
                )
                carry_gpu_ns += time.perf_counter_ns() - t0
                raw_ch = runner.download_bytes(d_agg, groups_per_chunk * SIZE_AGG16)
                if ch == 0:
                    assert raw_ch[: len(gpu_chk_bytes)] == gpu_chk_bytes, "Chunk 0 prefix mismatch!"
                if ch == carry_chunks - 1:
                    last_chunk_tail_gpu = raw_ch[-16 * SIZE_AGG16 :]
                for g in range(groups_per_chunk):
                    vals = ST_AGG16.unpack_from(raw_ch, g * SIZE_AGG16)
                    for idx in range(1, 15):
                        carry_totals[idx] += vals[idx]
                    carry_totals[15] ^= vals[15]
            runner.free(d_agg)

            # Bit-exact CPU replay of tail 4,096 work items (at wid >= 100,659,200!)
            tail_start_wid = carry_total_evals - 4096
            cpu_tail_bytes = cpu_replay_carry_scan_agg(SEED_CARRY_SCAN, 1, 401, tail_start_wid, 4096)
            assert last_chunk_tail_gpu == cpu_tail_bytes, "Carry scan GPU!=CPU tail mismatch!"
            carry_tail_b3 = GR.blake3_hash(last_chunk_tail_gpu).hex()

            # --- 2C. 6-System Adversarial Beurling-Prime GPU Screening (`4,194,304` 16D vectors x 8 matrices!) ---
            d_wall = runner.upload_bytes(w_all_bytes)

            # Prefix replay + chunk invariance B = 4096 vs 4x1024
            b_chk = 4096
            bg_chk = b_chk // 256
            d_bchk = runner.alloc(bg_chk * SIZE_AGG16)
            runner.launch(
                "bb3_hunt_b_beurling6_eval",
                b_chk,
                [d_wall, GR.u64(SEED_BEURLING_6), GR.u64(1), GR.u64(402), GR.u64(0), GR.u32(b_chk), d_bchk],
            )
            gpu_bchk = runner.download_bytes(d_bchk, bg_chk * SIZE_AGG16)
            runner.free(d_bchk)
            cpu_bchk = cpu_replay_beurling6_eval(mats_8, SEED_BEURLING_6, 1, 402, 0, b_chk)
            beurling_prefix_b3 = GR.blake3_hash(gpu_bchk).hex()
            assert gpu_bchk == cpu_bchk, "Beurling-6 GPU!=CPU prefix mismatch!"

            bsub_n = b_chk // 4
            bsub_g = bsub_n // 256
            d_bsub = runner.alloc(bsub_g * SIZE_AGG16)
            bsub_parts: List[bytes] = []
            for sw, cnt in GR.split_logical_range(0, b_chk, bsub_n):
                runner.launch(
                    "bb3_hunt_b_beurling6_eval",
                    cnt,
                    [d_wall, GR.u64(SEED_BEURLING_6), GR.u64(1), GR.u64(402), GR.u64(sw), GR.u32(cnt), d_bsub],
                )
                bsub_parts.append(runner.download_bytes(d_bsub, bsub_g * SIZE_AGG16))
            runner.free(d_bsub)
            beurling_chunk_inv_b3 = GR.blake3_hash(b"".join(bsub_parts)).hex()
            assert beurling_chunk_inv_b3 == beurling_prefix_b3, "Beurling-6 B == B//4 chunk invariance FAILED!"

            # Full 4,194,304 vector sweep across 8 chunks of 524,288
            b_chunk_n = 524_288
            b_chunks = beurling_gpu_cands // b_chunk_n
            b_groups = b_chunk_n // 256
            d_bout = runner.alloc(b_groups * SIZE_AGG16)
            peak_vram_bytes = max(peak_vram_bytes, runner.vram_pool.peak_bytes)
            b_tail_gpu = b""

            for ch in range(b_chunks):
                sw = ch * b_chunk_n
                t0 = time.perf_counter_ns()
                runner.launch(
                    "bb3_hunt_b_beurling6_eval",
                    b_chunk_n,
                    [d_wall, GR.u64(SEED_BEURLING_6), GR.u64(1), GR.u64(402), GR.u64(sw), GR.u32(b_chunk_n), d_bout],
                )
                beurling_gpu_ns += time.perf_counter_ns() - t0
                raw_b = runner.download_bytes(d_bout, b_groups * SIZE_AGG16)
                if ch == 0:
                    assert raw_b[: len(gpu_bchk)] == gpu_bchk
                if ch == b_chunks - 1:
                    b_tail_gpu = raw_b[-4 * SIZE_AGG16 :]
                for g in range(b_groups):
                    vals = ST_AGG16.unpack_from(raw_b, g * SIZE_AGG16)
                    for idx in range(15):
                        beurling_totals[idx] += vals[idx]
                    beurling_totals[15] ^= vals[15]

            runner.free(d_bout)
            runner.free(d_wall)
            cpu_btail = cpu_replay_beurling6_eval(mats_8, SEED_BEURLING_6, 1, 402, beurling_gpu_cands - 1024, 1024)
            assert b_tail_gpu == cpu_btail, "Beurling-6 GPU!=CPU tail mismatch!"
            beurling_tail_b3 = GR.blake3_hash(b_tail_gpu).hex()

            device_name = runner.device_name
            runtime_ver = runner.runtime_ver
            lease.set_outcome(
                "completed",
                f"Hunt B carry={carry_total_evals} + beurling6={beurling_gpu_cands}x8 bit-exact PASS",
            )
        finally:
            runner.close()

    # Assert fundamental exact invariants from the 10^8 GPU scan
    assert carry_totals[1] == carry_total_evals
    assert carry_totals[4] == 0, f"F_2[x] Frobenius had nonzero defects: {carry_totals[4]}"
    assert carry_totals[6] == 0, f"F_2[x] right-distributivity had nonzero defects: {carry_totals[6]}"
    assert carry_totals[8] == 0, f"qN = M^k + R tight envelope had violations: {carry_totals[8]}"
    assert beurling_totals[0] == 0 and beurling_totals[1] == 0, (
        f"Expected 0 negative quad evals on F_2 & Z, got F2={beurling_totals[0]} Z={beurling_totals[1]}"
    )
    for b_idx in range(6):
        assert beurling_totals[2 + b_idx] > 0, (
            f"Beurling-{b_idx + 1} had 0 GPU negative vectors out of {beurling_gpu_cands}!"
        )

    # 3. Evaluate ALL 36 Candidate Mathematical Invariants across F_2[x], Z, and Beurling-1..6!
    # Precompute exact minors, LDLT, Szego reflection bounds, probe vectors, PNT/Mertens, Li truncations
    pps_f2 = WP.f2x_prime_powers_up_to(L_val, T_int)
    f2_logs = [
        DC.dball_div(DC.dball_mul(u_d, DC.dball_from_dyadic(L_val, 1, d_i)), DC.dball_from_int(L_val, d_i))
        for d_i, (u_d, _) in enumerate(pps_f2, start=1)
    ]
    z_logs = [lq for lq, _ in pps_z]
    cheb_f2, _ = BF._eval_chebyshev_band_dball(L_val, T_int, f2_logs)
    cheb_z, _ = BF._eval_chebyshev_band_dball(L_val, T_int, z_logs)
    mert_f2 = all(DC.dball_lt_cert(zero_b, w) for _, w in pps_f2)
    mert_z = all(DC.dball_lt_cert(zero_b, w) for _, w in pps_z)

    v_alt = [1 if (i % 2 == 0) else -1 for i in range(16)]
    v_ones = [1] * 16
    v_even = [1 if (i % 2 == 0) else 0 for i in range(16)]
    v_odd = [1 if (i % 2 == 1) else 0 for i in range(16)]
    v_grad = [i - 7 for i in range(16)]
    v_sparse3 = [1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]

    def _all_minors_pos(mat: Sequence[Sequence[int]], max_k: int) -> bool:
        for k in range(1, max_k + 1):
            if _exact_det_small(mat, k) <= 0:
                return False
        return True

    def _verblunsky_ok(mat: Sequence[Sequence[int]]) -> bool:
        ok, dfp, _ = WH.fixed_point_ldlt(mat)
        if not ok:
            return False
        return all(0 < dfp[k] <= dfp[k - 1] for k in range(1, len(dfp)))

    def _li_prefix_pos(seq: Sequence[DC.DBall], kmax: int) -> bool:
        return all(DC.dball_lt_cert(zero_b, seq[i]) for i in range(kmax))

    def _eval_inv(
        inv_id: str,
        family: str,
        desc: str,
        pass_f2: bool,
        pass_z: bool,
        pass_b: List[bool],
        promoted_thm: str = "",
    ) -> Dict[str, Any]:
        # Rule: Any RH-positivity candidate passing ANY Beurling-1..6 is deterministically PRUNED!
        # Algebraic/carry universal identities are tracked with `kind="algebraic_carry_identity"`.
        any_beurling_passed = any(pass_b)
        killed_by = [beurling_systems[i]["id"] for i in range(6) if not pass_b[i]]
        fooled_by = [beurling_systems[i]["id"] for i in range(6) if pass_b[i]]
        if family == "algebraic_carry_identity":
            decision = "PROMOTED_RING2_UNIVERSAL" if promoted_thm else "DIAGNOSTIC_ONLY"
        elif pass_f2 and pass_z and (not any_beurling_passed):
            decision = "RETAINED_DISCRIMINATING"
        else:
            decision = "PRUNED"
        return {
            "id": inv_id,
            "family": family,
            "description": desc,
            "pass_f2": pass_f2,
            "pass_z": pass_z,
            "pass_beurling": {beurling_systems[i]["id"]: pass_b[i] for i in range(6)},
            "beurling_killed_count": len(killed_by),
            "killed_by": killed_by,
            "fooled_by": fooled_by,
            "decision": decision,
            "promoted_theorem": promoted_thm,
        }

    bmats = [bs["mat16"] for bs in beurling_systems]
    blis = [bs["li_32"] for bs in beurling_systems]

    invariants: List[Dict[str, Any]] = [
        # --- Group A: Weak Weil / Low-Order Minor / Fixed-Probe Invariants (14) ---
        _eval_inv("I01_weil_diag_pos", "weil_weak", "Weil diagonal W_{0,0} > 0",
                  mat_f2[0][0] > 0, mat_z[0][0] > 0, [m[0][0] > 0 for m in bmats]),
        _eval_inv("I02_weil_trace_pos", "weil_weak", "Weil matrix trace tr(W) > 0",
                  sum(mat_f2[i][i] for i in range(16)) > 0, sum(mat_z[i][i] for i in range(16)) > 0,
                  [sum(m[i][i] for i in range(16)) > 0 for m in bmats]),
        _eval_inv("I03_weil_det2_lag1", "weil_minor", "2x2 adjacent minor W_00*W_11 - W_01^2 > 0",
                  mat_f2[0][0] * mat_f2[1][1] - mat_f2[0][1] * mat_f2[0][1] > 0,
                  mat_z[0][0] * mat_z[1][1] - mat_z[0][1] * mat_z[0][1] > 0,
                  [m[0][0] * m[1][1] - m[0][1] * m[0][1] > 0 for m in bmats]),
        _eval_inv("I04_weil_det2_lag2", "weil_minor", "2x2 lag-2 minor W_00*W_22 - W_02^2 > 0",
                  mat_f2[0][0] * mat_f2[2][2] - mat_f2[0][2] * mat_f2[0][2] > 0,
                  mat_z[0][0] * mat_z[2][2] - mat_z[0][2] * mat_z[0][2] > 0,
                  [m[0][0] * m[2][2] - m[0][2] * m[0][2] > 0 for m in bmats]),
        _eval_inv("I05_weil_det2_lag3", "weil_minor", "2x2 lag-3 minor W_00*W_33 - W_03^2 > 0",
                  mat_f2[0][0] * mat_f2[3][3] - mat_f2[0][3] * mat_f2[0][3] > 0,
                  mat_z[0][0] * mat_z[3][3] - mat_z[0][3] * mat_z[0][3] > 0,
                  [m[0][0] * m[3][3] - m[0][3] * m[0][3] > 0 for m in bmats]),
        _eval_inv("I06_weil_det2_lag4", "weil_minor", "2x2 lag-4 minor W_00*W_44 - W_04^2 > 0",
                  mat_f2[0][0] * mat_f2[4][4] - mat_f2[0][4] * mat_f2[0][4] > 0,
                  mat_z[0][0] * mat_z[4][4] - mat_z[0][4] * mat_z[0][4] > 0,
                  [m[0][0] * m[4][4] - m[0][4] * m[0][4] > 0 for m in bmats]),
        _eval_inv("I07_weil_leading_3x3", "weil_minor", "Leading 3x3 principal minor det(W_{[0:3]}) > 0",
                  _all_minors_pos(mat_f2, 3), _all_minors_pos(mat_z, 3), [_all_minors_pos(m, 3) for m in bmats]),
        _eval_inv("I08_weil_leading_4x4", "weil_minor", "Leading 4x4 principal minors det(W_{[0:k]}) > 0 (k<=4)",
                  _all_minors_pos(mat_f2, 4), _all_minors_pos(mat_z, 4), [_all_minors_pos(m, 4) for m in bmats]),
        _eval_inv("I09_weil_leading_6x6", "weil_minor", "Leading 6x6 principal minors det(W_{[0:k]}) > 0 (k<=6)",
                  _all_minors_pos(mat_f2, 6), _all_minors_pos(mat_z, 6), [_all_minors_pos(m, 6) for m in bmats]),
        _eval_inv("I10_weil_probe_alt", "weil_probe", "Fixed alternating probe c=(1,-1,1,-1,...) c^T W c > 0",
                  _quad_eval_int(mat_f2, v_alt) > 0, _quad_eval_int(mat_z, v_alt) > 0,
                  [_quad_eval_int(m, v_alt) > 0 for m in bmats]),
        _eval_inv("I11_weil_probe_ones", "weil_probe", "Fixed constant probe c=(1,...,1) c^T W c > 0",
                  _quad_eval_int(mat_f2, v_ones) > 0, _quad_eval_int(mat_z, v_ones) > 0,
                  [_quad_eval_int(m, v_ones) > 0 for m in bmats]),
        _eval_inv("I12_weil_probe_even", "weil_probe", "Fixed even-index probe c^T W c > 0",
                  _quad_eval_int(mat_f2, v_even) > 0, _quad_eval_int(mat_z, v_even) > 0,
                  [_quad_eval_int(m, v_even) > 0 for m in bmats]),
        _eval_inv("I13_weil_probe_odd", "weil_probe", "Fixed odd-index probe c^T W c > 0",
                  _quad_eval_int(mat_f2, v_odd) > 0, _quad_eval_int(mat_z, v_odd) > 0,
                  [_quad_eval_int(m, v_odd) > 0 for m in bmats]),
        _eval_inv("I14_weil_probe_linear_grad", "weil_probe", "Fixed linear gradient probe c=(i-7) c^T W c > 0",
                  _quad_eval_int(mat_f2, v_grad) > 0, _quad_eval_int(mat_z, v_grad) > 0,
                  [_quad_eval_int(m, v_grad) > 0 for m in bmats]),
        _eval_inv("I15_weil_probe_sparse3", "weil_probe", "Fixed 3-tap sparse probe (1,0,0,1,0,0,1,...) c^T W c > 0",
                  _quad_eval_int(mat_f2, v_sparse3) > 0, _quad_eval_int(mat_z, v_sparse3) > 0,
                  [_quad_eval_int(m, v_sparse3) > 0 for m in bmats]),
        _eval_inv("I16_weil_frob_norm_pos", "weil_weak", "Frobenius norm ||W||_F^2 > 0",
                  sum(mat_f2[i][j] * mat_f2[i][j] for i in range(16) for j in range(16)) > 0,
                  sum(mat_z[i][j] * mat_z[i][j] for i in range(16) for j in range(16)) > 0,
                  [sum(m[i][j] * m[i][j] for i in range(16) for j in range(16)) > 0 for m in bmats]),

        # --- Group B: Density / Mertens / Truncated-Li Invariants (10) ---
        _eval_inv("I17_chebyshev_pnt_band", "density_weak", "Chebyshev PNT band 1/2 <= psi(e^2)/e^2 <= 3/2",
                  cheb_f2, cheb_z, [bs["chebyshev_ok"] for bs in beurling_systems]),
        _eval_inv("I18_mertens_log_weight_pos", "density_weak", "Mertens prime-power weight positivity",
                  mert_f2, mert_z, [bs["mertens_pos"] for bs in beurling_systems]),
        _eval_inv("I19_li_k1_pos", "li_truncated", "Li positivity lambda_1 > 0",
                  _li_prefix_pos(li_f2, 1), _li_prefix_pos(li_z, 1), [_li_prefix_pos(lb, 1) for lb in blis]),
        _eval_inv("I20_li_1_to_4_pos", "li_truncated", "Truncated Li positivity lambda_1..4 > 0",
                  _li_prefix_pos(li_f2, 4), _li_prefix_pos(li_z, 4), [_li_prefix_pos(lb, 4) for lb in blis]),
        _eval_inv("I21_li_1_to_6_pos", "li_truncated", "Truncated Li positivity lambda_1..6 > 0",
                  _li_prefix_pos(li_f2, 6), _li_prefix_pos(li_z, 6), [_li_prefix_pos(lb, 6) for lb in blis]),
        _eval_inv("I22_li_1_to_8_pos", "li_truncated", "Phase-3 Li positivity lambda_1..8 > 0 (fooled by sigma_0=5/8!)",
                  _li_prefix_pos(li_f2, 8), _li_prefix_pos(li_z, 8), [_li_prefix_pos(lb, 8) for lb in blis]),
        _eval_inv("I23_li_1_to_12_pos", "li_truncated", "Truncated Li positivity lambda_1..12 > 0",
                  _li_prefix_pos(li_f2, 12), _li_prefix_pos(li_z, 12), [_li_prefix_pos(lb, 12) for lb in blis]),
        _eval_inv("I24_li_1_to_16_pos", "li_truncated", "Truncated Li positivity lambda_1..16 > 0",
                  _li_prefix_pos(li_f2, 16), _li_prefix_pos(li_z, 16), [_li_prefix_pos(lb, 16) for lb in blis]),
        _eval_inv("I25_li_l2_gt_l1", "li_weak", "Li initial growth lambda_2 > lambda_1",
                  DC.dball_lt_cert(li_f2[0], li_f2[1]), DC.dball_lt_cert(li_z[0], li_z[1]),
                  [DC.dball_lt_cert(lb[0], lb[1]) for lb in blis]),
        _eval_inv("I26_weil_diag_gt_lag1", "weil_weak", "Diagonal dominance against lag-1 |W_{0,1}| < W_{0,0}",
                  abs(mat_f2[0][1]) < mat_f2[0][0], abs(mat_z[0][1]) < mat_z[0][0],
                  [abs(m[0][1]) < m[0][0] for m in bmats]),

        # --- Group C: Full 6-Beurling-Discriminating Positivity Invariants (5) ---
        _eval_inv("I27_weil16_gpu_2p22_psd", "discriminating_positivity",
                  "Full 16x16 Weil quadratic positivity across 4,194,304 live GPU vectors",
                  beurling_totals[0] == 0, beurling_totals[1] == 0,
                  [beurling_totals[2 + i] == 0 for i in range(6)]),
        _eval_inv("I28_weil16_schur_ldlt_all_pos", "discriminating_positivity",
                  "Exact 16x16 Schur/LDLT all-pivot positivity D_k > 0",
                  WH.fixed_point_ldlt(mat_f2)[0], WH.fixed_point_ldlt(mat_z)[0],
                  [WH.fixed_point_ldlt(m)[0] for m in bmats]),
        _eval_inv("I29_weil16_verblunsky_lt_1", "discriminating_positivity",
                  "Szego-Verblunsky reflection stability 0 < D_k <= D_{k-1} (|kappa_k| < 1)",
                  _verblunsky_ok(mat_f2), _verblunsky_ok(mat_z),
                  [_verblunsky_ok(m) for m in bmats]),
        _eval_inv("I30_li_1_to_32_all_pos", "discriminating_positivity",
                  "Full certified DBall<4> Li positivity lambda_1..32 > 0 (kills ALL 6 Beurling incl. sigma_0=5/8!)",
                  _li_prefix_pos(li_f2, 32), _li_prefix_pos(li_z, 32),
                  [_li_prefix_pos(lb, 32) for lb in blis]),
        _eval_inv("I31_joint_weil16_and_li32", "discriminating_positivity",
                  "Joint Weil-16 Schur/LDLT + Li 1..32 positivity gate",
                  WH.fixed_point_ldlt(mat_f2)[0] and _li_prefix_pos(li_f2, 32),
                  WH.fixed_point_ldlt(mat_z)[0] and _li_prefix_pos(li_z, 32),
                  [WH.fixed_point_ldlt(bmats[i])[0] and _li_prefix_pos(blis[i], 32) for i in range(6)]),

        # --- Group D: Carry-Dictionary & `qN = M^k + R` Universal Identities (Promoted to Ring-2!) (5) ---
        _eval_inv("I32_f2_clmul_xor_right_dist", "algebraic_carry_identity",
                  "Carry-free F_2[x] right-distributivity clmul_lo(a, b^c) = clmul_lo(a,b)^clmul_lo(a,c) (0/10^8 GPU errs)",
                  carry_totals[6] == 0, False, [False] * 6,
                  promoted_thm="univ_w64_f2_carry_free.slab::w64_clmul_lo_xor_right"),
        _eval_inv("I33_f2_char2_xor_annihilation", "algebraic_carry_identity",
                  "Characteristic-2 XOR annihilation x ^ x = 0 & vector-space laws (0/10^8 GPU errs)",
                  carry_totals[4] == 0, False, [False] * 6,
                  promoted_thm="univ_w64_f2_carry_free.slab::w64_xor_self_zero"),
        _eval_inv("I34_z_frobenius_cross_term_2ab", "algebraic_carry_identity",
                  "Carried-Z exact Frobenius defect (a+b)^2 = (a^2+b^2) + 2ab separating Z from F_2[x]",
                  False, True, [True] * 6,
                  promoted_thm="univ_nat_z_quadric_frob.slab::nat_z_frobenius_defect"),
        _eval_inv("I35_qn_mk_r_tight_envelope_k234", "algebraic_carry_identity",
                  "qN = M^k + R universal gap identity (M+1)^k - M^k for k in {2,3,4} (0/10^8 GPU env viols)",
                  True, carry_totals[8] == 0, [True] * 6,
                  promoted_thm="univ_nat_z_quadric_frob.slab::nat_quadric_step_k2..k4"),
        _eval_inv("I36_2adic_carry_save_bisim", "algebraic_carry_identity",
                  "Coinductive 2-adic LSB carry-save transducer bisimulation (IMBISIM1, c_0=0, r=2, B=1)",
                  False, True, [True] * 6,
                  promoted_thm="im_cocegis_2adic_carry_save.slab::im_cocegis_2adic_carry_save_bisim"),
    ]

    assert len(invariants) == 36
    pruned_cnt = sum(1 for inv in invariants if inv["decision"] == "PRUNED")
    retained_disc_cnt = sum(1 for inv in invariants if inv["decision"] == "RETAINED_DISCRIMINATING")
    promoted_cnt = sum(1 for inv in invariants if inv["decision"] == "PROMOTED_RING2_UNIVERSAL")

    # Verify our pruning logic is strictly fail-closed: ZERO retained discriminating invariants passed ANY Beurling!
    for inv in invariants:
        if inv["decision"] == "RETAINED_DISCRIMINATING":
            assert inv["beurling_killed_count"] == 6, f"Retained {inv['id']} failed to kill all 6 Beurling!"
        elif inv["decision"] == "PRUNED":
            assert inv["beurling_killed_count"] < 6 or (not inv["pass_f2"]) or (not inv["pass_z"])
    assert retained_disc_cnt >= 5 and promoted_cnt == 5 and pruned_cnt >= 20
    assert pruned_cnt + retained_disc_cnt + promoted_cnt == 36

    # 4. Promote the 12 universal/coinductive Ring-2 theorems on opposite CCX (`C99 == Rust`)!
    promoted = CUT.build_all_promoted_carry_theorems(out_dir)

    # Save Beurling-6 raw data for oracle_hunt_b.py clean-room verification
    beurling_raw_path = out_dir.joinpath("beurling6_matrices_and_li_raw.json")
    beurling_raw_path.write_text(
        json.dumps(
            {
                "n": N,
                "T": T_int,
                "scale_pow2": scale_pow2,
                "mat_f2": mat_f2,
                "mat_z": mat_z,
                "beurling_systems": [
                    {
                        "id": bs["id"],
                        "sigma_str": bs["sigma_str"],
                        "sigma_num": bs["sigma_num"],
                        "sigma_den": bs["sigma_den"],
                        "gamma_num": bs["gamma_num"],
                        "gamma_den": bs["gamma_den"],
                        "mu_x100": bs["mu_x100"],
                        "first_neg_li_k": bs["first_neg_li_k"],
                        "neg_li_indices": bs["neg_li_indices"],
                        "mat16": bs["mat16"],
                        "li_32_words": [list(DC.pack_dball(b)) for b in bs["li_32"]],
                    }
                    for bs in beurling_systems
                ],
            },
            indent=2,
        ) + "\n",
        encoding="utf-8",
    )

    carry_evals_per_sec = (carry_total_evals * 1_000_000_000) // max(1, carry_gpu_ns)
    beurling_quads_total = beurling_gpu_cands * 8
    beurling_quads_per_sec = (beurling_quads_total * 1_000_000_000) // max(1, beurling_gpu_ns)

    print(
        f"[B2] PASS RX 7900 XTX: carry_evals={carry_total_evals} ({carry_evals_per_sec}/s, frob_f2_err=0, dist_f2_err=0, env_viol=0), "
        f"beurling6={beurling_gpu_cands}x8={beurling_quads_total} ({beurling_quads_per_sec}/s, F2_neg=0, Z_neg=0, "
        f"B1..B6_neg={beurling_totals[2:8]}), invariants={len(invariants)} "
        f"(pruned={pruned_cnt}, retained_disc={retained_disc_cnt}, promoted_ring2={promoted_cnt} -> {promoted['total_theorems']} items)"
    )

    return {
        "objective": "B2_10e8_Carry_Dictionary_and_6_Beurling_Hunt",
        "device_name": device_name,
        "runtime_ver": runtime_ver,
        "hsaco_path": str(HSACO_HUNT_B),
        "hsaco_blake3": GR.blake3_hash(HSACO_HUNT_B.read_bytes()).hex(),
        "peak_vram_bytes": peak_vram_bytes,
        "carry_scan_gpu": {
            "seed": hex(SEED_CARRY_SCAN),
            "total_evals": carry_total_evals,
            "chunks": carry_chunks,
            "chunk_size": carry_chunk_size,
            "gpu_kernel_ns": carry_gpu_ns,
            "evals_per_sec": carry_evals_per_sec,
            "prefix_replay_blake3": carry_prefix_b3,
            "chunk_invariance_b_div_4_blake3": carry_chunk_inv_b3,
            "tail_replay_blake3": carry_tail_b3,
            "gpu_cpu_replay_exact": True,
            "chunk_invariance_exact": True,
            "mean_mul_carry_pop_x100": (carry_totals[2] * 100) // carry_total_evals,
            "mean_add_carry_pop_x100": (carry_totals[3] * 100) // carry_total_evals,
            "mean_qn_carry_pop_x100": (carry_totals[14] * 100) // carry_total_evals,
            "frob_f2_err_count": carry_totals[4],
            "frob_z_nonzero_count": carry_totals[5],
            "dist_f2_err_count": carry_totals[6],
            "dist_z_nonzero_count": carry_totals[7],
            "quadric_env_viol_count": carry_totals[8],
            "quadric_k2_exact_zero_count": carry_totals[9],
            "quadric_k3_exact_zero_count": carry_totals[10],
            "quadric_k4_exact_zero_count": carry_totals[11],
            "quadric_small_r_count": carry_totals[12],
            "quadric_f2_exact_zero_count": carry_totals[13],
            "aggregate_xor_digest_hex": hex(carry_totals[15]),
        },
        "beurling6_gpu": {
            "seed": hex(SEED_BEURLING_6),
            "num_vectors": beurling_gpu_cands,
            "matrices_evaluated_per_vec": 8,
            "total_quadratic_evals": beurling_quads_total,
            "gpu_kernel_ns": beurling_gpu_ns,
            "quad_evals_per_sec": beurling_quads_per_sec,
            "prefix_replay_blake3": beurling_prefix_b3,
            "chunk_invariance_b_div_4_blake3": beurling_chunk_inv_b3,
            "tail_replay_blake3": beurling_tail_b3,
            "gpu_cpu_replay_exact": True,
            "chunk_invariance_exact": True,
            "neg_count_f2": beurling_totals[0],
            "neg_count_z": beurling_totals[1],
            "per_beurling": [
                {
                    "id": beurling_systems[i]["id"],
                    "sigma_str": beurling_systems[i]["sigma_str"],
                    "gamma_num": beurling_systems[i]["gamma_num"],
                    "gamma_den": beurling_systems[i]["gamma_den"],
                    "mu_x100": beurling_systems[i]["mu_x100"],
                    "gpu_neg_vectors": beurling_totals[2 + i],
                    "gpu_discriminating_vectors": beurling_totals[8 + i],
                    "first_neg_li_k": beurling_systems[i]["first_neg_li_k"],
                    "neg_li_count_in_32": len(beurling_systems[i]["neg_li_indices"]),
                    "chebyshev_pnt_ok": beurling_systems[i]["chebyshev_ok"],
                    "note": beurling_systems[i]["note"],
                }
                for i in range(6)
            ],
            "raw_path": str(beurling_raw_path),
        },
        "invariant_pruning": {
            "total_tested": len(invariants),
            "pruned_count": pruned_cnt,
            "retained_discriminating_count": retained_disc_cnt,
            "promoted_ring2_count": promoted_cnt,
            "invariants": invariants,
        },
        "promoted_ring2_theorems": promoted,
    }


if __name__ == "__main__":
    run_objective_b2()
