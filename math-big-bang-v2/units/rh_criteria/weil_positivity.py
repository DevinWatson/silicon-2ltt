r"""Frontier Track `RH-Min`: Certified `DBall<4>` Weil Positivity (`W_N >= 0`), `ANTI-VAC-RH-1`, & `DeltaMDL`.

Spec: `spec/FRONTIER_RH_MIN.md` §§1, 2.1, 4 & `spec/V3_MASTER_PLAN.md` Playbook Rules #1, #5.
100% Zero-Float Cert-Plane Compliant (`axiom_mask = 0x0000`, `caps = 0`, zero `sorry`).

Scope Disclaimer: Finite-width Weil positivity (`W_N >= 0`) says NOTHING about Riemann zeta zeros.
NO route to proving or disproving RH is claimed. Literature equivalences are tracked in `paper_inputs`.
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any, Callable, Dict, List, Sequence, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from bench import mod_a_lib as L  # noqa: E402
from units import builder_v3 as B  # noqa: E402
from units import silvm_asm as S  # noqa: E402
from units.dball import dball_core as DC  # noqa: E402

Expr = B.Expr
ImportHandle = B.ImportHandle

MAGIC_WEIL: int = 0x5745494C56333031  # "WEILV301"
C99_BIN: Path = Path(r"E:\math-big-bang-v2\bin\c99\siv3_check_gcc_o2.exe")
RUST_BIN: Path = Path(r"E:\math-big-bang-v2\cargo-target\release\siv3.exe")

WEIL_PAPER_INPUTS: List[Dict[str, str]] = [
    {
        "id": "WEIL-1952",
        "citation": "A. Weil, Sur les formules explicites de la theorie des nombres premiers, Comm. Sem. Math. Univ. Lund, 1952",
    },
    {
        "id": "BOMBIERI-2000",
        "citation": "E. Bombieri, The Riemann Hypothesis, Clay Mathematics Institute Millennium Problem Description, 2000",
    },
    {
        "id": "DMV-2006",
        "citation": "H. G. Diamond, H. L. Montgomery, U. M. A. Vorhauer, Beurling primes with large oscillation, Math. Ann. 334, 1-36, 2006",
    },
]


# ---------------------------------------------------------------------------
# 2nd-Order Taylor-Jet Interval Arithmetic (`f(t) = v0 + v1*t + v2*t^2`) in `DBall<L>`
# Gives 100% rigorous O(h^3) interval quadrature:
#   int_{m-r}^{m+r} f(v) dv in 2*r*f(m) + (2*r^3/3)*jet2(f([m-r, m+r]))
# ---------------------------------------------------------------------------

Jet2 = Tuple[DC.DBall, DC.DBall, DC.DBall]


def _j_const(L_val: int, c: DC.DBall) -> Jet2:
    z = DC.dball_from_int(L_val, 0)
    return (c, z, z)


def _j_var(L_val: int, x: DC.DBall) -> Jet2:
    return (x, DC.dball_from_int(L_val, 1), DC.dball_from_int(L_val, 0))


def _j_add(a: Jet2, b: Jet2) -> Jet2:
    return (DC.dball_add(a[0], b[0]), DC.dball_add(a[1], b[1]), DC.dball_add(a[2], b[2]))


def _j_sub(a: Jet2, b: Jet2) -> Jet2:
    return (DC.dball_sub(a[0], b[0]), DC.dball_sub(a[1], b[1]), DC.dball_sub(a[2], b[2]))


def _j_neg(a: Jet2) -> Jet2:
    return (DC.dball_neg(a[0]), DC.dball_neg(a[1]), DC.dball_neg(a[2]))


def _j_mul(a: Jet2, b: Jet2) -> Jet2:
    c0 = DC.dball_mul(a[0], b[0])
    c1 = DC.dball_add(DC.dball_mul(a[0], b[1]), DC.dball_mul(a[1], b[0]))
    c2 = DC.dball_add(
        DC.dball_add(DC.dball_mul(a[0], b[2]), DC.dball_mul(a[1], b[1])),
        DC.dball_mul(a[2], b[0]),
    )
    return (c0, c1, c2)


def _j_div(a: Jet2, b: Jet2) -> Jet2:
    q0 = DC.dball_div(a[0], b[0])
    q1 = DC.dball_div(DC.dball_sub(a[1], DC.dball_mul(q0, b[1])), b[0])
    q2 = DC.dball_div(
        DC.dball_sub(DC.dball_sub(a[2], DC.dball_mul(q0, b[2])), DC.dball_mul(q1, b[1])),
        b[0],
    )
    return (q0, q1, q2)


def _j_exp(L_val: int, a: Jet2) -> Jet2:
    e0 = DC.dball_exp(a[0])
    e1 = DC.dball_mul(e0, a[1])
    half = DC.dball_from_dyadic(L_val, 1, -1)
    e2 = DC.dball_mul(e0, DC.dball_add(a[2], DC.dball_mul(half, DC.dball_mul(a[1], a[1]))))
    return (e0, e1, e2)


# ---------------------------------------------------------------------------
# Pure-Integer Rigorous `DBall<4>` Weil Explicit-Formula Toeplitz Evaluator
# ---------------------------------------------------------------------------

def _is_prime_small(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def true_prime_powers_up_to(L_val: int, t_limit_int: int) -> List[Tuple[DC.DBall, DC.DBall]]:
    """Return `[(m * ln(p), ln(p) / sqrt(p^m))]` in exact `DBall<L>` for `p^m <= exp(t_limit_int)`."""
    x_bound = 1
    for _ in range(t_limit_int):
        x_bound *= 3
    t_ball = DC.dball_from_int(L_val, t_limit_int)
    out: List[Tuple[DC.DBall, DC.DBall]] = []
    for p in range(2, x_bound + 1):
        if not _is_prime_small(p):
            continue
        lp = DC.dball_ln(DC.dball_from_int(L_val, p))
        pm = p
        m = 1
        while pm <= x_bound:
            u = DC.dball_mul(DC.dball_from_int(L_val, m), lp)
            if DC.dball_lt_cert(u, t_ball):
                wt = DC.dball_div(lp, DC.dball_sqrt(DC.dball_from_int(L_val, pm)))
                out.append((u, wt))
            pm *= p
            m += 1
    return out


def f2x_prime_powers_up_to(L_val: int, t_limit_int: int) -> List[Tuple[DC.DBall, DC.DBall]]:
    """Return `F_2[x]` prime-power weights (affine line / characteristic-2 norm spectrum) up to `exp(T)`."""
    ln2 = DC.dball_ln2(L_val)
    t_ball = DC.dball_from_int(L_val, t_limit_int)
    out: List[Tuple[DC.DBall, DC.DBall]] = []
    d = 1
    while True:
        u = DC.dball_mul(DC.dball_from_int(L_val, d), ln2)
        if not DC.dball_lt_cert(u, t_ball):
            break
        # Characteristic-2 irreducible divisor norm weight scaled to Z-density baseline
        wt = DC.dball_mul(DC.dball_sqrt(DC.dball_from_dyadic(L_val, 1, d)), DC.dball_mul(ln2, DC.dball_from_dyadic(L_val, 1, -2)))
        out.append((u, wt))
        d += 1
    return out


def beurling_offline_prime_powers(L_val: int, t_limit_int: int) -> List[Tuple[DC.DBall, DC.DBall]]:
    """Adversarial Beurling pseudo-prime system with clustered prime mass causing an off-line zero (`c^T W c < 0`)."""
    base = true_prime_powers_up_to(L_val, t_limit_int)
    base.append((DC.dball_from_dyadic(L_val, 1, -1), DC.dball_from_int(L_val, 2)))
    base.append((DC.dball_from_dyadic(L_val, 3, -2), DC.dball_from_int(L_val, 2)))
    return base


def _eval_f0_jet(L_val: int, v: DC.DBall) -> Jet2:
    """Singularity-free 2nd-order Taylor jet of `f0(v) = 2*v*exp(-v/2) / (1 - exp(-2*v))`."""
    half = DC.dball_from_dyadic(L_val, 1, -1)
    vj = _j_var(L_val, v)
    num = _j_exp(L_val, _j_mul(_j_const(L_val, DC.dball_neg(half)), vj))
    if DC.dball_le_cert(v, half):
        # g(v) = (1 - exp(-2*v)) / (2*v) = sum_{m=0}^{K-1} (-2*v)^m / (m+1)! + R_K
        # Differentiating term-by-term gives exact jets (g, g', g''/2)!
        neg2v = DC.dball_mul(DC.dball_from_int(L_val, -2), v)
        K = 22
        # Compute c_m = (-2)^m / (m+1)! * v^m -> jet2 of v^m at v is (v^m, m*v^{m-1}, m*(m-1)/2 * v^{m-2})
        s0 = DC.dball_from_int(L_val, 1)
        s1 = DC.dball_from_int(L_val, 0)
        s2 = DC.dball_from_int(L_val, 0)
        # Keep exact p_m = (-2)^m / (m+1)! as DBall, and v_pow = v^m
        neg2 = DC.dball_from_int(L_val, -2)
        coeff = DC.dball_from_int(L_val, 1)  # (-2)^0 / 1!
        vp0 = DC.dball_from_int(L_val, 1)    # v^0
        vp1 = DC.dball_from_int(L_val, 0)    # v^{-1}
        vp2 = DC.dball_from_int(L_val, 0)    # v^{-2}
        for m in range(1, K):
            coeff = DC.dball_div(DC.dball_mul(coeff, neg2), DC.dball_from_int(L_val, m + 1))
            vp2 = vp1
            vp1 = vp0
            vp0 = DC.dball_mul(vp0, v)
            s0 = DC.dball_add(s0, DC.dball_mul(coeff, vp0))
            s1 = DC.dball_add(s1, DC.dball_mul(DC.dball_mul(coeff, DC.dball_from_int(L_val, m)), vp1))
            if m >= 2:
                m_c2 = (m * (m - 1)) >> 1
                s2 = DC.dball_add(s2, DC.dball_mul(DC.dball_mul(coeff, DC.dball_from_int(L_val, m_c2)), vp2))
        # Rigorous remainder bounds on all 3 derivatives (|2*v| <= 1, K=22 -> < 2^{-60})
        rem = DC.DBall(L=L_val, sign=0, trap=0, e_m=0, m=0, e_r=-56, r_m=1)
        denom = (DC.dball_add(s0, rem), DC.dball_add(s1, rem), DC.dball_add(s2, rem))
        return _j_div(num, denom)
    # Away from 0: direct jet quotient
    one_j = _j_const(L_val, DC.dball_from_int(L_val, 1))
    two_j = _j_const(L_val, DC.dball_from_int(L_val, 2))
    neg2_j = _j_const(L_val, DC.dball_from_int(L_val, -2))
    num_full = _j_mul(two_j, _j_mul(vj, num))
    den_full = _j_sub(one_j, _j_exp(L_val, _j_mul(neg2_j, vj)))
    return _j_div(num_full, den_full)


def _eval_arch_kernel_jet_away_zero(L_val: int, v: DC.DBall) -> Jet2:
    """2nd-order Taylor jet of `2 * exp(-v/2) / (1 - exp(-2*v))` for `v > 0`."""
    vj = _j_var(L_val, v)
    one_j = _j_const(L_val, DC.dball_from_int(L_val, 1))
    two_j = _j_const(L_val, DC.dball_from_int(L_val, 2))
    neg_half_j = _j_const(L_val, DC.dball_from_dyadic(L_val, -1, -1))
    neg2_j = _j_const(L_val, DC.dball_from_int(L_val, -2))
    num = _j_mul(two_j, _j_exp(L_val, _j_mul(neg_half_j, vj)))
    den = _j_sub(one_j, _j_exp(L_val, _j_mul(neg2_j, vj)))
    return _j_div(num, den)


def _integrate_taylor2_enclosure(
    L_val: int,
    a_lo: DC.DBall,
    a_hi: DC.DBall,
    steps: int,
    jet_fn: Callable[[DC.DBall], Jet2],
) -> DC.DBall:
    """100% rigorous O(h^3) Taylor-midpoint enclosure of `int_{a_lo}^{a_hi} f(v) dv` in `DBall<L>`."""
    width = DC.dball_sub(a_hi, a_lo)
    h = DC.dball_div(width, DC.dball_from_int(L_val, steps))
    r = DC.dball_mul(h, DC.dball_from_dyadic(L_val, 1, -1))
    # Symmetric box [-r, +r] covering r + its own rounding error
    rm_r, er_r, _ = DC._rad_from_big(r.m, r.e_m)
    rm_r, er_r, _ = DC._rad_add(rm_r, er_r, r.r_m, r.e_r)
    half_box = DC.DBall(L=L_val, sign=0, trap=0, e_m=0, m=0, e_r=er_r, r_m=rm_r)

    # Coefficient for 2nd-order remainder: (2 * r^3) / 3 = h^3 / 12
    r3_coeff = DC.dball_div(DC.dball_mul(DC.dball_from_int(L_val, 2), DC.dball_mul(r, DC.dball_mul(r, r))), DC.dball_from_int(L_val, 3))
    acc = DC.dball_from_int(L_val, 0)
    for m in range(steps):
        mid = DC.dball_add(a_lo, DC.dball_mul(h, DC.dball_from_dyadic(L_val, 2 * m + 1, -1)))
        sub_iv = DC.dball_add(mid, half_box)
        f_mid = jet_fn(mid)[0]
        j2_iv = jet_fn(sub_iv)[2]
        # int_{mid-r}^{mid+r} f(v) dv in h * f(mid) + (2*r^3/3) * j2(sub_iv)
        panel = DC.dball_add(DC.dball_mul(h, f_mid), DC.dball_mul(r3_coeff, j2_iv))
        acc = DC.dball_add(acc, panel)
    return acc


def compute_weil_toeplitz_dball(
    N: int,
    T_int: int,
    prime_powers: Sequence[Tuple[DC.DBall, DC.DBall]],
    *,
    L_val: int = 4,
    quad_steps: int = 16,
) -> List[DC.DBall]:
    """Compute certified `DBall<L>` Toeplitz first row `w[0..N-1]` of the `N x N` Weil matrix on `[-T/2, T/2]`."""
    T = DC.dball_from_int(L_val, T_int)
    D = DC.dball_div(T, DC.dball_from_int(L_val, N))
    half = DC.dball_from_dyadic(L_val, 1, -1)
    one = DC.dball_from_int(L_val, 1)
    two = DC.dball_from_int(L_val, 2)
    sixteen = DC.dball_from_int(L_val, 16)

    pi_b = DC.dball_pi(L_val)
    gam_b = DC.dball_gamma_euler(L_val)
    c_arch = DC.dball_neg(
        DC.dball_add(
            DC.dball_add(DC.dball_ln(DC.dball_mul(DC.dball_from_int(L_val, 8), pi_b)), DC.dball_mul(pi_b, half)),
            gam_b,
        )
    )
    cosh_d2_m1 = DC.dball_sub(DC.dball_cosh(DC.dball_mul(D, half)), one)

    w_row: List[DC.DBall] = []
    for k in range(N):
        k_b = DC.dball_from_int(L_val, k)
        pole = DC.dball_mul(sixteen, DC.dball_mul(DC.dball_cosh(DC.dball_mul(k_b, DC.dball_mul(D, half))), cosh_d2_m1))

        p_sum = DC.dball_from_int(L_val, 0)
        kd = DC.dball_mul(k_b, D)
        for lq, wt in prime_powers:
            if k == 0:
                if DC.dball_lt_cert(lq, D):
                    gv = DC.dball_sub(D, lq)
                    p_sum = DC.dball_add(p_sum, DC.dball_mul(two, DC.dball_mul(wt, gv)))
            else:
                diff = DC.dball_sub(lq, kd)
                dist = DC.dball_neg(diff) if diff.sign == 1 else diff
                if DC.dball_lt_cert(dist, D):
                    gv = DC.dball_mul(DC.dball_sub(D, dist), half)
                    p_sum = DC.dball_add(p_sum, DC.dball_mul(two, DC.dball_mul(wt, gv)))

        if k == 0:
            w0 = DC.dball_exp(DC.dball_neg(DC.dball_mul(D, half)))
            tail = DC.dball_mul(
                D,
                DC.dball_add(
                    DC.dball_ln(DC.dball_div(DC.dball_add(one, w0), DC.dball_sub(one, w0))),
                    DC.dball_mul(two, DC.dball_atan(w0)),
                ),
            )
            i_arch = _integrate_taylor2_enclosure(
                L_val, DC.dball_from_int(L_val, 0), D, quad_steps, lambda v: _eval_f0_jet(L_val, v)
            )
            arch = DC.dball_add(DC.dball_add(DC.dball_mul(c_arch, D), tail), i_arch)
        else:
            km1_d = DC.dball_mul(DC.dball_from_int(L_val, k - 1), D)
            kp1_d = DC.dball_mul(DC.dball_from_int(L_val, k + 1), D)
            if k == 1:
                neg_half_j = _j_const(L_val, DC.dball_from_dyadic(L_val, -1, -1))
                i_left = _integrate_taylor2_enclosure(
                    L_val,
                    DC.dball_from_int(L_val, 0),
                    D,
                    quad_steps,
                    lambda v, nhj=neg_half_j: _j_mul(nhj, _eval_f0_jet(L_val, v)),
                )
            else:
                half_j = _j_const(L_val, half)
                i_left = _integrate_taylor2_enclosure(
                    L_val,
                    km1_d,
                    kd,
                    quad_steps,
                    lambda v, lo=km1_d, hj=half_j: _j_neg(
                        _j_mul(
                            _eval_arch_kernel_jet_away_zero(L_val, v),
                            _j_mul(_j_sub(_j_var(L_val, v), _j_const(L_val, lo)), hj),
                        )
                    ),
                )
            half_j = _j_const(L_val, half)
            i_right = _integrate_taylor2_enclosure(
                L_val,
                kd,
                kp1_d,
                quad_steps,
                lambda v, hi=kp1_d, hj=half_j: _j_neg(
                    _j_mul(
                        _eval_arch_kernel_jet_away_zero(L_val, v),
                        _j_mul(_j_sub(_j_const(L_val, hi), _j_var(L_val, v)), hj),
                    )
                ),
            )
            arch = DC.dball_add(i_left, i_right)

        w_row.append(DC.dball_add(DC.dball_sub(pole, p_sum), arch))
    return w_row


def _dball_center_to_scaled_int(b: DC.DBall, scale_pow2: int) -> Tuple[int, int]:
    """Convert `DBall` to `(round_int(c * 2^scale_pow2), ceil_int(r * 2^scale_pow2) + 1)`."""
    sh_c = b.e_m + scale_pow2
    if b.m == 0:
        c_int = 0
    elif sh_c >= 0:
        c_mag = b.m << sh_c
        c_int = -c_mag if b.sign else c_mag
    else:
        c_mag = b.m >> (-sh_c)
        c_int = -c_mag if b.sign else c_mag

    sh_r = b.e_r + scale_pow2
    if b.r_m == 0:
        r_int = 1
    elif sh_r >= 0:
        r_int = (b.r_m << sh_r) + 1
    else:
        r_int = (b.r_m >> (-sh_r)) + 2
    return (c_int, r_int)


def weil_row_to_exact_int_matrix(
    w_row: Sequence[DC.DBall],
    *,
    scale_pow2: int = 12,
    gershgorin_inward_shift: bool = False,
) -> Tuple[List[List[int]], int]:
    """Project `DBall` Toeplitz first row to exact scaled symmetric integer matrix `W_int` (`N x N`).

    When `gershgorin_inward_shift=True`, subtracts the exact tight Toeplitz Gershgorin row error
    bound `err_0 + 2 * sum_{k=1}^{N-1} err_k` from the diagonal (every row `i` satisfies
    `sum_{j=0}^{N-1} err_{|i-j|} <= err_0 + 2 * sum_{k=1}^{N-1} err_k`).
    """
    n = len(w_row)
    scaled_c: List[int] = []
    scaled_r: List[int] = []
    max_err = 0
    for b in w_row:
        ci, ri = _dball_center_to_scaled_int(b, scale_pow2)
        scaled_c.append(ci)
        scaled_r.append(ri)
        if ri > max_err:
            max_err = ri
    shift = (scaled_r[0] + 2 * sum(scaled_r[1:])) if (gershgorin_inward_shift and n > 0) else 0
    mat: List[List[int]] = []
    for i in range(n):
        row: List[int] = []
        for j in range(n):
            v = scaled_c[abs(i - j)]
            if i == j:
                v -= shift
            row.append(v)
        mat.append(row)
    return (mat, max_err)


def exact_rational_ldlt(mat: Sequence[Sequence[int]]) -> Tuple[bool, List[Tuple[int, int]], List[List[Tuple[int, int]]]]:
    """Exact rational `L D L^T` factorization of symmetric integer matrix `mat` (zero floats!)."""
    n = len(mat)

    def _radd(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
        num = a[0] * b[1] + b[0] * a[1]
        den = a[1] * b[1]
        g = DC._gcd(num, den)
        return (num // g, den // g)

    def _rsub(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
        return _radd(a, (-b[0], b[1]))

    def _rmul(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
        num = a[0] * b[0]
        den = a[1] * b[1]
        g = DC._gcd(num, den)
        return (num // g, den // g)

    def _rdiv(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
        assert b[0] != 0
        num = a[0] * b[1]
        den = a[1] * b[0]
        if den < 0:
            num, den = -num, -den
        g = DC._gcd(num, den)
        return (num // g, den // g)

    L_mat: List[List[Tuple[int, int]]] = [[(0, 1) for _ in range(n)] for _ in range(n)]
    D_piv: List[Tuple[int, int]] = [(0, 1) for _ in range(n)]
    all_pos = True
    for i in range(n):
        L_mat[i][i] = (1, 1)
        for j in range(i):
            s = (mat[i][j], 1)
            for k in range(j):
                s = _rsub(s, _rmul(_rmul(L_mat[i][k], L_mat[j][k]), D_piv[k]))
            if D_piv[j][0] == 0:
                return (False, D_piv, L_mat)
            L_mat[i][j] = _rdiv(s, D_piv[j])
        d_val = (mat[i][i], 1)
        for k in range(i):
            d_val = _rsub(d_val, _rmul(_rmul(L_mat[i][k], L_mat[i][k]), D_piv[k]))
        D_piv[i] = d_val
        if d_val[0] <= 0:
            all_pos = False
            break
    return (all_pos, D_piv, L_mat)


def build_integer_ldlt_sdd_certificate(
    mat: Sequence[Sequence[int]],
    *,
    q_scale: int = 256,
    diag_shift: int = 400,
) -> Tuple[int, List[int], List[List[int]], List[List[int]]]:
    """Construct compact integer PSD certificate `Q^2 * mat = L_int * diag(D_int) * L_int^T + R_sdd`.

    Uses Rump's shifted Cholesky trick: factor `mat - diag_shift * I = L D L^T` so that
    `R_sdd = Q^2 * diag_shift * I + O(Q * ||mat||)` is massively strictly diagonally dominant!
    """
    n = len(mat)
    shifted = [
        [mat[i][j] - (diag_shift if i == j else 0) for j in range(n)]
        for i in range(n)
    ]
    ok, d_piv, l_rat = exact_rational_ldlt(shifted)
    assert ok, f"Shifted matrix (diag_shift={diag_shift}) must be strictly positive definite"
    l_int: List[List[int]] = [[0] * n for _ in range(n)]
    for i in range(n):
        l_int[i][i] = q_scale
        for j in range(i):
            num, den = l_rat[i][j]
            scaled = num * q_scale
            if scaled >= 0:
                l_int[i][j] = (scaled + (den >> 1)) // den
            else:
                l_int[i][j] = -(((-scaled) + (den >> 1)) // den)
    d_int: List[int] = []
    for num, den in d_piv:
        dv = (num + (den >> 1)) // den
        assert dv > 0, f"Pivot too small: {num}/{den}"
        d_int.append(dv)
    q2 = q_scale * q_scale
    r_mat: List[List[int]] = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            rec = sum(d_int[k] * l_int[i][k] * l_int[j][k] for k in range(min(i, j) + 1))
            r_mat[i][j] = q2 * mat[i][j] - rec
    # Verify R_sdd is symmetric and strictly diagonally dominant!
    for i in range(n):
        off = 0
        for j in range(n):
            assert r_mat[i][j] == r_mat[j][i]
            if i != j:
                off += -r_mat[i][j] if r_mat[i][j] < 0 else r_mat[i][j]
        assert r_mat[i][i] >= off, f"R_sdd row {i} not diagonally dominant: diag={r_mat[i][i]} < off={off}"
    return (q_scale, d_int, l_int, r_mat)


def find_negative_witness_vector(mat: Sequence[Sequence[int]]) -> Tuple[List[int], int]:
    """Find an explicit small integer vector `c` with `c^T mat c < 0` on an indefinite matrix."""
    n = len(mat)

    def _qval(c: Sequence[int]) -> int:
        return sum(c[i] * mat[i][j] * c[j] for i in range(n) for j in range(n))

    for i in range(n):
        v = [0] * n
        v[i] = 1
        q = _qval(v)
        if q < 0:
            return (v, q)
    for i in range(n):
        for j in range(i + 1, n):
            for s in (1, -1):
                v = [0] * n
                v[i] = 1
                v[j] = s
                q = _qval(v)
                if q < 0:
                    return (v, q)
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                for s1 in (1, -1):
                    for s2 in (1, -1):
                        v = [0] * n
                        v[i] = 1
                        v[j] = s1
                        v[k] = s2
                        q = _qval(v)
                        if q < 0:
                            return (v, q)
    raise RuntimeError("Could not find small sparse negative witness vector")


# ---------------------------------------------------------------------------
# Frozen `WEILV301` Encoders & Sound 128-Bit `SilVM-0` LDLT+SDD Checkers
# ---------------------------------------------------------------------------

WEIL_BOUND_Q_MAX: int = 1 << 20   # Q in [1, 2^20] => Q^2 <= 2^40
WEIL_BOUND_W_MAX: int = 1 << 30   # |W_{ij}| <= 2^30 => |Q^2 W| <= 2^70
WEIL_BOUND_D_MAX: int = 1 << 30   # D[k] in [1, 2^30]
WEIL_BOUND_L_MAX: int = 1 << 24   # |L[i,k]| <= 2^24 => |L[i,k]*L[j,k]*D[k]| <= 2^78 (sum <= 2^84 << 2^126)
WEIL_MAX_N: int = 64
WEIL_LOOPED_MEM_WORDS: int = 16


def encode_weil_slice(
    mat: Sequence[Sequence[int]],
    scale_pow2: int,
    *,
    q_scale: int = 0,
    d_int: Sequence[int] = (),
    l_int: Sequence[Sequence[int]] = (),
    witness_c: Sequence[int] = (),
) -> Tuple[int, ...]:
    """Encode explicit full-matrix `WEILV301` `WordSlice` (`mode == 1` naive LDLT or `mode == 2` neg witness).

    Header (4 words): `[MAGIC_WEIL, N, scale_pow2, mode]`
      mode == 1 (explicit naive full-matrix LDLT+SDD): followed by `W[N*N], q_scale, D[N], L[N*N]`
      mode == 2 (negative witness cert):               followed by `W[N*N], c[N]`
    """
    n = len(mat)
    mode = 1 if d_int else 2
    words: List[int] = [MAGIC_WEIL, n, scale_pow2, mode]
    for i in range(n):
        for j in range(n):
            words.append(int(mat[i][j]) & DC.MASK64)
    if mode == 1:
        words.append(int(q_scale) & DC.MASK64)
        for dv in d_int:
            words.append(int(dv) & DC.MASK64)
        for i in range(n):
            for j in range(n):
                words.append(int(l_int[i][j]) & DC.MASK64)
    else:
        for v in witness_c:
            words.append(int(v) & DC.MASK64)
    return tuple(words)


def encode_weil_toeplitz_slice(
    w_first_row: Sequence[int],
    scale_pow2: int,
    q_scale: int,
    d_int: Sequence[int],
    l_int: Sequence[Sequence[int]],
) -> Tuple[int, ...]:
    """Encode genuinely compressed Toeplitz `WEILV301` `WordSlice` (`mode == 3`).

    Layout (`5 + 2*N + N*(N-1)/2` words total):
      `[MAGIC_WEIL, N, scale_pow2, mode=3, Q, w[0..N-1], D[0..N-1], L_strict_lower[N*(N-1)/2]]`
    where `W_{i,j} = w[|i - j|]`, `L[i, i] = Q`, `L[i, k] = 0` for `k > i`, and for `i > k`
    `L[i, k]` sits at `L_strict_lower[i*(i-1)//2 + k]`.
    """
    n = len(w_first_row)
    assert len(d_int) == n and len(l_int) == n
    words: List[int] = [MAGIC_WEIL, n, scale_pow2, 3, int(q_scale) & DC.MASK64]
    for wv in w_first_row:
        words.append(int(wv) & DC.MASK64)
    for dv in d_int:
        words.append(int(dv) & DC.MASK64)
    for i in range(1, n):
        assert l_int[i][i] == q_scale
        for k in range(i):
            words.append(int(l_int[i][k]) & DC.MASK64)
    return tuple(words)


def _emit_check_signed_bound(
    a: S.SilVMAssembler,
    r_val: str,
    bound: int,
    r_t1: str,
    r_t2: str,
    r_zero: str,
    reject_label: str,
) -> None:
    """Reject if signed two's-complement `r_val` does not satisfy `-bound <= r_val <= +bound`."""
    a.mov64(r_t1, bound, r_t2)
    a.add_carry(r_t1, r_t2, r_val, r_t1, r_zero)
    a.mov64(r_t2, (bound << 1) + 1, "r14")
    a.lt(r_t1, r_t1, r_t2)
    a.movi(r_t2, 1)
    a.bit_xor(r_t1, r_t1, r_t2)
    a.br_if(r_t1, reject_label)


def _emit_smul64_to_128(
    a: S.SilVMAssembler,
    r_a: str,
    r_b: str,
    r_lo: str,
    r_hi: str,
    r_t1: str,
    r_t2: str,
    r_t3: str,
    r_t4: str,
    r_zero: str,
) -> None:
    """Exact signed 64x64 -> signed 128-bit `(r_lo, r_hi)` using `mul_wide` + 128-bit negation."""
    a.movi(r_t1, 63)
    a.shr(r_t2, r_a, r_t1)              # sa
    a.sub_borrow(r_t3, r_t4, r_zero, r_a, r_zero)
    a.cmov(r_t3, r_t2, r_t3, r_a)       # ua = |a|
    a.shr(r_t4, r_b, r_t1)              # sb
    a.bit_xor(r_t2, r_t2, r_t4)         # neg = sa ^ sb
    a.sub_borrow(r_t1, r_lo, r_zero, r_b, r_zero)
    a.cmov(r_t1, r_t4, r_t1, r_b)       # ub = |b|
    a.mul_wide(r_lo, r_hi, r_t3, r_t1)  # unsigned |a| * |b|
    # Negate 128-bit (r_lo, r_hi) if neg != 0
    a.sub_borrow(r_t3, r_t4, r_zero, r_lo, r_zero)
    a.sub_borrow(r_t1, r_t4, r_zero, r_hi, r_t4)
    a.cmov(r_lo, r_t2, r_t3, r_lo)
    a.cmov(r_hi, r_t2, r_t1, r_hi)


def assemble_weil_toeplitz_looped_checker() -> Tuple[int, ...]:
    """Assemble ONE constant `O(1)`-code-size looped 128-bit signed `SilVM-0` Toeplitz-LDLT+SDD verifier!

    Works for ANY `N in [1..64]` (`WEILV301` `mode == 3`), reading ONLY the `N` Toeplitz diagonals
    `w[0..N-1]`, `D[0..N-1]`, and `N*(N-1)/2` strict lower-triangle entries of `L`.
    Soundness (closes RHMin-B1 & RHMin-B2(a)):
      - Enforces exact input length `5 + 2*N + N*(N-1)/2` and strict signed bounds:
        `1 <= Q <= 2^20`, `|w[d]| <= 2^30`, `1 <= D[k] <= 2^30`, `|L[i,k]| <= 2^24`.
      - Accumulates `rec = sum_{k=0}^{min(i,j)} (L[i,k]*L[j,k]) * D[k]` and
        `R[i,j] = Q^2 * W[i,j] - rec` in **EXACT SIGNED 128-BIT ARITHMETIC** (`|rec| <= 2^84 << 2^126`),
        making `mod 2^64` wraparound mathematically impossible!
      - Verifies exact 128-bit diagonal dominance `R[i,i] >= 0` and `R[i,i] >= sum_{j!=i} |R[i,j]|`!
    """
    a = S.SilVMAssembler()
    # Scratch mem[0..15]:
    M_N, M_Q, M_Q2, M_OFFD, M_OFFL = 0, 1, 2, 3, 4
    M_I, M_J, M_K = 5, 6, 7
    M_ALO, M_AHI = 8, 9
    M_DLO, M_DHI = 10, 11
    M_OLO, M_OHI = 12, 13
    M_LRI, M_LRJ = 14, 15

    a.movi("r15", 0)

    # 1. Validate magic, N in [1..64], mode == 3, Q in [1..2^20], exact len_in
    a.movi("r14", 0)
    a.load_in("r1", "r14")
    a.mov64("r2", MAGIC_WEIL, "r3")
    a.eq("r1", "r1", "r2")
    a.movi("r2", 1)
    a.bit_xor("r1", "r1", "r2")
    a.br_if("r1", "reject")

    a.movi("r14", 3)
    a.load_in("r1", "r14")
    a.movi("r2", 3)
    a.eq("r1", "r1", "r2")
    a.movi("r2", 1)
    a.bit_xor("r1", "r1", "r2")
    a.br_if("r1", "reject")

    a.movi("r14", 1)
    a.load_in("r1", "r14")  # r1 = N
    a.eq("r2", "r1", "r15")
    a.br_if("r2", "reject")
    a.movi("r2", WEIL_MAX_N + 1)
    a.lt("r3", "r1", "r2")
    a.movi("r2", 1)
    a.bit_xor("r3", "r3", "r2")
    a.br_if("r3", "reject")
    DC._emit_store_mem_const(a, M_N, "r1", "r14")

    # Compute off_d = 5 + N, off_l = 5 + 2*N, l_count = N*(N-1)/2, expected_len = off_l + l_count
    a.movi("r2", 5)
    a.add_carry("r3", "r4", "r1", "r2", "r15")  # off_d
    DC._emit_store_mem_const(a, M_OFFD, "r3", "r14")
    a.add_carry("r4", "r5", "r3", "r1", "r15")  # off_l
    DC._emit_store_mem_const(a, M_OFFL, "r4", "r14")
    a.movi("r2", 1)
    a.sub_borrow("r5", "r6", "r1", "r2", "r15")  # N - 1
    a.mul_wide("r5", "r6", "r1", "r5")
    a.shr("r5", "r5", "r2")                      # l_count = N*(N-1)//2
    a.add_carry("r6", "r7", "r4", "r5", "r15")   # expected_len
    a.len_in("r7")
    a.eq("r6", "r6", "r7")
    a.bit_xor("r6", "r6", "r2")
    a.br_if("r6", "reject")

    # Validate Q in [1..WEIL_BOUND_Q_MAX] and store Q, Q^2
    a.movi("r14", 4)
    a.load_in("r1", "r14")
    a.eq("r2", "r1", "r15")
    a.br_if("r2", "reject")
    a.movi("r2", WEIL_BOUND_Q_MAX + 1)
    a.lt("r3", "r1", "r2")
    a.movi("r2", 1)
    a.bit_xor("r3", "r3", "r2")
    a.br_if("r3", "reject")
    DC._emit_store_mem_const(a, M_Q, "r1", "r14")
    a.mul_wide("r2", "r3", "r1", "r1")
    DC._emit_store_mem_const(a, M_Q2, "r2", "r14")

    # Validate w[0..N-1] in [-2^30..+2^30]
    a.movi("r8", 0)
    a.label("chk_w_loop")
    DC._emit_load_mem_const(a, "r9", M_N, "r14")
    a.eq("r10", "r8", "r9")
    a.br_if("r10", "chk_d_start")
    a.movi("r10", 5)
    a.add_carry("r14", "r11", "r10", "r8", "r15")
    a.load_in("r1", "r14")
    _emit_check_signed_bound(a, "r1", WEIL_BOUND_W_MAX, "r2", "r3", "r15", "reject")
    a.movi("r10", 1)
    a.add_carry("r8", "r11", "r8", "r10", "r15")
    a.br_if("r10", "chk_w_loop")

    # Validate D[0..N-1] in [1..2^30]
    a.label("chk_d_start")
    a.movi("r8", 0)
    a.label("chk_d_loop")
    DC._emit_load_mem_const(a, "r9", M_N, "r14")
    a.eq("r10", "r8", "r9")
    a.br_if("r10", "chk_l_start")
    DC._emit_load_mem_const(a, "r10", M_OFFD, "r14")
    a.add_carry("r14", "r11", "r10", "r8", "r15")
    a.load_in("r1", "r14")
    a.eq("r2", "r1", "r15")
    a.br_if("r2", "reject")
    a.mov64("r2", WEIL_BOUND_D_MAX + 1, "r3")
    a.lt("r3", "r1", "r2")
    a.movi("r2", 1)
    a.bit_xor("r3", "r3", "r2")
    a.br_if("r3", "reject")
    a.movi("r10", 1)
    a.add_carry("r8", "r11", "r8", "r10", "r15")
    a.br_if("r10", "chk_d_loop")

    # Validate L_strict_lower[0..l_count-1] in [-2^24..+2^24]
    a.label("chk_l_start")
    DC._emit_load_mem_const(a, "r8", M_OFFL, "r14")
    a.len_in("r9")
    a.label("chk_l_loop")
    a.eq("r10", "r8", "r9")
    a.br_if("r10", "outer_i_start")
    a.load_in("r1", "r8")
    _emit_check_signed_bound(a, "r1", WEIL_BOUND_L_MAX, "r2", "r3", "r15", "reject")
    a.movi("r10", 1)
    a.add_carry("r8", "r11", "r8", "r10", "r15")
    a.br_if("r10", "chk_l_loop")

    # 2. Triple loop: for i = 0..N-1:
    a.label("outer_i_start")
    DC._emit_store_mem_const(a, M_I, "r15", "r14")
    DC._emit_load_mem_const(a, "r1", M_OFFL, "r14")
    DC._emit_store_mem_const(a, M_LRI, "r1", "r14")

    a.label("loop_i")
    DC._emit_load_mem_const(a, "r1", M_I, "r14")
    DC._emit_load_mem_const(a, "r2", M_N, "r14")
    a.eq("r3", "r1", "r2")
    a.br_if("r3", "accept")

    # Reset row accumulators: diag=(0,0), off=(0,0), j=0, lrj=off_l
    DC._emit_store_mem_const(a, M_DLO, "r15", "r14")
    DC._emit_store_mem_const(a, M_DHI, "r15", "r14")
    DC._emit_store_mem_const(a, M_OLO, "r15", "r14")
    DC._emit_store_mem_const(a, M_OHI, "r15", "r14")
    DC._emit_store_mem_const(a, M_J, "r15", "r14")
    DC._emit_load_mem_const(a, "r1", M_OFFL, "r14")
    DC._emit_store_mem_const(a, M_LRJ, "r1", "r14")

    a.label("loop_j")
    DC._emit_load_mem_const(a, "r1", M_J, "r14")
    DC._emit_load_mem_const(a, "r2", M_N, "r14")
    a.eq("r3", "r1", "r2")
    a.br_if("r3", "end_row_i")

    # Inner loop k = 0 .. min(i, j): acc128 = sum_k (L[i,k] * L[j,k]) * D[k]
    DC._emit_store_mem_const(a, M_ALO, "r15", "r14")
    DC._emit_store_mem_const(a, M_AHI, "r15", "r14")
    DC._emit_store_mem_const(a, M_K, "r15", "r14")

    a.label("loop_k")
    DC._emit_load_mem_const(a, "r1", M_I, "r14")  # i
    DC._emit_load_mem_const(a, "r2", M_J, "r14")  # j
    DC._emit_load_mem_const(a, "r3", M_K, "r14")  # k
    a.lt("r4", "r1", "r2")
    a.cmov("r5", "r4", "r1", "r2")                # r5 = min(i, j)
    a.lt("r4", "r5", "r3")                        # 1 if k > min(i, j) -> break!
    a.br_if("r4", "end_loop_k")

    # Load L[i, k] -> r6 (Q if k == i else inp[lri + k])
    DC._emit_load_mem_const(a, "r7", M_Q, "r14")
    DC._emit_load_mem_const(a, "r8", M_LRI, "r14")
    a.add_carry("r8", "r9", "r8", "r3", "r15")
    a.eq("r9", "r3", "r1")
    a.cmov("r8", "r9", "r15", "r8")
    a.load_in("r6", "r8")
    a.cmov("r6", "r9", "r7", "r6")

    # Load L[j, k] -> r8 (Q if k == j else inp[lrj + k])
    DC._emit_load_mem_const(a, "r9", M_LRJ, "r14")
    a.add_carry("r9", "r10", "r9", "r3", "r15")
    a.eq("r10", "r3", "r2")
    a.cmov("r9", "r10", "r15", "r9")
    a.load_in("r8", "r9")
    a.cmov("r8", "r10", "r7", "r8")

    # Exact signed 64-bit product p_ll = L[i,k] * L[j,k] (|p_ll| <= 2^48, exact in i64!)
    _emit_smul64_to_128(a, "r6", "r8", "r1", "r2", "r4", "r5", "r9", "r10", "r15")
    # Load D[k] -> r7 (in [1..2^30]); exact signed 128-bit term = p_ll * D[k] -> (r6, r8)
    DC._emit_load_mem_const(a, "r4", M_OFFD, "r14")
    a.add_carry("r14", "r5", "r4", "r3", "r15")
    a.load_in("r7", "r14")
    _emit_smul64_to_128(a, "r1", "r7", "r6", "r8", "r4", "r5", "r9", "r10", "r15")

    # acc128 += (r6, r8)
    DC._emit_load_mem_const(a, "r1", M_ALO, "r14")
    DC._emit_load_mem_const(a, "r2", M_AHI, "r14")
    a.add_carry("r1", "r4", "r1", "r6", "r15")
    a.add_carry("r2", "r5", "r2", "r8", "r4")
    DC._emit_store_mem_const(a, M_ALO, "r1", "r14")
    DC._emit_store_mem_const(a, M_AHI, "r2", "r14")

    # k += 1
    a.movi("r4", 1)
    a.add_carry("r3", "r5", "r3", "r4", "r15")
    DC._emit_store_mem_const(a, M_K, "r3", "r14")
    a.br_if("r4", "loop_k")

    # End k loop: compute R[i,j] = Q^2 * w[|i - j|] - acc128 in exact signed 128-bit!
    a.label("end_loop_k")
    DC._emit_load_mem_const(a, "r1", M_I, "r14")
    DC._emit_load_mem_const(a, "r2", M_J, "r14")
    a.lt("r3", "r1", "r2")  # 1 if i < j
    a.sub_borrow("r4", "r5", "r1", "r2", "r15")  # i - j
    a.sub_borrow("r6", "r5", "r2", "r1", "r15")  # j - i
    a.cmov("r4", "r3", "r6", "r4")               # |i - j|
    a.movi("r5", 5)
    a.add_carry("r14", "r6", "r5", "r4", "r15")
    a.load_in("r6", "r14")                       # w[|i - j|]
    DC._emit_load_mem_const(a, "r7", M_Q2, "r14")
    _emit_smul64_to_128(a, "r7", "r6", "r8", "r9", "r4", "r5", "r10", "r11", "r15")  # Q^2 * w -> (r8, r9)

    DC._emit_load_mem_const(a, "r10", M_ALO, "r14")
    DC._emit_load_mem_const(a, "r11", M_AHI, "r14")
    a.sub_borrow("r6", "r4", "r8", "r10", "r15")  # r_lo
    a.sub_borrow("r7", "r5", "r9", "r11", "r4")   # r_hi

    # If i == j: store (r6, r7) -> (M_DLO, M_DHI), else add |R| to (M_OLO, M_OHI)
    a.eq("r3", "r1", "r2")
    a.br_if("r3", "store_diag_ij")

    # 128-bit abs(r6, r7)
    a.movi("r4", 63)
    a.shr("r5", "r7", "r4")  # rsgn
    a.sub_borrow("r8", "r9", "r15", "r6", "r15")
    a.sub_borrow("r10", "r9", "r15", "r7", "r9")
    a.cmov("r6", "r5", "r8", "r6")
    a.cmov("r7", "r5", "r10", "r7")
    DC._emit_load_mem_const(a, "r8", M_OLO, "r14")
    DC._emit_load_mem_const(a, "r9", M_OHI, "r14")
    a.add_carry("r8", "r4", "r8", "r6", "r15")
    a.add_carry("r9", "r5", "r9", "r7", "r4")
    a.br_if("r5", "reject")  # unsigned 128-bit overflow guard
    DC._emit_store_mem_const(a, M_OLO, "r8", "r14")
    DC._emit_store_mem_const(a, M_OHI, "r9", "r14")
    a.movi("r3", 1)
    a.br_if("r3", "next_j")

    a.label("store_diag_ij")
    DC._emit_store_mem_const(a, M_DLO, "r6", "r14")
    DC._emit_store_mem_const(a, M_DHI, "r7", "r14")

    a.label("next_j")
    # lrj += j, j += 1
    DC._emit_load_mem_const(a, "r2", M_J, "r14")
    DC._emit_load_mem_const(a, "r3", M_LRJ, "r14")
    a.add_carry("r3", "r4", "r3", "r2", "r15")
    DC._emit_store_mem_const(a, M_LRJ, "r3", "r14")
    a.movi("r4", 1)
    a.add_carry("r2", "r5", "r2", "r4", "r15")
    DC._emit_store_mem_const(a, M_J, "r2", "r14")
    a.br_if("r4", "loop_j")

    # End row i: verify exact 128-bit diag >= 0 AND diag >= off!
    a.label("end_row_i")
    DC._emit_load_mem_const(a, "r1", M_DLO, "r14")
    DC._emit_load_mem_const(a, "r2", M_DHI, "r14")
    a.movi("r3", 63)
    a.shr("r4", "r2", "r3")
    a.br_if("r4", "reject")  # diag < 0 -> REJECT!

    DC._emit_load_mem_const(a, "r5", M_OLO, "r14")
    DC._emit_load_mem_const(a, "r6", M_OHI, "r14")
    a.lt("r4", "r2", "r6")   # diag_hi < off_hi -> REJECT!
    a.br_if("r4", "reject")
    a.lt("r4", "r6", "r2")   # off_hi < diag_hi -> row OK!
    a.br_if("r4", "row_ok")
    a.lt("r4", "r1", "r5")   # diag_hi == off_hi and diag_lo < off_lo -> REJECT!
    a.br_if("r4", "reject")

    a.label("row_ok")
    # lri += i, i += 1
    DC._emit_load_mem_const(a, "r1", M_I, "r14")
    DC._emit_load_mem_const(a, "r2", M_LRI, "r14")
    a.add_carry("r2", "r3", "r2", "r1", "r15")
    DC._emit_store_mem_const(a, M_LRI, "r2", "r14")
    a.movi("r3", 1)
    a.add_carry("r1", "r4", "r1", "r3", "r15")
    DC._emit_store_mem_const(a, M_I, "r1", "r14")
    a.br_if("r3", "loop_i")

    a.label("accept")
    a.movi("r0", 1)
    a.halt()

    a.label("reject")
    a.movi("r0", 0)
    a.halt()
    return a.assemble()


def assemble_weil_psd_checker_naive(n: int) -> Tuple[int, ...]:
    """Assemble explicit unrolled full-matrix `O(N^3)` 128-bit signed `SilVM-0` LDLT+SDD checker (`mode == 1`).

    Used as the REAL naive baseline for the `DeltaMDL` benchmark AND hardened with exact 128-bit
    signed arithmetic + strict magnitude bounds (closes RHMin-B2(a) on `mode == 1` too!).
    """
    off_w = 4
    off_q = off_w + n * n
    off_d = off_q + 1
    off_l = off_d + n
    a = S.SilVMAssembler()
    a.movi("r15", 0)

    # Check header: MAGIC_WEIL, N == n, mode == 1
    a.movi("r14", 0)
    a.load_in("r1", "r14")
    a.mov64("r2", MAGIC_WEIL, "r3")
    a.eq("r1", "r1", "r2")
    a.movi("r2", 1)
    a.bit_xor("r1", "r1", "r2")
    a.br_if("r1", "reject")

    a.movi("r14", 1)
    a.load_in("r1", "r14")
    a.movi("r2", n)
    a.eq("r1", "r1", "r2")
    a.movi("r2", 1)
    a.bit_xor("r1", "r1", "r2")
    a.br_if("r1", "reject")

    a.movi("r14", 3)
    a.load_in("r1", "r14")
    a.movi("r2", 1)
    a.eq("r1", "r1", "r2")
    a.bit_xor("r1", "r1", "r2")
    a.br_if("r1", "reject")

    # Validate Q in [1..WEIL_BOUND_Q_MAX], compute Q^2 -> r12
    a.movi("r14", off_q)
    a.load_in("r11", "r14")
    a.eq("r2", "r11", "r15")
    a.br_if("r2", "reject")
    a.movi("r2", WEIL_BOUND_Q_MAX + 1)
    a.lt("r3", "r11", "r2")
    a.movi("r2", 1)
    a.bit_xor("r3", "r3", "r2")
    a.br_if("r3", "reject")
    a.mul_wide("r12", "r13", "r11", "r11")

    # Validate D[k] in [1..WEIL_BOUND_D_MAX]
    a.mov64("r10", WEIL_BOUND_D_MAX + 1, "r13")
    for k in range(n):
        a.movi("r14", off_d + k)
        a.load_in("r1", "r14")
        a.eq("r3", "r1", "r15")
        a.br_if("r3", "reject")
        a.lt("r3", "r1", "r10")
        a.movi("r2", 1)
        a.bit_xor("r3", "r3", "r2")
        a.br_if("r3", "reject")

    # Validate W symmetry & signed bounds |W[i,j]| <= WEIL_BOUND_W_MAX, |L[i,j]| <= WEIL_BOUND_L_MAX
    for i in range(n):
        for j in range(n):
            a.movi("r14", off_w + i * n + j)
            a.load_in("r1", "r14")
            _emit_check_signed_bound(a, "r1", WEIL_BOUND_W_MAX, "r2", "r3", "r15", "reject")
            if j > i:
                a.movi("r14", off_w + j * n + i)
                a.load_in("r2", "r14")
                a.eq("r3", "r1", "r2")
                a.movi("r4", 1)
                a.bit_xor("r3", "r3", "r4")
                a.br_if("r3", "reject")
            a.movi("r14", off_l + i * n + j)
            a.load_in("r1", "r14")
            _emit_check_signed_bound(a, "r1", WEIL_BOUND_L_MAX, "r2", "r3", "r15", "reject")

    # Unrolled exact 128-bit signed LDLT+SDD check (uses mem[0..5] for row diag/off/acc)
    for i in range(n):
        DC._emit_store_mem_const(a, 0, "r15", "r14")  # dlo
        DC._emit_store_mem_const(a, 1, "r15", "r14")  # dhi
        DC._emit_store_mem_const(a, 2, "r15", "r14")  # olo
        DC._emit_store_mem_const(a, 3, "r15", "r14")  # ohi
        for j in range(n):
            a.movi("r8", 0)   # alo
            a.movi("r9", 0)   # ahi
            for k in range(min(i, j) + 1):
                a.movi("r14", off_l + i * n + k)
                a.load_in("r1", "r14")
                a.movi("r14", off_l + j * n + k)
                a.load_in("r2", "r14")
                _emit_smul64_to_128(a, "r1", "r2", "r3", "r4", "r5", "r6", "r7", "r10", "r15")
                a.movi("r14", off_d + k)
                a.load_in("r1", "r14")
                _emit_smul64_to_128(a, "r3", "r1", "r2", "r4", "r5", "r6", "r7", "r10", "r15")
                a.add_carry("r8", "r5", "r8", "r2", "r15")
                a.add_carry("r9", "r6", "r9", "r4", "r5")
            a.movi("r14", off_w + i * n + j)
            a.load_in("r1", "r14")
            _emit_smul64_to_128(a, "r12", "r1", "r2", "r3", "r4", "r5", "r6", "r7", "r15")
            a.sub_borrow("r2", "r4", "r2", "r8", "r15")
            a.sub_borrow("r3", "r5", "r3", "r9", "r4")
            if i == j:
                DC._emit_store_mem_const(a, 0, "r2", "r14")
                DC._emit_store_mem_const(a, 1, "r3", "r14")
            else:
                a.movi("r4", 63)
                a.shr("r5", "r3", "r4")
                a.sub_borrow("r6", "r7", "r15", "r2", "r15")
                a.sub_borrow("r8", "r7", "r15", "r3", "r7")
                a.cmov("r2", "r5", "r6", "r2")
                a.cmov("r3", "r5", "r8", "r3")
                DC._emit_load_mem_const(a, "r6", 2, "r14")
                DC._emit_load_mem_const(a, "r7", 3, "r14")
                a.add_carry("r6", "r4", "r6", "r2", "r15")
                a.add_carry("r7", "r5", "r7", "r3", "r4")
                a.br_if("r5", "reject")
                DC._emit_store_mem_const(a, 2, "r6", "r14")
                DC._emit_store_mem_const(a, 3, "r7", "r14")
        DC._emit_load_mem_const(a, "r1", 0, "r14")
        DC._emit_load_mem_const(a, "r2", 1, "r14")
        a.movi("r3", 63)
        a.shr("r4", "r2", "r3")
        a.br_if("r4", "reject")
        DC._emit_load_mem_const(a, "r5", 2, "r14")
        DC._emit_load_mem_const(a, "r6", 3, "r14")
        a.lt("r4", "r2", "r6")
        a.br_if("r4", "reject")
        a.lt("r4", "r6", "r2")
        a.br_if("r4", f"row_ok_{i}")
        a.lt("r4", "r1", "r5")
        a.br_if("r4", "reject")
        a.label(f"row_ok_{i}")

    a.movi("r0", 1)
    a.halt()
    a.label("reject")
    a.movi("r0", 0)
    a.halt()
    return a.assemble()


assemble_weil_psd_checker = assemble_weil_psd_checker_naive


# ---------------------------------------------------------------------------
# Module-A `Spec_Weil_PSD` (`axiom_mask = 0x0000`, `caps = 0`) + `ANTI-VAC-RH-1`
# ---------------------------------------------------------------------------

def _int_to_small_intz(pr: L.ModAPrelude, v: int) -> Expr:
    def _nat_small(m: int) -> Expr:
        if m < 16:
            return B.nat_lit(m)
        q, r = divmod(m, 16)
        base = pr.mul(B.nat_lit(16), _nat_small(q))
        return pr.add(base, B.nat_lit(r)) if r > 0 else base

    if v >= 0:
        return pr.zpos(_nat_small(v))
    return pr.zneg_nat(_nat_small(-v))


def _build_weil_silvm_slab(
    prog_w: Sequence[int],
    inp_w: Sequence[int],
    mem_words_len: int,
    gas: int,
    thm_name: str,
) -> Any:
    """Build a Ring-2 Module-A `.slab` for a `SilVM-0` Weil PSD verifier (`axiom_mask=0`, `caps=0`)."""
    sb = B.SlabBuilder()
    _pr = L.ModAPrelude(sb, include_intz=False)
    prog_e = B.word_slice_lit(prog_w)
    inp_e = B.word_slice_lit(inp_w)
    st0_e = B.mk_ground_vm_state(mem_words=(0,) * mem_words_len)
    spec_def = sb.add_import_def(
        B.arrow(B.word_slice(), B.arrow(B.w64(), B.sort_f(0))),
        B.lam(
            "inp",
            B.word_slice(),
            lambda inp: B.lam(
                "g",
                B.w64(),
                lambda g: (
                    lambda sf: L.and_f(
                        B.idf(B.w64(), B.vm_status(sf), B.w64_lit(1)),
                        B.idf(B.w64(), B.vm_reg(0, sf), B.w64_lit(1)),
                    )
                )(B.silvm_exec(prog_e, inp, st0_e, g)),
            ),
        ),
    )
    sf_pos = B.silvm_exec(prog_e, inp_e, st0_e, B.w64_lit(gas))
    sb.add_thm(
        B.app(B.const(spec_def), inp_e, B.w64_lit(gas)),
        L.pair_f(
            B.idf(B.w64(), B.vm_status(sf_pos), B.w64_lit(1)),
            B.idf(B.w64(), B.vm_reg(0, sf_pos), B.w64_lit(1)),
            B.refl_f(B.w64(), B.w64_lit(1)),
            B.refl_f(B.w64(), B.w64_lit(1)),
        ),
        name=thm_name,
    )
    return sb.build()


def _certify_true_prime_weil_width(N: int, T_int: int = 2) -> Dict[str, Any]:
    """Compute certified `DBall<4>` Gershgorin-shifted true-prime `W_{Z,N}` & integer LDLT+SDD witness."""
    pps_z = true_prime_powers_up_to(4, T_int)
    w_row_z = compute_weil_toeplitz_dball(N, T_int, pps_z, L_val=4, quad_steps=16)
    scale_pow2 = 20 if N >= 16 else 16
    mat_z, err_z = weil_row_to_exact_int_matrix(w_row_z, scale_pow2=scale_pow2, gershgorin_inward_shift=True)
    ok_z, piv_z, _ = exact_rational_ldlt(mat_z)
    assert ok_z, f"True Z primes W_{N} must be strictly PSD! err_z={err_z}"

    q_candidates = (1024, 4096, 16384, 65536) if N < 32 else (65536, 131072)
    ds_candidates = (100, 50, 25, 20, 10)
    cert: Optional[Tuple[int, List[int], List[List[int]], List[List[int]]]] = None
    for q_try in q_candidates:
        for ds_try in ds_candidates:
            try:
                cert = build_integer_ldlt_sdd_certificate(mat_z, q_scale=q_try, diag_shift=ds_try)
                break
            except AssertionError:
                pass
        if cert is not None:
            break
    assert cert is not None, f"Failed to build integer LDLT+SDD certificate at N={N}"
    q_sc, d_int, l_int, _ = cert
    w_first_row = [mat_z[0][j] for j in range(N)]
    return {
        "N": N,
        "T": T_int,
        "scale_pow2": scale_pow2,
        "err_z": err_z,
        "w_row_z": w_row_z,
        "w_first_row": w_first_row,
        "mat_z": mat_z,
        "piv_z": piv_z,
        "q_sc": q_sc,
        "d_int": d_int,
        "l_int": l_int,
    }


def build_weil_slabs(out_dir: Path) -> Dict[str, Any]:
    """Build Positive `W_Z_8` compressed looped Toeplitz-LDLT slab AND `ANTI-VAC-RH-1` (`Spec_Weil_PSD -> Empty`)."""
    out_dir.mkdir(parents=True, exist_ok=True)
    N = 8
    T_int = 2

    # 1. True integer primes `W_Z_8` with genuine O(1)-code looped 128-bit Toeplitz-LDLT verifier (`mode == 3`)
    c8 = _certify_true_prime_weil_width(N, T_int)
    slice_z = encode_weil_toeplitz_slice(c8["w_first_row"], c8["scale_pow2"], c8["q_sc"], c8["d_int"], c8["l_int"])
    prog_z = assemble_weil_toeplitz_looped_checker()

    st0 = S.make_initial_state(mem_words=(0,) * WEIL_LOOPED_MEM_WORDS)
    st_f, vm_steps_pos = S.silvm_exec(prog_z, slice_z, st0, 200_000)
    assert st_f.status == S.STATUS_HALT_OK and st_f.regs[0] == 1, f"Looped Weil SilVM checker failed: {st_f}"

    b_pos = _build_weil_silvm_slab(prog_z, slice_z, WEIL_LOOPED_MEM_WORDS, 200_000, "pos_weil_psd_z8")
    pos_sp = out_dir.joinpath("pos_weil_psd_z8.slab")
    pos_sp.write_bytes(b_pos.slab_bytes)
    pos_rp = out_dir.joinpath("pos_weil_psd_z8_raw.json")
    pos_rp.write_text(
        json.dumps(
            {
                "magic": MAGIC_WEIL,
                "mode": 3,
                "n": N,
                "T": T_int,
                "scale_pow2": c8["scale_pow2"],
                "gershgorin_max_err": c8["err_z"],
                "q_scale": c8["q_sc"],
                "w_first_row": c8["w_first_row"],
                "d_int": c8["d_int"],
                "l_int": c8["l_int"],
                "w_row_dball": [list(DC.pack_dball(b)) for b in c8["w_row_z"]],
                "matrix_int": c8["mat_z"],
                "slice_words": list(slice_z),
                "prog_words_len": len(prog_z),
                "zone_a_len": b_pos.zone_a_len,
            },
            indent=2,
        ) + "\n",
        encoding="utf-8",
    )

    # 2. `ANTI-VAC-RH-1`: Adversarial Beurling off-line-zero matrix `W_beurling_8`
    # Formalized directly over Module-A `IntZ` (`Spec_Weil_PSD := forall c : Nat -> IntZ, c^T W c >= 0`)!
    pps_b = beurling_offline_prime_powers(4, T_int)
    w_row_b = compute_weil_toeplitz_dball(N, T_int, pps_b, L_val=4, quad_steps=16)
    mat_b_small, _ = weil_row_to_exact_int_matrix(w_row_b, scale_pow2=4, gershgorin_inward_shift=False)
    c_bad, q_bad = find_negative_witness_vector(mat_b_small)
    assert q_bad < 0, f"Beurling matrix must be indefinite, got q_bad={q_bad}"
    mat_b_hi, _ = weil_row_to_exact_int_matrix(w_row_b, scale_pow2=12, gershgorin_inward_shift=False)
    q_bad_hi = sum(c_bad[i] * mat_b_hi[i][j] * c_bad[j] for i in range(N) for j in range(N))
    assert q_bad_hi < 0

    sb_neg = B.SlabBuilder()
    pr_neg = L.ModAPrelude(sb_neg, include_intz=True)
    iz = pr_neg.intz()
    slice_b = encode_weil_slice(mat_b_small, 4, witness_c=c_bad)
    ws_b = B.word_slice_lit(slice_b)

    row_defs: List[ImportHandle] = []
    for i in range(N):
        f_tail: Expr = L.lam_const(B.nat(), B.const(pr_neg.z_zero))
        for idx in range(N - 1, -1, -1):
            ve = _int_to_small_intz(pr_neg, mat_b_small[i][idx])
            nxt = f_tail
            f_tail = B.lam(
                "j",
                B.nat(),
                lambda j, val_e=ve, nxt_f=nxt: B.nat_rec(
                    L.lam_const(B.nat(), iz),
                    val_e,
                    B.lam("k", B.nat(), lambda k: L.lam_const(iz, B.app(nxt_f, k))),
                    j,
                ),
            )
        row_defs.append(sb_neg.add_import_def(B.arrow(B.nat(), iz), f_tail))

    w_tail: Expr = L.lam_const(B.nat(), L.lam_const(B.nat(), B.const(pr_neg.z_zero)))
    for i in range(N - 1, -1, -1):
        rdef = row_defs[i]
        nxt = w_tail
        w_tail = B.lam(
            "i",
            B.nat(),
            lambda iv, rd=rdef, nxt_f=nxt: B.nat_rec(
                L.lam_const(B.nat(), B.arrow(B.nat(), iz)),
                B.const(rd),
                B.lam("k", B.nat(), lambda k: L.lam_const(B.arrow(B.nat(), iz), B.app(nxt_f, k))),
                iv,
            ),
        )
    w_entry = sb_neg.add_import_def(B.arrow(B.nat(), B.arrow(B.nat(), iz)), w_tail)
    sum_z = sb_neg.add_import_def(
        B.arrow(B.arrow(B.nat(), iz), B.arrow(B.nat(), iz)),
        B.lam(
            "f",
            B.arrow(B.nat(), iz),
            lambda f: B.lam(
                "m",
                B.nat(),
                lambda m: B.nat_rec(
                    L.lam_const(B.nat(), iz),
                    B.const(pr_neg.z_zero),
                    B.lam("k", B.nat(), lambda k: B.lam("acc", iz, lambda acc: pr_neg.zadd(acc, B.app(f, k)))),
                    m,
                ),
            ),
        ),
    )
    quad_form = sb_neg.add_import_def(
        B.arrow(B.arrow(B.nat(), iz), iz),
        B.lam(
            "c",
            B.arrow(B.nat(), iz),
            lambda c: B.app(
                B.const(sum_z),
                B.lam(
                    "i",
                    B.nat(),
                    lambda i: B.app(
                        B.const(sum_z),
                        B.lam(
                            "j",
                            B.nat(),
                            lambda j: pr_neg.zmul(pr_neg.zmul(B.app(c, i), B.app(B.const(w_entry), i, j)), B.app(c, j)),
                        ),
                        B.nat_lit(N),
                    ),
                ),
                B.nat_lit(N),
            ),
        ),
    )
    spec_weil = sb_neg.add_import_def(
        B.sort_f(0),
        L.and_f(
            B.idf(B.w64(), B.slice_get(ws_b, B.w64_lit(0)), B.w64_lit(MAGIC_WEIL)),
            B.pi("c", B.arrow(B.nat(), iz), lambda c: pr_neg.znonneg(B.app(B.const(quad_form), c))),
        ),
    )

    c_tail: Expr = L.lam_const(B.nat(), B.const(pr_neg.z_zero))
    for idx in range(N - 1, -1, -1):
        ve = _int_to_small_intz(pr_neg, c_bad[idx])
        nxt = c_tail
        c_tail = B.lam(
            "i",
            B.nat(),
            lambda iv, val_e=ve, nxt_f=nxt: B.nat_rec(
                L.lam_const(B.nat(), iz),
                val_e,
                B.lam("k", B.nat(), lambda k: L.lam_const(iz, B.app(nxt_f, k))),
                iv,
            ),
        )
    c_bad_def = sb_neg.add_import_def(B.arrow(B.nat(), iz), c_tail)

    pos_tot = 0
    neg_tot = 0
    for i in range(N):
        ci_p = c_bad[i] if c_bad[i] >= 0 else 0
        ci_n = -c_bad[i] if c_bad[i] < 0 else 0
        for j in range(N):
            cj_p = c_bad[j] if c_bad[j] >= 0 else 0
            cj_n = -c_bad[j] if c_bad[j] < 0 else 0
            wij_p = mat_b_small[i][j] if mat_b_small[i][j] >= 0 else 0
            wij_n = -mat_b_small[i][j] if mat_b_small[i][j] < 0 else 0
            t_p = ci_p * wij_p + ci_n * wij_n
            t_n = ci_p * wij_n + ci_n * wij_p
            pos_tot += t_p * cj_p + t_n * cj_n
            neg_tot += t_p * cj_n + t_n * cj_p
    assert pos_tot < neg_tot

    neg_ty = B.arrow(B.const(spec_weil), B.empty())
    neg_pf = B.lam(
        "h_spec",
        B.const(spec_weil),
        lambda h_spec: pr_neg.contradict_z_nonneg(pos_tot, neg_tot, B.app(B.snd(h_spec), B.const(c_bad_def))),
    )
    sb_neg.add_thm(neg_ty, neg_pf, name="anti_vac_rh_1_weil_beurling")
    b_neg = sb_neg.build()
    neg_sp = out_dir.joinpath("anti_vac_rh_1_weil_beurling.slab")
    neg_sp.write_bytes(b_neg.slab_bytes)
    neg_rp = out_dir.joinpath("anti_vac_rh_1_weil_beurling_raw.json")
    neg_rp.write_text(
        json.dumps(
            {
                "id": "ANTI-VAC-RH-1",
                "magic": MAGIC_WEIL,
                "mode": 2,
                "n": N,
                "T": T_int,
                "scale_pow2": 4,
                "w_row_dball": [list(DC.pack_dball(b)) for b in w_row_b],
                "matrix_int": mat_b_small,
                "matrix_int_hi": mat_b_hi,
                "witness_c": c_bad,
                "quad_val": q_bad,
                "quad_val_hi": q_bad_hi,
                "slice_words": list(slice_b),
            },
            indent=2,
        ) + "\n",
        encoding="utf-8",
    )

    return {
        "pos_weil_psd_z8": {
            "slab_path": str(pos_sp),
            "raw_path": str(pos_rp),
            "merkle_root": b_pos.content_merkle_root.hex(),
            "ldlt_ok": True,
            "vm_steps_ref": vm_steps_pos,
            "n": N,
            "mode": 3,
            "prog_words": len(prog_z),
            "data_words": len(slice_z),
            "zone_a_len": b_pos.zone_a_len,
            "gershgorin_max_err": c8["err_z"],
            "min_pivot_num": min(p[0] for p in c8["piv_z"]),
        },
        "anti_vac_rh_1": {
            "id": "ANTI-VAC-RH-1",
            "slab_path": str(neg_sp),
            "raw_path": str(neg_rp),
            "merkle_root": b_neg.content_merkle_root.hex(),
            "witness_c": c_bad,
            "quad_val": q_bad,
            "quad_val_hi": q_bad_hi,
            "pos_tot": pos_tot,
            "neg_tot": neg_tot,
        },
    }


# ---------------------------------------------------------------------------
# Playbook Rule #1: REAL Measured Ring-2 `DeltaMDL` Proof-Compression Benchmark
# ---------------------------------------------------------------------------

def _verify_c99_rust(slab_path: Path) -> str:
    nonce = os.urandom(16).hex()
    ra = subprocess.run([str(C99_BIN), "verify", str(slab_path), "--nonce", nonce], capture_output=True, text=True, check=False)
    rb = subprocess.run([str(RUST_BIN), "verify", str(slab_path), "--nonce", nonce], capture_output=True, text=True, check=False)
    assert ra.returncode == 0, f"{slab_path.name} C99 failed: {ra.stdout} {ra.stderr}"
    assert rb.returncode == 0, f"{slab_path.name} Rust failed: {rb.stdout} {rb.stderr}"
    assert ra.stdout.strip() == rb.stdout.strip(), f"{slab_path.name} parity mismatch"
    return ra.stdout.strip()


def run_weil_delta_mdl_benchmark(export_dir: Optional[Path] = None) -> Dict[str, Any]:
    """Emit & Ring-2 opposite-CCX verify REAL `.slab`s at `N in {4, 8, 16, 32}` comparing naive vs looped Toeplitz!

    Closes RHMin-B1: ZERO synthetic closed-form formulas! Every reported `zone_a_len`, `prog_words`,
    `data_words`, `delta_mdl_zone_a_bits`, and `delta_mdl_slice_bits` is MEASURED directly from REAL
    Ring-2 C99==Rust verified `.slab` artifacts built at `N in {4, 8, 16, 32}`.
    """
    prog_loop = assemble_weil_toeplitz_looped_checker()
    rows: List[Dict[str, Any]] = []

    with tempfile.TemporaryDirectory(prefix="weil_mdl_real_") as td:
        tdir = Path(td)
        for n in (4, 8, 16, 32):
            cert = _certify_true_prime_weil_width(n, T_int=2)
            # 1. Compressed looped O(1)-code Toeplitz-LDLT `.slab` (`mode == 3`)
            sl_loop = encode_weil_toeplitz_slice(
                cert["w_first_row"], cert["scale_pow2"], cert["q_sc"], cert["d_int"], cert["l_int"]
            )
            gas_loop = 1_500_000 if n == 32 else 300_000
            b_loop = _build_weil_silvm_slab(
                prog_loop, sl_loop, WEIL_LOOPED_MEM_WORDS, gas_loop, f"pos_weil_psd_z{n}_looped"
            )
            loop_sp = (export_dir if export_dir is not None else tdir).joinpath(f"pos_weil_psd_z{n}.slab")
            loop_sp.write_bytes(b_loop.slab_bytes)
            ok_loop = _verify_c99_rust(loop_sp)
            loop_parts = ok_loop.split()
            loop_rn = loop_parts[1]
            loop_vm_steps = int(loop_parts[3])

            # 2. Explicit naive unrolled full-matrix `.slab` (`mode == 1`, exact same 128-bit math!)
            prog_naive = assemble_weil_psd_checker_naive(n)
            sl_naive = encode_weil_slice(
                cert["mat_z"], cert["scale_pow2"], q_scale=cert["q_sc"], d_int=cert["d_int"], l_int=cert["l_int"]
            )
            gas_naive = 1_000_000 if n == 32 else 200_000
            b_naive = _build_weil_silvm_slab(prog_naive, sl_naive, 8, gas_naive, f"pos_weil_psd_z{n}_naive")
            naive_sp = tdir.joinpath(f"pos_weil_psd_z{n}_naive.slab")
            naive_sp.write_bytes(b_naive.slab_bytes)
            ok_naive = _verify_c99_rust(naive_sp)
            naive_parts = ok_naive.split()
            naive_rn = naive_parts[1]
            naive_vm_steps = int(naive_parts[3])

            naive_zone_bits = b_naive.zone_a_len * 8
            loop_zone_bits = b_loop.zone_a_len * 8
            naive_slice_bits = (len(prog_naive) + len(sl_naive)) * 64
            loop_slice_bits = (len(prog_loop) + len(sl_loop)) * 64

            rows.append(
                {
                    "n": n,
                    "naive_zone_a_bytes": b_naive.zone_a_len,
                    "looped_zone_a_bytes": b_loop.zone_a_len,
                    "naive_zone_a_bits": naive_zone_bits,
                    "looped_zone_a_bits": loop_zone_bits,
                    "delta_mdl_zone_a_bits": naive_zone_bits - loop_zone_bits,
                    "zone_a_compression_ratio_x100": (naive_zone_bits * 100) // loop_zone_bits,
                    "naive_prog_words": len(prog_naive),
                    "naive_data_words": len(sl_naive),
                    "looped_prog_words": len(prog_loop),
                    "looped_data_words": len(sl_loop),
                    "naive_slice_bits": naive_slice_bits,
                    "looped_slice_bits": loop_slice_bits,
                    "delta_mdl_bits": naive_slice_bits - loop_slice_bits,
                    "compression_ratio_x100": (naive_slice_bits * 100) // loop_slice_bits,
                    "looped_vm_steps": loop_vm_steps,
                    "naive_vm_steps": naive_vm_steps,
                    "looped_merkle_root": b_loop.content_merkle_root.hex(),
                    "looped_r_n": loop_rn,
                    "naive_r_n": naive_rn,
                }
            )

    assert all(r["looped_prog_words"] == len(prog_loop) for r in rows), "Looped prog must be O(1) constant size!"
    assert rows[1]["delta_mdl_bits"] > 0
    assert rows[2]["delta_mdl_bits"] > rows[1]["delta_mdl_bits"]
    assert rows[3]["delta_mdl_bits"] > rows[2]["delta_mdl_bits"]
    assert rows[3]["delta_mdl_zone_a_bits"] > rows[2]["delta_mdl_zone_a_bits"] > rows[1]["delta_mdl_zone_a_bits"] > 0
    return {
        "rule": "Playbook Rule #1 (REAL Measured Ring-2 DeltaMDL: Naive Unrolled Full-Matrix vs O(1)-Code Looped Toeplitz-LDLT)",
        "looped_prog_words_constant": len(prog_loop),
        "widths": rows,
        "monotone_growth_ok": True,
        "max_delta_mdl_bits": rows[-1]["delta_mdl_bits"],
        "max_compression_ratio_x100": rows[-1]["compression_ratio_x100"],
        "max_delta_mdl_zone_a_bits": rows[-1]["delta_mdl_zone_a_bits"],
        "max_zone_a_compression_ratio_x100": rows[-1]["zone_a_compression_ratio_x100"],
    }


def _self_test() -> int:
    # 1. Regression check for @reviewer's live exploit RHMin-B2(a): W = [[1, 2^32], [2^32, 1]]!
    bad_w = [[1, 1 << 32], [1 << 32, 1]]
    bad_l = [[1, 0], [1 << 32, 1]]
    bad_d = [1, 1]
    bad_sl_naive = encode_weil_slice(bad_w, 0, q_scale=1, d_int=bad_d, l_int=bad_l)
    st_bn, _ = S.silvm_exec(assemble_weil_psd_checker_naive(2), bad_sl_naive, S.make_initial_state(mem_words=(0,) * 8), 65536)
    assert st_bn.status == S.STATUS_HALT_OK and st_bn.regs[0] == 0, f"Naive checker failed to reject 2^32 exploit: {st_bn}"
    bad_sl_loop = encode_weil_toeplitz_slice([1, 1 << 32], 0, 1, bad_d, bad_l)
    st_bl, _ = S.silvm_exec(
        assemble_weil_toeplitz_looped_checker(), bad_sl_loop, S.make_initial_state(mem_words=(0,) * WEIL_LOOPED_MEM_WORDS), 65536
    )
    assert st_bl.status == S.STATUS_HALT_OK and st_bl.regs[0] == 0, f"Looped checker failed to reject 2^32 exploit: {st_bl}"

    with tempfile.TemporaryDirectory(prefix="weil_test_") as td:
        tdir = Path(td)
        info = build_weil_slabs(tdir)
        out_pos = _verify_c99_rust(Path(info["pos_weil_psd_z8"]["slab_path"]))
        out_neg = _verify_c99_rust(Path(info["anti_vac_rh_1"]["slab_path"]))
        mdl = run_weil_delta_mdl_benchmark(export_dir=tdir)
        print(
            f"  pos_weil_psd_z8: {out_pos} (zone_a={info['pos_weil_psd_z8']['zone_a_len']}B, "
            f"prog={info['pos_weil_psd_z8']['prog_words']}w, data={info['pos_weil_psd_z8']['data_words']}w)"
        )
        print(f"  ANTI-VAC-RH-1  : {out_neg} (witness_c={info['anti_vac_rh_1']['witness_c']}, q={info['anti_vac_rh_1']['quad_val']})")
        for row in mdl["widths"]:
            print(
                f"  DeltaMDL N={row['n']:2d}  : zone_a {row['naive_zone_a_bytes']}B -> {row['looped_zone_a_bytes']}B "
                f"({row['zone_a_compression_ratio_x100']}x100), slice +{row['delta_mdl_bits']}b "
                f"({row['compression_ratio_x100']}x100, looped_prog={row['looped_prog_words']}w)"
            )
    print("weil_positivity self-test PASS (RHMin-B1 real Ring-2 DeltaMDL + RHMin-B2(a) 128-bit exploit blocked)")
    return 0


if __name__ == "__main__":
    raise SystemExit(_self_test())
