r"""Frontier Track `RH-Min`: Li's Criterion (`lambda_n >= 0`), Lagarias & Robin `Pi_1^0` Criteria, & `ANTI-VAC-RH-2..3`.

Spec: `spec/FRONTIER_RH_MIN.md` §§2.2-2.3, 4 & `spec/V3_MASTER_PLAN.md` Playbook Rule #5.
100% Zero-Float Cert-Plane Compliant (`axiom_mask = 0x0000`, `caps = 0`, zero `sorry`).

Scope Disclaimer: Finite-index Li positivity (`lambda_1..lambda_8 > 0`) and finite-n Lagarias/Robin
checks say NOTHING about the Riemann Hypothesis or Riemann zeta zeros. NO route to RH is claimed.
Literature equivalences (Li 1997, Bombieri-Lagarias 1999, Robin 1984, Lagarias 2002) are explicitly
listed in `paper_inputs`.
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from bench import mod_a_lib as L  # noqa: E402
from units import builder_v3 as B  # noqa: E402
from units import silvm_asm as S  # noqa: E402
from units.dball import dball_core as DC  # noqa: E402

Expr = B.Expr

MAGIC_LI: int = 0x4C49435256333031             # "LICRV301"
MAGIC_LAGARIAS_ROBIN: int = 0x4C41475256333031  # "LAGRV301"

C99_BIN: Path = Path(r"E:\math-big-bang-v2\bin\c99\siv3_check_gcc_o2.exe")
RUST_BIN: Path = Path(r"E:\math-big-bang-v2\cargo-target\release\siv3.exe")

LI_LAGARIAS_ROBIN_PAPER_INPUTS: List[Dict[str, str]] = [
    {
        "id": "LI-1997",
        "citation": "X.-J. Li, The positivity of a sequence of numbers and the Riemann hypothesis, J. Number Theory 65(2), 325-333, 1997",
    },
    {
        "id": "BOMBIERI-LAGARIAS-1999",
        "citation": "E. Bombieri, J. C. Lagarias, Complements to Li's criterion for the Riemann hypothesis, J. Number Theory 77(2), 274-287, 1999",
    },
    {
        "id": "ROBIN-1984",
        "citation": "G. Robin, Grandes valeurs de la fonction somme des diviseurs et hypothese de Riemann, J. Math. Pures Appl. 63, 187-213, 1984",
    },
    {
        "id": "LAGARIAS-2002",
        "citation": "J. C. Lagarias, An elementary problem equivalent to the Riemann hypothesis, Amer. Math. Monthly 109(6), 534-543, 2002",
    },
]


# ---------------------------------------------------------------------------
# Pure-Integer `DBall<4>` Exact Series Engine for Li Coefficients `lambda_1..K`
# ---------------------------------------------------------------------------

def _comb_table(max_n: int) -> List[List[int]]:
    c: List[List[int]] = [[1]]
    for n in range(1, max_n + 1):
        row = [1] * (n + 1)
        prev = c[n - 1]
        for k in range(1, n):
            row[k] = prev[k - 1] + prev[k]
        c.append(row)
    return c


def _dball_zeta_int(L_val: int, r: int) -> DC.DBall:
    """Certified pure-integer `DBall<L>` enclosure of `zeta(r)` for integer `r >= 2` via Euler-Maclaurin."""
    # zeta(r) = sum_{k=1}^{M-1} k^{-r} + M^{1-r}/(r-1) + M^{-r}/2
    #           + sum_{j=1}^J (B_{2j}/(2j)!) * (r*(r+1)*...*(r+2j-2)) * M^{-(r+2j-1)} + R_J
    # Exact alternating remainder: |R_J| <= first omitted term (j = J + 1).
    M = 32
    J = 10
    acc = DC.dball_from_int(L_val, 0)
    for k in range(1, M):
        kp = 1
        for _ in range(r):
            kp *= k
        acc = DC.dball_add(acc, DC.dball_from_rat(L_val, 1, kp))
    # M^{1-r}/(r-1) + M^{-r}/2
    m_rm1 = 1
    for _ in range(r - 1):
        m_rm1 *= M
    m_r = m_rm1 * M
    acc = DC.dball_add(acc, DC.dball_from_rat(L_val, 1, (r - 1) * m_rm1))
    acc = DC.dball_add(acc, DC.dball_from_rat(L_val, 1, 2 * m_r))

    berns = DC._bernoulli_even_rationals(J + 1)
    # rising(r, 2j-1) / (2j)! * M^{-(r+2j-1)}
    fact = [1]
    for k in range(1, 2 * J + 4):
        fact.append(fact[-1] * k)
    for j in range(1, J + 2):
        b_num, b_den = berns[j - 1]
        rising = 1
        for t in range(2 * j - 1):
            rising *= (r + t)
        m_pow = 1
        for _ in range(r + 2 * j - 1):
            m_pow *= M
        if j <= J:
            term = DC.dball_from_rat(L_val, b_num * rising, b_den * fact[2 * j] * m_pow)
            acc = DC.dball_add(acc, term)
        else:
            abs_num = (-b_num if b_num < 0 else b_num) * rising
            rem_b = DC.dball_from_rat(L_val, abs_num, b_den * fact[2 * j] * m_pow)
            rm_t, er_t, _ = DC._rad_from_big(rem_b.m, rem_b.e_m)
            rm_t, er_t, _ = DC._rad_add(rm_t, er_t, rem_b.r_m, rem_b.e_r)
            rf, ef, _ = DC._rad_add(acc.r_m, acc.e_r, rm_t, er_t)
            acc = DC.DBall(L=L_val, sign=acc.sign, trap=acc.trap, e_m=acc.e_m, m=acc.m, e_r=ef, r_m=rf)
    return acc


def _series_div(L_val: int, a: Sequence[DC.DBall], b: Sequence[DC.DBall]) -> List[DC.DBall]:
    """Truncated power-series quotient `a / b` in `DBall<L>`."""
    n = len(a)
    q: List[DC.DBall] = []
    for k in range(n):
        s = a[k]
        for j in range(k):
            s = DC.dball_sub(s, DC.dball_mul(q[j], b[k - j]))
        q.append(DC.dball_div(s, b[0]))
    return q


def _series_log1p(L_val: int, f: Sequence[DC.DBall]) -> List[DC.DBall]:
    """Truncated `log(f)` where `f[0] == 1` via exact recurrence `g'[k] = f'[k] - sum_{j=1}^{k-1} j*g[j]*f[k-j]`."""
    n = len(f)
    g: List[DC.DBall] = [DC.dball_from_int(L_val, 0)] * n
    for k in range(1, n):
        # k * g[k] = k * f[k] - sum_{j=1}^{k-1} j * g[j] * f[k - j]
        acc = DC.dball_mul(DC.dball_from_int(L_val, k), f[k])
        for j in range(1, k):
            acc = DC.dball_sub(acc, DC.dball_mul(DC.dball_mul(DC.dball_from_int(L_val, j), g[j]), f[k - j]))
        g[k] = DC.dball_div(acc, DC.dball_from_int(L_val, k))
    return g


def compute_li_coefficients_dball(max_n: int = 8, *, L_val: int = 4, n_hasse: int = 64) -> List[DC.DBall]:
    """Compute certified pure-integer `DBall<L>` enclosures of Li's coefficients `lambda_1 .. lambda_{max_n}`.

    Uses the analytic factorization `2 * xi(s) = (1 - s) * pi^{-s/2} * Gamma(1 + s/2) * (-2 * zeta(s))`
    at `s = 0` with Hasse's globally convergent Euler-accelerated Dirichlet eta series + rigorous
    remainder enclosures (zero floats, zero `flint`).
    """
    K = max_n
    comb = _comb_table(n_hasse)
    fact = [1]
    for k in range(1, K + 2):
        fact.append(fact[-1] * k)

    # Precompute (-ln(k + 1))^m / m! for k = 0..n_hasse, m = 0..K
    neg_lns: List[DC.DBall] = [DC.dball_from_int(L_val, 0)]
    for k in range(1, n_hasse + 1):
        neg_lns.append(DC.dball_neg(DC.dball_ln(DC.dball_from_int(L_val, k + 1))))

    # Compute Hasse Euler-accelerated weights w_k = sum_{n=k}^{n_hasse} comb(n, k) / 2^{n+1}
    # Notice exact rational integer numerator: W_k = sum_{n=k}^{n_hasse} comb(n, k) * 2^{n_hasse - n},
    # divided by 2^{n_hasse + 1}!! That collapses the double sum into ONE single sum over k = 0..n_hasse!
    # Check: sum_{n=0}^{N} 2^{-(n+1)} sum_{k=0}^n (-1)^k C(n,k) f(k)
    #      = 2^{-(N+1)} * sum_{k=0}^N (-1)^k * [sum_{n=k}^N C(n,k) * 2^{N-n}] * f(k)!!
    eta_coeffs: List[DC.DBall] = [DC.dball_from_int(L_val, 0) for _ in range(K + 1)]
    eta_coeffs[0] = DC.dball_from_dyadic(L_val, 1, -1)  # eta(0) = 1/2 EXACT!
    weights_num: List[int] = []
    for k in range(n_hasse + 1):
        wk = 0
        for n in range(k, n_hasse + 1):
            wk += comb[n][k] << (n_hasse - n)
        weights_num.append(wk)

    for m in range(1, K + 1):
        acc = DC.dball_from_int(L_val, 0)
        inv_m_fact = DC.dball_from_rat(L_val, 1, fact[m])
        for k in range(1, n_hasse + 1):  # k=0 has ln(1) = 0 -> contributes 0 for m >= 1!
            # (-ln(k+1))^m
            p = DC.dball_from_int(L_val, 1)
            base = neg_lns[k]
            for _ in range(m):
                p = DC.dball_mul(p, base)
            w_ball = DC.dball_from_dyadic(L_val, -weights_num[k] if (k & 1) else weights_num[k], -(n_hasse + 1))
            acc = DC.dball_add(acc, DC.dball_mul(w_ball, p))
        acc = DC.dball_mul(acc, inv_m_fact)
        # Rigorous Hasse/Euler tail bound for f(x) = (ln x)^m / m! at N = n_hasse:
        # |R_N| <= (1 / 2^{N+1}) * (ln(N + 2))^m / m! <= 2^{-(n_hasse + 1)} * 5^m / m! < 2^{-(n_hasse - 2*m)}
        # (For n_hasse = 64, m <= 8: 2^{-(64 - 16)} = 2^{-48} is generous and strictly outward!)
        rem_b = DC.DBall(L=L_val, sign=0, trap=0, e_m=0, m=0, e_r=-(n_hasse - 2 * m - 2), r_m=1)
        eta_coeffs[m] = DC.dball_add(acc, rem_b)

    # Denominator d(s) = 1 - 2^{1-s} = 1 - 2 * exp(-s * ln 2)
    ln2 = DC.dball_ln2(L_val)
    neg_ln2 = DC.dball_neg(ln2)
    d_coeffs: List[DC.DBall] = [DC.dball_from_int(L_val, -1)]
    p_ln2 = DC.dball_from_int(L_val, 1)
    for m in range(1, K + 1):
        p_ln2 = DC.dball_mul(p_ln2, neg_ln2)
        d_coeffs.append(DC.dball_mul(DC.dball_from_rat(L_val, -2, fact[m]), p_ln2))

    # -2 * zeta(s) = (-2 * eta(s)) / d(s)
    neg2_eta = [DC.dball_mul(DC.dball_from_int(L_val, -2), c) for c in eta_coeffs]
    neg2_zeta = _series_div(L_val, neg2_eta, d_coeffs)
    # Exact constant term is 1
    log_neg2_zeta = _series_log1p(L_val, neg2_zeta)

    # log(2 * xi(s)) = log(1 - s) - (s/2)*ln(pi) + lgamma(1 + s/2) + log(-2*zeta(s))
    pi_b = DC.dball_pi(L_val)
    gam_b = DC.dball_gamma_euler(L_val)
    log2xi: List[DC.DBall] = [DC.dball_from_int(L_val, 0)] * (K + 1)
    for m in range(1, K + 1):
        # [s^m] log(1 - s) = -1/m
        t_1ms = DC.dball_from_rat(L_val, -1, m)
        # [s^m] (-(s/2)*ln(pi) + lgamma(1 + s/2))
        if m == 1:
            t_gam = DC.dball_neg(
                DC.dball_mul(DC.dball_add(DC.dball_ln(pi_b), gam_b), DC.dball_from_dyadic(L_val, 1, -1))
            )
        else:
            # (-1)^m * zeta(m) / (m * 2^m)
            zm = _dball_zeta_int(L_val, m)
            scale = DC.dball_div(DC.dball_from_dyadic(L_val, -1 if (m & 1) else 1, -m), DC.dball_from_int(L_val, m))
            t_gam = DC.dball_mul(zm, scale)
        log2xi[m] = DC.dball_add(DC.dball_add(t_1ms, t_gam), log_neg2_zeta[m])

    # sigma_j = -j * log2xi[j] for j = 1..K
    sigmas: List[DC.DBall] = [DC.dball_from_int(L_val, 0)]
    for j in range(1, K + 1):
        sigmas.append(DC.dball_mul(DC.dball_from_int(L_val, -j), log2xi[j]))

    # lambda_n = sum_{j=1}^n comb(n, j) * (-1)^{j-1} * sigma_j
    lambdas: List[DC.DBall] = []
    for n in range(1, K + 1):
        acc = DC.dball_from_int(L_val, 0)
        for j in range(1, n + 1):
            c_nj = comb[n][j]
            coeff = DC.dball_from_int(L_val, c_nj if (j & 1) else -c_nj)
            acc = DC.dball_add(acc, DC.dball_mul(coeff, sigmas[j]))
        lambdas.append(acc)
    return lambdas


# ---------------------------------------------------------------------------
# Exact Pure-Integer Lagarias & Robin Evaluators (`DBall<4>`)
# ---------------------------------------------------------------------------

def sigma_div_sum(n: int) -> int:
    """Exact sum of positive divisors `sigma(n)` (zero floats)."""
    if n <= 0:
        raise ValueError("n must be >= 1")
    total = 0
    d = 1
    while d * d <= n:
        if n % d == 0:
            total += d
            q = n // d
            if q != d:
                total += q
        d += 1
    return total


def eval_lagarias_dball(n: int, *, L_val: int = 4) -> Tuple[int, DC.DBall, DC.DBall]:
    """Return `(sigma(n), rhs_lagarias, margin = rhs - sigma)` in certified `DBall<L>`."""
    sig = sigma_div_sum(n)
    sig_b = DC.dball_from_int(L_val, sig)
    if n == 1:
        rhs = DC.dball_from_int(L_val, 1)
        return (sig, rhs, DC.dball_sub(rhs, sig_b))
    # H_n = sum_{k=1}^n 1/k
    h_n = DC.dball_from_int(L_val, 0)
    for k in range(1, n + 1):
        h_n = DC.dball_add(h_n, DC.dball_from_rat(L_val, 1, k))
    rhs = DC.dball_add(h_n, DC.dball_mul(DC.dball_exp(h_n), DC.dball_ln(h_n)))
    margin = DC.dball_sub(rhs, sig_b)
    return (sig, rhs, margin)


def eval_robin_dball(n: int, *, L_val: int = 4) -> Tuple[int, DC.DBall, DC.DBall]:
    """Return `(sigma(n), rhs_robin = e^gamma * n * ln(ln(n)), margin = rhs - sigma)` in `DBall<L>`."""
    sig = sigma_div_sum(n)
    sig_b = DC.dball_from_int(L_val, sig)
    eg = DC.dball_exp(DC.dball_gamma_euler(L_val))
    n_b = DC.dball_from_int(L_val, n)
    rhs = DC.dball_mul(DC.dball_mul(eg, n_b), DC.dball_ln(DC.dball_ln(n_b)))
    margin = DC.dball_sub(rhs, sig_b)
    return (sig, rhs, margin)


# ---------------------------------------------------------------------------
# `SilVM-0` Checkers & Module-A Ring-2 Proofs (`ANTI-VAC-RH-2`, `ANTI-VAC-RH-3`, Positives)
# ---------------------------------------------------------------------------

def _emit_check_dball_strictly_pos(
    a: S.SilVMAssembler,
    off: int,
    L_val: int,
    reject_label: str,
    tag: str,
) -> None:
    """Emit `SilVM-0` instructions verifying normalized `DBall<L>` at `inp[off..]` satisfies `lower(b) > 0`."""
    log2_l = DC.L_TO_LOG2[L_val]
    a.movi("r14", off)
    a.load_in("r1", "r14")  # w0
    # log2_L check
    a.movi("r2", 62)
    a.shr("r3", "r1", "r2")
    a.movi("r2", log2_l)
    a.eq("r3", "r3", "r2")
    a.movi("r2", 1)
    a.bit_xor("r3", "r3", "r2")
    a.br_if("r3", reject_label)
    # trap == 0
    a.movi("r2", 31)
    a.shr("r3", "r1", "r2")
    a.movi("r2", 1)
    a.bit_and("r3", "r3", "r2")
    a.br_if("r3", reject_label)
    # sign == 0 (non-negative center!)
    a.movi("r2", 30)
    a.shr("r3", "r1", "r2")
    a.movi("r2", 1)
    a.bit_and("r3", "r3", "r2")
    a.br_if("r3", reject_label)
    # Unpack & validate e_m -> r8, e_r -> r9
    a.movi("r2", DC.MASK30)
    a.bit_and("r3", "r1", "r2")
    DC._emit_unpack_i30_and_validate(a, "r3", "r8", "r5", "r6", reject_label, sign_extend=True)
    a.movi("r2", 32)
    a.shr("r3", "r1", "r2")
    a.movi("r2", DC.MASK30)
    a.bit_and("r3", "r3", "r2")
    DC._emit_unpack_i30_and_validate(a, "r3", "r9", "r5", "r6", reject_label, sign_extend=True)

    # Check m > 0 AND normalized top limb MSB == 1
    a.movi("r14", off + 2 + L_val - 1)
    a.load_in("r4", "r14")
    a.clz64("r5", "r4")
    a.br_if("r5", reject_label)

    # Check r_m == 0 OR (e_r + 64 < e_m + 64*L - 1) -> guarantees c >= 2^{e_m + 64L - 1} > 2^{e_r + 64} > r!
    a.movi("r14", off + 1)
    a.load_in("r7", "r14")
    a.movi("r5", 0)
    a.eq("r6", "r7", "r5")
    a.br_if("r6", f"{tag}_pos_ok")

    a.movi("r2", DC.E_MAX + 64 * L_val - 1)
    a.movi("r3", 0)
    a.add_carry("r8", "r4", "r8", "r2", "r3")
    a.movi("r2", DC.E_MAX + 64)
    a.add_carry("r9", "r4", "r9", "r2", "r3")
    a.lt("r4", "r9", "r8")
    a.movi("r5", 1)
    a.bit_xor("r4", "r4", "r5")
    a.br_if("r4", reject_label)
    a.label(f"{tag}_pos_ok")


def assemble_li_nonneg_checker(L_val: int, count: int) -> Tuple[int, ...]:
    """Assemble `SilVM-0` checker verifying EVERY `lambda_1 .. lambda_{count}` in `LICRV301` is strictly `> 0`."""
    stride = L_val + 2
    a = S.SilVMAssembler()
    a.movi("r14", 0)
    a.load_in("r1", "r14")
    a.mov64("r2", MAGIC_LI, "r3")
    a.eq("r1", "r1", "r2")
    a.movi("r2", 1)
    a.bit_xor("r1", "r1", "r2")
    a.br_if("r1", "reject")
    a.movi("r14", 1)
    a.load_in("r1", "r14")
    a.movi("r2", L_val)
    a.eq("r1", "r1", "r2")
    a.movi("r2", 1)
    a.bit_xor("r1", "r1", "r2")
    a.br_if("r1", "reject")
    a.movi("r14", 2)
    a.load_in("r1", "r14")
    a.movi("r2", count)
    a.eq("r1", "r1", "r2")
    a.movi("r2", 1)
    a.bit_xor("r1", "r1", "r2")
    a.br_if("r1", "reject")

    for k in range(count):
        _emit_check_dball_strictly_pos(a, 3 + k * stride, L_val, "reject", f"li_{k}")

    a.movi("r0", 1)
    a.halt()
    a.label("reject")
    a.movi("r0", 0)
    a.halt()
    return a.assemble()


def assemble_lagarias_robin_checker(L_val: int, count: int) -> Tuple[int, ...]:
    """Assemble sound `SilVM-0` checker recomputing `sigma(n)` AND `DBall<L>` subtraction `rhs - sigma(n) > 0`.

    Frozen `LAGRV301` layout:
      [MAGIC_LAGARIAS_ROBIN, L, count, (entry_0 ... entry_{count-1})]
    where each entry has `2 + 2*(L+2)` words:
      `[n, claimed_sigma, rhs_dball[0..L+1], margin_dball[0..L+1]]`

    Soundness (closes RHMin-B2(d)):
      - Enforces `1 <= n <= 16383` so 14-bit binary trial division is exact.
      - Independently computes `sigma(n)` via `O(sqrt(n))` shift-subtract divisor sum and asserts `== claimed_sigma`.
      - Encodes computed `sigma(n)` as exact `DBall<L>` `[sigma(n) +- 0]` and computes `diff = rhs - sigma(n)`
        strictly inside `SilVM-0` via `SilVMDBallALU`.
      - Certifies `lower(diff) > 0` AND `diff subseteq margin_dball` (forged `margin` is impossible)!
    """
    stride = L_val + 2
    entry_words = 2 + 2 * stride
    a = S.SilVMAssembler()
    alu = DC.SilVMDBallALU(a, L_val, use_mul=False)
    s_rhs = alu.alloc_slot()
    s_sig = alu.alloc_slot()
    s_diff = alu.alloc_slot()
    s_mar = alu.alloc_slot()
    s_t1 = alu.alloc_slot()
    s_t2 = alu.alloc_slot()
    s_t3 = alu.alloc_slot()

    a.movi("r14", 0)
    a.load_in("r1", "r14")
    a.mov64("r2", MAGIC_LAGARIAS_ROBIN, "r3")
    a.eq("r1", "r1", "r2")
    a.movi("r2", 1)
    a.bit_xor("r1", "r1", "r2")
    a.br_if("r1", "reject")

    a.movi("r14", 1)
    a.load_in("r1", "r14")
    a.movi("r2", L_val)
    a.eq("r1", "r1", "r2")
    a.movi("r2", 1)
    a.bit_xor("r1", "r1", "r2")
    a.br_if("r1", "reject")

    a.movi("r14", 2)
    a.load_in("r1", "r14")
    a.movi("r2", count)
    a.eq("r1", "r1", "r2")
    a.movi("r2", 1)
    a.bit_xor("r1", "r1", "r2")
    a.br_if("r1", "reject")

    for idx in range(count):
        base = 3 + idx * entry_words
        a.movi("r14", base)
        a.load_in("r1", "r14")      # r1 = n
        # Enforce 1 <= n <= 16383 so 14-bit binary division is exact
        a.movi("r15", 0)
        a.eq("r11", "r1", "r15")
        a.br_if("r11", "reject")
        a.movi("r12", 16384)
        a.lt("r11", "r1", "r12")
        a.movi("r12", 1)
        a.bit_xor("r11", "r11", "r12")
        a.br_if("r11", "reject")

        a.movi("r14", base + 1)
        a.load_in("r2", "r14")      # r2 = claimed_sigma
        a.movi("r3", 0)             # r3 = acc_sigma
        a.movi("r4", 1)             # r4 = d

        a.label(f"div_loop_{idx}")
        a.mul_wide("r5", "r6", "r4", "r4")  # r5 = d*d
        a.lt("r7", "r1", "r5")      # 1 if n < d*d -> break
        a.br_if("r7", f"div_done_{idx}")

        a.movi("r7", 0)             # q = 0
        a.bit_or("r8", "r1", "r15")  # rem = n
        a.movi("r9", 13)            # bit index
        a.label(f"bdiv_{idx}")
        a.shl("r10", "r4", "r9")    # sub = d << bit
        a.lt("r11", "r8", "r10")    # 1 if rem < sub
        a.sub_borrow("r12", "r13", "r8", "r10", "r15")
        a.cmov("r8", "r11", "r8", "r12")  # if rem >= sub: rem -= sub
        a.movi("r12", 1)
        a.shl("r12", "r12", "r9")
        a.bit_or("r13", "r7", "r12")
        a.cmov("r7", "r11", "r7", "r13")  # if rem >= sub: q |= (1 << bit)
        a.eq("r11", "r9", "r15")
        a.br_if("r11", f"bdiv_end_{idx}")
        a.movi("r12", 1)
        a.sub_borrow("r9", "r13", "r9", "r12", "r15")
        a.movi("r12", 1)
        a.br_if("r12", f"bdiv_{idx}")

        a.label(f"bdiv_end_{idx}")
        a.br_if("r8", f"not_div_{idx}")
        a.add_carry("r3", "r13", "r3", "r4", "r15")
        a.eq("r11", "r7", "r4")
        a.br_if("r11", f"not_div_{idx}")
        a.add_carry("r3", "r13", "r3", "r7", "r15")

        a.label(f"not_div_{idx}")
        a.movi("r12", 1)
        a.add_carry("r4", "r13", "r4", "r12", "r15")
        a.br_if("r12", f"div_loop_{idx}")

        a.label(f"div_done_{idx}")
        # Assert computed sigma (r3) == claimed_sigma (r2)!
        a.eq("r11", "r3", "r2")
        a.movi("r12", 1)
        a.bit_xor("r11", "r11", "r12")
        a.br_if("r11", "reject")

        # 2. Compute exact `diff = rhs - sigma(n)` inside SilVM-0 and certify `lower(diff) > 0` AND `diff subseteq margin`!
        alu.store_u64_ball("r3", s_sig)
        alu.load_in_slot(base + 2, s_rhs)
        alu.call_sub(s_rhs, s_sig, s_diff)
        alu.emit_check_sign(s_diff, "gt0", "reject")
        alu.load_in_slot(base + 2 + stride, s_mar)
        alu.emit_check_sub_interval(s_diff, s_mar, s_t1, s_t2, s_t3, "reject")

    a.movi("r0", 1)
    a.halt()
    a.label("reject")
    a.movi("r0", 0)
    a.halt()
    alu.emit_subroutines()
    return a.assemble()


def encode_li_slice(L_val: int, balls: Sequence[DC.DBall]) -> Tuple[int, ...]:
    out = [MAGIC_LI, L_val, len(balls)]
    for b in balls:
        out.extend(DC.pack_dball(b))
    return tuple(out)


def encode_lagarias_robin_slice(
    L_val: int,
    entries: Sequence[Tuple[int, int, DC.DBall, DC.DBall]],
) -> Tuple[int, ...]:
    out = [MAGIC_LAGARIAS_ROBIN, L_val, len(entries)]
    for n, sig, rhs_b, mar_b in entries:
        out.append(n)
        out.append(sig)
        out.extend(DC.pack_dball(rhs_b))
        out.extend(DC.pack_dball(mar_b))
    return tuple(out)


def _add_silvm_thm(
    sb: B.SlabBuilder,
    pr: L.ModAPrelude,
    prog_w: Sequence[int],
    inp_w: Sequence[int],
    gas: int,
    *,
    expect_accept: bool,
    thm_name: str,
    mem_size: int = 0,
) -> None:
    prog_e = B.word_slice_lit(prog_w)
    inp_e = B.word_slice_lit(inp_w)
    st0 = B.mk_ground_vm_state(mem_words=(0,) * mem_size)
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
                )(B.silvm_exec(prog_e, inp, st0, g)),
            ),
        ),
    )
    spec_app = B.app(B.const(spec_def), inp_e, B.w64_lit(gas))
    if expect_accept:
        sf = B.silvm_exec(prog_e, inp_e, st0, B.w64_lit(gas))
        sb.add_thm(
            spec_app,
            L.pair_f(
                B.idf(B.w64(), B.vm_status(sf), B.w64_lit(1)),
                B.idf(B.w64(), B.vm_reg(0, sf), B.w64_lit(1)),
                B.refl_f(B.w64(), B.w64_lit(1)),
                B.refl_f(B.w64(), B.w64_lit(1)),
            ),
            name=thm_name,
        )
    else:
        sb.add_thm(
            B.arrow(spec_app, B.empty()),
            B.lam("h", spec_app, lambda h: pr.w64_lit_ne(0, 1, B.snd(h))),
            name=thm_name,
        )


def build_li_lagarias_robin_slabs(out_dir: Path) -> Dict[str, Any]:
    """Build positive Li & Lagarias/Robin Ring-2 slabs + `ANTI-VAC-RH-2` & `ANTI-VAC-RH-3`."""
    out_dir.mkdir(parents=True, exist_ok=True)
    L_val = 4

    # 1. Positive Li (`lambda_1 .. lambda_8 > 0` in certified `DBall<4>`)
    lambdas = compute_li_coefficients_dball(8, L_val=L_val, n_hasse=64)
    zero_b = DC.dball_from_int(L_val, 0)
    for idx, lb in enumerate(lambdas, start=1):
        assert DC.dball_lt_cert(zero_b, lb), f"Expected lambda_{idx} > 0, got {lb}"

    li_prog = assemble_li_nonneg_checker(L_val, len(lambdas))
    li_pos_inp = encode_li_slice(L_val, lambdas)
    sb_lp = B.SlabBuilder()
    pr_lp = L.ModAPrelude(sb_lp, include_intz=False)
    _add_silvm_thm(sb_lp, pr_lp, li_prog, li_pos_inp, 8192, expect_accept=True, thm_name="pos_li_nonneg_1_to_8")
    b_lp = sb_lp.build()
    lp_sp = out_dir.joinpath("pos_li_nonneg.slab")
    lp_sp.write_bytes(b_lp.slab_bytes)
    lp_rp = out_dir.joinpath("pos_li_nonneg_raw.json")
    lp_rp.write_text(
        json.dumps(
            {
                "magic": MAGIC_LI,
                "L": L_val,
                "count": len(lambdas),
                "lambda_words": [list(DC.pack_dball(lb)) for lb in lambdas],
                "slice_words": list(li_pos_inp),
            },
            indent=2,
        ) + "\n",
        encoding="utf-8",
    )

    # 2. `ANTI-VAC-RH-2`: Synthetic off-line-zero Li sequence with `lambda_4 < 0` -> `Spec_Li_NonNeg -> Empty`!
    syn_neg_seq = list(lambdas)
    syn_neg_seq[3] = DC.dball_from_dyadic(L_val, -7, -4)  # -7/16 < 0
    li_neg_inp = encode_li_slice(L_val, syn_neg_seq)
    sb_ln = B.SlabBuilder()
    pr_ln = L.ModAPrelude(sb_ln, include_intz=False)
    _add_silvm_thm(sb_ln, pr_ln, li_prog, li_neg_inp, 8192, expect_accept=False, thm_name="anti_vac_rh_2_li_neg")
    b_ln = sb_ln.build()
    ln_sp = out_dir.joinpath("anti_vac_rh_2_li_neg.slab")
    ln_sp.write_bytes(b_ln.slab_bytes)
    ln_rp = out_dir.joinpath("anti_vac_rh_2_li_neg_raw.json")
    ln_rp.write_text(
        json.dumps(
            {
                "id": "ANTI-VAC-RH-2",
                "magic": MAGIC_LI,
                "L": L_val,
                "count": len(syn_neg_seq),
                "neg_index_1based": 4,
                "lambda_words": [list(DC.pack_dball(lb)) for lb in syn_neg_seq],
                "slice_words": list(li_neg_inp),
            },
            indent=2,
        ) + "\n",
        encoding="utf-8",
    )

    # 3. Positive Lagarias (`n in {6, 12, 60, 5040}`) + Robin (`n in {5041, 7560, 10080}`)
    pos_lr_entries: List[Tuple[int, int, DC.DBall, DC.DBall]] = []
    pos_lr_meta: List[Dict[str, Any]] = []
    for n in (6, 12, 60, 5040):
        sig, rhs, mar = eval_lagarias_dball(n, L_val=L_val)
        assert DC.dball_lt_cert(zero_b, mar), f"Lagarias failed at n={n}"
        pos_lr_entries.append((n, sig, rhs, mar))
        pos_lr_meta.append({"kind": "lagarias", "n": n, "sigma": sig, "rhs_words": list(DC.pack_dball(rhs)), "margin_words": list(DC.pack_dball(mar))})
    for n in (5041, 7560, 10080):
        sig, rhs, mar = eval_robin_dball(n, L_val=L_val)
        assert DC.dball_lt_cert(zero_b, mar), f"Robin failed at n={n}"
        pos_lr_entries.append((n, sig, rhs, mar))
        pos_lr_meta.append({"kind": "robin", "n": n, "sigma": sig, "rhs_words": list(DC.pack_dball(rhs)), "margin_words": list(DC.pack_dball(mar))})

    lr_pos_prog = assemble_lagarias_robin_checker(L_val, len(pos_lr_entries))
    lr_pos_inp = encode_lagarias_robin_slice(L_val, pos_lr_entries)
    st_lr, steps_lr = S.silvm_exec(
        lr_pos_prog, lr_pos_inp, S.make_initial_state(mem_words=(0,) * DC.SILVM_ALU_MEM_WORDS), 400_000
    )
    assert st_lr.status == S.STATUS_HALT_OK and st_lr.regs[0] == 1, f"Lagarias/Robin SilVM failed: {st_lr}"

    sb_lr = B.SlabBuilder()
    pr_lr = L.ModAPrelude(sb_lr, include_intz=False)
    _add_silvm_thm(
        sb_lr, pr_lr, lr_pos_prog, lr_pos_inp, 400_000,
        expect_accept=True, thm_name="pos_lagarias_robin", mem_size=DC.SILVM_ALU_MEM_WORDS,
    )
    b_lr = sb_lr.build()
    lr_sp = out_dir.joinpath("pos_lagarias_robin.slab")
    lr_sp.write_bytes(b_lr.slab_bytes)
    lr_rp = out_dir.joinpath("pos_lagarias_robin_raw.json")
    lr_rp.write_text(
        json.dumps(
            {
                "magic": MAGIC_LAGARIAS_ROBIN,
                "L": L_val,
                "entries": pos_lr_meta,
                "slice_words": list(lr_pos_inp),
            },
            indent=2,
        ) + "\n",
        encoding="utf-8",
    )

    # 4. `ANTI-VAC-RH-3`: `Spec_Robin_AllN(n = 5040) -> Empty` via exact `DBall<4>` verification!
    sig_5040, rhs_5040, mar_5040 = eval_robin_dball(5040, L_val=L_val)
    assert sig_5040 == 19344 and DC.dball_lt_cert(mar_5040, zero_b), "Robin must be violated at n=5040!"
    r5040_prog = assemble_lagarias_robin_checker(L_val, 1)
    r5040_inp = encode_lagarias_robin_slice(L_val, [(5040, sig_5040, rhs_5040, mar_5040)])
    st_r5, steps_r5 = S.silvm_exec(
        r5040_prog, r5040_inp, S.make_initial_state(mem_words=(0,) * DC.SILVM_ALU_MEM_WORDS), 200_000
    )
    assert st_r5.status == S.STATUS_HALT_OK and st_r5.regs[0] == 0, f"Expected r0=0 at n=5040, got {st_r5}"

    sb_r5 = B.SlabBuilder()
    pr_r5 = L.ModAPrelude(sb_r5, include_intz=False)
    _add_silvm_thm(
        sb_r5, pr_r5, r5040_prog, r5040_inp, 200_000,
        expect_accept=False, thm_name="anti_vac_rh_3_robin_5040", mem_size=DC.SILVM_ALU_MEM_WORDS,
    )
    b_r5 = sb_r5.build()
    r5_sp = out_dir.joinpath("anti_vac_rh_3_robin_5040.slab")
    r5_sp.write_bytes(b_r5.slab_bytes)
    r5_rp = out_dir.joinpath("anti_vac_rh_3_robin_5040_raw.json")
    r5_rp.write_text(
        json.dumps(
            {
                "id": "ANTI-VAC-RH-3",
                "magic": MAGIC_LAGARIAS_ROBIN,
                "L": L_val,
                "n": 5040,
                "sigma": sig_5040,
                "rhs_words": list(DC.pack_dball(rhs_5040)),
                "margin_words": list(DC.pack_dball(mar_5040)),
                "slice_words": list(r5040_inp),
            },
            indent=2,
        ) + "\n",
        encoding="utf-8",
    )

    return {
        "pos_li_nonneg": {"slab_path": str(lp_sp), "raw_path": str(lp_rp), "merkle_root": b_lp.content_merkle_root.hex(), "count": len(lambdas)},
        "anti_vac_rh_2": {"id": "ANTI-VAC-RH-2", "slab_path": str(ln_sp), "raw_path": str(ln_rp), "merkle_root": b_ln.content_merkle_root.hex()},
        "pos_lagarias_robin": {"slab_path": str(lr_sp), "raw_path": str(lr_rp), "merkle_root": b_lr.content_merkle_root.hex(), "entries": len(pos_lr_entries), "vm_steps_ref": steps_lr},
        "anti_vac_rh_3": {"id": "ANTI-VAC-RH-3", "slab_path": str(r5_sp), "raw_path": str(r5_rp), "merkle_root": b_r5.content_merkle_root.hex(), "n": 5040, "sigma": sig_5040, "vm_steps_ref": steps_r5},
    }


def _verify_c99_rust(slab_path: Path) -> str:
    nonce = os.urandom(16).hex()
    ra = subprocess.run([str(C99_BIN), "verify", str(slab_path), "--nonce", nonce], capture_output=True, text=True, check=False)
    rb = subprocess.run([str(RUST_BIN), "verify", str(slab_path), "--nonce", nonce], capture_output=True, text=True, check=False)
    assert ra.returncode == 0, f"{slab_path.name} C99 failed: {ra.stdout} {ra.stderr}"
    assert rb.returncode == 0, f"{slab_path.name} Rust failed: {rb.stdout} {rb.stderr}"
    assert ra.stdout.strip() == rb.stdout.strip(), f"{slab_path.name} parity mismatch"
    return ra.stdout.strip()


def _self_test() -> int:
    with tempfile.TemporaryDirectory(prefix="li_lr_test_") as td:
        info = build_li_lagarias_robin_slabs(Path(td))
        for k, rec in info.items():
            out = _verify_c99_rust(Path(rec["slab_path"]))
            print(f"  {k}: {out}")
    print("li_lagarias_robin self-test PASS (Li 1..8, ANTI-VAC-RH-2, Lagarias/Robin, ANTI-VAC-RH-3)")
    return 0


if __name__ == "__main__":
    raise SystemExit(_self_test())
