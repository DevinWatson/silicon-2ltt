r"""Frontier Hunt B — Objective B3: Exact Ring-2 `DBall<4>` Li Positivity (`k = 1..32`) &
High-Colossally-Abundant (CA) Lagarias/Robin Certification (`n = 55440 .. 6983776800`) with
In-VM Factored Prime-Power `sigma(n)` Verification.

100% Zero-Float Cert-Plane Compliant (`axiom_mask = 0x0000`, `caps = 0`, `0` dead slices).
Scope Disclaimer: Finite-index Li positivity (`lambda_1 .. lambda_32 > 0`) and finite-n
Lagarias/Robin checks on colossally abundant integers say NOTHING about Riemann zeta zeros.
NO route to proving or disproving RH is claimed.
"""

from __future__ import annotations

import json
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from bench import mod_a_lib as L  # noqa: E402
from hunts.hunt_b_rhmin import weil_highwidth as WH  # noqa: E402
from units import builder_v3 as B  # noqa: E402
from units import silvm_asm as S  # noqa: E402
from units.dball import dball_core as DC  # noqa: E402
from units.rh_criteria import li_lagarias_robin as LR  # noqa: E402

HUNT_B_OUT_DIR: Path = Path(r"E:\math-big-bang-v2\hunts\hunt_b")

MAGIC_LI: int = LR.MAGIC_LI                        # 0x4C49435256333031 ("LICRV301")
MAGIC_LAGF: int = 0x4C41474633303100               # "LAGF301\0" (factored prime-power Lagarias/Robin)

# Genuine Colossally Abundant (CA) stress integers > 5040 (OEIS A004490, Alaoglu-Erdos 1944):
HIGH_CA_NUMBERS: Tuple[Tuple[int, Tuple[Tuple[int, int], ...]], ...] = (
    (55440, ((2, 4), (3, 2), (5, 1), (7, 1), (11, 1))),
    (720720, ((2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1))),
    (1441440, ((2, 5), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1))),
    (4324320, ((2, 5), (3, 3), (5, 1), (7, 1), (11, 1), (13, 1))),
    (21621600, ((2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1))),
    (367567200, ((2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1))),
    (6983776800, ((2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1))),
)

ROBIN_5040_FACTORS: Tuple[Tuple[int, int], ...] = ((2, 4), (3, 2), (5, 1), (7, 1))


# ---------------------------------------------------------------------------
# 1. Pure-Integer `DBall<4>` Li Coefficients `lambda_1 .. lambda_32`
#    (Cauchy-Bounded Hasse Euler-Accelerated Series at `n_hasse = 180`)
# ---------------------------------------------------------------------------

def compute_li_coefficients_dball_32(
    max_n: int = 32,
    *,
    L_val: int = 4,
    n_hasse: int = 180,
) -> List[DC.DBall]:
    """Compute certified pure-integer `DBall<L>` enclosures of `lambda_1 .. lambda_{max_n}`.

    Uses Hasse's globally convergent Euler-accelerated Dirichlet eta series at `N = n_hasse`
    with the rigorous Cauchy-circle remainder bound on `|s| = 1/2`:
      `|R_N(m)| <= (N + 5) * 2^{m + 2 - N}`.
    At `N = 180, m <= 32`, `|R_N(m)| <= 185 * 2^{-146} < 2^{-138}`, giving > 30 exact decimal
    digits on `lambda_32` even after the `2^{32}` binomial transform!
    """
    K = max_n
    comb = LR._comb_table(n_hasse)
    fact = [1]
    for k in range(1, K + 2):
        fact.append(fact[-1] * k)

    neg_lns: List[DC.DBall] = [DC.dball_from_int(L_val, 0)]
    for k in range(1, n_hasse + 1):
        neg_lns.append(DC.dball_neg(DC.dball_ln(DC.dball_from_int(L_val, k + 1))))

    # Precompute exact integer Hasse weights W_k = sum_{n=k}^{N} C(n, k) * 2^{N - n}
    weights_num: List[int] = []
    for k in range(n_hasse + 1):
        wk = 0
        for n in range(k, n_hasse + 1):
            wk += comb[n][k] << (n_hasse - n)
        weights_num.append(wk)

    # Precompute powers (-ln(k+1))^m incrementally across m = 1..K to save work
    cur_pows: List[DC.DBall] = [DC.dball_from_int(L_val, 1) for _ in range(n_hasse + 1)]
    eta_coeffs: List[DC.DBall] = [DC.dball_from_int(L_val, 0) for _ in range(K + 1)]
    eta_coeffs[0] = DC.dball_from_dyadic(L_val, 1, -1)  # eta(0) = 1/2 exact!

    w_balls: List[DC.DBall] = [
        DC.dball_from_dyadic(L_val, -weights_num[k] if (k & 1) else weights_num[k], -(n_hasse + 1))
        for k in range(n_hasse + 1)
    ]

    for m in range(1, K + 1):
        acc = DC.dball_from_int(L_val, 0)
        inv_m_fact = DC.dball_from_rat(L_val, 1, fact[m])
        for k in range(1, n_hasse + 1):
            cur_pows[k] = DC.dball_mul(cur_pows[k], neg_lns[k])
            acc = DC.dball_add(acc, DC.dball_mul(w_balls[k], cur_pows[k]))
        acc = DC.dball_mul(acc, inv_m_fact)
        # Rigorous outward Cauchy-circle remainder: (N + 5) * 2^{m + 2 - N}
        rem_b = DC.DBall(L=L_val, sign=0, trap=0, e_m=0, m=0, e_r=m + 2 - n_hasse, r_m=n_hasse + 5)
        eta_coeffs[m] = DC.dball_add(acc, rem_b)

    ln2 = DC.dball_ln2(L_val)
    neg_ln2 = DC.dball_neg(ln2)
    d_coeffs: List[DC.DBall] = [DC.dball_from_int(L_val, -1)]
    p_ln2 = DC.dball_from_int(L_val, 1)
    for m in range(1, K + 1):
        p_ln2 = DC.dball_mul(p_ln2, neg_ln2)
        d_coeffs.append(DC.dball_mul(DC.dball_from_rat(L_val, -2, fact[m]), p_ln2))

    neg2_eta = [DC.dball_mul(DC.dball_from_int(L_val, -2), c) for c in eta_coeffs]
    neg2_zeta = LR._series_div(L_val, neg2_eta, d_coeffs)
    log_neg2_zeta = LR._series_log1p(L_val, neg2_zeta)

    pi_b = DC.dball_pi(L_val)
    gam_b = DC.dball_gamma_euler(L_val)
    log2xi: List[DC.DBall] = [DC.dball_from_int(L_val, 0)] * (K + 1)
    for m in range(1, K + 1):
        t_1ms = DC.dball_from_rat(L_val, -1, m)
        if m == 1:
            t_gam = DC.dball_neg(
                DC.dball_mul(DC.dball_add(DC.dball_ln(pi_b), gam_b), DC.dball_from_dyadic(L_val, 1, -1))
            )
        else:
            zm = LR._dball_zeta_int(L_val, m)
            scale = DC.dball_div(
                DC.dball_from_dyadic(L_val, -1 if (m & 1) else 1, -m), DC.dball_from_int(L_val, m)
            )
            t_gam = DC.dball_mul(zm, scale)
        log2xi[m] = DC.dball_add(DC.dball_add(t_1ms, t_gam), log_neg2_zeta[m])

    sigmas: List[DC.DBall] = [DC.dball_from_int(L_val, 0)]
    for j in range(1, K + 1):
        sigmas.append(DC.dball_mul(DC.dball_from_int(L_val, -j), log2xi[j]))

    lambdas: List[DC.DBall] = []
    for n in range(1, K + 1):
        acc = DC.dball_from_int(L_val, 0)
        for j in range(1, n + 1):
            c_nj = comb[n][j]
            coeff = DC.dball_from_int(L_val, c_nj if (j & 1) else -c_nj)
            acc = DC.dball_add(acc, DC.dball_mul(coeff, sigmas[j]))
        lambdas.append(acc)
    return lambdas


def compute_beurling_offline_li_dball(
    base_z: Sequence[DC.DBall],
    sigma_num: int,
    sigma_den: int,
    gamma_num: int,
    gamma_den: int,
    L_val: int = 4,
) -> List[DC.DBall]:
    r"""Add an exact functional-equation off-line zero quadruple `{s_0, \bar{s}_0, 1-s_0, 1-\bar{s}_0}`
    where `s_0 = sigma + i * gamma` (`sigma = sigma_num/sigma_den > 1/2`), to base Li sequence `base_z`.

    Algebraic exactness:
      `1 - 1/(sigma + i*gamma) = (sigma^2 + gamma^2 - sigma + i*gamma) / (sigma^2 + gamma^2)`
    """
    one = DC.dball_from_int(L_val, 1)
    two = DC.dball_from_int(L_val, 2)

    def _w_for(sn: int, sd: int, gn: int, gd: int) -> Tuple[DC.DBall, DC.DBall]:
        # Compute exact rational norm^2 = (sn/sd)^2 + (gn/gd)^2 = (sn^2*gd^2 + gn^2*sd^2) / (sd^2 * gd^2)
        n2_num = sn * sn * gd * gd + gn * gn * sd * sd
        n2_den = sd * sd * gd * gd
        # Re(1 - 1/s) = 1 - (sn/sd) / (n2_num/n2_den) = (n2_num - sn * sd * gd^2) / n2_num
        re_num = n2_num - sn * sd * gd * gd
        im_num = gn * gd * sd * sd
        return (DC.dball_from_rat(L_val, re_num, n2_num), DC.dball_from_rat(L_val, im_num, n2_num))

    ar, ai = _w_for(sigma_num, sigma_den, gamma_num, gamma_den)
    br, bi = _w_for(sigma_den - sigma_num, sigma_den, gamma_num, gamma_den)

    apr, api = one, DC.dball_from_int(L_val, 0)
    bpr, bpi = one, DC.dball_from_int(L_val, 0)
    out: List[DC.DBall] = []
    for k in range(len(base_z)):
        apr, api = (
            DC.dball_sub(DC.dball_mul(apr, ar), DC.dball_mul(api, ai)),
            DC.dball_add(DC.dball_mul(apr, ai), DC.dball_mul(api, ar)),
        )
        bpr, bpi = (
            DC.dball_sub(DC.dball_mul(bpr, br), DC.dball_mul(bpi, bi)),
            DC.dball_add(DC.dball_mul(bpr, bi), DC.dball_mul(bpi, br)),
        )
        da = DC.dball_mul(two, DC.dball_sub(one, apr))
        db = DC.dball_mul(two, DC.dball_sub(one, bpr))
        out.append(DC.dball_add(base_z[k], DC.dball_add(da, db)))
    return out


def assemble_li_looped_checker(L_val: int) -> Tuple[int, ...]:
    """Assemble ONE `O(1)`-code looped `SilVM-0` checker verifying EVERY `lambda_1 .. lambda_K` > 0!"""
    stride = L_val + 2
    log2_l = DC.L_TO_LOG2[L_val]
    a = S.SilVMAssembler()
    a.movi("r15", 0)

    # Check header: magic == MAGIC_LI, L == L_val, count >= 1, len_in == 3 + count * stride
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
    a.load_in("r10", "r14")  # r10 = count
    a.eq("r1", "r10", "r15")
    a.br_if("r1", "reject")

    a.movi("r2", stride)
    a.mul_wide("r3", "r4", "r10", "r2")
    a.br_if("r4", "reject")
    a.movi("r2", 3)
    a.add_carry("r3", "r4", "r3", "r2", "r15")
    a.len_in("r5")
    a.eq("r3", "r3", "r5")
    a.movi("r2", 1)
    a.bit_xor("r3", "r3", "r2")
    a.br_if("r3", "reject")

    # Loop k = 0..count-1 with cursor r11 = 3 + k * stride
    a.movi("r12", 0)
    a.movi("r11", 3)
    a.label("li_loop")
    a.eq("r1", "r12", "r10")
    a.br_if("r1", "accept")

    a.load_in("r1", "r11")  # w0
    # log2_L == log2_l
    a.movi("r2", 62)
    a.shr("r3", "r1", "r2")
    a.movi("r2", log2_l)
    a.eq("r3", "r3", "r2")
    a.movi("r2", 1)
    a.bit_xor("r3", "r3", "r2")
    a.br_if("r3", "reject")
    # trap == 0 and sign == 0 (bits 30..31 == 0)
    a.movi("r2", 30)
    a.shr("r3", "r1", "r2")
    a.movi("r2", 3)
    a.bit_and("r3", "r3", "r2")
    a.br_if("r3", "reject")

    # Unpack & validate e_m -> r8, e_r -> r9
    a.movi("r2", DC.MASK30)
    a.bit_and("r3", "r1", "r2")
    DC._emit_unpack_i30_and_validate(a, "r3", "r8", "r5", "r6", "reject", sign_extend=True)
    a.movi("r2", 32)
    a.shr("r3", "r1", "r2")
    a.movi("r2", DC.MASK30)
    a.bit_and("r3", "r3", "r2")
    DC._emit_unpack_i30_and_validate(a, "r3", "r9", "r5", "r6", "reject", sign_extend=True)

    # Top limb normalized (MSB == 1 => m >= 2^{64L - 1})
    a.movi("r2", 2 + L_val - 1)
    a.add_carry("r14", "r3", "r11", "r2", "r15")
    a.load_in("r4", "r14")
    a.clz64("r5", "r4")
    a.br_if("r5", "reject")

    # Check r_m == 0 OR (e_r + 64 < e_m + 64*L - 1)
    a.movi("r2", 1)
    a.add_carry("r14", "r3", "r11", "r2", "r15")
    a.load_in("r7", "r14")
    a.eq("r6", "r7", "r15")
    a.br_if("r6", "li_next")

    a.movi("r2", DC.E_MAX + 64 * L_val - 1)
    a.add_carry("r8", "r4", "r8", "r2", "r15")
    a.movi("r2", DC.E_MAX + 64)
    a.add_carry("r9", "r4", "r9", "r2", "r15")
    a.lt("r4", "r9", "r8")
    a.movi("r5", 1)
    a.bit_xor("r4", "r4", "r5")
    a.br_if("r4", "reject")

    a.label("li_next")
    a.movi("r2", stride)
    a.add_carry("r11", "r3", "r11", "r2", "r15")
    a.movi("r2", 1)
    a.add_carry("r12", "r3", "r12", "r2", "r15")
    a.br_if("r2", "li_loop")

    a.label("accept")
    a.movi("r0", 1)
    a.halt()
    a.label("reject")
    a.movi("r0", 0)
    a.halt()
    return a.assemble()


# ---------------------------------------------------------------------------
# 2. High-CA Lagarias & Robin Evaluators (`DBall<4>` Euler-Maclaurin `H_n`)
# ---------------------------------------------------------------------------

def sigma_from_factors(factors: Sequence[Tuple[int, int]]) -> Tuple[int, int]:
    """Return exact `(n, sigma(n))` from prime-power factorization `((p, e), ...)`."""
    n_prod = 1
    s_prod = 1
    for p, e in factors:
        pe = 1
        geo = 1
        for _ in range(e):
            pe *= p
            geo += pe
        n_prod *= pe
        s_prod *= geo
    return (n_prod, s_prod)


def harmonic_euler_maclaurin_dball(n: int, *, L_val: int = 4, j_terms: int = 8) -> DC.DBall:
    r"""Rigorous `DBall<L>` enclosure of `H_n = sum_{k=1}^n 1/k` via Euler-Maclaurin for large `n >= 100`.

    Exact alternating asymptotic expansion:
      `H_n = ln(n) + gamma + 1/(2n) - sum_{j=1}^{J} B_{2j} / (2j * n^{2j}) + R_J(n)`
    with rigorous outward remainder bound `|R_J(n)| <= |B_{2J+2}| / ((2J+2) * n^{2J+2})`.
    """
    assert n >= 100, "Use direct harmonic sum for tiny n < 100"
    n_b = DC.dball_from_int(L_val, n)
    acc = DC.dball_add(DC.dball_ln(n_b), DC.dball_gamma_euler(L_val))
    acc = DC.dball_add(acc, DC.dball_from_rat(L_val, 1, 2 * n))

    berns = DC._bernoulli_even_rationals(j_terms + 1)
    n2 = n * n
    n_pow = n2
    for j in range(1, j_terms + 2):
        b_num, b_den = berns[j - 1]
        if j <= j_terms:
            # Subtract B_{2j} / (2j * n^{2j})
            term = DC.dball_from_rat(L_val, -b_num, b_den * (2 * j) * n_pow)
            acc = DC.dball_add(acc, term)
        else:
            abs_num = -b_num if b_num < 0 else b_num
            rem_b = DC.dball_from_rat(L_val, abs_num, b_den * (2 * j) * n_pow)
            rm_t, er_t, _ = DC._rad_from_big(rem_b.m, rem_b.e_m)
            rm_t, er_t, _ = DC._rad_add(rm_t, er_t, rem_b.r_m, rem_b.e_r)
            rf, ef, _ = DC._rad_add(acc.r_m, acc.e_r, rm_t, er_t)
            acc = DC.DBall(L=L_val, sign=acc.sign, trap=acc.trap, e_m=acc.e_m, m=acc.m, e_r=ef, r_m=rf)
        n_pow *= n2
    return acc


def eval_lagarias_high_dball(n: int, factors: Sequence[Tuple[int, int]], *, L_val: int = 4) -> Tuple[int, DC.DBall, DC.DBall]:
    """Return `(sigma(n), rhs_lagarias, margin = rhs - sigma)` in certified `DBall<L>`."""
    n_chk, sig = sigma_from_factors(factors)
    assert n_chk == n
    h_n = harmonic_euler_maclaurin_dball(n, L_val=L_val, j_terms=8)
    rhs = DC.dball_add(h_n, DC.dball_mul(DC.dball_exp(h_n), DC.dball_ln(h_n)))
    sig_b = DC.dball_from_int(L_val, sig)
    return (sig, rhs, DC.dball_sub(rhs, sig_b))


def eval_robin_high_dball(n: int, factors: Sequence[Tuple[int, int]], *, L_val: int = 4) -> Tuple[int, DC.DBall, DC.DBall]:
    """Return `(sigma(n), rhs_robin = e^gamma * n * ln(ln(n)), margin = rhs - sigma)` in `DBall<L>`."""
    n_chk, sig = sigma_from_factors(factors)
    assert n_chk == n
    eg = DC.dball_exp(DC.dball_gamma_euler(L_val))
    n_b = DC.dball_from_int(L_val, n)
    rhs = DC.dball_mul(DC.dball_mul(eg, n_b), DC.dball_ln(DC.dball_ln(n_b)))
    sig_b = DC.dball_from_int(L_val, sig)
    return (sig, rhs, DC.dball_sub(rhs, sig_b))


# ---------------------------------------------------------------------------
# 3. Factored Prime-Power `sigma(n)` + `DBall<4>` `SilVM-0` Checker (`LAGF301`)
# ---------------------------------------------------------------------------

def encode_factored_lr_slice(
    L_val: int,
    entries: Sequence[Tuple[int, int, int, Sequence[Tuple[int, int]], DC.DBall, DC.DBall]],
) -> Tuple[int, ...]:
    """Encode `LAGF301` WordSlice:
      `[MAGIC_LAGF, L_val, count, (n, claimed_sigma, kind, m, p_0, e_0, ..., p_{m-1}, e_{m-1}, rhs[L+2], mar[L+2])*count]`
    """
    out: List[int] = [MAGIC_LAGF, L_val, len(entries)]
    for n, sig, kind, factors, rhs_b, mar_b in entries:
        out.extend([n, sig, kind, len(factors)])
        for p, e in factors:
            out.extend([p, e])
        out.extend(DC.pack_dball(rhs_b))
        out.extend(DC.pack_dball(mar_b))
    return tuple(out)


def assemble_factored_lr_checker(L_val: int) -> Tuple[int, ...]:
    """Assemble ONE `O(1)`-code looped `SilVM-0` checker for `LAGF301`!

    Independently proves inside `SilVM-0` for EVERY entry:
      1. `n >= 2`, `kind in {0, 1}`, `1 <= m <= 16`.
      2. Every factor `(p_i, e_i)` satisfies `prev_p < p_i <= 65535` (pairwise distinct!), `p_i >= 2`,
         `1 <= e_i <= 63`, AND `p_i` is PRIME (exhaustive binary shift-subtract trial division `d = 2..sqrt(p_i)`!).
      3. Overflow-checked (`hi == 0`, `cout == 0`) exact 64-bit reconstruction:
         `prod_i p_i^{e_i} == n` AND `prod_i (1 + p_i + ... + p_i^{e_i}) == claimed_sigma`!
      4. Inside `SilVMDBallALU`: computes `diff = rhs - DBall<L>(prod_sigma)` and certifies
         `lower(diff) > 0` AND `diff subseteq margin_dball`!
    """
    stride = L_val + 2
    a = S.SilVMAssembler()
    alu = DC.SilVMDBallALU(a, L_val, use_mul=False)
    s_rhs = alu.alloc_slot()
    s_sig = alu.alloc_slot()
    s_diff = alu.alloc_slot()
    s_mar = alu.alloc_slot()
    s_t1 = alu.alloc_slot()
    s_t2 = alu.alloc_slot()
    s_t3 = alu.alloc_slot()

    # Reserve scalar slots in scratch memory right after ALU slots (base = SILVM_ALU_MEM_WORDS)
    M_BASE = DC.SILVM_ALU_MEM_WORDS
    M_COUNT = M_BASE + 0
    M_EIDX = M_BASE + 1
    M_CUR = M_BASE + 2
    M_N = M_BASE + 3
    M_SIG_CLM = M_BASE + 4
    M_NFACT = M_BASE + 5
    M_FIDX = M_BASE + 6
    M_PREVP = M_BASE + 7
    M_PRODN = M_BASE + 8
    M_PRODS = M_BASE + 9

    a.movi("r15", 0)

    # Check header: MAGIC_LAGF, L == L_val, count >= 1
    a.movi("r14", 0)
    a.load_in("r1", "r14")
    a.mov64("r2", MAGIC_LAGF, "r3")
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
    a.load_in("r1", "r14")  # count
    a.eq("r2", "r1", "r15")
    a.br_if("r2", "reject")
    DC._emit_store_mem_const(a, M_COUNT, "r1", "r14")
    DC._emit_store_mem_const(a, M_EIDX, "r15", "r14")
    a.movi("r1", 3)
    DC._emit_store_mem_const(a, M_CUR, "r1", "r14")

    # Outer loop over entries eidx = 0..count-1
    a.label("entry_loop")
    DC._emit_load_mem_const(a, "r1", M_EIDX, "r14")
    DC._emit_load_mem_const(a, "r2", M_COUNT, "r14")
    a.eq("r3", "r1", "r2")
    a.br_if("r3", "check_exact_len")

    # Read entry header at cur: [n, claimed_sigma, kind, m]
    DC._emit_load_mem_const(a, "r10", M_CUR, "r14")
    a.movi("r2", 4)
    a.add_carry("r3", "r4", "r10", "r2", "r15")
    a.len_in("r5")
    a.lt("r6", "r5", "r3")  # len_in < cur + 4 -> reject
    a.br_if("r6", "reject")

    a.load_in("r1", "r10")  # n
    a.movi("r2", 2)
    a.lt("r3", "r1", "r2")  # n < 2 -> reject
    a.br_if("r3", "reject")
    DC._emit_store_mem_const(a, M_N, "r1", "r14")

    a.movi("r2", 1)
    a.add_carry("r10", "r3", "r10", "r2", "r15")
    a.load_in("r1", "r10")  # claimed_sigma
    DC._emit_store_mem_const(a, M_SIG_CLM, "r1", "r14")

    a.add_carry("r10", "r3", "r10", "r2", "r15")
    a.load_in("r1", "r10")  # kind in {0, 1}
    a.movi("r3", 2)
    a.lt("r4", "r1", "r3")
    a.bit_xor("r4", "r4", "r2")
    a.br_if("r4", "reject")

    a.add_carry("r10", "r3", "r10", "r2", "r15")
    a.load_in("r1", "r10")  # m = num_factors in [1..16]
    a.eq("r3", "r1", "r15")
    a.br_if("r3", "reject")
    a.movi("r3", 17)
    a.lt("r4", "r1", "r3")
    a.bit_xor("r4", "r4", "r2")
    a.br_if("r4", "reject")
    DC._emit_store_mem_const(a, M_NFACT, "r1", "r14")

    a.add_carry("r10", "r3", "r10", "r2", "r15")  # cur now points to p_0
    DC._emit_store_mem_const(a, M_CUR, "r10", "r14")

    # Ensure len_in >= cur + 2*m + 2*stride
    a.add_carry("r3", "r4", "r1", "r1", "r15")  # 2*m
    a.add_carry("r3", "r4", "r10", "r3", "r15")
    a.movi("r2", 2 * stride)
    a.add_carry("r3", "r4", "r3", "r2", "r15")
    a.len_in("r5")
    a.lt("r6", "r5", "r3")
    a.br_if("r6", "reject")

    # Initialize prod_n = 1, prod_sigma = 1, prev_p = 1, fidx = 0
    a.movi("r1", 1)
    DC._emit_store_mem_const(a, M_PRODN, "r1", "r14")
    DC._emit_store_mem_const(a, M_PRODS, "r1", "r14")
    DC._emit_store_mem_const(a, M_PREVP, "r1", "r14")
    DC._emit_store_mem_const(a, M_FIDX, "r15", "r14")

    # Factor loop
    a.label("fact_loop")
    DC._emit_load_mem_const(a, "r1", M_FIDX, "r14")
    DC._emit_load_mem_const(a, "r2", M_NFACT, "r14")
    a.eq("r3", "r1", "r2")
    a.br_if("r3", "fact_done")

    DC._emit_load_mem_const(a, "r10", M_CUR, "r14")
    a.load_in("r1", "r10")  # r1 = p
    a.movi("r2", 1)
    a.add_carry("r10", "r3", "r10", "r2", "r15")
    a.load_in("r2", "r10")  # r2 = e
    a.movi("r3", 1)
    a.add_carry("r10", "r4", "r10", "r3", "r15")
    DC._emit_store_mem_const(a, M_CUR, "r10", "r14")

    # Enforce prev_p < p <= 65535 and 1 <= e <= 63
    DC._emit_load_mem_const(a, "r3", M_PREVP, "r14")
    a.lt("r4", "r3", "r1")  # prev_p < p
    a.movi("r5", 1)
    a.bit_xor("r4", "r4", "r5")
    a.br_if("r4", "reject")
    a.movi("r3", 65536)
    a.lt("r4", "r1", "r3")  # p < 65536
    a.bit_xor("r4", "r4", "r5")
    a.br_if("r4", "reject")
    DC._emit_store_mem_const(a, M_PREVP, "r1", "r14")

    a.eq("r4", "r2", "r15")  # e == 0 -> reject
    a.br_if("r4", "reject")
    a.movi("r3", 64)
    a.lt("r4", "r2", "r3")  # e < 64
    a.bit_xor("r4", "r4", "r5")
    a.br_if("r4", "reject")

    # In-VM primality proof of p (r1): check no divisor d in [2..floor(sqrt(p))] divides p
    # Preserve e in r6 across primality loop!
    a.bit_or("r6", "r2", "r15")
    a.movi("r4", 2)  # d = 2
    a.label("prime_chk")
    a.mul_wide("r5", "r7", "r4", "r4")  # d * d
    a.lt("r7", "r1", "r5")  # p < d*d -> prime!
    a.br_if("r7", "prime_ok")

    # 16-bit shift-subtract p mod d -> r8
    a.bit_or("r8", "r1", "r15")  # rem = p
    a.movi("r9", 15)             # bit = 15..0
    a.label("pmod_loop")
    a.shl("r10", "r4", "r9")     # sub = d << bit
    a.lt("r11", "r8", "r10")
    a.sub_borrow("r12", "r13", "r8", "r10", "r15")
    a.cmov("r8", "r11", "r8", "r12")
    a.eq("r11", "r9", "r15")
    a.br_if("r11", "pmod_end")
    a.movi("r12", 1)
    a.sub_borrow("r9", "r13", "r9", "r12", "r15")
    a.br_if("r12", "pmod_loop")

    a.label("pmod_end")
    a.eq("r11", "r8", "r15")     # rem == 0 -> composite!
    a.br_if("r11", "reject")
    a.movi("r12", 1)
    a.add_carry("r4", "r13", "r4", "r12", "r15")
    a.br_if("r12", "prime_chk")

    # Prime verified! Compute pe = p^e (r4) and geo = 1 + p + ... + p^e (r5), overflow-checked!
    a.label("prime_ok")
    a.movi("r4", 1)  # pe = 1
    a.movi("r5", 1)  # geo = 1
    a.movi("r7", 0)  # step = 0..e-1
    a.label("pow_loop")
    a.eq("r8", "r7", "r6")
    a.br_if("r8", "pow_done")
    a.mul_wide("r4", "r9", "r4", "r1")
    a.br_if("r9", "reject")  # overflow guard
    a.add_carry("r5", "r9", "r5", "r4", "r15")
    a.br_if("r9", "reject")  # overflow guard
    a.movi("r12", 1)
    a.add_carry("r7", "r9", "r7", "r12", "r15")
    a.br_if("r12", "pow_loop")

    a.label("pow_done")
    DC._emit_load_mem_const(a, "r8", M_PRODN, "r14")
    a.mul_wide("r8", "r9", "r8", "r4")
    a.br_if("r9", "reject")
    DC._emit_store_mem_const(a, M_PRODN, "r8", "r14")

    DC._emit_load_mem_const(a, "r8", M_PRODS, "r14")
    a.mul_wide("r8", "r9", "r8", "r5")
    a.br_if("r9", "reject")
    DC._emit_store_mem_const(a, M_PRODS, "r8", "r14")

    DC._emit_load_mem_const(a, "r1", M_FIDX, "r14")
    a.movi("r2", 1)
    a.add_carry("r1", "r3", "r1", "r2", "r15")
    DC._emit_store_mem_const(a, M_FIDX, "r1", "r14")
    a.br_if("r2", "fact_loop")

    # End factor loop: assert prod_n == n AND prod_sigma == claimed_sigma!
    a.label("fact_done")
    DC._emit_load_mem_const(a, "r1", M_PRODN, "r14")
    DC._emit_load_mem_const(a, "r2", M_N, "r14")
    a.eq("r3", "r1", "r2")
    a.movi("r4", 1)
    a.bit_xor("r3", "r3", "r4")
    a.br_if("r3", "reject")

    DC._emit_load_mem_const(a, "r3", M_PRODS, "r14")
    DC._emit_load_mem_const(a, "r2", M_SIG_CLM, "r14")
    a.eq("r5", "r3", "r2")
    a.bit_xor("r5", "r5", "r4")
    a.br_if("r5", "reject")

    # Load rhs_dball (at cur) and margin_dball (at cur + stride) dynamically into ALU slots!
    alu.store_u64_ball("r3", s_sig)

    DC._emit_load_mem_const(a, "r10", M_CUR, "r14")
    a.movi("r11", s_rhs)
    a.movi("r12", 0)
    a.label("cp_rhs")
    a.movi("r13", stride)
    a.eq("r4", "r12", "r13")
    a.br_if("r4", "cp_mar_init")
    a.load_in("r1", "r10")
    a.store_mem("r11", "r1")
    a.movi("r2", 1)
    a.add_carry("r10", "r3", "r10", "r2", "r15")
    a.add_carry("r11", "r3", "r11", "r2", "r15")
    a.add_carry("r12", "r3", "r12", "r2", "r15")
    a.br_if("r2", "cp_rhs")

    a.label("cp_mar_init")
    a.movi("r11", s_mar)
    a.movi("r12", 0)
    a.label("cp_mar")
    a.movi("r13", stride)
    a.eq("r4", "r12", "r13")
    a.br_if("r4", "run_dball_sub")
    a.load_in("r1", "r10")
    a.store_mem("r11", "r1")
    a.movi("r2", 1)
    a.add_carry("r10", "r3", "r10", "r2", "r15")
    a.add_carry("r11", "r3", "r11", "r2", "r15")
    a.add_carry("r12", "r3", "r12", "r2", "r15")
    a.br_if("r2", "cp_mar")

    a.label("run_dball_sub")
    DC._emit_store_mem_const(a, M_CUR, "r10", "r14")
    alu.call_sub(s_rhs, s_sig, s_diff)
    alu.emit_check_sign(s_diff, "gt0", "reject")
    alu.emit_check_sub_interval(s_diff, s_mar, s_t1, s_t2, s_t3, "reject")

    # Next entry
    a.movi("r15", 0)
    DC._emit_load_mem_const(a, "r1", M_EIDX, "r14")
    a.movi("r2", 1)
    a.add_carry("r1", "r3", "r1", "r2", "r15")
    DC._emit_store_mem_const(a, M_EIDX, "r1", "r14")
    a.br_if("r2", "entry_loop")

    # Verify exact trailing length (no unparsed trailing words!)
    a.label("check_exact_len")
    DC._emit_load_mem_const(a, "r1", M_CUR, "r14")
    a.len_in("r2")
    a.eq("r3", "r1", "r2")
    a.movi("r4", 1)
    a.bit_xor("r3", "r3", "r4")
    a.br_if("r3", "reject")

    a.movi("r0", 1)
    a.halt()
    a.label("reject")
    a.movi("r0", 0)
    a.halt()
    alu.emit_subroutines()
    return a.assemble()


def _add_silvm_thm_zero_mem(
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
    """Emit Ring-2 Module-A SilVM theorem using `slice_zero(mem_size)` (`0` dead zero-slices!)."""
    prog_e = B.word_slice_lit(prog_w)
    inp_e = B.word_slice_lit(inp_w)
    st0 = B.mk_vm_state(
        B.w64_lit(0), B.w64_lit(0), [B.w64_lit(0)] * 16, B.slice_zero(B.w64_lit(mem_size))
    )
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


# ---------------------------------------------------------------------------
# 4. Main Objective B3 Runner
# ---------------------------------------------------------------------------

def run_objective_b3(out_dir: Path = HUNT_B_OUT_DIR) -> Dict[str, Any]:
    """Certify Li `k = 1..32`, High-CA Lagarias & Robin (`55440..6983776800`), & anti-vacuity/exploits."""
    out_dir.mkdir(parents=True, exist_ok=True)
    L_val = 4
    zero_b = DC.dball_from_int(L_val, 0)
    mem_words_lr = DC.SILVM_ALU_MEM_WORDS + 32

    # --- A. Li Positivity k = 1..32 in DBall<4> ---
    t0 = time.perf_counter_ns()
    li_32 = compute_li_coefficients_dball_32(32, L_val=L_val, n_hasse=180)
    li_eval_ns = time.perf_counter_ns() - t0
    for idx, lb in enumerate(li_32, start=1):
        assert DC.dball_lt_cert(zero_b, lb), f"Expected lambda_{idx} > 0, got {lb}"

    li_prog = assemble_li_looped_checker(L_val)
    li_inp = LR.encode_li_slice(L_val, li_32)
    st_li, li_steps = S.silvm_exec(li_prog, li_inp, S.make_initial_state(), 200_000)
    assert st_li.status == S.STATUS_HALT_OK and st_li.regs[0] == 1, f"Li 1..32 SilVM failed: {st_li}"

    sb_li = B.SlabBuilder()
    pr_li = L.ModAPrelude(sb_li, include_intz=False)
    _add_silvm_thm_zero_mem(sb_li, pr_li, li_prog, li_inp, 200_000, expect_accept=True, thm_name="pos_li_nonneg_1_to_32")
    b_li = sb_li.build()
    li_sp = out_dir.joinpath("pos_li_nonneg_1_to_32.slab")
    li_sp.write_bytes(b_li.slab_bytes)
    li_ccx = WH.verify_opposite_ccx(li_sp)
    li_rp = out_dir.joinpath("pos_li_nonneg_1_to_32_raw.json")
    li_rp.write_text(
        json.dumps(
            {
                "magic": MAGIC_LI,
                "L": L_val,
                "count": 32,
                "n_hasse": 180,
                "prog_words": len(li_prog),
                "lambda_words": [list(DC.pack_dball(lb)) for lb in li_32],
                "merkle_root": b_li.content_merkle_root.hex(),
                "r_n": li_ccx["r_n"],
            },
            indent=2,
        ) + "\n",
        encoding="utf-8",
    )

    # --- B. ANTI-VAC-HUNTB-LI: Real Beurling-5 (sigma_0 = 7/8) Li 1..32 refutation -> Empty! ---
    li_b5 = compute_beurling_offline_li_dball(li_32, 7, 8, 1, 1, L_val=L_val)
    b5_neg_indices = [idx + 1 for idx, b in enumerate(li_b5) if DC.dball_lt_cert(b, zero_b)]
    assert len(b5_neg_indices) > 0 and b5_neg_indices[0] <= 10, f"Expected early neg Li on Beurling-5: {b5_neg_indices}"
    li_b5_inp = LR.encode_li_slice(L_val, li_b5)
    st_b5, _ = S.silvm_exec(li_prog, li_b5_inp, S.make_initial_state(), 200_000)
    assert st_b5.status == S.STATUS_HALT_OK and st_b5.regs[0] == 0
    sb_b5 = B.SlabBuilder()
    pr_b5 = L.ModAPrelude(sb_b5, include_intz=False)
    _add_silvm_thm_zero_mem(sb_b5, pr_b5, li_prog, li_b5_inp, 200_000, expect_accept=False, thm_name="anti_vac_huntb_li_beurling5")
    b_b5 = sb_b5.build()
    b5_sp = out_dir.joinpath("anti_vac_huntb_li_beurling5.slab")
    b5_sp.write_bytes(b_b5.slab_bytes)
    b5_ccx = WH.verify_opposite_ccx(b5_sp)

    # --- C. High-CA Lagarias & Robin (n = 55440 .. 6983776800, factored sigma(n) in SilVM-0!) ---
    lr_entries: List[Tuple[int, int, int, Sequence[Tuple[int, int]], DC.DBall, DC.DBall]] = []
    lr_meta: List[Dict[str, Any]] = []
    for n, factors in HIGH_CA_NUMBERS:
        sig_l, rhs_l, mar_l = eval_lagarias_high_dball(n, factors, L_val=L_val)
        assert DC.dball_lt_cert(zero_b, mar_l), f"Lagarias failed at CA n={n}"
        lr_entries.append((n, sig_l, 0, factors, rhs_l, mar_l))
        lr_meta.append(
            {
                "kind": "lagarias",
                "n": n,
                "sigma": sig_l,
                "factors": [[p, e] for p, e in factors],
                "rhs_words": list(DC.pack_dball(rhs_l)),
                "margin_words": list(DC.pack_dball(mar_l)),
            }
        )

        sig_r, rhs_r, mar_r = eval_robin_high_dball(n, factors, L_val=L_val)
        assert sig_r == sig_l and DC.dball_lt_cert(zero_b, mar_r), f"Robin failed at CA n={n}"
        lr_entries.append((n, sig_r, 1, factors, rhs_r, mar_r))
        lr_meta.append(
            {
                "kind": "robin",
                "n": n,
                "sigma": sig_r,
                "factors": [[p, e] for p, e in factors],
                "rhs_words": list(DC.pack_dball(rhs_r)),
                "margin_words": list(DC.pack_dball(mar_r)),
            }
        )

    lr_prog = assemble_factored_lr_checker(L_val)
    lr_inp = encode_factored_lr_slice(L_val, lr_entries)
    st_lr, lr_steps = S.silvm_exec(
        lr_prog, lr_inp, S.make_initial_state(mem_words=(0,) * mem_words_lr), 800_000
    )
    assert st_lr.status == S.STATUS_HALT_OK and st_lr.regs[0] == 1, f"High-CA LR SilVM failed: {st_lr}"

    sb_lr = B.SlabBuilder()
    pr_lr = L.ModAPrelude(sb_lr, include_intz=False)
    _add_silvm_thm_zero_mem(
        sb_lr, pr_lr, lr_prog, lr_inp, 800_000,
        expect_accept=True, thm_name="pos_high_ca_lagarias_robin", mem_size=mem_words_lr,
    )
    b_lr = sb_lr.build()
    lr_sp = out_dir.joinpath("pos_high_ca_lagarias_robin.slab")
    lr_sp.write_bytes(b_lr.slab_bytes)
    lr_ccx = WH.verify_opposite_ccx(lr_sp)
    lr_rp = out_dir.joinpath("pos_high_ca_lagarias_robin_raw.json")
    lr_rp.write_text(
        json.dumps(
            {
                "magic": MAGIC_LAGF,
                "L": L_val,
                "prog_words": len(lr_prog),
                "entries": lr_meta,
                "merkle_root": b_lr.content_merkle_root.hex(),
                "r_n": lr_ccx["r_n"],
            },
            indent=2,
        ) + "\n",
        encoding="utf-8",
    )

    # --- D. ANTI-VAC-HUNTB-ROBIN5040: Factored Robin(5040) -> Empty! ---
    sig_5040, rhs_5040, mar_5040 = eval_robin_high_dball(5040, ROBIN_5040_FACTORS, L_val=L_val)
    assert sig_5040 == 19344 and DC.dball_lt_cert(mar_5040, zero_b)
    r5040_inp = encode_factored_lr_slice(L_val, [(5040, sig_5040, 1, ROBIN_5040_FACTORS, rhs_5040, mar_5040)])
    st_5040, _ = S.silvm_exec(
        lr_prog, r5040_inp, S.make_initial_state(mem_words=(0,) * mem_words_lr), 200_000
    )
    assert st_5040.status == S.STATUS_HALT_OK and st_5040.regs[0] == 0
    sb_5040 = B.SlabBuilder()
    pr_5040 = L.ModAPrelude(sb_5040, include_intz=False)
    _add_silvm_thm_zero_mem(
        sb_5040, pr_5040, lr_prog, r5040_inp, 200_000,
        expect_accept=False, thm_name="anti_vac_huntb_robin_5040_factored", mem_size=mem_words_lr,
    )
    b_5040 = sb_5040.build()
    r5040_sp = out_dir.joinpath("anti_vac_huntb_robin_5040_factored.slab")
    r5040_sp.write_bytes(b_5040.slab_bytes)
    r5040_ccx = WH.verify_opposite_ccx(r5040_sp)

    # --- E. Live Factored-Sigma Soundness Exploits (4/4 MUST BE BLOCKED!) ---
    n0, f0 = HIGH_CA_NUMBERS[0]
    sig0, rhs0, mar0 = eval_robin_high_dball(n0, f0, L_val=L_val)
    exploits_tested: List[Dict[str, Any]] = []

    # 1. Composite factor injection (4^2 instead of 2^4 -> fake smaller sigma!)
    bad_comp_f = ((3, 2), (4, 2), (5, 1), (7, 1), (11, 1))
    _, fake_sig_c = sigma_from_factors(bad_comp_f)
    ex1 = encode_factored_lr_slice(L_val, [(n0, fake_sig_c, 1, bad_comp_f, rhs0, DC.dball_sub(rhs0, DC.dball_from_int(L_val, fake_sig_c)))])
    st_ex1, _ = S.silvm_exec(lr_prog, ex1, S.make_initial_state(mem_words=(0,) * mem_words_lr), 200_000)
    assert st_ex1.status == S.STATUS_HALT_OK and st_ex1.regs[0] == 0
    exploits_tested.append({"id": "EX-LAGF-COMPOSITE-FACTOR", "blocked": True, "r0": st_ex1.regs[0]})

    # 2. Duplicate prime injection (2^2 * 2^2 instead of 2^4)
    bad_dup_f = ((2, 2), (2, 2), (3, 2), (5, 1), (7, 1), (11, 1))
    _, fake_sig_d = sigma_from_factors(bad_dup_f)
    ex2 = encode_factored_lr_slice(L_val, [(n0, fake_sig_d, 1, bad_dup_f, rhs0, DC.dball_sub(rhs0, DC.dball_from_int(L_val, fake_sig_d)))])
    st_ex2, _ = S.silvm_exec(lr_prog, ex2, S.make_initial_state(mem_words=(0,) * mem_words_lr), 200_000)
    assert st_ex2.status == S.STATUS_HALT_OK and st_ex2.regs[0] == 0
    exploits_tested.append({"id": "EX-LAGF-DUPLICATE-PRIME", "blocked": True, "r0": st_ex2.regs[0]})

    # 3. Forged claimed_sigma (off by -1)
    ex3 = encode_factored_lr_slice(L_val, [(n0, sig0 - 1, 1, f0, rhs0, mar0)])
    st_ex3, _ = S.silvm_exec(lr_prog, ex3, S.make_initial_state(mem_words=(0,) * mem_words_lr), 200_000)
    assert st_ex3.status == S.STATUS_HALT_OK and st_ex3.regs[0] == 0
    exploits_tested.append({"id": "EX-LAGF-FORGED-SIGMA", "blocked": True, "r0": st_ex3.regs[0]})

    # 4. Forged positive margin on n = 5040
    ex4 = encode_factored_lr_slice(L_val, [(5040, sig_5040, 1, ROBIN_5040_FACTORS, rhs_5040, DC.dball_from_int(L_val, 100))])
    st_ex4, _ = S.silvm_exec(lr_prog, ex4, S.make_initial_state(mem_words=(0,) * mem_words_lr), 200_000)
    assert st_ex4.status == S.STATUS_HALT_OK and st_ex4.regs[0] == 0
    exploits_tested.append({"id": "EX-LAGF-FORGED-MARGIN-5040", "blocked": True, "r0": st_ex4.regs[0]})

    print(
        f"[B3] PASS: Li 1..32 ({li_ccx['r_n'][:16]}.., prog={len(li_prog)}w), "
        f"ANTI-VAC Li Beurling-5 (neg@k={b5_neg_indices[:5]}), "
        f"High-CA 7 integers / 14 Lagarias+Robin certs ({lr_ccx['r_n'][:16]}.., prog={len(lr_prog)}w), "
        f"ANTI-VAC Robin(5040), exploits=4/4 blocked!"
    )

    return {
        "objective": "B3_Li_1_to_32_and_High_CA_Lagarias_Robin",
        "pos_li_1_to_32": {
            "slab_path": str(li_sp),
            "raw_path": str(li_rp),
            "merkle_root": b_li.content_merkle_root.hex(),
            "r_n": li_ccx["r_n"],
            "vm_steps": li_ccx["vm_steps"],
            "prog_words": len(li_prog),
            "count": 32,
            "n_hasse": 180,
            "eval_ns": li_eval_ns,
        },
        "anti_vac_li_beurling5": {
            "slab_path": str(b5_sp),
            "merkle_root": b_b5.content_merkle_root.hex(),
            "r_n": b5_ccx["r_n"],
            "vm_steps": b5_ccx["vm_steps"],
            "neg_indices_1based": b5_neg_indices,
        },
        "pos_high_ca_lagarias_robin": {
            "slab_path": str(lr_sp),
            "raw_path": str(lr_rp),
            "merkle_root": b_lr.content_merkle_root.hex(),
            "r_n": lr_ccx["r_n"],
            "vm_steps": lr_ccx["vm_steps"],
            "prog_words": len(lr_prog),
            "ca_integers": [n for n, _ in HIGH_CA_NUMBERS],
            "entries_count": len(lr_entries),
            "entries_summary": [
                {"kind": m["kind"], "n": m["n"], "sigma": m["sigma"], "num_factors": len(m["factors"])}
                for m in lr_meta
            ],
        },
        "anti_vac_robin_5040_factored": {
            "slab_path": str(r5040_sp),
            "merkle_root": b_5040.content_merkle_root.hex(),
            "r_n": r5040_ccx["r_n"],
            "vm_steps": r5040_ccx["vm_steps"],
            "n": 5040,
            "sigma": sig_5040,
        },
        "exploits_blocked": exploits_tested,
    }


if __name__ == "__main__":
    run_objective_b3()
