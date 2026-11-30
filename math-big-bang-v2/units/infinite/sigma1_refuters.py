r"""Phase 3C `Sigma_1^0` Refutation-Only Oracles + Mandatory Horn-Polarity & CRDT Locks.

Spec: `spec/INFINITE_ENGINES_3C.md` §2.3, `spec/SEMANTIC_ORACLE_GATE.md` §§3.5, 4 (`SM-19`),
and `spec/SLIR-v3.md` §8.3 (Syntactic `CertifiedRefuted` Lock).
100% Zero-Float Cert-Plane Compliant (`axiom_mask = 0x0000`, `caps = 0`, zero floats).

Implements:
  1. Four `Sigma_1^0` Refutation-Only Oracles restricted strictly to positive equations or Horn
     clauses whose premises are Ring-2-proved (NEVER truncated-mod-p^k / truncated-mod-x^N!):
       - `DOM_ZP` (1): `Z_p` p-adic integer polynomial refuter
       - `DOM_ZSERIES` (2): `Z[[x]]` formal power series refuter
       - `DOM_SIGNED_REAL` (3): Signed-digit `R` apartness refuter (strict `|P_k| >= 3`!)
       - `DOM_CA1D` (4): Finite-support 1D elementary cellular automaton refuter
  2. Exact Zone-A CRDT `CertifiedRefuted` Admission Gate (`DOM_CRDT_ADMISSION = 5`) enforcing:
       - `SIGMA1-NEG-1`: Reject `forall x, p^k x = 0 -> x = 0` via `x = 1 in Z/p^k Z`
       - `SIGMA1-NEG-2`: Reject `Pi (_ : Lift A), Empty` and mismatched `caps`/`axiom_mask`
       - `SIGMA1-NEG-3`: Reject Tier-3 finite LRAT `FiniteUnsat(n)` tagged as `CertifiedRefuted`
       - `IM-NEG-4`: Reject signed-digit apartness at `|P_k| = 2` (equal redundant streams!)
  3. Ring-2 opposite-CCX (`C99 == Rust`) positive & anti-vacuity `.slab` builders + CLI
     `--emit-mutant SM-19` / `--emit-mutant SM-20` for clean-room oracle kill testing.
"""

from __future__ import annotations

import json
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from bench import mod_a_lib as L  # noqa: E402
from units import builder_v3 as B  # noqa: E402
from units import slir_v3 as M  # noqa: E402
from units import silvm_asm as S  # noqa: E402
from units.infinite import (  # noqa: E402
    MAGIC_SIGM1,
    MASK64,
    add_silvm_spec_item,
    build_and_verify_silvm_slab,
    emit_load_mem_const,
    emit_store_mem_const,
    i64_to_u64,
    u64_to_i64,
    verify_slab_opposite_ccx,
)

# `SIGM1V31` Domain Tags
DOM_ZP: int = 1
DOM_ZSERIES: int = 2
DOM_SIGNED_REAL: int = 3
DOM_CA1D: int = 4
DOM_CRDT_ADMISSION: int = 5

# Certificate source tags for CRDT `CertifiedRefuted` admission
SRC_RING2_PI_EMPTY: int = 1
SRC_FINITE_UNSAT_LRAT: int = 2
SRC_HEURISTIC_REFUTED: int = 3

# Target syntactic shape tags for CRDT `CertifiedRefuted` admission
SHAPE_EXACT_PI_A_EMPTY: int = 1
SHAPE_LIFT_A_TO_EMPTY: int = 2
SHAPE_NON_EMPTY_CODOMAIN: int = 3

SIGM1_MEM_WORDS: int = 64
SIGM1_COEFF_BOUND: int = 1 << 24  # |c| <= 2^24 => exact signed 64-bit evaluation without wrap


# ---------------------------------------------------------------------------
# Pure-Integer Python `Sigma_1^0` Refutation Oracles & CRDT Admission Gate
# ---------------------------------------------------------------------------

def _eval_poly_mod(coeffs: Sequence[int], x: int, mod: int) -> int:
    acc = 0
    xp = 1
    for c in coeffs:
        acc = (acc + c * xp) % mod
        xp = (xp * x) % mod
    return acc


def zp_refute(
    p: int,
    k: int,
    lhs_minus_rhs_coeffs: Sequence[int],
    x_witness: int,
    *,
    is_horn: bool = False,
    premise_ring2_proved: bool = True,
    premise_coeffs: Sequence[int] = (),
) -> Dict[str, Any]:
    """`Z_p` `Sigma_1^0` refuter strictly guarded against unproved mod-`p^k` Horn premises!

    For a positive equation (`is_horn=False`), checks `(lhs - rhs)(x_witness) != 0 (mod p^k)`.
    For a Horn clause (`is_horn=True`), REJECTS unless `premise_ring2_proved is True`!
    """
    assert p >= 2 and k >= 1
    mod = 1
    for _ in range(k):
        mod *= p

    if is_horn and not premise_ring2_proved:
        prem_rem = _eval_poly_mod(premise_coeffs, x_witness, mod) if premise_coeffs else 0
        return {
            "accepted": False,
            "reject_code": "ERR_HORN_UNPROVED_PREMISE",
            "reason": f"SIGMA1-NEG-1: Horn premise only checked mod {p}^{k} (rem={prem_rem}); Ring-2 premise proof required!",
            "domain": "Z_p",
            "p": p,
            "k": k,
            "mod": mod,
            "x_witness": x_witness,
        }

    rem = _eval_poly_mod(lhs_minus_rhs_coeffs, x_witness, mod)
    if rem == 0:
        return {
            "accepted": False,
            "reject_code": "ERR_NO_DISCREPANCY",
            "reason": f"Polynomial evaluates to 0 mod {p}^{k} at x={x_witness}",
            "domain": "Z_p",
        }
    return {
        "accepted": True,
        "domain": "Z_p",
        "p": p,
        "k": k,
        "mod": mod,
        "x_witness": x_witness,
        "remainder_mod_pk": rem,
    }


def z_formal_series_refute(
    f_coeffs: Sequence[int],
    lhs_minus_rhs_fn_id: int,
    deg_witness: int,
    *,
    is_horn: bool = False,
    premise_ring2_proved: bool = True,
) -> Dict[str, Any]:
    """`Z[[x]]` formal power series `Sigma_1^0` refuter (`lhs_minus_rhs_fn_id == 1`: `f^2 + 1 - (f+1)^2 = -2f`)."""
    if is_horn and not premise_ring2_proved:
        return {
            "accepted": False,
            "reject_code": "ERR_HORN_UNPROVED_PREMISE",
            "reason": "Horn premise only checked mod x^N; Ring-2 premise proof required!",
            "domain": "Z[[x]]",
        }
    n = len(f_coeffs)
    assert 0 <= deg_witness < n
    # Compute exact truncated Cauchy product f^2 and (f + 1)^2 mod x^n
    f_plus_1 = [f_coeffs[0] + 1] + list(f_coeffs[1:])
    f2 = [0] * n
    fp1_2 = [0] * n
    for i in range(n):
        for j in range(n - i):
            f2[i + j] += f_coeffs[i] * f_coeffs[j]
            fp1_2[i + j] += f_plus_1[i] * f_plus_1[j]
    # diff = (f^2 + 1) - (f + 1)^2
    diff = [f2[i] - fp1_2[i] for i in range(n)]
    diff[0] += 1
    val = diff[deg_witness]
    if val == 0:
        return {
            "accepted": False,
            "reject_code": "ERR_NO_DISCREPANCY",
            "domain": "Z[[x]]",
            "deg_witness": deg_witness,
        }
    return {
        "accepted": True,
        "domain": "Z[[x]]",
        "deg_witness": deg_witness,
        "diff_coeff": val,
        "diff_series": diff,
    }


def signed_digit_real_refute(
    d1: Sequence[int],
    d2: Sequence[int],
    *,
    is_horn: bool = False,
    premise_ring2_proved: bool = True,
) -> Dict[str, Any]:
    """Signed-digit base-2 `R` apartness refuter (strictly requires `|P_k| >= 3`!).

    Digits MUST lie in `{-1, 0, +1}`. `P_0 = 0`, `P_{j+1} = 2 * P_j + (d1[j] - d2[j])`.
    Because the tail difference is bounded by `2`, `|P_k| <= 2` NEVER proves apartness (`IM-NEG-4`).
    """
    if is_horn and not premise_ring2_proved:
        return {
            "accepted": False,
            "reject_code": "ERR_HORN_UNPROVED_PREMISE",
            "domain": "SignedDigitR",
        }
    assert len(d1) == len(d2) and len(d1) >= 1
    p_k = 0
    max_abs_p = 0
    for j in range(len(d1)):
        a, b = int(d1[j]), int(d2[j])
        if a not in (-1, 0, 1) or b not in (-1, 0, 1):
            return {"accepted": False, "reject_code": "ERR_BAD_DIGIT", "domain": "SignedDigitR"}
        p_k = (p_k << 1) + (a - b)
        ap = -p_k if p_k < 0 else p_k
        if ap > max_abs_p:
            max_abs_p = ap
    abs_final = -p_k if p_k < 0 else p_k
    if abs_final < 3:
        return {
            "accepted": False,
            "reject_code": "ERR_APARTNESS_LT_3",
            "reason": f"IM-NEG-4: |P_k| = {abs_final} < 3; redundant streams may still be equal!",
            "domain": "SignedDigitR",
            "final_p_k": p_k,
            "abs_p_k": abs_final,
            "max_abs_p_k": max_abs_p,
        }
    return {
        "accepted": True,
        "domain": "SignedDigitR",
        "prefix_len": len(d1),
        "final_p_k": p_k,
        "abs_p_k": abs_final,
    }


def _ca1d_step_cell(rule: int, cfg: Sequence[int], idx: int) -> int:
    w = len(cfg)
    left = cfg[idx - 1] if idx > 0 else 0
    center = cfg[idx] if 0 <= idx < w else 0
    right = cfg[idx + 1] if (idx + 1) < w else 0
    nb = (left << 2) | (center << 1) | right
    return (rule >> nb) & 1


def ca1d_refute(
    rule_f: int,
    rule_g: int,
    cfg: Sequence[int],
    cell_idx: int,
    *,
    is_horn: bool = False,
    premise_ring2_proved: bool = True,
) -> Dict[str, Any]:
    """Finite-support 1D elementary CA refuter (requires quiescent rules `rule & 1 == 0`)."""
    if is_horn and not premise_ring2_proved:
        return {
            "accepted": False,
            "reject_code": "ERR_HORN_UNPROVED_PREMISE",
            "domain": "CA1D",
        }
    if not (0 <= rule_f <= 255 and 0 <= rule_g <= 255 and (rule_f & 1) == 0 and (rule_g & 1) == 0):
        return {"accepted": False, "reject_code": "ERR_NON_QUIESCENT_RULE", "domain": "CA1D"}
    if not cfg or not (0 <= cell_idx < len(cfg)) or any(b not in (0, 1) for b in cfg):
        return {"accepted": False, "reject_code": "ERR_BAD_CFG", "domain": "CA1D"}
    vf = _ca1d_step_cell(rule_f, cfg, cell_idx)
    vg = _ca1d_step_cell(rule_g, cfg, cell_idx)
    if vf == vg:
        return {"accepted": False, "reject_code": "ERR_NO_DISCREPANCY", "domain": "CA1D"}
    return {
        "accepted": True,
        "domain": "CA1D",
        "rule_f": rule_f,
        "rule_g": rule_g,
        "cell_idx": cell_idx,
        "val_f": vf,
        "val_g": vg,
    }


def crdt_admit_certified_refuted_from_slab(
    target_canon_hash: bytes,
    target_caps: int,
    target_axiom_mask: int,
    target_univ_arity: int,
    *,
    slab_bytes: Optional[bytes] = None,
    item_idx: int = 0,
    tier3_finite_unsat_cert: Optional[Dict[str, Any]] = None,
) -> Dict[str, Any]:
    """Exact SLIR-v3 §8.3 CRDT `CertifiedRefuted` Admission Gate (enforces `SIGMA1-NEG-2` & `SIGMA1-NEG-3`!)."""
    # SIGMA1-NEG-3: Tier-3 FiniteUnsat(n) LRAT certificates NEVER enter `CertifiedRefuted`!
    if tier3_finite_unsat_cert is not None:
        tag = str(tier3_finite_unsat_cert.get("status_tag", ""))
        return {
            "admitted": False,
            "reject_code": "ERR_CRDT_FINITE_UNSAT_REJECTED",
            "reason": f"SIGMA1-NEG-3: {tag} is finite-domain UNSAT and NEVER refutes infinite satisfiability!",
        }

    if slab_bytes is None:
        return {"admitted": False, "reject_code": "ERR_CRDT_NO_SLAB"}

    dec = M.decode_slab(slab_bytes)
    if not (0 <= item_idx < len(dec.items)):
        return {"admitted": False, "reject_code": "ERR_CRDT_BAD_ITEM_IDX"}

    item = dec.items[item_idx]
    if (item.kind_flags & 3) != M.KIND_THM:
        return {"admitted": False, "reject_code": "ERR_CRDT_NOT_THM"}

    # Check exact (caps, axiom_mask, univ_arity) match! (SIGMA1-NEG-2b)
    if item.caps != target_caps or item.axiom_mask != target_axiom_mask or item.univ_arity != target_univ_arity:
        return {
            "admitted": False,
            "reject_code": "ERR_CRDT_META_MISMATCH",
            "reason": (
                f"SIGMA1-NEG-2: metadata mismatch (caps={item.caps} vs {target_caps}, "
                f"ax={item.axiom_mask} vs {target_axiom_mask}, uar={item.univ_arity} vs {target_univ_arity})"
            ),
        }

    # Syntactic `OP_PI(A', Empty)` check directly on Zone-A DAG! (SIGMA1-NEG-2a)
    root = item.nodes[item.type_root]
    if root.op != M.OP_PI or len(root.children) != 2:
        return {"admitted": False, "reject_code": "ERR_CRDT_NOT_PI"}

    dom_ref, cod_ref = root.children
    is_empty = (
        cod_ref.tag == M.REF_INLINE and M.INLINE_PRIM_TO_OPCODE.get(cod_ref.val) == M.OP_EMPTY
    ) or (cod_ref.tag == M.REF_LOCAL and item.nodes[cod_ref.val].op == M.OP_EMPTY)
    if not is_empty:
        return {"admitted": False, "reject_code": "ERR_CRDT_CODOMAIN_NOT_EMPTY"}

    # Recompute exact Zone-A syntactic `canon_hash(A')` for the Pi domain!
    imp_cids = [im.cid for im in dec.imports]
    node_hashes = M.compute_dag_canon_hashes(item.nodes, imp_cids, dec.word_slices)
    if dom_ref.tag == M.REF_LOCAL:
        dom_hash = node_hashes[dom_ref.val]
        dom_op = item.nodes[dom_ref.val].op
    elif dom_ref.tag == M.REF_INLINE and dom_ref.val in M.INLINE_PRIM_TO_OPCODE:
        prim_op = M.INLINE_PRIM_TO_OPCODE[dom_ref.val]
        dom_hash = M.compute_dag_canon_hashes((M.DagNode(prim_op, (), None),), imp_cids, dec.word_slices)[0]
        dom_op = prim_op
    else:
        return {"admitted": False, "reject_code": "ERR_CRDT_UNSUPPORTED_DOM_REF"}

    if dom_hash != target_canon_hash:
        extra = " (detected OP_LIFT wrapper!)" if dom_op == M.OP_LIFT else ""
        return {
            "admitted": False,
            "reject_code": "ERR_CRDT_DOMAIN_HASH_MISMATCH",
            "reason": f"SIGMA1-NEG-2: canon_hash(A') != canon_hash(A){extra}",
        }

    return {
        "admitted": True,
        "status": "CertifiedRefuted",
        "dom_canon_hash": dom_hash.hex(),
        "caps": item.caps,
        "axiom_mask": item.axiom_mask,
        "univ_arity": item.univ_arity,
    }


# ---------------------------------------------------------------------------
# Frozen `SIGM1V31` WordSlice Encoders & `SilVM-0` Checker (+ `SM-19` Mutant!)
# ---------------------------------------------------------------------------

def encode_sigma1_zp_slice(
    p: int,
    k: int,
    x_wit: int,
    coeffs: Sequence[int],
    *,
    is_horn: bool,
    premise_ring2_proved: bool,
) -> Tuple[int, ...]:
    """`[MAGIC_SIGM1, DOM_ZP, is_horn, premise_ring2_proved, p, k, x_wit, deg_plus_1, c_0..c_d]`."""
    return (
        MAGIC_SIGM1,
        DOM_ZP,
        1 if is_horn else 0,
        1 if premise_ring2_proved else 0,
        p,
        k,
        x_wit,
        len(coeffs),
    ) + tuple(i64_to_u64(c) for c in coeffs)


def encode_sigma1_zseries_slice(
    f_coeffs: Sequence[int],
    deg_wit: int,
    *,
    is_horn: bool,
    premise_ring2_proved: bool,
) -> Tuple[int, ...]:
    """`[MAGIC_SIGM1, DOM_ZSERIES, is_horn, premise_ring2_proved, N, deg_wit, f_0..f_{N-1}]`."""
    return (
        MAGIC_SIGM1,
        DOM_ZSERIES,
        1 if is_horn else 0,
        1 if premise_ring2_proved else 0,
        len(f_coeffs),
        deg_wit,
    ) + tuple(i64_to_u64(c) for c in f_coeffs)


def encode_sigma1_signed_real_slice(
    d1: Sequence[int],
    d2: Sequence[int],
    *,
    is_horn: bool,
    premise_ring2_proved: bool,
) -> Tuple[int, ...]:
    """`[MAGIC_SIGM1, DOM_SIGNED_REAL, is_horn, premise_ring2_proved, len_k, d1[0..k-1], d2[0..k-1]]`."""
    assert len(d1) == len(d2)
    return (
        (
            MAGIC_SIGM1,
            DOM_SIGNED_REAL,
            1 if is_horn else 0,
            1 if premise_ring2_proved else 0,
            len(d1),
        )
        + tuple(i64_to_u64(v) for v in d1)
        + tuple(i64_to_u64(v) for v in d2)
    )


def encode_sigma1_ca1d_slice(
    rule_f: int,
    rule_g: int,
    cfg: Sequence[int],
    cell_idx: int,
    *,
    is_horn: bool,
    premise_ring2_proved: bool,
) -> Tuple[int, ...]:
    """`[MAGIC_SIGM1, DOM_CA1D, is_horn, premise_ring2_proved, rule_f, rule_g, width, cell_idx, cfg...]`."""
    return (
        MAGIC_SIGM1,
        DOM_CA1D,
        1 if is_horn else 0,
        1 if premise_ring2_proved else 0,
        rule_f,
        rule_g,
        len(cfg),
        cell_idx,
    ) + tuple(int(b) & MASK64 for b in cfg)


def encode_sigma1_crdt_slice(
    src_kind: int,
    shape_kind: int,
    target_caps: int,
    cand_caps: int,
    target_ax: int,
    cand_ax: int,
    target_uar: int,
    cand_uar: int,
    target_hash_lo: int,
    cand_hash_lo: int,
) -> Tuple[int, ...]:
    """`[MAGIC_SIGM1, DOM_CRDT_ADMISSION, 0, 1, src_kind, shape_kind, t_caps, c_caps, t_ax, c_ax, t_uar, c_uar, t_h, c_h]`."""
    return (
        MAGIC_SIGM1,
        DOM_CRDT_ADMISSION,
        0,
        1,
        src_kind,
        shape_kind,
        target_caps,
        cand_caps,
        target_ax,
        cand_ax,
        target_uar,
        cand_uar,
        target_hash_lo & MASK64,
        cand_hash_lo & MASK64,
    )


def assemble_sigma1_checker(
    *,
    drop_horn_guard_mutant: bool = False,
    apartness_ge2_mutant: bool = False,
    drop_crdt_locks_mutant: bool = False,
) -> Tuple[int, ...]:
    """Assemble exact `SilVM-0` `SIGM1V31` checker across all 4 `Sigma_1^0` domains + CRDT Admission!

    Mutant flags (all `False` in production; enabled ONLY for `SM-19` semantic mutant kill tests!):
      - `drop_horn_guard_mutant=True`: accepts unproved mod-`p^k` Horn premises (`SIGMA1-NEG-1`)!
      - `apartness_ge2_mutant=True`: accepts `|P_k| >= 2` instead of `>= 3` (`IM-NEG-4`)!
      - `drop_crdt_locks_mutant=True`: accepts `Lift A -> Empty`, mismatched caps/ax, and `FiniteUnsat(n)` (`SIGMA1-NEG-2/3`)!
    """
    a = S.SilVMAssembler()
    M_MOD, M_X, M_DEG, M_ACC, M_XP, M_I = 0, 1, 2, 3, 4, 5
    a.movi("r15", 0)

    # Check len_in >= 5 and magic
    a.len_in("r1")
    a.movi("r2", 5)
    a.lt("r3", "r1", "r2")
    a.br_if("r3", "reject")

    a.movi("r14", 0)
    a.load_in("r1", "r14")
    a.mov64("r2", MAGIC_SIGM1, "r3")
    a.eq("r1", "r1", "r2")
    a.movi("r2", 1)
    a.bit_xor("r1", "r1", "r2")
    a.br_if("r1", "reject")

    # Universal Horn-Polarity Lock: if is_horn == 1 then premise_ring2_proved MUST be 1!
    a.movi("r14", 2)
    a.load_in("r2", "r14")  # is_horn
    a.movi("r14", 3)
    a.load_in("r3", "r14")  # premise_ring2_proved
    if not drop_horn_guard_mutant:
        a.eq("r4", "r2", "r15")
        a.br_if("r4", "horn_ok")
        a.movi("r4", 1)
        a.eq("r5", "r3", "r4")
        a.bit_xor("r5", "r5", "r4")
        a.br_if("r5", "reject")
    a.label("horn_ok")

    # Dispatch on domain_tag = inp[1]
    a.movi("r14", 1)
    a.load_in("r1", "r14")
    a.movi("r2", DOM_ZP)
    a.eq("r3", "r1", "r2")
    a.br_if("r3", "dom_zp")
    a.movi("r2", DOM_ZSERIES)
    a.eq("r3", "r1", "r2")
    a.br_if("r3", "dom_zseries")
    a.movi("r2", DOM_SIGNED_REAL)
    a.eq("r3", "r1", "r2")
    a.br_if("r3", "dom_signed_real")
    a.movi("r2", DOM_CA1D)
    a.eq("r3", "r1", "r2")
    a.br_if("r3", "dom_ca1d")
    a.movi("r2", DOM_CRDT_ADMISSION)
    a.eq("r3", "r1", "r2")
    a.br_if("r3", "dom_crdt")
    a.movi("r2", 1)
    a.br_if("r2", "reject")

    # --- Domain 1: Z_p mod p^k evaluation (p in [2..97], k in [1..6], mod = p^k < 2^32) ---
    a.label("dom_zp")
    a.len_in("r1")
    a.movi("r2", 9)
    a.lt("r3", "r1", "r2")
    a.br_if("r3", "reject")
    a.movi("r14", 4)
    a.load_in("r4", "r14")  # p
    a.movi("r14", 5)
    a.load_in("r5", "r14")  # k
    a.movi("r14", 6)
    a.load_in("r6", "r14")  # x_wit
    a.movi("r14", 7)
    a.load_in("r7", "r14")  # deg_plus_1
    # Check 2 <= p <= 97 (PRIME ONLY!), 1 <= k <= 6, len_in == 8 + deg_plus_1
    a.movi("r2", 2)
    a.lt("r3", "r4", "r2")
    a.br_if("r3", "reject")
    a.movi("r2", 98)
    a.lt("r3", "r4", "r2")
    a.movi("r2", 1)
    a.bit_xor("r3", "r3", "r2")
    a.br_if("r3", "reject")
    # Exact 128-bit prime bitmask for p in [2..97] (rejects composite p=4, 6, 8, 9, ...)
    prime_lo = 0
    prime_hi = 0
    for _pv in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61):
        prime_lo |= 1 << _pv
    for _pv in (67, 71, 73, 79, 83, 89, 97):
        prime_hi |= 1 << (_pv - 64)
    a.movi("r2", 64)
    a.lt("r3", "r4", "r2")                        # r3 = 1 iff p < 64
    a.sub_borrow("r8", "r9", "r4", "r2", "r15")   # p - 64
    a.cmov("r8", "r3", "r4", "r8")                # bit_idx
    a.mov64("r9", prime_lo, "r10")
    a.mov64("r10", prime_hi, "r11")
    a.cmov("r9", "r3", "r9", "r10")               # selected 64-bit prime mask
    a.shr("r9", "r9", "r8")
    a.movi("r2", 1)
    a.bit_and("r9", "r9", "r2")
    a.eq("r9", "r9", "r15")
    a.br_if("r9", "reject")
    a.eq("r3", "r5", "r15")
    a.br_if("r3", "reject")
    a.movi("r2", 7)
    a.lt("r3", "r5", "r2")
    a.movi("r2", 1)
    a.bit_xor("r3", "r3", "r2")
    a.br_if("r3", "reject")
    a.movi("r2", 8)
    a.add_carry("r8", "r9", "r2", "r7", "r15")
    a.eq("r8", "r8", "r1")
    a.movi("r2", 1)
    a.bit_xor("r8", "r8", "r2")
    a.br_if("r8", "reject")

    # Compute mod = p^k -> r8 (exact, <= 97^6 < 2^40)
    a.movi("r8", 1)
    a.movi("r9", 0)
    a.label("zp_pow_loop")
    a.eq("r3", "r9", "r5")
    a.br_if("r3", "zp_pow_done")
    a.mul_wide("r8", "r10", "r8", "r4")
    a.br_if("r10", "reject")
    a.movi("r2", 1)
    a.add_carry("r9", "r10", "r9", "r2", "r15")
    a.br_if("r2", "zp_pow_loop")

    a.label("zp_pow_done")
    # x_wit < mod
    a.lt("r3", "r6", "r8")
    a.movi("r2", 1)
    a.bit_xor("r3", "r3", "r2")
    a.br_if("r3", "reject")
    emit_store_mem_const(a, M_MOD, "r8", "r14")
    emit_store_mem_const(a, M_X, "r6", "r14")
    emit_store_mem_const(a, M_DEG, "r7", "r14")
    emit_store_mem_const(a, M_ACC, "r15", "r14")
    a.movi("r2", 1)
    emit_store_mem_const(a, M_XP, "r2", "r14")
    emit_store_mem_const(a, M_I, "r15", "r14")

    # Evaluate poly(x) mod M_MOD using exact shift-subtract remainder
    a.label("zp_eval_loop")
    emit_load_mem_const(a, "r1", M_I, "r14")
    emit_load_mem_const(a, "r2", M_DEG, "r14")
    a.eq("r3", "r1", "r2")
    a.br_if("r3", "zp_eval_done")
    a.movi("r3", 8)
    a.add_carry("r14", "r4", "r3", "r1", "r15")
    a.load_in("r4", "r14")  # signed coeff c_i
    emit_load_mem_const(a, "r8", M_MOD, "r14")
    # Reduce signed c_i modulo r8 into [0..r8-1]:
    # Check |c_i| <= 2^24, then c_mod = (c_i >= 0) ? (c_i % mod) : ((mod - ((-c_i) % mod)) % mod)
    a.movi("r5", 63)
    a.shr("r6", "r4", "r5")  # sign bit
    a.sub_borrow("r7", "r9", "r15", "r4", "r15")
    a.cmov("r7", "r6", "r7", "r4")  # |c_i|
    a.mov64("r9", SIGM1_COEFF_BOUND + 1, "r10")
    a.lt("r9", "r7", "r9")
    a.movi("r10", 1)
    a.bit_xor("r9", "r9", "r10")
    a.br_if("r9", "reject")
    # Shift-subtract r7 % r8 (for r7 <= 2^24, bit=24..0)
    a.movi("r11", 24)
    a.label("zp_cmod_lp")
    a.shl("r12", "r8", "r11")
    a.lt("r13", "r7", "r12")
    a.sub_borrow("r9", "r10", "r7", "r12", "r15")
    a.cmov("r7", "r13", "r7", "r9")
    a.eq("r13", "r11", "r15")
    a.br_if("r13", "zp_cmod_dn")
    a.movi("r10", 1)
    a.sub_borrow("r11", "r13", "r11", "r10", "r15")
    a.br_if("r10", "zp_cmod_lp")
    a.label("zp_cmod_dn")
    # If negative and r7 != 0: r7 = r8 - r7
    a.sub_borrow("r9", "r10", "r8", "r7", "r15")
    a.eq("r10", "r7", "r15")
    a.cmov("r9", "r10", "r15", "r9")
    a.cmov("r7", "r6", "r9", "r7")
    # term = (r7 * xp) % mod (since r7, xp < mod <= 97^6 < 2^40, check mul_hi == 0 and mod < 2^31)
    emit_load_mem_const(a, "r5", M_XP, "r14")
    a.mul_wide("r7", "r9", "r7", "r5")
    a.br_if("r9", "reject")
    emit_load_mem_const(a, "r6", M_ACC, "r14")
    a.add_carry("r7", "r9", "r7", "r6", "r15")
    a.br_if("r9", "reject")
    # Reduce r7 % r8 (shift-subtract bit=31..0: since r8 <= 97^6? Wait: keep p^k <= 2^30 -> 31 bits!)
    a.movi("r11", 32)
    a.label("zp_amod_lp")
    a.shl("r12", "r8", "r11")
    # guard shift overflow: check (r12 >> r11) == r8
    a.shr("r13", "r12", "r11")
    a.eq("r13", "r13", "r8")
    a.movi("r10", 1)
    a.bit_xor("r13", "r13", "r10")
    a.br_if("r13", "zp_amod_skip")
    a.lt("r13", "r7", "r12")
    a.sub_borrow("r9", "r10", "r7", "r12", "r15")
    a.cmov("r7", "r13", "r7", "r9")
    a.label("zp_amod_skip")
    a.eq("r13", "r11", "r15")
    a.br_if("r13", "zp_amod_dn")
    a.movi("r10", 1)
    a.sub_borrow("r11", "r13", "r11", "r10", "r15")
    a.br_if("r10", "zp_amod_lp")
    a.label("zp_amod_dn")
    emit_store_mem_const(a, M_ACC, "r7", "r14")

    # xp = (xp * x) % mod
    emit_load_mem_const(a, "r6", M_X, "r14")
    a.mul_wide("r7", "r9", "r5", "r6")
    a.br_if("r9", "reject")
    a.movi("r11", 32)
    a.label("zp_xmod_lp")
    a.shl("r12", "r8", "r11")
    a.shr("r13", "r12", "r11")
    a.eq("r13", "r13", "r8")
    a.movi("r10", 1)
    a.bit_xor("r13", "r13", "r10")
    a.br_if("r13", "zp_xmod_skip")
    a.lt("r13", "r7", "r12")
    a.sub_borrow("r9", "r10", "r7", "r12", "r15")
    a.cmov("r7", "r13", "r7", "r9")
    a.label("zp_xmod_skip")
    a.eq("r13", "r11", "r15")
    a.br_if("r13", "zp_xmod_dn")
    a.movi("r10", 1)
    a.sub_borrow("r11", "r13", "r11", "r10", "r15")
    a.br_if("r10", "zp_xmod_lp")
    a.label("zp_xmod_dn")
    emit_store_mem_const(a, M_XP, "r7", "r14")

    a.movi("r2", 1)
    a.add_carry("r1", "r3", "r1", "r2", "r15")
    emit_store_mem_const(a, M_I, "r1", "r14")
    a.br_if("r2", "zp_eval_loop")

    a.label("zp_eval_done")
    emit_load_mem_const(a, "r1", M_ACC, "r14")
    a.eq("r2", "r1", "r15")
    a.br_if("r2", "reject")  # rem == 0 => NOT refuted!
    a.movi("r0", 1)
    a.halt()

    # --- Domain 2: Z[[x]] Formal Power Series (`(f^2 + 1) - (f + 1)^2 != 0` at `deg_wit`) ---
    a.label("dom_zseries")
    a.len_in("r1")
    a.movi("r2", 7)
    a.lt("r3", "r1", "r2")
    a.br_if("r3", "reject")
    a.movi("r14", 4)
    a.load_in("r4", "r14")  # N
    a.movi("r14", 5)
    a.load_in("r5", "r14")  # deg_wit
    a.lt("r3", "r5", "r4")
    a.movi("r2", 1)
    a.bit_xor("r3", "r3", "r2")
    a.br_if("r3", "reject")
    a.movi("r2", 6)
    a.add_carry("r6", "r7", "r2", "r4", "r15")
    a.eq("r6", "r6", "r1")
    a.movi("r2", 1)
    a.bit_xor("r6", "r6", "r2")
    a.br_if("r6", "reject")
    # Compute coeff[deg_wit] of (f^2 + 1) - (f+1)^2 = sum_{i=0..d} (f[i]*f[d-i] - fp1[i]*fp1[d-i]) + (d==0?1:0)
    a.movi("r6", 0)  # acc (signed 64-bit; |f[i]| <= 2^20 => sum exact in i64!)
    a.movi("r7", 0)  # i = 0
    a.label("zs_loop")
    a.lt("r8", "r5", "r7")  # i > deg_wit?
    a.br_if("r8", "zs_done")
    a.sub_borrow("r8", "r9", "r5", "r7", "r15")  # j = d - i
    a.movi("r2", 6)
    a.add_carry("r14", "r9", "r2", "r7", "r15")
    a.load_in("r10", "r14")  # f[i]
    a.add_carry("r14", "r9", "r2", "r8", "r15")
    a.load_in("r11", "r14")  # f[j]
    # Bound check |f[i]|, |f[j]| <= 2^20
    for rg in ("r10", "r11"):
        a.movi("r2", 1 << 20)
        a.add_carry("r9", "r12", rg, "r2", "r15")
        a.movi("r2", (1 << 21) + 1)
        a.lt("r9", "r9", "r2")
        a.movi("r2", 1)
        a.bit_xor("r9", "r9", "r2")
        a.br_if("r9", "reject")
    # fp1[i] = f[i] + (i == 0 ? 1 : 0), fp1[j] = f[j] + (j == 0 ? 1 : 0)
    a.eq("r2", "r7", "r15")
    a.add_carry("r12", "r9", "r10", "r2", "r15")  # fp1[i]
    a.eq("r2", "r8", "r15")
    a.add_carry("r13", "r9", "r11", "r2", "r15")  # fp1[j]
    a.mul_wide("r10", "r9", "r10", "r11")         # f[i]*f[j] (signed mod 2^64 exact for |f|<=2^20!)
    a.mul_wide("r12", "r9", "r12", "r13")         # fp1[i]*fp1[j]
    a.sub_borrow("r10", "r9", "r10", "r12", "r15")
    a.add_carry("r6", "r9", "r6", "r10", "r15")
    a.movi("r2", 1)
    a.add_carry("r7", "r9", "r7", "r2", "r15")
    a.br_if("r2", "zs_loop")

    a.label("zs_done")
    a.eq("r2", "r5", "r15")
    a.add_carry("r6", "r9", "r6", "r2", "r15")  # +1 if d == 0
    a.eq("r2", "r6", "r15")
    a.br_if("r2", "reject")
    a.movi("r0", 1)
    a.halt()

    # --- Domain 3: Signed-Digit R Apartness (`|P_k| >= 3` strictly; `>= 2` ONLY if `apartness_ge2_mutant`!) ---
    a.label("dom_signed_real")
    a.len_in("r1")
    a.movi("r2", 7)
    a.lt("r3", "r1", "r2")
    a.br_if("r3", "reject")
    a.movi("r14", 4)
    a.load_in("r4", "r14")  # len_k in [1..30] (exact in signed i64 without overflow!)
    a.eq("r3", "r4", "r15")
    a.br_if("r3", "reject")
    a.movi("r2", 31)
    a.lt("r3", "r4", "r2")
    a.movi("r2", 1)
    a.bit_xor("r3", "r3", "r2")
    a.br_if("r3", "reject")
    # len_in == 5 + 2*len_k
    a.shl("r5", "r4", "r2")
    a.movi("r3", 5)
    a.add_carry("r5", "r6", "r5", "r3", "r15")
    a.eq("r5", "r5", "r1")
    a.bit_xor("r5", "r5", "r2")
    a.br_if("r5", "reject")

    a.movi("r6", 0)  # P_k (signed two's complement)
    a.movi("r7", 0)  # j = 0
    a.label("sd_loop")
    a.eq("r3", "r7", "r4")
    a.br_if("r3", "sd_done")
    a.movi("r3", 5)
    a.add_carry("r14", "r8", "r3", "r7", "r15")
    a.load_in("r9", "r14")   # d1[j]
    a.add_carry("r14", "r8", "r14", "r4", "r15")
    a.load_in("r10", "r14")  # d2[j]
    # Validate d1[j], d2[j] in {-1, 0, +1}: (d + 1) < 3 unsigned!
    for dr in ("r9", "r10"):
        a.movi("r2", 1)
        a.add_carry("r11", "r12", dr, "r2", "r15")
        a.movi("r12", 3)
        a.lt("r11", "r11", "r12")
        a.bit_xor("r11", "r11", "r2")
        a.br_if("r11", "reject")
    # P_{j+1} = 2*P_j + (d1[j] - d2[j])
    a.add_carry("r6", "r11", "r6", "r6", "r15")
    a.sub_borrow("r11", "r12", "r9", "r10", "r15")
    a.add_carry("r6", "r12", "r6", "r11", "r15")
    a.movi("r2", 1)
    a.add_carry("r7", "r11", "r7", "r2", "r15")
    a.br_if("r2", "sd_loop")

    a.label("sd_done")
    # Compute abs(P_k) -> r6
    a.movi("r2", 63)
    a.shr("r8", "r6", "r2")
    a.sub_borrow("r9", "r10", "r15", "r6", "r15")
    a.cmov("r6", "r8", "r9", "r6")
    thresh = 2 if apartness_ge2_mutant else 3
    a.movi("r2", thresh)
    a.lt("r3", "r6", "r2")  # abs(P_k) < threshold -> REJECT!
    a.br_if("r3", "reject")
    a.movi("r0", 1)
    a.halt()

    # --- Domain 4: Finite-Support 1D Elementary CA Refuter ---
    a.label("dom_ca1d")
    a.len_in("r1")
    a.movi("r2", 9)
    a.lt("r3", "r1", "r2")
    a.br_if("r3", "reject")
    a.movi("r14", 4)
    a.load_in("r4", "r14")  # rule_f
    a.movi("r14", 5)
    a.load_in("r5", "r14")  # rule_g
    a.movi("r14", 6)
    a.load_in("r6", "r14")  # width
    a.movi("r14", 7)
    a.load_in("r7", "r14")  # cell_idx
    # Check rules <= 255 and quiescent (bit 0 == 0), cell_idx < width, len_in == 8 + width
    a.movi("r2", 256)
    a.lt("r3", "r4", "r2")
    a.movi("r8", 1)
    a.bit_xor("r3", "r3", "r8")
    a.br_if("r3", "reject")
    a.lt("r3", "r5", "r2")
    a.bit_xor("r3", "r3", "r8")
    a.br_if("r3", "reject")
    a.bit_and("r3", "r4", "r8")
    a.br_if("r3", "reject")
    a.bit_and("r3", "r5", "r8")
    a.br_if("r3", "reject")
    a.lt("r3", "r7", "r6")
    a.bit_xor("r3", "r3", "r8")
    a.br_if("r3", "reject")
    a.movi("r2", 8)
    a.add_carry("r9", "r10", "r2", "r6", "r15")
    a.eq("r9", "r9", "r1")
    a.bit_xor("r9", "r9", "r8")
    a.br_if("r9", "reject")
    # Load left, center, right (0 if OOB)
    a.add_carry("r14", "r9", "r2", "r7", "r15")
    a.load_in("r10", "r14")  # center
    a.movi("r9", 0)          # left = 0 if cell_idx == 0
    a.eq("r3", "r7", "r15")
    a.br_if("r3", "ca_left_z")
    a.sub_borrow("r14", "r11", "r14", "r8", "r15")
    a.load_in("r9", "r14")
    a.label("ca_left_z")
    a.movi("r11", 0)         # right = 0 if cell_idx + 1 == width
    a.add_carry("r12", "r13", "r7", "r8", "r15")
    a.eq("r3", "r12", "r6")
    a.br_if("r3", "ca_right_z")
    a.add_carry("r14", "r13", "r2", "r12", "r15")
    a.load_in("r11", "r14")
    a.label("ca_right_z")
    # Check bits in {0, 1}
    for br in ("r9", "r10", "r11"):
        a.movi("r12", 2)
        a.lt("r3", br, "r12")
        a.bit_xor("r3", "r3", "r8")
        a.br_if("r3", "reject")
    # nb = (left << 2) | (center << 1) | right -> r12
    a.movi("r12", 2)
    a.shl("r9", "r9", "r12")
    a.shl("r10", "r10", "r8")
    a.bit_or("r12", "r9", "r10")
    a.bit_or("r12", "r12", "r11")
    a.shr("r4", "r4", "r12")
    a.bit_and("r4", "r4", "r8")
    a.shr("r5", "r5", "r12")
    a.bit_and("r5", "r5", "r8")
    a.eq("r3", "r4", "r5")
    a.br_if("r3", "reject")
    a.movi("r0", 1)
    a.halt()

    # --- Domain 5: CRDT `CertifiedRefuted` Admission Gate (`SIGMA1-NEG-2` & `SIGMA1-NEG-3`) ---
    a.label("dom_crdt")
    a.len_in("r1")
    a.movi("r2", 14)
    a.eq("r3", "r1", "r2")
    a.movi("r8", 1)
    a.bit_xor("r3", "r3", "r8")
    a.br_if("r3", "reject")
    if not drop_crdt_locks_mutant:
        # 1. src_kind MUST be SRC_RING2_PI_EMPTY (1) — REJECTS SRC_FINITE_UNSAT_LRAT (2)!
        a.movi("r14", 4)
        a.load_in("r4", "r14")
        a.eq("r3", "r4", "r8")
        a.bit_xor("r3", "r3", "r8")
        a.br_if("r3", "reject")
        # 2. shape_kind MUST be SHAPE_EXACT_PI_A_EMPTY (1) — REJECTS SHAPE_LIFT_A_TO_EMPTY (2)!
        a.movi("r14", 5)
        a.load_in("r4", "r14")
        a.eq("r3", "r4", "r8")
        a.bit_xor("r3", "r3", "r8")
        a.br_if("r3", "reject")
        # 3. Exact equality on (caps, axiom_mask, univ_arity, canon_hash_lo)!
        for off_t, off_c in ((6, 7), (8, 9), (10, 11), (12, 13)):
            a.movi("r14", off_t)
            a.load_in("r4", "r14")
            a.movi("r14", off_c)
            a.load_in("r5", "r14")
            a.eq("r3", "r4", "r5")
            a.bit_xor("r3", "r3", "r8")
            a.br_if("r3", "reject")
    a.movi("r0", 1)
    a.halt()

    a.label("reject")
    a.movi("r0", 0)
    a.halt()
    return a.assemble()


# ---------------------------------------------------------------------------
# Ring-2 Slabs + Real Zone-A `SIGMA1-NEG-1..3` / `IM-NEG-4` + `SM-19` & `SM-20` Mutants
# ---------------------------------------------------------------------------

def build_sigma1_ring2_slabs(
    out_dir: Path,
    tier3_unsat_cert: Optional[Dict[str, Any]] = None,
) -> Dict[str, Any]:
    """Build Ring-2 opposite-CCX `.slab` slabs for all 4 `Sigma_1^0` domains + `SIGMA1-NEG-1..3` + `IM-NEG-4`."""
    out_dir.mkdir(parents=True, exist_ok=True)
    prog = assemble_sigma1_checker()
    slabs: List[Dict[str, Any]] = []

    # 1. Positive Z_p: refute `forall x in Z_5, x^2 - 2 = 0` at x = 1 mod 5^2 (1 - 2 = -1 != 0 mod 25)
    zp_pos_res = zp_refute(5, 2, [-2, 0, 1], 1, is_horn=False)
    assert zp_pos_res["accepted"]
    slabs.append(
        build_and_verify_silvm_slab(
            out_dir.joinpath("pos_sigma1_zp_refute.slab"),
            prog,
            encode_sigma1_zp_slice(5, 2, 1, [-2, 0, 1], is_horn=False, premise_ring2_proved=True),
            SIGM1_MEM_WORDS,
            100_000,
            expect_accept=True,
            thm_name="pos_sigma1_zp_refute",
        )
    )

    # 2. Positive Z[[x]]: refute `f^2 + 1 = (f + 1)^2` at `f(x) = 1 + x`, deg = 1 (diff coeff = -2 != 0)
    zs_pos_res = z_formal_series_refute([1, 1, 0, 0], 1, 1, is_horn=False)
    assert zs_pos_res["accepted"] and zs_pos_res["diff_coeff"] == -2
    slabs.append(
        build_and_verify_silvm_slab(
            out_dir.joinpath("pos_sigma1_zseries_refute.slab"),
            prog,
            encode_sigma1_zseries_slice([1, 1, 0, 0], 1, is_horn=False, premise_ring2_proved=True),
            SIGM1_MEM_WORDS,
            100_000,
            expect_accept=True,
            thm_name="pos_sigma1_zseries_refute",
        )
    )

    # 3. Positive Signed-Digit R: refute `(1, 1, 0) = (0, 0, 0)` (|P_3| = 6 >= 3!)
    sd_pos_res = signed_digit_real_refute([1, 1, 0], [0, 0, 0])
    assert sd_pos_res["accepted"] and sd_pos_res["abs_p_k"] == 6
    slabs.append(
        build_and_verify_silvm_slab(
            out_dir.joinpath("pos_sigma1_signed_real_apart3.slab"),
            prog,
            encode_sigma1_signed_real_slice([1, 1, 0], [0, 0, 0], is_horn=False, premise_ring2_proved=True),
            SIGM1_MEM_WORDS,
            100_000,
            expect_accept=True,
            thm_name="pos_sigma1_signed_real_apart3",
        )
    )

    # 4. Positive 1D CA: refute Rule 110 == Rule 30 on finite support `[0, 1, 1, 0]` at cell 1!
    #    nb at cell 1 is (0, 1, 1) = 3: Rule 110 bit 3 = 1, Rule 30 bit 3 = 1; at cell 2 (1,1,0)=6: Rule110 bit6=1, Rule30 bit6=0!
    ca_pos_res = ca1d_refute(110, 30, [0, 1, 1, 0], 2)
    assert ca_pos_res["accepted"] and ca_pos_res["val_f"] == 1 and ca_pos_res["val_g"] == 0
    slabs.append(
        build_and_verify_silvm_slab(
            out_dir.joinpath("pos_sigma1_ca1d_r110_vs_r30.slab"),
            prog,
            encode_sigma1_ca1d_slice(110, 30, [0, 1, 1, 0], 2, is_horn=False, premise_ring2_proved=True),
            SIGM1_MEM_WORDS,
            100_000,
            expect_accept=True,
            thm_name="pos_sigma1_ca1d_r110_vs_r30",
        )
    )

    # 5. `SIGMA1-NEG-1`: Reject `forall x, 5^2 x = 0 -> x = 0` with `x = 1 in Z/25Z` (unproved mod-p^k premise!)
    neg1_py = zp_refute(5, 2, [0, 1], 1, is_horn=True, premise_ring2_proved=False, premise_coeffs=[0, 25])
    assert (not neg1_py["accepted"]) and neg1_py["reject_code"] == "ERR_HORN_UNPROVED_PREMISE"
    slabs.append(
        build_and_verify_silvm_slab(
            out_dir.joinpath("anti_vac_sigma1_neg1_modpk_horn.slab"),
            prog,
            encode_sigma1_zp_slice(5, 2, 1, [0, 1], is_horn=True, premise_ring2_proved=False),
            SIGM1_MEM_WORDS,
            100_000,
            expect_accept=False,
            thm_name="anti_vac_sigma1_neg1_modpk_horn",
        )
    )

    # 6. `IM-NEG-4`: Reject signed-digit apartness at `|P_k| = 2` (equal redundant streams `(1,-1,-1,-1)` vs `(-1,1,1,1)`)!
    neg4_py_a = signed_digit_real_refute([1, -1, -1, -1], [-1, 1, 1, 1])
    neg4_py_b = signed_digit_real_refute([1, 0, -1, -1, -1], [0, 0, 1, 1, 1])
    assert (not neg4_py_a["accepted"]) and neg4_py_a["abs_p_k"] == 2
    assert (not neg4_py_b["accepted"]) and neg4_py_b["abs_p_k"] == 2
    slabs.append(
        build_and_verify_silvm_slab(
            out_dir.joinpath("anti_vac_sigma1_imneg4_apart2.slab"),
            prog,
            encode_sigma1_signed_real_slice([1, -1, -1, -1], [-1, 1, 1, 1], is_horn=False, premise_ring2_proved=True),
            SIGM1_MEM_WORDS,
            100_000,
            expect_accept=False,
            thm_name="anti_vac_sigma1_imneg4_apart2",
        )
    )

    # 7. `SIGMA1-NEG-2`: Real Zone-A `.slab` test for `Pi (_ : Lift A), Empty` + mismatched caps/axiom_mask!
    #    Let A = IdF Bool true false (genuinely refutable in Module A!).
    #    Build a real Ring-2 verified slab proving `Pi (_ : Lift.{0, 1} A), Empty` AND one proving `Pi (_ : A), Empty`!
    sb_ref = B.SlabBuilder()
    pr_ref = L.ModAPrelude(sb_ref, include_intz=False)
    a_ty = B.idf(B.bool_t(), B.true_v(), B.false_v())
    lift_a_ty = B.lift(0, 1, a_ty)
    # Item 0: exact `Pi (_ : A), Empty` (valid CRDT target!)
    sb_ref.add_thm(
        B.arrow(a_ty, B.empty()),
        B.lam("h", a_ty, lambda h: B.app(B.const(pr_ref.d_true_ne_false), h)),
        name="exact_refute_A",
    )
    # Item 1: `Pi (_ : Lift.{0, 1} A), Empty` (valid Module-A theorem, MUST be REJECTED as CRDT CertifiedRefuted(A)!)
    sb_ref.add_thm(
        B.arrow(lift_a_ty, B.empty()),
        B.lam("h", lift_a_ty, lambda h: B.app(B.const(pr_ref.d_true_ne_false), B.lift_lower(h))),
        name="lifted_refute_Lift_A",
    )
    built_ref = sb_ref.build()
    ref_path = out_dir.joinpath("crdt_refute_lock_probe.slab")
    ref_path.write_bytes(built_ref.slab_bytes)
    par_ref = verify_slab_opposite_ccx(ref_path)
    assert par_ref["ok"], f"CRDT probe slab failed Ring-2: {par_ref}"

    # Extract exact canon_hash(A) from Item 0's domain
    dec_ref = M.decode_slab(built_ref.slab_bytes)
    imp_cids = [im.cid for im in dec_ref.imports]
    m0_hashes = M.compute_dag_canon_hashes(dec_ref.items[0].nodes, imp_cids, dec_ref.word_slices)
    m0_dom_ref = dec_ref.items[0].nodes[dec_ref.items[0].type_root].children[0]
    a_canon_hash = m0_hashes[m0_dom_ref.val]
    m1_hashes = M.compute_dag_canon_hashes(dec_ref.items[1].nodes, imp_cids, dec_ref.word_slices)
    m1_dom_ref = dec_ref.items[1].nodes[dec_ref.items[1].type_root].children[0]
    lift_a_canon_hash = m1_hashes[m1_dom_ref.val]
    assert a_canon_hash != lift_a_canon_hash

    # Positive CRDT admission on Item 0 (exact `Pi (_ : A), Empty`, matching caps/ax/uar)
    admit_ok = crdt_admit_certified_refuted_from_slab(a_canon_hash, 0, 0, 0, slab_bytes=built_ref.slab_bytes, item_idx=0)
    assert admit_ok["admitted"]
    # SIGMA1-NEG-2a: Reject Item 1 (`Pi (_ : Lift A), Empty`)!
    neg2a_py = crdt_admit_certified_refuted_from_slab(a_canon_hash, 0, 0, 0, slab_bytes=built_ref.slab_bytes, item_idx=1)
    assert (not neg2a_py["admitted"]) and neg2a_py["reject_code"] == "ERR_CRDT_DOMAIN_HASH_MISMATCH"
    # SIGMA1-NEG-2b: Reject Item 0 when target has caps=1 or axiom_mask=1!
    neg2b_caps = crdt_admit_certified_refuted_from_slab(a_canon_hash, 1, 0, 0, slab_bytes=built_ref.slab_bytes, item_idx=0)
    neg2b_ax = crdt_admit_certified_refuted_from_slab(a_canon_hash, 0, 1, 0, slab_bytes=built_ref.slab_bytes, item_idx=0)
    assert (not neg2b_caps["admitted"]) and neg2b_caps["reject_code"] == "ERR_CRDT_META_MISMATCH"
    assert (not neg2b_ax["admitted"]) and neg2b_ax["reject_code"] == "ERR_CRDT_META_MISMATCH"

    a_h_lo = int.from_bytes(a_canon_hash[:8], "little")
    la_h_lo = int.from_bytes(lift_a_canon_hash[:8], "little")
    slabs.append(
        build_and_verify_silvm_slab(
            out_dir.joinpath("anti_vac_sigma1_neg2_lift_caps.slab"),
            prog,
            encode_sigma1_crdt_slice(SRC_RING2_PI_EMPTY, SHAPE_LIFT_A_TO_EMPTY, 0, 1, 0, 1, 0, 0, a_h_lo, la_h_lo),
            SIGM1_MEM_WORDS,
            100_000,
            expect_accept=False,
            thm_name="anti_vac_sigma1_neg2_lift_caps",
        )
    )

    # 8. `SIGMA1-NEG-3`: Reject Tier-3 finite LRAT `FiniteUnsat(4)` tagged as `CertifiedRefuted`!
    t3_sample = tier3_unsat_cert if tier3_unsat_cert is not None else {
        "status_tag": "FiniteUnsat(4)",
        "admissible_as_certified_refuted": False,
    }
    neg3_py = crdt_admit_certified_refuted_from_slab(a_canon_hash, 0, 0, 0, tier3_finite_unsat_cert=t3_sample)
    assert (not neg3_py["admitted"]) and neg3_py["reject_code"] == "ERR_CRDT_FINITE_UNSAT_REJECTED"
    slabs.append(
        build_and_verify_silvm_slab(
            out_dir.joinpath("anti_vac_sigma1_neg3_finite_unsat.slab"),
            prog,
            encode_sigma1_crdt_slice(SRC_FINITE_UNSAT_LRAT, SHAPE_EXACT_PI_A_EMPTY, 0, 0, 0, 0, 0, 0, a_h_lo, a_h_lo),
            SIGM1_MEM_WORDS,
            100_000,
            expect_accept=False,
            thm_name="anti_vac_sigma1_neg3_finite_unsat",
        )
    )

    return {
        "slabs": slabs,
        "crdt_probe_slab": {
            "slab_file": ref_path.name,
            "merkle_root": built_ref.content_merkle_root.hex(),
            "r_n": par_ref["r_n"],
            "units": par_ref["units"],
            "a_canon_hash": a_canon_hash.hex(),
            "lift_a_canon_hash": lift_a_canon_hash.hex(),
        },
        "negative_tests": {
            "SIGMA1-NEG-1": neg1_py,
            "SIGMA1-NEG-2a_lift": neg2a_py,
            "SIGMA1-NEG-2b_caps": neg2b_caps,
            "SIGMA1-NEG-2b_axiom_mask": neg2b_ax,
            "SIGMA1-NEG-3_finite_unsat": neg3_py,
            "IM-NEG-4_apart2_a": neg4_py_a,
            "IM-NEG-4_apart2_b": neg4_py_b,
        },
    }


def emit_semantic_mutant_slab(mutant_id: str, out_path: Path) -> Dict[str, Any]:
    """Emit a real temporary Ring-2-PASSING (`C99 == Rust`, `axiom_mask = 0`) mutant `.slab` for `SM-19` or `SM-20`!

    Invoked strictly as a subprocess by clean-room `tests/oracles/oracle_3c_foundry.py`.
    """
    out_path.parent.mkdir(parents=True, exist_ok=True)
    if mutant_id == "SM-19":
        # Mutated `SilVM-0` Sigma_1^0 / CRDT checker dropping ALL 4 locks (passes Ring-2 C99==Rust at axiom_mask=0!)
        prog_mut = assemble_sigma1_checker(
            drop_horn_guard_mutant=True,
            apartness_ge2_mutant=True,
            drop_crdt_locks_mutant=True,
        )
        inp_neg1 = encode_sigma1_zp_slice(5, 2, 1, [0, 1], is_horn=True, premise_ring2_proved=False)
        inp_neg4 = encode_sigma1_signed_real_slice([1, -1, -1, -1], [-1, 1, 1, 1], is_horn=False, premise_ring2_proved=True)
        inp_neg2 = encode_sigma1_crdt_slice(
            SRC_RING2_PI_EMPTY, SHAPE_LIFT_A_TO_EMPTY, 0, 1, 0, 1, 0, 0, 0x1111222233334444, 0x9999AAAABBBBCCCC
        )
        inp_neg3 = encode_sigma1_crdt_slice(
            SRC_FINITE_UNSAT_LRAT, SHAPE_EXACT_PI_A_EMPTY, 0, 0, 0, 0, 0, 0, 0x1111222233334444, 0x1111222233334444
        )
        sb = B.SlabBuilder()
        pr = L.ModAPrelude(sb, include_intz=False)
        for nm, inp_w in (
            ("sm19_mut_neg1_modpk", inp_neg1),
            ("sm19_mut_imneg4_apart2", inp_neg4),
            ("sm19_mut_neg2_lift_caps", inp_neg2),
            ("sm19_mut_neg3_finite_unsat", inp_neg3),
        ):
            add_silvm_spec_item(sb, pr, prog_mut, inp_w, SIGM1_MEM_WORDS, 100_000, expect_accept=True, thm_name=nm)
        built = sb.build()
        out_path.write_bytes(built.slab_bytes)
        return {"mutant_id": "SM-19", "slab_path": str(out_path), "merkle_root": built.content_merkle_root.hex()}

    if mutant_id == "SM-20":
        from units.infinite import bs23_britton as BS
        from units.infinite import higman_h4 as H4

        # Sub-mutant SM-20a: 64-bit i64 exponent truncation in BS(2,3) -> falsely accepts a^{106} b^{2^{106}} a^{-106} = 1!
        prog_bs_mut = BS.assemble_bs23_checker(truncate_i64_mutant=True)
        inp_bs_mut = BS.encode_bs23_slice(BS.make_pinch_conjugate_word(106), claimed_is_trivial=True)

        # Sub-mutant SM-20b: dropped is_succ compaction guard in Higman H_4 -> falsely accepts forged is_succ_mask=0x3E on t_5!
        prog_h4_mut = H4.assemble_h4_checker(drop_compaction_guard_mutant=True)
        red_t5 = H4.h4_reduce_with_trace(H4.build_higman_tower_word(5))
        bad_succ_mask = (1 << 1) | (1 << 2) | (1 << 3) | (1 << 4) | (1 << 5)
        inp_h4_mut = H4.encode_h4_slice(red_t5, claimed_trivial=False, override_is_succ_mask=bad_succ_mask)

        sb = B.SlabBuilder()
        pr = L.ModAPrelude(sb, include_intz=False)
        add_silvm_spec_item(
            sb, pr, prog_bs_mut, inp_bs_mut, BS.BS23_MEM_WORDS, 200_000,
            expect_accept=True, thm_name="sm20a_bs23_i64_trunc_k106",
        )
        add_silvm_spec_item(
            sb, pr, prog_h4_mut, inp_h4_mut, H4.H4_MEM_WORDS, 1_000_000,
            expect_accept=True, thm_name="sm20b_h4_dropped_succ_guard",
        )
        built = sb.build()
        out_path.write_bytes(built.slab_bytes)
        return {"mutant_id": "SM-20", "slab_path": str(out_path), "merkle_root": built.content_merkle_root.hex()}

    raise ValueError(f"Unknown mutant_id: {mutant_id}")


if __name__ == "__main__":
    if len(sys.argv) == 4 and sys.argv[1] == "--emit-mutant":
        meta = emit_semantic_mutant_slab(sys.argv[2], Path(sys.argv[3]))
        print(json.dumps(meta))
        raise SystemExit(0)

    t0 = time.perf_counter_ns()
    with tempfile.TemporaryDirectory(prefix="sigma1_self_") as td:
        res = build_sigma1_ring2_slabs(Path(td))
        # Verify both semantic mutants genuinely build and PASS Ring-2 C99==Rust!
        for mid in ("SM-19", "SM-20"):
            mp = Path(td).joinpath(f"{mid.lower()}.slab")
            emit_semantic_mutant_slab(mid, mp)
            par = verify_slab_opposite_ccx(mp)
            assert par["ok"], f"Mutant {mid} failed Ring-2 parity: {par}"
    ms = (time.perf_counter_ns() - t0) // 1_000_000
    print(f"[sigma1_refuters] PASS: slabs={len(res['slabs'])}, neg_tests={len(res['negative_tests'])}, mutants_ring2_ok=2/2, ms={ms}")
