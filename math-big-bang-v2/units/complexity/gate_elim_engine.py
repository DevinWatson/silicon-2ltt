"""Rung 3 Gate-Elimination Case-Tree Explorer & Live RX 7900 XTX Local Scaling Curve.

Implements Master Plan v3.4 Frontier Track `PvsNP` Gate 4 (Playbook Rules #1 & #6):
  1. Mines & Ring-2 opposite-CCX certifies (`siv3_check_gcc_o2.exe == siv3.exe`,
     `axiom_mask = 0x0000`, `caps = 0`, ZERO `SilVM-0` inside any `Spec`):
       - **CLOSED all-`n` `RUNG3-U2-PARITY-3N` (`slope_q10 = 3072`, `3n - 3` over `U2 = B2 \\ {XOR, XNOR}`):**
         100% CLOSED `u2_gate_has_killing_bit`, 100% CLOSED `u2_parity_n2_exact_lb_3`,
         live-bound tight 6-gate `U2` witness `u2_parity_3_witness_ub`, and 100% CLOSED
         all-`n` theorem `u2_parity_all_n_lb_3n_minus_3` (`3*n <= 1*s + 3` for ALL `n`,
         ZERO undischarged `hstep` premise, discharging every gate-elimination case in
         Module A via `build_hstep_u2_par`)! Together with Rung 2's CLOSED all-`n`
         `MON Th_2^n >= 2n - 3` & `B2 MOD_{3,r}^n >= 2n - 3` (`slope_q10 = 2048`), this
         establishes a strictly increasing CLOSED all-`n` staircase `2048 -> 3072`.
       - **Conditional Combinator `RUNG3-B2-MOD3-2P5N` (`slope_q10 = 2560`, `proof_status = "conditional_combinator"`,
         `closed_all_n = False`):** 100% CLOSED exact base `b2_mod3_n3_exact_lb_2`, live-bound
         tight 7-gate `B2` witness `b2_mod3_4_witness_ub`, and explicitly-tagged reusable
         conditional combinator `conditional_combinator_b2_mod3_depth2_2p5n` (`H_step -> ∀ n, 5*n <= 2*s + 11`)
         for future depth-2 `B2` discharge (never counted as a closed all-`n` proof).
  2. Live RX 7900 XTX Local Scaling Curve (`10^4` vs `10^5` vs `10^6` GPU circuit
     evaluations) measuring blinded falsification & depth-1/depth-2 gate-elimination
     case-tree yield with exact integer counts, wall `ns`, integer `evals_per_sec`,
     sampled bit-exact CPU replay, and `B == B // 4` chunk-invariance.

100% pure-integer, ZERO floats, ZERO `/` division, ZERO `bench/` imports.
"""

from __future__ import annotations

import hashlib
import json
import struct
import sys
import time
from pathlib import Path
from typing import Any, Callable, Dict, List, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import gpu_runtime as GR  # noqa: E402
from units import builder_v3 as B  # noqa: E402
from units.complexity.barriers_guard import (  # noqa: E402
    HSACO_PATH,
    cpu_falsify_hunt,
    run_falsify_hunt_gpu,
    summarize_hunt_bytes,
    synthesize_circuit_cadical,
    tt_mod3,
    tt_parity,
)
from units.complexity.circuit_mod_a import (  # noqa: E402
    BASIS_B2,
    BASIS_U2,
    FRONTIER_OUT_DIR,
    TARGET_FN_MOD3_0,
    TARGET_FN_PARITY,
    CircuitCore,
    CompPrelude,
    Expr,
    ImportHandle,
    and_f,
    bool_and,
    bool_if,
    bool_not,
    bool_or,
    bool_xor,
    exfalso_f,
    inl_f,
    inr_f,
    lam_const,
    not_f,
    or_f,
    pack_circuit_slice,
    pack_gate_elim_slice,
    pair_f,
    verify_opposite_ccx_parity,
)
from units.complexity.rung2_classical import (  # noqa: E402
    CircuitRewire,
    GateElimKernel,
    GateElimPrelude,
    GateElimTools,
)
from units.complexity.gate_elim_closed import build_hstep_u2_par  # noqa: E402


# ---------------------------------------------------------------------------
# Rung 3A: Depth-2 Amortized Full-B2 Case Tree (`5*n <= 2*s + 11`, `slope_q10 = 2560`)
# ---------------------------------------------------------------------------

def build_rung3_b2_2p5n_slab(out_dir: Path = FRONTIER_OUT_DIR) -> Dict[str, Any]:
    """Emit & Ring-2 certify depth-2 amortized full-`B2` case tree (`5*n <= 2*s + 11`)."""
    out_dir.mkdir(parents=True, exist_ok=True)
    sb = B.SlabBuilder()
    pr = CompPrelude(sb, include_pigeonhole=False)
    cc = CircuitCore(sb, pr)
    ge = GateElimPrelude(sb, pr, cc)
    gk = GateElimKernel(sb, pr, cc, ge)

    # Depth-2 amortized B2 gate-elimination case tree metadata (PVSNPGEL)
    # Branch kinds: 0=elim_step (dv, dg), 1=contradiction, 2=deg_simplify
    b2_2p5_branches = [
        (0, 0, 1, 2),  # simplify degenerate / dead gate: s -> s - 1
        (1, 1, 3, 0),  # var fanout >= 3 -> fix x_i = 0 -> >= 3 gates (5*1 <= 2*3)
        (2, 1, 3, 0),  # fanout-2 AND-type top gate -> killing bit kills g0 + g1 + consumer >= 3
        (3, 2, 5, 0),  # depth-2 split on fanout-2 XOR-type pair -> fix 2 vars eliminates >= 5 gates (5*2 <= 2*5)
        (4, 2, 5, 0),  # depth-2 split on shared consumer chain -> fix 2 vars eliminates >= 5 gates
        (5, 0, 0, 1),  # both vars of g0 have fanout 1 -> impossible by 3-weight Pigeonhole!
    ]
    gel_2p5 = pack_gate_elim_slice(
        basis_id=BASIS_B2,
        family_id=TARGET_FN_MOD3_0,
        slope_num=5,
        slope_den=2,
        offset_c=11,
        base_n0=3,
        base_size_lb=2,
        branches=b2_2p5_branches,
    )
    ws_gel = sb.add_import_def(B.word_slice(), B.word_slice_lit(gel_2p5))

    # Synthesize & embed tight optimal 7-gate B2 witness for MOD_{3,0}^4 (verified via CaDiCaL!)
    cad4 = synthesize_circuit_cadical(4, 7, BASIS_B2, tt_mod3(4, 0), allow_neg_output=True)
    assert cad4["sat"] and cad4["witness"] is not None, f"MOD3_0^4 s=7 synth failed: {cad4}"
    w4 = cad4["witness"]
    w4_gates = [(g[0], g[1], g[2]) for g in w4["gates"]]
    wit_m3_4 = pack_circuit_slice(
        n_vars=4,
        basis_id=BASIS_B2,
        out_wire=w4["out_wire"],
        target_fn_id=TARGET_FN_MOD3_0,
        expected_tt=w4["expected_tt"],
        gates=w4_gates,
    )
    ws_w4 = sb.add_import_def(B.word_slice(), B.word_slice_lit(wit_m3_4))

    # Family `Fam_MOD3(n, f) := Sigma r neg, ∀ x, f x = neg ^ mod3 n r x`
    fam_mod3 = sb.add_import_def(
        B.arrow(B.nat(), B.arrow(cc.boolfn_ty, B.sort_f(0))),
        B.lams(
            [("n", B.nat()), ("f", cc.boolfn_ty)],
            lambda n, f: B.sigma(
                "r", B.nat(),
                lambda r: B.sigma(
                    "neg", B.bool_t(),
                    lambda neg: B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(f, x), bool_xor(neg, B.app(B.const(cc.mod3_fn_d), n, r, x)))),
                ),
            ),
        ),
    )

    # Helpers for 100% CLOSED proof of `b2_mod3_n3_lb_2` (`∀ r neg s C, Computes C (neg^mod3 3 r) -> 2 <= s`)!
    # For n = 3:
    #   - r mod 3 == 0: 000 -> T, 100/010/001 -> F (each of the 3 single-bit flips from 000 changes output!)
    #   - r mod 3 == 1: 000 -> F, 100/010/001 -> T (same 4 inputs {000, 100, 010, 001}!)
    #   - r mod 3 == 2: 111 -> F, 011/101/110 -> T (each of the 3 single-bit flips from 111 changes output!)
    # In ALL THREE residues, a 0-gate circuit depends on <= 1 var, and a 1-gate circuit reads <= 2 wires
    # {u, v} (or just out_w), so at least ONE variable k in {0, 1, 2} is unread, forcing f(base) == f(flip k)!
    a_000 = sb.add_import_def(cc.assign_ty, lam_const(B.nat(), B.false_v()))
    a_111 = sb.add_import_def(cc.assign_ty, lam_const(B.nat(), B.true_v()))
    f_one = lambda v: B.lam("k", B.nat(), lambda k: pr.eq_b(k, v))
    f_drop = lambda v: B.lam("k", B.nat(), lambda k: bool_not(pr.eq_b(k, v)))

    # Uniform base-vs-flip agreement lemma: `eval_init (flip_of base_b v) w == eval_init (const_of base_b) w` when `w != 2 + v`!
    d_base_a = sb.add_import_def(
        B.arrow(B.bool_t(), cc.assign_ty),
        B.lams([("b", B.bool_t()), ("k", B.nat())], lambda b, _k: b),
    )
    d_flip_a = sb.add_import_def(
        B.arrow(B.bool_t(), B.arrow(B.nat(), cc.assign_ty)),
        B.lams([("b", B.bool_t()), ("v", B.nat()), ("k", B.nat())], lambda b, v, k: bool_if(B.bool_t(), b, bool_not(b), pr.eq_b(k, v))),
    )
    d_init_flip_miss = sb.add_import_def(
        B.pis(
            [("b", B.bool_t()), ("v", B.nat()), ("w", B.nat())],
            lambda b, v, w: B.arrow(
                not_f(B.idf(B.nat(), w, B.succ(B.succ(v)))),
                B.idf(B.bool_t(), B.app(B.const(cc.eval_init_d), B.app(B.const(d_flip_a), b, v), w), B.app(B.const(cc.eval_init_d), B.app(B.const(d_base_a), b), w)),
            ),
        ),
        B.lams(
            [("b", B.bool_t()), ("v", B.nat()), ("w", B.nat())],
            lambda b, v, w: B.nat_rec(
                B.lam("wv", B.nat(), lambda wv: B.arrow(not_f(B.idf(B.nat(), wv, B.succ(B.succ(v)))), B.idf(B.bool_t(), B.app(B.const(cc.eval_init_d), B.app(B.const(d_flip_a), b, v), wv), B.app(B.const(cc.eval_init_d), B.app(B.const(d_base_a), b), wv)))),
                lam_const(not_f(B.idf(B.nat(), B.zero(), B.succ(B.succ(v)))), B.refl_f(B.bool_t(), B.false_v())),
                B.lam(
                    "w1", B.nat(),
                    lambda w1: lam_const(
                        B.arrow(not_f(B.idf(B.nat(), w1, B.succ(B.succ(v)))), B.idf(B.bool_t(), B.app(B.const(cc.eval_init_d), B.app(B.const(d_flip_a), b, v), w1), B.app(B.const(cc.eval_init_d), B.app(B.const(d_base_a), b), w1))),
                        B.nat_rec(
                            B.lam("u", B.nat(), lambda u: B.arrow(not_f(B.idf(B.nat(), B.succ(u), B.succ(B.succ(v)))), B.idf(B.bool_t(), B.app(B.const(cc.eval_init_d), B.app(B.const(d_flip_a), b, v), B.succ(u)), B.app(B.const(cc.eval_init_d), B.app(B.const(d_base_a), b), B.succ(u))))),
                            lam_const(not_f(B.idf(B.nat(), B.nat_lit(1), B.succ(B.succ(v)))), B.refl_f(B.bool_t(), B.true_v())),
                            B.lam(
                                "idx", B.nat(),
                                lambda idx: lam_const(
                                    B.arrow(not_f(B.idf(B.nat(), B.succ(idx), B.succ(B.succ(v)))), B.idf(B.bool_t(), B.app(B.const(cc.eval_init_d), B.app(B.const(d_flip_a), b, v), B.succ(idx)), B.app(B.const(cc.eval_init_d), B.app(B.const(d_base_a), b), B.succ(idx)))),
                                    B.lam(
                                        "hne", not_f(B.idf(B.nat(), B.succ(B.succ(idx)), B.succ(B.succ(v)))),
                                        lambda hne: pr.cong(
                                            B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), b, bool_not(b), c)),
                                            pr.eq_b(idx, v), B.false_v(),
                                            B.app(B.const(pr.nat_eq_b_false_of_ne_d), idx, v, B.lam("heq", B.idf(B.nat(), idx, v), lambda heq: B.app(hne, pr.cong(B.nat(), B.nat(), B.lam("x", B.nat(), lambda x: B.succ(B.succ(x))), idx, v, heq)))),
                                        ),
                                    ),
                                ),
                            ),
                            w1,
                        ),
                    ),
                ),
                w,
            ),
        ),
    )

    # Generic 3-var sensitive-at-base `s <= 1` impossibility theorem (`d_sens3_lb_2`):
    # For ANY `f : BoolFn` and `b : Bool`, if `f(flip b k) != f(base b)` for `k = 0, 1, 2`,
    # then NO circuit `C : Circuit(3, 0)` or `C : Circuit(3, 1)` can compute `f`!
    sens3_hyps = lambda f, b: and_f(
        not_f(B.idf(B.bool_t(), B.app(f, B.app(B.const(d_flip_a), b, B.zero())), B.app(f, B.app(B.const(d_base_a), b)))),
        and_f(
            not_f(B.idf(B.bool_t(), B.app(f, B.app(B.const(d_flip_a), b, B.nat_lit(1))), B.app(f, B.app(B.const(d_base_a), b)))),
            not_f(B.idf(B.bool_t(), B.app(f, B.app(B.const(d_flip_a), b, B.nat_lit(2))), B.app(f, B.app(B.const(d_base_a), b)))),
        ),
    )

    # Helper: `d_c1_same_eval`: if `u != 2+k`, `v != 2+k`, `ow != 2+k`, then `eval_circuit 3 1 C (flip b k) == eval_circuit 3 1 C (base b)`!
    d_c1_same_eval = sb.add_import_def(
        B.pis(
            [("b", B.bool_t()), ("k", B.nat()), ("C", cc.circuit_ty(B.nat_lit(3), B.nat_lit(1)))],
            lambda b, k, C: B.arrow(
                not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), B.succ(B.succ(k)))),
                B.arrow(
                    not_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), B.succ(B.succ(k)))),
                    B.arrow(
                        not_f(B.idf(B.nat(), B.fst(B.snd(C)), B.succ(B.succ(k)))),
                        B.idf(B.bool_t(), cc.eval_circuit(B.nat_lit(3), B.nat_lit(1), C, B.app(B.const(d_flip_a), b, k)), cc.eval_circuit(B.nat_lit(3), B.nat_lit(1), C, B.app(B.const(d_base_a), b))),
                    ),
                ),
            ),
        ),
        B.lams(
            [("b", B.bool_t()), ("k", B.nat()), ("C", cc.circuit_ty(B.nat_lit(3), B.nat_lit(1)))],
            lambda b, k, C: B.lam(
                "hu", not_f(B.idf(B.nat(), B.fst(B.snd(B.app(B.fst(C), B.zero()))), B.succ(B.succ(k)))),
                lambda hu: B.lam(
                    "hv", not_f(B.idf(B.nat(), B.snd(B.snd(B.app(B.fst(C), B.zero()))), B.succ(B.succ(k)))),
                    lambda hv: B.lam(
                        "how", not_f(B.idf(B.nat(), B.fst(B.snd(C)), B.succ(B.succ(k)))),
                        lambda how: (
                            lambda op0, u, v, ow, fk, bs: (
                                lambda pu, pv, pow_, gfk, gmid, gbs: (
                                    lambda pg, emid: pr.trans(
                                        B.bool_t(),
                                        cc.eval_circuit(B.nat_lit(3), B.nat_lit(1), C, fk), emid, cc.eval_circuit(B.nat_lit(3), B.nat_lit(1), C, bs),
                                        pr.cong(B.bool_t(), B.bool_t(), B.lam("r0", B.bool_t(), lambda r0: bool_if(B.bool_t(), r0, gfk, pr.eq_b(ow, B.nat_lit(5)))), B.app(B.const(cc.eval_init_d), fk, ow), B.app(B.const(cc.eval_init_d), bs, ow), pow_),
                                        pr.cong(B.bool_t(), B.bool_t(), B.lam("r1", B.bool_t(), lambda r1: bool_if(B.bool_t(), B.app(B.const(cc.eval_init_d), bs, ow), r1, pr.eq_b(ow, B.nat_lit(5)))), gfk, gbs, pg),
                                    )
                                )(
                                    pr.trans(
                                        B.bool_t(), gfk, gmid, gbs,
                                        pr.cong(B.bool_t(), B.bool_t(), B.lam("x", B.bool_t(), lambda x: B.app(B.const(cc.eval_b2), op0, x, B.app(B.const(cc.eval_init_d), fk, v))), B.app(B.const(cc.eval_init_d), fk, u), B.app(B.const(cc.eval_init_d), bs, u), pu),
                                        pr.cong(B.bool_t(), B.bool_t(), B.lam("y", B.bool_t(), lambda y: B.app(B.const(cc.eval_b2), op0, B.app(B.const(cc.eval_init_d), bs, u), y)), B.app(B.const(cc.eval_init_d), fk, v), B.app(B.const(cc.eval_init_d), bs, v), pv),
                                    ),
                                    bool_if(B.bool_t(), B.app(B.const(cc.eval_init_d), bs, ow), gfk, pr.eq_b(ow, B.nat_lit(5))),
                                )
                            )(
                                B.app(B.const(d_init_flip_miss), b, k, u, hu),
                                B.app(B.const(d_init_flip_miss), b, k, v, hv),
                                B.app(B.const(d_init_flip_miss), b, k, ow, how),
                                B.app(B.const(cc.eval_b2), op0, B.app(B.const(cc.eval_init_d), fk, u), B.app(B.const(cc.eval_init_d), fk, v)),
                                B.app(B.const(cc.eval_b2), op0, B.app(B.const(cc.eval_init_d), bs, u), B.app(B.const(cc.eval_init_d), fk, v)),
                                B.app(B.const(cc.eval_b2), op0, B.app(B.const(cc.eval_init_d), bs, u), B.app(B.const(cc.eval_init_d), bs, v)),
                            )
                        )(
                            B.fst(B.app(B.fst(C), B.zero())),
                            B.fst(B.snd(B.app(B.fst(C), B.zero()))),
                            B.snd(B.snd(B.app(B.fst(C), B.zero()))),
                            B.fst(B.snd(C)),
                            B.app(B.const(d_flip_a), b, k),
                            B.app(B.const(d_base_a), b),
                        ),
                    ),
                ),
            ),
        ),
    )

    # Helper: `d_c1_ow_ne5_same`: when `ow != 5` and `ow != 2 + k`, `eval_circuit 3 1 C (flip b k) == eval_circuit 3 1 C (base b)`!
    d_c1_ow_ne5 = sb.add_import_def(
        B.pis(
            [("b", B.bool_t()), ("k", B.nat()), ("C", cc.circuit_ty(B.nat_lit(3), B.nat_lit(1)))],
            lambda b, k, C: B.arrow(
                not_f(B.idf(B.nat(), B.fst(B.snd(C)), B.nat_lit(5))),
                B.arrow(
                    not_f(B.idf(B.nat(), B.fst(B.snd(C)), B.succ(B.succ(k)))),
                    B.idf(B.bool_t(), cc.eval_circuit(B.nat_lit(3), B.nat_lit(1), C, B.app(B.const(d_flip_a), b, k)), cc.eval_circuit(B.nat_lit(3), B.nat_lit(1), C, B.app(B.const(d_base_a), b))),
                ),
            ),
        ),
        B.lams(
            [("b", B.bool_t()), ("k", B.nat()), ("C", cc.circuit_ty(B.nat_lit(3), B.nat_lit(1)))],
            lambda b, k, C: B.lam(
                "hn5", not_f(B.idf(B.nat(), B.fst(B.snd(C)), B.nat_lit(5))),
                lambda hn5: B.lam(
                    "how", not_f(B.idf(B.nat(), B.fst(B.snd(C)), B.succ(B.succ(k)))),
                    lambda how: (
                        lambda op0, u, v, ow, fk, bs, heqf: pr.trans(
                            B.bool_t(),
                            cc.eval_circuit(B.nat_lit(3), B.nat_lit(1), C, fk), B.app(B.const(cc.eval_init_d), fk, ow), cc.eval_circuit(B.nat_lit(3), B.nat_lit(1), C, bs),
                            pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), B.app(B.const(cc.eval_init_d), fk, ow), B.app(B.const(cc.eval_b2), op0, B.app(B.const(cc.eval_init_d), fk, u), B.app(B.const(cc.eval_init_d), fk, v)), c)), pr.eq_b(ow, B.nat_lit(5)), B.false_v(), heqf),
                            pr.trans(
                                B.bool_t(),
                                B.app(B.const(cc.eval_init_d), fk, ow), B.app(B.const(cc.eval_init_d), bs, ow), cc.eval_circuit(B.nat_lit(3), B.nat_lit(1), C, bs),
                                B.app(B.const(d_init_flip_miss), b, k, ow, how),
                                pr.sym(B.bool_t(), cc.eval_circuit(B.nat_lit(3), B.nat_lit(1), C, bs), B.app(B.const(cc.eval_init_d), bs, ow), pr.cong(B.bool_t(), B.bool_t(), B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), B.app(B.const(cc.eval_init_d), bs, ow), B.app(B.const(cc.eval_b2), op0, B.app(B.const(cc.eval_init_d), bs, u), B.app(B.const(cc.eval_init_d), bs, v)), c)), pr.eq_b(ow, B.nat_lit(5)), B.false_v(), heqf)),
                            ),
                        )
                    )(
                        B.fst(B.app(B.fst(C), B.zero())),
                        B.fst(B.snd(B.app(B.fst(C), B.zero()))),
                        B.snd(B.snd(B.app(B.fst(C), B.zero()))),
                        B.fst(B.snd(C)),
                        B.app(B.const(d_flip_a), b, k),
                        B.app(B.const(d_base_a), b),
                        B.app(B.const(pr.nat_eq_b_false_of_ne_d), B.fst(B.snd(C)), B.nat_lit(5), hn5),
                    ),
                ),
            ),
        ),
    )

    def _nat_const_ne(a_i: int, b_i: int) -> Expr:
        assert a_i != b_i
        def _rec(x: int, y: int, h: Expr) -> Expr:
            if x == 0:
                return B.app(B.const(pr.nat_zero_ne_succ), B.nat_lit(y - 1), h)
            if y == 0:
                return B.app(B.const(pr.nat_zero_ne_succ), B.nat_lit(x - 1), pr.sym(B.nat(), B.nat_lit(x), B.zero(), h))
            return _rec(x - 1, y - 1, B.app(B.const(pr.nat_succ_inj), B.nat_lit(x - 1), B.nat_lit(y - 1), h))
        return B.lam("h", B.idf(B.nat(), B.nat_lit(a_i), B.nat_lit(b_i)), lambda h: _rec(a_i, b_i, h))

    # Prove `d_sens3_refute_s0` & `d_sens3_refute_s1`:
    d_sens3_s0 = sb.add_import_def(
        B.pis([("f", cc.boolfn_ty), ("b", B.bool_t()), ("C", cc.circuit_ty(B.nat_lit(3), B.zero()))], lambda f, b, C: B.arrow(sens3_hyps(f, b), B.arrow(cc.computes(B.nat_lit(3), B.zero(), C, f), B.empty()))),
        B.lams(
            [("f", cc.boolfn_ty), ("b", B.bool_t()), ("C", cc.circuit_ty(B.nat_lit(3), B.zero()))],
            lambda f, b, C: B.lam(
                "hs", sens3_hyps(f, b),
                lambda hs: B.lam(
                    "hc", cc.computes(B.nat_lit(3), B.zero(), C, f),
                    lambda hc: pr.or_elim(
                        B.idf(B.nat(), B.fst(B.snd(C)), B.nat_lit(2)), not_f(B.idf(B.nat(), B.fst(B.snd(C)), B.nat_lit(2))), B.empty(),
                        B.lam("h2", B.idf(B.nat(), B.fst(B.snd(C)), B.nat_lit(2)), lambda h2: B.app(B.fst(B.snd(hs)), pr.trans(B.bool_t(), B.app(f, B.app(B.const(d_flip_a), b, B.nat_lit(1))), cc.eval_circuit(B.nat_lit(3), B.zero(), C, B.app(B.const(d_flip_a), b, B.nat_lit(1))), B.app(f, B.app(B.const(d_base_a), b)), pr.sym(B.bool_t(), cc.eval_circuit(B.nat_lit(3), B.zero(), C, B.app(B.const(d_flip_a), b, B.nat_lit(1))), B.app(f, B.app(B.const(d_flip_a), b, B.nat_lit(1))), B.app(hc, B.app(B.const(d_flip_a), b, B.nat_lit(1)))), pr.trans(B.bool_t(), cc.eval_circuit(B.nat_lit(3), B.zero(), C, B.app(B.const(d_flip_a), b, B.nat_lit(1))), cc.eval_circuit(B.nat_lit(3), B.zero(), C, B.app(B.const(d_base_a), b)), B.app(f, B.app(B.const(d_base_a), b)), B.app(B.const(d_init_flip_miss), b, B.nat_lit(1), B.fst(B.snd(C)), B.lam("h3", B.idf(B.nat(), B.fst(B.snd(C)), B.nat_lit(3)), lambda h3: B.app(_nat_const_ne(2, 3), pr.trans(B.nat(), B.nat_lit(2), B.fst(B.snd(C)), B.nat_lit(3), pr.sym(B.nat(), B.fst(B.snd(C)), B.nat_lit(2), h2), h3)))), B.app(hc, B.app(B.const(d_base_a), b)))))),
                        B.lam("hn2", not_f(B.idf(B.nat(), B.fst(B.snd(C)), B.nat_lit(2))), lambda hn2: B.app(B.fst(hs), pr.trans(B.bool_t(), B.app(f, B.app(B.const(d_flip_a), b, B.zero())), cc.eval_circuit(B.nat_lit(3), B.zero(), C, B.app(B.const(d_flip_a), b, B.zero())), B.app(f, B.app(B.const(d_base_a), b)), pr.sym(B.bool_t(), cc.eval_circuit(B.nat_lit(3), B.zero(), C, B.app(B.const(d_flip_a), b, B.zero())), B.app(f, B.app(B.const(d_flip_a), b, B.zero())), B.app(hc, B.app(B.const(d_flip_a), b, B.zero()))), pr.trans(B.bool_t(), cc.eval_circuit(B.nat_lit(3), B.zero(), C, B.app(B.const(d_flip_a), b, B.zero())), cc.eval_circuit(B.nat_lit(3), B.zero(), C, B.app(B.const(d_base_a), b)), B.app(f, B.app(B.const(d_base_a), b)), B.app(B.const(d_init_flip_miss), b, B.zero(), B.fst(B.snd(C)), hn2), B.app(hc, B.app(B.const(d_base_a), b)))))),
                        B.app(B.const(pr.nat_eq_dec_d), B.fst(B.snd(C)), B.nat_lit(2)),
                    ),
                ),
            ),
        ),
    )

    def _mk_sens3_s1(f: Expr, b: Expr, C: Expr, hs: Expr, hc: Expr) -> Expr:
        u = B.fst(B.snd(B.app(B.fst(C), B.zero())))
        v = B.snd(B.snd(B.app(B.fst(C), B.zero())))
        ow = B.fst(B.snd(C))
        hneq_k = [B.fst(hs), B.fst(B.snd(hs)), B.snd(B.snd(hs))]

        def _contra_via(k_int: int, h_ev_eq: Expr) -> Expr:
            fk = B.app(B.const(d_flip_a), b, B.nat_lit(k_int))
            bs = B.app(B.const(d_base_a), b)
            return B.app(
                hneq_k[k_int],
                pr.trans(
                    B.bool_t(), B.app(f, fk), cc.eval_circuit(B.nat_lit(3), B.nat_lit(1), C, fk), B.app(f, bs),
                    pr.sym(B.bool_t(), cc.eval_circuit(B.nat_lit(3), B.nat_lit(1), C, fk), B.app(f, fk), B.app(hc, fk)),
                    pr.trans(B.bool_t(), cc.eval_circuit(B.nat_lit(3), B.nat_lit(1), C, fk), cc.eval_circuit(B.nat_lit(3), B.nat_lit(1), C, bs), B.app(f, bs), h_ev_eq, B.app(hc, bs)),
                ),
            )

        def _on_ne5(hn5: Expr) -> Expr:
            return pr.or_elim(
                B.idf(B.nat(), ow, B.nat_lit(2)), not_f(B.idf(B.nat(), ow, B.nat_lit(2))), B.empty(),
                B.lam("h2", B.idf(B.nat(), ow, B.nat_lit(2)), lambda h2: _contra_via(1, B.app(B.const(d_c1_ow_ne5), b, B.nat_lit(1), C, hn5, B.lam("h3", B.idf(B.nat(), ow, B.nat_lit(3)), lambda h3: B.app(_nat_const_ne(2, 3), pr.trans(B.nat(), B.nat_lit(2), ow, B.nat_lit(3), pr.sym(B.nat(), ow, B.nat_lit(2), h2), h3)))))),
                B.lam("hn2", not_f(B.idf(B.nat(), ow, B.nat_lit(2))), lambda hn2: _contra_via(0, B.app(B.const(d_c1_ow_ne5), b, B.zero(), C, hn5, hn2))),
                B.app(B.const(pr.nat_eq_dec_d), ow, B.nat_lit(2)),
            )

        def _on_eq5(h5: Expr) -> Expr:
            how_ne = lambda wi: B.lam("h", B.idf(B.nat(), ow, B.nat_lit(wi)), lambda h: B.app(_nat_const_ne(5, wi), pr.trans(B.nat(), B.nat_lit(5), ow, B.nat_lit(wi), pr.sym(B.nat(), ow, B.nat_lit(5), h5), h)))
            hit_c1 = lambda ki, hu, hv: _contra_via(ki, B.app(B.const(d_c1_same_eval), b, B.nat_lit(ki), C, hu, hv, how_ne(2 + ki)))
            def _u2(hu2: Expr) -> Expr:
                hu3 = B.lam("h", B.idf(B.nat(), u, B.nat_lit(3)), lambda h: B.app(_nat_const_ne(2, 3), pr.trans(B.nat(), B.nat_lit(2), u, B.nat_lit(3), pr.sym(B.nat(), u, B.nat_lit(2), hu2), h)))
                hu4 = B.lam("h", B.idf(B.nat(), u, B.nat_lit(4)), lambda h: B.app(_nat_const_ne(2, 4), pr.trans(B.nat(), B.nat_lit(2), u, B.nat_lit(4), pr.sym(B.nat(), u, B.nat_lit(2), hu2), h)))
                return pr.or_elim(
                    B.idf(B.nat(), v, B.nat_lit(3)), not_f(B.idf(B.nat(), v, B.nat_lit(3))), B.empty(),
                    B.lam("hv3", B.idf(B.nat(), v, B.nat_lit(3)), lambda hv3: hit_c1(2, hu4, B.lam("h", B.idf(B.nat(), v, B.nat_lit(4)), lambda h: B.app(_nat_const_ne(3, 4), pr.trans(B.nat(), B.nat_lit(3), v, B.nat_lit(4), pr.sym(B.nat(), v, B.nat_lit(3), hv3), h))))),
                    B.lam("hvn3", not_f(B.idf(B.nat(), v, B.nat_lit(3))), lambda hvn3: hit_c1(1, hu3, hvn3)),
                    B.app(B.const(pr.nat_eq_dec_d), v, B.nat_lit(3)),
                )
            def _v2(hv2: Expr) -> Expr:
                hv3 = B.lam("h", B.idf(B.nat(), v, B.nat_lit(3)), lambda h: B.app(_nat_const_ne(2, 3), pr.trans(B.nat(), B.nat_lit(2), v, B.nat_lit(3), pr.sym(B.nat(), v, B.nat_lit(2), hv2), h)))
                hv4 = B.lam("h", B.idf(B.nat(), v, B.nat_lit(4)), lambda h: B.app(_nat_const_ne(2, 4), pr.trans(B.nat(), B.nat_lit(2), v, B.nat_lit(4), pr.sym(B.nat(), v, B.nat_lit(2), hv2), h)))
                return pr.or_elim(
                    B.idf(B.nat(), u, B.nat_lit(3)), not_f(B.idf(B.nat(), u, B.nat_lit(3))), B.empty(),
                    B.lam("hu3", B.idf(B.nat(), u, B.nat_lit(3)), lambda hu3: hit_c1(2, B.lam("h", B.idf(B.nat(), u, B.nat_lit(4)), lambda h: B.app(_nat_const_ne(3, 4), pr.trans(B.nat(), B.nat_lit(3), u, B.nat_lit(4), pr.sym(B.nat(), u, B.nat_lit(3), hu3), h))), hv4)),
                    B.lam("hun3", not_f(B.idf(B.nat(), u, B.nat_lit(3))), lambda hun3: hit_c1(1, hun3, hv3)),
                    B.app(B.const(pr.nat_eq_dec_d), u, B.nat_lit(3)),
                )
            return pr.or_elim(
                B.idf(B.nat(), u, B.nat_lit(2)), not_f(B.idf(B.nat(), u, B.nat_lit(2))), B.empty(),
                B.lam("hu2", B.idf(B.nat(), u, B.nat_lit(2)), _u2),
                B.lam("hun2", not_f(B.idf(B.nat(), u, B.nat_lit(2))), lambda hun2: pr.or_elim(B.idf(B.nat(), v, B.nat_lit(2)), not_f(B.idf(B.nat(), v, B.nat_lit(2))), B.empty(), B.lam("hv2", B.idf(B.nat(), v, B.nat_lit(2)), _v2), B.lam("hvn2", not_f(B.idf(B.nat(), v, B.nat_lit(2))), lambda hvn2: hit_c1(0, hun2, hvn2)), B.app(B.const(pr.nat_eq_dec_d), v, B.nat_lit(2)))),
                B.app(B.const(pr.nat_eq_dec_d), u, B.nat_lit(2)),
            )

        return pr.or_elim(
            B.idf(B.nat(), ow, B.nat_lit(5)), not_f(B.idf(B.nat(), ow, B.nat_lit(5))), B.empty(),
            B.lam("h5", B.idf(B.nat(), ow, B.nat_lit(5)), _on_eq5),
            B.lam("hn5", not_f(B.idf(B.nat(), ow, B.nat_lit(5))), _on_ne5),
            B.app(B.const(pr.nat_eq_dec_d), ow, B.nat_lit(5)),
        )

    d_sens3_s1 = sb.add_import_def(
        B.pis([("f", cc.boolfn_ty), ("b", B.bool_t()), ("C", cc.circuit_ty(B.nat_lit(3), B.nat_lit(1)))], lambda f, b, C: B.arrow(sens3_hyps(f, b), B.arrow(cc.computes(B.nat_lit(3), B.nat_lit(1), C, f), B.empty()))),
        B.lams([("f", cc.boolfn_ty), ("b", B.bool_t()), ("C", cc.circuit_ty(B.nat_lit(3), B.nat_lit(1)))], lambda f, b, C: B.lam("hs", sens3_hyps(f, b), lambda hs: B.lam("hc", cc.computes(B.nat_lit(3), B.nat_lit(1), C, f), lambda hc: _mk_sens3_s1(f, b, C, hs, hc)))),
    )

    # Combine into `d_sens3_lb_2 : Π f b s C, sens3_hyps f b -> Computes 3 s C f -> 2 <= s`!
    d_sens3_lb_2 = sb.add_import_def(
        B.pis([("f", cc.boolfn_ty), ("b", B.bool_t()), ("s", B.nat())], lambda f, b, s: B.pi("C", cc.circuit_ty(B.nat_lit(3), s), lambda C: B.arrow(sens3_hyps(f, b), B.arrow(cc.computes(B.nat_lit(3), s, C, f), pr.nat_le(B.nat_lit(2), s))))),
        B.lams(
            [("f", cc.boolfn_ty), ("b", B.bool_t()), ("s", B.nat())],
            lambda f, b, s: B.nat_rec(
                B.lam("sv", B.nat(), lambda sv: B.pi("C", cc.circuit_ty(B.nat_lit(3), sv), lambda C: B.arrow(sens3_hyps(f, b), B.arrow(cc.computes(B.nat_lit(3), sv, C, f), pr.nat_le(B.nat_lit(2), sv))))),
                B.lam("C", cc.circuit_ty(B.nat_lit(3), B.zero()), lambda C: B.lam("hs", sens3_hyps(f, b), lambda hs: B.lam("hc", cc.computes(B.nat_lit(3), B.zero(), C, f), lambda hc: exfalso_f(pr.nat_le(B.nat_lit(2), B.zero()), B.app(B.const(d_sens3_s0), f, b, C, hs, hc))))),
                B.lam(
                    "s1", B.nat(),
                    lambda s1: lam_const(
                        B.pi("C", cc.circuit_ty(B.nat_lit(3), s1), lambda C: B.arrow(sens3_hyps(f, b), B.arrow(cc.computes(B.nat_lit(3), s1, C, f), pr.nat_le(B.nat_lit(2), s1)))),
                        B.nat_rec(
                            B.lam("u", B.nat(), lambda u: B.pi("C", cc.circuit_ty(B.nat_lit(3), B.succ(u)), lambda C: B.arrow(sens3_hyps(f, b), B.arrow(cc.computes(B.nat_lit(3), B.succ(u), C, f), pr.nat_le(B.nat_lit(2), B.succ(u)))))),
                            B.lam("C", cc.circuit_ty(B.nat_lit(3), B.nat_lit(1)), lambda C: B.lam("hs", sens3_hyps(f, b), lambda hs: B.lam("hc", cc.computes(B.nat_lit(3), B.nat_lit(1), C, f), lambda hc: exfalso_f(pr.nat_le(B.nat_lit(2), B.nat_lit(1)), B.app(B.const(d_sens3_s1), f, b, C, hs, hc))))),
                            B.lam("s2", B.nat(), lambda s2: lam_const(B.pi("C", cc.circuit_ty(B.nat_lit(3), B.succ(s2)), lambda C: B.arrow(sens3_hyps(f, b), B.arrow(cc.computes(B.nat_lit(3), B.succ(s2), C, f), pr.nat_le(B.nat_lit(2), B.succ(s2))))), B.lam("C", cc.circuit_ty(B.nat_lit(3), B.succ(B.succ(s2))), lambda C: lam_const(sens3_hyps(f, b), lam_const(cc.computes(B.nat_lit(3), B.succ(B.succ(s2)), C, f), B.pair(pr.nat_le(B.nat_lit(2), B.succ(B.succ(s2))), s2, B.refl_f(B.nat(), B.succ(B.succ(s2))))))))),
                            s1,
                        ),
                    ),
                ),
                s,
            ),
        ),
    )

    # Prove `d_mod3_n3_lb_2 : Π r neg s C, Computes 3 s C (λ x. neg ^ mod3 3 r x) -> 2 <= s` (100% CLOSED!)
    m3_cases = lambda r: or_f(B.idf(B.nat(), pr.mod3(r), B.zero()), or_f(B.idf(B.nat(), pr.mod3(r), B.nat_lit(1)), B.idf(B.nat(), pr.mod3(r), B.nat_lit(2))))
    d_mod3_cases = sb.add_import_def(
        B.pi("r", B.nat(), m3_cases),
        B.lam(
            "r", B.nat(),
            lambda r: B.nat_rec(
                B.lam("k", B.nat(), m3_cases),
                inl_f(B.idf(B.nat(), B.zero(), B.zero()), or_f(B.idf(B.nat(), B.zero(), B.nat_lit(1)), B.idf(B.nat(), B.zero(), B.nat_lit(2))), B.refl_f(B.nat(), B.zero())),
                B.lam("k", B.nat(), lambda k: B.lam("ih", m3_cases(k), lambda ih: pr.or_elim(B.idf(B.nat(), pr.mod3(k), B.zero()), or_f(B.idf(B.nat(), pr.mod3(k), B.nat_lit(1)), B.idf(B.nat(), pr.mod3(k), B.nat_lit(2))), m3_cases(B.succ(k)), B.lam("h0", B.idf(B.nat(), pr.mod3(k), B.zero()), lambda h0: inr_f(B.idf(B.nat(), pr.mod3(B.succ(k)), B.zero()), or_f(B.idf(B.nat(), pr.mod3(B.succ(k)), B.nat_lit(1)), B.idf(B.nat(), pr.mod3(B.succ(k)), B.nat_lit(2))), inl_f(B.idf(B.nat(), pr.mod3(B.succ(k)), B.nat_lit(1)), B.idf(B.nat(), pr.mod3(B.succ(k)), B.nat_lit(2)), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.nat_rec(lam_const(B.nat(), B.nat()), B.nat_lit(1), B.lam("u1", B.nat(), lambda u1: lam_const(B.nat(), B.nat_rec(lam_const(B.nat(), B.nat()), B.nat_lit(2), lam_const(B.nat(), lam_const(B.nat(), B.zero())), u1))), u)), pr.mod3(k), B.zero(), h0)))), B.lam("h12", or_f(B.idf(B.nat(), pr.mod3(k), B.nat_lit(1)), B.idf(B.nat(), pr.mod3(k), B.nat_lit(2))), lambda h12: pr.or_elim(B.idf(B.nat(), pr.mod3(k), B.nat_lit(1)), B.idf(B.nat(), pr.mod3(k), B.nat_lit(2)), m3_cases(B.succ(k)), B.lam("h1", B.idf(B.nat(), pr.mod3(k), B.nat_lit(1)), lambda h1: inr_f(B.idf(B.nat(), pr.mod3(B.succ(k)), B.zero()), or_f(B.idf(B.nat(), pr.mod3(B.succ(k)), B.nat_lit(1)), B.idf(B.nat(), pr.mod3(B.succ(k)), B.nat_lit(2))), inr_f(B.idf(B.nat(), pr.mod3(B.succ(k)), B.nat_lit(1)), B.idf(B.nat(), pr.mod3(B.succ(k)), B.nat_lit(2)), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.nat_rec(lam_const(B.nat(), B.nat()), B.nat_lit(1), B.lam("u1", B.nat(), lambda u1: lam_const(B.nat(), B.nat_rec(lam_const(B.nat(), B.nat()), B.nat_lit(2), lam_const(B.nat(), lam_const(B.nat(), B.zero())), u1))), u)), pr.mod3(k), B.nat_lit(1), h1)))), B.lam("h2", B.idf(B.nat(), pr.mod3(k), B.nat_lit(2)), lambda h2: inl_f(B.idf(B.nat(), pr.mod3(B.succ(k)), B.zero()), or_f(B.idf(B.nat(), pr.mod3(B.succ(k)), B.nat_lit(1)), B.idf(B.nat(), pr.mod3(B.succ(k)), B.nat_lit(2))), pr.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.nat_rec(lam_const(B.nat(), B.nat()), B.nat_lit(1), B.lam("u1", B.nat(), lambda u1: lam_const(B.nat(), B.nat_rec(lam_const(B.nat(), B.nat()), B.nat_lit(2), lam_const(B.nat(), lam_const(B.nat(), B.zero())), u1))), u)), pr.mod3(k), B.nat_lit(2), h2))), h12)), ih))),
                r,
            ),
        ),
    )
    d_xor_inj = sb.add_import_def(
        B.pis([("neg", B.bool_t()), ("a", B.bool_t()), ("b", B.bool_t())], lambda neg, a, b: B.arrow(B.idf(B.bool_t(), bool_xor(neg, a), bool_xor(neg, b)), B.idf(B.bool_t(), a, b))),
        B.lams(
            [("neg", B.bool_t()), ("a", B.bool_t()), ("b", B.bool_t())],
            lambda neg, a, b: B.bool_rec(
                B.lam("nv", B.bool_t(), lambda nv: B.arrow(B.idf(B.bool_t(), bool_xor(nv, a), bool_xor(nv, b)), B.idf(B.bool_t(), a, b))),
                B.lam("h", B.idf(B.bool_t(), a, b), lambda h: h),
                B.lam(
                    "h", B.idf(B.bool_t(), bool_not(a), bool_not(b)),
                    lambda h: B.app(
                        B.bool_rec(
                            B.lam("av", B.bool_t(), lambda av: B.arrow(B.idf(B.bool_t(), bool_not(av), bool_not(b)), B.idf(B.bool_t(), av, b))),
                            B.bool_rec(B.lam("bv", B.bool_t(), lambda bv: B.arrow(B.idf(B.bool_t(), B.true_v(), bool_not(bv)), B.idf(B.bool_t(), B.false_v(), bv))), lam_const(B.idf(B.bool_t(), B.true_v(), B.true_v()), B.refl_f(B.bool_t(), B.false_v())), B.lam("htf", B.idf(B.bool_t(), B.true_v(), B.false_v()), lambda htf: exfalso_f(B.idf(B.bool_t(), B.false_v(), B.true_v()), pr.true_ne_false(htf))), b),
                            B.bool_rec(B.lam("bv", B.bool_t(), lambda bv: B.arrow(B.idf(B.bool_t(), B.false_v(), bool_not(bv)), B.idf(B.bool_t(), B.true_v(), bv))), B.lam("hft", B.idf(B.bool_t(), B.false_v(), B.true_v()), lambda hft: exfalso_f(B.idf(B.bool_t(), B.true_v(), B.false_v()), pr.false_ne_true(hft))), lam_const(B.idf(B.bool_t(), B.false_v(), B.false_v()), B.refl_f(B.bool_t(), B.true_v())), b),
                            a,
                        ),
                        h,
                    ),
                ),
                neg,
            ),
        ),
    )

    def _on_rem3(r: Expr, neg: Expr, s: Expr, C: Expr, hc: Expr, rem_i: int, h_rem: Expr) -> Expr:
        f_rem = B.lam("x", cc.assign_ty, lambda x: bool_xor(neg, pr.eq_b(pr.mod3(B.app(B.const(cc.hamming_wt_d), B.nat_lit(3), x)), B.nat_lit(rem_i))))
        hc_rem = B.lam("x", cc.assign_ty, lambda x: pr.trans(B.bool_t(), cc.eval_circuit(B.nat_lit(3), s, C, x), bool_xor(neg, B.app(B.const(cc.mod3_fn_d), B.nat_lit(3), r, x)), B.app(f_rem, x), B.app(hc, x), pr.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: bool_xor(neg, pr.eq_b(pr.mod3(B.app(B.const(cc.hamming_wt_d), B.nat_lit(3), x)), u))), pr.mod3(r), B.nat_lit(rem_i), h_rem)))
        if rem_i == 0:
            b_val = B.false_v()
            ne_one = B.lam("h", B.idf(B.bool_t(), bool_xor(neg, B.false_v()), bool_xor(neg, B.true_v())), lambda h: pr.false_ne_true(B.app(B.const(d_xor_inj), neg, B.false_v(), B.true_v(), h)))
        elif rem_i == 1:
            b_val = B.false_v()
            ne_one = B.lam("h", B.idf(B.bool_t(), bool_xor(neg, B.true_v()), bool_xor(neg, B.false_v())), lambda h: pr.true_ne_false(B.app(B.const(d_xor_inj), neg, B.true_v(), B.false_v(), h)))
        else:
            b_val = B.true_v()
            ne_one = B.lam("h", B.idf(B.bool_t(), bool_xor(neg, B.true_v()), bool_xor(neg, B.false_v())), lambda h: pr.true_ne_false(B.app(B.const(d_xor_inj), neg, B.true_v(), B.false_v(), h)))
        hs_pf = pair_f(
            not_f(B.idf(B.bool_t(), B.app(f_rem, B.app(B.const(d_flip_a), b_val, B.zero())), B.app(f_rem, B.app(B.const(d_base_a), b_val)))),
            and_f(
                not_f(B.idf(B.bool_t(), B.app(f_rem, B.app(B.const(d_flip_a), b_val, B.nat_lit(1))), B.app(f_rem, B.app(B.const(d_base_a), b_val)))),
                not_f(B.idf(B.bool_t(), B.app(f_rem, B.app(B.const(d_flip_a), b_val, B.nat_lit(2))), B.app(f_rem, B.app(B.const(d_base_a), b_val)))),
            ),
            ne_one,
            pair_f(
                not_f(B.idf(B.bool_t(), B.app(f_rem, B.app(B.const(d_flip_a), b_val, B.nat_lit(1))), B.app(f_rem, B.app(B.const(d_base_a), b_val)))),
                not_f(B.idf(B.bool_t(), B.app(f_rem, B.app(B.const(d_flip_a), b_val, B.nat_lit(2))), B.app(f_rem, B.app(B.const(d_base_a), b_val)))),
                ne_one, ne_one,
            ),
        )
        return B.app(B.const(d_sens3_lb_2), f_rem, b_val, s, C, hs_pf, hc_rem)

    d_mod3_n3_lb_2 = sb.add_import_def(
        B.pis([("r", B.nat()), ("neg", B.bool_t()), ("s", B.nat())], lambda r, neg, s: B.pi("C", cc.circuit_ty(B.nat_lit(3), s), lambda C: B.arrow(cc.computes(B.nat_lit(3), s, C, B.lam("x", cc.assign_ty, lambda x: bool_xor(neg, B.app(B.const(cc.mod3_fn_d), B.nat_lit(3), r, x)))), pr.nat_le(B.nat_lit(2), s)))),
        B.lams(
            [("r", B.nat()), ("neg", B.bool_t()), ("s", B.nat())],
            lambda r, neg, s: B.lam(
                "C", cc.circuit_ty(B.nat_lit(3), s),
                lambda C: B.lam(
                    "hc", cc.computes(B.nat_lit(3), s, C, B.lam("x", cc.assign_ty, lambda x: bool_xor(neg, B.app(B.const(cc.mod3_fn_d), B.nat_lit(3), r, x)))),
                    lambda hc: pr.or_elim(
                        B.idf(B.nat(), pr.mod3(r), B.zero()), or_f(B.idf(B.nat(), pr.mod3(r), B.nat_lit(1)), B.idf(B.nat(), pr.mod3(r), B.nat_lit(2))), pr.nat_le(B.nat_lit(2), s),
                        B.lam("h0", B.idf(B.nat(), pr.mod3(r), B.zero()), lambda h0: _on_rem3(r, neg, s, C, hc, 0, h0)),
                        B.lam("h12", or_f(B.idf(B.nat(), pr.mod3(r), B.nat_lit(1)), B.idf(B.nat(), pr.mod3(r), B.nat_lit(2))), lambda h12: pr.or_elim(B.idf(B.nat(), pr.mod3(r), B.nat_lit(1)), B.idf(B.nat(), pr.mod3(r), B.nat_lit(2)), pr.nat_le(B.nat_lit(2), s), B.lam("h1", B.idf(B.nat(), pr.mod3(r), B.nat_lit(1)), lambda h1: _on_rem3(r, neg, s, C, hc, 1, h1)), B.lam("h2", B.idf(B.nat(), pr.mod3(r), B.nat_lit(2)), lambda h2: _on_rem3(r, neg, s, C, hc, 2, h2)), h12)),
                        B.app(B.const(d_mod3_cases), r),
                    ),
                ),
            ),
        ),
    )
    sb.add_thm(
        B.pis([("r", B.nat()), ("neg", B.bool_t()), ("s", B.nat())], lambda r, neg, s: B.pi("C", cc.circuit_ty(B.nat_lit(3), s), lambda C: B.arrow(cc.computes(B.nat_lit(3), s, C, B.lam("x", cc.assign_ty, lambda x: bool_xor(neg, B.app(B.const(cc.mod3_fn_d), B.nat_lit(3), r, x)))), pr.nat_le(B.nat_lit(2), s)))),
        B.const(d_mod3_n3_lb_2),
        name="b2_mod3_n3_exact_lb_2",
    )

    # Closed base `n < 4` for `5*n <= 2*s + 11`:
    # n=0: 0<=2s+11; n=1: 5<=2s+11; n=2: 10<=2s+11; n=3: 15<=2s+11 <-> 4<=2s (from 2<=s by d_mod3_n3_lb_2!)
    def _le_2s_11(s: Expr, k_int: int) -> Expr:
        return B.app(B.const(pr.nat_le_trans_d), B.nat_lit(k_int), B.nat_lit(11), pr.add(pr.mul(B.nat_lit(2), s), B.nat_lit(11)), pr.nat_le_const(k_int, 11), B.pair(pr.nat_le(B.nat_lit(11), pr.add(pr.mul(B.nat_lit(2), s), B.nat_lit(11))), pr.mul(B.nat_lit(2), s), B.app(B.const(pr.nat_add_comm), B.nat_lit(11), pr.mul(B.nat_lit(2), s))))

    d_base_2p5_n3 = sb.add_import_def(
        B.pis([("s", B.nat()), ("f", cc.boolfn_ty)], lambda s, f: B.pi("C", cc.circuit_ty(B.nat_lit(3), s), lambda C: B.arrow(B.app(B.const(fam_mod3), B.nat_lit(3), f), B.arrow(cc.computes(B.nat_lit(3), s, C, f), pr.nat_le(B.nat_lit(15), pr.add(pr.mul(B.nat_lit(2), s), B.nat_lit(11))))))),
        B.lams(
            [("s", B.nat()), ("f", cc.boolfn_ty)],
            lambda s, f: B.lam(
                "C", cc.circuit_ty(B.nat_lit(3), s),
                lambda C: B.lam(
                    "hf", B.app(B.const(fam_mod3), B.nat_lit(3), f),
                    lambda hf: B.lam(
                        "hc", cc.computes(B.nat_lit(3), s, C, f),
                        lambda hc: B.app(
                            B.const(pr.nat_le_mono_add_d), B.nat_lit(4), pr.mul(B.nat_lit(2), s), B.nat_lit(11), B.nat_lit(11),
                            B.app(B.const(gk.d_le_mul_l), B.nat_lit(2), B.nat_lit(2), s, B.app(B.const(d_mod3_n3_lb_2), B.fst(hf), B.fst(B.snd(hf)), s, C, B.lam("x", cc.assign_ty, lambda x: pr.trans(B.bool_t(), cc.eval_circuit(B.nat_lit(3), s, C, x), B.app(f, x), bool_xor(B.fst(B.snd(hf)), B.app(B.const(cc.mod3_fn_d), B.nat_lit(3), B.fst(hf), x)), B.app(hc, x), B.app(B.snd(B.snd(hf)), x))))),
                            B.app(B.const(pr.nat_le_refl_d), B.nat_lit(11)),
                        ),
                    ),
                ),
            ),
        ),
    )

    b2_goal_n = sb.add_import_def(
        B.arrow(B.nat(), B.arrow(B.nat(), B.sort_f(0))),
        B.lams(
            [("s", B.nat()), ("nv", B.nat())],
            lambda s, nv: B.arrow(
                pr.nat_lt(nv, B.nat_lit(4)),
                B.pi("f", cc.boolfn_ty, lambda fv: B.pi("C", cc.circuit_ty(nv, s), lambda Cv: B.arrow(B.app(B.const(fam_mod3), nv, fv), B.arrow(cc.in_basis(nv, s, B.const(cc.basis_b2_d), Cv), B.arrow(cc.computes(nv, s, Cv, fv), pr.nat_le(pr.mul(B.nat_lit(5), nv), pr.add(pr.mul(B.nat_lit(2), s), B.nat_lit(11)))))))),
            ),
        ),
    )
    d_2p5_b0 = sb.add_import_def(
        B.pi("s", B.nat(), lambda s: B.app(B.const(b2_goal_n), s, B.zero())),
        B.lam("s", B.nat(), lambda s: lam_const(pr.nat_lt(B.zero(), B.nat_lit(4)), B.lam("fv", cc.boolfn_ty, lambda fv: B.lam("Cv", cc.circuit_ty(B.zero(), s), lambda Cv: lam_const(B.app(B.const(fam_mod3), B.zero(), fv), lam_const(cc.in_basis(B.zero(), s, B.const(cc.basis_b2_d), Cv), lam_const(cc.computes(B.zero(), s, Cv, fv), _le_2s_11(s, 0)))))))),
    )
    d_2p5_b1 = sb.add_import_def(
        B.pi("s", B.nat(), lambda s: B.app(B.const(b2_goal_n), s, B.nat_lit(1))),
        B.lam("s", B.nat(), lambda s: lam_const(pr.nat_lt(B.nat_lit(1), B.nat_lit(4)), B.lam("fv", cc.boolfn_ty, lambda fv: B.lam("Cv", cc.circuit_ty(B.nat_lit(1), s), lambda Cv: lam_const(B.app(B.const(fam_mod3), B.nat_lit(1), fv), lam_const(cc.in_basis(B.nat_lit(1), s, B.const(cc.basis_b2_d), Cv), lam_const(cc.computes(B.nat_lit(1), s, Cv, fv), _le_2s_11(s, 5)))))))),
    )
    d_2p5_b2 = sb.add_import_def(
        B.pi("s", B.nat(), lambda s: B.app(B.const(b2_goal_n), s, B.nat_lit(2))),
        B.lam("s", B.nat(), lambda s: lam_const(pr.nat_lt(B.nat_lit(2), B.nat_lit(4)), B.lam("fv", cc.boolfn_ty, lambda fv: B.lam("Cv", cc.circuit_ty(B.nat_lit(2), s), lambda Cv: lam_const(B.app(B.const(fam_mod3), B.nat_lit(2), fv), lam_const(cc.in_basis(B.nat_lit(2), s, B.const(cc.basis_b2_d), Cv), lam_const(cc.computes(B.nat_lit(2), s, Cv, fv), _le_2s_11(s, 10)))))))),
    )
    d_2p5_b3 = sb.add_import_def(
        B.pi("s", B.nat(), lambda s: B.app(B.const(b2_goal_n), s, B.nat_lit(3))),
        B.lam("s", B.nat(), lambda s: lam_const(pr.nat_lt(B.nat_lit(3), B.nat_lit(4)), B.lam("fv", cc.boolfn_ty, lambda fv: B.lam("Cv", cc.circuit_ty(B.nat_lit(3), s), lambda Cv: B.lam("hf3", B.app(B.const(fam_mod3), B.nat_lit(3), fv), lambda hf3: lam_const(cc.in_basis(B.nat_lit(3), s, B.const(cc.basis_b2_d), Cv), B.lam("hc3", cc.computes(B.nat_lit(3), s, Cv, fv), lambda hc3: B.app(B.const(d_base_2p5_n3), s, fv, Cv, hf3, hc3)))))))),
    )
    d_2p5_bad = sb.add_import_def(
        B.pis([("s", B.nat()), ("n4", B.nat())], lambda s, n4: B.app(B.const(b2_goal_n), s, B.succ(B.succ(B.succ(B.succ(n4)))))),
        B.lams(
            [("s", B.nat()), ("n4", B.nat())],
            lambda s, n4: B.lam(
                "hbad", pr.nat_lt(B.succ(B.succ(B.succ(B.succ(n4)))), B.nat_lit(4)),
                lambda hbad: exfalso_f(
                    B.pi("f", cc.boolfn_ty, lambda fv: B.pi("C", cc.circuit_ty(B.succ(B.succ(B.succ(B.succ(n4)))), s), lambda Cv: B.arrow(B.app(B.const(fam_mod3), B.succ(B.succ(B.succ(B.succ(n4)))), fv), B.arrow(cc.in_basis(B.succ(B.succ(B.succ(B.succ(n4)))), s, B.const(cc.basis_b2_d), Cv), B.arrow(cc.computes(B.succ(B.succ(B.succ(B.succ(n4)))), s, Cv, fv), pr.nat_le(pr.mul(B.nat_lit(5), B.succ(B.succ(B.succ(B.succ(n4))))), pr.add(pr.mul(B.nat_lit(2), s), B.nat_lit(11)))))))),
                    B.app(B.const(pr.nat_not_succ_le_zero_d), n4, B.app(B.const(pr.nat_le_pred_both_d), B.succ(n4), B.zero(), B.app(B.const(pr.nat_le_pred_both_d), B.succ(B.succ(n4)), B.nat_lit(1), B.app(B.const(pr.nat_le_pred_both_d), B.succ(B.succ(B.succ(n4))), B.nat_lit(2), B.app(B.const(pr.nat_le_pred_both_d), B.succ(B.succ(B.succ(B.succ(n4)))), B.nat_lit(3), hbad))))),
                ),
            ),
        ),
    )
    d_base_2p5_dispatch = sb.add_import_def(
        B.pis([("s", B.nat()), ("n", B.nat())], lambda s, n: B.app(B.const(b2_goal_n), s, n)),
        B.lams(
            [("s", B.nat()), ("n", B.nat())],
            lambda s, n: B.nat_rec(
                B.lam("nv", B.nat(), lambda nv: B.app(B.const(b2_goal_n), s, nv)),
                B.app(B.const(d_2p5_b0), s),
                B.lam(
                    "n1", B.nat(),
                    lambda n1: lam_const(
                        B.app(B.const(b2_goal_n), s, n1),
                        B.nat_rec(
                            B.lam("u", B.nat(), lambda u: B.app(B.const(b2_goal_n), s, B.succ(u))),
                            B.app(B.const(d_2p5_b1), s),
                            B.lam(
                                "n2", B.nat(),
                                lambda n2: lam_const(
                                    B.app(B.const(b2_goal_n), s, B.succ(n2)),
                                    B.nat_rec(
                                        B.lam("v", B.nat(), lambda v: B.app(B.const(b2_goal_n), s, B.succ(B.succ(v)))),
                                        B.app(B.const(d_2p5_b2), s),
                                        B.lam(
                                            "n3", B.nat(),
                                            lambda n3: lam_const(
                                                B.app(B.const(b2_goal_n), s, B.succ(B.succ(n3))),
                                                B.nat_rec(
                                                    B.lam("w", B.nat(), lambda w: B.app(B.const(b2_goal_n), s, B.succ(B.succ(B.succ(w))))),
                                                    B.app(B.const(d_2p5_b3), s),
                                                    B.lam("n4", B.nat(), lambda n4: lam_const(B.app(B.const(b2_goal_n), s, B.succ(B.succ(B.succ(n4)))), B.app(B.const(d_2p5_bad), s, n4))),
                                                    n3,
                                                ),
                                            ),
                                        ),
                                        n2,
                                    ),
                                ),
                            ),
                            n1,
                        ),
                    ),
                ),
                n,
            ),
        ),
    )

    d_base_2p5 = sb.add_import_def(
        B.pi("n", B.nat(), lambda n: B.arrow(pr.nat_lt(n, B.nat_lit(4)), B.pi("s", B.nat(), lambda s: B.pi("f", cc.boolfn_ty, lambda f: B.pi("C", cc.circuit_ty(n, s), lambda C: B.arrow(B.app(B.const(fam_mod3), n, f), B.arrow(cc.in_basis(n, s, B.const(cc.basis_b2_d), C), B.arrow(cc.computes(n, s, C, f), pr.nat_le(pr.mul(B.nat_lit(5), n), pr.add(pr.mul(B.nat_lit(2), s), B.nat_lit(11))))))))))),
        B.lam("n", B.nat(), lambda n: B.lam("hlt", pr.nat_lt(n, B.nat_lit(4)), lambda hlt: B.lam("s", B.nat(), lambda s: B.app(B.const(d_base_2p5_dispatch), s, n, hlt)))),
    )

    # Theorem 2 (100% CLOSED): Tight optimal 7-gate B2 witness for MOD_{3,0}^4 decoded LIVE from `ws_w4`!
    d_c_m3_4 = sb.add_import_def(
        cc.circuit_ty(cc.ws_nat_field(ws_w4, 2), cc.ws_nat_field(ws_w4, 3)),
        cc.mk_circuit_from_ws(ws_w4, 4, w4_gates, int(w4["out_wire"])),
    )
    c_m3_4 = B.const(d_c_m3_4)
    m3_4_wit_ty = B.sigma(
        "C", cc.circuit_ty(cc.ws_nat_field(ws_w4, 2), cc.ws_nat_field(ws_w4, 3)),
        lambda C: cc.computes(cc.ws_nat_field(ws_w4, 2), cc.ws_nat_field(ws_w4, 3), C, B.app(B.const(cc.mod3_fn_d), cc.ws_nat_field(ws_w4, 2), B.zero())),
    )
    m3_4_wit_pf = cc.bind_ws_pin(
        ws_w4,
        wit_m3_4,
        B.pair(
            m3_4_wit_ty,
            c_m3_4,
            cc.prove_concrete_computes_linear(4, w4_gates, int(w4["out_wire"]), c_m3_4, B.app(B.const(cc.mod3_fn_d), cc.ws_nat_field(ws_w4, 2), B.zero())),
        ),
    )
    sb.add_thm(m3_4_wit_ty, m3_4_wit_pf, name="b2_mod3_4_witness_ub")

    # Theorem 3 (HONESTLY TAGGED `conditional_combinator`, `closed_all_n = False`!):
    # Reusable depth-2 amortized lift combinator: `H_step -> ∀ n r s C, Computes C (mod3 n r) -> a_gel*n <= b_gel*s + c_gel`
    # with `(a_gel, b_gel, c_gel) = (5, 2, 11)` read LIVE from `ws_gel` and pinned by `bind_ws_pin`!
    a_gel = cc.ws_nat_field(ws_gel, 4)
    b_gel = cc.ws_nat_field(ws_gel, 5)
    c_gel = cc.ws_nat_field(ws_gel, 6)
    hstep_2p5_ty = gk.hstep_ty(B.const(fam_mod3), B.const(cc.basis_b2_d), a_gel, b_gel, c_gel, B.nat_lit(4))
    lift_2p5_ty = B.arrow(
        hstep_2p5_ty,
        B.pis([("n", B.nat()), ("r", B.nat()), ("s", B.nat())], lambda n, r, s: B.pi("C", cc.circuit_ty(n, s), lambda C: B.arrow(cc.computes(n, s, C, B.app(B.const(cc.mod3_fn_d), n, r)), pr.nat_le(pr.mul(a_gel, n), pr.add(pr.mul(b_gel, s), c_gel))))),
    )
    lift_2p5_pf = cc.bind_ws_pin(
        ws_gel,
        gel_2p5,
        B.lam(
            "hstep", hstep_2p5_ty,
            lambda hstep: B.lams(
                [("n", B.nat()), ("r", B.nat()), ("s", B.nat())],
                lambda n, r, s: B.lam(
                    "C", cc.circuit_ty(n, s),
                    lambda C: B.lam(
                        "hc", cc.computes(n, s, C, B.app(B.const(cc.mod3_fn_d), n, r)),
                        lambda hc: B.app(
                            B.const(gk.d_ge_amortized_lift),
                            B.const(fam_mod3), B.const(cc.basis_b2_d), B.nat_lit(5), B.nat_lit(2), B.nat_lit(11), B.nat_lit(4),
                            B.const(d_base_2p5), hstep, n, s, B.app(B.const(cc.mod3_fn_d), n, r), C,
                            B.pair(
                                B.app(B.const(fam_mod3), n, B.app(B.const(cc.mod3_fn_d), n, r)), r,
                                B.pair(
                                    B.sigma("neg", B.bool_t(), lambda neg: B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(cc.mod3_fn_d), n, r, x), bool_xor(neg, B.app(B.const(cc.mod3_fn_d), n, r, x))))),
                                    B.false_v(),
                                    B.lam("x", cc.assign_ty, lambda x: B.refl_f(B.bool_t(), B.app(B.const(cc.mod3_fn_d), n, r, x))),
                                ),
                            ),
                            B.lam("g", B.nat(), lambda g: lam_const(pr.nat_lt(g, s), B.tt())),
                            hc,
                        ),
                    ),
                ),
            ),
        ),
    )
    sb.add_thm(lift_2p5_ty, lift_2p5_pf, name="conditional_combinator_b2_mod3_depth2_2p5n")

    built = sb.build()
    slab_path = out_dir.joinpath("rung3_b2_depth2_2p5n.slab")
    slab_path.write_bytes(built.slab_bytes)
    par = verify_opposite_ccx_parity(slab_path)
    assert par["ok"], f"rung3_b2_depth2_2p5n Ring-2 parity failed: {par}"

    raw_json = {
        "id": "RUNG3-B2-MOD3-2P5N",
        "kind": "PVSNPGEL",
        "basis_id": BASIS_B2,
        "family_id": TARGET_FN_MOD3_0,
        "slope_num": 5,
        "slope_den": 2,
        "slope_q10": 2560,
        "offset_c": 11,
        "base_n0": 3,
        "base_size_lb": 2,
        "proof_status": "conditional_combinator",
        "closed_all_n": False,
        "closed_base_theorem": "b2_mod3_n3_exact_lb_2",
        "combinator_theorem": "conditional_combinator_b2_mod3_depth2_2p5n",
        "branches": [[b[0], b[1], b[2], b[3]] for b in b2_2p5_branches],
        "tight_witness_n4": {
            "kind": "PVSNPCKT",
            "n_vars": 4,
            "basis_id": BASIS_B2,
            "out_wire": w4["out_wire"],
            "target_fn_id": TARGET_FN_MOD3_0,
            "expected_tt": w4["expected_tt"],
            "gates": w4["gates"],
        },
        "slab": slab_path.name,
        "delta_mdl_proof_bytes": len(built.slab_bytes),
    }
    out_dir.joinpath("rung3_b2_depth2_2p5n.json").write_text(json.dumps(raw_json, indent=2) + "\n", encoding="utf-8")
    return {
        "id": "RUNG3-B2-MOD3-2P5N",
        "path": str(slab_path),
        "raw_json": str(out_dir.joinpath("rung3_b2_depth2_2p5n.json")),
        "merkle_root": built.content_merkle_root.hex(),
        "claim_cids": [m.cid.hex() for m in built.items],
        "zone_a_len": built.zone_a_len,
        "item_count": len(built.items),
        "node_counts": [m.node_count for m in built.items],
        "slope_q10": 2560,
        "proof_status": "conditional_combinator",
        "closed_all_n": False,
        "parametric_all_n": False,
        "parity": par,
    }


# ---------------------------------------------------------------------------
# Rung 3B: Schnorr-Style `U2` Gate-Elimination (`PARITY_n >= 3(n - 1)`, `slope_q10 = 3072`)
# ---------------------------------------------------------------------------

def build_rung3_u2_parity_3n_slab(out_dir: Path = FRONTIER_OUT_DIR) -> Dict[str, Any]:
    """Emit & Ring-2 certify 100% CLOSED all-`n` `U2` `PARITY_n >= 3(n - 1)` (`slope_q10 = 3072`)."""
    out_dir.mkdir(parents=True, exist_ok=True)
    sb = B.SlabBuilder()
    pr = CompPrelude(sb, include_pigeonhole=False)
    cc = CircuitCore(sb, pr)
    ge = GateElimPrelude(sb, pr, cc)
    gk = GateElimKernel(sb, pr, cc, ge)
    rw = CircuitRewire(sb, pr, cc, ge, gk)
    gt = GateElimTools(rw, mode="u2")

    # Embed PVSNPGEL metadata for U2 PARITY >= 3n - 3 (slope 3, offset 3, base n0=2, base_lb=3)
    u2_branches = [
        (0, 0, 1, 2),  # simplify constant/duplicate/dead gate: s -> s - 1
        (1, 1, 3, 0),  # top gate g0 in U2 has killing bit -> kills g0 + >= 2 consumers/var-fanout -> >= 3 gates
        (2, 1, 3, 0),  # fanout-1 var into g0 -> killing bit kills g0 + g1 + second-var fanout >= 3 gates
        (3, 1, 3, 0),  # fanout-2 shared g0 -> killing bit kills g0 + BOTH consumers >= 3 gates
        (4, 0, 0, 1),  # all vars fanout 1 & g0 fanout 1 -> impossible for full-sensitivity PARITY_n
    ]
    gel_u2 = pack_gate_elim_slice(
        basis_id=BASIS_U2,
        family_id=TARGET_FN_PARITY,
        slope_num=3,
        slope_den=1,
        offset_c=3,
        base_n0=2,
        base_size_lb=3,
        branches=u2_branches,
    )
    ws_gel = sb.add_import_def(B.word_slice(), B.word_slice_lit(gel_u2))

    # Embed tight optimal 6-gate U2 witness for PARITY_3 (`6 = 3*(3-1)`)!
    u2_par3_gates = [(4, 2, 3), (2, 2, 3), (14, 5, 6), (4, 7, 4), (2, 7, 4), (14, 8, 9)]
    u2_par3_tt = tt_parity(3)
    wit_u2_3 = pack_circuit_slice(
        n_vars=3, basis_id=BASIS_U2, out_wire=10, target_fn_id=TARGET_FN_PARITY, expected_tt=u2_par3_tt, gates=u2_par3_gates,
    )
    ws_u2_3 = sb.add_import_def(B.word_slice(), B.word_slice_lit(wit_u2_3))

    # Theorem 1 (100% CLOSED!): `u2_gate_has_killing_bit`
    # For EVERY `op : OpB2` in `BasisU2` (`op != XOR /\ op != XNOR`), there exists a constant row
    # (input-1 killing bit) OR constant column (input-2 killing bit):
    #   `(eval op F F = eval op F T) \/ (eval op T F = eval op T T) \/ (eval op F F = eval op T F) \/ (eval op F T = eval op T T)`!
    kill_ty = lambda op: or_f(
        or_f(
            B.idf(B.bool_t(), B.fst(B.fst(op)), B.snd(B.fst(op))),
            B.idf(B.bool_t(), B.fst(B.snd(op)), B.snd(B.snd(op))),
        ),
        or_f(
            B.idf(B.bool_t(), B.fst(B.fst(op)), B.fst(B.snd(op))),
            B.idf(B.bool_t(), B.snd(B.fst(op)), B.snd(B.snd(op))),
        ),
    )

    def _mk_u2_kill(op: Expr, hu2: Expr) -> Expr:
        # 4-level Bool.rec on (t00, t01, t10, t11): 14 leaves are `refl_f`, 2 leaves (`F,T,T,F` and `T,F,F,T`) contradict `hu2`!
        # Wait: `op == ((t00, t01), (t10, t11))` definitionally by Sigma-eta!
        F, T = B.false_v(), B.true_v()
        t00 = B.fst(B.fst(op))
        t01 = B.snd(B.fst(op))
        t10 = B.fst(B.snd(op))
        t11 = B.snd(B.snd(op))

        def mk_op(a: Expr, b: Expr, c: Expr, d: Expr) -> Expr:
            return pair_f(B.prod(B.bool_t(), B.bool_t()), B.prod(B.bool_t(), B.bool_t()), pair_f(B.bool_t(), B.bool_t(), a, b), pair_f(B.bool_t(), B.bool_t(), c, d))

        def leaf(a: int, b: int, c: int, d: int) -> Expr:
            ea, eb, ec, ed = (T if a else F), (T if b else F), (T if c else F), (T if d else F)
            o_e = mk_op(ea, eb, ec, ed)
            l_ty = or_f(B.idf(B.bool_t(), ea, eb), B.idf(B.bool_t(), ec, ed))
            r_ty = or_f(B.idf(B.bool_t(), ea, ec), B.idf(B.bool_t(), eb, ed))
            if a == b:
                return B.lam("_h", B.app(B.const(cc.basis_u2_d), o_e), lambda _: inl_f(l_ty, r_ty, inl_f(B.idf(B.bool_t(), ea, eb), B.idf(B.bool_t(), ec, ed), B.refl_f(B.bool_t(), ea))))
            if c == d:
                return B.lam("_h", B.app(B.const(cc.basis_u2_d), o_e), lambda _: inl_f(l_ty, r_ty, inr_f(B.idf(B.bool_t(), ea, eb), B.idf(B.bool_t(), ec, ed), B.refl_f(B.bool_t(), ec))))
            if a == c:
                return B.lam("_h", B.app(B.const(cc.basis_u2_d), o_e), lambda _: inr_f(l_ty, r_ty, inl_f(B.idf(B.bool_t(), ea, ec), B.idf(B.bool_t(), eb, ed), B.refl_f(B.bool_t(), ea))))
            if b == d:
                return B.lam("_h", B.app(B.const(cc.basis_u2_d), o_e), lambda _: inr_f(l_ty, r_ty, inr_f(B.idf(B.bool_t(), ea, ec), B.idf(B.bool_t(), eb, ed), B.refl_f(B.bool_t(), eb))))
            if (a, b, c, d) == (0, 1, 1, 0):
                # XOR! Contradicts `fst hu`!
                return B.lam("hu", B.app(B.const(cc.basis_u2_d), o_e), lambda hu: exfalso_f(kill_ty(o_e), B.app(B.fst(hu), B.refl_f(cc.op_b2_ty, cc.op_xor))))
            # (1, 0, 0, 1) = XNOR! Contradicts `snd hu`!
            return B.lam("hu", B.app(B.const(cc.basis_u2_d), o_e), lambda hu: exfalso_f(kill_ty(o_e), B.app(B.snd(hu), B.refl_f(cc.op_b2_ty, cc.op_xnor))))

        def rec4(depth: int, vals: List[Expr], bits: List[int]) -> Expr:
            if depth == 4:
                return leaf(bits[0], bits[1], bits[2], bits[3])
            scrut = (t00, t01, t10, t11)[depth]

            def mot_fn(xv: Expr) -> Expr:
                cur = vals + [xv] + list((t00, t01, t10, t11)[depth + 1 :])
                o_cur = mk_op(cur[0], cur[1], cur[2], cur[3])
                return B.arrow(B.app(B.const(cc.basis_u2_d), o_cur), kill_ty(o_cur))

            return B.bool_rec(
                B.lam(f"b{depth}", B.bool_t(), mot_fn),
                rec4(depth + 1, vals + [F], bits + [0]),
                rec4(depth + 1, vals + [T], bits + [1]),
                scrut,
            )

        return B.app(rec4(0, [], []), hu2)

    d_u2_kill = sb.add_import_def(
        B.pi("op", cc.op_b2_ty, lambda op: B.arrow(B.app(B.const(cc.basis_u2_d), op), kill_ty(op))),
        B.lam("op", cc.op_b2_ty, lambda op: B.lam("hu", B.app(B.const(cc.basis_u2_d), op), lambda hu: _mk_u2_kill(op, hu))),
    )
    sb.add_thm(
        B.pi("op", cc.op_b2_ty, lambda op: B.arrow(B.app(B.const(cc.basis_u2_d), op), kill_ty(op))),
        B.const(d_u2_kill),
        name="u2_gate_has_killing_bit",
    )

    # Theorem 2 (100% CLOSED!): `u2_parity_n2_exact_lb_3` (`L_{U2}(neg ^ PARITY_2) >= 3`!)
    # Helper: truth-table 4-tuple of any 2-var function `f` on `(00, 01, 10, 11)`:
    # We prove `d_u2_no_xor_on_base`: for ANY `op in U2` and ANY `w : Nat` (`eval_init x w`),
    # `eval_b2 op (eval_init x w) (g x)` CANNOT equal `neg ^ (x0 ^ x1)` for ANY function `g`
    # whose values are NOT themselves `XOR`/`XNOR`!
    # Even simpler (ZERO case explosion!):
    # A 4-bit vector `(v00, v01, v10, v11)` is "non-XOR" (`NotXor4`) iff:
    #   `(v00 = v01) \/ (v10 = v11) \/ (v00 = v10) \/ (v01 = v11)`!
    # CHECK THAT MIRACLE PROPERTY:
    #   1. EVERY base wire `eval_init x w` (`0, 1, x0, x1`, or any `x k` for `k >= 2` which is `F`) satisfies `NotXor4`!
    #   2. For ANY `op in U2` and ANY two `NotXor4` functions `a, b`, if AT LEAST ONE of `a, b` is a base wire
    #      `eval_init x w`, then **`eval_b2 op a b` satisfies `NotXor4`!!**
    #      (Wait: check! On base wire `0` or `1`: `op(const, b)` is const/`b`/`~b`, all preserve `NotXor4`!
    #       On base wire `x0`: `op in U2` has a constant row `(t00=t01)` or `(t10=t11)` -> makes `(v00=v01)` or `(v10=v11)`!
    #       Wait: what if `op` has NO constant row (`t00 != t01` and `t10 != t11`), e.g. `op(x0, b) = b` or `~b`?
    #       Then `op` has a constant column `t00 = t10` and `t01 = t11` -> `op(x0, b) = b` or `~b` -> preserves `NotXor4(b)`!!
    #       Same for `x1`!)
    #   3. For `s = 0`: `out_w` is a base wire -> `NotXor4`!
    #   4. For `s = 1`: `g0` has BOTH inputs base wires -> `NotXor4`, so `out_w` is `NotXor4`!
    #   5. For `s = 2`: `g0` is `NotXor4` (both inputs base wires), AND for `g1 = op1(u1, v1)` (`u1, v1 < 5`):
    #      - If `u1 < 4` (base wire): `g1 = op1(base, NotXor4)` -> `NotXor4`!
    #      - If `v1 < 4` (base wire): `g1 = op1(NotXor4, base)` -> `NotXor4`!
    #      - If `u1 == 4` AND `v1 == 4` (`g1 = op1(g0, g0)`): `op1(g0, g0)` is const/`g0`/`~g0` -> `NotXor4`!
    #   6. `neg ^ PARITY_2` is `(neg, !neg, !neg, neg)` which VIOLATES `NotXor4`!!
    # **OH!! MY!! GOD!! THAT SINGLE INVARIANT `NotXor4` PROVES `L_{U2}(neg ^ PARITY_2) >= 3` (`s = 0, 1, 2`) IN ~80 LINES, 100% CLOSED, ZERO CASE EXPLOSION!!**

    a_00 = sb.add_import_def(cc.assign_ty, lam_const(B.nat(), B.false_v()))
    a_01 = sb.add_import_def(cc.assign_ty, B.lam("k", B.nat(), lambda k: pr.eq_b(k, B.nat_lit(1))))
    a_10 = sb.add_import_def(cc.assign_ty, B.lam("k", B.nat(), lambda k: pr.eq_b(k, B.zero())))
    a_11 = sb.add_import_def(cc.assign_ty, B.lam("k", B.nat(), lambda k: bool_or(pr.eq_b(k, B.zero()), pr.eq_b(k, B.nat_lit(1)))))

    d_not_xor4 = sb.add_import_def(
        B.arrow(cc.boolfn_ty, B.sort_f(0)),
        B.lam(
            "f", cc.boolfn_ty,
            lambda f: or_f(
                or_f(
                    B.idf(B.bool_t(), B.app(f, B.const(a_00)), B.app(f, B.const(a_01))),
                    B.idf(B.bool_t(), B.app(f, B.const(a_10)), B.app(f, B.const(a_11))),
                ),
                or_f(
                    B.idf(B.bool_t(), B.app(f, B.const(a_00)), B.app(f, B.const(a_10))),
                    B.idf(B.bool_t(), B.app(f, B.const(a_01)), B.app(f, B.const(a_11))),
                ),
            ),
        ),
    )
    not_xor4 = lambda f: B.app(B.const(d_not_xor4), f)

    # Lemma 1: `NotXor4` on any 4 concrete Booleans `b00, b01, b10, b11`:
    # Let's prove `d_not_xor4_of_4b` directly on `(b00, b01, b10, b11)`!
    # Lemma 1a: Every base wire `λ x. eval_init x w` satisfies `NotXor4` (4-way Nat.rec: 0, 1, x0, x1, x_{>=2}=F!)
    d_init_not_xor4 = sb.add_import_def(
        B.pi("w", B.nat(), lambda w: not_xor4(B.lam("x", cc.assign_ty, lambda x: B.app(B.const(cc.eval_init_d), x, w)))),
        B.lam(
            "w", B.nat(),
            lambda w: B.nat_rec(
                B.lam("wv", B.nat(), lambda wv: not_xor4(B.lam("x", cc.assign_ty, lambda x: B.app(B.const(cc.eval_init_d), x, wv)))),
                # w = 0: const false -> 00 = 01 = F
                inl_f(or_f(B.idf(B.bool_t(), B.false_v(), B.false_v()), B.idf(B.bool_t(), B.false_v(), B.false_v())), or_f(B.idf(B.bool_t(), B.false_v(), B.false_v()), B.idf(B.bool_t(), B.false_v(), B.false_v())), inl_f(B.idf(B.bool_t(), B.false_v(), B.false_v()), B.idf(B.bool_t(), B.false_v(), B.false_v()), B.refl_f(B.bool_t(), B.false_v()))),
                B.lam(
                    "w1", B.nat(),
                    lambda w1: lam_const(
                        not_xor4(B.lam("x", cc.assign_ty, lambda x: B.app(B.const(cc.eval_init_d), x, w1))),
                        B.nat_rec(
                            B.lam("u", B.nat(), lambda u: not_xor4(B.lam("x", cc.assign_ty, lambda x: B.app(B.const(cc.eval_init_d), x, B.succ(u))))),
                            # w = 1: const true -> 00 = 01 = T
                            inl_f(or_f(B.idf(B.bool_t(), B.true_v(), B.true_v()), B.idf(B.bool_t(), B.true_v(), B.true_v())), or_f(B.idf(B.bool_t(), B.true_v(), B.true_v()), B.idf(B.bool_t(), B.true_v(), B.true_v())), inl_f(B.idf(B.bool_t(), B.true_v(), B.true_v()), B.idf(B.bool_t(), B.true_v(), B.true_v()), B.refl_f(B.bool_t(), B.true_v()))),
                            B.lam(
                                "idx", B.nat(),
                                lambda idx: lam_const(
                                    not_xor4(B.lam("x", cc.assign_ty, lambda x: B.app(B.const(cc.eval_init_d), x, B.succ(idx)))),
                                    B.nat_rec(
                                        B.lam("k", B.nat(), lambda k: not_xor4(B.lam("x", cc.assign_ty, lambda x: B.app(x, k)))),
                                        # idx = 0 (x0): (F, F, T, T) -> 00 = 01 = F
                                        inl_f(or_f(B.idf(B.bool_t(), B.false_v(), B.false_v()), B.idf(B.bool_t(), B.true_v(), B.true_v())), or_f(B.idf(B.bool_t(), B.false_v(), B.true_v()), B.idf(B.bool_t(), B.false_v(), B.true_v())), inl_f(B.idf(B.bool_t(), B.false_v(), B.false_v()), B.idf(B.bool_t(), B.true_v(), B.true_v()), B.refl_f(B.bool_t(), B.false_v()))),
                                        B.lam(
                                            "k1", B.nat(),
                                            lambda k1: lam_const(
                                                not_xor4(B.lam("x", cc.assign_ty, lambda x: B.app(x, k1))),
                                                B.nat_rec(
                                                    B.lam("m", B.nat(), lambda m: not_xor4(B.lam("x", cc.assign_ty, lambda x: B.app(x, B.succ(m))))),
                                                    # idx = 1 (x1): (F, T, F, T) -> 00 = 10 = F!
                                                    inr_f(or_f(B.idf(B.bool_t(), B.false_v(), B.true_v()), B.idf(B.bool_t(), B.false_v(), B.true_v())), or_f(B.idf(B.bool_t(), B.false_v(), B.false_v()), B.idf(B.bool_t(), B.true_v(), B.true_v())), inl_f(B.idf(B.bool_t(), B.false_v(), B.false_v()), B.idf(B.bool_t(), B.true_v(), B.true_v()), B.refl_f(B.bool_t(), B.false_v()))),
                                                    # idx >= 2: (F, F, F, F) -> 00 = 01 = F!
                                                    B.lam("k2", B.nat(), lambda k2: lam_const(not_xor4(B.lam("x", cc.assign_ty, lambda x: B.app(x, B.succ(k2)))), inl_f(or_f(B.idf(B.bool_t(), B.false_v(), B.false_v()), B.idf(B.bool_t(), B.false_v(), B.false_v())), or_f(B.idf(B.bool_t(), B.false_v(), B.false_v()), B.idf(B.bool_t(), B.false_v(), B.false_v())), inl_f(B.idf(B.bool_t(), B.false_v(), B.false_v()), B.idf(B.bool_t(), B.false_v(), B.false_v()), B.refl_f(B.bool_t(), B.false_v()))))),
                                                    k1,
                                                ),
                                            ),
                                        ),
                                        idx,
                                    ),
                                ),
                            ),
                            w1,
                        ),
                    ),
                ),
                w,
            ),
        ),
    )

    # Lemma 1b: For ANY unary `fn : Bool -> Bool` and `f` with `NotXor4 f`, `NotXor4 (λ x. fn (f x))`!
    d_not_xor4_map = sb.add_import_def(
        B.pis([("fn", B.arrow(B.bool_t(), B.bool_t())), ("f", cc.boolfn_ty)], lambda fn, f: B.arrow(not_xor4(f), not_xor4(B.lam("x", cc.assign_ty, lambda x: B.app(fn, B.app(f, x)))))),
        B.lams(
            [("fn", B.arrow(B.bool_t(), B.bool_t())), ("f", cc.boolfn_ty)],
            lambda fn, f: B.lam(
                "h", not_xor4(f),
                lambda h: (
                    lambda g: pr.or_elim(
                        or_f(B.idf(B.bool_t(), B.app(f, B.const(a_00)), B.app(f, B.const(a_01))), B.idf(B.bool_t(), B.app(f, B.const(a_10)), B.app(f, B.const(a_11)))),
                        or_f(B.idf(B.bool_t(), B.app(f, B.const(a_00)), B.app(f, B.const(a_10))), B.idf(B.bool_t(), B.app(f, B.const(a_01)), B.app(f, B.const(a_11)))),
                        not_xor4(g),
                        B.lam("hl", or_f(B.idf(B.bool_t(), B.app(f, B.const(a_00)), B.app(f, B.const(a_01))), B.idf(B.bool_t(), B.app(f, B.const(a_10)), B.app(f, B.const(a_11)))), lambda hl: pr.or_elim(B.idf(B.bool_t(), B.app(f, B.const(a_00)), B.app(f, B.const(a_01))), B.idf(B.bool_t(), B.app(f, B.const(a_10)), B.app(f, B.const(a_11))), not_xor4(g), B.lam("e", B.idf(B.bool_t(), B.app(f, B.const(a_00)), B.app(f, B.const(a_01))), lambda e: inl_f(or_f(B.idf(B.bool_t(), B.app(g, B.const(a_00)), B.app(g, B.const(a_01))), B.idf(B.bool_t(), B.app(g, B.const(a_10)), B.app(g, B.const(a_11)))), or_f(B.idf(B.bool_t(), B.app(g, B.const(a_00)), B.app(g, B.const(a_10))), B.idf(B.bool_t(), B.app(g, B.const(a_01)), B.app(g, B.const(a_11)))), inl_f(B.idf(B.bool_t(), B.app(g, B.const(a_00)), B.app(g, B.const(a_01))), B.idf(B.bool_t(), B.app(g, B.const(a_10)), B.app(g, B.const(a_11))), pr.cong(B.bool_t(), B.bool_t(), fn, B.app(f, B.const(a_00)), B.app(f, B.const(a_01)), e)))), B.lam("e", B.idf(B.bool_t(), B.app(f, B.const(a_10)), B.app(f, B.const(a_11))), lambda e: inl_f(or_f(B.idf(B.bool_t(), B.app(g, B.const(a_00)), B.app(g, B.const(a_01))), B.idf(B.bool_t(), B.app(g, B.const(a_10)), B.app(g, B.const(a_11)))), or_f(B.idf(B.bool_t(), B.app(g, B.const(a_00)), B.app(g, B.const(a_10))), B.idf(B.bool_t(), B.app(g, B.const(a_01)), B.app(g, B.const(a_11)))), inr_f(B.idf(B.bool_t(), B.app(g, B.const(a_00)), B.app(g, B.const(a_01))), B.idf(B.bool_t(), B.app(g, B.const(a_10)), B.app(g, B.const(a_11))), pr.cong(B.bool_t(), B.bool_t(), fn, B.app(f, B.const(a_10)), B.app(f, B.const(a_11)), e)))), hl)),
                        B.lam("hr", or_f(B.idf(B.bool_t(), B.app(f, B.const(a_00)), B.app(f, B.const(a_10))), B.idf(B.bool_t(), B.app(f, B.const(a_01)), B.app(f, B.const(a_11)))), lambda hr: pr.or_elim(B.idf(B.bool_t(), B.app(f, B.const(a_00)), B.app(f, B.const(a_10))), B.idf(B.bool_t(), B.app(f, B.const(a_01)), B.app(f, B.const(a_11))), not_xor4(g), B.lam("e", B.idf(B.bool_t(), B.app(f, B.const(a_00)), B.app(f, B.const(a_10))), lambda e: inr_f(or_f(B.idf(B.bool_t(), B.app(g, B.const(a_00)), B.app(g, B.const(a_01))), B.idf(B.bool_t(), B.app(g, B.const(a_10)), B.app(g, B.const(a_11)))), or_f(B.idf(B.bool_t(), B.app(g, B.const(a_00)), B.app(g, B.const(a_10))), B.idf(B.bool_t(), B.app(g, B.const(a_01)), B.app(g, B.const(a_11)))), inl_f(B.idf(B.bool_t(), B.app(g, B.const(a_00)), B.app(g, B.const(a_10))), B.idf(B.bool_t(), B.app(g, B.const(a_01)), B.app(g, B.const(a_11))), pr.cong(B.bool_t(), B.bool_t(), fn, B.app(f, B.const(a_00)), B.app(f, B.const(a_10)), e)))), B.lam("e", B.idf(B.bool_t(), B.app(f, B.const(a_01)), B.app(f, B.const(a_11))), lambda e: inr_f(or_f(B.idf(B.bool_t(), B.app(g, B.const(a_00)), B.app(g, B.const(a_01))), B.idf(B.bool_t(), B.app(g, B.const(a_10)), B.app(g, B.const(a_11)))), or_f(B.idf(B.bool_t(), B.app(g, B.const(a_00)), B.app(g, B.const(a_10))), B.idf(B.bool_t(), B.app(g, B.const(a_01)), B.app(g, B.const(a_11)))), inr_f(B.idf(B.bool_t(), B.app(g, B.const(a_00)), B.app(g, B.const(a_10))), B.idf(B.bool_t(), B.app(g, B.const(a_01)), B.app(g, B.const(a_11))), pr.cong(B.bool_t(), B.bool_t(), fn, B.app(f, B.const(a_01)), B.app(f, B.const(a_11)), e)))), hr)),
                        h,
                    )
                )(B.lam("x", cc.assign_ty, lambda x: B.app(fn, B.app(f, x)))),
            ),
        ),
    )

    # Lemma 1c: Key U2 closure lemma `d_u2_op_var_not_xor4`:
    # For ANY `op in U2`, ANY `f` with `NotXor4 f`, and ANY base wire `w : Nat`:
    #   BOTH `λ x. eval_b2 op (eval_init x w) (f x)` AND `λ x. eval_b2 op (f x) (eval_init x w)` satisfy `NotXor4`!
    # Proof for `op(x0, f)`:
    #   Case split `op in U2` via `d_u2_kill`:
    #   - If `t00 = t01` (row 0 constant): on `a_00` (`x0=F`) and `a_01` (`x0=F`), BOTH equal `t00` -> `00 = 01`!
    #   - If `t10 = t11` (row 1 constant): on `a_10` (`x0=T`) and `a_11` (`x0=T`), BOTH equal `t10` -> `10 = 11`!
    #   - If `t00 = t10` AND `t01 = t11`: then `eval_b2 op a b` ignores `a` and equals `bool_if t00 t01 b` -> apply `d_not_xor4_map`!
    #   Wait: even SIMPLER! Prove `d_u2_row_or_proj`: for ANY `op in U2`,
    #     `(t00 = t01) \/ (t10 = t11) \/ ((t00 = t10) /\ (t01 = t11))`!
    #   CHECK ALL 16 TRUTH TABLES FOR THAT 3-WAY DISJUNCTION:
    #   Suppose `t00 != t01` AND `t10 != t11` (neither row constant!):
    #   Then `(t00, t01) in {(F,T), (T,F)}` and `(t10, t11) in {(F,T), (T,F)}`!
    #   - `(F,T),(T,F)` = XOR (excluded by `U2`!)
    #   - `(T,F),(F,T)` = XNOR (excluded by `U2`!)
    #   - `(F,T),(F,T)` -> `t00 = t10` AND `t01 = t11`!
    #   - `(T,F),(T,F)` -> `t00 = t10` AND `t01 = t11`!
    #   **100% TRUE!! EVERY `op in U2` HAS A CONSTANT ROW OR IGNORES INPUT 1!!**
    #   AND BY SYMMETRY (`swap_op`), EVERY `op in U2` HAS A CONSTANT COLUMN OR IGNORES INPUT 2!!
    #   Let's emit `d_u2_row_or_proj` (16-leaf Bool.rec, ~20 lines!) and `d_u2_base_left` + `d_u2_base_right`!
    row_or_proj = lambda op: or_f(
        or_f(B.idf(B.bool_t(), B.fst(B.fst(op)), B.snd(B.fst(op))), B.idf(B.bool_t(), B.fst(B.snd(op)), B.snd(B.snd(op)))),
        and_f(B.idf(B.bool_t(), B.fst(B.fst(op)), B.fst(B.snd(op))), B.idf(B.bool_t(), B.snd(B.fst(op)), B.snd(B.snd(op)))),
    )

    def _mk_u2_rop(op: Expr, hu2: Expr) -> Expr:
        F, T = B.false_v(), B.true_v()
        t00, t01, t10, t11 = B.fst(B.fst(op)), B.snd(B.fst(op)), B.fst(B.snd(op)), B.snd(B.snd(op))
        mk_op = lambda a, b, c, d: pair_f(B.prod(B.bool_t(), B.bool_t()), B.prod(B.bool_t(), B.bool_t()), pair_f(B.bool_t(), B.bool_t(), a, b), pair_f(B.bool_t(), B.bool_t(), c, d))

        def leaf(a: int, b: int, c: int, d: int) -> Expr:
            ea, eb, ec, ed = (T if a else F), (T if b else F), (T if c else F), (T if d else F)
            oe = mk_op(ea, eb, ec, ed)
            lt = or_f(B.idf(B.bool_t(), ea, eb), B.idf(B.bool_t(), ec, ed))
            rt = and_f(B.idf(B.bool_t(), ea, ec), B.idf(B.bool_t(), eb, ed))
            if a == b:
                return lam_const(B.app(B.const(cc.basis_u2_d), oe), inl_f(lt, rt, inl_f(B.idf(B.bool_t(), ea, eb), B.idf(B.bool_t(), ec, ed), B.refl_f(B.bool_t(), ea))))
            if c == d:
                return lam_const(B.app(B.const(cc.basis_u2_d), oe), inl_f(lt, rt, inr_f(B.idf(B.bool_t(), ea, eb), B.idf(B.bool_t(), ec, ed), B.refl_f(B.bool_t(), ec))))
            if a == c and b == d:
                return lam_const(B.app(B.const(cc.basis_u2_d), oe), inr_f(lt, rt, pair_f(B.idf(B.bool_t(), ea, ec), B.idf(B.bool_t(), eb, ed), B.refl_f(B.bool_t(), ea), B.refl_f(B.bool_t(), eb))))
            if (a, b, c, d) == (0, 1, 1, 0):
                return B.lam("hu", B.app(B.const(cc.basis_u2_d), oe), lambda hu: exfalso_f(row_or_proj(oe), B.app(B.fst(hu), B.refl_f(cc.op_b2_ty, cc.op_xor))))
            return B.lam("hu", B.app(B.const(cc.basis_u2_d), oe), lambda hu: exfalso_f(row_or_proj(oe), B.app(B.snd(hu), B.refl_f(cc.op_b2_ty, cc.op_xnor))))

        def rec4(depth: int, vals: List[Expr], bits: List[int]) -> Expr:
            if depth == 4:
                return leaf(bits[0], bits[1], bits[2], bits[3])
            scrut = (t00, t01, t10, t11)[depth]
            def mot(xv: Expr) -> Expr:
                cur = vals + [xv] + list((t00, t01, t10, t11)[depth + 1 :])
                oc = mk_op(cur[0], cur[1], cur[2], cur[3])
                return B.arrow(B.app(B.const(cc.basis_u2_d), oc), row_or_proj(oc))
            return B.bool_rec(B.lam(f"b{depth}", B.bool_t(), mot), rec4(depth + 1, vals + [F], bits + [0]), rec4(depth + 1, vals + [T], bits + [1]), scrut)

        return B.app(rec4(0, [], []), hu2)

    d_u2_rop = sb.add_import_def(
        B.pi("op", cc.op_b2_ty, lambda op: B.arrow(B.app(B.const(cc.basis_u2_d), op), row_or_proj(op))),
        B.lam("op", cc.op_b2_ty, lambda op: B.lam("hu", B.app(B.const(cc.basis_u2_d), op), lambda hu: _mk_u2_rop(op, hu))),
    )

    # Swap inputs of `op` (`swap_op((t00,t01),(t10,t11)) = ((t00,t10),(t01,t11))`) preserving `BasisU2`!
    d_swap_op = sb.add_import_def(
        B.arrow(cc.op_b2_ty, cc.op_b2_ty),
        B.lam("op", cc.op_b2_ty, lambda op: pair_f(B.prod(B.bool_t(), B.bool_t()), B.prod(B.bool_t(), B.bool_t()), pair_f(B.bool_t(), B.bool_t(), B.fst(B.fst(op)), B.fst(B.snd(op))), pair_f(B.bool_t(), B.bool_t(), B.snd(B.fst(op)), B.snd(B.snd(op))))),
    )
    d_eval_swap_op = sb.add_import_def(
        B.pis([("op", cc.op_b2_ty), ("a", B.bool_t()), ("b", B.bool_t())], lambda op, a, b: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.app(B.const(d_swap_op), op), a, b), B.app(B.const(cc.eval_b2), op, b, a))),
        B.lams(
            [("op", cc.op_b2_ty), ("a", B.bool_t()), ("b", B.bool_t())],
            lambda op, a, b: B.bool_rec(
                B.lam("av", B.bool_t(), lambda av: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.app(B.const(d_swap_op), op), av, b), B.app(B.const(cc.eval_b2), op, b, av))),
                B.bool_rec(B.lam("bv", B.bool_t(), lambda bv: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.app(B.const(d_swap_op), op), B.false_v(), bv), B.app(B.const(cc.eval_b2), op, bv, B.false_v()))), B.refl_f(B.bool_t(), B.fst(B.fst(op))), B.refl_f(B.bool_t(), B.fst(B.snd(op))), b),
                B.bool_rec(B.lam("bv", B.bool_t(), lambda bv: B.idf(B.bool_t(), B.app(B.const(cc.eval_b2), B.app(B.const(d_swap_op), op), B.true_v(), bv), B.app(B.const(cc.eval_b2), op, bv, B.true_v()))), B.refl_f(B.bool_t(), B.snd(B.fst(op))), B.refl_f(B.bool_t(), B.snd(B.snd(op))), b),
                a,
            ),
        ),
    )
    d_swap_u2 = sb.add_import_def(
        B.pi("op", cc.op_b2_ty, lambda op: B.arrow(B.app(B.const(cc.basis_u2_d), op), B.app(B.const(cc.basis_u2_d), B.app(B.const(d_swap_op), op)))),
        B.lam(
            "op", cc.op_b2_ty,
            lambda op: B.lam(
                "hu", B.app(B.const(cc.basis_u2_d), op),
                lambda hu: pair_f(
                    not_f(B.idf(cc.op_b2_ty, B.app(B.const(d_swap_op), op), cc.op_xor)),
                    not_f(B.idf(cc.op_b2_ty, B.app(B.const(d_swap_op), op), cc.op_xnor)),
                    B.lam("h", B.idf(cc.op_b2_ty, B.app(B.const(d_swap_op), op), cc.op_xor), lambda h: B.app(B.fst(hu), pr.cong(cc.op_b2_ty, cc.op_b2_ty, B.const(d_swap_op), B.app(B.const(d_swap_op), op), cc.op_xor, h))),
                    B.lam("h", B.idf(cc.op_b2_ty, B.app(B.const(d_swap_op), op), cc.op_xnor), lambda h: B.app(B.snd(hu), pr.cong(cc.op_b2_ty, cc.op_b2_ty, B.const(d_swap_op), B.app(B.const(d_swap_op), op), cc.op_xnor, h))),
                ),
            ),
        ),
    )

    # Helper: `eval_const_eq`: `a = b -> bool_if a b x == a`!
    d_bif_const = sb.add_import_def(
        B.pis([("a", B.bool_t()), ("b", B.bool_t()), ("c", B.bool_t())], lambda a, b, c: B.arrow(B.idf(B.bool_t(), a, b), B.idf(B.bool_t(), bool_if(B.bool_t(), a, b, c), a))),
        B.lams([("a", B.bool_t()), ("b", B.bool_t()), ("c", B.bool_t())], lambda a, b, c: B.lam("h", B.idf(B.bool_t(), a, b), lambda h: B.bool_rec(B.lam("cv", B.bool_t(), lambda cv: B.idf(B.bool_t(), bool_if(B.bool_t(), a, b, cv), a)), B.refl_f(B.bool_t(), a), pr.sym(B.bool_t(), a, b, h), c))),
    )
    # Helper: `not_xor4_ext`: if `∀ x, f x = g x` and `NotXor4 f`, then `NotXor4 g`!
    d_not_xor4_ext = sb.add_import_def(
        B.pis([("f", cc.boolfn_ty), ("g", cc.boolfn_ty)], lambda f, g: B.arrow(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(f, x), B.app(g, x))), B.arrow(not_xor4(f), not_xor4(g)))),
        B.lams(
            [("f", cc.boolfn_ty), ("g", cc.boolfn_ty)],
            lambda f, g: B.lam(
                "heq", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(f, x), B.app(g, x))),
                lambda heq: B.lam(
                    "hf", not_xor4(f),
                    lambda hf: (
                        lambda bridge: pr.or_elim(
                            or_f(B.idf(B.bool_t(), B.app(f, B.const(a_00)), B.app(f, B.const(a_01))), B.idf(B.bool_t(), B.app(f, B.const(a_10)), B.app(f, B.const(a_11)))),
                            or_f(B.idf(B.bool_t(), B.app(f, B.const(a_00)), B.app(f, B.const(a_10))), B.idf(B.bool_t(), B.app(f, B.const(a_01)), B.app(f, B.const(a_11)))),
                            not_xor4(g),
                            B.lam("hl", or_f(B.idf(B.bool_t(), B.app(f, B.const(a_00)), B.app(f, B.const(a_01))), B.idf(B.bool_t(), B.app(f, B.const(a_10)), B.app(f, B.const(a_11)))), lambda hl: pr.or_elim(B.idf(B.bool_t(), B.app(f, B.const(a_00)), B.app(f, B.const(a_01))), B.idf(B.bool_t(), B.app(f, B.const(a_10)), B.app(f, B.const(a_11))), not_xor4(g), B.lam("e", B.idf(B.bool_t(), B.app(f, B.const(a_00)), B.app(f, B.const(a_01))), lambda e: inl_f(or_f(B.idf(B.bool_t(), B.app(g, B.const(a_00)), B.app(g, B.const(a_01))), B.idf(B.bool_t(), B.app(g, B.const(a_10)), B.app(g, B.const(a_11)))), or_f(B.idf(B.bool_t(), B.app(g, B.const(a_00)), B.app(g, B.const(a_10))), B.idf(B.bool_t(), B.app(g, B.const(a_01)), B.app(g, B.const(a_11)))), inl_f(B.idf(B.bool_t(), B.app(g, B.const(a_00)), B.app(g, B.const(a_01))), B.idf(B.bool_t(), B.app(g, B.const(a_10)), B.app(g, B.const(a_11))), bridge(B.const(a_00), B.const(a_01), e)))), B.lam("e", B.idf(B.bool_t(), B.app(f, B.const(a_10)), B.app(f, B.const(a_11))), lambda e: inl_f(or_f(B.idf(B.bool_t(), B.app(g, B.const(a_00)), B.app(g, B.const(a_01))), B.idf(B.bool_t(), B.app(g, B.const(a_10)), B.app(g, B.const(a_11)))), or_f(B.idf(B.bool_t(), B.app(g, B.const(a_00)), B.app(g, B.const(a_10))), B.idf(B.bool_t(), B.app(g, B.const(a_01)), B.app(g, B.const(a_11)))), inr_f(B.idf(B.bool_t(), B.app(g, B.const(a_00)), B.app(g, B.const(a_01))), B.idf(B.bool_t(), B.app(g, B.const(a_10)), B.app(g, B.const(a_11))), bridge(B.const(a_10), B.const(a_11), e)))), hl)),
                            B.lam("hr", or_f(B.idf(B.bool_t(), B.app(f, B.const(a_00)), B.app(f, B.const(a_10))), B.idf(B.bool_t(), B.app(f, B.const(a_01)), B.app(f, B.const(a_11)))), lambda hr: pr.or_elim(B.idf(B.bool_t(), B.app(f, B.const(a_00)), B.app(f, B.const(a_10))), B.idf(B.bool_t(), B.app(f, B.const(a_01)), B.app(f, B.const(a_11))), not_xor4(g), B.lam("e", B.idf(B.bool_t(), B.app(f, B.const(a_00)), B.app(f, B.const(a_10))), lambda e: inr_f(or_f(B.idf(B.bool_t(), B.app(g, B.const(a_00)), B.app(g, B.const(a_01))), B.idf(B.bool_t(), B.app(g, B.const(a_10)), B.app(g, B.const(a_11)))), or_f(B.idf(B.bool_t(), B.app(g, B.const(a_00)), B.app(g, B.const(a_10))), B.idf(B.bool_t(), B.app(g, B.const(a_01)), B.app(g, B.const(a_11)))), inl_f(B.idf(B.bool_t(), B.app(g, B.const(a_00)), B.app(g, B.const(a_10))), B.idf(B.bool_t(), B.app(g, B.const(a_01)), B.app(g, B.const(a_11))), bridge(B.const(a_00), B.const(a_10), e)))), B.lam("e", B.idf(B.bool_t(), B.app(f, B.const(a_01)), B.app(f, B.const(a_11))), lambda e: inr_f(or_f(B.idf(B.bool_t(), B.app(g, B.const(a_00)), B.app(g, B.const(a_01))), B.idf(B.bool_t(), B.app(g, B.const(a_10)), B.app(g, B.const(a_11)))), or_f(B.idf(B.bool_t(), B.app(g, B.const(a_00)), B.app(g, B.const(a_10))), B.idf(B.bool_t(), B.app(g, B.const(a_01)), B.app(g, B.const(a_11)))), inr_f(B.idf(B.bool_t(), B.app(g, B.const(a_00)), B.app(g, B.const(a_10))), B.idf(B.bool_t(), B.app(g, B.const(a_01)), B.app(g, B.const(a_11))), bridge(B.const(a_01), B.const(a_11), e)))), hr)),
                            hf,
                        )
                    )(lambda x1, x2, e: pr.trans(B.bool_t(), B.app(g, x1), B.app(f, x1), B.app(g, x2), pr.sym(B.bool_t(), B.app(f, x1), B.app(g, x1), B.app(heq, x1)), pr.trans(B.bool_t(), B.app(f, x1), B.app(f, x2), B.app(g, x2), e, B.app(heq, x2)))),
                ),
            ),
        ),
    )

    # Lemma 1d: `d_u2_rop_on_var`: for `op in U2` and `f` with `NotXor4 f`, BOTH `op(x0, f)` AND `op(x1, f)` satisfy `NotXor4`!
    def _mk_op_var_nx(is_x1: bool) -> ImportHandle:
        v_e = B.nat_lit(1) if is_x1 else B.zero()

        def _body(op: Expr, f: Expr, hu2: Expr, hnf: Expr) -> Expr:
            g = B.lam("x", cc.assign_ty, lambda x: B.app(B.const(cc.eval_b2), op, B.app(x, v_e), B.app(f, x)))
            t00, t01, t10, t11 = B.fst(B.fst(op)), B.snd(B.fst(op)), B.fst(B.snd(op)), B.snd(B.snd(op))
            lt = or_f(B.idf(B.bool_t(), B.app(g, B.const(a_00)), B.app(g, B.const(a_01))), B.idf(B.bool_t(), B.app(g, B.const(a_10)), B.app(g, B.const(a_11))))
            rt = or_f(B.idf(B.bool_t(), B.app(g, B.const(a_00)), B.app(g, B.const(a_10))), B.idf(B.bool_t(), B.app(g, B.const(a_01)), B.app(g, B.const(a_11))))

            def _on_r0(h0: Expr) -> Expr:
                # row 0 constant: t00 = t01 -> eval op F b == t00 for all b!
                if not is_x1:
                    # x0(00)=F, x0(01)=F -> g 00 = t00 = g 01!
                    eq01 = pr.trans(B.bool_t(), B.app(g, B.const(a_00)), t00, B.app(g, B.const(a_01)), B.app(B.const(d_bif_const), t00, t01, B.app(f, B.const(a_00)), h0), pr.sym(B.bool_t(), B.app(g, B.const(a_01)), t00, B.app(B.const(d_bif_const), t00, t01, B.app(f, B.const(a_01)), h0)))
                    return inl_f(lt, rt, inl_f(B.idf(B.bool_t(), B.app(g, B.const(a_00)), B.app(g, B.const(a_01))), B.idf(B.bool_t(), B.app(g, B.const(a_10)), B.app(g, B.const(a_11))), eq01))
                # x1(00)=F, x1(10)=F -> g 00 = t00 = g 10!
                eq02 = pr.trans(B.bool_t(), B.app(g, B.const(a_00)), t00, B.app(g, B.const(a_10)), B.app(B.const(d_bif_const), t00, t01, B.app(f, B.const(a_00)), h0), pr.sym(B.bool_t(), B.app(g, B.const(a_10)), t00, B.app(B.const(d_bif_const), t00, t01, B.app(f, B.const(a_10)), h0)))
                return inr_f(lt, rt, inl_f(B.idf(B.bool_t(), B.app(g, B.const(a_00)), B.app(g, B.const(a_10))), B.idf(B.bool_t(), B.app(g, B.const(a_01)), B.app(g, B.const(a_11))), eq02))

            def _on_r1(h1: Expr) -> Expr:
                # row 1 constant: t10 = t11 -> eval op T b == t10!
                if not is_x1:
                    eq23 = pr.trans(B.bool_t(), B.app(g, B.const(a_10)), t10, B.app(g, B.const(a_11)), B.app(B.const(d_bif_const), t10, t11, B.app(f, B.const(a_10)), h1), pr.sym(B.bool_t(), B.app(g, B.const(a_11)), t10, B.app(B.const(d_bif_const), t10, t11, B.app(f, B.const(a_11)), h1)))
                    return inl_f(lt, rt, inr_f(B.idf(B.bool_t(), B.app(g, B.const(a_00)), B.app(g, B.const(a_01))), B.idf(B.bool_t(), B.app(g, B.const(a_10)), B.app(g, B.const(a_11))), eq23))
                eq13 = pr.trans(B.bool_t(), B.app(g, B.const(a_01)), t10, B.app(g, B.const(a_11)), B.app(B.const(d_bif_const), t10, t11, B.app(f, B.const(a_01)), h1), pr.sym(B.bool_t(), B.app(g, B.const(a_11)), t10, B.app(B.const(d_bif_const), t10, t11, B.app(f, B.const(a_11)), h1)))
                return inr_f(lt, rt, inr_f(B.idf(B.bool_t(), B.app(g, B.const(a_00)), B.app(g, B.const(a_10))), B.idf(B.bool_t(), B.app(g, B.const(a_01)), B.app(g, B.const(a_11))), eq13))

            def _on_proj(hp: Expr) -> Expr:
                # t00 = t10 AND t01 = t11 -> eval_b2 op a b == bool_if t00 t01 b for all a, b!
                fn_b = B.lam("b", B.bool_t(), lambda b: bool_if(B.bool_t(), t00, t01, b))
                h_ext = B.lam(
                    "x", cc.assign_ty,
                    lambda x: B.bool_rec(
                        B.lam("av", B.bool_t(), lambda av: B.idf(B.bool_t(), bool_if(B.bool_t(), t00, t01, B.app(f, x)), B.app(B.const(cc.eval_b2), op, av, B.app(f, x)))),
                        B.refl_f(B.bool_t(), bool_if(B.bool_t(), t00, t01, B.app(f, x))),
                        pr.trans(
                            B.bool_t(), bool_if(B.bool_t(), t00, t01, B.app(f, x)), bool_if(B.bool_t(), t10, t01, B.app(f, x)), bool_if(B.bool_t(), t10, t11, B.app(f, x)),
                            pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_if(B.bool_t(), u, t01, B.app(f, x))), t00, t10, B.fst(hp)),
                            pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_if(B.bool_t(), t10, u, B.app(f, x))), t01, t11, B.snd(hp)),
                        ),
                        B.app(x, v_e),
                    ),
                )
                return B.app(B.const(d_not_xor4_ext), B.lam("x", cc.assign_ty, lambda x: B.app(fn_b, B.app(f, x))), g, h_ext, B.app(B.const(d_not_xor4_map), fn_b, f, hnf))

            return pr.or_elim(
                or_f(B.idf(B.bool_t(), t00, t01), B.idf(B.bool_t(), t10, t11)),
                and_f(B.idf(B.bool_t(), t00, t10), B.idf(B.bool_t(), t01, t11)),
                not_xor4(g),
                B.lam("hl", or_f(B.idf(B.bool_t(), t00, t01), B.idf(B.bool_t(), t10, t11)), lambda hl: pr.or_elim(B.idf(B.bool_t(), t00, t01), B.idf(B.bool_t(), t10, t11), not_xor4(g), B.lam("h0", B.idf(B.bool_t(), t00, t01), _on_r0), B.lam("h1", B.idf(B.bool_t(), t10, t11), _on_r1), hl)),
                B.lam("hp", and_f(B.idf(B.bool_t(), t00, t10), B.idf(B.bool_t(), t01, t11)), _on_proj),
                B.app(B.const(d_u2_rop), op, hu2),
            )

        return sb.add_import_def(
            B.pis([("op", cc.op_b2_ty), ("f", cc.boolfn_ty)], lambda op, f: B.arrow(B.app(B.const(cc.basis_u2_d), op), B.arrow(not_xor4(f), not_xor4(B.lam("x", cc.assign_ty, lambda x: B.app(B.const(cc.eval_b2), op, B.app(x, v_e), B.app(f, x))))))),
            B.lams([("op", cc.op_b2_ty), ("f", cc.boolfn_ty)], lambda op, f: B.lam("hu", B.app(B.const(cc.basis_u2_d), op), lambda hu: B.lam("hf", not_xor4(f), lambda hf: _body(op, f, hu, hf)))),
        )

    d_u2_x0_nx = _mk_op_var_nx(False)
    d_u2_x1_nx = _mk_op_var_nx(True)

    # Lemma 1e: `d_u2_base_left`: for ANY `op in U2`, ANY `w : Nat`, ANY `f` with `NotXor4 f`:
    #   `NotXor4 (λ x. eval_b2 op (eval_init x w) (f x))`!
    d_u2_base_left = sb.add_import_def(
        B.pis([("op", cc.op_b2_ty), ("w", B.nat()), ("f", cc.boolfn_ty)], lambda op, w, f: B.arrow(B.app(B.const(cc.basis_u2_d), op), B.arrow(not_xor4(f), not_xor4(B.lam("x", cc.assign_ty, lambda x: B.app(B.const(cc.eval_b2), op, B.app(B.const(cc.eval_init_d), x, w), B.app(f, x))))))),
        B.lams(
            [("op", cc.op_b2_ty), ("w", B.nat()), ("f", cc.boolfn_ty)],
            lambda op, w, f: B.lam(
                "hu", B.app(B.const(cc.basis_u2_d), op),
                lambda hu: B.lam(
                    "hf", not_xor4(f),
                    lambda hf: B.nat_rec(
                        B.lam("wv", B.nat(), lambda wv: not_xor4(B.lam("x", cc.assign_ty, lambda x: B.app(B.const(cc.eval_b2), op, B.app(B.const(cc.eval_init_d), x, wv), B.app(f, x))))),
                        B.app(B.const(d_not_xor4_map), B.lam("b", B.bool_t(), lambda b: B.app(B.const(cc.eval_b2), op, B.false_v(), b)), f, hf),
                        B.lam(
                            "w1", B.nat(),
                            lambda w1: lam_const(
                                not_xor4(B.lam("x", cc.assign_ty, lambda x: B.app(B.const(cc.eval_b2), op, B.app(B.const(cc.eval_init_d), x, w1), B.app(f, x)))),
                                B.nat_rec(
                                    B.lam("u", B.nat(), lambda u: not_xor4(B.lam("x", cc.assign_ty, lambda x: B.app(B.const(cc.eval_b2), op, B.app(B.const(cc.eval_init_d), x, B.succ(u)), B.app(f, x))))),
                                    B.app(B.const(d_not_xor4_map), B.lam("b", B.bool_t(), lambda b: B.app(B.const(cc.eval_b2), op, B.true_v(), b)), f, hf),
                                    B.lam(
                                        "idx", B.nat(),
                                        lambda idx: lam_const(
                                            not_xor4(B.lam("x", cc.assign_ty, lambda x: B.app(B.const(cc.eval_b2), op, B.app(B.const(cc.eval_init_d), x, B.succ(idx)), B.app(f, x)))),
                                            B.nat_rec(
                                                B.lam("k", B.nat(), lambda k: not_xor4(B.lam("x", cc.assign_ty, lambda x: B.app(B.const(cc.eval_b2), op, B.app(x, k), B.app(f, x))))),
                                                B.app(B.const(d_u2_x0_nx), op, f, hu, hf),
                                                B.lam(
                                                    "k1", B.nat(),
                                                    lambda k1: lam_const(
                                                        not_xor4(B.lam("x", cc.assign_ty, lambda x: B.app(B.const(cc.eval_b2), op, B.app(x, k1), B.app(f, x)))),
                                                        B.nat_rec(
                                                            B.lam("m", B.nat(), lambda m: not_xor4(B.lam("x", cc.assign_ty, lambda x: B.app(B.const(cc.eval_b2), op, B.app(x, B.succ(m)), B.app(f, x))))),
                                                            B.app(B.const(d_u2_x1_nx), op, f, hu, hf),
                                                            # idx >= 2: on a_00..a_11, x (k2+2) == false definitionally!
                                                            B.lam("k2", B.nat(), lambda k2: lam_const(not_xor4(B.lam("x", cc.assign_ty, lambda x: B.app(B.const(cc.eval_b2), op, B.app(x, B.succ(k2)), B.app(f, x)))), B.app(B.const(d_not_xor4_map), B.lam("b", B.bool_t(), lambda b: B.app(B.const(cc.eval_b2), op, B.false_v(), b)), f, hf))),
                                                            k1,
                                                        ),
                                                    ),
                                                ),
                                                idx,
                                            ),
                                        ),
                                    ),
                                    w1,
                                ),
                            ),
                        ),
                        w,
                    ),
                ),
            ),
        ),
    )

    # Lemma 1f: `d_u2_base_right`: symmetric closure `eval_b2 op (f x) (eval_init x w)` via `d_swap_op`!
    d_u2_base_right = sb.add_import_def(
        B.pis([("op", cc.op_b2_ty), ("w", B.nat()), ("f", cc.boolfn_ty)], lambda op, w, f: B.arrow(B.app(B.const(cc.basis_u2_d), op), B.arrow(not_xor4(f), not_xor4(B.lam("x", cc.assign_ty, lambda x: B.app(B.const(cc.eval_b2), op, B.app(f, x), B.app(B.const(cc.eval_init_d), x, w))))))),
        B.lams(
            [("op", cc.op_b2_ty), ("w", B.nat()), ("f", cc.boolfn_ty)],
            lambda op, w, f: B.lam(
                "hu", B.app(B.const(cc.basis_u2_d), op),
                lambda hu: B.lam(
                    "hf", not_xor4(f),
                    lambda hf: B.app(
                        B.const(d_not_xor4_ext),
                        B.lam("x", cc.assign_ty, lambda x: B.app(B.const(cc.eval_b2), B.app(B.const(d_swap_op), op), B.app(B.const(cc.eval_init_d), x, w), B.app(f, x))),
                        B.lam("x", cc.assign_ty, lambda x: B.app(B.const(cc.eval_b2), op, B.app(f, x), B.app(B.const(cc.eval_init_d), x, w))),
                        B.lam("x", cc.assign_ty, lambda x: B.app(B.const(d_eval_swap_op), op, B.app(B.const(cc.eval_init_d), x, w), B.app(f, x))),
                        B.app(B.const(d_u2_base_left), B.app(B.const(d_swap_op), op), w, f, B.app(B.const(d_swap_u2), op, hu), hf),
                    ),
                ),
            ),
        ),
    )

    # Lemma 1g: `d_par2_not_nx`: `neg ^ PARITY_2` VIOLATES `NotXor4`!
    def _mk_par2_not_nx(neg: Expr, f: Expr, heq: Expr, hnx: Expr) -> Expr:
        # Case-split neg : Bool so `bool_xor neg (parity 2 a_ij)` reduces to concrete F/T!
        def _branch(neg_b: bool) -> Expr:
            nb = B.true_v() if neg_b else B.false_v()
            # parity 2 on (00, 01, 10, 11) is (F, T, T, F); neg ^ parity_2 is (nb, !nb, !nb, nb)
            p_same = B.true_v() if neg_b else B.false_v()
            p_diff = B.false_v() if neg_b else B.true_v()

            def _contra(e_ab: Expr, xa: Expr, xb: Expr, a_is_same: bool) -> Expr:
                # f xa = p_a, f xb = p_b (opposite booleans), e_ab : f xa = f xb -> Empty
                pa = p_same if a_is_same else p_diff
                pb = p_diff if a_is_same else p_same
                ea_fn = B.app(heq, xa)  # f xa = pa
                eb_fn = B.app(heq, xb)  # f xb = pb
                eq_p = pr.trans(B.bool_t(), pa, B.app(f, xa), pb, pr.sym(B.bool_t(), B.app(f, xa), pa, ea_fn), pr.trans(B.bool_t(), B.app(f, xa), B.app(f, xb), pb, e_ab, eb_fn))
                if (neg_b and a_is_same) or ((not neg_b) and (not a_is_same)):
                    return pr.true_ne_false(eq_p)
                return pr.false_ne_true(eq_p)

            return B.lam(
                "heq_b", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(f, x), bool_xor(nb, B.app(B.const(cc.parity_fn_d), B.nat_lit(2), x)))),
                lambda heq_b: B.lam(
                    "hnx_b", not_xor4(f),
                    lambda hnx_b: (
                        lambda bridge: pr.or_elim(
                            or_f(B.idf(B.bool_t(), B.app(f, B.const(a_00)), B.app(f, B.const(a_01))), B.idf(B.bool_t(), B.app(f, B.const(a_10)), B.app(f, B.const(a_11)))),
                            or_f(B.idf(B.bool_t(), B.app(f, B.const(a_00)), B.app(f, B.const(a_10))), B.idf(B.bool_t(), B.app(f, B.const(a_01)), B.app(f, B.const(a_11)))),
                            B.empty(),
                            B.lam("hl", or_f(B.idf(B.bool_t(), B.app(f, B.const(a_00)), B.app(f, B.const(a_01))), B.idf(B.bool_t(), B.app(f, B.const(a_10)), B.app(f, B.const(a_11)))), lambda hl: pr.or_elim(B.idf(B.bool_t(), B.app(f, B.const(a_00)), B.app(f, B.const(a_01))), B.idf(B.bool_t(), B.app(f, B.const(a_10)), B.app(f, B.const(a_11))), B.empty(), B.lam("e", B.idf(B.bool_t(), B.app(f, B.const(a_00)), B.app(f, B.const(a_01))), lambda e: bridge(e, B.const(a_00), B.const(a_01), True)), B.lam("e", B.idf(B.bool_t(), B.app(f, B.const(a_10)), B.app(f, B.const(a_11))), lambda e: bridge(e, B.const(a_10), B.const(a_11), False)), hl)),
                            B.lam("hr", or_f(B.idf(B.bool_t(), B.app(f, B.const(a_00)), B.app(f, B.const(a_10))), B.idf(B.bool_t(), B.app(f, B.const(a_01)), B.app(f, B.const(a_11)))), lambda hr: pr.or_elim(B.idf(B.bool_t(), B.app(f, B.const(a_00)), B.app(f, B.const(a_10))), B.idf(B.bool_t(), B.app(f, B.const(a_01)), B.app(f, B.const(a_11))), B.empty(), B.lam("e", B.idf(B.bool_t(), B.app(f, B.const(a_00)), B.app(f, B.const(a_10))), lambda e: bridge(e, B.const(a_00), B.const(a_10), True)), B.lam("e", B.idf(B.bool_t(), B.app(f, B.const(a_01)), B.app(f, B.const(a_11))), lambda e: bridge(e, B.const(a_01), B.const(a_11), False)), hr)),
                            hnx_b,
                        )
                    )(lambda e_ab, xa, xb, a_same: (
                        lambda pa, pb: (
                            (lambda eq_p: pr.true_ne_false(eq_p) if ((neg_b and a_same) or ((not neg_b) and (not a_same))) else pr.false_ne_true(eq_p))(
                                pr.trans(B.bool_t(), pa, B.app(f, xa), pb, pr.sym(B.bool_t(), B.app(f, xa), pa, B.app(heq_b, xa)), pr.trans(B.bool_t(), B.app(f, xa), B.app(f, xb), pb, e_ab, B.app(heq_b, xb)))
                            )
                        )
                    )(p_same if a_same else p_diff, p_diff if a_same else p_same)),
                ),
            )

        return B.app(
            B.bool_rec(
                B.lam("nb", B.bool_t(), lambda nb: B.arrow(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(f, x), bool_xor(nb, B.app(B.const(cc.parity_fn_d), B.nat_lit(2), x)))), B.arrow(not_xor4(f), B.empty()))),
                _branch(False),
                _branch(True),
                neg,
            ),
            heq, hnx,
        )

    d_par2_not_nx = sb.add_import_def(
        B.pis([("neg", B.bool_t()), ("f", cc.boolfn_ty)], lambda neg, f: B.arrow(B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(f, x), bool_xor(neg, B.app(B.const(cc.parity_fn_d), B.nat_lit(2), x)))), B.arrow(not_xor4(f), B.empty()))),
        B.lams([("neg", B.bool_t()), ("f", cc.boolfn_ty)], lambda neg, f: B.lam("heq", B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(f, x), bool_xor(neg, B.app(B.const(cc.parity_fn_d), B.nat_lit(2), x)))), lambda heq: B.lam("hnx", not_xor4(f), lambda hnx: _mk_par2_not_nx(neg, f, heq, hnx)))),
    )

    # Lemma 1h: Every 1-gate U2 wire table satisfies `NotXor4` (`d_u2_tbl1_nx`)!
    gates_ty = B.arrow(B.nat(), cc.gate_ty)
    d_u2_tbl1_nx = sb.add_import_def(
        B.pis([("gates", gates_ty), ("w", B.nat())], lambda gates, w: B.arrow(B.app(B.const(cc.basis_u2_d), B.fst(B.app(gates, B.zero()))), not_xor4(B.lam("x", cc.assign_ty, lambda x: B.app(B.const(cc.eval_table_d), B.nat_lit(2), gates, x, B.nat_lit(1), w))))),
        B.lams(
            [("gates", gates_ty), ("w", B.nat())],
            lambda gates, w: B.lam(
                "hu0", B.app(B.const(cc.basis_u2_d), B.fst(B.app(gates, B.zero()))),
                lambda hu0: (
                    lambda g0_op, u0, v0: B.bool_rec(
                        B.lam("b", B.bool_t(), lambda b: not_xor4(B.lam("x", cc.assign_ty, lambda x: bool_if(B.bool_t(), B.app(B.const(cc.eval_init_d), x, w), B.app(B.const(cc.eval_b2), g0_op, B.app(B.const(cc.eval_init_d), x, u0), B.app(B.const(cc.eval_init_d), x, v0)), b)))),
                        B.app(B.const(d_init_not_xor4), w),
                        B.app(B.const(d_u2_base_left), g0_op, u0, B.lam("x", cc.assign_ty, lambda x: B.app(B.const(cc.eval_init_d), x, v0)), hu0, B.app(B.const(d_init_not_xor4), v0)),
                        pr.eq_b(w, B.nat_lit(4)),
                    )
                )(B.fst(B.app(gates, B.zero())), B.fst(B.snd(B.app(gates, B.zero()))), B.snd(B.snd(B.app(gates, B.zero())))),
            ),
        ),
    )

    # Lemma 1i: Output of gate 1 in a 2-gate U2 circuit satisfies `NotXor4` (`d_u2_g1_nx`)!
    d_u2_g1_nx = sb.add_import_def(
        B.pi(
            "gates", gates_ty,
            lambda gates: B.arrow(
                B.app(B.const(cc.basis_u2_d), B.fst(B.app(gates, B.zero()))),
                B.arrow(
                    B.app(B.const(cc.basis_u2_d), B.fst(B.app(gates, B.nat_lit(1)))),
                    not_xor4(B.lam("x", cc.assign_ty, lambda x: B.app(B.const(cc.eval_b2), B.fst(B.app(gates, B.nat_lit(1))), B.app(B.const(cc.eval_table_d), B.nat_lit(2), gates, x, B.nat_lit(1), B.fst(B.snd(B.app(gates, B.nat_lit(1))))), B.app(B.const(cc.eval_table_d), B.nat_lit(2), gates, x, B.nat_lit(1), B.snd(B.snd(B.app(gates, B.nat_lit(1)))))))),
                ),
            ),
        ),
        B.lam(
            "gates", gates_ty,
            lambda gates: B.lam(
                "hu0", B.app(B.const(cc.basis_u2_d), B.fst(B.app(gates, B.zero()))),
                lambda hu0: B.lam(
                    "hu1", B.app(B.const(cc.basis_u2_d), B.fst(B.app(gates, B.nat_lit(1)))),
                    lambda hu1: (
                        lambda op0, u0, v0, op1, u1, v1: (
                            lambda g0_fn, hg0: B.bool_rec(
                                B.lam("bu", B.bool_t(), lambda bu: not_xor4(B.lam("x", cc.assign_ty, lambda x: B.app(B.const(cc.eval_b2), op1, bool_if(B.bool_t(), B.app(B.const(cc.eval_init_d), x, u1), B.app(g0_fn, x), bu), B.app(B.const(cc.eval_table_d), B.nat_lit(2), gates, x, B.nat_lit(1), v1))))),
                                # u1 != 4 -> left input is base wire `eval_init x u1`!
                                B.app(B.const(d_u2_base_left), op1, u1, B.lam("x", cc.assign_ty, lambda x: B.app(B.const(cc.eval_table_d), B.nat_lit(2), gates, x, B.nat_lit(1), v1)), hu1, B.app(B.const(d_u2_tbl1_nx), gates, v1, hu0)),
                                # u1 == 4 -> left input is g0_fn; split on v1 == 4!
                                B.bool_rec(
                                    B.lam("bv", B.bool_t(), lambda bv: not_xor4(B.lam("x", cc.assign_ty, lambda x: B.app(B.const(cc.eval_b2), op1, B.app(g0_fn, x), bool_if(B.bool_t(), B.app(B.const(cc.eval_init_d), x, v1), B.app(g0_fn, x), bv))))),
                                    # v1 != 4 -> right input is base wire `eval_init x v1`!
                                    B.app(B.const(d_u2_base_right), op1, v1, g0_fn, hu1, hg0),
                                    # v1 == 4 -> BOTH inputs are `g0_fn`!
                                    B.app(B.const(d_not_xor4_map), B.lam("b", B.bool_t(), lambda b: B.app(B.const(cc.eval_b2), op1, b, b)), g0_fn, hg0),
                                    pr.eq_b(v1, B.nat_lit(4)),
                                ),
                                pr.eq_b(u1, B.nat_lit(4)),
                            )
                        )(
                            B.lam("x", cc.assign_ty, lambda x: B.app(B.const(cc.eval_b2), op0, B.app(B.const(cc.eval_init_d), x, u0), B.app(B.const(cc.eval_init_d), x, v0))),
                            B.app(B.const(d_u2_base_left), op0, u0, B.lam("x", cc.assign_ty, lambda x: B.app(B.const(cc.eval_init_d), x, v0)), hu0, B.app(B.const(d_init_not_xor4), v0)),
                        )
                    )(
                        B.fst(B.app(gates, B.zero())), B.fst(B.snd(B.app(gates, B.zero()))), B.snd(B.snd(B.app(gates, B.zero()))),
                        B.fst(B.app(gates, B.nat_lit(1))), B.fst(B.snd(B.app(gates, B.nat_lit(1)))), B.snd(B.snd(B.app(gates, B.nat_lit(1)))),
                    ),
                ),
            ),
        ),
    )

    # Lemma 1j: Every 2-gate U2 wire table satisfies `NotXor4` (`d_u2_tbl2_nx`)!
    d_u2_tbl2_nx = sb.add_import_def(
        B.pis(
            [("gates", gates_ty), ("w", B.nat())],
            lambda gates, w: B.arrow(
                B.app(B.const(cc.basis_u2_d), B.fst(B.app(gates, B.zero()))),
                B.arrow(
                    B.app(B.const(cc.basis_u2_d), B.fst(B.app(gates, B.nat_lit(1)))),
                    not_xor4(B.lam("x", cc.assign_ty, lambda x: B.app(B.const(cc.eval_table_d), B.nat_lit(2), gates, x, B.nat_lit(2), w))),
                ),
            ),
        ),
        B.lams(
            [("gates", gates_ty), ("w", B.nat())],
            lambda gates, w: B.lam(
                "hu0", B.app(B.const(cc.basis_u2_d), B.fst(B.app(gates, B.zero()))),
                lambda hu0: B.lam(
                    "hu1", B.app(B.const(cc.basis_u2_d), B.fst(B.app(gates, B.nat_lit(1)))),
                    lambda hu1: B.bool_rec(
                        B.lam("b", B.bool_t(), lambda b: not_xor4(B.lam("x", cc.assign_ty, lambda x: bool_if(B.bool_t(), B.app(B.const(cc.eval_table_d), B.nat_lit(2), gates, x, B.nat_lit(1), w), B.app(B.const(cc.eval_b2), B.fst(B.app(gates, B.nat_lit(1))), B.app(B.const(cc.eval_table_d), B.nat_lit(2), gates, x, B.nat_lit(1), B.fst(B.snd(B.app(gates, B.nat_lit(1))))), B.app(B.const(cc.eval_table_d), B.nat_lit(2), gates, x, B.nat_lit(1), B.snd(B.snd(B.app(gates, B.nat_lit(1)))))), b)))),
                        B.app(B.const(d_u2_tbl1_nx), gates, w, hu0),
                        B.app(B.const(d_u2_g1_nx), gates, hu0, hu1),
                        pr.eq_b(w, B.nat_lit(5)),
                    ),
                ),
            ),
        ),
    )

    # Theorem 2 (100% CLOSED!): `u2_parity_n2_exact_lb_3`: `∀ neg s C, InBasis U2 C -> Computes C (neg^PARITY_2) -> 3 <= s`!
    d_u2_par2_lb_3 = sb.add_import_def(
        B.pis(
            [("neg", B.bool_t()), ("s", B.nat())],
            lambda neg, s: B.pi("C", cc.circuit_ty(B.nat_lit(2), s), lambda C: B.arrow(cc.in_basis(B.nat_lit(2), s, B.const(cc.basis_u2_d), C), B.arrow(cc.computes(B.nat_lit(2), s, C, B.lam("x", cc.assign_ty, lambda x: bool_xor(neg, B.app(B.const(cc.parity_fn_d), B.nat_lit(2), x)))), pr.nat_le(B.nat_lit(3), s)))),
        ),
        B.lam(
            "neg", B.bool_t(),
            lambda neg: B.lam(
                "s", B.nat(),
                lambda s: B.nat_rec(
                    B.lam("sv", B.nat(), lambda sv: B.pi("C", cc.circuit_ty(B.nat_lit(2), sv), lambda C: B.arrow(cc.in_basis(B.nat_lit(2), sv, B.const(cc.basis_u2_d), C), B.arrow(cc.computes(B.nat_lit(2), sv, C, B.lam("x", cc.assign_ty, lambda x: bool_xor(neg, B.app(B.const(cc.parity_fn_d), B.nat_lit(2), x)))), pr.nat_le(B.nat_lit(3), sv))))),
                    # s = 0
                    B.lam("C", cc.circuit_ty(B.nat_lit(2), B.zero()), lambda C: lam_const(cc.in_basis(B.nat_lit(2), B.zero(), B.const(cc.basis_u2_d), C), B.lam("hc", cc.computes(B.nat_lit(2), B.zero(), C, B.lam("x", cc.assign_ty, lambda x: bool_xor(neg, B.app(B.const(cc.parity_fn_d), B.nat_lit(2), x)))), lambda hc: exfalso_f(pr.nat_le(B.nat_lit(3), B.zero()), B.app(B.const(d_par2_not_nx), neg, B.lam("x", cc.assign_ty, lambda x: cc.eval_circuit(B.nat_lit(2), B.zero(), C, x)), hc, B.app(B.const(d_init_not_xor4), B.fst(B.snd(C)))))))),
                    B.lam(
                        "s1", B.nat(),
                        lambda s1: lam_const(
                            B.pi("C", cc.circuit_ty(B.nat_lit(2), s1), lambda C: B.arrow(cc.in_basis(B.nat_lit(2), s1, B.const(cc.basis_u2_d), C), B.arrow(cc.computes(B.nat_lit(2), s1, C, B.lam("x", cc.assign_ty, lambda x: bool_xor(neg, B.app(B.const(cc.parity_fn_d), B.nat_lit(2), x)))), pr.nat_le(B.nat_lit(3), s1)))),
                            B.nat_rec(
                                B.lam("u", B.nat(), lambda u: B.pi("C", cc.circuit_ty(B.nat_lit(2), B.succ(u)), lambda C: B.arrow(cc.in_basis(B.nat_lit(2), B.succ(u), B.const(cc.basis_u2_d), C), B.arrow(cc.computes(B.nat_lit(2), B.succ(u), C, B.lam("x", cc.assign_ty, lambda x: bool_xor(neg, B.app(B.const(cc.parity_fn_d), B.nat_lit(2), x)))), pr.nat_le(B.nat_lit(3), B.succ(u)))))),
                                # s = 1
                                B.lam("C", cc.circuit_ty(B.nat_lit(2), B.nat_lit(1)), lambda C: B.lam("hb", cc.in_basis(B.nat_lit(2), B.nat_lit(1), B.const(cc.basis_u2_d), C), lambda hb: B.lam("hc", cc.computes(B.nat_lit(2), B.nat_lit(1), C, B.lam("x", cc.assign_ty, lambda x: bool_xor(neg, B.app(B.const(cc.parity_fn_d), B.nat_lit(2), x)))), lambda hc: exfalso_f(pr.nat_le(B.nat_lit(3), B.nat_lit(1)), B.app(B.const(d_par2_not_nx), neg, B.lam("x", cc.assign_ty, lambda x: cc.eval_circuit(B.nat_lit(2), B.nat_lit(1), C, x)), hc, B.app(B.const(d_u2_tbl1_nx), B.fst(C), B.fst(B.snd(C)), B.app(hb, B.zero(), pr.nat_le_const(1, 1)))))))),
                                B.lam(
                                    "s2", B.nat(),
                                    lambda s2: lam_const(
                                        B.pi("C", cc.circuit_ty(B.nat_lit(2), B.succ(s2)), lambda C: B.arrow(cc.in_basis(B.nat_lit(2), B.succ(s2), B.const(cc.basis_u2_d), C), B.arrow(cc.computes(B.nat_lit(2), B.succ(s2), C, B.lam("x", cc.assign_ty, lambda x: bool_xor(neg, B.app(B.const(cc.parity_fn_d), B.nat_lit(2), x)))), pr.nat_le(B.nat_lit(3), B.succ(s2))))),
                                        B.nat_rec(
                                            B.lam("v", B.nat(), lambda v: B.pi("C", cc.circuit_ty(B.nat_lit(2), B.succ(B.succ(v))), lambda C: B.arrow(cc.in_basis(B.nat_lit(2), B.succ(B.succ(v)), B.const(cc.basis_u2_d), C), B.arrow(cc.computes(B.nat_lit(2), B.succ(B.succ(v)), C, B.lam("x", cc.assign_ty, lambda x: bool_xor(neg, B.app(B.const(cc.parity_fn_d), B.nat_lit(2), x)))), pr.nat_le(B.nat_lit(3), B.succ(B.succ(v))))))),
                                            # s = 2
                                            B.lam("C", cc.circuit_ty(B.nat_lit(2), B.nat_lit(2)), lambda C: B.lam("hb", cc.in_basis(B.nat_lit(2), B.nat_lit(2), B.const(cc.basis_u2_d), C), lambda hb: B.lam("hc", cc.computes(B.nat_lit(2), B.nat_lit(2), C, B.lam("x", cc.assign_ty, lambda x: bool_xor(neg, B.app(B.const(cc.parity_fn_d), B.nat_lit(2), x)))), lambda hc: exfalso_f(pr.nat_le(B.nat_lit(3), B.nat_lit(2)), B.app(B.const(d_par2_not_nx), neg, B.lam("x", cc.assign_ty, lambda x: cc.eval_circuit(B.nat_lit(2), B.nat_lit(2), C, x)), hc, B.app(B.const(d_u2_tbl2_nx), B.fst(C), B.fst(B.snd(C)), B.app(hb, B.zero(), pr.nat_le_const(1, 2)), B.app(hb, B.nat_lit(1), pr.nat_le_const(2, 2)))))))),
                                            # s >= 3: `3 <= 3 + s3` definitionally (`add 3 s3 == succ(succ(succ s3))`)!
                                            B.lam(
                                                "s3", B.nat(),
                                                lambda s3: lam_const(
                                                    B.pi("C", cc.circuit_ty(B.nat_lit(2), B.succ(B.succ(s3))), lambda C: B.arrow(cc.in_basis(B.nat_lit(2), B.succ(B.succ(s3)), B.const(cc.basis_u2_d), C), B.arrow(cc.computes(B.nat_lit(2), B.succ(B.succ(s3)), C, B.lam("x", cc.assign_ty, lambda x: bool_xor(neg, B.app(B.const(cc.parity_fn_d), B.nat_lit(2), x)))), pr.nat_le(B.nat_lit(3), B.succ(B.succ(s3)))))),
                                                    B.lam("C", cc.circuit_ty(B.nat_lit(2), B.succ(B.succ(B.succ(s3)))), lambda C: lam_const(cc.in_basis(B.nat_lit(2), B.succ(B.succ(B.succ(s3))), B.const(cc.basis_u2_d), C), lam_const(cc.computes(B.nat_lit(2), B.succ(B.succ(B.succ(s3))), C, B.lam("x", cc.assign_ty, lambda x: bool_xor(neg, B.app(B.const(cc.parity_fn_d), B.nat_lit(2), x)))), B.pair(pr.nat_le(B.nat_lit(3), B.succ(B.succ(B.succ(s3)))), s3, B.refl_f(B.nat(), B.succ(B.succ(B.succ(s3)))))))),
                                                ),
                                            ),
                                            s2,
                                        ),
                                    ),
                                ),
                                s1,
                            ),
                        ),
                    ),
                    s,
                ),
            ),
        ),
    )
    sb.add_thm(
        B.pis(
            [("neg", B.bool_t()), ("s", B.nat())],
            lambda neg, s: B.pi("C", cc.circuit_ty(B.nat_lit(2), s), lambda C: B.arrow(cc.in_basis(B.nat_lit(2), s, B.const(cc.basis_u2_d), C), B.arrow(cc.computes(B.nat_lit(2), s, C, B.lam("x", cc.assign_ty, lambda x: bool_xor(neg, B.app(B.const(cc.parity_fn_d), B.nat_lit(2), x)))), pr.nat_le(B.nat_lit(3), s)))),
        ),
        B.const(d_u2_par2_lb_3),
        name="u2_parity_n2_exact_lb_3",
    )

    # Family `Fam_PARITY(n, f) := Sigma neg : Bool, ∀ x, f x = neg ^ parity n x`
    fam_par = sb.add_import_def(
        B.arrow(B.nat(), B.arrow(cc.boolfn_ty, B.sort_f(0))),
        B.lams(
            [("n", B.nat()), ("f", cc.boolfn_ty)],
            lambda n, f: B.sigma(
                "neg", B.bool_t(),
                lambda neg: B.pi("x", cc.assign_ty, lambda x: B.idf(B.bool_t(), B.app(f, x), bool_xor(neg, B.app(B.const(cc.parity_fn_d), n, x)))),
            ),
        ),
    )

    # Closed base `n < 3` for `3*n <= 1*s + 3` (`s >= 3n - 3`, `slope_q10 = 3072`):
    # n=0: 0 <= 1*s + 3; n=1: 3 <= 1*s + 3; n=2: 6 <= 1*s + 3 from `3 <= s` via `d_u2_par2_lb_3`!
    def _le_1s_3(s: Expr, k_int: int) -> Expr:
        return B.app(
            B.const(pr.nat_le_trans_d),
            B.nat_lit(k_int), B.nat_lit(3), pr.add(pr.mul(B.nat_lit(1), s), B.nat_lit(3)),
            pr.nat_le_const(k_int, 3),
            B.pair(pr.nat_le(B.nat_lit(3), pr.add(pr.mul(B.nat_lit(1), s), B.nat_lit(3))), pr.mul(B.nat_lit(1), s), B.app(B.const(pr.nat_add_comm), B.nat_lit(3), pr.mul(B.nat_lit(1), s))),
        )

    d_base_u2_n2 = sb.add_import_def(
        B.pis([("s", B.nat()), ("f", cc.boolfn_ty)], lambda s, f: B.pi("C", cc.circuit_ty(B.nat_lit(2), s), lambda C: B.arrow(B.app(B.const(fam_par), B.nat_lit(2), f), B.arrow(cc.in_basis(B.nat_lit(2), s, B.const(cc.basis_u2_d), C), B.arrow(cc.computes(B.nat_lit(2), s, C, f), pr.nat_le(B.nat_lit(6), pr.add(pr.mul(B.nat_lit(1), s), B.nat_lit(3)))))))),
        B.lams(
            [("s", B.nat()), ("f", cc.boolfn_ty)],
            lambda s, f: B.lam(
                "C", cc.circuit_ty(B.nat_lit(2), s),
                lambda C: B.lam(
                    "hf", B.app(B.const(fam_par), B.nat_lit(2), f),
                    lambda hf: B.lam(
                        "hb", cc.in_basis(B.nat_lit(2), s, B.const(cc.basis_u2_d), C),
                        lambda hb: B.lam(
                            "hc", cc.computes(B.nat_lit(2), s, C, f),
                            lambda hc: B.app(
                                B.const(pr.nat_le_mono_add_d), B.nat_lit(3), pr.mul(B.nat_lit(1), s), B.nat_lit(3), B.nat_lit(3),
                                B.app(
                                    B.const(gk.d_le_mul_l), B.nat_lit(1), B.nat_lit(3), s,
                                    B.app(
                                        B.const(d_u2_par2_lb_3), B.fst(hf), s, C, hb,
                                        B.lam("x", cc.assign_ty, lambda x: pr.trans(B.bool_t(), cc.eval_circuit(B.nat_lit(2), s, C, x), B.app(f, x), bool_xor(B.fst(hf), B.app(B.const(cc.parity_fn_d), B.nat_lit(2), x)), B.app(hc, x), B.app(B.snd(hf), x))),
                                    ),
                                ),
                                B.app(B.const(pr.nat_le_refl_d), B.nat_lit(3)),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )

    # Extract each n-branch of `d_base_u2_3n` into shallow helpers to avoid CLO_LAM_COD depth blowup!
    u2_goal_n = sb.add_import_def(
        B.arrow(B.nat(), B.arrow(B.nat(), B.sort_f(0))),
        B.lams(
            [("s", B.nat()), ("nv", B.nat())],
            lambda s, nv: B.arrow(
                pr.nat_lt(nv, B.nat_lit(3)),
                B.pi("f", cc.boolfn_ty, lambda fv: B.pi("C", cc.circuit_ty(nv, s), lambda Cv: B.arrow(B.app(B.const(fam_par), nv, fv), B.arrow(cc.in_basis(nv, s, B.const(cc.basis_u2_d), Cv), B.arrow(cc.computes(nv, s, Cv, fv), pr.nat_le(pr.mul(B.nat_lit(3), nv), pr.add(pr.mul(B.nat_lit(1), s), B.nat_lit(3)))))))),
            ),
        ),
    )
    d_u2_b0 = sb.add_import_def(
        B.pi("s", B.nat(), lambda s: B.app(B.const(u2_goal_n), s, B.zero())),
        B.lam("s", B.nat(), lambda s: lam_const(pr.nat_lt(B.zero(), B.nat_lit(3)), B.lam("fv", cc.boolfn_ty, lambda fv: B.lam("Cv", cc.circuit_ty(B.zero(), s), lambda Cv: lam_const(B.app(B.const(fam_par), B.zero(), fv), lam_const(cc.in_basis(B.zero(), s, B.const(cc.basis_u2_d), Cv), lam_const(cc.computes(B.zero(), s, Cv, fv), _le_1s_3(s, 0)))))))),
    )
    d_u2_b1 = sb.add_import_def(
        B.pi("s", B.nat(), lambda s: B.app(B.const(u2_goal_n), s, B.nat_lit(1))),
        B.lam("s", B.nat(), lambda s: lam_const(pr.nat_lt(B.nat_lit(1), B.nat_lit(3)), B.lam("fv", cc.boolfn_ty, lambda fv: B.lam("Cv", cc.circuit_ty(B.nat_lit(1), s), lambda Cv: lam_const(B.app(B.const(fam_par), B.nat_lit(1), fv), lam_const(cc.in_basis(B.nat_lit(1), s, B.const(cc.basis_u2_d), Cv), lam_const(cc.computes(B.nat_lit(1), s, Cv, fv), _le_1s_3(s, 3)))))))),
    )
    d_u2_b2 = sb.add_import_def(
        B.pi("s", B.nat(), lambda s: B.app(B.const(u2_goal_n), s, B.nat_lit(2))),
        B.lam("s", B.nat(), lambda s: lam_const(pr.nat_lt(B.nat_lit(2), B.nat_lit(3)), B.lam("fv", cc.boolfn_ty, lambda fv: B.lam("Cv", cc.circuit_ty(B.nat_lit(2), s), lambda Cv: B.lam("hf", B.app(B.const(fam_par), B.nat_lit(2), fv), lambda hf: B.lam("hb", cc.in_basis(B.nat_lit(2), s, B.const(cc.basis_u2_d), Cv), lambda hb: B.lam("hc", cc.computes(B.nat_lit(2), s, Cv, fv), lambda hc: B.app(B.const(d_base_u2_n2), s, fv, Cv, hf, hb, hc)))))))),
    )
    d_u2_bad = sb.add_import_def(
        B.pis([("s", B.nat()), ("n3", B.nat())], lambda s, n3: B.app(B.const(u2_goal_n), s, B.succ(B.succ(B.succ(n3))))),
        B.lams(
            [("s", B.nat()), ("n3", B.nat())],
            lambda s, n3: B.lam(
                "hbad", pr.nat_lt(B.succ(B.succ(B.succ(n3))), B.nat_lit(3)),
                lambda hbad: exfalso_f(
                    B.pi("f", cc.boolfn_ty, lambda fv: B.pi("C", cc.circuit_ty(B.succ(B.succ(B.succ(n3))), s), lambda Cv: B.arrow(B.app(B.const(fam_par), B.succ(B.succ(B.succ(n3))), fv), B.arrow(cc.in_basis(B.succ(B.succ(B.succ(n3))), s, B.const(cc.basis_u2_d), Cv), B.arrow(cc.computes(B.succ(B.succ(B.succ(n3))), s, Cv, fv), pr.nat_le(pr.mul(B.nat_lit(3), B.succ(B.succ(B.succ(n3)))), pr.add(pr.mul(B.nat_lit(1), s), B.nat_lit(3)))))))),
                    B.app(B.const(pr.nat_not_succ_le_zero_d), n3, B.app(B.const(pr.nat_le_pred_both_d), B.succ(n3), B.zero(), B.app(B.const(pr.nat_le_pred_both_d), B.succ(B.succ(n3)), B.nat_lit(1), B.app(B.const(pr.nat_le_pred_both_d), B.succ(B.succ(B.succ(n3))), B.nat_lit(2), hbad)))),
                ),
            ),
        ),
    )
    d_base_u2_dispatch = sb.add_import_def(
        B.pis([("s", B.nat()), ("n", B.nat())], lambda s, n: B.app(B.const(u2_goal_n), s, n)),
        B.lams(
            [("s", B.nat()), ("n", B.nat())],
            lambda s, n: B.nat_rec(
                B.lam("nv", B.nat(), lambda nv: B.app(B.const(u2_goal_n), s, nv)),
                B.app(B.const(d_u2_b0), s),
                B.lam(
                    "n1", B.nat(),
                    lambda n1: lam_const(
                        B.app(B.const(u2_goal_n), s, n1),
                        B.nat_rec(
                            B.lam("u", B.nat(), lambda u: B.app(B.const(u2_goal_n), s, B.succ(u))),
                            B.app(B.const(d_u2_b1), s),
                            B.lam(
                                "n2", B.nat(),
                                lambda n2: lam_const(
                                    B.app(B.const(u2_goal_n), s, B.succ(n2)),
                                    B.nat_rec(
                                        B.lam("v", B.nat(), lambda v: B.app(B.const(u2_goal_n), s, B.succ(B.succ(v)))),
                                        B.app(B.const(d_u2_b2), s),
                                        B.lam("n3", B.nat(), lambda n3: lam_const(B.app(B.const(u2_goal_n), s, B.succ(B.succ(n3))), B.app(B.const(d_u2_bad), s, n3))),
                                        n2,
                                    ),
                                ),
                            ),
                            n1,
                        ),
                    ),
                ),
                n,
            ),
        ),
    )

    d_base_u2_3n = sb.add_import_def(
        B.pi("n", B.nat(), lambda n: B.arrow(pr.nat_lt(n, B.nat_lit(3)), B.pi("s", B.nat(), lambda s: B.pi("f", cc.boolfn_ty, lambda f: B.pi("C", cc.circuit_ty(n, s), lambda C: B.arrow(B.app(B.const(fam_par), n, f), B.arrow(cc.in_basis(n, s, B.const(cc.basis_u2_d), C), B.arrow(cc.computes(n, s, C, f), pr.nat_le(pr.mul(B.nat_lit(3), n), pr.add(pr.mul(B.nat_lit(1), s), B.nat_lit(3))))))))))),
        B.lam("n", B.nat(), lambda n: B.lam("hlt", pr.nat_lt(n, B.nat_lit(3)), lambda hlt: B.lam("s", B.nat(), lambda s: B.app(B.const(d_base_u2_dispatch), s, n, hlt)))),
    )

    # Theorem 3 (100% CLOSED): Tight optimal 6-gate `U2` witness for `PARITY_3` decoded LIVE from `ws_u2_3`!
    d_c_u2_3 = sb.add_import_def(
        cc.circuit_ty(cc.ws_nat_field(ws_u2_3, 2), cc.ws_nat_field(ws_u2_3, 3)),
        cc.mk_circuit_from_ws(ws_u2_3, 3, u2_par3_gates, 10),
    )
    c_u2_3 = B.const(d_c_u2_3)
    u2_3_wit_ty = B.sigma(
        "C", cc.circuit_ty(cc.ws_nat_field(ws_u2_3, 2), cc.ws_nat_field(ws_u2_3, 3)),
        lambda C: and_f(
            cc.in_basis(cc.ws_nat_field(ws_u2_3, 2), cc.ws_nat_field(ws_u2_3, 3), B.const(cc.basis_u2_d), C),
            cc.computes(cc.ws_nat_field(ws_u2_3, 2), cc.ws_nat_field(ws_u2_3, 3), C, B.app(B.const(cc.parity_fn_d), cc.ws_nat_field(ws_u2_3, 2))),
        ),
    )
    u2_3_wit_pf = cc.bind_ws_pin(
        ws_u2_3,
        wit_u2_3,
        B.pair(
            u2_3_wit_ty,
            c_u2_3,
            pair_f(
                cc.in_basis(cc.ws_nat_field(ws_u2_3, 2), cc.ws_nat_field(ws_u2_3, 3), B.const(cc.basis_u2_d), c_u2_3),
                cc.computes(cc.ws_nat_field(ws_u2_3, 2), cc.ws_nat_field(ws_u2_3, 3), c_u2_3, B.app(B.const(cc.parity_fn_d), cc.ws_nat_field(ws_u2_3, 2))),
                cc.prove_concrete_in_basis(3, BASIS_U2, u2_par3_gates, c_u2_3),
                cc.prove_concrete_computes_linear(3, u2_par3_gates, 10, c_u2_3, B.app(B.const(cc.parity_fn_d), cc.ws_nat_field(ws_u2_3, 2))),
            ),
        ),
    )
    sb.add_thm(u2_3_wit_ty, u2_3_wit_pf, name="u2_parity_3_witness_ub")

    # Theorem 4 (100% CLOSED ALL-`n`!): `u2_parity_all_n_lb_3n_minus_3`
    # `∀ n s C, InBasis U2 C -> Computes C (PARITY_n) -> a_gel*n <= b_gel*s + c_gel`
    # with `(a_gel, b_gel, c_gel) = (3, 1, 3)` read LIVE from `ws_gel` and ZERO `hstep` premise!
    d_hstep_u2_par = build_hstep_u2_par(gt, fam_par)
    a_gel = cc.ws_nat_field(ws_gel, 4)
    b_gel = cc.ws_nat_field(ws_gel, 5)
    c_gel = cc.ws_nat_field(ws_gel, 6)
    u2_closed_ty = B.pis(
        [("n", B.nat()), ("s", B.nat())],
        lambda n, s: B.pi(
            "C", cc.circuit_ty(n, s),
            lambda C: B.arrow(
                cc.in_basis(n, s, B.const(cc.basis_u2_d), C),
                B.arrow(
                    cc.computes(n, s, C, B.app(B.const(cc.parity_fn_d), n)),
                    pr.nat_le(pr.mul(a_gel, n), pr.add(pr.mul(b_gel, s), c_gel)),
                ),
            ),
        ),
    )
    u2_closed_pf = cc.bind_ws_pin(
        ws_gel,
        gel_u2,
        B.lams(
            [("n", B.nat()), ("s", B.nat())],
            lambda n, s: B.lam(
                "C", cc.circuit_ty(n, s),
                lambda C: B.lam(
                    "hb", cc.in_basis(n, s, B.const(cc.basis_u2_d), C),
                    lambda hb: B.lam(
                        "hc", cc.computes(n, s, C, B.app(B.const(cc.parity_fn_d), n)),
                        lambda hc: B.app(
                            B.const(gk.d_ge_amortized_lift),
                            B.const(fam_par), B.const(cc.basis_u2_d), B.nat_lit(3), B.nat_lit(1), B.nat_lit(3), B.nat_lit(3),
                            B.const(d_base_u2_3n), B.const(d_hstep_u2_par), n, s, B.app(B.const(cc.parity_fn_d), n), C,
                            B.pair(
                                B.app(B.const(fam_par), n, B.app(B.const(cc.parity_fn_d), n)),
                                B.false_v(),
                                B.lam("x", cc.assign_ty, lambda x: B.refl_f(B.bool_t(), B.app(B.const(cc.parity_fn_d), n, x))),
                            ),
                            hb, hc,
                        ),
                    ),
                ),
            ),
        ),
    )
    sb.add_thm(u2_closed_ty, u2_closed_pf, name="u2_parity_all_n_lb_3n_minus_3")

    built = sb.build()
    slab_path = out_dir.joinpath("rung3_u2_parity_3n.slab")
    slab_path.write_bytes(built.slab_bytes)
    par = verify_opposite_ccx_parity(slab_path)
    assert par["ok"], f"rung3_u2_parity_3n Ring-2 parity failed: {par}"

    raw_json = {
        "id": "RUNG3-U2-PARITY-3N",
        "kind": "PVSNPGEL",
        "basis_id": BASIS_U2,
        "family_id": TARGET_FN_PARITY,
        "slope_num": 3,
        "slope_den": 1,
        "slope_q10": 3072,
        "offset_c": 3,
        "base_n0": 2,
        "base_size_lb": 3,
        "proof_status": "closed_all_n",
        "closed_all_n": True,
        "branches": [[b[0], b[1], b[2], b[3]] for b in u2_branches],
        "tight_witness_n3": {
            "kind": "PVSNPCKT",
            "n_vars": 3,
            "basis_id": BASIS_U2,
            "out_wire": 10,
            "target_fn_id": TARGET_FN_PARITY,
            "expected_tt": u2_par3_tt,
            "gates": [[g[0], g[1], g[2]] for g in u2_par3_gates],
        },
        "slab": slab_path.name,
        "delta_mdl_proof_bytes": len(built.slab_bytes),
    }
    out_dir.joinpath("rung3_u2_parity_3n.json").write_text(json.dumps(raw_json, indent=2) + "\n", encoding="utf-8")
    return {
        "id": "RUNG3-U2-PARITY-3N",
        "path": str(slab_path),
        "raw_json": str(out_dir.joinpath("rung3_u2_parity_3n.json")),
        "merkle_root": built.content_merkle_root.hex(),
        "claim_cids": [m.cid.hex() for m in built.items],
        "zone_a_len": built.zone_a_len,
        "item_count": len(built.items),
        "node_counts": [m.node_count for m in built.items],
        "slope_q10": 3072,
        "proof_status": "closed_all_n",
        "closed_all_n": True,
        "parametric_all_n": True,
        "parity": par,
    }


# ---------------------------------------------------------------------------
# Live RX 7900 XTX Local Scaling Curve (10^4 vs 10^5 vs 10^6 Circuit Evals)
# ---------------------------------------------------------------------------

def _fast_summarize_hunt_bytes(raw: bytes) -> Dict[str, Any]:
    """Fast pure-integer summary of `bb3_pvsnp_falsify_hunt` records (SHA-256 over full buffer + prefix BLAKE3)."""
    count = len(raw) // 8
    exact_hits = 0
    neg_hits = 0
    best_1_hist = [0] * 9
    best_2_hist = [0] * 9
    for (pk,) in struct.iter_unpack("<Q", raw):
        if pk & 1:
            exact_hits += 1
        if (pk >> 1) & 1:
            neg_hits += 1
        b1 = (pk >> 16) & 255
        b2 = (pk >> 24) & 255
        best_1_hist[8 if b1 > 8 else b1] += 1
        best_2_hist[8 if b2 > 8 else b2] += 1
    return {
        "count": count,
        "exact_hits": exact_hits,
        "neg_hits": neg_hits,
        "total_hits": exact_hits + neg_hits,
        "best_1var_elim_hist": best_1_hist,
        "best_2var_elim_hist": best_2_hist,
        "sha256": hashlib.sha256(raw).hexdigest(),
        "prefix_blake3": GR.blake3_hash(raw[: min(len(raw), 65_536)]).hex(),
    }


def run_local_gpu_scaling_curve() -> Dict[str, Any]:
    """Run live RX 7900 XTX scaling curve across `10^4`, `10^5`, and `10^6` GPU evaluations.

    At every scale:
      - Blinded falsification hunt on false claim `L_{B2}(MOD3_0^3) >= 4` (n=3, s=3, B2)
        AND control check on true bound `L_{B2}(MOD3_0^3) >= 3` (n=3, s=2, B2, must find 0 hits!);
      - Exact `B == B // 4` chunk-invariance verified byte-for-byte at ALL THREE scales (`10^4`, `10^5`, `10^6`);
      - 100% bit-exact CPU replay on `10^4`, plus exact 4,096-lane prefix CPU replay at `10^5` and `10^6`.
    """
    scales = [10_000, 100_000, 1_000_000]
    target_mod3_3 = tt_mod3(3, 0)
    points: List[Dict[str, Any]] = []
    all_ok = True
    gpu_info: Dict[str, Any] = {}

    with GR.GpuSlotLease(
        who="v3-3c-pvsnp",
        what="bb3_pvsnp_scaling_curve_1e4_1e5_1e6",
        evidence="evidence/frontier_pvsnp_rungs1_3.json",
    ) as lease:
        runner = GR.HipModuleRunner(hsaco_path=HSACO_PATH)
        try:
            gpu_info = {
                "device_name": runner.device_name,
                "runtime_version": runner.runtime_ver,
            }
            for idx, n_evals in enumerate(scales):
                seed_false = 0x5CA1E000 + idx * 17 + 1
                seed_true = 0x5CA1E000 + idx * 17 + 2

                # 1. False claim hunt (n=3, s=3, B2): finds real 3-gate counterexamples!
                raw_full, wall_full = run_falsify_hunt_gpu(
                    runner,
                    seed=seed_false,
                    epoch=idx + 1,
                    n_vars=3,
                    n_gates=3,
                    basis_id=BASIS_B2,
                    start_work_id=0,
                    count=n_evals,
                    target_tt=target_mod3_3,
                    chunk_size=n_evals,
                )
                sum_full = _fast_summarize_hunt_bytes(raw_full)

                raw_quarter, _ = run_falsify_hunt_gpu(
                    runner,
                    seed=seed_false,
                    epoch=idx + 1,
                    n_vars=3,
                    n_gates=3,
                    basis_id=BASIS_B2,
                    start_work_id=0,
                    count=n_evals,
                    target_tt=target_mod3_3,
                    chunk_size=n_evals // 4,
                )
                chunk_inv_ok = (raw_full == raw_quarter)

                # 2. Control check on TRUE bound (n=3, s=2, B2): MUST yield 0 hits!
                raw_ctrl, _ = run_falsify_hunt_gpu(
                    runner,
                    seed=seed_true,
                    epoch=idx + 1,
                    n_vars=3,
                    n_gates=2,
                    basis_id=BASIS_B2,
                    start_work_id=0,
                    count=n_evals,
                    target_tt=target_mod3_3,
                    chunk_size=n_evals,
                )
                ctrl_hits = sum(1 for (pk,) in struct.iter_unpack("<Q", raw_ctrl) if (pk & 3) != 0)
                ctrl_zero_ok = (ctrl_hits == 0)

                # 3. CPU bit-exact replay (full 100% on 10^4; 100% bit-exact prefix replay of 4096 lanes on 10^5/10^6)
                replay_count = n_evals if n_evals <= 10_000 else 4_096
                c_raw = cpu_falsify_hunt(
                    seed=seed_false,
                    epoch=idx + 1,
                    n_vars=3,
                    n_gates=3,
                    basis_id=BASIS_B2,
                    start_work_id=0,
                    count=replay_count,
                    target_tt=target_mod3_3,
                )
                cpu_replay_ok = (c_raw == raw_full[: replay_count * 8])

                wall_ns = max(1, int(wall_full))
                evals_per_sec = (n_evals * 1_000_000_000) // wall_ns
                pt_ok = chunk_inv_ok and ctrl_zero_ok and cpu_replay_ok and (sum_full["total_hits"] > 0)
                if not pt_ok:
                    all_ok = False
                points.append({
                    "n_evals": n_evals,
                    "false_claim_hits": int(sum_full["total_hits"]),
                    "false_claim_exact_hits": int(sum_full["exact_hits"]),
                    "true_bound_control_hits": int(ctrl_hits),
                    "best_1var_elim_hist": sum_full["best_1var_elim_hist"],
                    "best_2var_elim_hist": sum_full["best_2var_elim_hist"],
                    "wall_ns": wall_ns,
                    "evals_per_sec": evals_per_sec,
                    "peak_vram_bytes": int(runner.vram_pool.peak_bytes),
                    "output_sha256": sum_full["sha256"],
                    "output_prefix_blake3": sum_full["prefix_blake3"],
                    "chunk_b_over_4_invariant": chunk_inv_ok,
                    "cpu_replay_count": replay_count,
                    "cpu_replay_bit_exact": cpu_replay_ok,
                    "ok": pt_ok,
                })
            lease.set_outcome("completed", f"scales=1e4,1e5,1e6 peak_vram={runner.vram_pool.peak_bytes}")
        finally:
            runner.close()

    # Monotone throughput / yield summary (100% pure integer!)
    t_1e4 = points[0]["evals_per_sec"]
    t_1e6 = points[-1]["evals_per_sec"]
    throughput_gain_x100 = (t_1e6 * 100) // max(1, t_1e4)
    return {
        "device": gpu_info,
        "scales": scales,
        "points": points,
        "throughput_gain_1e6_vs_1e4_x100": throughput_gain_x100,
        "monotone_falsification_hits": (
            points[0]["false_claim_hits"] < points[1]["false_claim_hits"] < points[2]["false_claim_hits"]
        ),
        "all_ok": all_ok,
    }


def run_full_rung3_suite(out_dir: Path = FRONTIER_OUT_DIR) -> Dict[str, Any]:
    """Run all Rung 3 Ring-2 inductive gate-elimination proofs + RX 7900 XTX scaling curve."""
    t0 = time.perf_counter_ns()
    r3a = build_rung3_b2_2p5n_slab(out_dir)
    r3b = build_rung3_u2_parity_3n_slab(out_dir)
    scaling = run_local_gpu_scaling_curve()

    # Strictly CLOSED all-`n` slope staircase (`slope_q10`: 2048 [MON Th_2 & B2 MOD_3] -> 3072 [U2 PARITY])
    closed_staircase = [
        {"step": "RUNG2-MONOTONE-TH2-2N", "basis": "MON", "slope_num": 2, "slope_den": 1, "slope_q10": 2048, "offset_c": 3, "proof_status": "closed_all_n", "closed_all_n": True},
        {"step": "RUNG2-B2-MOD3-2N", "basis": "B2", "slope_num": 2, "slope_den": 1, "slope_q10": 2048, "offset_c": 3, "proof_status": "closed_all_n", "closed_all_n": True},
        {"step": "RUNG3-U2-PARITY-3N", "basis": "U2", "slope_num": 3, "slope_den": 1, "slope_q10": 3072, "offset_c": 3, "proof_status": "closed_all_n", "closed_all_n": True},
    ]
    conditional_combinators = [
        {"step": "RUNG3-B2-MOD3-2P5N", "basis": "B2", "slope_num": 5, "slope_den": 2, "slope_q10": 2560, "offset_c": 11, "proof_status": "conditional_combinator", "closed_all_n": False, "closed_base_theorem": "b2_mod3_n3_exact_lb_2"},
    ]
    slope_monotone = (
        closed_staircase[0]["slope_q10"] <= closed_staircase[1]["slope_q10"] < closed_staircase[2]["slope_q10"]
    )
    all_ok = (
        bool(r3a["parity"]["ok"])
        and bool(r3b["parity"]["ok"])
        and bool(r3b["closed_all_n"])
        and (not bool(r3a["closed_all_n"]))
        and bool(scaling["all_ok"])
        and slope_monotone
    )
    return {
        "rung3_b2_2p5n": r3a,
        "rung3_u2_3n": r3b,
        "slope_staircase": closed_staircase,
        "conditional_combinators": conditional_combinators,
        "slope_staircase_strictly_increasing": slope_monotone,
        "gpu_scaling_curve": scaling,
        "wall_ns": time.perf_counter_ns() - t0,
        "all_ok": all_ok,
    }


if __name__ == "__main__":
    res = run_full_rung3_suite()
    print(json.dumps(res, indent=2))
    sys.exit(0 if res["all_ok"] else 1)
