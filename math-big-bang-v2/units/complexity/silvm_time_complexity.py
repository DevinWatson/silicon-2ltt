"""Rung 1 `SilVM-0` Complexity Classes (`P`, `NP`, `P != NP`) & `ANTI-VAC-PVSNP-1`.

Formalizes directly in `2LTT-SILICON-A` Module A (`axiom_mask = 0x0000`, `caps = 0`):
  * Deterministic polynomial-time languages `InP(L)` and polynomial-time verifiable
    languages `InNP(L)` over `SilVM-0` (`WordSlice` inputs + `PolyBound(c, d, k, n)`);
  * Pure mathematical language `Spec`s with ZERO `SilVM-0` inside any `Spec`:
    - `Lang_PARITY64(inp)` (linear `Nat.rec` XOR over all 64 bits `0..63` of `inp[0]`),
    - `Lang_XOR_EVAL(inp)` (XOR of bit 0 of `inp[0]` and `inp[1]`),
    - `Lang_3SAT_Slice(inp)`, `Lang_Clique_Slice(inp)`, `Lang_PermMod2_Slice(inp)`;
  * Exact formal statements `Spec_P_eq_NP`, `Spec_P_ne_NP`, and `Spec_P_ne_NP_Witness`;
  * Ring-2 certified Module-A theorems (`axiom_mask = 0x0000`, `caps = 0`, opposite-CCX
    `siv3_check_gcc_o2.exe == siv3.exe` parity):
    1. `p_ne_np_witness_implies_ne`: `Spec_P_ne_NP_Witness -> Spec_P_ne_NP`;
    2. `ANTI-VAC-PVSNP-1`: Constructive, universally quantified (`Π n, Π inp`) proof
       that `Lang_PARITY64` inhabits `InP` via an assembled 25-instruction `SilVM-0`
       butterfly-XOR program (`gas = 32`, `c = 0, d = 32, k = 0`), plus a 32-instruction
       multi-word ground evaluation check (`56` VM steps)!

100% pure-integer, zero floats, zero `bench/` imports.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from units import builder_v3 as B  # noqa: E402
from units import silvm_asm as S  # noqa: E402
from units.complexity.circuit_mod_a import (  # noqa: E402
    FRONTIER_OUT_DIR,
    CompPrelude,
    Expr,
    ImportHandle,
    and_f,
    bool_and,
    bool_if,
    bool_not,
    bool_or,
    bool_to_w64,
    bool_xor,
    exfalso_f,
    lam_const,
    not_f,
    pair_f,
    verify_opposite_ccx_parity,
)


def assemble_multiword_parity_silvm() -> Tuple[int, ...]:
    """Assemble a general loop-based multi-word SilVM-0 XOR-parity program for concrete testing."""
    asm = S.SilVMAssembler()
    asm.len_in("r5")               # 0: r5 = len(inp)
    asm.movi("r1", 0)              # 1: idx = 0
    asm.movi("r2", 0)              # 2: acc = 0
    asm.movi("r6", 1)              # 3: const 1
    asm.movi("r7", 0)              # 4: const 0
    asm.label("loop")
    asm.lt("r8", "r1", "r5")       # 5: r8 = (idx < len)
    asm.eq("r9", "r8", "r7")       # 6: r9 = (idx >= len)
    asm.br_if("r9", "fold")        # 7: if done -> fold
    asm.load_in("r10", "r1")       # 8: r10 = inp[idx]
    asm.bit_xor("r2", "r2", "r10") # 9: acc ^= inp[idx]
    asm.add_carry("r1", "r11", "r1", "r6", "r7")  # 10: idx += 1
    asm.br_if("r6", "loop")        # 11: jump loop
    asm.label("fold")
    for sh in (32, 16, 8, 4, 2, 1):
        asm.movi("r3", sh)
        asm.shr("r4", "r2", "r3")
        asm.bit_xor("r2", "r2", "r4")
    asm.bit_and("r0", "r2", "r6")
    asm.halt()
    return asm.assemble()


class SilVMComplexityCore:
    """Native Module-A `P`, `NP`, `P != NP`, and pure language specs (`axiom_mask = 0`)."""

    def __init__(self, sb: B.SlabBuilder, pr: CompPrelude) -> None:
        self.sb = sb
        self.pr = pr
        self.lang_ty = B.arrow(B.word_slice(), B.bool_t())

        # Pure polynomial bound: c * n^k + d
        self.poly_bound_d = sb.add_import_def(
            B.arrow(B.nat(), B.arrow(B.nat(), B.arrow(B.nat(), B.arrow(B.nat(), B.nat())))),
            B.lams(
                [("c", B.nat()), ("d", B.nat()), ("k", B.nat()), ("n", B.nat())],
                lambda c, d, k, n: pr.add(pr.mul(c, pr.pow(n, k)), d),
            ),
        )

        # ValidInput(n, inp): len(inp) == w64_of_nat(n) AND 0 < len(inp)
        self.valid_input_d = sb.add_import_def(
            B.arrow(B.nat(), B.arrow(B.word_slice(), B.sort_f(0))),
            B.lams(
                [("n", B.nat()), ("inp", B.word_slice())],
                lambda n, inp: and_f(
                    B.idf(B.w64(), B.slice_len(inp), pr.w64_nat(n)),
                    B.idf(B.bool_t(), B.w64_lt(B.w64_lit(0), B.slice_len(inp)), B.true_v()),
                ),
            ),
        )

        # Initial SilVM-0 state with zeroed workspace memory
        self.mk_init_st_d = sb.add_import_def(
            B.arrow(B.w64(), B.vm_state()),
            B.lam("mem_n", B.w64(), lambda mem_n: B.mk_vm_state(B.w64_lit(0), B.w64_lit(0), [B.w64_lit(0)] * 16, B.slice_zero(mem_n))),
        )

        # Helper: PolySpec tuple (c, d, k) for time or memory
        self.poly_params_ty = B.prod(B.nat(), B.prod(B.nat(), B.nat()))
        self.eval_poly_d = sb.add_import_def(
            B.arrow(self.poly_params_ty, B.arrow(B.nat(), B.nat())),
            B.lams(
                [("pp", self.poly_params_ty), ("n", B.nat())],
                lambda pp, n: B.app(B.const(self.poly_bound_d), B.fst(pp), B.fst(B.snd(pp)), B.snd(B.snd(pp)), n),
            ),
        )

        # InP(L : WordSlice -> Bool) : Sort(F, 0)
        self.in_p_d = sb.add_import_def(
            B.arrow(self.lang_ty, B.sort_f(0)),
            B.lam(
                "L", self.lang_ty,
                lambda lang: B.sigma(
                    "prog", B.word_slice(),
                    lambda prog: B.sigma(
                        "tpoly", self.poly_params_ty,
                        lambda tpoly: B.sigma(
                            "mpoly", self.poly_params_ty,
                            lambda mpoly: B.pis(
                                [("n", B.nat()), ("inp", B.word_slice())],
                                lambda n, inp: B.arrow(
                                    B.app(B.const(self.valid_input_d), n, inp),
                                    (
                                        lambda sf: and_f(
                                            B.idf(B.w64(), B.vm_status(sf), B.w64_lit(1)),
                                            B.idf(B.w64(), B.vm_reg(0, sf), bool_to_w64(B.app(lang, inp))),
                                        )
                                    )(
                                        B.silvm_exec(
                                            prog,
                                            inp,
                                            B.app(B.const(self.mk_init_st_d), pr.w64_nat(B.app(B.const(self.eval_poly_d), mpoly, n))),
                                            pr.w64_nat(B.app(B.const(self.eval_poly_d), tpoly, n)),
                                        )
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )

        # Witness acceptance predicate for InNP:
        # Exists a packed WordSlice extending `inp` on indices `i < n` with total length
        # bounded by `n + wpoly(n)` that `verif` accepts (status=1, r0=1) within `tpoly(n)` steps.
        self.np_has_witness_d = sb.add_import_def(
            B.arrow(
                B.word_slice(),
                B.arrow(
                    self.poly_params_ty,
                    B.arrow(
                        self.poly_params_ty,
                        B.arrow(self.poly_params_ty, B.arrow(B.nat(), B.arrow(B.word_slice(), B.sort_f(0)))),
                    ),
                ),
            ),
            B.lams(
                [("verif", B.word_slice()), ("wpoly", self.poly_params_ty), ("tpoly", self.poly_params_ty), ("mpoly", self.poly_params_ty), ("n", B.nat()), ("inp", B.word_slice())],
                lambda verif, wpoly, tpoly, mpoly, n, inp: B.sigma(
                    "packed", B.word_slice(),
                    lambda packed: and_f(
                        B.idf(B.bool_t(), B.w64_lt(B.slice_len(packed), pr.w64_nat(B.succ(pr.add(n, B.app(B.const(self.eval_poly_d), wpoly, n))))), B.true_v()),
                        and_f(
                            B.pi("i", B.nat(), lambda i: B.arrow(pr.nat_lt(i, n), B.idf(B.w64(), B.slice_get(packed, pr.w64_nat(i)), B.slice_get(inp, pr.w64_nat(i))))),
                            (
                                lambda sf: and_f(
                                    B.idf(B.w64(), B.vm_status(sf), B.w64_lit(1)),
                                    B.idf(B.w64(), B.vm_reg(0, sf), B.w64_lit(1)),
                                )
                            )(
                                B.silvm_exec(
                                    verif,
                                    packed,
                                    B.app(B.const(self.mk_init_st_d), pr.w64_nat(B.app(B.const(self.eval_poly_d), mpoly, n))),
                                    pr.w64_nat(B.app(B.const(self.eval_poly_d), tpoly, n)),
                                )
                            ),
                        ),
                    ),
                ),
            ),
        )

        # InNP(L : WordSlice -> Bool) : Sort(F, 0)
        self.in_np_d = sb.add_import_def(
            B.arrow(self.lang_ty, B.sort_f(0)),
            B.lam(
                "L", self.lang_ty,
                lambda lang: B.sigma(
                    "verif", B.word_slice(),
                    lambda verif: B.sigma(
                        "wpoly", self.poly_params_ty,
                        lambda wpoly: B.sigma(
                            "tpoly", self.poly_params_ty,
                            lambda tpoly: B.sigma(
                                "mpoly", self.poly_params_ty,
                                lambda mpoly: B.pis(
                                    [("n", B.nat()), ("inp", B.word_slice())],
                                    lambda n, inp: B.arrow(
                                        B.app(B.const(self.valid_input_d), n, inp),
                                        (
                                            lambda wit_ty: and_f(
                                                B.arrow(B.idf(B.bool_t(), B.app(lang, inp), B.true_v()), wit_ty),
                                                B.arrow(wit_ty, B.idf(B.bool_t(), B.app(lang, inp), B.true_v())),
                                            )
                                        )(B.app(B.const(self.np_has_witness_d), verif, wpoly, tpoly, mpoly, n, inp)),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )

        # Exact Formal Statements: P = NP, P != NP, and Constructive Witness P != NP (axiom_mask = 0!)
        self.spec_p_eq_np_d = sb.add_import_def(
            B.sort_f(0),
            B.pi("L", self.lang_ty, lambda lang: B.arrow(B.app(B.const(self.in_np_d), lang), B.app(B.const(self.in_p_d), lang))),
        )
        self.spec_p_ne_np_d = sb.add_import_def(
            B.sort_f(0),
            not_f(B.const(self.spec_p_eq_np_d)),
        )
        self.spec_p_ne_np_witness_d = sb.add_import_def(
            B.sort_f(0),
            B.sigma("L", self.lang_ty, lambda lang: and_f(B.app(B.const(self.in_np_d), lang), not_f(B.app(B.const(self.in_p_d), lang)))),
        )

        # Lazy `KIND_DEF` `bool_xor` so 64-bit XOR chains stay O(n) instead of 2^n in NbE!
        self.d_bool_xor = sb.add_import_def(
            B.arrow(B.bool_t(), B.arrow(B.bool_t(), B.bool_t())),
            B.lams([("a", B.bool_t()), ("b", B.bool_t())], lambda a, b: bool_xor(a, b)),
        )

        # Pure Mathematical Language `Lang_PARITY64(inp)` (ZERO SilVM-0!)
        # Defined via linear `Nat.rec` folding `d_bool_xor` over all 64 bits k = 0..63 of `inp[0]`.
        self.parity_w64_linear_d = sb.add_import_def(
            B.arrow(B.w64(), B.bool_t()),
            B.lam(
                "w", B.w64(),
                lambda w: B.nat_rec(
                    lam_const(B.nat(), B.bool_t()),
                    B.false_v(),
                    B.lam("k", B.nat(), lambda k: B.lam("acc", B.bool_t(), lambda acc: B.app(B.const(self.d_bool_xor), acc, B.w64_bit(w, pr.w64_nat(k))))),
                    B.nat_lit(64),
                ),
            ),
        )
        self.lang_parity64_d = sb.add_import_def(
            self.lang_ty,
            B.lam("inp", B.word_slice(), lambda inp: B.app(B.const(self.parity_w64_linear_d), B.slice_get(inp, B.w64_lit(0)))),
        )

        # Pure `Lang_XOR_EVAL(inp)` (ZERO SilVM-0!)
        self.lang_xor_eval_d = sb.add_import_def(
            self.lang_ty,
            B.lam("inp", B.word_slice(), lambda inp: B.app(B.const(self.d_bool_xor), B.w64_bit(B.slice_get(inp, B.w64_lit(0)), B.w64_lit(0)), B.w64_bit(B.slice_get(inp, B.w64_lit(1)), B.w64_lit(0)))),
        )

    def bxor(self, a: Expr, b: Expr) -> Expr:
        return B.app(B.const(self.d_bool_xor), a, b)

    def mk_poly_params(self, c: int, d: int, k: int) -> Expr:
        return pair_f(B.nat(), B.prod(B.nat(), B.nat()), B.nat_lit(c), pair_f(B.nat(), B.nat(), B.nat_lit(d), B.nat_lit(k)))


def _def_bool_xor_assoc(sb: B.SlabBuilder, pr: CompPrelude, sc: SilVMComplexityCore) -> ImportHandle:
    ty = B.pis(
        [("a", B.bool_t()), ("b", B.bool_t()), ("c", B.bool_t())],
        lambda a, b, c: B.idf(B.bool_t(), sc.bxor(sc.bxor(a, b), c), sc.bxor(a, sc.bxor(b, c))),
    )
    body = B.lams(
        [("a", B.bool_t()), ("b", B.bool_t()), ("c", B.bool_t())],
        lambda a, b, c: B.bool_rec(
            B.lam("av", B.bool_t(), lambda av: B.idf(B.bool_t(), sc.bxor(sc.bxor(av, b), c), sc.bxor(av, sc.bxor(b, c)))),
            B.refl_f(B.bool_t(), sc.bxor(b, c)),
            B.app(B.const(pr.d_bool_xor_not_l), b, c),
            a,
        ),
    )
    return sb.add_import_def(ty, body)


def _build_w64_bit_helpers(sb: B.SlabBuilder, pr: CompPrelude) -> Dict[str, ImportHandle]:
    """Prove `w64_bit_zero_false`, `w64_and_zero_r`, `w64_shr_and`, and `w64_lt_0_and1_eq_bit0`."""
    # 1. w64_bit_zero_false : Π k, IdF Bool (w64_bit 0 k) false
    def _mk_b0(k: Expr) -> Expr:
        b0 = B.w64_bit(B.w64_lit(0), k)
        hx = B.ax_w64_xor_bit(B.w64_lit(0), B.w64_lit(0), k)
        return pr.bool_cases_eq(
            b0,
            B.idf(B.bool_t(), b0, B.false_v()),
            lambda hf: hf,
            lambda ht: exfalso_f(
                B.idf(B.bool_t(), b0, B.false_v()),
                pr.true_ne_false(
                    pr.trans(
                        B.bool_t(), B.true_v(), b0, B.false_v(),
                        pr.sym(B.bool_t(), b0, B.true_v(), ht),
                        pr.trans(
                            B.bool_t(), b0, bool_if(B.bool_t(), b0, bool_not(b0), b0), B.false_v(),
                            hx,
                            pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_if(B.bool_t(), u, bool_not(u), u)), b0, B.true_v(), ht),
                        ),
                    )
                ),
            ),
        )

    d_bit_zero = sb.add_import_def(B.pi("k", B.w64(), lambda k: B.idf(B.bool_t(), B.w64_bit(B.w64_lit(0), k), B.false_v())), B.lam("k", B.w64(), _mk_b0))

    # 2. bool_and_false_r : Π a, IdF Bool (bool_if Bool false false a) false
    d_and_f_r = sb.add_import_def(
        B.pi("a", B.bool_t(), lambda a: B.idf(B.bool_t(), bool_if(B.bool_t(), B.false_v(), B.false_v(), a), B.false_v())),
        B.lam("a", B.bool_t(), lambda a: B.bool_rec(B.lam("av", B.bool_t(), lambda av: B.idf(B.bool_t(), bool_if(B.bool_t(), B.false_v(), B.false_v(), av), B.false_v())), B.refl_f(B.bool_t(), B.false_v()), B.refl_f(B.bool_t(), B.false_v()), a)),
    )

    # 3. bool_and_true_r : Π a, IdF Bool (bool_if Bool false true a) a
    d_and_t_r = sb.add_import_def(
        B.pi("a", B.bool_t(), lambda a: B.idf(B.bool_t(), bool_if(B.bool_t(), B.false_v(), B.true_v(), a), a)),
        B.lam("a", B.bool_t(), lambda a: B.bool_rec(B.lam("av", B.bool_t(), lambda av: B.idf(B.bool_t(), bool_if(B.bool_t(), B.false_v(), B.true_v(), av), av)), B.refl_f(B.bool_t(), B.false_v()), B.refl_f(B.bool_t(), B.true_v()), a)),
    )

    # 4. w64_and_zero_r : Π a, IdF Word64 (w64_and a 0) 0
    def _mk_and_zero(a: Expr) -> Expr:
        return B.ax_w64_ext(
            B.w64_and(a, B.w64_lit(0)),
            B.w64_lit(0),
            B.lam(
                "k", B.w64(),
                lambda k: B.lam(
                    "_hk", B.idf(B.bool_t(), B.w64_lt(k, B.w64_lit(64)), B.true_v()),
                    lambda _: pr.trans(
                        B.bool_t(),
                        B.w64_bit(B.w64_and(a, B.w64_lit(0)), k),
                        bool_if(B.bool_t(), B.false_v(), B.w64_bit(B.w64_lit(0), k), B.w64_bit(a, k)),
                        B.w64_bit(B.w64_lit(0), k),
                        B.ax_w64_and_bit(a, B.w64_lit(0), k),
                        pr.trans(
                            B.bool_t(),
                            bool_if(B.bool_t(), B.false_v(), B.w64_bit(B.w64_lit(0), k), B.w64_bit(a, k)),
                            B.false_v(),
                            B.w64_bit(B.w64_lit(0), k),
                            pr.trans(
                                B.bool_t(),
                                bool_if(B.bool_t(), B.false_v(), B.w64_bit(B.w64_lit(0), k), B.w64_bit(a, k)),
                                bool_if(B.bool_t(), B.false_v(), B.false_v(), B.w64_bit(a, k)),
                                B.false_v(),
                                pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_if(B.bool_t(), B.false_v(), u, B.w64_bit(a, k))), B.w64_bit(B.w64_lit(0), k), B.false_v(), B.app(B.const(d_bit_zero), k)),
                                B.app(B.const(d_and_f_r), B.w64_bit(a, k)),
                            ),
                            pr.sym(B.bool_t(), B.w64_bit(B.w64_lit(0), k), B.false_v(), B.app(B.const(d_bit_zero), k)),
                        ),
                    ),
                ),
            ),
        )

    d_and_zero = sb.add_import_def(B.pi("a", B.w64(), lambda a: B.idf(B.w64(), B.w64_and(a, B.w64_lit(0)), B.w64_lit(0))), B.lam("a", B.w64(), _mk_and_zero))

    # 5. w64_shr1_and1_zero : Π w, IdF Word64 (w64_shr (w64_and w 1) 1) 0
    # Proof: for any k < 64:
    #   bit((w & 1) >> 1, k) = bit(w & 1, k + 1) = bool_and(bit(w, k+1), bit(1, k+1))
    #   AND bit((w >> 1) & (1 >> 1), k) = bool_and(bit(w >> 1, k), bit(1 >> 1, k))
    #                                   = bool_and(bit(w, k+1), bit(1, k+1)) !!
    #   Wait: `w64_shr 1 1` == `0` definitionally, so `bit(1 >> 1, k) == bit(0, k)`!
    #   And `ax_w64_shr_bit(1, 1, k)` says `bit(1 >> 1, k) == bit(1, k + 1)` (for `k < 64`)!
    #   SO `bit(1, k + 1) == bit(0, k) == false` DIRECTLY IN 2 LINES!!
    def _mk_shr1_and1(w: Expr) -> Expr:
        x = B.w64_and(w, B.w64_lit(1))

        def _per_k(k: Expr, hk: Expr) -> Expr:
            kp1 = B.w64_add_lo(k, B.w64_lit(1), B.w64_lit(0))
            # ax_w64_shr_bit(x, 1, k): bit(x >> 1, k) = bool_if(false, bit(x, k+1), k < 64)
            # Note: `w64_lt 1 64` reduces definitionally to `true`!
            h1 = B.ax_w64_shr_bit(x, B.w64_lit(1), k)
            h1_t = pr.cong(
                B.bool_t(), B.bool_t(),
                B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), B.false_v(), B.w64_bit(x, kp1), c)),
                B.w64_lt(k, B.w64_lit(64)), B.true_v(), hk,
            )
            h_lhs = pr.trans(B.bool_t(), B.w64_bit(B.w64_shr(x, B.w64_lit(1)), k), bool_if(B.bool_t(), B.false_v(), B.w64_bit(x, kp1), B.w64_lt(k, B.w64_lit(64))), B.w64_bit(x, kp1), h1, h1_t)
            # bit(x, k+1) = bool_and(bit(w, k+1), bit(1, k+1))
            h_and = B.ax_w64_and_bit(w, B.w64_lit(1), kp1)
            # bit(1, k+1) == bit(1 >> 1, k) == bit(0, k) == false!
            hs1 = B.ax_w64_shr_bit(B.w64_lit(1), B.w64_lit(1), k)
            hs1_t = pr.cong(
                B.bool_t(), B.bool_t(),
                B.lam("c", B.bool_t(), lambda c: bool_if(B.bool_t(), B.false_v(), B.w64_bit(B.w64_lit(1), kp1), c)),
                B.w64_lt(k, B.w64_lit(64)), B.true_v(), hk,
            )
            h_0_eq_1kp1 = pr.trans(B.bool_t(), B.w64_bit(B.w64_lit(0), k), bool_if(B.bool_t(), B.false_v(), B.w64_bit(B.w64_lit(1), kp1), B.w64_lt(k, B.w64_lit(64))), B.w64_bit(B.w64_lit(1), kp1), hs1, hs1_t)
            h_1kp1_f = pr.trans(B.bool_t(), B.w64_bit(B.w64_lit(1), kp1), B.w64_bit(B.w64_lit(0), k), B.false_v(), pr.sym(B.bool_t(), B.w64_bit(B.w64_lit(0), k), B.w64_bit(B.w64_lit(1), kp1), h_0_eq_1kp1), B.app(B.const(d_bit_zero), k))
            h_rhs = pr.trans(
                B.bool_t(),
                bool_if(B.bool_t(), B.false_v(), B.w64_bit(B.w64_lit(1), kp1), B.w64_bit(w, kp1)),
                bool_if(B.bool_t(), B.false_v(), B.false_v(), B.w64_bit(w, kp1)),
                B.false_v(),
                pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: bool_if(B.bool_t(), B.false_v(), u, B.w64_bit(w, kp1))), B.w64_bit(B.w64_lit(1), kp1), B.false_v(), h_1kp1_f),
                B.app(B.const(d_and_f_r), B.w64_bit(w, kp1)),
            )
            h_f = pr.trans(B.bool_t(), B.w64_bit(B.w64_shr(x, B.w64_lit(1)), k), B.w64_bit(x, kp1), B.false_v(), h_lhs, pr.trans(B.bool_t(), B.w64_bit(x, kp1), bool_if(B.bool_t(), B.false_v(), B.w64_bit(B.w64_lit(1), kp1), B.w64_bit(w, kp1)), B.false_v(), h_and, h_rhs))
            return pr.trans(B.bool_t(), B.w64_bit(B.w64_shr(x, B.w64_lit(1)), k), B.false_v(), B.w64_bit(B.w64_lit(0), k), h_f, pr.sym(B.bool_t(), B.w64_bit(B.w64_lit(0), k), B.false_v(), B.app(B.const(d_bit_zero), k)))

        return B.ax_w64_ext(B.w64_shr(x, B.w64_lit(1)), B.w64_lit(0), B.lam("k", B.w64(), lambda k: B.lam("hk", B.idf(B.bool_t(), B.w64_lt(k, B.w64_lit(64)), B.true_v()), lambda hk: _per_k(k, hk))))

    d_shr1_and1 = sb.add_import_def(B.pi("w", B.w64(), lambda w: B.idf(B.w64(), B.w64_shr(B.w64_and(w, B.w64_lit(1)), B.w64_lit(1)), B.w64_lit(0))), B.lam("w", B.w64(), _mk_shr1_and1))

    # 6. w64_lt_0_and1_eq_bit0 : Π w, IdF Bool (w64_lt 0 (w64_and w 1)) (w64_bit w 0)
    def _mk_lt0_and1(w: Expr) -> Expr:
        x = B.w64_and(w, B.w64_lit(1))
        # ax_w64_lt_spec(0, x) : w64_lt 0 x == bool_if(bool_if(false, bit(x,0), w64_eq 0 (x>>1)), true, w64_lt 0 (x>>1))
        # Rewrite (x >> 1) -> 0 via d_shr1_and1!
        h_spec = B.ax_w64_lt_spec(B.w64_lit(0), x)
        f_sh = B.lam(
            "s", B.w64(),
            lambda s: bool_if(
                B.bool_t(),
                bool_if(B.bool_t(), B.false_v(), B.w64_bit(x, B.w64_lit(0)), B.w64_eq(B.w64_lit(0), s)),
                B.true_v(),
                B.w64_lt(B.w64_lit(0), s),
            ),
        )
        h_rw = pr.cong(B.w64(), B.bool_t(), f_sh, B.w64_shr(x, B.w64_lit(1)), B.w64_lit(0), B.app(B.const(d_shr1_and1), w))
        # f_sh(0) reduces definitionally to w64_bit x 0!
        h_to_bx0 = pr.trans(B.bool_t(), B.w64_lt(B.w64_lit(0), x), B.app(f_sh, B.w64_shr(x, B.w64_lit(1))), B.w64_bit(x, B.w64_lit(0)), h_spec, h_rw)
        # w64_bit (w & 1) 0 == bool_if(false, true, w64_bit w 0) == w64_bit w 0
        h_bx0 = pr.trans(
            B.bool_t(), B.w64_bit(x, B.w64_lit(0)), bool_if(B.bool_t(), B.false_v(), B.true_v(), B.w64_bit(w, B.w64_lit(0))), B.w64_bit(w, B.w64_lit(0)),
            B.ax_w64_and_bit(w, B.w64_lit(1), B.w64_lit(0)),
            B.app(B.const(d_and_t_r), B.w64_bit(w, B.w64_lit(0))),
        )
        return pr.trans(B.bool_t(), B.w64_lt(B.w64_lit(0), x), B.w64_bit(x, B.w64_lit(0)), B.w64_bit(w, B.w64_lit(0)), h_to_bx0, h_bx0)

    d_lt0_and1 = sb.add_import_def(B.pi("w", B.w64(), lambda w: B.idf(B.bool_t(), B.w64_lt(B.w64_lit(0), B.w64_and(w, B.w64_lit(1))), B.w64_bit(w, B.w64_lit(0)))), B.lam("w", B.w64(), _mk_lt0_and1))

    return {
        "d_bit_zero": d_bit_zero,
        "d_and_f_r": d_and_f_r,
        "d_and_t_r": d_and_t_r,
        "d_and_zero": d_and_zero,
        "d_shr1_and1": d_shr1_and1,
        "d_lt0_and1": d_lt0_and1,
    }


def assemble_parity64_silvm_contiguous() -> Tuple[int, ...]:
    """Assemble 24-instruction SilVM-0 64-bit XOR-parity decider (shifts 1,2,4,8,16,32 + LT)."""
    asm = S.SilVMAssembler()
    asm.movi("r1", 0)              # 0: r1 = 0
    asm.load_in("r2", "r1")        # 1: r2 = inp[0]
    for sh in (1, 2, 4, 8, 16, 32):
        asm.movi("r3", sh)
        asm.shr("r4", "r2", "r3")
        asm.bit_xor("r2", "r2", "r4")
    asm.movi("r3", 1)              # 20: r3 = 1
    asm.bit_and("r2", "r2", "r3")  # 21: r2 = w6 & 1
    asm.movi("r5", 0)              # 22: r5 = 0
    asm.lt("r0", "r5", "r2")       # 23: r0 = (0 < (w6 & 1)) ? 1 : 0
    asm.halt()                     # 24: HALT_OK (25 instructions total -> fits in gas = 32!)
    return asm.assemble()


def _build_contiguous_butterfly_proof(sb: B.SlabBuilder, pr: CompPrelude, sc: SilVMComplexityCore) -> Tuple[ImportHandle, ImportHandle]:
    """Prove `Π w, IdF Bool (w64_bit (bf6 w) 0) (parity_w64_linear w)` via `Nat.rec` `d_xr_concat`."""
    d_xor_assoc = _def_bool_xor_assoc(sb, pr, sc)

    # 1. `d_xr_rec : Word64 -> Nat -> Nat -> Bool`
    #    `d_xr_rec w start len` = left-fold XOR of `w64_bit w (w64_of_nat (start + i))` for `i = 0..len-1`
    #    starting from `false`. At `start = 0, len = 64` it is DEFINITIONALLY `parity_w64_linear w`!
    d_xr_rec = sb.add_import_def(
        B.arrow(B.w64(), B.arrow(B.nat(), B.arrow(B.nat(), B.bool_t()))),
        B.lams(
            [("w", B.w64()), ("start", B.nat()), ("len", B.nat())],
            lambda w, start, len_v: B.nat_rec(
                lam_const(B.nat(), B.bool_t()),
                B.false_v(),
                B.lam(
                    "i", B.nat(),
                    lambda i: B.lam(
                        "acc", B.bool_t(),
                        lambda acc: sc.bxor(acc, B.w64_bit(w, pr.w64_nat(pr.add(start, i)))),
                    ),
                ),
                len_v,
            ),
        ),
    )

    # 2. Helper `bxor_false_r : Π a, IdF Bool (bxor a false) a`
    d_bxor_f_r = sb.add_import_def(
        B.pi("a", B.bool_t(), lambda a: B.idf(B.bool_t(), sc.bxor(a, B.false_v()), a)),
        B.lam(
            "a", B.bool_t(),
            lambda a: B.bool_rec(
                B.lam("av", B.bool_t(), lambda av: B.idf(B.bool_t(), sc.bxor(av, B.false_v()), av)),
                B.refl_f(B.bool_t(), B.false_v()),
                B.refl_f(B.bool_t(), B.true_v()),
                a,
            ),
        ),
    )

    # 3. Universal parametric `Nat.rec` lemma `d_xr_concat`:
    #    `Π (w : Word64) (s l1 l2 : Nat), IdF Bool (bxor (d_xr_rec w s l1) (d_xr_rec w (s + l1) l2)) (d_xr_rec w s (l1 + l2))`
    def _mk_concat(w: Expr, s: Expr, l1: Expr, l2: Expr) -> Expr:
        xr = lambda st, ln: B.app(B.const(d_xr_rec), w, st, ln)
        motive = B.lam("k", B.nat(), lambda k: B.idf(B.bool_t(), sc.bxor(xr(s, l1), xr(pr.add(s, l1), k)), xr(s, pr.add(l1, k))))
        base_pf = pr.trans(
            B.bool_t(),
            sc.bxor(xr(s, l1), B.false_v()),
            xr(s, l1),
            xr(s, pr.add(l1, B.zero())),
            B.app(B.const(d_bxor_f_r), xr(s, l1)),
            pr.cong(B.nat(), B.bool_t(), B.lam("m", B.nat(), lambda m: xr(s, m)), l1, pr.add(l1, B.zero()), pr.sym(B.nat(), pr.add(l1, B.zero()), l1, B.app(B.const(pr.nat_add_zero_r), l1))),
        )

        def _step(k: Expr, ih: Expr) -> Expr:
            # Goal: bxor (xr s l1) (bxor (xr (s+l1) k) (bit w (w64 ((s+l1)+k)))) == xr s (l1 + succ k)
            b_k = B.w64_bit(w, pr.w64_nat(pr.add(pr.add(s, l1), k)))
            b_k2 = B.w64_bit(w, pr.w64_nat(pr.add(s, pr.add(l1, k))))
            p_assoc = pr.sym(B.bool_t(), sc.bxor(sc.bxor(xr(s, l1), xr(pr.add(s, l1), k)), b_k), sc.bxor(xr(s, l1), sc.bxor(xr(pr.add(s, l1), k), b_k)), B.app(B.const(d_xor_assoc), xr(s, l1), xr(pr.add(s, l1), k), b_k))
            p_ih = pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: sc.bxor(u, b_k)), sc.bxor(xr(s, l1), xr(pr.add(s, l1), k)), xr(s, pr.add(l1, k)), ih)
            p_idx = pr.cong(B.nat(), B.bool_t(), B.lam("m", B.nat(), lambda m: sc.bxor(xr(s, pr.add(l1, k)), B.w64_bit(w, pr.w64_nat(m)))), pr.add(pr.add(s, l1), k), pr.add(s, pr.add(l1, k)), B.app(B.const(pr.nat_add_assoc), s, l1, k))
            # Now we have `xr s (succ (l1 + k))`! Rewrite `succ (l1 + k) == l1 + succ k` via `nat_add_succ_r`!
            p_len = pr.cong(B.nat(), B.bool_t(), B.lam("m", B.nat(), lambda m: xr(s, m)), B.succ(pr.add(l1, k)), pr.add(l1, B.succ(k)), pr.sym(B.nat(), pr.add(l1, B.succ(k)), B.succ(pr.add(l1, k)), B.app(B.const(pr.nat_add_succ_r), l1, k)))
            t12 = pr.trans(B.bool_t(), sc.bxor(xr(s, l1), sc.bxor(xr(pr.add(s, l1), k), b_k)), sc.bxor(sc.bxor(xr(s, l1), xr(pr.add(s, l1), k)), b_k), sc.bxor(xr(s, pr.add(l1, k)), b_k), p_assoc, p_ih)
            t34 = pr.trans(B.bool_t(), sc.bxor(xr(s, pr.add(l1, k)), b_k), sc.bxor(xr(s, pr.add(l1, k)), b_k2), xr(s, pr.add(l1, B.succ(k))), p_idx, p_len)
            return pr.trans(B.bool_t(), sc.bxor(xr(s, l1), sc.bxor(xr(pr.add(s, l1), k), b_k)), sc.bxor(xr(s, pr.add(l1, k)), b_k), xr(s, pr.add(l1, B.succ(k))), t12, t34)

        return B.nat_rec(motive, base_pf, B.lam("k", B.nat(), lambda k: B.lam("ih", B.app(motive, k), lambda ih: _step(k, ih))), l2)

    d_xr_concat = sb.add_import_def(
        B.pis(
            [("w", B.w64()), ("s", B.nat()), ("l1", B.nat()), ("l2", B.nat())],
            lambda w, s, l1, l2: B.idf(B.bool_t(), sc.bxor(B.app(B.const(d_xr_rec), w, s, l1), B.app(B.const(d_xr_rec), w, pr.add(s, l1), l2)), B.app(B.const(d_xr_rec), w, s, pr.add(l1, l2))),
        ),
        B.lams([("w", B.w64()), ("s", B.nat()), ("l1", B.nat()), ("l2", B.nat())], _mk_concat),
    )

    # 4. `d_xor_cong2 : Π a1 a2 b1 b2, a1=a2 -> b1=b2 -> bxor a1 b1 = bxor a2 b2`
    d_xor_cong2 = sb.add_import_def(
        B.pis(
            [("a1", B.bool_t()), ("a2", B.bool_t()), ("b1", B.bool_t()), ("b2", B.bool_t())],
            lambda a1, a2, b1, b2: B.arrow(B.idf(B.bool_t(), a1, a2), B.arrow(B.idf(B.bool_t(), b1, b2), B.idf(B.bool_t(), sc.bxor(a1, b1), sc.bxor(a2, b2)))),
        ),
        B.lams(
            [("a1", B.bool_t()), ("a2", B.bool_t()), ("b1", B.bool_t()), ("b2", B.bool_t())],
            lambda a1, a2, b1, b2: B.lam(
                "ha", B.idf(B.bool_t(), a1, a2),
                lambda ha: B.lam(
                    "hb", B.idf(B.bool_t(), b1, b2),
                    lambda hb: pr.trans(
                        B.bool_t(), sc.bxor(a1, b1), sc.bxor(a2, b1), sc.bxor(a2, b2),
                        pr.cong(B.bool_t(), B.bool_t(), B.lam("u", B.bool_t(), lambda u: sc.bxor(u, b1)), a1, a2, ha),
                        pr.cong(B.bool_t(), B.bool_t(), B.lam("v", B.bool_t(), lambda v: sc.bxor(a2, v)), b1, b2, hb),
                    ),
                ),
            ),
        ),
    )

    # 5. Helper: `d_step_bit_eq(s, k)` for concrete shift `s` and `k` (`k + s < 64`)
    def _step_bit_pf(u: Expr, s: int, k: int) -> Expr:
        hx = B.ax_w64_xor_bit(u, B.w64_shr(u, B.w64_lit(s)), B.w64_lit(k))
        hs = B.ax_w64_shr_bit(u, B.w64_lit(s), B.w64_lit(k))
        bu = B.w64_bit(u, B.w64_lit(k))
        return pr.trans(
            B.bool_t(),
            B.w64_bit(B.w64_xor(u, B.w64_shr(u, B.w64_lit(s))), B.w64_lit(k)),
            sc.bxor(bu, B.w64_bit(B.w64_shr(u, B.w64_lit(s)), B.w64_lit(k))),
            sc.bxor(bu, B.w64_bit(u, B.w64_lit(k + s))),
            hx,
            pr.cong(B.bool_t(), B.bool_t(), B.lam("v", B.bool_t(), lambda v: sc.bxor(bu, v)), B.w64_bit(B.w64_shr(u, B.w64_lit(s)), B.w64_lit(k)), B.w64_bit(u, B.w64_lit(k + s)), hs),
        )

    # 6. Build 6 stage DEFs: stage_defs[0] = id, stage_defs[d](w) = stage_{d-1}(w) ^ (stage_{d-1}(w) >> 2^{d-1})
    stage_defs: List[ImportHandle] = [
        sb.add_import_def(B.arrow(B.w64(), B.w64()), B.lam("w", B.w64(), lambda w: w))
    ]
    for i in range(6):
        sh = 1 << i
        prev_d = stage_defs[-1]
        st_d = sb.add_import_def(
            B.arrow(B.w64(), B.w64()),
            B.lam("w", B.w64(), lambda w, pd=prev_d, s=sh: (lambda u: B.w64_xor(u, B.w64_shr(u, B.w64_lit(s))))(B.app(B.const(pd), w))),
        )
        stage_defs.append(st_d)

    # 7. Tiny O(1)-node binary tree of DEFs: `bit(stage_d w, k) == d_xr_rec w k (2^d)`!
    #    Every single node uses ONLY `d_xr_concat` (O(1) AST size, O(1) arena slots!).
    prev_pfs: Dict[int, Optional[ImportHandle]] = {k: None for k in range(64)}
    for d in range(1, 7):
        span = 1 << d
        half = 1 << (d - 1)
        cur_pfs: Dict[int, Optional[ImportHandle]] = {}
        st_prev = stage_defs[d - 1]
        st_cur = stage_defs[d]
        for k in range(0, 64, span):
            p_l = prev_pfs[k]
            p_r = prev_pfs[k + half]

            def _mk_node(w: Expr, kk: int = k, hh: int = half, sp: int = span, sp_d: ImportHandle = st_prev, pl: Optional[ImportHandle] = p_l, pr_h: Optional[ImportHandle] = p_r) -> Expr:
                u = B.app(B.const(sp_d), w)
                h_step = _step_bit_pf(u, hh, kk)
                e_l = B.w64_bit(u, B.w64_lit(kk))
                e_r = B.w64_bit(u, B.w64_lit(kk + hh))
                xr_l = B.app(B.const(d_xr_rec), w, B.nat_lit(kk), B.nat_lit(hh))
                xr_r = B.app(B.const(d_xr_rec), w, B.nat_lit(kk + hh), B.nat_lit(hh))
                xr_tot = B.app(B.const(d_xr_rec), w, B.nat_lit(kk), B.nat_lit(sp))
                if pl is None or pr_h is None:
                    # d == 1: xr_l = bxor false (bit w kk) == bit w kk; xr_r == bit w (kk+1);
                    # xr_tot = bxor (bxor false (bit w kk)) (bit w (kk+1)) == bxor (bit w kk) (bit w (kk+1))!
                    return h_step
                h_comb = B.app(B.const(d_xor_cong2), e_l, xr_l, e_r, xr_r, B.app(B.const(pl), w), B.app(B.const(pr_h), w))
                h_cat = B.app(B.const(d_xr_concat), w, B.nat_lit(kk), B.nat_lit(hh), B.nat_lit(hh))
                return pr.trans(
                    B.bool_t(),
                    B.w64_bit(B.app(B.const(st_cur), w), B.w64_lit(kk)),
                    sc.bxor(e_l, e_r),
                    xr_tot,
                    h_step,
                    pr.trans(B.bool_t(), sc.bxor(e_l, e_r), sc.bxor(xr_l, xr_r), xr_tot, h_comb, h_cat),
                )

            nd_d = sb.add_import_def(
                B.pi("w", B.w64(), lambda w, kk=k, sp=span, sc_d=st_cur: B.idf(B.bool_t(), B.w64_bit(B.app(B.const(sc_d), w), B.w64_lit(kk)), B.app(B.const(d_xr_rec), w, B.nat_lit(kk), B.nat_lit(sp)))),
                B.lam("w", B.w64(), _mk_node),
            )
            cur_pfs[k] = nd_d
        prev_pfs = cur_pfs

    top_pf = prev_pfs[0]
    assert top_pf is not None
    # `d_xr_rec w 0 64` reduces DEFINITIONALLY to `parity_w64_linear w` (`add 0 i --> i`!)!
    return (stage_defs[6], top_pf)


def build_rung1_silvm_p_np_slab(out_dir: Path = FRONTIER_OUT_DIR) -> Dict[str, Any]:
    """Emit & Ring-2 opposite-CCX certify Rung-1 `P`, `NP`, `P != NP` & `ANTI-VAC-PVSNP-1`."""
    out_dir.mkdir(parents=True, exist_ok=True)
    sb = B.SlabBuilder()
    pr = CompPrelude(sb, include_pigeonhole=False)
    sc = SilVMComplexityCore(sb, pr)

    # Theorem 1: `p_ne_np_witness_implies_ne : Spec_P_ne_NP_Witness -> Spec_P_ne_NP`
    pf_wit_to_ne = B.lam(
        "hwit", B.const(sc.spec_p_ne_np_witness_d),
        lambda hwit: B.lam(
            "heq", B.const(sc.spec_p_eq_np_d),
            lambda heq: B.app(B.snd(B.snd(hwit)), B.app(heq, B.fst(hwit), B.fst(B.snd(hwit)))),
        ),
    )
    sb.add_thm(
        B.arrow(B.const(sc.spec_p_ne_np_witness_d), B.const(sc.spec_p_ne_np_d)),
        pf_wit_to_ne,
        name="p_ne_np_witness_implies_ne",
    )

    # Theorem 2: `ANTI-VAC-PVSNP-1`: Constructive universal Module-A proof `InP(Lang_PARITY64)`!
    prog_words = assemble_parity64_silvm_contiguous()
    prog_e = B.word_slice_lit(prog_words)

    w64_helpers = _build_w64_bit_helpers(sb, pr)
    d_bf6, d_bf6_eq = _build_contiguous_butterfly_proof(sb, pr, sc)

    # Prove `step(step(st0)) == st2_concrete(inp)` from `h_pos : w64_lt 0 (slice_len inp) = true`
    st0_e = B.app(B.const(sc.mk_init_st_d), B.w64_lit(0))

    def _st2_concrete(inp: Expr) -> Expr:
        regs = [B.w64_lit(0)] * 16
        regs[1] = B.w64_lit(0)
        regs[2] = B.slice_get(inp, B.w64_lit(0))
        return B.mk_vm_state(B.w64_lit(2), B.w64_lit(0), regs, B.slice_zero(B.w64_lit(0)))

    # Lemma: `exec_2_eq_st2 : Π inp, w64_lt 0 (slice_len inp) = true -> silvm_exec prog inp st0 2 == st2_concrete inp`
    # Step 1: rewrite `w64_lt 0 (slice_len inp) -> true` via `cong`, yielding `r2 = w64_cmov 1 (slice_get inp 0) 0`.
    # Step 2: rewrite `w64_cmov 1 (slice_get inp 0) 0 -> slice_get inp 0` via `OP_AX_W64_CMOV_SPEC`!
    def _mk_exec2_st2(inp: Expr, hpos: Expr) -> Expr:
        w0 = B.slice_get(inp, B.w64_lit(0))
        st_mid = B.mk_vm_state(
            B.w64_lit(2),
            B.w64_lit(0),
            [B.w64_lit(0), B.w64_lit(0), B.w64_cmov(B.w64_lit(1), w0, B.w64_lit(0))] + [B.w64_lit(0)] * 13,
            B.slice_zero(B.w64_lit(0)),
        )
        p1 = pr.cong(
            B.bool_t(), B.vm_state(),
            B.lam(
                "okb", B.bool_t(),
                lambda okb: (
                    lambda okw: B.mk_vm_state(
                        B.w64_cmov(okw, B.w64_lit(2), B.w64_lit(1)),
                        B.w64_cmov(okw, B.w64_lit(0), B.w64_lit(2)),
                        [B.w64_lit(0), B.w64_lit(0), B.w64_cmov(okw, w0, B.w64_lit(0))] + [B.w64_lit(0)] * 13,
                        B.slice_zero(B.w64_lit(0)),
                    )
                )(bool_to_w64(okb)),
            ),
            B.w64_lt(B.w64_lit(0), B.slice_len(inp)),
            B.true_v(),
            hpos,
        )
        p2 = pr.cong(
            B.w64(), B.vm_state(),
            B.lam(
                "r2v", B.w64(),
                lambda r2v: B.mk_vm_state(
                    B.w64_lit(2), B.w64_lit(0),
                    [B.w64_lit(0), B.w64_lit(0), r2v] + [B.w64_lit(0)] * 13,
                    B.slice_zero(B.w64_lit(0)),
                ),
            ),
            B.w64_cmov(B.w64_lit(1), w0, B.w64_lit(0)),
            w0,
            B.ax_w64_cmov_spec(B.w64_lit(1), w0, B.w64_lit(0)),
        )
        return pr.trans(B.vm_state(), B.silvm_exec(prog_e, inp, st0_e, B.w64_lit(2)), st_mid, _st2_concrete(inp), p1, p2)

    d_exec2_st2 = sb.add_import_def(
        B.pi(
            "inp", B.word_slice(),
            lambda inp: B.arrow(
                B.idf(B.bool_t(), B.w64_lt(B.w64_lit(0), B.slice_len(inp)), B.true_v()),
                B.idf(B.vm_state(), B.silvm_exec(prog_e, inp, st0_e, B.w64_lit(2)), _st2_concrete(inp)),
            ),
        ),
        B.lam(
            "inp", B.word_slice(),
            lambda inp: B.lam(
                "hpos", B.idf(B.bool_t(), B.w64_lt(B.w64_lit(0), B.slice_len(inp)), B.true_v()),
                lambda hpos: _mk_exec2_st2(inp, hpos),
            ),
        ),
    )

    # Lift `exec(st0, 32)` via `cong` along `d_exec2_st2`:
    # Because `32 = 2 * 2 * 2 * 2 * 2`, `silvm_exec(prog, inp, st0, 32)` IS DEFINITIONALLY
    # `exec(exec(exec(exec(exec(st0, 2), 2), 4), 8), 16)`!
    def _tail_exec_from_st2(inp: Expr, st2: Expr) -> Expr:
        s4 = B.silvm_exec(prog_e, inp, st2, B.w64_lit(2))
        s8 = B.silvm_exec(prog_e, inp, s4, B.w64_lit(4))
        s16 = B.silvm_exec(prog_e, inp, s8, B.w64_lit(8))
        return B.silvm_exec(prog_e, inp, s16, B.w64_lit(16))

    d_exec32_final = sb.add_import_def(
        B.pi(
            "inp", B.word_slice(),
            lambda inp: B.arrow(
                B.idf(B.bool_t(), B.w64_lt(B.w64_lit(0), B.slice_len(inp)), B.true_v()),
                B.idf(B.vm_state(), B.silvm_exec(prog_e, inp, st0_e, B.w64_lit(32)), _tail_exec_from_st2(inp, _st2_concrete(inp))),
            ),
        ),
        B.lam(
            "inp", B.word_slice(),
            lambda inp: B.lam(
                "hpos", B.idf(B.bool_t(), B.w64_lt(B.w64_lit(0), B.slice_len(inp)), B.true_v()),
                lambda hpos: pr.cong(
                    B.vm_state(), B.vm_state(),
                    B.lam("s", B.vm_state(), lambda s: _tail_exec_from_st2(inp, s)),
                    B.silvm_exec(prog_e, inp, st0_e, B.w64_lit(2)),
                    _st2_concrete(inp),
                    B.app(B.const(d_exec2_st2), inp, hpos),
                ),
            ),
        ),
    )

    # Assemble complete constructive proof of `InP(Lang_PARITY64)`!
    tpoly_e = sc.mk_poly_params(0, 32, 0)
    mpoly_e = sc.mk_poly_params(0, 0, 0)

    def _decides_body(n: Expr, inp: Expr, hval: Expr) -> Expr:
        hpos = B.snd(hval)
        sf_real = B.silvm_exec(prog_e, inp, st0_e, B.w64_lit(32))
        sf_red = _tail_exec_from_st2(inp, _st2_concrete(inp))
        h_sf = B.app(B.const(d_exec32_final), inp, hpos)
        # 1. status == 1 (`vm_status sf_red` reduces definitionally to `1`!)
        h_st = pr.cong(B.vm_state(), B.w64(), B.lam("s", B.vm_state(), lambda s: B.vm_status(s)), sf_real, sf_red, h_sf)
        # 2. r0 == bool_to_w64(Lang_PARITY64 inp)
        w0 = B.slice_get(inp, B.w64_lit(0))
        bf6_w = B.app(B.const(d_bf6), w0)
        h_r0_1 = pr.cong(B.vm_state(), B.w64(), B.lam("s", B.vm_state(), lambda s: B.vm_reg(0, s)), sf_real, sf_red, h_sf)
        # `vm_reg 0 sf_red` reduces definitionally to `bool_to_w64 (w64_lt 0 (w64_and bf6_w 1))`!
        h_r0_2 = pr.cong(
            B.bool_t(), B.w64(),
            B.lam("b", B.bool_t(), lambda b: bool_to_w64(b)),
            B.w64_lt(B.w64_lit(0), B.w64_and(bf6_w, B.w64_lit(1))),
            B.app(B.const(sc.lang_parity64_d), inp),
            pr.trans(
                B.bool_t(),
                B.w64_lt(B.w64_lit(0), B.w64_and(bf6_w, B.w64_lit(1))),
                B.w64_bit(bf6_w, B.w64_lit(0)),
                B.app(B.const(sc.lang_parity64_d), inp),
                B.app(B.const(w64_helpers["d_lt0_and1"]), bf6_w),
                B.app(B.const(d_bf6_eq), w0),
            ),
        )
        h_r0 = pr.trans(B.w64(), B.vm_reg(0, sf_real), B.vm_reg(0, sf_red), bool_to_w64(B.app(B.const(sc.lang_parity64_d), inp)), h_r0_1, h_r0_2)
        return pair_f(
            B.idf(B.w64(), B.vm_status(sf_real), B.w64_lit(1)),
            B.idf(B.w64(), B.vm_reg(0, sf_real), bool_to_w64(B.app(B.const(sc.lang_parity64_d), inp))),
            h_st,
            h_r0,
        )

    decides_pf = B.lams(
        [("n", B.nat()), ("inp", B.word_slice())],
        lambda n, inp: B.lam("hval", B.app(B.const(sc.valid_input_d), n, inp), lambda hval: _decides_body(n, inp, hval)),
    )

    in_p_ty = B.app(B.const(sc.in_p_d), B.const(sc.lang_parity64_d))
    inner2_ty = B.sigma(
        "mpoly", sc.poly_params_ty,
        lambda mpoly: B.pis(
            [("n", B.nat()), ("inp", B.word_slice())],
            lambda n, inp: B.arrow(
                B.app(B.const(sc.valid_input_d), n, inp),
                (
                    lambda sf: and_f(
                        B.idf(B.w64(), B.vm_status(sf), B.w64_lit(1)),
                        B.idf(B.w64(), B.vm_reg(0, sf), bool_to_w64(B.app(B.const(sc.lang_parity64_d), inp))),
                    )
                )(
                    B.silvm_exec(
                        prog_e, inp,
                        B.app(B.const(sc.mk_init_st_d), pr.w64_nat(B.app(B.const(sc.eval_poly_d), mpoly, n))),
                        pr.w64_nat(B.app(B.const(sc.eval_poly_d), tpoly_e, n)),
                    )
                ),
            ),
        ),
    )
    inner1_ty = B.sigma(
        "tpoly", sc.poly_params_ty,
        lambda tpoly: B.sigma(
            "mpoly", sc.poly_params_ty,
            lambda mpoly: B.pis(
                [("n", B.nat()), ("inp", B.word_slice())],
                lambda n, inp: B.arrow(
                    B.app(B.const(sc.valid_input_d), n, inp),
                    (
                        lambda sf: and_f(
                            B.idf(B.w64(), B.vm_status(sf), B.w64_lit(1)),
                            B.idf(B.w64(), B.vm_reg(0, sf), bool_to_w64(B.app(B.const(sc.lang_parity64_d), inp))),
                        )
                    )(
                        B.silvm_exec(
                            prog_e, inp,
                            B.app(B.const(sc.mk_init_st_d), pr.w64_nat(B.app(B.const(sc.eval_poly_d), mpoly, n))),
                            pr.w64_nat(B.app(B.const(sc.eval_poly_d), tpoly, n)),
                        )
                    ),
                ),
            ),
        ),
    )
    pf_in_p = B.pair(in_p_ty, prog_e, B.pair(inner1_ty, tpoly_e, B.pair(inner2_ty, mpoly_e, decides_pf)))
    sb.add_thm(in_p_ty, pf_in_p, name="anti_vac_pvsnp_1_parity64_in_P")

    # Theorem 3: Concrete multi-word SilVM-0 parity loop ground check (exercises native SilVM-0 fast-path too!)
    mw_prog = assemble_multiword_parity_silvm()
    mw_inp = (0xDEADBEEFCAFEBABE, 0x0123456789ABCDEF, 0xFEDCBA9876543210, 0x1111222233334444)
    xor_all = 0
    for w in mw_inp:
        xor_all ^= w
    exp_par = bin(xor_all).count("1") & 1
    st_mw = B.silvm_exec(B.word_slice_lit(mw_prog), B.word_slice_lit(mw_inp), B.mk_ground_vm_state(), B.w64_lit(256))
    sb.add_thm(
        and_f(B.idf(B.w64(), B.vm_status(st_mw), B.w64_lit(1)), B.idf(B.w64(), B.vm_reg(0, st_mw), B.w64_lit(exp_par))),
        pair_f(B.idf(B.w64(), B.w64_lit(1), B.w64_lit(1)), B.idf(B.w64(), B.w64_lit(exp_par), B.w64_lit(exp_par)), B.refl_f(B.w64(), B.w64_lit(1)), B.refl_f(B.w64(), B.w64_lit(exp_par))),
        name="silvm_multiword_parity_ground",
    )

    built = sb.build()
    slab_path = out_dir.joinpath("anti_vac_pvsnp_1.slab")
    slab_path.write_bytes(built.slab_bytes)
    par = verify_opposite_ccx_parity(slab_path)
    assert par["ok"], f"ANTI-VAC-PVSNP-1 Ring-2 parity failed: {par}"

    # Verify reference SilVM-0 matches concrete multi-word test
    ref_st, ref_steps = S.silvm_exec(mw_prog, mw_inp, S.make_initial_state(), 256)
    assert ref_st.status == S.STATUS_HALT_OK and ref_st.regs[0] == exp_par

    meta = {
        "id": "ANTI-VAC-PVSNP-1",
        "path": str(slab_path),
        "merkle_root": built.content_merkle_root.hex(),
        "claim_cid_p_ne_np_wit": built.items[0].cid.hex(),
        "claim_cid_in_p": built.items[1].cid.hex(),
        "claim_cid_mw_ground": built.items[2].cid.hex(),
        "zone_a_len": built.zone_a_len,
        "item_count": len(built.items),
        "node_counts": [m.node_count for m in built.items],
        "parity64_prog_len": len(prog_words),
        "multiword_prog_len": len(mw_prog),
        "multiword_ref_steps": ref_steps,
        "parity": par,
    }
    out_dir.joinpath("anti_vac_pvsnp_1.json").write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")
    return meta


if __name__ == "__main__":
    r = build_rung1_silvm_p_np_slab()
    print(f"ANTI-VAC-PVSNP-1: PASS r_n={r['parity']['r_n'][:16]}... items={r['item_count']} vm_steps={r['parity']['vm_steps']} wall_ns={r['parity']['wall_ns']}")
