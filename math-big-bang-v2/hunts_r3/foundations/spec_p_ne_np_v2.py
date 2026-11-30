r"""Unbounded `Nat`-Indexed Finite-Table Single-Tape Turing Machine `Spec_P_ne_NP_v2` in `2LTT-SILICON-A`.

Clean-sheet Round-3 Track 1 Foundational Upgrade (closing Classical Mathematician Critique #2
AND Code Review P1 #1):
  - Input domain: unbounded binary strings `BinStr := (n : Nat) * (Nat -> Bool)` (ZERO `2^64` cap!)
  - Machine model: CONCRETE FIRST-ORDER FINITE TRANSITION TABLE single-tape Turing Machine:
      * ZERO higher-order `delta : Nat -> Nat -> Nat -> Nat` function parameter!
      * `TransEntry := Nat * (Nat * (Nat * (Nat * Nat)))` = `(q_in, sym_in, q_out, sym_out, dir)`
      * `TransTable : Nat -> Sort(F, 0)` (length-indexed concrete finite tuple built by `Nat.rec`)
      * `TM := Sigma (q_pred : Nat), Sigma (q_acc : Nat), Sigma (q_rej : Nat), Sigma (tlen : Nat), TransTable tlen`
        where `Q = succ q_pred >= 1` is the fixed finite state count `{0..q_pred}` and the tape
        alphabet is fixed to `{0 = Blank, 1 = Bit0, 2 = Bit1}` via explicit 3-way `Nat` case split!
      * `tm_step` executes ONLY structural `Nat.rec` recursion over the finite transition table,
        clamping every state `< Q`, every read/written symbol `< 3`, and every move to `{STAY, LEFT, RIGHT}`!
  - Tape configuration: bi-infinite two-stack tape (`Config := Bool -> Nat -> Nat`, 1-leaf `V_PI`
    avoiding `V_SIGMA` eta blowup in `conv`) executed via `Nat.rec` (`tm_run`)
  - Polynomial bounds: exact unbounded `eval_poly (c, (d, b)) n = c * n^d + b : Nat`
  - Prefix-extensionality predicate: `PrefixExt(L) := forall n b1 b2, (forall i < n, b1 i = b2 i) -> L (n, b1) = L (n, b2)`
    integrated into `InP_unbounded`, `InNP_unbounded`, and `Spec_P_ne_NP_v2` so languages cannot
    read tape bits past `n` (matching the TM input tape convention)
  - Classical quantifiers: double-negated existential `Not (Not (Sigma ...))` in `InP_unbounded`
    and `InNP_unbounded`, PLUS explicit Module-A `LEM_Prop` AND Univalence-safe `LEM_hProp`
    (`forall (P : Sort(F, 0)), IsProp P -> Or P (P -> Empty)`, `IsProp P := forall x y : P, IdF P x y`)
  - ZERO `Word64`, ZERO `WordSlice`, ZERO `SilVM`, ZERO primitive silicon axioms (`0x52..0x70`)!

Verified Theorems (dual-CCX `siv3_check_gcc_o2.exe == siv3.exe`, fresh 128-bit nonce, 0 dead slices):
  0. `def_Spec_P_ne_NP_v2_classical` (exported `KIND_DEF`, Module-A `LEM_Prop`)
  1. `def_LEM_hProp` (exported `KIND_DEF`, Univalence-safe `IsProp`-restricted excluded middle)
  2. `def_Spec_P_ne_NP_v2_hprop` (exported `KIND_DEF`, `LEM_hProp`-parameterized `Spec_P_ne_NP_v2`)
  3. `thm_parity_in_P_unbounded` (`InP_unbounded PARITY_lang`, all unbounded `n : Nat`, 6-rule finite table + `PrefixExt`)
  4. `thm_P_subset_NP_unbounded` (`forall L, InP_unbounded L -> InNP_unbounded L`)
  5. `thm_no_wraparound_2pow64` (`Not (IdF Nat (nat_add (nat_pow2 64) 1) 1)`)
  6. `thm_bad_tm_rejects_empty` (anti-vacuity: always-reject 0-rule finite-table TM cannot decide `L_always_true`)
  7. `thm_bad_lang_not_decided` (anti-vacuity: `M_parity` cannot decide `L_always_true`)
  8. `thm_spec_p_ne_np_v2_classical_elim` (exhibits `LEM_Prop` cleanly in `KIND_CLAIM`, `lem_strength="type_level"`)
  9. `thm_spec_p_ne_np_v2_hprop_elim` (exhibits `LEM_hProp` cleanly in `KIND_CLAIM`, `lem_strength="hprop"`)
 10. `thm_lem_prop_implies_lem_hprop` (`LEM_Prop -> LEM_hProp`)
 11. `thm_tm_step_finite_state_and_alphabet` (`forall m cfg, CfgValid m cfg -> CfgValid m (tm_step m cfg)`)
 12. `thm_tm_run_finite_state_and_alphabet` (`forall m x steps, CfgValid m (tm_run m (init_cfg x) steps)`)
 13. `thm_parity_prefix_ext` (`PrefixExt PARITY_lang`)
 14. `thm_non_prefix_ext_rejected` (anti-vacuity: `Not (PrefixExt L_read_past_n)`)

Scope Disclaimer:
  This artifact formalizes the *statement* `Spec_P_ne_NP_v2_classical` and proves elementary
  sanity, anti-vacuity, and finite-state/finite-alphabet step-bound properties. It does NOT
  prove or make progress toward proving `P != NP`.
"""

from __future__ import annotations

import ctypes
import json
import os
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from units import builder_v3 as B  # noqa: E402
from hunts_r3.foundations import siv3_pp  # noqa: E402

Expr = B.Expr

C99_BIN: Path = Path(r"E:\math-big-bang-v2\bin\c99\siv3_check_gcc_o2.exe")
RUST_BIN: Path = Path(r"E:\math-big-bang-v2\cargo-target\release\siv3.exe")
SIV3_PP_BIN: Path = Path(r"E:\math-big-bang-v2\hunts_r3\bin\siv3_pp.exe")
V1_PVSNP_SLAB: Path = Path(r"E:\math-big-bang-v2\frontier_pvsnp\anti_vac_pvsnp_1.slab")
OUT_DIR: Path = Path(r"E:\math-big-bang-v2\hunts_r3\foundations")
OUT_SLAB: Path = OUT_DIR.joinpath("spec_p_ne_np_v2.slab")
OUT_DIFF_JSON: Path = OUT_DIR.joinpath("spec_p_ne_np_v1_vs_v2_diff.json")
OUT_RECEIPT_JSON: Path = OUT_DIR.joinpath("spec_p_ne_np_v2_receipt.json")


def _lam_const(dom: Expr, body: Expr) -> Expr:
    return B.lam("_", dom, lambda _: body)


def _bool_if(res_ty: Expr, on_false: Expr, on_true: Expr, b: Expr) -> Expr:
    return B.bool_rec(_lam_const(B.bool_t(), res_ty), on_false, on_true, b)


def _bool_not(b: Expr) -> Expr:
    return _bool_if(B.bool_t(), B.true_v(), B.false_v(), b)


def _bool_and(a: Expr, b: Expr) -> Expr:
    return _bool_if(B.bool_t(), B.false_v(), b, a)


def _bool_or(a: Expr, b: Expr) -> Expr:
    return _bool_if(B.bool_t(), b, B.true_v(), a)


def _bool_xor(a: Expr, b: Expr) -> Expr:
    return _bool_if(B.bool_t(), b, _bool_not(b), a)


def _not_f(p: Expr) -> Expr:
    return B.arrow(p, B.empty())


def _exfalso(target_ty: Expr, e: Expr) -> Expr:
    return B.empty_rec(_lam_const(B.empty(), target_ty), e)


def _pair_p(a: Expr, b: Expr, x: Expr, y: Expr) -> Expr:
    return B.pair(B.prod(a, b), x, y)


def _nat_case(res_ty: Expr, on_zero: Expr, on_succ_fn: Any, n: Expr) -> Expr:
    return B.nat_rec(_lam_const(B.nat(), res_ty), on_zero, B.lam("k", B.nat(), lambda k: _lam_const(res_ty, on_succ_fn(k))), n)


def _discover_l3_ccx_masks() -> Tuple[int, int]:
    if os.name != "nt":
        return (0x1, 0x2)
    k32 = ctypes.windll.kernel32
    buf_len = ctypes.c_uint32(0)
    k32.GetLogicalProcessorInformationEx(2, None, ctypes.byref(buf_len))
    if buf_len.value == 0:
        return (0x00FF, 0xFF00)
    buf = ctypes.create_string_buffer(buf_len.value)
    if not k32.GetLogicalProcessorInformationEx(2, buf, ctypes.byref(buf_len)):
        return (0x00FF, 0xFF00)
    raw = buf.raw[: buf_len.value]
    masks: List[int] = []
    off = 0
    while off + 8 <= len(raw):
        rel = int.from_bytes(raw[off : off + 4], "little")
        sz = int.from_bytes(raw[off + 4 : off + 8], "little")
        if sz == 0 or off + sz > len(raw):
            break
        if rel == 2 and sz >= 48 and raw[off + 8] == 3:
            m = int.from_bytes(raw[off + 40 : off + 48], "little")
            if m != 0 and m not in masks:
                masks.append(m)
        off += sz
    return (masks[0], masks[1]) if len(masks) >= 2 else (0x00FF, 0xFF00)


def verify_opposite_ccx(slab_path: Path, timeout_s: int = 180) -> Dict[str, Any]:
    nonce = os.urandom(16).hex()
    ccx0, ccx1 = _discover_l3_ccx_masks()
    k32 = ctypes.windll.kernel32 if os.name == "nt" else None

    def _launch(binary: Path, mask: int) -> subprocess.Popen[str]:
        p = subprocess.Popen(
            [str(binary), "verify", str(slab_path), "--nonce", nonce],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        if k32 is not None:
            try:
                k32.SetProcessAffinityMask(ctypes.c_void_p(int(p._handle)), ctypes.c_size_t(mask))
            except Exception:
                pass
        return p

    t0 = time.perf_counter_ns()
    pa = _launch(C99_BIN, ccx0)
    pb = _launch(RUST_BIN, ccx1)
    out_a, err_a = pa.communicate(timeout=timeout_s)
    out_b, err_b = pb.communicate(timeout=timeout_s)
    wall_ns = time.perf_counter_ns() - t0
    sa = out_a.strip()
    sb = out_b.strip()
    assert pa.returncode == 0 and pb.returncode == 0 and sa == sb and sa.startswith("OK "), (
        f"Dual-CCX verification failed for {slab_path}: "
        f"C99=({pa.returncode}, {sa!r}, {err_a!r}) Rust=({pb.returncode}, {sb!r}, {err_b!r})"
    )
    parts = sa.split()
    return {
        "r_n": parts[1],
        "units": int(parts[2]),
        "vm_steps": int(parts[3]),
        "nonce": nonce,
        "ccx_a": hex(ccx0),
        "ccx_b": hex(ccx1),
        "wall_ns": wall_ns,
        "parity_ok": True,
    }


def build_spec_p_ne_np_v2_slab() -> B.BuiltSlab:
    """Build pure-Nat/Bool unbounded single-tape TM `Spec_P_ne_NP_v2` slab (0 w64, 0 WordSlice, 0 SilVM)."""
    sb = B.SlabBuilder()
    N = B.nat()
    BL = B.bool_t()
    F0 = B.sort_f(0)
    F1 = B.sort_f(1)
    n0 = B.nat_lit(0)
    n1 = B.nat_lit(1)
    n2 = B.nat_lit(2)
    n3 = B.nat_lit(3)
    n4 = B.nat_lit(4)

    # -----------------------------------------------------------------------
    # 1. Spotless Pure-Nat/Bool Prelude (ZERO opcodes >= 0x30!)
    # -----------------------------------------------------------------------
    d_transport = sb.add_import_def(
        B.pi("A", F0, lambda a: B.pi("P", B.arrow(a, F0), lambda p: B.pi(
            "x", a, lambda x: B.pi("y", a, lambda y: B.arrow(
                B.idf(a, x, y), B.arrow(B.app(p, x), B.app(p, y))
            ))
        ))),
        B.lam("A", F0, lambda a: B.lam("P", B.arrow(a, F0), lambda p: B.lam(
            "x", a, lambda x: B.lam("y", a, lambda y: B.lam("eq", B.idf(a, x, y), lambda eq: B.j_f(
                a, x,
                B.lam("z", a, lambda z: _lam_const(B.idf(a, x, z), B.arrow(B.app(p, x), B.app(p, z)))),
                B.lam("px", B.app(p, x), lambda px: px),
                y, eq,
            )))
        ))),
    )
    d_sym = sb.add_import_def(
        B.pi("A", F0, lambda a: B.pi("x", a, lambda x: B.pi(
            "y", a, lambda y: B.arrow(B.idf(a, x, y), B.idf(a, y, x))
        ))),
        B.lam("A", F0, lambda a: B.lam("x", a, lambda x: B.lam(
            "y", a, lambda y: B.lam("eq", B.idf(a, x, y), lambda eq: B.idf_sym(a, x, y, eq))
        ))),
    )
    d_trans = sb.add_import_def(
        B.pi("A", F0, lambda a: B.pi("x", a, lambda x: B.pi("y", a, lambda y: B.pi(
            "z", a, lambda z: B.arrow(B.idf(a, x, y), B.arrow(B.idf(a, y, z), B.idf(a, x, z)))
        )))),
        B.lam("A", F0, lambda a: B.lam("x", a, lambda x: B.lam("y", a, lambda y: B.lam(
            "z", a, lambda z: B.lam("p", B.idf(a, x, y), lambda p: B.lam(
                "q", B.idf(a, y, z), lambda q: B.idf_trans(a, x, y, z, p, q)
            ))
        )))),
    )
    d_cong = sb.add_import_def(
        B.pi("A", F0, lambda a: B.pi("B", F0, lambda b: B.pi("f", B.arrow(a, b), lambda f: B.pi(
            "x", a, lambda x: B.pi("y", a, lambda y: B.arrow(
                B.idf(a, x, y), B.idf(b, B.app(f, x), B.app(f, y))
            ))
        )))),
        B.lam("A", F0, lambda a: B.lam("B", F0, lambda b: B.lam("f", B.arrow(a, b), lambda f: B.lam(
            "x", a, lambda x: B.lam("y", a, lambda y: B.lam(
                "p", B.idf(a, x, y), lambda p: B.idf_cong(a, b, f, x, y, p)
            ))
        )))),
    )

    def tr(a: Expr, p: Expr, x: Expr, y: Expr, eq: Expr, px: Expr) -> Expr:
        return B.app(B.const(d_transport), a, p, x, y, eq, px)

    def sym(a: Expr, x: Expr, y: Expr, eq: Expr) -> Expr:
        return B.app(B.const(d_sym), a, x, y, eq)

    def trans(a: Expr, x: Expr, y: Expr, z: Expr, p: Expr, q: Expr) -> Expr:
        return B.app(B.const(d_trans), a, x, y, z, p, q)

    def cong(a: Expr, b: Expr, f: Expr, x: Expr, y: Expr, p: Expr) -> Expr:
        return B.app(B.const(d_cong), a, b, f, x, y, p)

    d_true_ne_false = sb.add_import_def(
        _not_f(B.idf(BL, B.true_v(), B.false_v())),
        B.lam("h", B.idf(BL, B.true_v(), B.false_v()), lambda h: tr(
            BL, B.lam("b", BL, lambda b: _bool_if(F0, B.empty(), B.unit(), b)),
            B.true_v(), B.false_v(), h, B.tt()
        )),
    )
    d_false_ne_true = sb.add_import_def(
        _not_f(B.idf(BL, B.false_v(), B.true_v())),
        B.lam("h", B.idf(BL, B.false_v(), B.true_v()), lambda h: B.app(
            B.const(d_true_ne_false), sym(BL, B.false_v(), B.true_v(), h)
        )),
    )

    # Explicit Classical Hypotheses:
    #   1) Module-A type-level `LEM_Prop : Sort(F, 1)` (caps=0 only; inconsistent with Univalence)
    #   2) Univalence-safe `LEM_hProp : Sort(F, 1)` restricted to `IsProp P := forall x y : P, IdF P x y`
    d_lem_prop = sb.add_import_def(
        F1,
        B.pi("P", F0, lambda p: B.sigma("tag", BL, lambda tag: _bool_if(F0, p, _not_f(p), tag))),
    )
    LEM = B.const(d_lem_prop)

    d_is_prop = sb.add_import_def(
        B.arrow(F0, F0),
        B.lam("P", F0, lambda p: B.pi("x", p, lambda x: B.pi("y", p, lambda y: B.idf(p, x, y)))),
    )
    lem_hprop_body = B.pi("P", F0, lambda p: B.arrow(
        B.app(B.const(d_is_prop), p),
        B.sigma("tag", BL, lambda tag: _bool_if(F0, p, _not_f(p), tag)),
    ))
    d_lem_hprop = sb.add_import_def(F1, lem_hprop_body)
    LEM_HPROP = B.const(d_lem_hprop)

    # Pure Nat arithmetic (ZERO Word64!)
    d_nat_pred = sb.add_import_def(
        B.arrow(N, N),
        B.lam("n", N, lambda n: B.nat_rec(_lam_const(N, N), n0, B.lam("k", N, lambda k: _lam_const(N, k)), n)),
    )
    d_nat_is_zero = sb.add_import_def(
        B.arrow(N, BL),
        B.lam("n", N, lambda n: B.nat_rec(
            _lam_const(N, BL), B.true_v(), B.lam("_k", N, lambda _: _lam_const(BL, B.false_v())), n
        )),
    )
    d_nat_add = sb.add_import_def(
        B.arrow(N, B.arrow(N, N)),
        B.lam("a", N, lambda a: B.lam("b", N, lambda b: B.nat_rec(
            _lam_const(N, N), b, B.lam("_k", N, lambda _: B.lam("acc", N, lambda acc: B.succ(acc))), a
        ))),
    )
    d_nat_mul = sb.add_import_def(
        B.arrow(N, B.arrow(N, N)),
        B.lam("a", N, lambda a: B.lam("b", N, lambda b: B.nat_rec(
            _lam_const(N, N), n0,
            B.lam("_k", N, lambda _: B.lam("acc", N, lambda acc: B.app(B.const(d_nat_add), b, acc))), a
        ))),
    )
    d_nat_pow = sb.add_import_def(
        B.arrow(N, B.arrow(N, N)),
        B.lam("base", N, lambda base: B.lam("e", N, lambda e: B.nat_rec(
            _lam_const(N, N), n1,
            B.lam("_k", N, lambda _: B.lam("acc", N, lambda acc: B.app(B.const(d_nat_mul), acc, base))), e
        ))),
    )
    d_nat_pow2 = sb.add_import_def(
        B.arrow(N, N),
        B.lam("k", N, lambda k: B.nat_rec(
            _lam_const(N, N), n1,
            B.lam("_j", N, lambda _: B.lam("acc", N, lambda acc: B.app(B.const(d_nat_add), acc, acc))), k
        )),
    )
    d_nat_eq_b = sb.add_import_def(
        B.arrow(N, B.arrow(N, BL)),
        B.lam("a", N, lambda a: B.nat_rec(
            _lam_const(N, B.arrow(N, BL)),
            B.const(d_nat_is_zero),
            B.lam("_k", N, lambda _: B.lam("ih", B.arrow(N, BL), lambda ih: B.lam("b", N, lambda b: B.nat_rec(
                _lam_const(N, BL), B.false_v(), B.lam("b0", N, lambda b0: _lam_const(BL, B.app(ih, b0))), b
            )))),
            a,
        )),
    )
    d_nat_lt_b = sb.add_import_def(
        B.arrow(N, B.arrow(N, BL)),
        B.lam("a", N, lambda a: B.lam("b", N, lambda b: B.app(
            B.nat_rec(
                _lam_const(N, B.arrow(N, BL)),
                _lam_const(N, B.false_v()),
                B.lam("_k", N, lambda _: B.lam("ih", B.arrow(N, BL), lambda ih: B.lam("x", N, lambda x: B.nat_rec(
                    _lam_const(N, BL), B.true_v(), B.lam("x0", N, lambda x0: _lam_const(BL, B.app(ih, x0))), x
                )))),
                b,
            ),
            a,
        ))),
    )

    def nadd(x: Expr, y: Expr) -> Expr:
        return B.app(B.const(d_nat_add), x, y)

    def nmul(x: Expr, y: Expr) -> Expr:
        return B.app(B.const(d_nat_mul), x, y)

    def npow(x: Expr, e: Expr) -> Expr:
        return B.app(B.const(d_nat_pow), x, e)

    def npow2(k: Expr) -> Expr:
        return B.app(B.const(d_nat_pow2), k)

    def neq_b(x: Expr, y: Expr) -> Expr:
        return B.app(B.const(d_nat_eq_b), x, y)

    def nlt_b(x: Expr, y: Expr) -> Expr:
        return B.app(B.const(d_nat_lt_b), x, y)

    # Nat equality & arithmetic lemmas
    d_nat_zero_ne_succ = sb.add_import_def(
        B.pi("n", N, lambda n: _not_f(B.idf(N, n0, B.succ(n)))),
        B.lam("n", N, lambda n: B.lam("h", B.idf(N, n0, B.succ(n)), lambda h: B.app(
            B.const(d_true_ne_false), cong(N, BL, B.const(d_nat_is_zero), n0, B.succ(n), h)
        ))),
    )
    d_nat_succ_inj = sb.add_import_def(
        B.pi("a", N, lambda a: B.pi("b", N, lambda b: B.arrow(B.idf(N, B.succ(a), B.succ(b)), B.idf(N, a, b)))),
        B.lam("a", N, lambda a: B.lam("b", N, lambda b: B.lam(
            "h", B.idf(N, B.succ(a), B.succ(b)),
            lambda h: cong(N, N, B.const(d_nat_pred), B.succ(a), B.succ(b), h),
        ))),
    )
    d_nat_add_zero_r = sb.add_import_def(
        B.pi("a", N, lambda a: B.idf(N, nadd(a, n0), a)),
        B.lam("a", N, lambda a: B.nat_rec(
            B.lam("k", N, lambda k: B.idf(N, nadd(k, n0), k)),
            B.refl_f(N, n0),
            B.lam("k", N, lambda k: B.lam("ih", B.idf(N, nadd(k, n0), k), lambda ih: cong(
                N, N, B.lam("z", N, lambda z: B.succ(z)), nadd(k, n0), k, ih
            ))),
            a,
        )),
    )
    d_nat_add_succ_r = sb.add_import_def(
        B.pi("a", N, lambda a: B.pi("b", N, lambda b: B.idf(N, nadd(a, B.succ(b)), B.succ(nadd(a, b))))),
        B.lam("a", N, lambda a: B.lam("b", N, lambda b: B.nat_rec(
            B.lam("k", N, lambda k: B.idf(N, nadd(k, B.succ(b)), B.succ(nadd(k, b)))),
            B.refl_f(N, B.succ(b)),
            B.lam("k", N, lambda k: B.lam("ih", B.idf(N, nadd(k, B.succ(b)), B.succ(nadd(k, b))), lambda ih: cong(
                N, N, B.lam("z", N, lambda z: B.succ(z)), nadd(k, B.succ(b)), B.succ(nadd(k, b)), ih
            ))),
            a,
        ))),
    )
    d_lt_one_eq_zero = sb.add_import_def(
        B.pi("k", N, lambda k: B.arrow(B.idf(BL, nlt_b(k, n1), B.true_v()), B.idf(N, k, n0))),
        B.lam("k", N, lambda k: B.nat_rec(
            B.lam("j", N, lambda j: B.arrow(B.idf(BL, nlt_b(j, n1), B.true_v()), B.idf(N, j, n0))),
            B.lam("_h", B.idf(BL, B.true_v(), B.true_v()), lambda _: B.refl_f(N, n0)),
            B.lam("j", N, lambda j: _lam_const(
                B.arrow(B.idf(BL, nlt_b(j, n1), B.true_v()), B.idf(N, j, n0)),
                B.lam("h", B.idf(BL, B.false_v(), B.true_v()), lambda h: _exfalso(
                    B.idf(N, B.succ(j), n0), B.app(B.const(d_false_ne_true), h)
                )),
            )),
            k,
        )),
    )
    d_bool_xor_assoc = sb.add_import_def(
        B.pi("a", BL, lambda a: B.pi("b", BL, lambda b: B.pi(
            "c", BL, lambda c: B.idf(BL, _bool_xor(_bool_xor(a, b), c), _bool_xor(a, _bool_xor(b, c)))
        ))),
        B.lam("a", BL, lambda a: B.lam("b", BL, lambda b: B.lam("c", BL, lambda c: B.bool_rec(
            B.lam("x", BL, lambda x: B.idf(BL, _bool_xor(_bool_xor(x, b), c), _bool_xor(x, _bool_xor(b, c)))),
            B.refl_f(BL, _bool_xor(b, c)),
            B.bool_rec(
                B.lam("y", BL, lambda y: B.idf(BL, _bool_xor(_bool_not(y), c), _bool_not(_bool_xor(y, c)))),
                B.refl_f(BL, _bool_not(c)),
                B.bool_rec(
                    B.lam("z", BL, lambda z: B.idf(BL, z, _bool_not(_bool_not(z)))),
                    B.refl_f(BL, B.false_v()),
                    B.refl_f(BL, B.true_v()),
                    c,
                ),
                b,
            ),
            a,
        )))),
    )

    # -----------------------------------------------------------------------
    # 2. Unbounded Binary Strings, Concrete Finite-Table Single-Tape TM
    # -----------------------------------------------------------------------
    d_binstr = sb.add_import_def(F0, B.prod(N, B.arrow(N, BL)))
    BINSTR = B.const(d_binstr)

    d_lang = sb.add_import_def(F0, B.arrow(BINSTR, BL))
    LANG = B.const(d_lang)

    # Prefix-extensionality predicate (`PrefixExt : LANG -> Sort(F, 0)`):
    #   PrefixExt(L) := forall n b1 b2, (forall i < n, b1 i = b2 i) -> L (n, b1) = L (n, b2)
    # Ensures languages depend ONLY on tape bits `0 .. n-1`, matching the TM input tape convention.
    d_prefix_ext = sb.add_import_def(
        B.arrow(LANG, F0),
        B.lam("L", LANG, lambda L: B.pi("n", N, lambda n: B.pi(
            "b1", B.arrow(N, BL), lambda b1: B.pi("b2", B.arrow(N, BL), lambda b2: B.arrow(
                B.pi("i", N, lambda i: B.arrow(
                    B.idf(BL, nlt_b(i, n), B.true_v()),
                    B.idf(BL, B.app(b1, i), B.app(b2, i)),
                )),
                B.idf(
                    BL,
                    B.app(L, _pair_p(N, B.arrow(N, BL), n, b1)),
                    B.app(L, _pair_p(N, B.arrow(N, BL), n, b2)),
                ),
            ))
        ))),
    )

    def prefix_ext(L: Expr) -> Expr:
        return B.app(B.const(d_prefix_ext), L)

    # Fixed 3-symbol tape alphabet {0 = BLANK, 1 = BIT 0, 2 = BIT 1} & 3-way direction {0=STAY, 1=LEFT, 2=RIGHT}
    d_sym_of_bit = sb.add_import_def(B.arrow(BL, N), B.lam("b", BL, lambda b: _bool_if(N, n1, n2, b)))
    d_clamp_sym = sb.add_import_def(
        B.arrow(N, N),
        B.lam("s", N, lambda s: _nat_case(N, n0, lambda s1: _nat_case(N, n1, lambda _: n2, s1), s)),
    )
    d_clamp_dir = sb.add_import_def(
        B.arrow(N, N),
        B.lam("d", N, lambda d: _nat_case(N, n0, lambda d1: _nat_case(N, n1, lambda _: n2, d1), d)),
    )
    # Finite state clamping: Q = succ q_pred >= 1 states {0..q_pred}; clamp_state(qp, q) < succ qp unconditionally
    d_clamp_state = sb.add_import_def(
        B.arrow(N, B.arrow(N, N)),
        B.lam("qp", N, lambda qp: B.lam("q", N, lambda q: _bool_if(N, n0, q, nlt_b(q, B.succ(qp))))),
    )

    def clamp_sym(s: Expr) -> Expr:
        return B.app(B.const(d_clamp_sym), s)

    def clamp_dir(d: Expr) -> Expr:
        return B.app(B.const(d_clamp_dir), d)

    def clamp_state(qp: Expr, q: Expr) -> Expr:
        return B.app(B.const(d_clamp_state), qp, q)

    # Provable unconditional bounds on clamped state (< succ qp) and clamped symbol (< 3)
    d_clamp_state_lt = sb.add_import_def(
        B.pi("qp", N, lambda qp: B.pi("q", N, lambda q: B.idf(BL, nlt_b(clamp_state(qp, q), B.succ(qp)), B.true_v()))),
        B.lam("qp", N, lambda qp: B.lam("q", N, lambda q: B.app(
            B.bool_rec(
                B.lam("b", BL, lambda b: B.arrow(
                    B.idf(BL, nlt_b(q, B.succ(qp)), b),
                    B.idf(BL, nlt_b(_bool_if(N, n0, q, b), B.succ(qp)), B.true_v()),
                )),
                B.lam("_heq", B.idf(BL, nlt_b(q, B.succ(qp)), B.false_v()), lambda _: B.refl_f(BL, B.true_v())),
                B.lam("heq", B.idf(BL, nlt_b(q, B.succ(qp)), B.true_v()), lambda heq: heq),
                nlt_b(q, B.succ(qp)),
            ),
            B.refl_f(BL, nlt_b(q, B.succ(qp))),
        ))),
    )
    d_clamp_sym_lt3 = sb.add_import_def(
        B.pi("s", N, lambda s: B.idf(BL, nlt_b(clamp_sym(s), n3), B.true_v())),
        B.lam("s", N, lambda s: B.nat_rec(
            B.lam("x", N, lambda x: B.idf(BL, nlt_b(clamp_sym(x), n3), B.true_v())),
            B.refl_f(BL, B.true_v()),
            B.lam("x1", N, lambda x1: _lam_const(
                B.idf(BL, nlt_b(clamp_sym(x1), n3), B.true_v()),
                B.nat_rec(
                    B.lam("y", N, lambda y: B.idf(BL, nlt_b(_nat_case(N, n1, lambda _: n2, y), n3), B.true_v())),
                    B.refl_f(BL, B.true_v()),
                    B.lam("y1", N, lambda y1: _lam_const(
                        B.idf(BL, nlt_b(_nat_case(N, n1, lambda _: n2, y1), n3), B.true_v()),
                        B.refl_f(BL, B.true_v()),
                    )),
                    x1,
                ),
            )),
            s,
        )),
    )

    d_stack = sb.add_import_def(F0, B.arrow(N, N))
    STACK = B.const(d_stack)

    # 1-leaf Config := Bool -> Nat -> Nat:
    #   cfg false 0          = current state : Nat
    #   cfg false 1          = symbol under head (cell 0)
    #   cfg false (k + 2)    = right tape stack cell k (cell +(k+1))
    #   cfg true  k          = left tape stack cell k  (cell -(k+1))
    d_config = sb.add_import_def(F0, B.arrow(BL, B.arrow(N, N)))
    CONFIG = B.const(d_config)

    # Concrete First-Order Finite Transition Table (ZERO function types inside TM!):
    #   TransEntry := (q_in, (sym_in, (q_out, (sym_out, dir)))) : 5-tuple of Nat
    #   TransTable tlen := length-indexed concrete finite tuple of `tlen` TransEntry records
    #   TM := (q_pred, (q_acc, (q_rej, (tlen, table : TransTable tlen))))
    #         with finite state count Q = succ q_pred >= 1 and 3-symbol alphabet {0, 1, 2}.
    d_trans_entry = sb.add_import_def(
        F0,
        B.prod(N, B.prod(N, B.prod(N, B.prod(N, N)))),
    )
    TRANS_ENTRY = B.const(d_trans_entry)

    d_trans_table = sb.add_import_def(
        B.arrow(N, F0),
        B.lam("tlen", N, lambda tlen: B.nat_rec(
            _lam_const(N, F0),
            B.unit(),
            B.lam("_k", N, lambda _: B.lam("ih", F0, lambda ih: B.prod(TRANS_ENTRY, ih))),
            tlen,
        )),
    )

    def trans_table_t(tlen: Expr) -> Expr:
        return B.app(B.const(d_trans_table), tlen)

    d_tm = sb.add_import_def(
        F0,
        B.sigma("q_pred", N, lambda _qp: B.sigma("q_acc", N, lambda _qa: B.sigma(
            "q_rej", N, lambda _qr: B.sigma("tlen", N, lambda tlen: trans_table_t(tlen))
        ))),
    )
    TM = B.const(d_tm)

    def _mk_entry(qin: Expr, sin: Expr, qout: Expr, sout: Expr, d: Expr) -> Expr:
        return _pair_p(
            N, B.prod(N, B.prod(N, B.prod(N, N))), qin,
            _pair_p(
                N, B.prod(N, B.prod(N, N)), sin,
                _pair_p(N, B.prod(N, N), qout, _pair_p(N, N, sout, d)),
            ),
        )

    def _mk_table(entries: List[Expr]) -> Expr:
        acc: Expr = B.tt()
        k = 0
        for e in reversed(entries):
            acc = _pair_p(TRANS_ENTRY, trans_table_t(B.nat_lit(k)), e, acc)
            k += 1
        return acc

    def _mk_tm(q_pred: Expr, q_acc: Expr, q_rej: Expr, entries: List[Expr]) -> Expr:
        tlen = B.nat_lit(len(entries))
        tbl = _mk_table(entries)
        t3 = B.sigma("tlen", N, lambda tl: trans_table_t(tl))
        t2 = B.sigma("q_rej", N, lambda _: t3)
        t1 = B.sigma("q_acc", N, lambda _: t2)
        return B.pair(
            TM, q_pred,
            B.pair(t1, q_acc, B.pair(t2, q_rej, B.pair(t3, tlen, tbl))),
        )

    def tm_q_pred(m: Expr) -> Expr:
        return B.fst(m)

    def tm_num_states(m: Expr) -> Expr:
        return B.succ(B.fst(m))

    def tm_q_acc_raw(m: Expr) -> Expr:
        return B.fst(B.snd(m))

    def tm_q_rej_raw(m: Expr) -> Expr:
        return B.fst(B.snd(B.snd(m)))

    def tm_tlen(m: Expr) -> Expr:
        return B.fst(B.snd(B.snd(B.snd(m))))

    def tm_table(m: Expr) -> Expr:
        return B.snd(B.snd(B.snd(B.snd(m))))

    d_poly = sb.add_import_def(F0, B.prod(N, B.prod(N, N)))
    POLY = B.const(d_poly)

    d_eval_poly = sb.add_import_def(
        B.arrow(POLY, B.arrow(N, N)),
        B.lam("p", POLY, lambda p: B.lam("n", N, lambda n: nadd(
            nmul(B.fst(p), npow(n, B.fst(B.snd(p)))),
            B.snd(B.snd(p)),
        ))),
    )

    d_blank_stack = sb.add_import_def(STACK, _lam_const(N, n0))
    d_stack_push = sb.add_import_def(
        B.arrow(N, B.arrow(STACK, STACK)),
        B.lam("s", N, lambda s: B.lam("st", STACK, lambda st: B.lam("k", N, lambda k: _nat_case(
            N, s, lambda k0: B.app(st, k0), k
        )))),
    )
    d_mk_cfg = sb.add_import_def(
        B.arrow(N, B.arrow(STACK, B.arrow(N, B.arrow(STACK, CONFIG)))),
        B.lam("q", N, lambda q: B.lam("left", STACK, lambda left: B.lam("cur", N, lambda cur: B.lam(
            "right", STACK, lambda right: B.lam("side", BL, lambda side: B.lam("idx", N, lambda idx: _bool_if(
                N,
                _nat_case(N, q, lambda k: _nat_case(N, cur, lambda j: B.app(right, j), k), idx),
                B.app(left, idx),
                side,
            )))
        )))),
    )

    d_tm_is_halted = sb.add_import_def(
        B.arrow(TM, B.arrow(CONFIG, BL)),
        B.lam("m", TM, lambda m: B.lam("cfg", CONFIG, lambda cfg: _bool_or(
            neq_b(B.app(cfg, B.false_v(), n0), clamp_state(tm_q_pred(m), tm_q_acc_raw(m))),
            neq_b(B.app(cfg, B.false_v(), n0), clamp_state(tm_q_pred(m), tm_q_rej_raw(m))),
        ))),
    )
    d_tm_accepts = sb.add_import_def(
        B.arrow(TM, B.arrow(CONFIG, BL)),
        B.lam("m", TM, lambda m: B.lam("cfg", CONFIG, lambda cfg: neq_b(
            B.app(cfg, B.false_v(), n0), clamp_state(tm_q_pred(m), tm_q_acc_raw(m))
        ))),
    )
    d_tm_move_cfg = sb.add_import_def(
        B.arrow(N, B.arrow(N, B.arrow(N, B.arrow(CONFIG, CONFIG)))),
        B.lam("q1", N, lambda q1: B.lam("w", N, lambda w: B.lam("d", N, lambda d: B.lam(
            "cfg", CONFIG, lambda cfg: _nat_case(
                CONFIG,
                # d = 0 (STAY)
                B.app(
                    B.const(d_mk_cfg), q1,
                    B.lam("k", N, lambda k: B.app(cfg, B.true_v(), k)),
                    w,
                    B.lam("k", N, lambda k: B.app(cfg, B.false_v(), B.succ(B.succ(k)))),
                ),
                lambda d1: _nat_case(
                    CONFIG,
                    # d = 1 (LEFT)
                    B.app(
                        B.const(d_mk_cfg), q1,
                        B.lam("k", N, lambda k: B.app(cfg, B.true_v(), B.succ(k))),
                        B.app(cfg, B.true_v(), n0),
                        B.app(B.const(d_stack_push), w, B.lam("k", N, lambda k: B.app(cfg, B.false_v(), B.succ(B.succ(k))))),
                    ),
                    # d >= 2 (RIGHT)
                    lambda _: B.app(
                        B.const(d_mk_cfg), q1,
                        B.app(B.const(d_stack_push), w, B.lam("k", N, lambda k: B.app(cfg, B.true_v(), k))),
                        B.app(cfg, B.false_v(), n2),
                        B.lam("k", N, lambda k: B.app(cfg, B.false_v(), B.succ(B.succ(B.succ(k))))),
                    ),
                    d1,
                ),
                d,
            )
        )))),
    )

    # Structural recursion over the finite transition table `TransTable tlen`:
    # Scans entries in order; on match `(clamp_state qp e.qin == q_cur && clamp_sym e.sin == s_cur)`,
    # moves with `(clamp_state qp e.qout, clamp_sym e.sout, clamp_dir e.dir)`; otherwise halts in `clamp_state qp q_rej`.
    d_table_step = sb.add_import_def(
        B.pi("tlen", N, lambda tlen: B.arrow(
            trans_table_t(tlen),
            B.arrow(N, B.arrow(N, B.arrow(N, B.arrow(N, B.arrow(CONFIG, CONFIG))))),
        )),
        B.lam("tlen", N, lambda tlen: B.nat_rec(
            B.lam("k", N, lambda k: B.arrow(
                trans_table_t(k),
                B.arrow(N, B.arrow(N, B.arrow(N, B.arrow(N, B.arrow(CONFIG, CONFIG))))),
            )),
            B.lam("_tbl", B.unit(), lambda _: B.lam("qp", N, lambda qp: B.lam(
                "q_rej", N, lambda q_rej: B.lam("q_cur", N, lambda _q_cur: B.lam(
                    "s_cur", N, lambda s_cur: B.lam("cfg", CONFIG, lambda cfg: B.app(
                        B.const(d_tm_move_cfg),
                        clamp_state(qp, q_rej),
                        clamp_sym(s_cur),
                        n0,
                        cfg,
                    ))
                ))
            ))),
            B.lam("k", N, lambda k: B.lam(
                "ih",
                B.arrow(
                    trans_table_t(k),
                    B.arrow(N, B.arrow(N, B.arrow(N, B.arrow(N, B.arrow(CONFIG, CONFIG))))),
                ),
                lambda ih: B.lam("tbl", B.prod(TRANS_ENTRY, trans_table_t(k)), lambda tbl: B.lam(
                    "qp", N, lambda qp: B.lam("q_rej", N, lambda q_rej: B.lam(
                        "q_cur", N, lambda q_cur: B.lam("s_cur", N, lambda s_cur: B.lam(
                            "cfg", CONFIG, lambda cfg: _bool_if(
                                CONFIG,
                                B.app(ih, B.snd(tbl), qp, q_rej, q_cur, s_cur, cfg),
                                B.app(
                                    B.const(d_tm_move_cfg),
                                    clamp_state(qp, B.fst(B.snd(B.snd(B.fst(tbl))))),
                                    clamp_sym(B.fst(B.snd(B.snd(B.snd(B.fst(tbl)))))),
                                    clamp_dir(B.snd(B.snd(B.snd(B.snd(B.fst(tbl)))))),
                                    cfg,
                                ),
                                _bool_and(
                                    neq_b(clamp_state(qp, B.fst(B.fst(tbl))), q_cur),
                                    neq_b(clamp_sym(B.fst(B.snd(B.fst(tbl)))), s_cur),
                                ),
                            )
                        ))
                    ))
                )),
            )),
            tlen,
        )),
    )

    d_tm_step = sb.add_import_def(
        B.arrow(TM, B.arrow(CONFIG, CONFIG)),
        B.lam("m", TM, lambda m: B.lam("cfg", CONFIG, lambda cfg: _bool_if(
            CONFIG,
            B.app(
                B.const(d_table_step),
                tm_tlen(m),
                tm_table(m),
                tm_q_pred(m),
                tm_q_rej_raw(m),
                clamp_state(tm_q_pred(m), B.app(cfg, B.false_v(), n0)),
                clamp_sym(B.app(cfg, B.false_v(), n1)),
                cfg,
            ),
            cfg,
            B.app(B.const(d_tm_is_halted), m, cfg),
        ))),
    )
    d_tm_run = sb.add_import_def(
        B.arrow(TM, B.arrow(CONFIG, B.arrow(N, CONFIG))),
        B.lam("m", TM, lambda m: B.lam("cfg0", CONFIG, lambda cfg0: B.lam("steps", N, lambda steps: B.app(
            B.nat_rec(
                _lam_const(N, B.arrow(CONFIG, CONFIG)),
                B.lam("c", CONFIG, lambda c: c),
                B.lam("_k", N, lambda _: B.lam("ih", B.arrow(CONFIG, CONFIG), lambda ih: B.lam(
                    "c", CONFIG, lambda c: B.app(ih, B.app(B.const(d_tm_step), m, c))
                ))),
                steps,
            ),
            cfg0,
        )))),
    )

    # Initial tapes: unbounded binary string on cells 0..n-1; NP witness on left cells -1..-m
    d_input_cell_parts = sb.add_import_def(
        B.arrow(N, B.arrow(B.arrow(N, BL), B.arrow(N, N))),
        B.lam("n", N, lambda n: B.lam("bits", B.arrow(N, BL), lambda bits: B.lam("k", N, lambda k: _bool_if(
            N, n0, B.app(B.const(d_sym_of_bit), B.app(bits, k)), nlt_b(k, n)
        )))),
    )
    d_init_cfg = sb.add_import_def(
        B.arrow(BINSTR, CONFIG),
        B.lam("x", BINSTR, lambda x: B.app(
            B.const(d_mk_cfg), n0, B.const(d_blank_stack),
            B.app(B.const(d_input_cell_parts), B.fst(x), B.snd(x), n0),
            B.lam("k", N, lambda k: B.app(B.const(d_input_cell_parts), B.fst(x), B.snd(x), B.succ(k))),
        )),
    )
    d_init_cfg_np = sb.add_import_def(
        B.arrow(BINSTR, B.arrow(BINSTR, CONFIG)),
        B.lam("x", BINSTR, lambda x: B.lam("w", BINSTR, lambda w: B.app(
            B.const(d_mk_cfg), n0,
            B.lam("k", N, lambda k: B.app(B.const(d_input_cell_parts), B.fst(w), B.snd(w), k)),
            B.app(B.const(d_input_cell_parts), B.fst(x), B.snd(x), n0),
            B.lam("k", N, lambda k: B.app(B.const(d_input_cell_parts), B.fst(x), B.snd(x), B.succ(k))),
        ))),
    )

    def tm_halted(m: Expr, cfg: Expr) -> Expr:
        return B.app(B.const(d_tm_is_halted), m, cfg)

    def tm_acc(m: Expr, cfg: Expr) -> Expr:
        return B.app(B.const(d_tm_accepts), m, cfg)

    def tm_step(m: Expr, cfg: Expr) -> Expr:
        return B.app(B.const(d_tm_step), m, cfg)

    def tm_run(m: Expr, cfg: Expr, steps: Expr) -> Expr:
        return B.app(B.const(d_tm_run), m, cfg, steps)

    def init_cfg(x: Expr) -> Expr:
        return B.app(B.const(d_init_cfg), x)

    def init_cfg_np(x: Expr, w: Expr) -> Expr:
        return B.app(B.const(d_init_cfg_np), x, w)

    def eval_poly(p: Expr, n: Expr) -> Expr:
        return B.app(B.const(d_eval_poly), p, n)

    # -----------------------------------------------------------------------
    # 3. Complexity Classes `InP_unbounded`, `InNP_unbounded`, `Spec_P_ne_NP_v2_classical`
    # -----------------------------------------------------------------------
    d_tm_decides = sb.add_import_def(
        B.arrow(TM, B.arrow(LANG, B.arrow(POLY, F0))),
        B.lam("m", TM, lambda m: B.lam("L", LANG, lambda L: B.lam("p", POLY, lambda p: B.pi(
            "x", BINSTR, lambda x: B.prod(
                B.idf(BL, tm_halted(m, tm_run(m, init_cfg(x), eval_poly(p, B.fst(x)))), B.true_v()),
                B.idf(BL, tm_acc(m, tm_run(m, init_cfg(x), eval_poly(p, B.fst(x)))), B.app(L, x)),
            )
        )))),
    )

    d_tm_verifies = sb.add_import_def(
        B.arrow(TM, B.arrow(LANG, B.arrow(POLY, B.arrow(POLY, F0)))),
        B.lam("v", TM, lambda v: B.lam("L", LANG, lambda L: B.lam("pt", POLY, lambda pt: B.lam(
            "pw", POLY, lambda pw: B.prod(
                B.pi("x", BINSTR, lambda x: B.pi("w", BINSTR, lambda w: B.arrow(
                    B.idf(BL, nlt_b(B.fst(w), B.succ(eval_poly(pw, B.fst(x)))), B.true_v()),
                    B.idf(BL, tm_halted(v, tm_run(v, init_cfg_np(x, w), eval_poly(pt, B.fst(x)))), B.true_v()),
                ))),
                B.pi("x", BINSTR, lambda x: B.prod(
                    B.pi("w", BINSTR, lambda w: B.arrow(
                        B.idf(BL, nlt_b(B.fst(w), B.succ(eval_poly(pw, B.fst(x)))), B.true_v()),
                        B.arrow(
                            B.idf(BL, tm_acc(v, tm_run(v, init_cfg_np(x, w), eval_poly(pt, B.fst(x)))), B.true_v()),
                            B.idf(BL, B.app(L, x), B.true_v()),
                        ),
                    )),
                    B.arrow(
                        B.idf(BL, B.app(L, x), B.true_v()),
                        _not_f(_not_f(B.sigma("w", BINSTR, lambda w: B.prod(
                            B.idf(BL, nlt_b(B.fst(w), B.succ(eval_poly(pw, B.fst(x)))), B.true_v()),
                            B.idf(BL, tm_acc(v, tm_run(v, init_cfg_np(x, w), eval_poly(pt, B.fst(x)))), B.true_v()),
                        )))),
                    ),
                )),
            )
        )))),
    )

    d_in_p = sb.add_import_def(
        B.arrow(LANG, F0),
        B.lam("L", LANG, lambda L: B.prod(
            prefix_ext(L),
            _not_f(_not_f(
                B.sigma("m", TM, lambda m: B.sigma("p", POLY, lambda p: B.app(B.const(d_tm_decides), m, L, p)))
            )),
        )),
    )
    d_in_np = sb.add_import_def(
        B.arrow(LANG, F0),
        B.lam("L", LANG, lambda L: B.prod(
            prefix_ext(L),
            _not_f(_not_f(
                B.sigma("v", TM, lambda v: B.sigma("pt", POLY, lambda pt: B.sigma(
                    "pw", POLY, lambda pw: B.app(B.const(d_tm_verifies), v, L, pt, pw)
                )))
            )),
        )),
    )

    d_p_eq_np_v2 = sb.add_import_def(
        F0,
        B.pi("L", LANG, lambda L: B.arrow(
            prefix_ext(L),
            B.arrow(B.app(B.const(d_in_np), L), B.app(B.const(d_in_p), L)),
        )),
    )
    spec_p_ne_np_v2_body = B.arrow(LEM, _not_f(B.const(d_p_eq_np_v2)))
    d_spec_p_ne_np_v2 = sb.add_import_def(F1, spec_p_ne_np_v2_body)

    spec_p_ne_np_v2_hprop_body = B.arrow(LEM_HPROP, _not_f(B.const(d_p_eq_np_v2)))
    d_spec_p_ne_np_v2_hprop = sb.add_import_def(F1, spec_p_ne_np_v2_hprop_body)

    # -----------------------------------------------------------------------
    # 4. Unbounded PARITY Language & 4-State Single-Tape Deterministic TM
    # -----------------------------------------------------------------------
    d_parity_tail = sb.add_import_def(
        B.arrow(N, B.arrow(B.arrow(N, BL), BL)),
        B.lam("rem", N, lambda rem: B.nat_rec(
            _lam_const(N, B.arrow(B.arrow(N, BL), BL)),
            _lam_const(B.arrow(N, BL), B.false_v()),
            B.lam("_r", N, lambda _: B.lam("ih", B.arrow(B.arrow(N, BL), BL), lambda ih: B.lam(
                "f", B.arrow(N, BL), lambda f: _bool_xor(
                    B.app(f, n0),
                    B.app(ih, B.lam("k", N, lambda k: B.app(f, B.succ(k)))),
                )
            ))),
            rem,
        )),
    )
    d_parity_lang = sb.add_import_def(
        LANG,
        B.lam("x", BINSTR, lambda x: B.app(B.const(d_parity_tail), B.fst(x), B.snd(x))),
    )
    d_parity_tail_prefix_ext = sb.add_import_def(
        B.pi("n", N, lambda n: B.pi("b1", B.arrow(N, BL), lambda b1: B.pi(
            "b2", B.arrow(N, BL), lambda b2: B.arrow(
                B.pi("i", N, lambda i: B.arrow(
                    B.idf(BL, nlt_b(i, n), B.true_v()),
                    B.idf(BL, B.app(b1, i), B.app(b2, i)),
                )),
                B.idf(BL, B.app(B.const(d_parity_tail), n, b1), B.app(B.const(d_parity_tail), n, b2)),
            )
        ))),
        B.lam("n", N, lambda n: B.nat_rec(
            B.lam("k", N, lambda k: B.pi("b1", B.arrow(N, BL), lambda b1: B.pi(
                "b2", B.arrow(N, BL), lambda b2: B.arrow(
                    B.pi("i", N, lambda i: B.arrow(
                        B.idf(BL, nlt_b(i, k), B.true_v()),
                        B.idf(BL, B.app(b1, i), B.app(b2, i)),
                    )),
                    B.idf(BL, B.app(B.const(d_parity_tail), k, b1), B.app(B.const(d_parity_tail), k, b2)),
                )
            ))),
            B.lam("b1", B.arrow(N, BL), lambda _b1: B.lam("b2", B.arrow(N, BL), lambda _b2: _lam_const(
                B.pi("i", N, lambda i: B.arrow(
                    B.idf(BL, nlt_b(i, n0), B.true_v()),
                    B.idf(BL, B.app(_b1, i), B.app(_b2, i)),
                )),
                B.refl_f(BL, B.false_v()),
            ))),
            B.lam("r", N, lambda r: B.lam(
                "ih",
                B.pi("b1", B.arrow(N, BL), lambda b1: B.pi(
                    "b2", B.arrow(N, BL), lambda b2: B.arrow(
                        B.pi("i", N, lambda i: B.arrow(
                            B.idf(BL, nlt_b(i, r), B.true_v()),
                            B.idf(BL, B.app(b1, i), B.app(b2, i)),
                        )),
                        B.idf(BL, B.app(B.const(d_parity_tail), r, b1), B.app(B.const(d_parity_tail), r, b2)),
                    )
                )),
                lambda ih: B.lam("b1", B.arrow(N, BL), lambda b1: B.lam("b2", B.arrow(N, BL), lambda b2: B.lam(
                    "h",
                    B.pi("i", N, lambda i: B.arrow(
                        B.idf(BL, nlt_b(i, B.succ(r)), B.true_v()),
                        B.idf(BL, B.app(b1, i), B.app(b2, i)),
                    )),
                    lambda h: trans(
                        BL,
                        _bool_xor(B.app(b1, n0), B.app(B.const(d_parity_tail), r, B.lam("k", N, lambda k: B.app(b1, B.succ(k))))),
                        _bool_xor(B.app(b2, n0), B.app(B.const(d_parity_tail), r, B.lam("k", N, lambda k: B.app(b1, B.succ(k))))),
                        _bool_xor(B.app(b2, n0), B.app(B.const(d_parity_tail), r, B.lam("k", N, lambda k: B.app(b2, B.succ(k))))),
                        cong(
                            BL, BL,
                            B.lam("a", BL, lambda a: _bool_xor(a, B.app(B.const(d_parity_tail), r, B.lam("k", N, lambda k: B.app(b1, B.succ(k)))))),
                            B.app(b1, n0), B.app(b2, n0),
                            B.app(h, n0, B.refl_f(BL, B.true_v())),
                        ),
                        cong(
                            BL, BL,
                            B.lam("t", BL, lambda t: _bool_xor(B.app(b2, n0), t)),
                            B.app(B.const(d_parity_tail), r, B.lam("k", N, lambda k: B.app(b1, B.succ(k)))),
                            B.app(B.const(d_parity_tail), r, B.lam("k", N, lambda k: B.app(b2, B.succ(k)))),
                            B.app(
                                ih,
                                B.lam("k", N, lambda k: B.app(b1, B.succ(k))),
                                B.lam("k", N, lambda k: B.app(b2, B.succ(k))),
                                B.lam("j", N, lambda j: B.lam(
                                    "hj", B.idf(BL, nlt_b(j, r), B.true_v()),
                                    lambda hj: B.app(h, B.succ(j), hj),
                                )),
                            ),
                        ),
                    ),
                ))),
            )),
            n,
        )),
    )

    # M_parity: CONCRETE 6-entry finite transition table (Q = 4 states {0..3}, q_acc=2, q_rej=3)
    d_m_parity = sb.add_import_def(
        TM,
        _mk_tm(
            n3, n2, n3,
            [
                _mk_entry(n0, n0, n3, n0, n0),  # (q=0, Blank) -> (rej=3, Blank, STAY)
                _mk_entry(n0, n1, n0, n1, n2),  # (q=0, Bit0)  -> (q=0,   Bit0,  RIGHT)
                _mk_entry(n0, n2, n1, n2, n2),  # (q=0, Bit1)  -> (q=1,   Bit1,  RIGHT)
                _mk_entry(n1, n0, n2, n0, n0),  # (q=1, Blank) -> (acc=2, Blank, STAY)
                _mk_entry(n1, n1, n1, n1, n2),  # (q=1, Bit0)  -> (q=1,   Bit0,  RIGHT)
                _mk_entry(n1, n2, n0, n2, n2),  # (q=1, Bit1)  -> (q=0,   Bit1,  RIGHT)
            ],
        ),
    )

    d_poly_lin = sb.add_import_def(POLY, _pair_p(N, B.prod(N, N), n1, _pair_p(N, N, n1, n1)))
    d_eval_poly_lin = sb.add_import_def(
        B.pi("n", N, lambda n: B.idf(N, eval_poly(B.const(d_poly_lin), n), B.succ(n))),
        B.lam("n", N, lambda n: trans(
            N,
            nadd(nadd(nadd(n, n0), n0), n1),
            nadd(n, n1),
            B.succ(n),
            cong(
                N, N, B.lam("z", N, lambda z: nadd(z, n1)),
                nadd(nadd(n, n0), n0), n,
                trans(
                    N, nadd(nadd(n, n0), n0), nadd(n, n0), n,
                    B.app(B.const(d_nat_add_zero_r), nadd(n, n0)),
                    B.app(B.const(d_nat_add_zero_r), n),
                ),
            ),
            trans(
                N, nadd(n, n1), B.succ(nadd(n, n0)), B.succ(n),
                B.app(B.const(d_nat_add_succ_r), n, n0),
                cong(N, N, B.lam("z", N, lambda z: B.succ(z)), nadd(n, n0), n, B.app(B.const(d_nat_add_zero_r), n)),
            ),
        )),
    )

    d_tail_bits = sb.add_import_def(
        B.arrow(B.arrow(N, BL), B.arrow(N, BL)),
        B.lam("f", B.arrow(N, BL), lambda f: B.lam("k", N, lambda k: B.app(f, B.succ(k)))),
    )
    d_parity_cfg = sb.add_import_def(
        B.arrow(N, B.arrow(BL, B.arrow(B.arrow(N, BL), B.arrow(STACK, CONFIG)))),
        B.lam("rem", N, lambda rem: B.lam("acc", BL, lambda acc: B.lam(
            "f", B.arrow(N, BL), lambda f: B.lam("left", STACK, lambda left: B.app(
                B.const(d_mk_cfg),
                _bool_if(N, n0, n1, acc),
                left,
                B.app(B.const(d_input_cell_parts), rem, f, n0),
                B.lam("k", N, lambda k: B.app(B.const(d_input_cell_parts), rem, f, B.succ(k))),
            ))
        ))),
    )

    def _parity_cfg(rem: Expr, acc: Expr, f: Expr, left: Expr) -> Expr:
        return B.app(B.const(d_parity_cfg), rem, acc, f, left)

    d_parity_goal = sb.add_import_def(
        B.arrow(N, B.arrow(BL, B.arrow(B.arrow(N, BL), B.arrow(STACK, F0)))),
        B.lam("rem", N, lambda rem: B.lam("acc", BL, lambda acc: B.lam(
            "f", B.arrow(N, BL), lambda f: B.lam("left", STACK, lambda left: B.prod(
                B.idf(BL, tm_halted(B.const(d_m_parity), tm_run(B.const(d_m_parity), _parity_cfg(rem, acc, f, left), B.succ(rem))), B.true_v()),
                B.idf(BL, tm_acc(B.const(d_m_parity), tm_run(B.const(d_m_parity), _parity_cfg(rem, acc, f, left), B.succ(rem))), _bool_xor(acc, B.app(B.const(d_parity_tail), rem, f))),
            ))
        ))),
    )

    def _parity_goal(rem: Expr, acc: Expr, f: Expr, left: Expr) -> Expr:
        return B.app(B.const(d_parity_goal), rem, acc, f, left)

    d_tm_run_succ = sb.add_import_def(
        B.pi("m", TM, lambda m: B.pi("c", CONFIG, lambda c: B.pi("k", N, lambda k: B.idf(
            CONFIG, tm_run(m, c, B.succ(k)), tm_run(m, tm_step(m, c), k)
        )))),
        B.lam("m", TM, lambda m: B.lam("c", CONFIG, lambda c: B.lam("k", N, lambda k: B.refl_f(
            CONFIG, tm_run(m, tm_step(m, c), k)
        )))),
    )

    # One step of M_parity on (succ r, acc, f, left): 2x2 Bool.rec on acc and (f 0), ALL 4 branches reflF!
    d_parity_step_eq = sb.add_import_def(
        B.pi("r", N, lambda r: B.pi("acc", BL, lambda acc: B.pi(
            "f", B.arrow(N, BL), lambda f: B.pi("left", STACK, lambda left: B.idf(
                CONFIG,
                tm_step(B.const(d_m_parity), _parity_cfg(B.succ(r), acc, f, left)),
                _parity_cfg(
                    r,
                    _bool_xor(acc, B.app(f, n0)),
                    B.app(B.const(d_tail_bits), f),
                    B.app(B.const(d_stack_push), B.app(B.const(d_sym_of_bit), B.app(f, n0)), left),
                ),
            ))
        ))),
        B.lam("r", N, lambda r: B.lam("acc", BL, lambda acc: B.lam(
            "f", B.arrow(N, BL), lambda f: B.lam("left", STACK, lambda left: B.bool_rec(
                B.lam("a", BL, lambda a: B.idf(
                    CONFIG,
                    tm_step(B.const(d_m_parity), _parity_cfg(B.succ(r), a, f, left)),
                    _parity_cfg(
                        r,
                        _bool_xor(a, B.app(f, n0)),
                        B.app(B.const(d_tail_bits), f),
                        B.app(B.const(d_stack_push), B.app(B.const(d_sym_of_bit), B.app(f, n0)), left),
                    ),
                )),
                # acc = false: Bool.rec on (f 0)
                B.bool_rec(
                    B.lam("b0", BL, lambda b0: B.idf(
                        CONFIG,
                        tm_step(
                            B.const(d_m_parity),
                            B.app(
                                B.const(d_mk_cfg), n0, left, B.app(B.const(d_sym_of_bit), b0),
                                B.lam("k", N, lambda k: B.app(B.const(d_input_cell_parts), r, B.app(B.const(d_tail_bits), f), k)),
                            ),
                        ),
                        _parity_cfg(
                            r, b0, B.app(B.const(d_tail_bits), f),
                            B.app(B.const(d_stack_push), B.app(B.const(d_sym_of_bit), b0), left),
                        ),
                    )),
                    B.refl_f(CONFIG, _parity_cfg(r, B.false_v(), B.app(B.const(d_tail_bits), f), B.app(B.const(d_stack_push), n1, left))),
                    B.refl_f(CONFIG, _parity_cfg(r, B.true_v(), B.app(B.const(d_tail_bits), f), B.app(B.const(d_stack_push), n2, left))),
                    B.app(f, n0),
                ),
                # acc = true: Bool.rec on (f 0)
                B.bool_rec(
                    B.lam("b0", BL, lambda b0: B.idf(
                        CONFIG,
                        tm_step(
                            B.const(d_m_parity),
                            B.app(
                                B.const(d_mk_cfg), n1, left, B.app(B.const(d_sym_of_bit), b0),
                                B.lam("k", N, lambda k: B.app(B.const(d_input_cell_parts), r, B.app(B.const(d_tail_bits), f), k)),
                            ),
                        ),
                        _parity_cfg(
                            r, _bool_not(b0), B.app(B.const(d_tail_bits), f),
                            B.app(B.const(d_stack_push), B.app(B.const(d_sym_of_bit), b0), left),
                        ),
                    )),
                    B.refl_f(CONFIG, _parity_cfg(r, B.true_v(), B.app(B.const(d_tail_bits), f), B.app(B.const(d_stack_push), n1, left))),
                    B.refl_f(CONFIG, _parity_cfg(r, B.false_v(), B.app(B.const(d_tail_bits), f), B.app(B.const(d_stack_push), n2, left))),
                    B.app(f, n0),
                ),
                acc,
            ))
        ))),
    )

    d_parity_run_base = sb.add_import_def(
        B.pi("acc", BL, lambda acc: B.pi("f", B.arrow(N, BL), lambda f: B.pi(
            "left", STACK, lambda left: _parity_goal(n0, acc, f, left)
        ))),
        B.lam("acc", BL, lambda acc: B.lam("f", B.arrow(N, BL), lambda f: B.lam(
            "left", STACK, lambda left: B.bool_rec(
                B.lam("a", BL, lambda a: _parity_goal(n0, a, f, left)),
                _pair_p(
                    B.idf(BL, B.true_v(), B.true_v()),
                    B.idf(BL, B.false_v(), B.false_v()),
                    B.refl_f(BL, B.true_v()),
                    B.refl_f(BL, B.false_v()),
                ),
                _pair_p(
                    B.idf(BL, B.true_v(), B.true_v()),
                    B.idf(BL, B.true_v(), B.true_v()),
                    B.refl_f(BL, B.true_v()),
                    B.refl_f(BL, B.true_v()),
                ),
                acc,
            )
        ))),
    )

    d_parity_run_step_core = sb.add_import_def(
        B.pi("r", N, lambda r: B.pi("acc", BL, lambda acc: B.pi(
            "f", B.arrow(N, BL), lambda f: B.pi("left", STACK, lambda left: B.arrow(
                _parity_goal(
                    r, _bool_xor(acc, B.app(f, n0)), B.app(B.const(d_tail_bits), f),
                    B.app(B.const(d_stack_push), B.app(B.const(d_sym_of_bit), B.app(f, n0)), left),
                ),
                _parity_goal(B.succ(r), acc, f, left),
            ))
        ))),
        B.lam("r", N, lambda r: B.lam("acc", BL, lambda acc: B.lam(
            "f", B.arrow(N, BL), lambda f: B.lam("left", STACK, lambda left: B.lam(
                "ih_res",
                _parity_goal(
                    r, _bool_xor(acc, B.app(f, n0)), B.app(B.const(d_tail_bits), f),
                    B.app(B.const(d_stack_push), B.app(B.const(d_sym_of_bit), B.app(f, n0)), left),
                ),
                lambda ih_res: _pair_p(
                    B.idf(BL, tm_halted(B.const(d_m_parity), tm_run(B.const(d_m_parity), _parity_cfg(B.succ(r), acc, f, left), B.succ(B.succ(r)))), B.true_v()),
                    B.idf(BL, tm_acc(B.const(d_m_parity), tm_run(B.const(d_m_parity), _parity_cfg(B.succ(r), acc, f, left), B.succ(B.succ(r)))), _bool_xor(acc, B.app(B.const(d_parity_tail), B.succ(r), f))),
                    trans(
                        BL,
                        tm_halted(B.const(d_m_parity), tm_run(B.const(d_m_parity), _parity_cfg(B.succ(r), acc, f, left), B.succ(B.succ(r)))),
                        tm_halted(B.const(d_m_parity), tm_run(B.const(d_m_parity), _parity_cfg(r, _bool_xor(acc, B.app(f, n0)), B.app(B.const(d_tail_bits), f), B.app(B.const(d_stack_push), B.app(B.const(d_sym_of_bit), B.app(f, n0)), left)), B.succ(r))),
                        B.true_v(),
                        cong(
                            CONFIG, BL, B.lam("c", CONFIG, lambda c: tm_halted(B.const(d_m_parity), c)),
                            tm_run(B.const(d_m_parity), _parity_cfg(B.succ(r), acc, f, left), B.succ(B.succ(r))),
                            tm_run(B.const(d_m_parity), _parity_cfg(r, _bool_xor(acc, B.app(f, n0)), B.app(B.const(d_tail_bits), f), B.app(B.const(d_stack_push), B.app(B.const(d_sym_of_bit), B.app(f, n0)), left)), B.succ(r)),
                            trans(
                                CONFIG,
                                tm_run(B.const(d_m_parity), _parity_cfg(B.succ(r), acc, f, left), B.succ(B.succ(r))),
                                tm_run(B.const(d_m_parity), tm_step(B.const(d_m_parity), _parity_cfg(B.succ(r), acc, f, left)), B.succ(r)),
                                tm_run(B.const(d_m_parity), _parity_cfg(r, _bool_xor(acc, B.app(f, n0)), B.app(B.const(d_tail_bits), f), B.app(B.const(d_stack_push), B.app(B.const(d_sym_of_bit), B.app(f, n0)), left)), B.succ(r)),
                                B.app(B.const(d_tm_run_succ), B.const(d_m_parity), _parity_cfg(B.succ(r), acc, f, left), B.succ(r)),
                                cong(
                                    CONFIG, CONFIG, B.lam("c", CONFIG, lambda c: tm_run(B.const(d_m_parity), c, B.succ(r))),
                                    tm_step(B.const(d_m_parity), _parity_cfg(B.succ(r), acc, f, left)),
                                    _parity_cfg(r, _bool_xor(acc, B.app(f, n0)), B.app(B.const(d_tail_bits), f), B.app(B.const(d_stack_push), B.app(B.const(d_sym_of_bit), B.app(f, n0)), left)),
                                    B.app(B.const(d_parity_step_eq), r, acc, f, left),
                                ),
                            ),
                        ),
                        B.fst(ih_res),
                    ),
                    trans(
                        BL,
                        tm_acc(B.const(d_m_parity), tm_run(B.const(d_m_parity), _parity_cfg(B.succ(r), acc, f, left), B.succ(B.succ(r)))),
                        _bool_xor(_bool_xor(acc, B.app(f, n0)), B.app(B.const(d_parity_tail), r, B.app(B.const(d_tail_bits), f))),
                        _bool_xor(acc, B.app(B.const(d_parity_tail), B.succ(r), f)),
                        trans(
                            BL,
                            tm_acc(B.const(d_m_parity), tm_run(B.const(d_m_parity), _parity_cfg(B.succ(r), acc, f, left), B.succ(B.succ(r)))),
                            tm_acc(B.const(d_m_parity), tm_run(B.const(d_m_parity), _parity_cfg(r, _bool_xor(acc, B.app(f, n0)), B.app(B.const(d_tail_bits), f), B.app(B.const(d_stack_push), B.app(B.const(d_sym_of_bit), B.app(f, n0)), left)), B.succ(r))),
                            _bool_xor(_bool_xor(acc, B.app(f, n0)), B.app(B.const(d_parity_tail), r, B.app(B.const(d_tail_bits), f))),
                            cong(
                                CONFIG, BL, B.lam("c", CONFIG, lambda c: tm_acc(B.const(d_m_parity), c)),
                                tm_run(B.const(d_m_parity), _parity_cfg(B.succ(r), acc, f, left), B.succ(B.succ(r))),
                                tm_run(B.const(d_m_parity), _parity_cfg(r, _bool_xor(acc, B.app(f, n0)), B.app(B.const(d_tail_bits), f), B.app(B.const(d_stack_push), B.app(B.const(d_sym_of_bit), B.app(f, n0)), left)), B.succ(r)),
                                trans(
                                    CONFIG,
                                    tm_run(B.const(d_m_parity), _parity_cfg(B.succ(r), acc, f, left), B.succ(B.succ(r))),
                                    tm_run(B.const(d_m_parity), tm_step(B.const(d_m_parity), _parity_cfg(B.succ(r), acc, f, left)), B.succ(r)),
                                    tm_run(B.const(d_m_parity), _parity_cfg(r, _bool_xor(acc, B.app(f, n0)), B.app(B.const(d_tail_bits), f), B.app(B.const(d_stack_push), B.app(B.const(d_sym_of_bit), B.app(f, n0)), left)), B.succ(r)),
                                    B.app(B.const(d_tm_run_succ), B.const(d_m_parity), _parity_cfg(B.succ(r), acc, f, left), B.succ(r)),
                                    cong(
                                        CONFIG, CONFIG, B.lam("c", CONFIG, lambda c: tm_run(B.const(d_m_parity), c, B.succ(r))),
                                        tm_step(B.const(d_m_parity), _parity_cfg(B.succ(r), acc, f, left)),
                                        _parity_cfg(r, _bool_xor(acc, B.app(f, n0)), B.app(B.const(d_tail_bits), f), B.app(B.const(d_stack_push), B.app(B.const(d_sym_of_bit), B.app(f, n0)), left)),
                                        B.app(B.const(d_parity_step_eq), r, acc, f, left),
                                    ),
                                ),
                            ),
                            B.snd(ih_res),
                        ),
                        B.app(B.const(d_bool_xor_assoc), acc, B.app(f, n0), B.app(B.const(d_parity_tail), r, B.app(B.const(d_tail_bits), f))),
                    ),
                ),
            ))
        ))),
    )

    d_parity_run_ok = sb.add_import_def(
        B.pi("rem", N, lambda rem: B.pi("acc", BL, lambda acc: B.pi(
            "f", B.arrow(N, BL), lambda f: B.pi("left", STACK, lambda left: _parity_goal(rem, acc, f, left))
        ))),
        B.lam("rem", N, lambda rem: B.nat_rec(
            B.lam("r", N, lambda r: B.pi("acc", BL, lambda acc: B.pi(
                "f", B.arrow(N, BL), lambda f: B.pi("left", STACK, lambda left: _parity_goal(r, acc, f, left))
            ))),
            B.const(d_parity_run_base),
            B.lam("r", N, lambda r: B.lam(
                "ih",
                B.pi("acc", BL, lambda acc: B.pi(
                    "f", B.arrow(N, BL), lambda f: B.pi("left", STACK, lambda left: _parity_goal(r, acc, f, left))
                )),
                lambda ih: B.lam("acc", BL, lambda acc: B.lam("f", B.arrow(N, BL), lambda f: B.lam(
                    "left", STACK, lambda left: B.app(
                        B.const(d_parity_run_step_core), r, acc, f, left,
                        B.app(
                            ih,
                            _bool_xor(acc, B.app(f, n0)),
                            B.app(B.const(d_tail_bits), f),
                            B.app(B.const(d_stack_push), B.app(B.const(d_sym_of_bit), B.app(f, n0)), left),
                        ),
                    )
                ))),
            )),
            rem,
        )),
    )

    # -----------------------------------------------------------------------
    # 5. Supporting Lemmas for `P <= NP`, `2^64 + 1 != 1`, and Anti-Vacuity
    # -----------------------------------------------------------------------
    d_init_cfg_np_zero = sb.add_import_def(
        B.pi("x", BINSTR, lambda x: B.pi("w", BINSTR, lambda w: B.arrow(
            B.idf(N, B.fst(w), n0), B.idf(CONFIG, init_cfg_np(x, w), init_cfg(x))
        ))),
        B.lam("x", BINSTR, lambda x: B.lam("w", BINSTR, lambda w: B.lam(
            "hw", B.idf(N, B.fst(w), n0),
            lambda hw: cong(
                N, CONFIG,
                B.lam("m", N, lambda m: B.app(
                    B.const(d_mk_cfg), n0,
                    B.lam("k", N, lambda k: B.app(B.const(d_input_cell_parts), m, B.snd(w), k)),
                    B.app(B.const(d_input_cell_parts), B.fst(x), B.snd(x), n0),
                    B.lam("k", N, lambda k: B.app(B.const(d_input_cell_parts), B.fst(x), B.snd(x), B.succ(k))),
                )),
                B.fst(w), n0, hw,
            ),
        ))),
    )

    d_poly_zero = sb.add_import_def(POLY, _pair_p(N, B.prod(N, N), n0, _pair_p(N, N, n0, n0)))
    d_empty_str = sb.add_import_def(BINSTR, _pair_p(N, B.arrow(N, BL), n0, _lam_const(N, B.false_v())))

    d_tm_step_halted = sb.add_import_def(
        B.pi("m", TM, lambda m: B.pi("c", CONFIG, lambda c: B.arrow(
            B.idf(BL, tm_halted(m, c), B.true_v()), B.idf(CONFIG, tm_step(m, c), c)
        ))),
        B.lam("m", TM, lambda m: B.lam("c", CONFIG, lambda c: B.lam(
            "hh", B.idf(BL, tm_halted(m, c), B.true_v()),
            lambda hh: cong(
                BL, CONFIG,
                B.lam("b", BL, lambda b: _bool_if(
                    CONFIG,
                    B.app(
                        B.const(d_table_step),
                        tm_tlen(m),
                        tm_table(m),
                        tm_q_pred(m),
                        tm_q_rej_raw(m),
                        clamp_state(tm_q_pred(m), B.app(c, B.false_v(), n0)),
                        clamp_sym(B.app(c, B.false_v(), n1)),
                        c,
                    ),
                    c,
                    b,
                )),
                tm_halted(m, c), B.true_v(), hh,
            ),
        ))),
    )
    d_tm_run_halted_stable = sb.add_import_def(
        B.pi("m", TM, lambda m: B.pi("k", N, lambda k: B.pi("c", CONFIG, lambda c: B.arrow(
            B.idf(BL, tm_halted(m, c), B.true_v()), B.idf(CONFIG, tm_run(m, c, k), c)
        )))),
        B.lam("m", TM, lambda m: B.lam("k", N, lambda k: B.nat_rec(
            B.lam("j", N, lambda j: B.pi("c", CONFIG, lambda c: B.arrow(
                B.idf(BL, tm_halted(m, c), B.true_v()), B.idf(CONFIG, tm_run(m, c, j), c)
            ))),
            B.lam("c", CONFIG, lambda c: _lam_const(B.idf(BL, tm_halted(m, c), B.true_v()), B.refl_f(CONFIG, c))),
            B.lam("j", N, lambda j: B.lam(
                "ih",
                B.pi("c", CONFIG, lambda c: B.arrow(
                    B.idf(BL, tm_halted(m, c), B.true_v()), B.idf(CONFIG, tm_run(m, c, j), c)
                )),
                lambda ih: B.lam("c", CONFIG, lambda c: B.lam(
                    "hh", B.idf(BL, tm_halted(m, c), B.true_v()),
                    lambda hh: trans(
                        CONFIG,
                        tm_run(m, c, B.succ(j)),
                        tm_run(m, c, j),
                        c,
                        trans(
                            CONFIG,
                            tm_run(m, c, B.succ(j)),
                            tm_run(m, tm_step(m, c), j),
                            tm_run(m, c, j),
                            B.app(B.const(d_tm_run_succ), m, c, j),
                            cong(
                                CONFIG, CONFIG, B.lam("z", CONFIG, lambda z: tm_run(m, z, j)),
                                tm_step(m, c), c, B.app(B.const(d_tm_step_halted), m, c, hh),
                            ),
                        ),
                        B.app(ih, c, hh),
                    ),
                )),
            )),
            k,
        ))),
    )

    d_pow2_pos = sb.add_import_def(
        B.pi("k", N, lambda k: B.sigma("m", N, lambda m: B.idf(N, npow2(k), B.succ(m)))),
        B.lam("k", N, lambda k: B.nat_rec(
            B.lam("j", N, lambda j: B.sigma("m", N, lambda m: B.idf(N, npow2(j), B.succ(m)))),
            B.pair(B.sigma("m", N, lambda m: B.idf(N, n1, B.succ(m))), n0, B.refl_f(N, n1)),
            B.lam("j", N, lambda j: B.lam(
                "ih", B.sigma("m", N, lambda m: B.idf(N, npow2(j), B.succ(m))),
                lambda ih: B.pair(
                    B.sigma("m", N, lambda m: B.idf(N, nadd(npow2(j), npow2(j)), B.succ(m))),
                    nadd(B.fst(ih), npow2(j)),
                    cong(
                        N, N, B.lam("z", N, lambda z: nadd(z, npow2(j))),
                        npow2(j), B.succ(B.fst(ih)), B.snd(ih),
                    ),
                ),
            )),
            k,
        )),
    )
    d_pos_add_one_ne_one = sb.add_import_def(
        B.pi("x", N, lambda x: B.arrow(
            B.sigma("m", N, lambda m: B.idf(N, x, B.succ(m))),
            _not_f(B.idf(N, nadd(x, n1), n1)),
        )),
        B.lam("x", N, lambda x: B.lam(
            "hpos", B.sigma("m", N, lambda m: B.idf(N, x, B.succ(m))),
            lambda hpos: B.lam("heq", B.idf(N, nadd(x, n1), n1), lambda heq: B.app(
                B.const(d_nat_zero_ne_succ),
                nadd(B.fst(hpos), n0),
                sym(
                    N, B.succ(nadd(B.fst(hpos), n0)), n0,
                    B.app(
                        B.const(d_nat_succ_inj), B.succ(nadd(B.fst(hpos), n0)), n0,
                        trans(
                            N,
                            B.succ(B.succ(nadd(B.fst(hpos), n0))),
                            B.succ(nadd(B.fst(hpos), n1)),
                            n1,
                            cong(
                                N, N, B.lam("z", N, lambda z: B.succ(z)),
                                B.succ(nadd(B.fst(hpos), n0)), nadd(B.fst(hpos), n1),
                                sym(N, nadd(B.fst(hpos), n1), B.succ(nadd(B.fst(hpos), n0)),
                                    B.app(B.const(d_nat_add_succ_r), B.fst(hpos), n0)),
                            ),
                            trans(
                                N, nadd(B.succ(B.fst(hpos)), n1), nadd(x, n1), n1,
                                cong(
                                    N, N, B.lam("z", N, lambda z: nadd(z, n1)),
                                    B.succ(B.fst(hpos)), x, sym(N, x, B.succ(B.fst(hpos)), B.snd(hpos)),
                                ),
                                heq,
                            ),
                        ),
                    ),
                ),
            )),
        )),
    )

    # M_always_reject: CONCRETE 0-entry finite table (Q = 2 states {0,1}, q_acc=1, q_rej=0)
    d_m_always_rej = sb.add_import_def(TM, _mk_tm(n1, n1, n0, []))
    d_l_always_true = sb.add_import_def(LANG, _lam_const(BINSTR, B.true_v()))

    # -----------------------------------------------------------------------
    # 5b. Finite-State (< Q) & Fixed 3-Symbol Alphabet (< 3) Invariant Proofs
    # -----------------------------------------------------------------------
    d_tape_valid = sb.add_import_def(
        B.arrow(CONFIG, F0),
        B.lam("cfg", CONFIG, lambda cfg: B.prod(
            B.idf(BL, nlt_b(B.app(cfg, B.false_v(), n1), n3), B.true_v()),
            B.prod(
                B.pi("k", N, lambda k: B.idf(BL, nlt_b(B.app(cfg, B.false_v(), B.succ(B.succ(k))), n3), B.true_v())),
                B.pi("k", N, lambda k: B.idf(BL, nlt_b(B.app(cfg, B.true_v(), k), n3), B.true_v())),
            ),
        )),
    )
    d_cfg_valid_qp = sb.add_import_def(
        B.arrow(N, B.arrow(CONFIG, F0)),
        B.lam("qp", N, lambda qp: B.lam("cfg", CONFIG, lambda cfg: B.prod(
            B.idf(BL, nlt_b(B.app(cfg, B.false_v(), n0), B.succ(qp)), B.true_v()),
            B.app(B.const(d_tape_valid), cfg),
        ))),
    )
    d_cfg_valid = sb.add_import_def(
        B.arrow(TM, B.arrow(CONFIG, F0)),
        B.lam("m", TM, lambda m: B.lam("cfg", CONFIG, lambda cfg: B.app(
            B.const(d_cfg_valid_qp), tm_q_pred(m), cfg
        ))),
    )

    def tape_valid(cfg: Expr) -> Expr:
        return B.app(B.const(d_tape_valid), cfg)

    def cfg_valid_qp(qp: Expr, cfg: Expr) -> Expr:
        return B.app(B.const(d_cfg_valid_qp), qp, cfg)

    def cfg_valid(m: Expr, cfg: Expr) -> Expr:
        return B.app(B.const(d_cfg_valid), m, cfg)

    def _mk_tape_valid_proof(cfg: Expr, hcur: Expr, hright: Expr, hleft: Expr) -> Expr:
        return _pair_p(
            B.idf(BL, nlt_b(B.app(cfg, B.false_v(), n1), n3), B.true_v()),
            B.prod(
                B.pi("k", N, lambda k: B.idf(BL, nlt_b(B.app(cfg, B.false_v(), B.succ(B.succ(k))), n3), B.true_v())),
                B.pi("k", N, lambda k: B.idf(BL, nlt_b(B.app(cfg, B.true_v(), k), n3), B.true_v())),
            ),
            hcur,
            _pair_p(
                B.pi("k", N, lambda k: B.idf(BL, nlt_b(B.app(cfg, B.false_v(), B.succ(B.succ(k))), n3), B.true_v())),
                B.pi("k", N, lambda k: B.idf(BL, nlt_b(B.app(cfg, B.true_v(), k), n3), B.true_v())),
                hright,
                hleft,
            ),
        )

    def _stack_push_lt3(w: Expr, st: Expr, hw: Expr, hst: Expr) -> Expr:
        return B.lam("k", N, lambda k: B.nat_rec(
            B.lam("j", N, lambda j: B.idf(BL, nlt_b(B.app(B.const(d_stack_push), w, st, j), n3), B.true_v())),
            hw,
            B.lam("j0", N, lambda j0: _lam_const(
                B.idf(BL, nlt_b(B.app(B.const(d_stack_push), w, st, j0), n3), B.true_v()),
                B.app(hst, j0),
            )),
            k,
        ))

    d_tm_move_cfg_valid = sb.add_import_def(
        B.pi("qp", N, lambda qp: B.pi("q1", N, lambda q1: B.pi("w", N, lambda w: B.pi("d", N, lambda d: B.pi(
            "cfg", CONFIG, lambda cfg: B.arrow(
                B.idf(BL, nlt_b(q1, B.succ(qp)), B.true_v()),
                B.arrow(
                    B.idf(BL, nlt_b(w, n3), B.true_v()),
                    B.arrow(tape_valid(cfg), cfg_valid_qp(qp, B.app(B.const(d_tm_move_cfg), q1, w, d, cfg))),
                ),
            )
        ))))),
        B.lam("qp", N, lambda qp: B.lam("q1", N, lambda q1: B.lam("w", N, lambda w: B.lam("d", N, lambda d: B.lam(
            "cfg", CONFIG, lambda cfg: B.lam("hq1", B.idf(BL, nlt_b(q1, B.succ(qp)), B.true_v()), lambda hq1: B.lam(
                "hw", B.idf(BL, nlt_b(w, n3), B.true_v()), lambda hw: B.lam("htv", tape_valid(cfg), lambda htv: B.nat_rec(
                    B.lam("dir", N, lambda dir_: cfg_valid_qp(qp, B.app(B.const(d_tm_move_cfg), q1, w, dir_, cfg))),
                    # dir = 0 (STAY)
                    _pair_p(
                        B.idf(BL, nlt_b(q1, B.succ(qp)), B.true_v()),
                        tape_valid(B.app(B.const(d_tm_move_cfg), q1, w, n0, cfg)),
                        hq1,
                        _mk_tape_valid_proof(
                            B.app(B.const(d_tm_move_cfg), q1, w, n0, cfg),
                            hw,
                            B.fst(B.snd(htv)),
                            B.snd(B.snd(htv)),
                        ),
                    ),
                    B.lam("d1", N, lambda d1: _lam_const(
                        cfg_valid_qp(qp, B.app(B.const(d_tm_move_cfg), q1, w, d1, cfg)),
                        B.nat_rec(
                            B.lam("dir1", N, lambda dir1: cfg_valid_qp(qp, B.app(B.const(d_tm_move_cfg), q1, w, B.succ(dir1), cfg))),
                            # dir = 1 (LEFT)
                            _pair_p(
                                B.idf(BL, nlt_b(q1, B.succ(qp)), B.true_v()),
                                tape_valid(B.app(B.const(d_tm_move_cfg), q1, w, n1, cfg)),
                                hq1,
                                _mk_tape_valid_proof(
                                    B.app(B.const(d_tm_move_cfg), q1, w, n1, cfg),
                                    B.app(B.snd(B.snd(htv)), n0),
                                    _stack_push_lt3(
                                        w, B.lam("k", N, lambda k: B.app(cfg, B.false_v(), B.succ(B.succ(k)))),
                                        hw, B.fst(B.snd(htv)),
                                    ),
                                    B.lam("k", N, lambda k: B.app(B.snd(B.snd(htv)), B.succ(k))),
                                ),
                            ),
                            # dir >= 2 (RIGHT)
                            B.lam("d2", N, lambda d2: _lam_const(
                                cfg_valid_qp(qp, B.app(B.const(d_tm_move_cfg), q1, w, B.succ(d2), cfg)),
                                _pair_p(
                                    B.idf(BL, nlt_b(q1, B.succ(qp)), B.true_v()),
                                    tape_valid(B.app(B.const(d_tm_move_cfg), q1, w, B.succ(B.succ(d2)), cfg)),
                                    hq1,
                                    _mk_tape_valid_proof(
                                        B.app(B.const(d_tm_move_cfg), q1, w, B.succ(B.succ(d2)), cfg),
                                        B.app(B.fst(B.snd(htv)), n0),
                                        B.lam("k", N, lambda k: B.app(B.fst(B.snd(htv)), B.succ(k))),
                                        _stack_push_lt3(
                                            w, B.lam("k", N, lambda k: B.app(cfg, B.true_v(), k)),
                                            hw, B.snd(B.snd(htv)),
                                        ),
                                    ),
                                ),
                            )),
                            d1,
                        ),
                    )),
                    d,
                ))
            ))
        ))))),
    )

    d_table_step_valid = sb.add_import_def(
        B.pi("tlen", N, lambda tlen: B.pi("tbl", trans_table_t(tlen), lambda tbl: B.pi(
            "qp", N, lambda qp: B.pi("q_rej", N, lambda q_rej: B.pi(
                "q_cur", N, lambda q_cur: B.pi("s_cur", N, lambda s_cur: B.pi(
                    "cfg", CONFIG, lambda cfg: B.arrow(
                        tape_valid(cfg),
                        cfg_valid_qp(qp, B.app(B.const(d_table_step), tlen, tbl, qp, q_rej, q_cur, s_cur, cfg)),
                    )
                ))
            ))
        ))),
        B.lam("tlen", N, lambda tlen: B.nat_rec(
            B.lam("tl", N, lambda tl: B.pi("tbl", trans_table_t(tl), lambda tbl: B.pi(
                "qp", N, lambda qp: B.pi("q_rej", N, lambda q_rej: B.pi(
                    "q_cur", N, lambda q_cur: B.pi("s_cur", N, lambda s_cur: B.pi(
                        "cfg", CONFIG, lambda cfg: B.arrow(
                            tape_valid(cfg),
                            cfg_valid_qp(qp, B.app(B.const(d_table_step), tl, tbl, qp, q_rej, q_cur, s_cur, cfg)),
                        )
                    ))
                ))
            ))),
            B.lam("_tbl", B.unit(), lambda _: B.lam("qp", N, lambda qp: B.lam(
                "q_rej", N, lambda q_rej: B.lam("q_cur", N, lambda _q_cur: B.lam(
                    "s_cur", N, lambda s_cur: B.lam("cfg", CONFIG, lambda cfg: B.lam(
                        "htv", tape_valid(cfg), lambda htv: B.app(
                            B.const(d_tm_move_cfg_valid),
                            qp, clamp_state(qp, q_rej), clamp_sym(s_cur), n0, cfg,
                            B.app(B.const(d_clamp_state_lt), qp, q_rej),
                            B.app(B.const(d_clamp_sym_lt3), s_cur),
                            htv,
                        )
                    ))
                ))
            ))),
            B.lam("k", N, lambda k: B.lam(
                "ih",
                B.pi("tbl", trans_table_t(k), lambda tbl: B.pi(
                    "qp", N, lambda qp: B.pi("q_rej", N, lambda q_rej: B.pi(
                        "q_cur", N, lambda q_cur: B.pi("s_cur", N, lambda s_cur: B.pi(
                            "cfg", CONFIG, lambda cfg: B.arrow(
                                tape_valid(cfg),
                                cfg_valid_qp(qp, B.app(B.const(d_table_step), k, tbl, qp, q_rej, q_cur, s_cur, cfg)),
                            )
                        ))
                    ))
                )),
                lambda ih: B.lam("tbl", B.prod(TRANS_ENTRY, trans_table_t(k)), lambda tbl: B.lam(
                    "qp", N, lambda qp: B.lam("q_rej", N, lambda q_rej: B.lam(
                        "q_cur", N, lambda q_cur: B.lam("s_cur", N, lambda s_cur: B.lam(
                            "cfg", CONFIG, lambda cfg: B.lam("htv", tape_valid(cfg), lambda htv: B.bool_rec(
                                B.lam("matched", BL, lambda matched: cfg_valid_qp(
                                    qp,
                                    _bool_if(
                                        CONFIG,
                                        B.app(B.const(d_table_step), k, B.snd(tbl), qp, q_rej, q_cur, s_cur, cfg),
                                        B.app(
                                            B.const(d_tm_move_cfg),
                                            clamp_state(qp, B.fst(B.snd(B.snd(B.fst(tbl))))),
                                            clamp_sym(B.fst(B.snd(B.snd(B.snd(B.fst(tbl)))))),
                                            clamp_dir(B.snd(B.snd(B.snd(B.snd(B.fst(tbl)))))),
                                            cfg,
                                        ),
                                        matched,
                                    ),
                                )),
                                B.app(ih, B.snd(tbl), qp, q_rej, q_cur, s_cur, cfg, htv),
                                B.app(
                                    B.const(d_tm_move_cfg_valid),
                                    qp,
                                    clamp_state(qp, B.fst(B.snd(B.snd(B.fst(tbl))))),
                                    clamp_sym(B.fst(B.snd(B.snd(B.snd(B.fst(tbl)))))),
                                    clamp_dir(B.snd(B.snd(B.snd(B.snd(B.fst(tbl)))))),
                                    cfg,
                                    B.app(B.const(d_clamp_state_lt), qp, B.fst(B.snd(B.snd(B.fst(tbl))))),
                                    B.app(B.const(d_clamp_sym_lt3), B.fst(B.snd(B.snd(B.snd(B.fst(tbl)))))),
                                    htv,
                                ),
                                _bool_and(
                                    neq_b(clamp_state(qp, B.fst(B.fst(tbl))), q_cur),
                                    neq_b(clamp_sym(B.fst(B.snd(B.fst(tbl)))), s_cur),
                                ),
                            ))
                        ))
                    ))
                )),
            )),
            tlen,
        )),
    )

    d_tm_step_valid = sb.add_import_def(
        B.pi("m", TM, lambda m: B.pi("cfg", CONFIG, lambda cfg: B.arrow(
            cfg_valid(m, cfg), cfg_valid(m, tm_step(m, cfg))
        ))),
        B.lam("m", TM, lambda m: B.lam("cfg", CONFIG, lambda cfg: B.lam("hv", cfg_valid(m, cfg), lambda hv: B.bool_rec(
            B.lam("h", BL, lambda h: cfg_valid(
                m,
                _bool_if(
                    CONFIG,
                    B.app(
                        B.const(d_table_step),
                        tm_tlen(m),
                        tm_table(m),
                        tm_q_pred(m),
                        tm_q_rej_raw(m),
                        clamp_state(tm_q_pred(m), B.app(cfg, B.false_v(), n0)),
                        clamp_sym(B.app(cfg, B.false_v(), n1)),
                        cfg,
                    ),
                    cfg,
                    h,
                ),
            )),
            B.app(
                B.const(d_table_step_valid),
                tm_tlen(m),
                tm_table(m),
                tm_q_pred(m),
                tm_q_rej_raw(m),
                clamp_state(tm_q_pred(m), B.app(cfg, B.false_v(), n0)),
                clamp_sym(B.app(cfg, B.false_v(), n1)),
                cfg,
                B.snd(hv),
            ),
            hv,
            tm_halted(m, cfg),
        )))),
    )

    d_input_cell_lt3 = sb.add_import_def(
        B.pi("n", N, lambda n: B.pi("bits", B.arrow(N, BL), lambda bits: B.pi(
            "k", N, lambda k: B.idf(BL, nlt_b(B.app(B.const(d_input_cell_parts), n, bits, k), n3), B.true_v())
        ))),
        B.lam("n", N, lambda n: B.lam("bits", B.arrow(N, BL), lambda bits: B.lam("k", N, lambda k: B.bool_rec(
            B.lam("in_b", BL, lambda in_b: B.idf(
                BL, nlt_b(_bool_if(N, n0, B.app(B.const(d_sym_of_bit), B.app(bits, k)), in_b), n3), B.true_v()
            )),
            B.refl_f(BL, B.true_v()),
            B.bool_rec(
                B.lam("bit", BL, lambda bit: B.idf(BL, nlt_b(_bool_if(N, n1, n2, bit), n3), B.true_v())),
                B.refl_f(BL, B.true_v()),
                B.refl_f(BL, B.true_v()),
                B.app(bits, k),
            ),
            nlt_b(k, n),
        )))),
    )

    d_init_cfg_valid = sb.add_import_def(
        B.pi("m", TM, lambda m: B.pi("x", BINSTR, lambda x: cfg_valid(m, init_cfg(x)))),
        B.lam("m", TM, lambda m: B.lam("x", BINSTR, lambda x: _pair_p(
            B.idf(BL, nlt_b(n0, tm_num_states(m)), B.true_v()),
            tape_valid(init_cfg(x)),
            B.refl_f(BL, B.true_v()),
            _mk_tape_valid_proof(
                init_cfg(x),
                B.app(B.const(d_input_cell_lt3), B.fst(x), B.snd(x), n0),
                B.lam("k", N, lambda k: B.app(B.const(d_input_cell_lt3), B.fst(x), B.snd(x), B.succ(k))),
                B.lam("_k", N, lambda _: B.refl_f(BL, B.true_v())),
            ),
        ))),
    )

    d_tm_run_valid_gen = sb.add_import_def(
        B.pi("m", TM, lambda m: B.pi("steps", N, lambda steps: B.pi("cfg", CONFIG, lambda cfg: B.arrow(
            cfg_valid(m, cfg), cfg_valid(m, tm_run(m, cfg, steps))
        )))),
        B.lam("m", TM, lambda m: B.lam("steps", N, lambda steps: B.nat_rec(
            B.lam("k", N, lambda k: B.pi("cfg", CONFIG, lambda cfg: B.arrow(
                cfg_valid(m, cfg), cfg_valid(m, tm_run(m, cfg, k))
            ))),
            B.lam("cfg", CONFIG, lambda cfg: B.lam("hv", cfg_valid(m, cfg), lambda hv: hv)),
            B.lam("k", N, lambda k: B.lam(
                "ih",
                B.pi("cfg", CONFIG, lambda cfg: B.arrow(cfg_valid(m, cfg), cfg_valid(m, tm_run(m, cfg, k)))),
                lambda ih: B.lam("cfg", CONFIG, lambda cfg: B.lam("hv", cfg_valid(m, cfg), lambda hv: B.app(
                    ih, tm_step(m, cfg), B.app(B.const(d_tm_step_valid), m, cfg, hv)
                ))),
            )),
            steps,
        ))),
    )

    d_l_read_past_n = sb.add_import_def(
        LANG,
        B.lam("x", BINSTR, lambda x: B.app(B.snd(x), B.fst(x))),
    )

    # -----------------------------------------------------------------------
    # 6. Exported Items (3 `KIND_DEF`s + 12 `KIND_CLAIM`s = 15 items)
    # -----------------------------------------------------------------------
    # Item 0 [KIND_DEF]: Module-A `LEM_Prop` classical Spec_P_ne_NP_v2
    sb.add_def(F1, spec_p_ne_np_v2_body, name="def_Spec_P_ne_NP_v2_classical")
    # Item 1 [KIND_DEF]: Univalence-safe `LEM_hProp` (`IsProp P -> Or P (P -> Empty)`)
    sb.add_def(F1, lem_hprop_body, name="def_LEM_hProp")
    # Item 2 [KIND_DEF]: Univalence-safe `LEM_hProp` Spec_P_ne_NP_v2
    sb.add_def(F1, spec_p_ne_np_v2_hprop_body, name="def_Spec_P_ne_NP_v2_hprop")

    # Item 3 [KIND_CLAIM]: `thm_parity_in_P_unbounded` (includes `PrefixExt PARITY_lang`)
    parity_witness_ty = B.sigma("m", TM, lambda m: B.sigma(
        "p", POLY, lambda p: B.app(B.const(d_tm_decides), m, B.const(d_parity_lang), p)
    ))
    parity_decides_pf = B.lam("x", BINSTR, lambda x: tr(
        N,
        B.lam("st", N, lambda st: B.prod(
            B.idf(BL, tm_halted(B.const(d_m_parity), tm_run(B.const(d_m_parity), init_cfg(x), st)), B.true_v()),
            B.idf(BL, tm_acc(B.const(d_m_parity), tm_run(B.const(d_m_parity), init_cfg(x), st)), B.app(B.const(d_parity_lang), x)),
        )),
        B.succ(B.fst(x)),
        eval_poly(B.const(d_poly_lin), B.fst(x)),
        sym(N, eval_poly(B.const(d_poly_lin), B.fst(x)), B.succ(B.fst(x)), B.app(B.const(d_eval_poly_lin), B.fst(x))),
        B.app(B.const(d_parity_run_ok), B.fst(x), B.false_v(), B.snd(x), B.const(d_blank_stack)),
    ))
    parity_wit = B.pair(
        parity_witness_ty,
        B.const(d_m_parity),
        B.pair(
            B.sigma("p", POLY, lambda p: B.app(B.const(d_tm_decides), B.const(d_m_parity), B.const(d_parity_lang), p)),
            B.const(d_poly_lin),
            parity_decides_pf,
        ),
    )
    sb.add_thm(
        B.app(B.const(d_in_p), B.const(d_parity_lang)),
        _pair_p(
            prefix_ext(B.const(d_parity_lang)),
            _not_f(_not_f(parity_witness_ty)),
            B.const(d_parity_tail_prefix_ext),
            B.lam("hn", _not_f(parity_witness_ty), lambda hn: B.app(hn, parity_wit)),
        ),
        name="thm_parity_in_P_unbounded",
    )

    # Item 2 [KIND_CLAIM]: `thm_P_subset_NP_unbounded`
    def _lift_p_to_np(L: Expr, m: Expr, p: Expr, h_dec: Expr) -> Expr:
        pw = B.const(d_poly_zero)
        part_halt = B.lam("x", BINSTR, lambda x: B.lam("w", BINSTR, lambda w: B.lam(
            "hw_lt", B.idf(BL, nlt_b(B.fst(w), n1), B.true_v()),
            lambda hw_lt: tr(
                CONFIG,
                B.lam("c", CONFIG, lambda c: B.idf(BL, tm_halted(m, tm_run(m, c, eval_poly(p, B.fst(x)))), B.true_v())),
                init_cfg(x), init_cfg_np(x, w),
                sym(
                    CONFIG, init_cfg_np(x, w), init_cfg(x),
                    B.app(B.const(d_init_cfg_np_zero), x, w, B.app(B.const(d_lt_one_eq_zero), B.fst(w), hw_lt)),
                ),
                B.fst(B.app(h_dec, x)),
            ),
        )))
        part_sound_comp = B.lam("x", BINSTR, lambda x: _pair_p(
            B.pi("w", BINSTR, lambda w: B.arrow(
                B.idf(BL, nlt_b(B.fst(w), n1), B.true_v()),
                B.arrow(
                    B.idf(BL, tm_acc(m, tm_run(m, init_cfg_np(x, w), eval_poly(p, B.fst(x)))), B.true_v()),
                    B.idf(BL, B.app(L, x), B.true_v()),
                ),
            )),
            B.arrow(
                B.idf(BL, B.app(L, x), B.true_v()),
                _not_f(_not_f(B.sigma("w", BINSTR, lambda w: B.prod(
                    B.idf(BL, nlt_b(B.fst(w), n1), B.true_v()),
                    B.idf(BL, tm_acc(m, tm_run(m, init_cfg_np(x, w), eval_poly(p, B.fst(x)))), B.true_v()),
                )))),
            ),
            B.lam("w", BINSTR, lambda w: B.lam(
                "hw_lt", B.idf(BL, nlt_b(B.fst(w), n1), B.true_v()),
                lambda hw_lt: B.lam(
                    "hacc", B.idf(BL, tm_acc(m, tm_run(m, init_cfg_np(x, w), eval_poly(p, B.fst(x)))), B.true_v()),
                    lambda hacc: trans(
                        BL,
                        B.app(L, x),
                        tm_acc(m, tm_run(m, init_cfg(x), eval_poly(p, B.fst(x)))),
                        B.true_v(),
                        sym(BL, tm_acc(m, tm_run(m, init_cfg(x), eval_poly(p, B.fst(x)))), B.app(L, x), B.snd(B.app(h_dec, x))),
                        tr(
                            CONFIG,
                            B.lam("c", CONFIG, lambda c: B.idf(BL, tm_acc(m, tm_run(m, c, eval_poly(p, B.fst(x)))), B.true_v())),
                            init_cfg_np(x, w), init_cfg(x),
                            B.app(B.const(d_init_cfg_np_zero), x, w, B.app(B.const(d_lt_one_eq_zero), B.fst(w), hw_lt)),
                            hacc,
                        ),
                    ),
                ),
            )),
            B.lam("hlx", B.idf(BL, B.app(L, x), B.true_v()), lambda hlx: B.lam(
                "hnw",
                _not_f(B.sigma("w", BINSTR, lambda w: B.prod(
                    B.idf(BL, nlt_b(B.fst(w), n1), B.true_v()),
                    B.idf(BL, tm_acc(m, tm_run(m, init_cfg_np(x, w), eval_poly(p, B.fst(x)))), B.true_v()),
                ))),
                lambda hnw: B.app(
                    hnw,
                    B.pair(
                        B.sigma("w", BINSTR, lambda w: B.prod(
                            B.idf(BL, nlt_b(B.fst(w), n1), B.true_v()),
                            B.idf(BL, tm_acc(m, tm_run(m, init_cfg_np(x, w), eval_poly(p, B.fst(x)))), B.true_v()),
                        )),
                        B.const(d_empty_str),
                        _pair_p(
                            B.idf(BL, B.true_v(), B.true_v()),
                            B.idf(BL, tm_acc(m, tm_run(m, init_cfg(x), eval_poly(p, B.fst(x)))), B.true_v()),
                            B.refl_f(BL, B.true_v()),
                            trans(
                                BL,
                                tm_acc(m, tm_run(m, init_cfg(x), eval_poly(p, B.fst(x)))),
                                B.app(L, x), B.true_v(),
                                B.snd(B.app(h_dec, x)), hlx,
                            ),
                        ),
                    ),
                ),
            )),
        ))
        verif_pf = _pair_p(
            B.pi("x", BINSTR, lambda x: B.pi("w", BINSTR, lambda w: B.arrow(
                B.idf(BL, nlt_b(B.fst(w), n1), B.true_v()),
                B.idf(BL, tm_halted(m, tm_run(m, init_cfg_np(x, w), eval_poly(p, B.fst(x)))), B.true_v()),
            ))),
            B.pi("x", BINSTR, lambda x: B.prod(
                B.pi("w", BINSTR, lambda w: B.arrow(
                    B.idf(BL, nlt_b(B.fst(w), n1), B.true_v()),
                    B.arrow(
                        B.idf(BL, tm_acc(m, tm_run(m, init_cfg_np(x, w), eval_poly(p, B.fst(x)))), B.true_v()),
                        B.idf(BL, B.app(L, x), B.true_v()),
                    ),
                )),
                B.arrow(
                    B.idf(BL, B.app(L, x), B.true_v()),
                    _not_f(_not_f(B.sigma("w", BINSTR, lambda w: B.prod(
                        B.idf(BL, nlt_b(B.fst(w), n1), B.true_v()),
                        B.idf(BL, tm_acc(m, tm_run(m, init_cfg_np(x, w), eval_poly(p, B.fst(x)))), B.true_v()),
                    )))),
                ),
            )),
            part_halt,
            part_sound_comp,
        )
        np_wit_ty = B.sigma("v", TM, lambda v: B.sigma("pt", POLY, lambda pt: B.sigma(
            "pw", POLY, lambda pw_: B.app(B.const(d_tm_verifies), v, L, pt, pw_)
        )))
        return B.pair(
            np_wit_ty,
            m,
            B.pair(
                B.sigma("pt", POLY, lambda pt: B.sigma("pw", POLY, lambda pw_: B.app(B.const(d_tm_verifies), m, L, pt, pw_))),
                p,
                B.pair(
                    B.sigma("pw", POLY, lambda pw_: B.app(B.const(d_tm_verifies), m, L, p, pw_)),
                    pw,
                    verif_pf,
                ),
            ),
        )

    sb.add_thm(
        B.pi("L", LANG, lambda L: B.arrow(B.app(B.const(d_in_p), L), B.app(B.const(d_in_np), L))),
        B.lam("L", LANG, lambda L: B.lam("hp", B.app(B.const(d_in_p), L), lambda hp: _pair_p(
            prefix_ext(L),
            _not_f(_not_f(B.sigma("v", TM, lambda v: B.sigma("pt", POLY, lambda pt: B.sigma(
                "pw", POLY, lambda pw_: B.app(B.const(d_tm_verifies), v, L, pt, pw_)
            ))))),
            B.fst(hp),
            B.lam(
                "hn_np",
                _not_f(B.sigma("v", TM, lambda v: B.sigma("pt", POLY, lambda pt: B.sigma(
                    "pw", POLY, lambda pw_: B.app(B.const(d_tm_verifies), v, L, pt, pw_)
                )))),
                lambda hn_np: B.app(
                    B.snd(hp),
                    B.lam(
                        "pwit",
                        B.sigma("m", TM, lambda m: B.sigma("p", POLY, lambda p: B.app(B.const(d_tm_decides), m, L, p))),
                        lambda pwit: B.app(hn_np, _lift_p_to_np(L, B.fst(pwit), B.fst(B.snd(pwit)), B.snd(B.snd(pwit)))),
                    ),
                ),
            ),
        ))),
        name="thm_P_subset_NP_unbounded",
    )

    # Item 3 [KIND_CLAIM]: `thm_no_wraparound_2pow64`
    n64 = B.nat_lit(64)
    sb.add_thm(
        _not_f(B.idf(N, nadd(npow2(n64), n1), n1)),
        B.app(B.const(d_pos_add_one_ne_one), npow2(n64), B.app(B.const(d_pow2_pos), n64)),
        name="thm_no_wraparound_2pow64",
    )

    # Item 4 [KIND_CLAIM]: Anti-vacuity #1 (`M_always_reject` cannot decide `L_always_true`)
    bad_ty_1 = B.sigma("p", POLY, lambda p: B.app(
        B.const(d_tm_decides), B.const(d_m_always_rej), B.const(d_l_always_true), p
    ))
    sb.add_thm(
        _not_f(bad_ty_1),
        B.lam("h", bad_ty_1, lambda h: B.app(
            B.const(d_false_ne_true),
            trans(
                BL,
                B.false_v(),
                tm_acc(B.const(d_m_always_rej), tm_run(B.const(d_m_always_rej), init_cfg(B.const(d_empty_str)), eval_poly(B.fst(h), n0))),
                B.true_v(),
                sym(
                    BL,
                    tm_acc(B.const(d_m_always_rej), tm_run(B.const(d_m_always_rej), init_cfg(B.const(d_empty_str)), eval_poly(B.fst(h), n0))),
                    B.false_v(),
                    cong(
                        CONFIG, BL, B.lam("c", CONFIG, lambda c: tm_acc(B.const(d_m_always_rej), c)),
                        tm_run(B.const(d_m_always_rej), init_cfg(B.const(d_empty_str)), eval_poly(B.fst(h), n0)),
                        init_cfg(B.const(d_empty_str)),
                        B.app(
                            B.const(d_tm_run_halted_stable),
                            B.const(d_m_always_rej),
                            eval_poly(B.fst(h), n0),
                            init_cfg(B.const(d_empty_str)),
                            B.refl_f(BL, B.true_v()),
                        ),
                    ),
                ),
                B.snd(B.app(B.snd(h), B.const(d_empty_str))),
            ),
        )),
        name="thm_bad_tm_rejects_empty",
    )

    # Item 5 [KIND_CLAIM]: Anti-vacuity #2 (`M_parity` cannot decide `L_always_true`)
    bad_ty_2 = B.sigma("p", POLY, lambda p: B.app(
        B.const(d_tm_decides), B.const(d_m_parity), B.const(d_l_always_true), p
    ))
    c_par0 = init_cfg(B.const(d_empty_str))
    c_par1 = tm_step(B.const(d_m_parity), c_par0)
    sb.add_thm(
        _not_f(bad_ty_2),
        B.lam("h", bad_ty_2, lambda h: B.app(
            B.nat_rec(
                B.lam("k", N, lambda k: B.arrow(
                    B.prod(
                        B.idf(BL, tm_halted(B.const(d_m_parity), tm_run(B.const(d_m_parity), c_par0, k)), B.true_v()),
                        B.idf(BL, tm_acc(B.const(d_m_parity), tm_run(B.const(d_m_parity), c_par0, k)), B.true_v()),
                    ),
                    B.empty(),
                )),
                B.lam(
                    "hc",
                    B.prod(B.idf(BL, B.false_v(), B.true_v()), B.idf(BL, B.false_v(), B.true_v())),
                    lambda hc: B.app(B.const(d_false_ne_true), B.fst(hc)),
                ),
                B.lam("j", N, lambda j: _lam_const(
                    B.arrow(
                        B.prod(
                            B.idf(BL, tm_halted(B.const(d_m_parity), tm_run(B.const(d_m_parity), c_par0, j)), B.true_v()),
                            B.idf(BL, tm_acc(B.const(d_m_parity), tm_run(B.const(d_m_parity), c_par0, j)), B.true_v()),
                        ),
                        B.empty(),
                    ),
                    B.lam(
                        "hc",
                        B.prod(
                            B.idf(BL, tm_halted(B.const(d_m_parity), tm_run(B.const(d_m_parity), c_par1, j)), B.true_v()),
                            B.idf(BL, tm_acc(B.const(d_m_parity), tm_run(B.const(d_m_parity), c_par1, j)), B.true_v()),
                        ),
                        lambda hc: B.app(
                            B.const(d_false_ne_true),
                            trans(
                                BL,
                                B.false_v(),
                                tm_acc(B.const(d_m_parity), tm_run(B.const(d_m_parity), c_par1, j)),
                                B.true_v(),
                                sym(
                                    BL,
                                    tm_acc(B.const(d_m_parity), tm_run(B.const(d_m_parity), c_par1, j)),
                                    B.false_v(),
                                    cong(
                                        CONFIG, BL, B.lam("c", CONFIG, lambda c: tm_acc(B.const(d_m_parity), c)),
                                        tm_run(B.const(d_m_parity), c_par1, j),
                                        c_par1,
                                        B.app(
                                            B.const(d_tm_run_halted_stable),
                                            B.const(d_m_parity), j, c_par1, B.refl_f(BL, B.true_v()),
                                        ),
                                    ),
                                ),
                                B.snd(hc),
                            ),
                        ),
                    ),
                )),
                eval_poly(B.fst(h), n0),
            ),
            B.app(B.snd(h), B.const(d_empty_str)),
        )),
        name="thm_bad_lang_not_decided",
    )

    # Item 8 [KIND_CLAIM]: Classical Module-A `LEM_Prop` elimination on `Spec_P_ne_NP_v2_classical`
    sb.add_thm(
        B.arrow(
            LEM,
            B.arrow(B.const(d_spec_p_ne_np_v2), _not_f(B.const(d_p_eq_np_v2))),
        ),
        B.lam("lem", LEM, lambda lem: B.lam("hspec", B.const(d_spec_p_ne_np_v2), lambda hspec: B.app(hspec, lem))),
        name="thm_spec_p_ne_np_v2_classical_elim",
    )

    # Item 9 [KIND_CLAIM]: Univalence-safe `LEM_hProp` elimination on `Spec_P_ne_NP_v2_hprop`
    sb.add_thm(
        B.arrow(
            LEM_HPROP,
            B.arrow(B.const(d_spec_p_ne_np_v2_hprop), _not_f(B.const(d_p_eq_np_v2))),
        ),
        B.lam("lem_hp", LEM_HPROP, lambda lem_hp: B.lam(
            "hspec", B.const(d_spec_p_ne_np_v2_hprop), lambda hspec: B.app(hspec, lem_hp)
        )),
        name="thm_spec_p_ne_np_v2_hprop_elim",
    )

    # Item 10 [KIND_CLAIM]: Hierarchy theorem `LEM_Prop -> LEM_hProp`
    sb.add_thm(
        B.arrow(LEM, LEM_HPROP),
        B.lam("lem", LEM, lambda lem: B.lam("P", F0, lambda p: _lam_const(
            B.app(B.const(d_is_prop), p), B.app(lem, p)
        ))),
        name="thm_lem_prop_implies_lem_hprop",
    )

    # Item 11 [KIND_CLAIM]: Single-step finite-state (< Q) & 3-symbol alphabet (< 3) bound theorem
    sb.add_thm(
        B.pi("m", TM, lambda m: B.pi("cfg", CONFIG, lambda cfg: B.arrow(
            cfg_valid(m, cfg), cfg_valid(m, tm_step(m, cfg))
        ))),
        B.const(d_tm_step_valid),
        name="thm_tm_step_finite_state_and_alphabet",
    )

    # Item 12 [KIND_CLAIM]: Unbounded `steps`-step run finite-state (< Q) & 3-symbol alphabet (< 3) invariant
    sb.add_thm(
        B.pi("m", TM, lambda m: B.pi("x", BINSTR, lambda x: B.pi(
            "steps", N, lambda steps: cfg_valid(m, tm_run(m, init_cfg(x), steps))
        ))),
        B.lam("m", TM, lambda m: B.lam("x", BINSTR, lambda x: B.lam("steps", N, lambda steps: B.app(
            B.const(d_tm_run_valid_gen), m, steps, init_cfg(x), B.app(B.const(d_init_cfg_valid), m, x)
        )))),
        name="thm_tm_run_finite_state_and_alphabet",
    )

    # Item 13 [KIND_CLAIM]: Positive prefix-extensionality witness (`PrefixExt PARITY_lang`)
    sb.add_thm(
        prefix_ext(B.const(d_parity_lang)),
        B.const(d_parity_tail_prefix_ext),
        name="thm_parity_prefix_ext",
    )

    # Item 14 [KIND_CLAIM]: Negative anti-vacuity (`Not (PrefixExt L_read_past_n)`)
    sb.add_thm(
        _not_f(prefix_ext(B.const(d_l_read_past_n))),
        B.lam("hext", prefix_ext(B.const(d_l_read_past_n)), lambda hext: B.app(
            B.const(d_false_ne_true),
            B.app(
                hext,
                n0,
                _lam_const(N, B.false_v()),
                _lam_const(N, B.true_v()),
                B.lam("i", N, lambda _i: B.lam(
                    "hi", B.idf(BL, B.false_v(), B.true_v()),
                    lambda hi: _exfalso(B.idf(BL, B.false_v(), B.true_v()), B.app(B.const(d_false_ne_true), hi)),
                )),
            ),
        )),
        name="thm_non_prefix_ext_rejected",
    )

    return sb.build()


def run_build_and_audit() -> Dict[str, Any]:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    built = build_spec_p_ne_np_v2_slab()
    OUT_SLAB.write_bytes(built.slab_bytes)

    ccx = verify_opposite_ccx(OUT_SLAB)
    assert ccx["units"] == 15 and ccx["vm_steps"] == 0, f"Unexpected CCX receipt: {ccx}"

    # Audit BOTH v1 and v2 side-by-side with `siv3_pp.exe` (and confirm `siv3_pp.py` parity!)
    v1_js = subprocess.run([str(SIV3_PP_BIN), "--json", str(V1_PVSNP_SLAB)], capture_output=True, text=True, check=True).stdout
    v2_js = subprocess.run([str(SIV3_PP_BIN), "--json", str(OUT_SLAB)], capture_output=True, text=True, check=True).stdout
    v2_txt = subprocess.run([str(SIV3_PP_BIN), str(OUT_SLAB)], capture_output=True, text=True, check=True).stdout

    slab_v2 = siv3_pp.load_slab_bytes(OUT_SLAB.read_bytes())
    assert siv3_pp.format_json_report(slab_v2) == v2_js, "siv3_pp.py JSON mismatch on v2!"
    assert siv3_pp.format_text_report(slab_v2) == v2_txt, "siv3_pp.py text mismatch on v2!"

    v1_aud = json.loads(v1_js)
    v2_aud = json.loads(v2_js)
    a1 = v1_aud["slab_two_bucket_audit"]
    a2 = v2_aud["slab_two_bucket_audit"]

    assert a1["has_wordslice_in_claim_type"] is True and a1["has_w64_in_claim_type"] is True
    assert a2["has_wordslice_in_claim_type"] is False and a2["has_w64_in_claim_type"] is False
    assert a2["has_silvm_in_claim_type"] is False
    assert a2["has_cubical_in_claim_type"] is False
    assert a2["primitive_silicon_axiom_distinct_count"] == 0
    assert a2["primitive_silicon_axiom_total_uses"] == 0
    assert a2["has_explicit_lem_param_in_claim_type"] is True
    assert a2["lem_strength"] == "type_level"
    assert a2["claim_type_warnings"] == []

    # Verify per-item LEM strength classification (`type_level`, `hprop`, `none`)
    assert v2_aud["units"][8]["two_bucket_audit"]["lem_strength"] == "type_level"
    assert v2_aud["units"][9]["two_bucket_audit"]["lem_strength"] == "hprop"
    assert v2_aud["units"][10]["two_bucket_audit"]["lem_strength"] == "type_level"
    for k in (0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14):
        assert v2_aud["units"][k]["two_bucket_audit"]["lem_strength"] == "none", f"item#{k} unexpected lem_strength"
        assert v2_aud["units"][k]["two_bucket_audit"]["claim_type_warnings"] == []

    diff_report = {
        "schema": "spec_p_ne_np_v1_vs_v2_diff_v1",
        "v1_slab": str(V1_PVSNP_SLAB),
        "v2_slab": str(OUT_SLAB),
        "v1_merkle_root": v1_aud["content_merkle_root"],
        "v2_merkle_root": v2_aud["content_merkle_root"],
        "v1_audit": a1,
        "v2_audit": a2,
        "v2_ccx_receipt": ccx,
        "v2_items": [
            {
                "item_idx": m.item_idx,
                "name": m.name,
                "kind": "KIND_DEF" if m.kind == 1 else "KIND_CLAIM",
                "cid": m.cid.hex(),
                "node_count": m.node_count,
                "type_pp": v2_aud["units"][m.item_idx]["type_pp"],
                "two_bucket_audit": v2_aud["units"][m.item_idx]["two_bucket_audit"],
            }
            for m in built.items
        ],
    }
    OUT_DIFF_JSON.write_text(json.dumps(diff_report, indent=2) + "\n", encoding="utf-8")
    OUT_RECEIPT_JSON.write_text(
        json.dumps(
            {
                "schema": "spec_p_ne_np_v2_receipt_v1",
                "slab_path": str(OUT_SLAB),
                "zone_a_len": built.zone_a_len,
                "content_merkle_root": built.content_merkle_root.hex(),
                "ccx_receipt": ccx,
                "siv3_pp_v2_audit": a2,
            },
            indent=2,
        )
        + "\n",
        encoding="utf-8",
    )
    return diff_report


if __name__ == "__main__":
    rep = run_build_and_audit()
    print(
        f"Spec_P_ne_NP_v2 PASS: merkle={rep['v2_merkle_root'][:16]}... "
        f"R_N={rep['v2_ccx_receipt']['r_n'][:16]}... items={rep['v2_ccx_receipt']['units']} "
        f"vm_steps={rep['v2_ccx_receipt']['vm_steps']} wall_ns={rep['v2_ccx_receipt']['wall_ns']}"
    )
    print("  v1 flags:", rep["v1_audit"]["claim_type_warnings"], "b1_uses=", rep["v1_audit"]["primitive_silicon_axiom_total_uses"])
    print("  v2 flags:", rep["v2_audit"]["claim_type_warnings"], "b1_uses=", rep["v2_audit"]["primitive_silicon_axiom_total_uses"], "lem_param=", rep["v2_audit"]["has_explicit_lem_param_in_claim_type"])
