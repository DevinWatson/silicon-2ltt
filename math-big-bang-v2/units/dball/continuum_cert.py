r"""Ring-2 Module-A `ContinuumCert` Proofs (`ANTI-VAC-CONT-2`, `ANTI-VAC-CONT-3`, Positives & `SM-14..16`).

Spec: `spec/DBALL_CONTINUUM_3C.md` §§3-5 & `spec/SEMANTIC_ORACLE_GATE.md` §§2, 4.
100% Zero-Float Cert-Plane Compliant (`axiom_mask = 0x0000`, `caps = 0`, zero `sorry`).

Builds and Ring-2 verifies (opposite-CCX `C99 == Rust` `R_N` parity):
  1. `ANTI-VAC-CONT-2`: `Spec_Continuum(1 + 2^{-600} <= 1) -> Empty` across ALL `L in {1, 2, 4, 8}`.
  2. `ANTI-VAC-CONT-3a`: `Spec_ChartCover(gapped_cover) -> Empty` (`delta_01 = -1/4 < 0`).
  3. `ANTI-VAC-CONT-3b`: `Spec_BanachRadii(r_star <= 0) -> Empty` (`r_star = 0`).
  4. Positive Ring-2 `ChartCover` (4 overlapping charts of `[0, 1]`),
     `BanachRadiiCert` (`f(x) = x^2 - 2` at `x0 = 181/128, r_star = 1/128 > 0`), and
     `TaylorZonoModel` (degree-4 `exp(x)` on `[-1/4, 1/4]`).
  5. Live semantic mutant slab builders for `SM-14`, `SM-15`, `SM-16` (invoked by clean-room
     `tests/oracles/oracle_rh_dball.py` via subprocess CLI `--emit-mutant`).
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
C99_BIN: Path = Path(r"E:\math-big-bang-v2\bin\c99\siv3_check_gcc_o2.exe")
RUST_BIN: Path = Path(r"E:\math-big-bang-v2\cargo-target\release\siv3.exe")


# ---------------------------------------------------------------------------
# `SilVM-0` Bytecode Checkers for `ChartCover`, `BanachRadiiCert`, `TaylorZonoModel`
# ---------------------------------------------------------------------------

def _emit_point_le_check(
    a: S.SilVMAssembler,
    off_x: int,
    off_y: int,
    L_val: int,
    fail_label: str,
    tag: str,
) -> None:
    """Verify two exact point `DBall<L>`s at `inp[off_x..]` and `inp[off_y..]` satisfy `x <= y`.

    Validates `trap == 0`, `log2_L`, `|e_m| <= E_MAX`, `r_m == 0`, and normalized `x <= y`.
    Branches to `fail_label` if invalid or `x > y`.
    """
    log2_l = DC.L_TO_LOG2[L_val]
    # Load x.w0 -> r1, y.w0 -> r2; check trap==0, log2_L, r_m==0
    for idx_off, wreg, sreg, ereg, zreg in (
        (off_x, "r1", "r3", "r4", "r5"),
        (off_y, "r2", "r6", "r7", "r8"),
    ):
        a.movi("r14", idx_off)
        a.load_in(wreg, "r14")
        # log2_L check
        a.movi("r9", 62)
        a.shr("r10", wreg, "r9")
        a.movi("r9", log2_l)
        a.eq("r10", "r10", "r9")
        a.movi("r9", 1)
        a.bit_xor("r10", "r10", "r9")
        a.br_if("r10", fail_label)
        # trap == 0 check
        a.movi("r9", 31)
        a.shr("r10", wreg, "r9")
        a.movi("r9", 1)
        a.bit_and("r10", "r10", "r9")
        a.br_if("r10", fail_label)
        # sign
        a.movi("r9", 30)
        a.shr(sreg, wreg, "r9")
        a.movi("r9", 1)
        a.bit_and(sreg, sreg, "r9")
        # e_m sign-ext i30 + |e_m| <= E_MAX
        a.movi("r9", DC.MASK30)
        a.bit_and("r10", wreg, "r9")
        DC._emit_unpack_i30_and_validate(a, "r10", ereg, "r11", "r12", fail_label, sign_extend=True)
        # r_m == 0 check (point endpoints)
        a.movi("r14", idx_off + 1)
        a.load_in("r10", "r14")
        a.br_if("r10", fail_label)
        # zreg = (all limbs == 0) ? 1 : 0
        a.movi("r10", 0)
        for k in range(L_val):
            a.movi("r14", idx_off + 2 + k)
            a.load_in("r11", "r14")
            a.bit_or("r10", "r10", "r11")
        a.movi("r11", 0)
        a.eq(zreg, "r10", "r11")  # 1 if zero

    # Now r3=sx, r4=ex, r5=zx; r6=sy, r7=ey, r8=zy.
    # Handle zero cases:
    # If zx == 1: x == 0 <= y iff (zy == 1 or sy == 0)
    a.br_if("r5", f"{tag}_x_zero")
    # x != 0. If zy == 1: x <= 0 iff sx == 1
    a.br_if("r8", f"{tag}_y_zero")
    # Both nonzero:
    # If sx != sy: x <= y iff sx == 1 (x < 0 < y)
    a.eq("r9", "r3", "r6")
    a.br_if("r9", f"{tag}_same_sign")
    a.br_if("r3", f"{tag}_ok")
    a.movi("r9", 1)
    a.br_if("r9", fail_label)

    a.label(f"{tag}_x_zero")
    a.br_if("r8", f"{tag}_ok")
    a.br_if("r6", fail_label)  # y < 0 => 0 <= y FALSE
    a.movi("r9", 1)
    a.br_if("r9", f"{tag}_ok")

    a.label(f"{tag}_y_zero")
    a.br_if("r3", f"{tag}_ok")  # x < 0 => x <= 0 TRUE
    a.movi("r9", 1)
    a.br_if("r9", fail_label)

    a.label(f"{tag}_same_sign")
    # Compare magnitudes |x| vs |y| via (e + E_MAX, m[L-1..0])
    # If sx == 0 (both > 0): need |x| <= |y|
    # If sx == 1 (both < 0): need |y| <= |x|
    a.movi("r9", DC.E_MAX)
    a.movi("r10", 0)
    a.add_carry("r11", "r12", "r4", "r9", "r10")  # ex_u
    a.add_carry("r12", "r10", "r7", "r9", "r10")  # ey_u
    a.lt("r9", "r11", "r12")  # |x| < |y|
    a.br_if("r9", f"{tag}_mag_lt")
    a.lt("r9", "r12", "r11")  # |x| > |y|
    a.br_if("r9", f"{tag}_mag_gt")
    for k in range(L_val - 1, -1, -1):
        a.movi("r14", off_x + 2 + k)
        a.load_in("r11", "r14")
        a.movi("r14", off_y + 2 + k)
        a.load_in("r12", "r14")
        a.lt("r9", "r11", "r12")
        a.br_if("r9", f"{tag}_mag_lt")
        a.lt("r9", "r12", "r11")
        a.br_if("r9", f"{tag}_mag_gt")
    # Equal -> x <= y holds!
    a.movi("r9", 1)
    a.br_if("r9", f"{tag}_ok")

    a.label(f"{tag}_mag_lt")
    # |x| < |y|: ok iff sx == 0
    a.br_if("r3", fail_label)
    a.movi("r9", 1)
    a.br_if("r9", f"{tag}_ok")

    a.label(f"{tag}_mag_gt")
    # |x| > |y|: ok iff sx == 1
    a.br_if("r3", f"{tag}_ok")
    a.movi("r9", 1)
    a.br_if("r9", fail_label)

    a.label(f"{tag}_ok")


def assemble_chart_cover_checker(
    L_val: int,
    num_charts: int,
    *,
    allow_gap_mutant: bool = False,
) -> Tuple[int, ...]:
    """Assemble `SilVM-0` `ChartCover` checker verifying domain coverage & overlap `delta_{i,i+1} >= 0`."""
    stride = L_val + 2
    a = S.SilVMAssembler()

    # Check header: inp[0]==MAGIC_CHART, inp[1]==L_val, inp[2]==num_charts
    a.movi("r14", 0)
    a.load_in("r1", "r14")
    a.mov64("r2", DC.MAGIC_CHART, "r3")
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
    a.movi("r2", num_charts)
    a.eq("r1", "r1", "r2")
    a.movi("r2", 1)
    a.bit_xor("r1", "r1", "r2")
    a.br_if("r1", "reject")

    off_dom_lo = 3
    off_dom_hi = 3 + stride
    charts_base = 3 + 2 * stride

    # 1. Every chart valid: lo_i <= hi_i
    for i in range(num_charts):
        lo_i = charts_base + (2 * i) * stride
        hi_i = charts_base + (2 * i + 1) * stride
        _emit_point_le_check(a, lo_i, hi_i, L_val, "reject", f"c_{i}_ord")

    # 2. Boundary coverage: lo_0 <= dom_lo and dom_hi <= hi_{N-1}
    _emit_point_le_check(a, charts_base, off_dom_lo, L_val, "reject", "cov_lo")
    _emit_point_le_check(a, off_dom_hi, charts_base + (2 * num_charts - 1) * stride, L_val, "reject", "cov_hi")

    # 3. Overlap check: lo_{i+1} <= hi_i (delta_{i,i+1} >= 0) — OMITTED by SM-16 mutant!
    if not allow_gap_mutant:
        for i in range(num_charts - 1):
            hi_i = charts_base + (2 * i + 1) * stride
            lo_nxt = charts_base + (2 * (i + 1)) * stride
            _emit_point_le_check(a, lo_nxt, hi_i, L_val, "reject", f"ov_{i}")

    a.movi("r0", 1)
    a.halt()

    a.label("reject")
    a.movi("r0", 0)
    a.halt()
    return a.assemble()


def assemble_banach_radii_checker(
    L_val: int,
    *,
    allow_nonpos_rstar_mutant: bool = False,
) -> Tuple[int, ...]:
    """Assemble genuine `SilVM-0` `BanachRadiiCert` checker evaluating `Y + (Z0 - 1)*r* + Z1*(r*)^2` via `DBall<L>`.

    Frozen `BANACH31` WordSlice:
      [MAGIC_BANACH, L, x0(L+2), r_star(L+2), Y(L+2), Z0(L+2), Z1(L+2), p_r_star(L+2)]

    Soundness (closes RHMin-B2(c)):
      - Verifies `x0` non-trapped, `Y >= 0`, `Z0 >= 0`, `Z1 >= 0`, and `r_star > 0` (unless `allow_nonpos_rstar_mutant`).
      - Computes `p_comp = Y + (Z0 - 1)*r_star + Z1*(r_star)^2` inside `SilVM-0` using `SilVMDBallALU`.
      - Certifies `upper(p_comp) < 0` (or `<= 0` under SM-16 mutant) AND `p_comp subseteq p_r_star`!
    """
    stride = L_val + 2
    a = S.SilVMAssembler()
    alu = DC.SilVMDBallALU(a, L_val, use_mul=True)

    a.movi("r14", 0)
    a.load_in("r1", "r14")
    a.mov64("r2", DC.MAGIC_BANACH, "r3")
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

    s_x0 = alu.alloc_slot()
    s_r = alu.alloc_slot()
    s_y = alu.alloc_slot()
    s_z0 = alu.alloc_slot()
    s_z1 = alu.alloc_slot()
    s_pr = alu.alloc_slot()
    s_one = alu.alloc_slot()
    s_t1 = alu.alloc_slot()
    s_t2 = alu.alloc_slot()
    s_t3 = alu.alloc_slot()
    s_p = alu.alloc_slot()

    for idx, slot in enumerate((s_x0, s_r, s_y, s_z0, s_z1, s_pr)):
        alu.load_in_slot(2 + idx * stride, slot)
    alu.store_const_ball(DC.dball_from_int(L_val, 1), s_one)

    # Check x0 non-trapped; Y >= 0, Z0 >= 0, Z1 >= 0; r_star > 0 (or >= 0 under SM-16 mutant)
    alu.emit_make_center_point(s_x0, s_t1, "reject")
    alu.emit_check_sign(s_y, "ge0", "reject")
    alu.emit_check_sign(s_z0, "ge0", "reject")
    alu.emit_check_sign(s_z1, "ge0", "reject")
    if allow_nonpos_rstar_mutant:
        alu.emit_check_sign(s_r, "ge0", "reject")
    else:
        alu.emit_check_sign(s_r, "gt0", "reject")

    # Compute p_comp = Y + (Z0 - 1)*r_star + Z1*(r_star)^2 strictly inside SilVM-0!
    alu.call_mul(s_r, s_r, s_t1)          # t1 = (r*)^2
    alu.call_mul(s_z1, s_t1, s_t2)        # t2 = Z1 * (r*)^2
    alu.call_sub(s_z0, s_one, s_t1)       # t1 = Z0 - 1
    alu.call_mul(s_t1, s_r, s_t3)         # t3 = (Z0 - 1) * r*
    alu.call_add(s_t2, s_t3, s_t1)        # t1 = Z1*(r*)^2 + (Z0 - 1)*r*
    alu.call_add(s_t1, s_y, s_p)          # s_p = Y + (Z0 - 1)*r* + Z1*(r*)^2

    if allow_nonpos_rstar_mutant:
        # SM-16 mutant accepts p_comp <= 0 (`lower(-p_comp) >= 0`)!
        alu.store_const_ball(DC.dball_from_int(L_val, 0), s_t1)
        alu.call_sub(s_t1, s_p, s_t2)
        alu.emit_check_sign(s_t2, "ge0", "reject")
    else:
        alu.emit_check_sign(s_p, "lt0", "reject")
        alu.emit_check_sub_interval(s_p, s_pr, s_t1, s_t2, s_t3, "reject")

    a.movi("r0", 1)
    a.halt()

    a.label("reject")
    a.movi("r0", 0)
    a.halt()

    alu.emit_subroutines()
    return a.assemble()


def assemble_taylor_zono_checker(L_val: int, deg: int) -> Tuple[int, ...]:
    """Assemble genuine `SilVM-0` `TaylorZonoModel` Horner evaluator & inclusion verifier.

    Frozen `TAYLOR31` WordSlice:
      [MAGIC_TAYLOR, L, deg, x(L+2), rem(L+2), c_0(L+2), ..., c_deg(L+2), eval_out(L+2)]

    Soundness (closes RHMin-B2(b)):
      - Evaluates `acc = sum_{k=0}^{deg} c_k * x^k + rem` via degree-`deg` Horner `DBall<L>` `mul`/`add`
        inside `SilVM-0` using `SilVMDBallALU`.
      - Verifies both `acc` and `eval_out` are non-trapped and certifies `acc subseteq eval_out`!
    """
    stride = L_val + 2
    a = S.SilVMAssembler()
    alu = DC.SilVMDBallALU(a, L_val, use_mul=True)

    a.movi("r14", 0)
    a.load_in("r1", "r14")
    a.mov64("r2", DC.MAGIC_TAYLOR, "r3")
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
    a.movi("r2", deg)
    a.eq("r1", "r1", "r2")
    a.movi("r2", 1)
    a.bit_xor("r1", "r1", "r2")
    a.br_if("r1", "reject")

    s_x = alu.alloc_slot()
    s_rem = alu.alloc_slot()
    s_acc = alu.alloc_slot()
    s_c = alu.alloc_slot()
    s_out = alu.alloc_slot()
    s_t1 = alu.alloc_slot()
    s_t2 = alu.alloc_slot()
    s_t3 = alu.alloc_slot()

    alu.load_in_slot(3, s_x)
    alu.load_in_slot(3 + stride, s_rem)
    alu.load_in_slot(3 + (2 + deg) * stride, s_acc)  # c_deg
    for k in range(deg - 1, -1, -1):
        alu.call_mul(s_acc, s_x, s_t1)
        alu.load_in_slot(3 + (2 + k) * stride, s_c)
        alu.call_add(s_t1, s_c, s_acc)
    alu.call_add(s_acc, s_rem, s_acc)
    alu.load_in_slot(3 + (3 + deg) * stride, s_out)

    # Sound certification: computed Horner enclosure `s_acc` MUST be contained in `s_out`!
    alu.emit_check_sub_interval(s_acc, s_out, s_t1, s_t2, s_t3, "reject")

    a.movi("r0", 1)
    a.halt()

    a.label("reject")
    a.movi("r0", 0)
    a.halt()

    alu.emit_subroutines()
    return a.assemble()


# ---------------------------------------------------------------------------
# Frozen Payload Encoders (Shared Schema With Clean-Room `oracle_rh_dball.py`)
# ---------------------------------------------------------------------------

def encode_chart_cover_slice(
    L_val: int,
    dom_lo: DC.DBall,
    dom_hi: DC.DBall,
    charts: Sequence[Tuple[DC.DBall, DC.DBall]],
) -> Tuple[int, ...]:
    out = [DC.MAGIC_CHART, L_val, len(charts)]
    out.extend(DC.pack_dball(dom_lo))
    out.extend(DC.pack_dball(dom_hi))
    for lo, hi in charts:
        out.extend(DC.pack_dball(lo))
        out.extend(DC.pack_dball(hi))
    return tuple(out)


def encode_banach_radii_slice(
    L_val: int,
    x0: DC.DBall,
    r_star: DC.DBall,
    y_b: DC.DBall,
    z0_b: DC.DBall,
    z1_b: DC.DBall,
    p_r: DC.DBall,
) -> Tuple[int, ...]:
    out = [DC.MAGIC_BANACH, L_val]
    for b in (x0, r_star, y_b, z0_b, z1_b, p_r):
        out.extend(DC.pack_dball(b))
    return tuple(out)


def encode_taylor_zono_slice(
    L_val: int,
    x: DC.DBall,
    rem: DC.DBall,
    coeffs: Sequence[DC.DBall],
    eval_out: DC.DBall,
) -> Tuple[int, ...]:
    out = [DC.MAGIC_TAYLOR, L_val, len(coeffs) - 1]
    out.extend(DC.pack_dball(x))
    out.extend(DC.pack_dball(rem))
    for c in coeffs:
        out.extend(DC.pack_dball(c))
    out.extend(DC.pack_dball(eval_out))
    return tuple(out)


# ---------------------------------------------------------------------------
# Module-A Ring-2 Slab Builders (`ANTI-VAC-CONT-2`, `ANTI-VAC-CONT-3`, Positives)
# ---------------------------------------------------------------------------

def _add_silvm_spec_items(
    sb: B.SlabBuilder,
    pr: L.ModAPrelude,
    prog_words: Sequence[int],
    inp_words: Sequence[int],
    mem_size: int,
    gas: int,
    *,
    expect_accept: bool,
    spec_name: str,
    thm_name: str,
) -> None:
    """Emit formal Module-A `Spec(inp)` DEF and Ring-2 theorem (positive OR syntactic `Pi (_ : Spec), Empty`)."""
    prog_e = B.word_slice_lit(prog_words)
    inp_e = B.word_slice_lit(inp_words)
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
        sf_c = B.silvm_exec(prog_e, inp_e, st0, B.w64_lit(gas))
        pf = L.pair_f(
            B.idf(B.w64(), B.vm_status(sf_c), B.w64_lit(1)),
            B.idf(B.w64(), B.vm_reg(0, sf_c), B.w64_lit(1)),
            B.refl_f(B.w64(), B.w64_lit(1)),
            B.refl_f(B.w64(), B.w64_lit(1)),
        )
        sb.add_thm(spec_app, pf, name=thm_name)
    else:
        # Syntactic `Pi (_ : Spec(bad)), Empty` (`axiom_mask = 0`, `caps = 0`)!
        neg_ty = B.arrow(spec_app, B.empty())
        neg_pf = B.lam(
            "h_bad",
            spec_app,
            lambda h_bad: pr.w64_lit_ne(0, 1, B.snd(h_bad)),
        )
        sb.add_thm(neg_ty, neg_pf, name=thm_name)


def build_anti_vac_cont_2_slabs(out_dir: Path) -> List[Dict[str, Any]]:
    """Build `ANTI-VAC-CONT-2` Ring-2 slabs (`1 + 2^{-600} <= 1 -> Empty`) across ALL `L in {1,2,4,8}`."""
    out_dir.mkdir(parents=True, exist_ok=True)
    records: List[Dict[str, Any]] = []
    for L_val in DC.VALID_LS:
        one = DC.dball_from_int(L_val, 1)
        eps = DC.dball_from_dyadic(L_val, 1, -600)
        prog_w = DC.assemble_dball_add_sub_prog(L_val)
        inp_w = DC.encode_dball_op_slice(
            DC.OP_DBALL_ADD_LE_CERT, L_val, DC.pack_dball(one), DC.pack_dball(eps), DC.pack_dball(one)
        )
        # Pre-verify in Python SilVM reference that r0 == 0
        r0, out_w, steps = DC.run_silvm_dball_op(
            DC.OP_DBALL_ADD_LE_CERT, L_val, DC.pack_dball(one), DC.pack_dball(eps), DC.pack_dball(one)
        )
        assert r0 == 0, f"Expected r0=0 on 1+2^-600 <= 1 at L={L_val}"

        sb = B.SlabBuilder()
        pr = L.ModAPrelude(sb, include_intz=False)
        _add_silvm_spec_items(
            sb, pr, prog_w, inp_w, DC.SILVM_DBALL_MEM_WORDS, 8192,
            expect_accept=False,
            spec_name=f"Spec_Continuum_LE_L{L_val}",
            thm_name=f"anti_vac_cont_2_L{L_val}",
        )
        built = sb.build()
        sp = out_dir.joinpath(f"anti_vac_cont_2_L{L_val}.slab")
        sp.write_bytes(built.slab_bytes)
        rp = out_dir.joinpath(f"anti_vac_cont_2_L{L_val}_raw.json")
        rp.write_text(
            json.dumps(
                {
                    "id": f"ANTI-VAC-CONT-2-L{L_val}",
                    "magic": DC.MAGIC_DBALL,
                    "op_code": DC.OP_DBALL_ADD_LE_CERT,
                    "L": L_val,
                    "a_words": list(DC.pack_dball(one)),
                    "b_words": list(DC.pack_dball(eps)),
                    "c_words": list(DC.pack_dball(one)),
                    "out_words": list(out_w),
                    "slice_words": list(inp_w),
                },
                indent=2,
            ) + "\n",
            encoding="utf-8",
        )
        records.append(
            {
                "id": f"ANTI-VAC-CONT-2-L{L_val}",
                "L": L_val,
                "slab_path": str(sp),
                "raw_path": str(rp),
                "merkle_root": built.content_merkle_root.hex(),
                "vm_steps_ref": steps,
            }
        )
    return records


def build_cont_3_and_positive_slabs(out_dir: Path) -> Dict[str, Any]:
    """Build `ANTI-VAC-CONT-3a` (gapped ChartCover), `ANTI-VAC-CONT-3b` (Banach r*<=0), and positives."""
    out_dir.mkdir(parents=True, exist_ok=True)
    L_val = 4

    # 1. Positive `ChartCover`: 4 overlapping charts of [0, 1] (overlap delta_ij = +1/8 > 0)
    dom_lo = DC.dball_from_int(L_val, 0)
    dom_hi = DC.dball_from_int(L_val, 1)
    pos_charts = [
        (DC.dball_from_dyadic(L_val, 0, 0), DC.dball_from_dyadic(L_val, 3, -3)),
        (DC.dball_from_dyadic(L_val, 2, -3), DC.dball_from_dyadic(L_val, 5, -3)),
        (DC.dball_from_dyadic(L_val, 4, -3), DC.dball_from_dyadic(L_val, 7, -3)),
        (DC.dball_from_dyadic(L_val, 6, -3), DC.dball_from_dyadic(L_val, 8, -3)),
    ]
    pos_chart_prog = assemble_chart_cover_checker(L_val, len(pos_charts))
    pos_chart_inp = encode_chart_cover_slice(L_val, dom_lo, dom_hi, pos_charts)
    sb_pc = B.SlabBuilder()
    pr_pc = L.ModAPrelude(sb_pc, include_intz=False)
    _add_silvm_spec_items(
        sb_pc, pr_pc, pos_chart_prog, pos_chart_inp, 16, 4096,
        expect_accept=True, spec_name="Spec_ChartCover", thm_name="pos_chart_cover_4",
    )
    b_pc = sb_pc.build()
    pc_sp = out_dir.joinpath("pos_chart_cover.slab")
    pc_sp.write_bytes(b_pc.slab_bytes)
    pc_rp = out_dir.joinpath("pos_chart_cover_raw.json")
    pc_rp.write_text(
        json.dumps(
            {
                "magic": DC.MAGIC_CHART,
                "L": L_val,
                "domain": [[0, 1], [1, 1]],
                "charts": [[[0, 1], [3, 8]], [[2, 8], [5, 8]], [[4, 8], [7, 8]], [[6, 8], [8, 8]]],
                "slice_words": list(pos_chart_inp),
            },
            indent=2,
        ) + "\n",
        encoding="utf-8",
    )

    # 2. `ANTI-VAC-CONT-3a`: Gapped `ChartCover` ([0, 3/8] and [5/8, 1], gap delta_01 = -1/4 < 0)
    bad_charts = [
        (DC.dball_from_dyadic(L_val, 0, 0), DC.dball_from_dyadic(L_val, 3, -3)),
        (DC.dball_from_dyadic(L_val, 5, -3), DC.dball_from_dyadic(L_val, 8, -3)),
    ]
    bad_chart_prog = assemble_chart_cover_checker(L_val, len(bad_charts))
    bad_chart_inp = encode_chart_cover_slice(L_val, dom_lo, dom_hi, bad_charts)
    sb_bc = B.SlabBuilder()
    pr_bc = L.ModAPrelude(sb_bc, include_intz=False)
    _add_silvm_spec_items(
        sb_bc, pr_bc, bad_chart_prog, bad_chart_inp, 16, 4096,
        expect_accept=False, spec_name="Spec_ChartCover", thm_name="anti_vac_cont_3a_gapped_cover",
    )
    b_bc = sb_bc.build()
    bc_sp = out_dir.joinpath("anti_vac_cont_3a_chart_gap.slab")
    bc_sp.write_bytes(b_bc.slab_bytes)
    bc_rp = out_dir.joinpath("anti_vac_cont_3a_chart_gap_raw.json")
    bc_rp.write_text(
        json.dumps(
            {
                "id": "ANTI-VAC-CONT-3a",
                "magic": DC.MAGIC_CHART,
                "L": L_val,
                "domain": [[0, 1], [1, 1]],
                "charts": [[[0, 1], [3, 8]], [[5, 8], [8, 8]]],
                "slice_words": list(bad_chart_inp),
            },
            indent=2,
        ) + "\n",
        encoding="utf-8",
    )

    # 3. Positive `BanachRadiiCert` for f(x) = x^2 - 2 at x0 = 181/128, A = 45/128, r_star = 1/128 > 0
    x0 = DC.dball_from_dyadic(L_val, 181, -7)
    r_star = DC.dball_from_dyadic(L_val, 1, -7)
    a_inv = DC.dball_from_dyadic(L_val, 45, -7)
    two = DC.dball_from_int(L_val, 2)
    one = DC.dball_from_int(L_val, 1)
    # f(x0) = x0^2 - 2 = -255/16384 -> Y = |A * f(x0)| = 11475/2097152
    fx0 = DC.dball_sub(DC.dball_mul(x0, x0), two)
    y_b = DC.dball_mul(a_inv, DC.dball_neg(fx0))
    # Z0 = |1 - 2*A*x0| = 47/8192
    z0_b = DC.dball_sub(one, DC.dball_mul(two, DC.dball_mul(a_inv, x0)))
    # Z1 = 2*A = 45/64
    z1_b = DC.dball_mul(two, a_inv)
    # p(r*) = Z1 * r*^2 + (Z0 - 1) * r* + Y < 0
    p_r = DC.dball_add(
        DC.dball_add(
            DC.dball_mul(z1_b, DC.dball_mul(r_star, r_star)),
            DC.dball_mul(DC.dball_sub(z0_b, one), r_star),
        ),
        y_b,
    )
    assert DC.dball_lt_cert(p_r, DC.dball_from_int(L_val, 0)), "Positive Banach p(r*) must be < 0!"
    banach_prog = assemble_banach_radii_checker(L_val)
    pos_ban_inp = encode_banach_radii_slice(L_val, x0, r_star, y_b, z0_b, z1_b, p_r)
    sb_pb = B.SlabBuilder()
    pr_pb = L.ModAPrelude(sb_pb, include_intz=False)
    _add_silvm_spec_items(
        sb_pb, pr_pb, banach_prog, pos_ban_inp, DC.SILVM_ALU_MEM_WORDS, 65536,
        expect_accept=True, spec_name="Spec_BanachRadii", thm_name="pos_banach_radii_sqrt2",
    )
    b_pb = sb_pb.build()
    pb_sp = out_dir.joinpath("pos_banach_radii.slab")
    pb_sp.write_bytes(b_pb.slab_bytes)
    pb_rp = out_dir.joinpath("pos_banach_radii_raw.json")
    pb_rp.write_text(
        json.dumps(
            {
                "magic": DC.MAGIC_BANACH,
                "L": L_val,
                "x0_rat": [181, 128],
                "r_star_rat": [1, 128],
                "A_rat": [45, 128],
                "p_r_words": list(DC.pack_dball(p_r)),
                "slice_words": list(pos_ban_inp),
            },
            indent=2,
        ) + "\n",
        encoding="utf-8",
    )

    # 4. `ANTI-VAC-CONT-3b`: `BanachRadiiCert` with `r_star = 0` (`Y = 0, Z0 = 0, Z1 = 1, p(0) = 0`)
    zero_b = DC.dball_from_int(L_val, 0)
    bad_ban_inp = encode_banach_radii_slice(L_val, x0, zero_b, zero_b, zero_b, one, zero_b)
    sb_bb = B.SlabBuilder()
    pr_bb = L.ModAPrelude(sb_bb, include_intz=False)
    _add_silvm_spec_items(
        sb_bb, pr_bb, banach_prog, bad_ban_inp, DC.SILVM_ALU_MEM_WORDS, 65536,
        expect_accept=False, spec_name="Spec_BanachRadii", thm_name="anti_vac_cont_3b_banach_rstar_zero",
    )
    b_bb = sb_bb.build()
    bb_sp = out_dir.joinpath("anti_vac_cont_3b_banach_rstar.slab")
    bb_sp.write_bytes(b_bb.slab_bytes)
    bb_rp = out_dir.joinpath("anti_vac_cont_3b_banach_rstar_raw.json")
    bb_rp.write_text(
        json.dumps(
            {
                "id": "ANTI-VAC-CONT-3b",
                "magic": DC.MAGIC_BANACH,
                "L": L_val,
                "r_star_rat": [0, 1],
                "slice_words": list(bad_ban_inp),
            },
            indent=2,
        ) + "\n",
        encoding="utf-8",
    )

    # 5. Positive `TaylorZonoModel`: degree-4 `exp(x)` on `[-1/4, 1/4]` with genuine SilVM-0 Horner evaluator
    x_dom = DC.DBall(L=L_val, sign=0, trap=0, e_m=0, m=0, e_r=-2, r_m=1)  # [0 +/- 1/4]
    rem_b = DC.DBall(L=L_val, sign=0, trap=0, e_m=0, m=0, e_r=-9, r_m=1)  # [0 +/- 2^-9]
    coeffs = (
        DC.dball_from_rat(L_val, 1, 1),
        DC.dball_from_rat(L_val, 1, 1),
        DC.dball_from_rat(L_val, 1, 2),
        DC.dball_from_rat(L_val, 1, 6),
        DC.dball_from_rat(L_val, 1, 24),
    )
    tm = DC.TaylorZonoModel(L=L_val, coeffs=coeffs, rem_bound=rem_b)
    eval_out = tm.eval_poly(x_dom)
    assert eval_out.trap == 0 and DC.dball_lt_cert(zero_b, eval_out) and DC.dball_lt_cert(eval_out, two)
    tz_prog = assemble_taylor_zono_checker(L_val, 4)
    tz_inp = encode_taylor_zono_slice(L_val, x_dom, rem_b, coeffs, eval_out)
    sb_tz = B.SlabBuilder()
    pr_tz = L.ModAPrelude(sb_tz, include_intz=False)
    _add_silvm_spec_items(
        sb_tz, pr_tz, tz_prog, tz_inp, DC.SILVM_ALU_MEM_WORDS, 65536,
        expect_accept=True, spec_name="Spec_TaylorZono", thm_name="pos_taylor_zono_exp_quarter",
    )
    b_tz = sb_tz.build()
    tz_sp = out_dir.joinpath("pos_taylor_zono.slab")
    tz_sp.write_bytes(b_tz.slab_bytes)
    tz_rp = out_dir.joinpath("pos_taylor_zono_raw.json")
    tz_rp.write_text(
        json.dumps(
            {
                "magic": DC.MAGIC_TAYLOR,
                "L": L_val,
                "deg": 4,
                "coeffs_rat": [[1, 1], [1, 1], [1, 2], [1, 6], [1, 24]],
                "x_words": list(DC.pack_dball(x_dom)),
                "rem_words": list(DC.pack_dball(rem_b)),
                "eval_out_words": list(DC.pack_dball(eval_out)),
                "slice_words": list(tz_inp),
            },
            indent=2,
        ) + "\n",
        encoding="utf-8",
    )

    return {
        "pos_chart_cover": {"slab_path": str(pc_sp), "raw_path": str(pc_rp), "merkle_root": b_pc.content_merkle_root.hex()},
        "anti_vac_cont_3a": {"id": "ANTI-VAC-CONT-3a", "slab_path": str(bc_sp), "raw_path": str(bc_rp), "merkle_root": b_bc.content_merkle_root.hex()},
        "pos_banach_radii": {"slab_path": str(pb_sp), "raw_path": str(pb_rp), "merkle_root": b_pb.content_merkle_root.hex()},
        "anti_vac_cont_3b": {"id": "ANTI-VAC-CONT-3b", "slab_path": str(bb_sp), "raw_path": str(bb_rp), "merkle_root": b_bb.content_merkle_root.hex()},
        "pos_taylor_zono": {"slab_path": str(tz_sp), "raw_path": str(tz_rp), "merkle_root": b_tz.content_merkle_root.hex()},
    }


# ---------------------------------------------------------------------------
# Live Semantic Mutant Builders (`SM-14`, `SM-15`, `SM-16`) — Pass Ring-2 C99==Rust!
# ---------------------------------------------------------------------------

def emit_semantic_mutant_slab(mutant_id: str, out_path: Path) -> Dict[str, Any]:
    """Emit a real temporary `.slab` for `SM-14`, `SM-15`, or `SM-16` that PASSES Ring-2 `C99 == Rust`."""
    L_val = 4
    sb = B.SlabBuilder()
    pr = L.ModAPrelude(sb, include_intz=False)

    if mutant_id == "SM-14":
        # Omit +1 ULP sticky bit at d >= 64*L -> falsely certifies `1 + 2^{-600} <= 1` in Ring-2!
        one = DC.dball_from_int(L_val, 1)
        eps = DC.dball_from_dyadic(L_val, 1, -600)
        prog_w = DC.assemble_dball_add_sub_prog(L_val, omit_sticky_mutant=True)
        inp_w = DC.encode_dball_op_slice(
            DC.OP_DBALL_ADD_LE_CERT, L_val, DC.pack_dball(one), DC.pack_dball(eps), DC.pack_dball(one)
        )
        r0, out_w, _ = DC.run_silvm_dball_op(
            DC.OP_DBALL_ADD_LE_CERT, L_val, DC.pack_dball(one), DC.pack_dball(eps), DC.pack_dball(one), omit_sticky_mutant=True
        )
        assert r0 == 1
        _add_silvm_spec_items(
            sb, pr, prog_w, inp_w, DC.SILVM_DBALL_MEM_WORDS, 8192,
            expect_accept=True, spec_name="Spec_SM14_Mutant", thm_name="sm14_false_le_cert",
        )
        built = sb.build()
        out_path.write_bytes(built.slab_bytes)
        return {
            "mutant_id": "SM-14",
            "slab_path": str(out_path),
            "L": L_val,
            "a_words": list(DC.pack_dball(one)),
            "b_words": list(DC.pack_dball(eps)),
            "mutant_out_words": list(out_w),
            "mutant_r0": r0,
        }

    if mutant_id == "SM-15":
        # Omit i30 sign-extension on e_r AND drop trap=1 propagation -> falsely accepts trapped/neg-exp add in Ring-2!
        a_trapped = DC.dball_trapped(L_val)
        b_neg_er = DC.DBall(L=L_val, sign=0, trap=0, e_m=0, m=1, e_r=-10, r_m=1)
        prog_w = DC.assemble_dball_add_sub_prog(
            L_val, omit_i30_signext_mutant=True, omit_trap_prop_mutant=True
        )
        inp_w = DC.encode_dball_op_slice(
            DC.OP_DBALL_ADD, L_val, DC.pack_dball(a_trapped), DC.pack_dball(b_neg_er)
        )
        r0, out_w, _ = DC.run_silvm_dball_op(
            DC.OP_DBALL_ADD,
            L_val,
            DC.pack_dball(a_trapped),
            DC.pack_dball(b_neg_er),
            omit_i30_signext_mutant=True,
            omit_trap_prop_mutant=True,
        )
        assert r0 == 1  # Falsely claims non-trapped valid result!
        _add_silvm_spec_items(
            sb, pr, prog_w, inp_w, DC.SILVM_DBALL_MEM_WORDS, 8192,
            expect_accept=True, spec_name="Spec_SM15_Mutant", thm_name="sm15_false_trap_i30_ok",
        )
        built = sb.build()
        out_path.write_bytes(built.slab_bytes)
        return {
            "mutant_id": "SM-15",
            "slab_path": str(out_path),
            "L": L_val,
            "a_words": list(DC.pack_dball(a_trapped)),
            "b_words": list(DC.pack_dball(b_neg_er)),
            "mutant_out_words": list(out_w),
            "mutant_r0": r0,
        }

    if mutant_id == "SM-16":
        # Allow gapped ChartCover (delta_01 = -1/4 < 0) AND BanachRadiiCert r_star = 0 in Ring-2!
        dom_lo = DC.dball_from_int(L_val, 0)
        dom_hi = DC.dball_from_int(L_val, 1)
        bad_charts = [
            (DC.dball_from_dyadic(L_val, 0, 0), DC.dball_from_dyadic(L_val, 3, -3)),
            (DC.dball_from_dyadic(L_val, 5, -3), DC.dball_from_dyadic(L_val, 8, -3)),
        ]
        mut_chart_prog = assemble_chart_cover_checker(L_val, len(bad_charts), allow_gap_mutant=True)
        bad_chart_inp = encode_chart_cover_slice(L_val, dom_lo, dom_hi, bad_charts)
        _add_silvm_spec_items(
            sb, pr, mut_chart_prog, bad_chart_inp, 16, 4096,
            expect_accept=True, spec_name="Spec_SM16_Chart", thm_name="sm16_false_gapped_cover",
        )
        x0 = DC.dball_from_dyadic(L_val, 181, -7)
        z0 = DC.dball_from_int(L_val, 0)
        one = DC.dball_from_int(L_val, 1)
        mut_ban_prog = assemble_banach_radii_checker(L_val, allow_nonpos_rstar_mutant=True)
        bad_ban_inp = encode_banach_radii_slice(L_val, x0, z0, z0, z0, one, z0)
        _add_silvm_spec_items(
            sb, pr, mut_ban_prog, bad_ban_inp, DC.SILVM_ALU_MEM_WORDS, 65536,
            expect_accept=True, spec_name="Spec_SM16_Banach", thm_name="sm16_false_rstar_zero",
        )
        built = sb.build()
        out_path.write_bytes(built.slab_bytes)
        return {
            "mutant_id": "SM-16",
            "slab_path": str(out_path),
            "L": L_val,
            "chart_slice_words": list(bad_chart_inp),
            "banach_slice_words": list(bad_ban_inp),
        }

    raise ValueError(f"Unknown mutant_id: {mutant_id}")


def _verify_c99_rust(slab_path: Path) -> str:
    nonce = os.urandom(16).hex()
    ra = subprocess.run([str(C99_BIN), "verify", str(slab_path), "--nonce", nonce], capture_output=True, text=True, check=False)
    rb = subprocess.run([str(RUST_BIN), "verify", str(slab_path), "--nonce", nonce], capture_output=True, text=True, check=False)
    assert ra.returncode == 0, f"{slab_path.name} C99 failed: {ra.stdout} {ra.stderr}"
    assert rb.returncode == 0, f"{slab_path.name} Rust failed: {rb.stdout} {rb.stderr}"
    assert ra.stdout.strip() == rb.stdout.strip(), f"{slab_path.name} parity mismatch"
    return ra.stdout.strip()


def _self_test() -> int:
    with tempfile.TemporaryDirectory(prefix="cont_cert_test_") as td:
        tdir = Path(td)
        c2 = build_anti_vac_cont_2_slabs(tdir)
        for rec in c2:
            out = _verify_c99_rust(Path(rec["slab_path"]))
            print(f"  {rec['id']}: {out}")
        c3 = build_cont_3_and_positive_slabs(tdir)
        for k, rec in c3.items():
            out = _verify_c99_rust(Path(rec["slab_path"]))
            print(f"  {k}: {out}")
        for mid in ("SM-14", "SM-15", "SM-16"):
            mp = tdir.joinpath(f"{mid.lower()}.slab")
            emit_semantic_mutant_slab(mid, mp)
            out = _verify_c99_rust(mp)
            print(f"  mutant {mid} (passes Ring-2 before oracle kill): {out}")
    print("continuum_cert self-test PASS (ANTI-VAC-CONT-2 L=1..8, CONT-3a/b, 3 positives, SM-14..16)")
    return 0


def main(argv: Sequence[str]) -> int:
    if len(argv) >= 3 and argv[0] == "--emit-mutant":
        res = emit_semantic_mutant_slab(argv[1], Path(argv[2]))
        sys.stdout.write(json.dumps(res))
        return 0
    return _self_test()


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
