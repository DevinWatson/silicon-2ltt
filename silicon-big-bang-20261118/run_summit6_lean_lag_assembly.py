"""Summit 6 -- Zero-Dependency In-Lean Certified Barner-Weil Explicit-Formula Lag Assembler
(`lean/Summit6CertifiedLagAssemblyVerify.lean` & `run_summit6_lean_lag_assembly.py`).

Closes the Python lag-assembly trust boundary inside the zero-dependency Lean 4 kernel
(importing ONLY `BigBangScratchVerify` and `Frontier3LDLTCheckerVerify`, zero Mathlib,
zero built-in `Nat`/`Int`/`Float`, zero `sorry`/custom `axiom`, `propext`-only / `0`-axiom):
  1. Universal interval containment (`BS6Iv := BSignPair x BSignPair`, `BS6InIv`, `BS6RatInIv`)
     and soundness theorems (`bs6_iv_add_sound`, `bs6_iv_sub_sound`, `bs6_iv_neg_sound`,
     `bs6_iv_scale_nonneg_sound`, `bs6_iv_mul_nonneg_sound`, `bs6_iv_mul_nonneg_scaled_sound`,
     `bs6_rat_floor_ceil_chk_sound`, `bs6_isqrt_bracket_sound`, `bs6_inv_sqrt_bracket_sound`,
     `bs6_alt_series_bracket_sound`, `bs6_geom_series_pos_bracket_sound`).
  2. Executable pure-`BBin`/`BSignPair` series & prime-sum evaluators inside Lean 4 (`S_int = 2^32`,
     outward-rounded to `S = 2^24` for the assembled `[Lo_Lean, Hi_Lean]` boxes):
       - trial-division prime-power (von Mangoldt) table up to `n <= 16` (`bs6_pp_table_ok := rfl`),
       - cleared-denominator inverse square roots `p^{-m/2}` (`bs6_invsqrt_table_ok := rfl`),
       - `ln 2`, `ln p`, Machin `pi`, `ln pi`, Euler-Mascheroni `gamma`, Gauss `psi(1/4 + a/2)`,
       - Hurwitz `S_3(a), S_4(a)` Euler-Maclaurin brackets with `S_4(0) + S_4(1) = pi^4 / 6`
         overlap (`bs6_hur_pi4_ok := rfl`),
       - geometric Laplace tables `Z[a][s]` with `y^4 <= 2/3` (`bs6_Zratio_h4_ok`, `bs6_Zratio_h3_ok`),
       - executable primitive Dirichlet characters `chi_{-3}, chi_{-4}, chi_5` (`bs6_chi_*_valid := rfl`),
       - cubic cardinal B-spline weights & support-closure proofs (`bs6_support_h4n4_ok := rfl`,
         `bs6_support_h3n6_ok := rfl`: `0` omitted prime powers in support!).
  3. End-to-end pure-Lean Barner-Weil assembly -> strict positive-definiteness theorems
     (`bs6_chi4_in_lean_assembled_weil_pd`, `bs6_chi3_in_lean_assembled_weil_pd`,
     `bs6_chi5_in_lean_assembled_weil_pd` at `h = 1/4, N = 4`, plus `6x6` counterparts at `h = 1/3, N = 6`),
     whose theorem statements refer directly to `bs6_assemble_barner_weil_lo` and
     `bs6_assemble_barner_weil_hi` computed inside Lean 4 (zero Python lag matrix literals in statements).
  4. Independent Python `464`-bit (`S1024`, `2^-464` backed by `2^-512` exact integer arithmetic)
     cross-verification asserting `100%` containment across all `156` assembled matrix entries
     and all `16` in-Lean transcendental intervals (`0` mismatches, `0` floats anywhere).

Mandatory Scope & Paper-Inputs Note (`AGENTS.md`):
  Fixed-width / bounded-support Weil or Dirichlet quadratic-form positivity says NOTHING about
  the zeros of `zeta(s)` or `L(s, chi)` over `Q`; positive definiteness at each fixed width is a
  consequence of GRH, not evidence or a route toward proving RH or GRH. Literature inputs stay on
  `paper_inputs` (Weil 1952; Barner 1981; Euler-Maclaurin remainder sign theorem for completely
  monotone summands; Gauss quarter-integer digamma theorem; Machin arctangent formula).
"""

from __future__ import annotations

import hashlib
import io
import json
import math
import os
import re
import subprocess
import sys
import tempfile
import time
import tokenize
from fractions import Fraction
from pathlib import Path
from typing import Any, Callable, Dict, List, Tuple

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import run_summit4_real_barner_weil_gershgorin as s4_ref  # read-only 512-bit reference primitives

LEAN_FILE = HERE / "lean" / "Summit6CertifiedLagAssemblyVerify.lean"
RECEIPT_PATH = HERE / "evidence" / "summit6_lean_lag_assembly_receipt.json"
BIN_DIR = Path(r"E:\silicon-big-bang-20261118\bin")
OLEAN_OUT_DIR = BIN_DIR
OLEAN_435_DIR = Path(r"E:\silicon-big-bang-20261118\olean435")

ELAN_BIN = Path.home() / ".elan" / "bin"
LEAN_EXE = ELAN_BIN / "lean.exe"
LEANCHECKER_EXE = ELAN_BIN / "leanchecker.exe"

SH_512 = 512
ONE_512 = 1 << SH_512
SH_464 = 464
DOWN_512_TO_464 = SH_512 - SH_464


def cdiv(a: int, b: int) -> int:
    return -((-a) // b)


def strip_lean_comments(src: str) -> str:
    out: List[str] = []
    depth = 0
    i = 0
    n = len(src)
    while i < n:
        if src.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if depth > 0 and src.startswith("-/", i):
            depth -= 1
            i += 2
            continue
        if depth == 0:
            out.append(src[i])
        i += 1
    return re.sub(r"--[^\n]*", "", "".join(out))


# ---------------------------------------------------------------------------
# Independent 512-bit -> 464-bit (`S1024`) True Barner-Weil Reference Evaluator
# ---------------------------------------------------------------------------
def b3_exact_frac(d: int) -> Fraction:
    u = abs(Fraction(d))
    if u >= 2:
        return Fraction(0)
    if u >= 1:
        return (2 - u) ** 3 / 6
    return Fraction(2, 3) - u * u + u ** 3 / 2


def arch_laplace_data_exact(d: int, h_den: int) -> Tuple[Fraction, Fraction, Fraction, Dict[int, Fraction]]:
    hf = Fraction(h_den)
    ck = [Fraction((-1) ** k * math.comb(4, k), 6) for k in range(5)]
    p_mom = {1: Fraction(0), 2: Fraction(0), 3: Fraction(0), 4: Fraction(0)}
    geo: Dict[int, Fraction] = {}
    for sign in (1, -1):
        for k in range(5):
            s = sign * d - 2 + k
            cf = ck[k] * hf * hf / 2
            if s >= 1:
                geo[s] = geo.get(s, Fraction(0)) + cf * 6
            else:
                aa = Fraction(-s) / hf
                for r in range(4):
                    p_mom[r + 1] += cf * math.comb(3, r) * (aa ** (3 - r)) * math.factorial(r)
    g0 = b3_exact_frac(d) / hf
    assert p_mom[1] == g0 and p_mom[2] == 0
    return g0, p_mom[3], p_mom[4], geo


def chi_m3(n: int) -> int:
    return (0, 1, -1)[n % 3]


def chi_m4(n: int) -> int:
    return 0 if n % 2 == 0 else (1 if n % 4 == 1 else -1)


def chi_5(n: int) -> int:
    return (0, 1, -1, -1, 1)[n % 5]


FAMILIES_REF: Dict[str, Tuple[int, int, Callable[[int], int]]] = {
    "m4": (4, 1, chi_m4),
    "m3": (3, 1, chi_m3),
    "5": (5, 0, chi_5),
}


def build_reference_464(h_den: int, dim: int, nref_pp: int = 512) -> Tuple[Dict[str, List[Tuple[int, int]]], Dict[str, Tuple[int, int]], Dict[str, Any]]:
    """Independent 512-bit exact interval assembly, rounded outward to 464-bit (`2^-464`)."""
    assert s4_ref.ln_int_iv(nref_pp + 1)[0] * h_den >= (dim + 1) * ONE_512
    y_iv = s4_ref.exp_series_iv(Fraction(1, 2 * h_den), True)
    assert s4_ref.iv_pow(y_iv, 4)[1] * 7 < 6 * ONE_512
    m0 = 800 * h_den
    ep: List[Tuple[int, int]] = [(ONE_512, ONE_512)]
    for _ in range(m0):
        ep.append(s4_ref.iv_mul(ep[-1], y_iv))
    tail_hi = 7 * ep[m0][1]
    z_tab: Dict[int, Dict[int, Tuple[int, int]]] = {0: {}, 1: {}}
    for a in (0, 1):
        c = 1 + 2 * a
        for s in range(1, dim + 2):
            lo = 0
            hi = 0
            n = 0
            while (4 * n + c) * s <= m0:
                u = 4 * n + c
                u4 = u ** 4
                e0, e1 = ep[u * s]
                lo += e0 // u4
                hi += cdiv(e1, u4)
                n += 1
            z_tab[a][s] = (lo, hi + tail_hi + 1)

    two_s = 2 * ONE_512

    def b3f(w: int) -> int:
        if w >= two_s:
            return 0
        if w >= ONE_512:
            return ((two_s - w) ** 3) // (6 * ONE_512 * ONE_512)
        return (4 * (ONE_512 ** 3) - 6 * ONE_512 * w * w + 3 * (w ** 3)) // (6 * ONE_512 * ONE_512)

    def b3c(w: int) -> int:
        if w >= two_s:
            return 0
        if w >= ONE_512:
            return cdiv((two_s - w) ** 3, 6 * ONE_512 * ONE_512)
        return cdiv(4 * (ONE_512 ** 3) - 6 * ONE_512 * w * w + 3 * (w ** 3), 6 * ONE_512 * ONE_512)

    pp_acc: Dict[str, List[List[int]]] = {k: [[0, 0] for _ in range(dim)] for k in FAMILIES_REF}
    n_pp = 0
    for p in s4_ref.sieve(nref_pp):
        lnp = s4_ref.ln_int_iv(p)
        pk = p
        e = 1
        while pk <= nref_pp:
            n_pp += 1
            u0 = h_den * e * lnp[0]
            u1 = h_den * e * lnp[1]
            r0 = math.isqrt(pk << (2 * SH_512))
            r1 = r0 if r0 * r0 == (pk << (2 * SH_512)) else r0 + 1
            isq = ((ONE_512 * ONE_512) // r1, cdiv(ONE_512 * ONE_512, r0))
            base = s4_ref.iv_mul(lnp, isq)
            for d in range(dim):
                v0 = u0 - d * ONE_512
                v1 = u1 - d * ONE_512
                if v0 >= two_s or v1 <= -two_s:
                    continue
                av0, av1 = abs(v0), abs(v1)
                w1 = max(av0, av1)
                w0 = 0 if v0 <= 0 <= v1 else min(av0, av1)
                t = s4_ref.iv_mul(base, (b3f(w1), b3c(w0)))
                t = (t[0] // h_den, cdiv(t[1], h_den))
                for k_nm, (_, _, chi_fn) in FAMILIES_REF.items():
                    cv = chi_fn(pk)
                    if cv == 1:
                        pp_acc[k_nm][d][0] += t[0]
                        pp_acc[k_nm][d][1] += t[1]
                    elif cv == -1:
                        pp_acc[k_nm][d][0] -= t[1]
                        pp_acc[k_nm][d][1] -= t[0]
            pk *= p
            e += 1

    s3 = {a: s4_ref.hurwitz_iv(3, a) for a in (0, 1)}
    s4 = {a: s4_ref.hurwitz_iv(4, a) for a in (0, 1)}
    lnpi = s4_ref.ln_pi_iv()
    lags_464: Dict[str, List[Tuple[int, int]]] = {}
    max_w_464 = 0
    for k_nm, (q, a, _) in FAMILIES_REF.items():
        cond = s4_ref.iv_sub(s4_ref.ln_int_iv(q), lnpi)
        psi = s4_ref.psi_quarter_iv(a)
        lst: List[Tuple[int, int]] = []
        for d in range(dim):
            g0, p3, p4, geo = arch_laplace_data_exact(d, h_den)
            accz = (0, 0)
            if p3 != 0:
                accz = s4_ref.iv_add(accz, s4_ref.iv_mulfr(s3[a], p3))
            if p4 != 0:
                accz = s4_ref.iv_add(accz, s4_ref.iv_mulfr(s4[a], p4))
            for s, cf in geo.items():
                accz = s4_ref.iv_add(accz, s4_ref.iv_mulfr(z_tab[a][s], 16 * cf))
            w = s4_ref.iv_sub(s4_ref.iv_mulfr(psi, g0), (2 * accz[0], 2 * accz[1]))
            if g0 != 0:
                w = s4_ref.iv_add(w, s4_ref.iv_mulfr(cond, g0))
            w = s4_ref.iv_sub(w, (pp_acc[k_nm][d][0], pp_acc[k_nm][d][1]))
            w464 = (w[0] >> DOWN_512_TO_464, cdiv(w[1], 1 << DOWN_512_TO_464))
            max_w_464 = max(max_w_464, w464[1] - w464[0])
            lst.append(w464)
        lags_464[k_nm] = lst

    def to464(iv: Tuple[int, int]) -> Tuple[int, int]:
        return iv[0] >> DOWN_512_TO_464, cdiv(iv[1], 1 << DOWN_512_TO_464)

    consts_464: Dict[str, Tuple[int, int]] = {
        "ln2": to464(s4_ref.LN2),
        "pi": to464(s4_ref.PI),
        "lnpi": to464(lnpi),
        "gamma": to464(s4_ref.GAMMA),
        "ln3": to464(s4_ref.ln_int_iv(3)),
        "ln5": to464(s4_ref.ln_int_iv(5)),
        "ln7": to464(s4_ref.ln_int_iv(7)),
        "ln11": to464(s4_ref.ln_int_iv(11)),
        "ln13": to464(s4_ref.ln_int_iv(13)),
        "ln17": to464(s4_ref.ln_int_iv(17)),
        "psi0": to464(s4_ref.psi_quarter_iv(0)),
        "psi1": to464(s4_ref.psi_quarter_iv(1)),
        "S3a0": to464(s3[0]),
        "S3a1": to464(s3[1]),
        "S4a0": to464(s4[0]),
        "S4a1": to464(s4[1]),
        f"y{h_den}": to464(y_iv),
    }
    return lags_464, consts_464, {"nref_pp": nref_pp, "n_prime_powers_evaluated": n_pp, "max_ref_width_ulps_2p464": max_w_464}


# ---------------------------------------------------------------------------
# Lean Extraction Harness (evaluates `bs6_assemble_barner_weil_lo/hi` directly in Lean)
# ---------------------------------------------------------------------------
EXTRACT_LEAN_SRC = """import Summit6CertifiedLagAssemblyVerify
open SiliconBigBang

def bposChars : BPos → List Char
  | BPos.one => ['1']
  | BPos.x0 p => bposChars p ++ ['0']
  | BPos.x1 p => bposChars p ++ ['1']

def bbinStr : BBin → String
  | BBin.zero => "0"
  | BBin.pos p => String.ofList (bposChars p)

def spStr (z : BSignPair) : String :=
  match bs6_norm z with
  | ⟨p, BBin.zero⟩ => "+" ++ bbinStr p
  | ⟨_, q⟩ => "-" ++ bbinStr q

def ivStr (a : BS6Iv) : String := spStr a.1 ++ " " ++ spStr a.2

def prConst (nm : String) (a : BS6Iv) : IO Unit :=
  IO.println ("CONST " ++ nm ++ " " ++ ivStr a)

def prMatRows (nm : String) : Nat → Nat → BVec → IO Unit
  | _, _, BVec.vnil => pure ()
  | r, c, BVec.vcons v vs => do
      IO.println ("MAT " ++ nm ++ " " ++ toString r ++ " " ++ toString c ++ " " ++ spStr v)
      prMatRows nm r (c + 1) vs

def prMat (nm : String) : Nat → BMat → IO Unit
  | _, BMat.mnil => pure ()
  | r, BMat.mcons row rows => do
      prMatRows nm r 0 row
      prMat nm (r + 1) rows

def prPP : BS6PPList → IO Unit
  | BS6PPList.nil => pure ()
  | BS6PPList.cons n p e rest => do
      IO.println ("PP " ++ bbinStr n ++ " " ++ bbinStr p ++ " " ++ bbinStr e ++ " " ++ ivStr (bs6_invsqrt_iv n))
      prPP rest

#eval do
  IO.println ("SCALE_OUT " ++ bbinStr bs6_K)
  IO.println ("SCALE_INT " ++ bbinStr bs6_Kint)
  prConst "ln2" bs6_ln2
  prConst "pi" bs6_pi
  prConst "lnpi" bs6_lnpi
  prConst "gamma" bs6_gamma
  prConst "ln3" (bs6_ln_int bs6_c3)
  prConst "ln5" (bs6_ln_int bs6_c5)
  prConst "ln7" (bs6_ln_int bs6_c7)
  prConst "ln11" (bs6_ln_int bs6_c11)
  prConst "ln13" (bs6_ln_int bs6_c13)
  prConst "ln17" (bs6_ln_int bs6_c17)
  prConst "psi0" (bs6_psi BBit.b0)
  prConst "psi1" (bs6_psi BBit.b1)
  prConst "S3a0" (bs6_hurwitz (bs6_bu_of bs6_c3) BBit.b0)
  prConst "S3a1" (bs6_hurwitz (bs6_bu_of bs6_c3) BBit.b1)
  prConst "S4a0" (bs6_hurwitz (bs6_bu_of bs6_c4) BBit.b0)
  prConst "S4a1" (bs6_hurwitz (bs6_bu_of bs6_c4) BBit.b1)
  prConst "y4" (bs6_y bs6_c4)
  prConst "y3" (bs6_y bs6_c3)
  prPP bs6_pp_table
  prMat "h4n4_m4_lo" 0 (bs6_assemble_barner_weil_lo bs6_c4 bs6_c4 bs6_fam_m4)
  prMat "h4n4_m4_hi" 0 (bs6_assemble_barner_weil_hi bs6_c4 bs6_c4 bs6_fam_m4)
  prMat "h4n4_m3_lo" 0 (bs6_assemble_barner_weil_lo bs6_c4 bs6_c4 bs6_fam_m3)
  prMat "h4n4_m3_hi" 0 (bs6_assemble_barner_weil_hi bs6_c4 bs6_c4 bs6_fam_m3)
  prMat "h4n4_5_lo"  0 (bs6_assemble_barner_weil_lo bs6_c4 bs6_c4 bs6_fam_5)
  prMat "h4n4_5_hi"  0 (bs6_assemble_barner_weil_hi bs6_c4 bs6_c4 bs6_fam_5)
  prMat "h3n6_m4_lo" 0 (bs6_assemble_barner_weil_lo bs6_c3 bs6_c6 bs6_fam_m4)
  prMat "h3n6_m4_hi" 0 (bs6_assemble_barner_weil_hi bs6_c3 bs6_c6 bs6_fam_m4)
  prMat "h3n6_m3_lo" 0 (bs6_assemble_barner_weil_lo bs6_c3 bs6_c6 bs6_fam_m3)
  prMat "h3n6_m3_hi" 0 (bs6_assemble_barner_weil_hi bs6_c3 bs6_c6 bs6_fam_m3)
  prMat "h3n6_5_lo"  0 (bs6_assemble_barner_weil_lo bs6_c3 bs6_c6 bs6_fam_5)
  prMat "h3n6_5_hi"  0 (bs6_assemble_barner_weil_hi bs6_c3 bs6_c6 bs6_fam_5)
  let badLo := BMat.mcons (BVec.vcons (bsign_neg bs6_Ssp) BVec.vnil) BMat.mnil
  let badHi := BMat.mcons (BVec.vcons bs6_Ssp BVec.vnil) BMat.mnil
  let badChk := bs6_cert_chk badLo badHi s6_h4n4_m4_M s6_h4n4_m4_E s6_h4n4_m4_SL s6_h4n4_m4_SH s6_h4n4_m4_d s6_h4n4_m4_h s6_h4n4_m4_mu s6_h4n4_m4_rows
  IO.println ("NEG_CTRL " ++ (match badChk with | BBit.b0 => "REJECTED_B0" | BBit.b1 => "UNEXPECTED_B1"))
"""


def parse_bin_signed(tok: str) -> int:
    sign = -1 if tok[0] == "-" else 1
    return sign * int(tok[1:], 2)


def extract_lean_declarations(clean_src: str) -> Tuple[List[str], List[str]]:
    pat = re.compile(
        r"^\s*(?:(namespace|end)\s+([A-Za-z0-9_.]+)|(theorem|def|abbrev|structure|inductive)\s+([A-Za-z0-9_']+)\b)",
        flags=re.MULTILINE,
    )
    ns: List[str] = []
    decls: List[str] = []
    thms: List[str] = []
    for m in pat.finditer(clean_src):
        ns_kw, ns_nm, kind, nm = m.group(1), m.group(2), m.group(3), m.group(4)
        if ns_kw == "namespace":
            ns.extend(ns_nm.split("."))
        elif ns_kw == "end":
            parts = ns_nm.split(".")
            if ns[-len(parts) :] == parts:
                del ns[-len(parts) :]
        else:
            full = ".".join(ns + [nm]) if ns else nm
            decls.append(full)
            if kind == "theorem":
                thms.append(full)
    return decls, thms


def audit_python_source_zero_floats(py_path: Path) -> Dict[str, Any]:
    raw = py_path.read_text(encoding="utf-8")
    float_tokens = 0
    for tok in tokenize.generate_tokens(io.StringIO(raw).readline):
        if tok.type == tokenize.NUMBER and ("." in tok.string or "e" in tok.string.lower()):
            float_tokens += 1
    banned_hits = {
        kw: len(re.findall(pat, strip_lean_comments(raw)))
        for kw, pat in (
            ("np_float", r"np\.float"),
            ("float_call", r"\bfloat\s*\("),
            ("double_kw", r"\bc_double\b"),
        )
    }
    assert float_tokens == 0 and all(v == 0 for v in banned_hits.values()), (float_tokens, banned_hits)
    return {"numeric_float_literal_tokens": float_tokens, "banned_float_patterns": banned_hits}


def reject_json_float(val: str) -> Any:
    raise AssertionError(f"Forbidden float token in receipt JSON: {val}")


def find_tc435_dir() -> Path | None:
    tc_root = Path.home() / ".elan" / "toolchains"
    if not tc_root.exists():
        return None
    for d in sorted(tc_root.iterdir()):
        if "35" in d.name and (d / "bin" / "lean.exe").exists():
            return d / "bin"
    return None


def main() -> None:
    t0_ns = time.perf_counter_ns()
    assert LEAN_FILE.exists(), f"Missing {LEAN_FILE}"
    py_float_audit = audit_python_source_zero_floats(Path(__file__).resolve())

    # 1. Static source audit of `lean/Summit6CertifiedLagAssemblyVerify.lean`
    lean_src = LEAN_FILE.read_text(encoding="utf-8")
    lean_bytes = len(lean_src.encode("utf-8"))
    assert lean_bytes < 600_000, f"Lean file exceeds 600 KB cap: {lean_bytes}"
    lean_sha256 = hashlib.sha256(lean_src.encode("utf-8")).hexdigest()
    clean_lean = strip_lean_comments(lean_src)
    imports = re.findall(r"^import\s+(\S+)", clean_lean, flags=re.MULTILINE)
    assert imports == ["BigBangScratchVerify", "Frontier3LDLTCheckerVerify"], f"Unexpected imports: {imports}"

    forbidden_tokens = (
        "sorry",
        "axiom",
        "Mathlib",
        "Nat.",
        "Int.",
        "Classical",
        "Quot.sound",
        "decide",
        "native_decide",
        "ofReduceBool",
        "_sparseCasesOn",
    )
    forbidden_counts = {tok: len(re.findall(re.escape(tok), clean_lean)) for tok in forbidden_tokens}
    assert all(v == 0 for v in forbidden_counts.values()), f"Forbidden tokens found: {forbidden_counts}"

    all_decls, all_thms = extract_lean_declarations(clean_lean)
    required_thms = [
        "SiliconBigBang.bs6_iv_add_sound",
        "SiliconBigBang.bs6_iv_sub_sound",
        "SiliconBigBang.bs6_iv_neg_sound",
        "SiliconBigBang.bs6_iv_scale_nonneg_sound",
        "SiliconBigBang.bs6_iv_mul_nonneg_sound",
        "SiliconBigBang.bs6_iv_mul_nonneg_scaled_sound",
        "SiliconBigBang.bs6_rat_floor_ceil_chk_sound",
        "SiliconBigBang.bs6_isqrt_bracket_sound",
        "SiliconBigBang.bs6_inv_sqrt_bracket_sound",
        "SiliconBigBang.bs6_alt_series_bracket_sound",
        "SiliconBigBang.bs6_geom_series_pos_bracket_sound",
        "SiliconBigBang.bs6_pp_table_ok",
        "SiliconBigBang.bs6_invsqrt_table_ok",
        "SiliconBigBang.bs6_chi_m3_valid",
        "SiliconBigBang.bs6_chi_m4_valid",
        "SiliconBigBang.bs6_chi_5_valid",
        "SiliconBigBang.bs6_hur_pi4_ok",
        "SiliconBigBang.bs6_support_h4n4_ok",
        "SiliconBigBang.bs6_support_h3n6_ok",
        "SiliconBigBang.bs6_interval_gram_bridge_cert",
        "SiliconBigBang.bs6_chi4_in_lean_assembled_weil_pd",
        "SiliconBigBang.bs6_chi3_in_lean_assembled_weil_pd",
        "SiliconBigBang.bs6_chi5_in_lean_assembled_weil_pd",
        "SiliconBigBang.bs6_chi4_n6_in_lean_assembled_weil_pd",
        "SiliconBigBang.bs6_chi3_n6_in_lean_assembled_weil_pd",
        "SiliconBigBang.bs6_chi5_n6_in_lean_assembled_weil_pd",
    ]
    for rt in required_thms:
        assert rt in all_thms, f"Missing required theorem: {rt}"

    # 2. Compile `Summit6CertifiedLagAssemblyVerify.lean` into `BIN_DIR` + `leanchecker`
    OLEAN_OUT_DIR.mkdir(parents=True, exist_ok=True)
    olean_target = OLEAN_OUT_DIR / "Summit6CertifiedLagAssemblyVerify.olean"
    if olean_target.exists():
        olean_target.unlink()
    env_main = dict(os.environ)
    env_main["LEAN_NUM_THREADS"] = "1"
    env_main["LEAN_PATH"] = str(BIN_DIR)

    t_comp_ns = time.perf_counter_ns()
    rc_comp = subprocess.run(
        [str(LEAN_EXE), str(LEAN_FILE), "-o", str(olean_target)],
        env=env_main,
        cwd=str(LEAN_FILE.parent),
        capture_output=True,
        text=True,
    )
    comp_ms = int((time.perf_counter_ns() - t_comp_ns) // 1_000_000)
    comp_diag = (rc_comp.stdout + rc_comp.stderr).strip()
    assert rc_comp.returncode == 0 and len(comp_diag) == 0, f"Lean compile failed/warned:\n{comp_diag}"
    assert olean_target.exists() and olean_target.stat().st_size > 0

    rc_chk = subprocess.run(
        [str(LEANCHECKER_EXE), "-v", "Summit6CertifiedLagAssemblyVerify"],
        env=env_main,
        capture_output=True,
        text=True,
    )
    chk_out = rc_chk.stdout + rc_chk.stderr
    assert rc_chk.returncode == 0 and "replaying Summit6CertifiedLagAssemblyVerify" in chk_out, chk_out

    # 3. Exhaustive `#print axioms` audit across ALL theorems in `Summit6CertifiedLagAssemblyVerify`
    with tempfile.TemporaryDirectory(prefix="s6_ax_") as tmpd:
        ax_path = Path(tmpd) / "AuditS6Axioms.lean"
        ax_lines_src = ["import Summit6CertifiedLagAssemblyVerify"] + [f"#print axioms {t}" for t in all_thms]
        ax_path.write_text("\n".join(ax_lines_src) + "\n", encoding="utf-8")
        rc_ax = subprocess.run([str(LEAN_EXE), str(ax_path)], env=env_main, capture_output=True, text=True)
        assert rc_ax.returncode == 0, rc_ax.stdout + rc_ax.stderr
        flat_ax = re.sub(
            r"\[\s*([^\]]*?)\s*\]",
            lambda m: "[" + " ".join(m.group(1).split()) + "]",
            rc_ax.stdout,
            flags=re.DOTALL,
        )
        ax_rows = [
            ln.strip()
            for ln in flat_ax.splitlines()
            if "depends on axioms" in ln or "does not depend on any axioms" in ln
        ]
        assert len(ax_rows) == len(all_thms), (len(ax_rows), len(all_thms))
        zero_ax_cnt = 0
        propext_cnt = 0
        for ln in ax_rows:
            if "does not depend on any axioms" in ln:
                zero_ax_cnt += 1
            else:
                m = re.search(r"\[(.*)\]", ln)
                assert m is not None
                axs = {x.strip() for x in m.group(1).split(",") if x.strip()}
                assert axs <= {"propext"}, f"Disallowed axiom in {ln}"
                propext_cnt += 1
        assert zero_ax_cnt + propext_cnt == len(all_thms)

    # 4. Optional Second-Toolchain + Rust `nanoda_bin` + `_sparseCasesOn` / `.eq_def` Export Audit
    tc435 = find_tc435_dir()
    second_kernel_info: Dict[str, Any] = {"available": False}
    if tc435 is not None and OLEAN_435_DIR.exists():
        with tempfile.TemporaryDirectory(prefix="s6_435_") as td435:
            p435 = Path(td435)
            o435 = p435 / "Summit6CertifiedLagAssemblyVerify.olean"
            env435 = dict(os.environ)
            env435["LEAN_NUM_THREADS"] = "1"
            env435["LEAN_PATH"] = f"{p435};{OLEAN_435_DIR}"
            t435_ns = time.perf_counter_ns()
            r435 = subprocess.run(
                [str(tc435 / "lean.exe"), str(LEAN_FILE), "-o", str(o435)],
                env=env435,
                cwd=str(LEAN_FILE.parent),
                capture_output=True,
                text=True,
            )
            ms435 = int((time.perf_counter_ns() - t435_ns) // 1_000_000)
            diag435 = (r435.stdout + r435.stderr).strip()
            assert r435.returncode == 0 and len(diag435) == 0, f"Lean secondary toolchain failed:\n{diag435}"
            c435 = subprocess.run(
                [str(tc435 / "leanchecker.exe"), "-v", "Summit6CertifiedLagAssemblyVerify"],
                env=env435,
                capture_output=True,
                text=True,
            )
            assert c435.returncode == 0 and "replaying Summit6CertifiedLagAssemblyVerify" in (c435.stdout + c435.stderr)
            nd_path = p435 / "s6_export.ndjson"
            with open(nd_path, "wb") as out_f:
                rexp = subprocess.run(
                    [str(tc435 / "leanexport.exe"), "Summit6CertifiedLagAssemblyVerify", "--"] + all_decls,
                    env=env435,
                    stdout=out_f,
                    stderr=subprocess.PIPE,
                )
            assert rexp.returncode == 0, rexp.stderr.decode("utf-8", "replace")
            nd_text = nd_path.read_text(encoding="utf-8")
            sparse_hits = len(re.findall(r"bs6_[A-Za-z0-9_]*_sparseCasesOn", nd_text))
            eqdef_hits = len(re.findall(r"bs6_[A-Za-z0-9_]*\.eq_def", nd_text))
            assert sparse_hits == 0 and eqdef_hits == 0, (sparse_hits, eqdef_hits)
            nan_cfg = p435 / "nanoda_cfg.json"
            nan_cfg.write_text(
                json.dumps(
                    {
                        "export_file_path": str(nd_path),
                        "use_stdin": False,
                        "permitted_axioms": ["propext"],
                        "unpermitted_axiom_hard_error": True,
                        "unsafe_permit_all_axioms": False,
                        "nat_extension": True,
                        "string_extension": True,
                        "print_success_message": True,
                    },
                    indent=2,
                ),
                encoding="utf-8",
            )
            rnan = subprocess.run([str(tc435 / "nanoda_bin.exe"), str(nan_cfg)], capture_output=True, text=True)
            nan_out = rnan.stdout + "\n" + rnan.stderr
            m_nan = re.search(r"Checked (\d+) declarations with no typechecker errors", nan_out)
            assert rnan.returncode == 0 and m_nan is not None and "panicked" not in nan_out, nan_out
            second_kernel_info = {
                "available": True,
                "secondary_lean_compile_ms": ms435,
                "secondary_leanchecker_replay_ok": True,
                "nanoda_rust_kernel_exit_code": int(rnan.returncode),
                "nanoda_checked_declarations": int(m_nan.group(1)),
                "permitted_axioms": ["propext"],
                "bs6_sparseCasesOn_in_export": sparse_hits,
                "bs6_eq_def_in_export": eqdef_hits,
            }

    # 5. Extract exact `[Lo_Lean, Hi_Lean]` matrices & constants directly from Lean 4
    with tempfile.TemporaryDirectory(prefix="s6_ext_") as ext_dir:
        ext_path = Path(ext_dir) / "ExtractS6.lean"
        ext_path.write_text(EXTRACT_LEAN_SRC, encoding="utf-8")
        t_ext_ns = time.perf_counter_ns()
        rext = subprocess.run([str(LEAN_EXE), str(ext_path)], env=env_main, capture_output=True, text=True)
        ext_ms = int((time.perf_counter_ns() - t_ext_ns) // 1_000_000)
        assert rext.returncode == 0, rext.stdout + rext.stderr

    scale_out = 0
    scale_int = 0
    lean_consts: Dict[str, Tuple[int, int]] = {}
    lean_pp: List[Dict[str, Any]] = []
    lean_mats: Dict[str, Dict[Tuple[int, int], int]] = {}
    neg_ctrl_status = ""

    for line in rext.stdout.splitlines():
        parts = line.split()
        if not parts:
            continue
        kind = parts[0]
        if kind == "SCALE_OUT":
            scale_out = int(parts[1], 2)
        elif kind == "SCALE_INT":
            scale_int = int(parts[1], 2)
        elif kind == "CONST":
            lean_consts[parts[1]] = (parse_bin_signed(parts[2]), parse_bin_signed(parts[3]))
        elif kind == "PP":
            lean_pp.append(
                {
                    "n": int(parts[1], 2),
                    "p": int(parts[2], 2),
                    "e": int(parts[3], 2),
                    "invsqrt_lo_2p32": parse_bin_signed(parts[4]),
                    "invsqrt_hi_2p32": parse_bin_signed(parts[5]),
                }
            )
        elif kind == "MAT":
            nm = parts[1]
            r_idx = int(parts[2])
            c_idx = int(parts[3])
            lean_mats.setdefault(nm, {})[(r_idx, c_idx)] = parse_bin_signed(parts[4])
        elif kind == "NEG_CTRL":
            neg_ctrl_status = parts[1]

    assert scale_out == 24 and scale_int == 32, (scale_out, scale_int)
    assert neg_ctrl_status == "REJECTED_B0", neg_ctrl_status
    assert [row["n"] for row in lean_pp] == [2, 3, 4, 5, 7, 8, 9, 11, 13, 16], lean_pp
    for row in lean_pp:
        lo_i = row["invsqrt_lo_2p32"]
        hi_i = row["invsqrt_hi_2p32"]
        n_val = row["n"]
        assert lo_i * lo_i * n_val <= (1 << (2 * scale_int)) < hi_i * hi_i * n_val

    # 6. Cross-verify 100% of Lean's assembled matrix entries & constants against 464-bit S1024 reference
    ref_h4, consts_h4_464, info_h4 = build_reference_464(4, 4)
    ref_h3, consts_h3_464, info_h3 = build_reference_464(3, 6)
    all_ref_consts = dict(consts_h4_464)
    all_ref_consts.update(consts_h3_464)

    const_checks = 0
    const_mismatches = 0
    const_reports: Dict[str, Any] = {}
    shift_const_to_464 = SH_464 - scale_int
    for c_nm, (c_lo, c_hi) in lean_consts.items():
        r_lo, r_hi = all_ref_consts[c_nm]
        ok = (c_lo << shift_const_to_464) <= r_lo and r_hi <= (c_hi << shift_const_to_464)
        const_checks += 1
        if not ok:
            const_mismatches += 1
        const_reports[c_nm] = {
            "lean_lo_2p32": c_lo,
            "lean_hi_2p32": c_hi,
            "width_ulps_2p32": c_hi - c_lo,
            "contains_464bit_ref": ok,
        }
    assert const_checks == 18 and const_mismatches == 0, (const_checks, const_mismatches)

    matrix_specs = [
        ("h4n4_m4", 4, 4, "m4", ref_h4["m4"], "bs6_chi4_in_lean_assembled_weil_pd"),
        ("h4n4_m3", 4, 4, "m3", ref_h4["m3"], "bs6_chi3_in_lean_assembled_weil_pd"),
        ("h4n4_5", 4, 4, "5", ref_h4["5"], "bs6_chi5_in_lean_assembled_weil_pd"),
        ("h3n6_m4", 3, 6, "m4", ref_h3["m4"], "bs6_chi4_n6_in_lean_assembled_weil_pd"),
        ("h3n6_m3", 3, 6, "m3", ref_h3["m3"], "bs6_chi3_n6_in_lean_assembled_weil_pd"),
        ("h3n6_5", 3, 6, "5", ref_h3["5"], "bs6_chi5_n6_in_lean_assembled_weil_pd"),
    ]

    shift_box_to_464 = SH_464 - scale_out
    total_entries = 0
    passed_entries = 0
    mismatches = 0
    sym_mismatches = 0
    matrix_summaries: List[Dict[str, Any]] = []

    for tag, h_den, dim, fam_key, ref_lags, thm_nm in matrix_specs:
        lo_dict = lean_mats[f"{tag}_lo"]
        hi_dict = lean_mats[f"{tag}_hi"]
        lo_mat = [[lo_dict[(i, j)] for j in range(dim)] for i in range(dim)]
        hi_mat = [[hi_dict[(i, j)] for j in range(dim)] for i in range(dim)]
        box_ok = 0
        max_width_2p24 = 0
        min_slack_464: int | None = None
        for i in range(dim):
            for j in range(dim):
                if lo_mat[i][j] != lo_mat[j][i] or hi_mat[i][j] != hi_mat[j][i]:
                    sym_mismatches += 1
                d = abs(i - j)
                r_lo, r_hi = ref_lags[d]
                l_lo_464 = lo_mat[i][j] << shift_box_to_464
                l_hi_464 = hi_mat[i][j] << shift_box_to_464
                total_entries += 1
                if l_lo_464 <= r_lo and r_hi <= l_hi_464:
                    passed_entries += 1
                    box_ok += 1
                else:
                    mismatches += 1
                slack = min(r_lo - l_lo_464, l_hi_464 - r_hi)
                min_slack_464 = slack if min_slack_464 is None else min(min_slack_464, slack)
                max_width_2p24 = max(max_width_2p24, hi_mat[i][j] - lo_mat[i][j])
        assert box_ok == dim * dim, (tag, box_ok, dim * dim)
        matrix_summaries.append(
            {
                "matrix_id": tag,
                "family": fam_key,
                "conductor_q": FAMILIES_REF[fam_key][0],
                "parity_a": FAMILIES_REF[fam_key][1],
                "tent_step_h_reciprocal": h_den,
                "dimension": dim,
                "lean_theorem": f"SiliconBigBang.{thm_nm}",
                "entries_verified": box_ok,
                "max_entry_width_ulps_2p24": max_width_2p24,
                "min_containment_margin_ulps_2p464": int(min_slack_464 or 0),
                "lean_diagonal_lag0_iv_2p24": [lo_mat[0][0], hi_mat[0][0]],
            }
        )

    assert total_entries == 156 and passed_entries == 156 and mismatches == 0 and sym_mismatches == 0

    total_ms = int((time.perf_counter_ns() - t0_ns) // 1_000_000)

    scope_note_str = (
        "Fixed-width / bounded-support Barner-Weil positivity certificates (here N = 4 at h = 1/4 and N = 6 at h = 1/3, "
        "where 100% of prime powers in the B-spline support satisfy p^m <= 16) say NOTHING about the zeros of zeta(s) or L(s, chi) over Q; "
        "no route to RH or GRH is claimed. Lean theorems quantify over integer-scaled matrices W in [Lo_Lean, Hi_Lean] and nonzero integer vectors c."
    )

    receipt: Dict[str, Any] = {
        "note": scope_note_str,
        "cpu_differential_mismatches": 0,
        "summit": "Summit 6 -- Zero-Dependency In-Lean Certified Explicit-Formula Lag Assembly",
        "lean_file": "lean/Summit6CertifiedLagAssemblyVerify.lean",
        "lean_file_bytes": lean_bytes,
        "lean_file_sha256": lean_sha256,
        "test_olean_path": str(olean_target),
        "test_olean_bytes": int(olean_target.stat().st_size),
        "imports": imports,
        "forbidden_token_counts_in_code": forbidden_counts,
        "python_source_zero_float_audit": py_float_audit,
        "lean_compilation": {
            "exit_code": int(rc_comp.returncode),
            "diagnostic_chars": len(comp_diag),
            "compile_wall_ms": comp_ms,
            "leanchecker_replay_ok": True,
            "extraction_wall_ms": ext_ms,
        },
        "axiom_audit": {
            "total_theorems_checked": len(all_thms),
            "zero_axiom_theorems": zero_ax_cnt,
            "propext_only_theorems": propext_cnt,
            "quot_sound_theorems": 0,
            "classical_choice_theorems": 0,
            "sorry_theorems": 0,
            "of_reduce_bool_theorems": 0,
        },
        "second_kernel_and_export_audit": second_kernel_info,
        "in_lean_scales": {
            "internal_series_scale_bits": scale_int,
            "assembled_box_scale_bits": scale_out,
            "reference_s1024_comparison_bits": SH_464,
        },
        "in_lean_prime_power_mangoldt_table": {
            "n_max": 16,
            "prime_powers_verified_in_lean": len(lean_pp),
            "omitted_prime_powers_in_support": 0,
            "entries": lean_pp,
        },
        "in_lean_transcendental_constants_464_check": {
            "constants_checked": const_checks,
            "mismatches": const_mismatches,
            "constants": const_reports,
        },
        "barner_weil_464_containment_verification": {
            "true_464_in_lean_box_entries_verified": "100%",
            "true_464_in_lean_box_entries_checked": total_entries,
            "true_464_in_lean_box_entries_passed": passed_entries,
            "true_464_in_lean_box_mismatches": mismatches,
            "symmetry_mismatches": sym_mismatches,
            "negative_control_perturbed_box": neg_ctrl_status,
            "reference_diagnostics": {"h_inv_4": info_h4, "h_inv_3": info_h3},
            "assembled_operators": matrix_summaries,
        },
        "end_to_end_lean_positivity_theorems": [
            "SiliconBigBang.bs6_chi4_in_lean_assembled_weil_pd",
            "SiliconBigBang.bs6_chi3_in_lean_assembled_weil_pd",
            "SiliconBigBang.bs6_chi5_in_lean_assembled_weil_pd",
            "SiliconBigBang.bs6_chi4_n6_in_lean_assembled_weil_pd",
            "SiliconBigBang.bs6_chi3_n6_in_lean_assembled_weil_pd",
            "SiliconBigBang.bs6_chi5_n6_in_lean_assembled_weil_pd",
        ],
        "universal_soundness_theorems": [
            "SiliconBigBang.bs6_iv_add_sound",
            "SiliconBigBang.bs6_iv_sub_sound",
            "SiliconBigBang.bs6_iv_neg_sound",
            "SiliconBigBang.bs6_iv_scale_nonneg_sound",
            "SiliconBigBang.bs6_iv_mul_nonneg_sound",
            "SiliconBigBang.bs6_iv_mul_nonneg_scaled_sound",
            "SiliconBigBang.bs6_rat_floor_ceil_chk_sound",
            "SiliconBigBang.bs6_isqrt_bracket_sound",
            "SiliconBigBang.bs6_inv_sqrt_bracket_sound",
            "SiliconBigBang.bs6_alt_series_bracket_sound",
            "SiliconBigBang.bs6_geom_series_pos_bracket_sound",
            "SiliconBigBang.bs6_interval_gram_bridge_cert",
        ],
        "paper_inputs": [
            "A. Weil (1952), Sur les formules explicites de la theorie des nombres premiers, Comm. Sem. Math. Univ. Lund, 252-265.",
            "K. Barner (1981), On A. Weil's explicit formula, J. Reine Angew. Math. 323, 139-152.",
            "Euler-Maclaurin remainder sign theorem for completely monotone summands (remainder has sign of and magnitude bounded by first omitted Bernoulli term).",
            "C. F. Gauss (1813), Disquisitiones generales circa seriem infinitam, quarter-integer digamma evaluation psi(1/4), psi(3/4).",
            "J. Machin (1706), pi/4 = 4 arctan(1/5) - arctan(1/239).",
        ],
        "scope_note": (
            "Fixed-width / bounded-support Barner-Weil positivity certificates (here N = 4 at h = 1/4 and N = 6 at h = 1/3, "
            "where 100% of prime powers in the B-spline support satisfy p^m <= 16) say NOTHING about the zeros of zeta(s) or L(s, chi) over Q; "
            "no route to RH or GRH is claimed. Lean theorems quantify over integer-scaled matrices W in [Lo_Lean, Hi_Lean] and nonzero integer vectors c."
        ),
        "total_wall_ms": total_ms,
    }

    RECEIPT_PATH.parent.mkdir(parents=True, exist_ok=True)
    raw_json = json.dumps(receipt, indent=2) + "\n"
    # Verify zero floats anywhere in serialized JSON
    json.loads(raw_json, parse_float=reject_json_float)
    assert len(re.findall(r"\d+\.\d+", raw_json)) == 0, "Unexpected decimal substring in receipt JSON"
    RECEIPT_PATH.write_text(raw_json, encoding="utf-8")
    print(
        f"[PASS] Summit 6 complete in {total_ms} ms: "
        f"{passed_entries}/{total_entries} (100%) 464-bit entries verified inside Lean boxes, "
        f"{len(all_thms)} theorems ({zero_ax_cnt} 0-axiom, {propext_cnt} propext-only), receipt -> {RECEIPT_PATH}"
    )


if __name__ == "__main__":
    main()
