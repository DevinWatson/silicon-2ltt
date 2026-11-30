"""Master Pure-Silicon Independent Verifier & Anatomy Auditor (`verify_big_bang.py`).

Audits the entire Epoch 0..120 Mathematical "Big Bang" (Stages 1..3, Waves 1..16, Tracks 1..3,
Frontiers 1..3, Horizons 1..3, Apexes 1..5, Summits 1..6):
  1. Zero `float`/`double` tokens AND live offline `hipcc -Wall -Wextra -Werror` across all 34
     freestanding HIP/C++ kernel suites; zero float literals in every `.py` runner; `forbid(unsafe_code)`
     and zero f32/f64 across `atom_v4_sbb/src/*.rs`.
  2. Zero floating-point literals across all 80 JSON receipts & arena dumps (`parse_float` trap).
  3. Zero CPU/GPU differential mismatches across all 41 receipts, landmark assertions for every
     stage, including Summit 4 (true unapproximated Barner-Weil, 24/24 S1024 matrices certified),
     Summit 5 (24/24 256D complex Hermitian Barner-Weil operators + Lean complex box bridge),
     Summit 6 (zero-dependency in-Lean certified lag assembly + 6 end-to-end Barner-Weil positivity
     theorems), and the zero-cap / `propext`-classified `sbb-v4-gen` v0.3.0 `bundle-check` figures.
  4. Acyclicity, prefix-preservation & node-semantics split (`410` executable `Node16` circuits
     `tags 0..9` vs provenance DAG ledger records `tags 10..`) across `arena_epoch104.json`
     (`812` nodes, `tags 0..92`), `arena_epoch108.json` (`816` nodes, `tags 0..94`), and
     `arena_epoch120.json` (`824` nodes, `tags 0..98`).
  5. `GEMINI.md` Rule 2 GitHub Markdown math compatibility check on `README.md`.
  6. Zero `sorry`, `axiom`, `Mathlib`, `Nat.`, `Int.` tokens and 0-error / 0-warning Lean 4 checks
     across all 26 zero-dependency Lean suites.
  7. Live `v4check.exe` spot-check on real `SiliconBigBang` `.sat4` theorem units (including
     `s4_zeta_cusp_cert`, `s5_chi_5_cert`, `s6_h4n4_m4_cert`, `bs6_chi4_in_lean_assembled_weil_pd`,
     `bs6_chi5_n6_in_lean_assembled_weil_pd`, `bs6_hur_pi4_ok`), mutants `m00..m03`, and the
     `bundle-receipt.json` + `summary.txt` + `emit/summary.json` (`exit_code == 0`, `A2` checked,
     `0` capped units / incomplete closures, `0` non-standard axioms) verification.
  8. Workspace cleanliness (`0` files `> 1,000,000` bytes inside `silicon-big-bang-20261118`).
"""

from __future__ import annotations

import json
import os
import re
import subprocess
import tempfile
import tokenize
from pathlib import Path

ROOT = Path(__file__).resolve().parent
BIN_DIR = Path(r"E:\silicon-big-bang-20261118\bin")
S3_BUNDLE_DIR = Path(r"E:\silicon-big-bang-20261118\s3_infra\v4_bundle")
V4CHECK_EXE = Path(r"E:\silicon-big-bang-20261118\cargo_target\release\v4check.exe")
EVIDENCE = ROOT / "evidence"
LEAN_DIR = ROOT / "lean"
LEAN_EXE = Path(r"C:\Users\devin\.elan\bin\lean.exe")
HIPCC_EXE = Path(r"C:\Program Files\AMD\ROCm\6.4\bin\hipcc.exe")

HIP_SRCS = [
    ROOT / "kernels" / "big_bang.hip",
    ROOT / "kernels" / "epoch7_quantifiers.hip",
    ROOT / "kernels" / "epoch10_12_pillars.hip",
    ROOT / "kernels" / "stage1_refuter.hip",
    ROOT / "kernels" / "wave1_discrete.hip",
    ROOT / "kernels" / "wave2_matrices.hip",
    ROOT / "kernels" / "wave3_extensions.hip",
    ROOT / "kernels" / "wave4_theories_homology.hip",
    ROOT / "kernels" / "wave5_calculus_lie.hip",
    ROOT / "kernels" / "wave6_fourier_padic.hip",
    ROOT / "kernels" / "wave7_projective_elliptic.hip",
    ROOT / "kernels" / "wave8_poset_prob_cantor.hip",
    ROOT / "kernels" / "wave9_galois_simple.hip",
    ROOT / "kernels" / "wave10_cohomology_skein.hip",
    ROOT / "kernels" / "wave11_characters_modular.hip",
    ROOT / "kernels" / "wave12_positivity_quantum_codes.hip",
    ROOT / "kernels" / "stage3_carry_rh_positivity.hip",
    ROOT / "kernels" / "track1_unshackled_miner.hip",
    ROOT / "kernels" / "wave13_grobner_tropical.hip",
    ROOT / "kernels" / "wave14_diffgeom_spectral.hip",
    ROOT / "kernels" / "wave15_farkas_matroid_nimber.hip",
    ROOT / "kernels" / "wave16_heyting_ackermann_adjunction.hip",
    ROOT / "kernels" / "track3_positivity_carry_miner.hip",
    ROOT / "kernels" / "frontier1_modularity_witt_ode.hip",
    ROOT / "kernels" / "frontier3_s256_weil_evolutionary.hip",
    ROOT / "kernels" / "horizon3_s512_dirichlet_weil64.hip",
    ROOT / "kernels" / "apex1_s1024_weil128_certifier.hip",
    ROOT / "kernels" / "apex2_robin_lagarias_dedekind.hip",
    ROOT / "kernels" / "apex3_f2x_carry_dictionary_twin.hip",
    ROOT / "kernels" / "apex4_learned_integer_generator.hip",
    ROOT / "kernels" / "summit1_nbbd_vasyunin_li.hip",
    ROOT / "kernels" / "summit2_complex_dirichlet_hermitian.hip",
    ROOT / "kernels" / "summit4_real_barner_weil_gershgorin.hip",
    ROOT / "kernels" / "summit5_complex_hermitian_gershgorin256.hip",
]
assert len(HIP_SRCS) == 34

JSON_FILES = [
    EVIDENCE / "big_bang_receipt.json",
    EVIDENCE / "arena_epoch6.json",
    EVIDENCE / "epoch6_lemma_certificates.json",
    EVIDENCE / "stage1_closure_receipt.json",
    EVIDENCE / "epoch9_number_theory_receipt.json",
    EVIDENCE / "arena_epoch9.json",
    EVIDENCE / "epoch10_12_all_pillars_receipt.json",
    EVIDENCE / "arena_epoch12.json",
    EVIDENCE / "wave1_discrete_receipt.json",
    EVIDENCE / "arena_epoch14.json",
    EVIDENCE / "wave2_matrices_receipt.json",
    EVIDENCE / "arena_epoch16.json",
    EVIDENCE / "wave3_extensions_receipt.json",
    EVIDENCE / "arena_epoch18.json",
    EVIDENCE / "wave4_theories_homology_receipt.json",
    EVIDENCE / "arena_epoch20.json",
    EVIDENCE / "wave5_calculus_lie_receipt.json",
    EVIDENCE / "arena_epoch22.json",
    EVIDENCE / "wave6_fourier_padic_receipt.json",
    EVIDENCE / "arena_epoch24.json",
    EVIDENCE / "wave7_projective_elliptic_receipt.json",
    EVIDENCE / "arena_epoch26.json",
    EVIDENCE / "wave8_poset_prob_cantor_receipt.json",
    EVIDENCE / "arena_epoch28.json",
    EVIDENCE / "wave9_galois_simple_receipt.json",
    EVIDENCE / "arena_epoch30.json",
    EVIDENCE / "wave10_cohomology_skein_receipt.json",
    EVIDENCE / "arena_epoch32.json",
    EVIDENCE / "wave11_characters_modular_receipt.json",
    EVIDENCE / "arena_epoch34.json",
    EVIDENCE / "wave12_positivity_quantum_codes_receipt.json",
    EVIDENCE / "arena_epoch36.json",
    EVIDENCE / "stage3_carry_rh_positivity_receipt.json",
    EVIDENCE / "arena_epoch40.json",
    EVIDENCE / "track1_unshackled_receipt.json",
    EVIDENCE / "arena_epoch44.json",
    EVIDENCE / "wave13_grobner_tropical_receipt.json",
    EVIDENCE / "arena_epoch46.json",
    EVIDENCE / "wave14_diffgeom_spectral_receipt.json",
    EVIDENCE / "arena_epoch48.json",
    EVIDENCE / "wave15_farkas_matroid_nimber_receipt.json",
    EVIDENCE / "arena_epoch50.json",
    EVIDENCE / "wave16_heyting_ackermann_adjunction_receipt.json",
    EVIDENCE / "arena_epoch52.json",
    EVIDENCE / "track3_positivity_carry_receipt.json",
    EVIDENCE / "arena_epoch54.json",
    EVIDENCE / "frontier1_modularity_witt_receipt.json",
    EVIDENCE / "arena_epoch58.json",
    EVIDENCE / "frontier2_auto_induction_receipt.json",
    EVIDENCE / "arena_epoch60.json",
    EVIDENCE / "frontier3_s256_weil_receipt.json",
    EVIDENCE / "arena_epoch64.json",
    EVIDENCE / "horizon1_epoch6_1799_closure_receipt.json",
    EVIDENCE / "arena_epoch66.json",
    EVIDENCE / "horizon2_criteria_formal_receipt.json",
    EVIDENCE / "arena_epoch68.json",
    EVIDENCE / "horizon3_s512_dirichlet_weil64_receipt.json",
    EVIDENCE / "arena_epoch72.json",
    EVIDENCE / "apex1_s1024_weil128_receipt.json",
    EVIDENCE / "arena_epoch75.json",
    EVIDENCE / "arena_epoch76.json",
    EVIDENCE / "apex2_robin_lagarias_dedekind_receipt.json",
    EVIDENCE / "arena_epoch80.json",
    EVIDENCE / "apex3_f2x_carry_dictionary_receipt.json",
    EVIDENCE / "arena_epoch84.json",
    EVIDENCE / "apex4_learned_generator_receipt.json",
    EVIDENCE / "arena_epoch88.json",
    EVIDENCE / "apex5_monument_audit_receipt.json",
    EVIDENCE / "arena_epoch92.json",
    EVIDENCE / "summit1_nbbd_vasyunin_li_receipt.json",
    EVIDENCE / "arena_epoch96.json",
    EVIDENCE / "summit2_complex_dirichlet_receipt.json",
    EVIDENCE / "arena_epoch100.json",
    EVIDENCE / "summit3_multikernel_sat4_receipt.json",
    EVIDENCE / "arena_epoch104.json",
    EVIDENCE / "summit4_real_barner_weil_receipt.json",
    EVIDENCE / "arena_epoch108.json",
    EVIDENCE / "summit5_complex_hermitian_256d_receipt.json",
    EVIDENCE / "summit6_lean_lag_assembly_receipt.json",
    EVIDENCE / "arena_epoch120.json",
]
assert len(JSON_FILES) == 80

LEAN_FILES = [
    ("BigBangScratchVerify.lean", True),
    ("Epoch7PrimesVerify.lean", True),
    ("Epoch10AllThreeVerify.lean", True),
    ("AutoCompiledArenaVerify.lean", True),
    ("Waves1To4Verify.lean", True),
    ("Waves5To8Verify.lean", True),
    ("Waves9To12Verify.lean", True),
    ("Stage3CarryRHVerify.lean", True),
    ("Track1UnshackledVerify.lean", True),
    ("Waves13To16Verify.lean", True),
    ("Track3PositivityCarryVerify.lean", True),
    ("Frontier1ModularityWittVerify.lean", True),
    ("AutoInductiveArenaVerify.lean", True),
    ("Frontier3LDLTCheckerVerify.lean", True),
    ("AutoEpoch6Complete1799Verify.lean", True),
    ("Horizon2ExplicitRobinCriteriaVerify.lean", True),
    ("Horizon3DirichletTwistVerify.lean", True),
    ("Apex1ConcreteWeilLDLTVerify.lean", True),
    ("Apex2DedekindRobinVerify.lean", True),
    ("Apex3CarryDictionaryF2xVerify.lean", True),
    ("Apex4LearnedDepth5TheoremsVerify.lean", True),
    ("Summit1NBBDVasyuninVerify.lean", True),
    ("Summit2ComplexHermitianGaussVerify.lean", False),
    ("Summit4MatrixResidualBridgeVerify.lean", False),
    ("Summit5ComplexHermitianBoxBridgeVerify.lean", False),
    ("Summit6CertifiedLagAssemblyVerify.lean", False),
]
assert len(LEAN_FILES) == 26


def reject_float(val: str):
    raise ValueError(f"Forbidden floating-point literal in JSON receipt: {val}")


def strip_lean_comments(src: str) -> str:
    s = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
    s = re.sub(r"--.*", "", s)
    return s


def audit_readme_github_math(readme_path: Path) -> None:
    text = readme_path.read_text(encoding="utf-8")
    forbidden_macros = (
        r"\operatorname",
        r"\DeclareMathOperator",
        r"\newcommand",
        r"\renewcommand",
        r"\xrightarrow",
        r"\xleftarrow",
    )
    for mac in forbidden_macros:
        if mac in text:
            raise AssertionError(f"Forbidden LaTeX macro '{mac}' in {readme_path.name}")

    # Strip fenced blocks (` ```...``` `) and inline code spans (`` `...` ``), then check inline `$...$`
    no_fences = re.sub(r"```.*?```", "", text, flags=re.DOTALL)
    no_code = re.sub(r"`[^`\n]+`", "", no_fences)
    for m in re.finditer(r"\$([^$\n]+)\$", no_code):
        span = m.group(1)
        # Every `_` in an inline `$...$` span must be padded as ` _ `
        for idx, ch in enumerate(span):
            if ch == "_":
                prev_ok = idx > 0 and span[idx - 1] == " "
                next_ok = idx + 1 < len(span) and span[idx + 1] == " "
                if not (prev_ok and next_ok):
                    raise AssertionError(f"Unpadded subscript '_' in README.md inline math: ${span}$")


def main() -> None:
    assert set(HIP_SRCS) == set((ROOT / "kernels").glob("*.hip")), "Unaudited .hip file in kernels/!"
    assert set(JSON_FILES) == set(EVIDENCE.glob("*.json")), "Unaudited .json file in evidence/!"
    assert {f for f, _ in LEAN_FILES} == {p.name for p in LEAN_DIR.glob("*.lean")}, "Unaudited .lean file in lean/!"

    # 1. Check all 34 HIP/C++ sources for forbidden floating-point types + offline `hipcc -Wall -Wextra -Werror`
    with tempfile.TemporaryDirectory() as tmpd:
        tmp_hsaco = Path(tmpd) / "audit.hsaco"
        for hip_src in HIP_SRCS:
            hip_code = re.sub(r"//.*", "", hip_src.read_text(encoding="utf-8"))
            for tok in ("float", "double"):
                if re.search(rf"\b{tok}\b", hip_code):
                    raise AssertionError(f"Forbidden '{tok}' token found in {hip_src}")
            res = subprocess.run(
                [
                    str(HIPCC_EXE),
                    "--genco",
                    "-O3",
                    "--offload-arch=gfx1100",
                    "-nogpuinc",
                    "-nogpulib",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    str(hip_src),
                    "-o",
                    str(tmp_hsaco),
                ],
                capture_output=True,
                text=True,
            )
            if res.returncode != 0 or res.stdout.strip() or res.stderr.strip():
                raise AssertionError(f"Offline hipcc -Werror failed on {hip_src.name}:\n{res.stdout}\n{res.stderr}")
            print(f"[PASS] Zero float/double & clean `hipcc -Werror` in {hip_src.relative_to(ROOT)}")

    # 1B. Audit Rust `.sat4` producer `atom_v4_sbb/src/*.rs` (`#![forbid(unsafe_code)]`, 0 float/f32/f64)
    rust_srcs = sorted((ROOT / "atom_v4_sbb" / "src").glob("*.rs"))
    assert rust_srcs
    main_code = re.sub(r"//.*", "", (ROOT / "atom_v4_sbb" / "src" / "main.rs").read_text(encoding="utf-8"))
    assert "#![forbid(unsafe_code)]" in main_code
    for rs_src in rust_srcs:
        rust_code = re.sub(r"//.*", "", rs_src.read_text(encoding="utf-8"))
        for tok in ("f32", "f64"):
            if re.search(rf"\b{tok}\b", rust_code):
                raise AssertionError(f"Forbidden '{tok}' token in {rs_src}")
        # Rust `unsafe` keyword uses (blocks/fns/impls/traits); the Lean safety string literal "unsafe" is data
        no_strings = re.sub(r'"(?:[^"\\]|\\.)*"', '""', rust_code)
        if re.search(r"\bunsafe\s*(\{|fn\b|impl\b|trait\b|extern\b)", no_strings):
            raise AssertionError(f"Rust `unsafe` keyword in {rs_src}")
    print(f"[PASS] `#![forbid(unsafe_code)]` & zero floating-point types in {len(rust_srcs)} `atom_v4_sbb/src/*.rs` files")

    # 1C. Zero float literals / `float` names in every `.py` runner (tokenize, comments and strings ignored)
    # `gpu_driver.py` is host driver plumbing: a 0.2 s lease-poll sleep and the HIP event timer
    # (`hipEventElapsedTime` returns a C float; only an invalid-sample counter is kept). Neither value enters
    # any statement, certificate or receipt, so it is the single named exemption (untrusted timing hint).
    py_files = sorted(p for p in ROOT.glob("*.py") if p.name != "gpu_driver.py")
    for py in py_files:
        with py.open("rb") as fh:
            for tok in tokenize.tokenize(fh.readline):
                if tok.type == tokenize.NUMBER:
                    s_num = tok.string.lower()
                    is_hex = s_num.startswith(("0x", "0b", "0o"))
                    if not is_hex and ("." in s_num or "e" in s_num or "j" in s_num):
                        raise AssertionError(f"Float literal {tok.string} at {py.name}:{tok.start[0]}")
                elif tok.type == tokenize.NAME and tok.string in ("float", "f32", "f64", "double"):
                    raise AssertionError(f"Float name '{tok.string}' at {py.name}:{tok.start[0]}")
    print(f"[PASS] Zero float literals / float names across {len(py_files)} `.py` runners (gpu_driver.py timer/sleep plumbing exempt, never in a receipt)")

    # 2. Parse all 80 JSON receipts & arena dumps with strict float rejection
    loaded = {}
    for jf in JSON_FILES:
        loaded[jf.name] = json.loads(jf.read_text(encoding="utf-8"), parse_float=reject_float)
    print(f"[PASS] Zero floating-point literals across all {len(JSON_FILES)} Epoch 0..120 JSON receipts & arena dumps")

    # 3. Verify Stage-A checksums, 0 CPU/GPU mismatches, Stages 1..3, Waves 1..16, Tracks 1..3,
    #    Frontiers 1..3, Horizons 1..3, Apexes 1..5, and Summits 1..6
    r_e6  = loaded["big_bang_receipt.json"]
    r_p2a = loaded["epoch6_lemma_certificates.json"]
    r_s1  = loaded["stage1_closure_receipt.json"]
    r_e9  = loaded["epoch9_number_theory_receipt.json"]
    r_e12 = loaded["epoch10_12_all_pillars_receipt.json"]
    r_w1  = loaded["wave1_discrete_receipt.json"]
    r_w2  = loaded["wave2_matrices_receipt.json"]
    r_w3  = loaded["wave3_extensions_receipt.json"]
    r_w4  = loaded["wave4_theories_homology_receipt.json"]
    r_w5  = loaded["wave5_calculus_lie_receipt.json"]
    r_w6  = loaded["wave6_fourier_padic_receipt.json"]
    r_w7  = loaded["wave7_projective_elliptic_receipt.json"]
    r_w8  = loaded["wave8_poset_prob_cantor_receipt.json"]
    r_w9  = loaded["wave9_galois_simple_receipt.json"]
    r_w10 = loaded["wave10_cohomology_skein_receipt.json"]
    r_w11 = loaded["wave11_characters_modular_receipt.json"]
    r_w12 = loaded["wave12_positivity_quantum_codes_receipt.json"]
    r_s3  = loaded["stage3_carry_rh_positivity_receipt.json"]
    r_t1  = loaded["track1_unshackled_receipt.json"]
    r_w13 = loaded["wave13_grobner_tropical_receipt.json"]
    r_w14 = loaded["wave14_diffgeom_spectral_receipt.json"]
    r_w15 = loaded["wave15_farkas_matroid_nimber_receipt.json"]
    r_w16 = loaded["wave16_heyting_ackermann_adjunction_receipt.json"]
    r_t3  = loaded["track3_positivity_carry_receipt.json"]
    r_f1  = loaded["frontier1_modularity_witt_receipt.json"]
    r_f2  = loaded["frontier2_auto_induction_receipt.json"]
    r_f3  = loaded["frontier3_s256_weil_receipt.json"]
    r_h1  = loaded["horizon1_epoch6_1799_closure_receipt.json"]
    r_h2  = loaded["horizon2_criteria_formal_receipt.json"]
    r_h3  = loaded["horizon3_s512_dirichlet_weil64_receipt.json"]
    r_a1  = loaded["apex1_s1024_weil128_receipt.json"]
    r_a2  = loaded["apex2_robin_lagarias_dedekind_receipt.json"]
    r_a3  = loaded["apex3_f2x_carry_dictionary_receipt.json"]
    r_a4  = loaded["apex4_learned_generator_receipt.json"]
    r_a5  = loaded["apex5_monument_audit_receipt.json"]
    r_sm1 = loaded["summit1_nbbd_vasyunin_li_receipt.json"]
    r_sm2 = loaded["summit2_complex_dirichlet_receipt.json"]
    r_sm3 = loaded["summit3_multikernel_sat4_receipt.json"]
    r_sm4 = loaded["summit4_real_barner_weil_receipt.json"]
    r_sm5 = loaded["summit5_complex_hermitian_256d_receipt.json"]
    r_sm6 = loaded["summit6_lean_lag_assembly_receipt.json"]

    arena104 = loaded["arena_epoch104.json"]
    arena108 = loaded["arena_epoch108.json"]
    arena120 = loaded["arena_epoch120.json"]
    a_e104 = arena104["arena_rows"]
    a_e108 = arena108["arena_rows"]
    a_e120 = arena120["arena_rows"]

    sa = r_e6["stage_a"]
    assert (sa["k2"]["truth_tables"], sa["k2"]["npn_classes"]) == (16, 4)
    assert (sa["k3"]["truth_tables"], sa["k3"]["npn_classes"]) == (256, 14)
    assert (sa["k4"]["truth_tables"], sa["k4"]["npn_classes"]) == (65536, 222)

    all_receipts = (
        r_e6, r_p2a, r_s1, r_e9, r_e12,
        r_w1, r_w2, r_w3, r_w4, r_w5, r_w6, r_w7, r_w8,
        r_w9, r_w10, r_w11, r_w12, r_s3,
        r_t1, r_w13, r_w14, r_w15, r_w16, r_t3,
        r_f1, r_f2, r_f3, r_h1, r_h2, r_h3,
        r_a1, r_a2, r_a3, r_a4, r_a5,
        r_sm1, r_sm2, r_sm3, r_sm4, r_sm5, r_sm6,
    )
    assert len(all_receipts) == 41
    for r_obj in all_receipts:
        assert r_obj["cpu_differential_mismatches"] == 0
        assert "note" in r_obj and len(r_obj["note"]) > 20

    # Stage 1 Complete Decision Closure Assertions (1,985 / 1,985 = 100%, 0 open)
    assert r_p2a["adversarial_256_soundness_mismatches"] == 0
    assert r_p2a["universal_theorems_proved_now"] == 1799
    assert r_p2a["refuted_false_probe_collisions"] == 186
    assert r_p2a["remaining_godel_cliff_conjectures"] == 0
    assert r_s1["decision_completeness_pct"] == 100

    # Wave 5..12 & Stage 3 Landmark Assertions
    assert r_w5["wave5a_jet_series_odes_bernoulli"]["bernoulli_and_faulhaber"]["irregular_prime_B12_numerator"] == 691
    assert r_w6["wave6a_fourier_poisson"]["min_nonzero_uncertainty_product"] == 32
    assert r_w7["wave7b_elliptic_curves_hasse_weil"]["smooth_elliptic_curves"] == 6162
    assert r_w8["wave8c_cantor_powerset"]["surjections_found"] == 0
    w9_groups = {g["group"]: g for g in r_w9["wave9b_solvability_and_a5_simplicity"]["groups_analyzed"]}
    assert w9_groups["A_5"]["order"] == 60 and w9_groups["A_5"]["is_nonabelian_simple"] is True
    assert r_w10["wave10a_cohomology_cup_and_sperner"]["torus_cup_ab"] == 1
    assert r_w10["wave10a_cohomology_cup_and_sperner"]["sperner_zero_rainbow_count"] == 0
    assert r_w11["wave11b_modular_forms_and_ramanujan_tau"]["ramanujan_mod_691_congruence_verified"] is True
    assert r_w12["wave12a_bareiss_sos_and_quantum_chsh"]["quantum_tsirelson_chsh_sq_singlet"] == 8
    assert r_s3["stage3a_carry_dictionary_and_genus2_weil"]["smooth_genus2_weil_rh_certified"] == 2612
    assert r_s3["stage3b_integer_criteria_and_dyadic_weil_positivity"]["lagarias_instances_certified_1_to_4096"] == 4096

    # Track 1 Unshackled Discovery Assertions
    assert r_t1["track1a_multistate_automata_4state"]["universal_mod3_divisibility_dfas_proved"] == 162
    assert r_t1["track1a_multistate_automata_4state"]["rudin_shapiro_multiscale_bent_dfaos"] == 36
    assert r_t1["track1a_multistate_automata_4state"]["global_min_walsh256_max_sq"] == 256
    assert r_t1["track1a_coupled_2reg_recurrences"]["superpolynomial_ops_rescued_from_u64_overflow"] == 163813
    assert "popcnt(x+y) <= popcnt(x|y)" in r_t1["track1b_dominance_and_horn_rescue"]["pareto_tight_hasse_inequalities"]
    assert "clmul(x,y) <= x*y" in r_t1["track1b_dominance_and_horn_rescue"]["pareto_tight_hasse_inequalities"]
    assert r_t1["track1b_dominance_and_horn_rescue"]["rescued_universal_conditional_theorems_proved"] == 186

    # Track 2 (Waves 13..16) Landmark Assertions
    assert r_w13["wave13a_buchberger_nullstellensatz_bezout"]["nullstellensatz_infeasible_certified_1_in_I"] == 256
    assert r_w13["wave13a_buchberger_nullstellensatz_bezout"]["lex_eq_grevlex_staircase_dim_matches"] == 512
    assert r_w13["wave13b_tropical_karp_and_newton_polygon"]["karp_min_cycle_mean_duality_verified"] == 1024
    assert r_w13["wave13b_tropical_karp_and_newton_polygon"]["kapranov_newton_polygon_bijection_verified"] == 1024
    assert r_w14["wave14a_gauss_bonnet_and_kirchhoff"]["gauss_bonnet_exact_count"] == 256
    assert r_w14["wave14a_gauss_bonnet_and_kirchhoff"]["kirchhoff_matrix_tree_exact_count"] == 256
    assert r_w14["wave14b_legendre_darboux_and_sturm_spectrum"]["all_real_eigenvalues_sturm_certified"] == 512
    assert r_w14["wave14b_legendre_darboux_and_sturm_spectrum"]["legendre_P0_to_P6_offdiag_orthogonality_zeros"] == 42
    assert r_w15["wave15a_farkas_duality_and_matroids"]["strong_alternative_zero_duality_gap_count"] == 1024
    assert r_w15["wave15b_conway_nimber_field_and_sprague_grundy"]["primitive_roots_of_order_255"] == 128
    assert r_w16["wave16a_heyting_intuitionistic_vs_classical"]["divisor_lattice_boolean_iff_squarefree_matches"] == 512
    assert r_w16["wave16b_ackermann_diagonalization_and_adjunctions"]["ackermann_A_4_1"] == 65533
    assert r_w16["wave16b_ackermann_diagonalization_and_adjunctions"]["lawvere_exists_pullback_adjunctions_verified"] == 512

    # Track 3 Open Positivity & Kummer Carry Assertions
    assert r_t3["track3a_open_6width_weil_positivity_miner"]["widths_certified_pd_by_interval_ldlt"] == 6
    assert r_t3["track3a_open_6width_weil_positivity_miner"]["vectors_certified_strictly_positive_all_6_widths"] == 262144
    assert all(
        w["extremal_is_palindromic_or_skew"] is True
        for w in r_t3["track3a_open_6width_weil_positivity_miner"]["width_details_and_mined_extremizers"]
    )
    assert r_t3["track3b_kummer_carry_and_genus2_newton_li"]["kummer_carry_eq_nu2_binom_eq_popcnt_deficit_exact"] == 65536
    assert r_t3["track3b_kummer_carry_and_genus2_newton_li"]["csa_witt_exact_convergence_pairs"] == 65536
    assert r_t3["track3b_kummer_carry_and_genus2_newton_li"]["fejer_li_even_4pm_minus_N2m_nonneg_m1_to_4"] == 2612

    # Frontier 1..3 Landmark Assertions
    assert r_f1["frontier1a_blind_modularity_collision"]["hecke_eigenform_eta_products_discovered"] == 8
    assert [c["conductor_N"] for c in r_f1["frontier1a_blind_modularity_collision"]["conductors_autonomously_matched"]] == [
        11, 14, 15, 20, 24, 27, 32, 36
    ]
    assert r_f1["frontier1b_ramanujan_odes_jacobi_and_witt_vectors"]["ramanujan_12DE2_eq_E2sq_minus_E4_coeffs"] == 65
    assert r_f1["frontier1b_ramanujan_odes_jacobi_and_witt_vectors"]["ramanujan_DDelta_eq_E2Delta_coeffs"] == 65
    assert r_f1["frontier1b_ramanujan_odes_jacobi_and_witt_vectors"]["jacobi_four_square_r4_divisor_formula_n1_to_64"] == 64
    assert r_f1["frontier1b_ramanujan_odes_jacobi_and_witt_vectors"]["witt_ring_isomorphism_to_Z_mod_p3_exact_pairs"] == 16418

    assert r_f2["lean_kernel_exit_code"] == 0
    assert r_f2["total_unbounded_lean_theorems_emitted"] == 812
    assert r_f2["complemented_state_dual_bisimulations_proved"] == 110
    assert r_f2["recursive_epoch6_composite_theorems_proved"] == 518

    assert r_f3["python_exact_int_ldlt_mismatches"] == 0
    assert r_f3["frontier3a_s256_20x20_interval_ldlt"]["widths_certified_strictly_pd"] == 8
    assert r_f3["frontier3a_s256_20x20_interval_ldlt"]["max_prime_power_reached"] == 509
    assert r_f3["frontier3a_s256_20x20_interval_ldlt"]["active_prime_powers_at_max_width"] == 116
    assert r_f3["frontier3b_evolutionary_20d_testfn_generator"]["walkers_all_evaluations_strictly_positive"] == 16384
    assert r_f3["frontier3b_evolutionary_20d_testfn_generator"]["skew_palindromic_beats_or_equals_raw"] is True

    # Horizon 1..3 Landmark Assertions
    assert r_h1["lean_kernel_exit_code"] == 0
    assert r_h1["epoch6_horizon1_newly_closed_theorems"] == 762
    assert r_h1["epoch6_total_universal_theorems_in_lean4"] == 1799
    assert r_h1["epoch6_total_refuted_theorems_in_lean4"] == 186
    assert r_h1["epoch6_total_candidates_lean4_verified"] == 1985
    assert r_h1["epoch6_lean4_coverage_pct"] == 100

    assert r_h2["lean_kernel_exit_code"] == 0
    assert r_h2["s128_lagarias_instances_certified"] == 5040
    assert len(r_h2["paper_inputs"]) == 3

    assert r_h3["python_exact_int_ldlt_mismatches"] == 0
    assert r_h3["horizon3a_s512_32x32_and_64x64_dirichlet_ldlt"]["matrices_certified_strictly_pd"] == 12
    assert r_h3["horizon3a_s512_32x32_and_64x64_dirichlet_ldlt"]["max_prime_power_reached"] == 2048
    assert r_h3["horizon3a_s512_32x32_and_64x64_dirichlet_ldlt"]["active_prime_powers_at_64x64"] == 340
    assert r_h3["horizon3b_64d_polar_vs_polefree_evolutionary_miner"]["walkers_all_evaluations_strictly_positive"] == 16384
    assert r_h3["horizon3b_64d_polar_vs_polefree_evolutionary_miner"]["polefree_dirichlet_chi4_best"]["negative_coords"] == 0

    # Apex 1..5 Landmark Assertions
    assert r_a1["python_exact_int_ldlt_mismatches"] == 0
    assert r_a1["total_pivots_bit_identical_gpu_cpu_py"] == 1344
    assert r_a1["apex1a_s1024_96x96_and_128x128_dirichlet_ldlt"]["matrices_certified_strictly_pd"] == 12
    assert r_a1["apex1a_s1024_96x96_and_128x128_dirichlet_ldlt"]["max_prime_power_reached"] == 32768
    assert r_a1["apex1a_s1024_96x96_and_128x128_dirichlet_ldlt"]["active_prime_powers_at_128x128"] == 3590
    assert r_a1["apex1a_s1024_96x96_and_128x128_dirichlet_ldlt"]["active_primes_at_128x128"] == 3512

    assert r_a2["python_independent_audit_mismatches"] == 0
    assert r_a2["apex2a_robin_lagarias_1048576"]["lagarias_certified_passes"] == 1048576
    assert r_a2["apex2a_robin_lagarias_1048576"]["lagarias_undecided"] == 0
    assert r_a2["apex2a_robin_lagarias_1048576"]["robin_exceptions_count_in_2_to_5040"] == 27
    assert r_a2["apex2a_robin_lagarias_1048576"]["robin_last_exception_n"] == 5040
    assert r_a2["apex2a_robin_lagarias_1048576"]["robin_certified_passes_in_5041_to_1048576"] == 1043536
    assert r_a2["apex2a_robin_lagarias_1048576"]["robin_undecided_total"] == 0
    assert r_a2["apex2a_robin_lagarias_1048576"]["primes_up_to_1048576"] == 82025
    assert r_a2["apex2b_dedekind_reciprocity_and_franel_farey"]["dedekind_reciprocity_passes"] == 39895
    assert r_a2["apex2b_dedekind_reciprocity_and_franel_farey"]["kubert_distribution_invariance_passes"] == 65536
    assert r_a2["apex2b_dedekind_reciprocity_and_franel_farey"]["franel_farey_orders_certified"] == 256
    assert r_a2["apex2b_dedekind_reciprocity_and_franel_farey"]["coprime_square_vs_farey_identity_verified"] is True

    assert r_a3["python_exact_int_ldlt_mismatches"] == 0
    assert r_a3["apex3a_carry_dictionary_65535_and_s512_weil32_twin"]["f2x_monic_irreducibles_deg_1_to_15"] == 4720
    assert r_a3["apex3a_carry_dictionary_65535_and_s512_weil32_twin"]["z_primes_up_to_65535"] == 6542
    assert r_a3["apex3a_carry_dictionary_65535_and_s512_weil32_twin"]["gauss_necklace_identities_verified"] == 15
    assert r_a3["apex3a_carry_dictionary_65535_and_s512_weil32_twin"]["s512_pivots_bit_identical_gpu_cpu_py"] == 128
    assert r_a3["apex3b_artin_schreier_4096_weil_rh"]["exact_integer_weil_rh_certified"] == 4096
    assert r_a3["apex3b_artin_schreier_4096_weil_rh"]["poincare_duality_direct_point_count_certified"] == 4096

    assert r_a4["python_exact_s512_mismatches"] == 0
    assert r_a4["lean_kernel_exit_code"] == 0
    assert r_a4["apex4a_q16_cem_weil64_generator"]["trajectories_certified_strictly_positive_by_s512"] == 131072
    assert r_a4["apex4a_q16_cem_weil64_generator"]["polar_zeta_strict_improvement_verified"] is True
    assert r_a4["apex4a_q16_cem_weil64_generator"]["pole_free_chi4_strict_improvement_verified"] is True
    assert r_a4["apex4b_q16_bigram_depth5_theorem_synthesizer"]["learned_strictly_beats_unlearned"] is True
    assert r_a4["apex4b_q16_bigram_depth5_theorem_synthesizer"]["theorems_emitted_and_verified_in_lean4"] == 200
    assert r_a4["apex4b_q16_bigram_depth5_theorem_synthesizer"]["non_constant_rhs_theorems"] == 200

    assert r_a5["offline_hipcc_werror_suites_verified"] == 30
    assert r_a5["offline_hipcc_werror_failures"] == 0
    assert r_a5["unified_arena_nodes_total"] == 800

    # Archimedean-model labels: pre-Summit-2 matrices are the Sobolev H^1 surrogate, Summits 2/4/5/6 are the true form
    assert r_e6["note"].endswith("says nothing about analytic L-function zeros.")
    for r_lab in (r_f3, r_h3, r_a1):
        assert r_lab["archimedean_model"].startswith("Sobolev_H1_regularized_majorant")
        assert "NOT the Weil explicit-formula operator" in r_lab["archimedean_model_note"]

    # Summit 1 & Summit 2 Landmark Assertions
    assert r_sm1["python_exact_int_ldlt_mismatches"] == 0
    assert r_sm1["python_exact_s512_li_mismatches"] == 0
    assert r_sm1["summit1a_carlitz_dedekind_vasyunin_reciprocity"]["carlitz_apostol_moment_reciprocity_passes"] == 39895
    assert r_sm1["summit1a_s1024_nbbd_hilbert_distances"]["matrices_certified_pd"] == 10
    assert r_sm1["summit1a_s1024_nbbd_hilbert_distances"]["pivots_bit_identical_gpu_cpu_py"] == 221
    assert r_sm1["summit1a_s1024_nbbd_hilbert_distances"]["strict_monotonic_descent_verified"] is True
    assert r_sm1["summit1a_s512_exact_untruncated_li_coefficients"]["all_certified_strictly_positive"] == 32

    assert r_sm2["python_exact_int_ldlt_mismatches"] == 0
    assert r_sm2["summit2a_cyclotomic_gauss_sum_engine"]["primitive_nonreal_characters_verified"] == 66
    assert r_sm2["summit2a_cyclotomic_gauss_sum_engine"]["gauss_norm_equals_q_passes"] == 66
    assert r_sm2["summit2a_cyclotomic_gauss_sum_engine"]["shifted_gauss_primitivity_passes"] == 66
    assert r_sm2["summit2a_cyclotomic_gauss_sum_engine"]["ramanujan_mobius_euler_passes"] == 66
    assert r_sm2["summit2a_s1024_complex_hermitian_barner_weil_certifier"]["explicit_real_block_64x64_cross_certified"] == 4
    assert r_sm2["summit2a_s1024_complex_hermitian_barner_weil_certifier"]["complex_hermitian_ldls_matrices_certified_pd"] == 8
    assert r_sm2["summit2a_s1024_complex_hermitian_barner_weil_certifier"]["pivots_bit_identical_gpu_cpu_py"] == 640
    assert r_sm2["summit2a_s1024_complex_hermitian_barner_weil_certifier"]["prime_powers_in_max_support"] == 5280

    # Summit 4: TRUE unapproximated Barner-Weil, 24/24 S1024 matrices certified
    assert r_sm4["archimedean_model"] == "TRUE_Barner_Weil_digamma_Laplace_exact_no_Sobolev_surrogate"
    assert r_sm4["python_exact_int_replay_mismatches"] == 0
    assert r_sm4["total_pivots_bit_identical_gpu_cpu_py"] == 4596
    s4a = r_sm4["summit4a_true_barner_weil"]
    assert s4a["matrices"] == 24 and s4a["matrices_certified_pd_by_gershgorin_shifted_ldlt"] == 24
    assert s4a["matrices_certified_pd_by_direct_interval_ldlt"] == 14
    s4b = r_sm4["summit4b_lean_matrix_residual_bridge"]
    assert s4b["lean_exit_code"] == 0 and s4b["lean_diagnostic_chars"] == 0
    assert "bs4_interval_gram_bridge_cert" in s4b["universal_theorems"]
    assert all(ln.endswith("[propext]") for ln in s4b["axioms_per_theorem"])

    # Summit 5: 24/24 Complex Hermitian 256D Barner-Weil Operators + Lean Complex Box Bridge
    assert r_sm5["archimedean_model"] == "TRUE_Barner_Weil_digamma_Laplace_exact_no_Sobolev_surrogate"
    assert r_sm5["python_exact_int_replay_mismatches"] == 0
    assert r_sm5["operators"] == 24 and r_sm5["operators_certified_pd"] == 24
    assert r_sm5["complex_pivots_bit_identical_gpu_cpu_py"] == 2304
    assert r_sm5["real_degrees_of_freedom"] == 4608
    assert len(r_sm5["negative_controls_rejected"]) == 2
    assert all(nc["pd_cert"] == 0 and nc["gpu_cpu_py_agree"] is True for nc in r_sm5["negative_controls_rejected"])
    assert len(r_sm5["cyclotomic_gauss_norm_checks"]) == 8
    assert all(
        c["gauss_norm_q_ok"] == 1 and c["shift_prim_ok"] == 1 and c["ramanujan_ok"] == 1
        for c in r_sm5["cyclotomic_gauss_norm_checks"]
    )
    s5b = r_sm5["lean_complex_hermitian_box_bridge"]
    assert s5b["lean_exit_code"] == 0 and s5b["lean_diagnostics"] == 0 and s5b["banned_tokens_in_code"] == 0
    assert s5b["universal_theorem"] == "bs5_complex_hermitian_box_bridge_cert"
    assert len(s5b["concrete_certificates"]) == 4 and s5b["concrete_block_matches_current_exact_lags"] is True

    # Summit 6: Zero-Dependency In-Lean Certified Barner-Weil Lag Assembly + 6 End-to-End Theorems
    assert r_sm6["lean_compilation"]["exit_code"] == 0
    assert r_sm6["lean_compilation"]["diagnostic_chars"] == 0
    assert r_sm6["lean_compilation"]["leanchecker_replay_ok"] is True
    assert all(v == 0 for v in r_sm6["forbidden_token_counts_in_code"].values())
    s6ax = r_sm6["axiom_audit"]
    assert s6ax["classical_choice_theorems"] == 0 and s6ax["quot_sound_theorems"] == 0
    assert s6ax["sorry_theorems"] == 0 and s6ax["of_reduce_bool_theorems"] == 0
    assert s6ax["zero_axiom_theorems"] + s6ax["propext_only_theorems"] == s6ax["total_theorems_checked"]
    assert r_sm6["in_lean_prime_power_mangoldt_table"]["prime_powers_verified_in_lean"] == 10
    assert r_sm6["in_lean_prime_power_mangoldt_table"]["omitted_prime_powers_in_support"] == 0
    assert r_sm6["in_lean_transcendental_constants_464_check"]["constants_checked"] == 18
    assert r_sm6["in_lean_transcendental_constants_464_check"]["mismatches"] == 0
    s6bw = r_sm6["barner_weil_464_containment_verification"]
    assert s6bw["true_464_in_lean_box_entries_checked"] == 156
    assert s6bw["true_464_in_lean_box_entries_passed"] == 156
    assert s6bw["true_464_in_lean_box_mismatches"] == 0 and s6bw["symmetry_mismatches"] == 0
    assert s6bw["negative_control_perturbed_box"] == "REJECTED_B0"
    assert len(r_sm6["end_to_end_lean_positivity_theorems"]) == 6

    # Multi-Kernel & Zero-Cap `.sat4` v0.3.0 Closure (`r_sm3`, All 26 Suites)
    assert r_sm3["planted_adversarial_refusals_verified"] == 10
    assert r_sm3["gate1_dual_lean_and_leanchecker"]["modules_verified"] == 26
    assert r_sm3["gate1_dual_lean_and_leanchecker"]["leanchecker_replays_passed"] == 52
    assert r_sm3["gate1_dual_lean_and_leanchecker"]["planted_corrupt_olean_refused"] is True
    g2 = r_sm3["gate2_exhaustive_axiom_and_statement_audit"]
    assert g2["classical_choice_theorems"] == 0
    assert g2["quot_sound_theorems"] == 0
    assert g2["sorry_theorems"] == 0
    assert g2["custom_axiom_theorems"] == 0
    assert g2["zero_axiom_theorems"] + g2["propext_only_theorems"] == g2["theorems_audited_by_print_axioms"]
    g3 = r_sm3["gate3_second_independent_rust_kernel_nanoda"]
    assert g3["permitted_axioms"] == ["propext"]
    assert g3["nat_extension_enabled"] is True
    assert g3["summits_4_5_6_sparseCasesOn_helpers"] == 0
    assert g3["planted_corrupted_ndjson_proof_refused"] is True
    g4 = r_sm3["gate4_real_lean_to_sat4_bundle_check"]
    assert g4["bundle_check_exit_code"] == 0
    assert "CHECKED in this command by the importer" in g4["assumption_A2_status"]
    assert g4["dep_mismatch"] == 0 and g4["dep_unresolved"] == 0 and g4["target_bad"] == 0 and g4["parse_failures"] == 0
    assert g4["deps_checked"] == g4["deps_matched"] and g4["deps_checked"] >= 130000
    assert g4["capped_items"] == 0 and g4["missing_dependency_addresses"] == 0 and g4["incomplete_closures"] == 0
    assert g4["nonstd_axioms_seen"] == 0 and g4["units_with_nonstd_axiom"] == 0
    assert g4["propext_binding"]["propext_type_exact"] is True
    assert g4["units_accepted_by_importer"] == g4["checker_status_histogram"]["ACCEPT"]
    assert g4["sbb_theorems_checker_accept_zero_residue"] >= 3800
    assert g4["sbb_theorems_per_unit_accepted"] == g4["sbb_theorems_checker_accept_zero_residue"]
    assert g4["sbb_theorems_bundle_accepted"] >= 2800 and g4["sbb_theorems_closure_accepted"] >= 2800
    assert g4["s4_concrete_certs_bundle_accepted"] == 4 and g4["s5_concrete_certs_bundle_accepted"] == 4
    assert g4["s6_end_to_end_weil_pd_theorems_accepted"] == 6
    assert g4["mutants_rejected"] == 6 and all(m["rejected"] is True for m in g4["mutant_reports"])
    assert g4["statements_absent_from_export"] == 0 and g4["ungrounded"] == 0
    assert r_sm3["unified_arena_nodes_total"] == 824 and r_sm3["unified_arena_constructor_tags_total"] == 99

    print(
        "[PASS] CPU==GPU differential match (0 mismatches) across ALL 41 receipts (Epochs 0..120: "
        "Stages 1..3, Waves 1..16, Tracks 1..3, Frontiers 1..3, Horizons 1..3, Apexes 1..5, and Summits 1..6)"
    )

    # 4. Audit Unified 16-Byte `Node16` Arenas (`arena_epoch104.json` 812/93,
    #    `arena_epoch108.json` 816/95, and `arena_epoch120.json` 824/99)
    def audit_arena(rows, n_nodes, n_tags, label):
        assert len(rows) == n_nodes, f"Expected {n_nodes} nodes in {label}, got {len(rows)}"
        seen = set()
        for nid, (tag, _sa, _ep, a_, b_, c_) in enumerate(rows):
            seen.add(tag)
            if tag in (3, 8, 9, 16):
                assert a_ < nid and b_ < nid and c_ < nid, f"Arena cycle at #{nid}"
            elif tag in tuple(range(10, 16)) + tuple(range(17, n_tags)) + (7,):
                assert b_ < nid and c_ < nid, f"Arena cycle at #{nid}: {(tag, a_, b_, c_)}"
            elif tag == 5:
                assert a_ < nid, f"Arena cycle at #{nid}"
        assert seen == set(range(n_tags)), f"Missing tags in {label}: {set(range(n_tags)) - seen}"
        exe = sum(1 for r in rows if r[0] < 10)
        led = sum(1 for r in rows if r[0] >= 10)
        return exe, led

    for ar_obj, rows_, n_, k_, lab_ in (
        (arena104, a_e104, 812, 93, "arena_epoch104.json"),
        (arena108, a_e108, 816, 95, "arena_epoch108.json"),
        (arena120, a_e120, 824, 99, "arena_epoch120.json"),
    ):
        exe_, led_ = audit_arena(rows_, n_, k_, lab_)
        split_ = ar_obj["node_semantics_split"]
        assert split_["executable_node16_circuit_nodes"] == exe_, f"{lab_}: executable split mismatch"
        assert split_["provenance_dag_ledger_nodes"] == led_, f"{lab_}: ledger split mismatch"
        assert split_["executable_node16_circuit_tags"] == "0..9"
        assert split_["provenance_dag_ledger_tags"] == f"10..{k_ - 1}"
        assert len(ar_obj["tag_histogram"]) == k_
        print(
            f"[PASS] `Node16` arena DAG audit {lab_}: {n_} nodes ({k_} tags 0..{k_ - 1}) strictly acyclic; "
            f"{exe_} executable circuit nodes (tags 0..9) + {led_} provenance ledger nodes (tags 10..{k_ - 1})"
        )
    assert a_e108[:812] == a_e104, "arena_epoch108 must extend arena_epoch104 unchanged"
    assert a_e120[:816] == a_e108, "arena_epoch120 must extend arena_epoch108 unchanged"

    # 5. Audit `README.md` against `GEMINI.md` Rule 2 GitHub Markdown math formatting rules
    readme_file = ROOT / "README.md"
    assert readme_file.exists()
    audit_readme_github_math(readme_file)
    print("[PASS] `README.md` passes `GEMINI.md` Rule 2 GitHub Markdown math compatibility audit")

    # 6. Audit & check all 26 zero-dependency Lean 4 files via `lean.exe`
    BIN_DIR.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ)
    env["LEAN_NUM_THREADS"] = "1"
    env["LEAN_PATH"] = str(BIN_DIR)
    for fname, emit_olean in LEAN_FILES:
        fpath = LEAN_DIR / fname
        clean_src = strip_lean_comments(fpath.read_text(encoding="utf-8"))
        for forbidden in ("sorry", "axiom", "Mathlib", "Nat.", "Int."):
            if forbidden in clean_src:
                raise AssertionError(f"Forbidden token '{forbidden}' in {fpath}")
        cmd = [str(LEAN_EXE)]
        if emit_olean:
            cmd.extend(["-o", str(BIN_DIR / fname.replace(".lean", ".olean"))])
        cmd.append(str(fpath))
        res = subprocess.run(cmd, capture_output=True, text=True, env=env)
        if res.returncode != 0 or res.stdout.strip() or res.stderr.strip():
            raise AssertionError(f"Lean check failed on {fname}:\n{res.stdout}\n{res.stderr}")
        print(f"[PASS] Lean 4 kernel verified {fname} (0 errors, 0 warnings, 0 sorry, 0 Mathlib/Nat/Int)")

    # 7. Live standalone `v4check.exe` spot-check on REAL SiliconBigBang `.sat4` theorem units,
    #    mutants m00..m03, and the real `bundle-receipt.json` + `summary.txt` + `emit/summary.json`
    assert V4CHECK_EXE.exists(), f"Missing standalone checker {V4CHECK_EXE}"
    bundle_receipt_path = S3_BUNDLE_DIR / "bundle-check" / "bundle-receipt.json"
    summary_txt_path = S3_BUNDLE_DIR / "bundle-check" / "summary.txt"
    emit_summary_path = S3_BUNDLE_DIR / "emit" / "summary.json"
    assert bundle_receipt_path.exists() and summary_txt_path.exists() and emit_summary_path.exists()

    brc = json.loads(bundle_receipt_path.read_text(encoding="utf-8"), parse_float=reject_float)
    assert brc["exit_code"] == 0 and brc["refusal"] == ""
    assert [x for x in brc["assertions"] if x["id"] == "A2"][0]["status"].startswith("CHECKED in this command by the importer")
    assert brc["importer"]["dep_mismatch"] == 0 and brc["importer"]["dep_unresolved"] == 0
    assert brc["importer"]["target_bad"] == 0 and brc["importer"]["parse_failures"] == 0
    assert brc["importer"]["units_accepted"] == brc["checker_status_histogram"]["ACCEPT"]

    # emit/summary.json is emitted by atom-emit (contains timing fields); verify units_capped == 0
    emit_sum = json.loads(emit_summary_path.read_text(encoding="utf-8"))
    assert int(emit_sum["units_capped"]) == 0, f"Expected 0 capped units, got {emit_sum['units_capped']}"

    summary_txt = summary_txt_path.read_text(encoding="utf-8")
    assert "distinct dependency addresses declared by no unit of the set 0 " in summary_txt
    assert "whose dependency closure is incomplete (a dependency declared by no unit of the set; never accepted): 0" in summary_txt
    assert "axiom constants seen as DEPS kind AXIOM 1; standard 1; non-standard 0 []" in summary_txt
    assert "units whose closure contains a non-standard axiom 0" in summary_txt

    names_status = S3_BUNDLE_DIR / "sbb-names-status.jsonl"
    status_by_name = {}
    n_acc = 0
    with names_status.open(encoding="utf-8") as fh:
        for ln in fh:
            row = json.loads(ln, parse_float=reject_float)
            status_by_name[row["name"]] = row
            if row["kind"] == "thm" and row["unit_status"] == "ACCEPT" and row["residue_atoms"] == 0:
                n_acc += 1
    assert n_acc >= 3800, f"ACCEPT/0-residue SiliconBigBang theorems {n_acc} < 3800"

    flagship_spot_names = [
        ("SiliconBigBang.s4_zeta_cusp_cert", True),
        ("SiliconBigBang.s5_chi_5_cert", True),
        ("SiliconBigBang.s6_h4n4_m4_cert", True),
        ("SiliconBigBang.bs6_hur_pi4_ok", True),
        ("SiliconBigBang.bs6_chi4_in_lean_assembled_weil_pd", False),
        ("SiliconBigBang.bs6_chi5_n6_in_lean_assembled_weil_pd", False),
    ]

    units_jsonl = S3_BUNDLE_DIR / "emit" / "units.jsonl"
    unit_by_decl = {}
    for ln in units_jsonl.read_text(encoding="utf-8").splitlines():
        if ln.strip():
            u = json.loads(ln, parse_float=reject_float)
            unit_by_decl.setdefault(u["key"], u)

    spot = 0
    for f_name, req_bundle_acc in flagship_spot_names:
        assert f_name in status_by_name, f"Missing flagship theorem {f_name} in sbb-names-status.jsonl"
        row = status_by_name[f_name]
        assert row["unit_status"] == "ACCEPT" and row["residue_atoms"] == 0 and row["accepted"] is True, row
        if req_bundle_acc:
            assert row["bundle_accepted"] is True, f"Expected bundle_accepted=True on {f_name}: {row}"
        u = unit_by_decl[row["address"]]
        upath = S3_BUNDLE_DIR / "emit" / u["file"]
        rv = subprocess.run([str(V4CHECK_EXE), str(upath), "--json"], capture_output=True, text=True)
        assert rv.returncode == 0, f"v4check failed on {f_name} ({upath.name})"
        rj = json.loads(rv.stdout, parse_float=reject_float)
        assert rj["status"] == "ACCEPT" and rj["code"] == 0
        assert rj["receipt"]["placeholders_total"] == 0
        spot += 1
    assert spot == len(flagship_spot_names)

    muts = S3_BUNDLE_DIR / "mutants"
    for mname, exp_rc in (
        ("m00_bad_magic.sat4", 2),
        ("m01_flip_body_byte.sat4", 2),
        ("m02_header_budget_over_cap.sat4", 14),
        ("m03_truncated.sat4", 2),
    ):
        rm = subprocess.run([str(V4CHECK_EXE), str(muts / mname)], capture_output=True, text=True)
        assert rm.returncode == exp_rc, f"Mutant {mname} expected rc={exp_rc}, got {rm.returncode}"
    print(
        f"[PASS] Live `v4check.exe` ACCEPTed {spot} flagship SiliconBigBang theorem `.sat4` units; {n_acc} theorems ACCEPT/0 residue; "
        f"bundle-receipt A2 CHECKED (exit 0, 0 capped, 0 nonstd axioms); m00..m03 mutants refused"
    )

    # 8. Check repo cleanliness (no files > 1 MB inside `silicon-big-bang-20261118`)
    oversized = [p for p in ROOT.rglob("*") if p.is_file() and p.stat().st_size > 1_000_000]
    if oversized:
        raise AssertionError(f"Oversized (>1 MB) files in workspace: {oversized}")
    print("[PASS] Workspace cleanliness check (0 files > 1 MB in repo)")

    print(
        f"\nALL PURE-SILICON BIG BANG VERIFICATION GATES PASSED "
        f"(Epochs 0..120 | Stages 1..3 + Waves 1..16 + Tracks 1..3 + Frontiers 1..3 + Horizons 1..3 + Apexes 1..5 + Summits 1..6 | "
        f"{len(a_e120)} Unified Nodes | 34 HIP Suites | 80 JSON Artifacts (41 Receipts) | 26 Lean Kernel Suites | real .sat4 v0.3.0 bundle-check, 0 capped, A2 checked)."
    )
    print(
        "Note: Finite-n and fixed-width / bounded-prime-power results say nothing about the zeros of "
        "zeta(s) or L(s, chi) over Q; no route to RH or GRH is claimed."
    )


if __name__ == "__main__":
    main()
