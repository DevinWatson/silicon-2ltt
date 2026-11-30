# `math-big-bang-v2` — Pure-Silicon Dual-Checked Proof Kernel & Frontier Discovery Stack

> [!IMPORTANT]
> **Explicit Scientific Scope & Honesty Statement (`AGENTS.md`):**
> - **No route to proving or disproving the Riemann Hypothesis (RH) or `$P \neq NP$` is claimed, and none is known.**
> - **GPU search never certifies a theorem.** Every GPU kernel is strictly an untrusted search/discovery engine whose candidates are replayed bit-exactly on CPU and compiled into self-contained `.slab` proof objects independently checked by **two separate implementations (C99 and Rust) pinned to opposite AMD L3 CCXs** with fresh 128-bit challenge nonces.
> - **Finite and fixed-width certifications say nothing about asymptotic conjectures or zeta zeros:** finite matrix-multiplication tensor-rank upper bounds (`GF(2)`, `$\mathbb{Z}$`, `$\mathbb{F} _ 3$`), finite Ramsey lower bounds (`$R(s, t) \ge n + 1$`), finite Boolean/S-Box circuit bounds, finite magma/bit-vector witnesses, and fixed-width Weil positivity (`$W _ {16} > 0$`, `$W _ {32} > 0$`) prove strictly the exact finite statements recorded in their `.slab` DAGs.
> - **`Spec_P_ne_NP_v2` formalizes the unbounded statement and elementary sanity/anti-vacuity/step-bound invariants only; it constitutes zero progress toward separating `$P$` and `$NP$`.**

---

## 1. Architecture: `2LTT-SILICON-A+B` Dual-Checked Kernel

`math-big-bang-v2` implements **SLIR v3.3 (`2LTT-SILICON-A+B`)**, a content-addressed binary dependent type theory with a strict two-level stage separation (Fibrant `Sort(F, u)` vs. Exo/Strict `Sort(S, u)` with `K_s`) and a built-in deterministic pure-integer register machine (`SilVM-0`) for certified binary computation:

- **Authoritative specifications:**
  - Module A core & primitive silicon layer (`caps = 0`, opcodes `0x01..0x70`): [`spec/2LTT-SILICON-A.md`](spec/2LTT-SILICON-A.md)
  - Module B Cubical (`caps = 1`, opcodes `0x80..0xAD`, interval `I`, `Path`, `Transp`, `HComp`, `Glue`, `Pushout`, `SetQuot`, `PropTrunc`, `IM`): [`spec/2LTT-SILICON-B.md`](spec/2LTT-SILICON-B.md)
  - Wire format (Zone-A `.slab` + optional Zone-B metadata): [`spec/SLIR-v3.md`](spec/SLIR-v3.md)
- **Independent Dual Checkers (Opposite-CCX `C99 == Rust` Parity):**
  - **C99 Checker:** [`check/siv3_check.c`](check/siv3_check.c) (Module A) and [`check_b/siv3_cubical_check.c`](check_b/siv3_cubical_check.c) (Module B Cubical), compiled cleanly with zero floating-point instructions (`inspect_x86_object == []`).
  - **Rust Checker:** [`crates/`](crates/) (`siv3-kernel`, `siv3-cubical`, `siv3` CLI).
  - **Reference Oracle & Independent Binary Auditor:** [`units/ref_oracle.py`](units/ref_oracle.py) and standalone zero-float C99/Python `.slab` pretty-printer & Two-Bucket Axiom Auditor [`hunts_r3/foundations/siv3_pp.c`](hunts_r3/foundations/siv3_pp.c) / [`siv3_pp.py`](hunts_r3/foundations/siv3_pp.py).

---

## 2. Pure-Silicon Verification Discipline (`verify_v3.py`)

Every source file, compiled object, GPU `.hsaco` binary, Markdown document, and evidence receipt is governed by [`verify_v3.py`](verify_v3.py) (24/24 Tier-0 self-test canaries rejected):

1. **Zero Floating Point Anywhere on the Cert Plane:** `verify_v3.scan_python_file`, `scan_c_or_hip_file`, `strict_json_loads`, `inspect_x86_object` (`0` `_fltused`, `0` x86 FP/SSE/AVX float ops), and `inspect_hsaco_file` (`0` FP ops, `0` `v_div`, `0` scratch/spills) enforce pure-integer binary arithmetic end-to-end.
2. **Opposite-CCX Dual Verification with Fresh Nonces:** Every accepted `.slab` is verified concurrently by `siv3_check_gcc_o2.exe` (pinned to AMD L3 CCX 0, `0xff`) and `siv3.exe` (pinned to AMD L3 CCX 1, `0xff00`) with a fresh 128-bit nonce, requiring identical cryptographic receipts (`R_N`, item count, and `SilVM-0` step count).
3. **Two-Bucket Axiom Transparency (`siv3_pp`):** Every binary `.slab` can be inspected directly from disk without trusting any Python generator, explicitly separating:
   - **Bucket 1:** `0x52` (`OP_SILVM_EXEC`) and all 30 primitive silicon axioms `0x53..0x70` (`OP_AX_*`);
   - **Bucket 2:** `axiom_mask` bits, top-level Pi-spine `lem_strength` (`"none" | "hprop" | "type_level"`), and structural warnings (`WORD64_IN_CLAIM_TYPE`, `WORDSLICE_IN_CLAIM_TYPE`, `SILVM_IN_CLAIM_TYPE`, `STRONG_LEM_WITH_CUBICAL`).
4. **Repository Hygiene:** Always run Python with `PYTHONDONTWRITEBYTECODE=1` and `python -B`; `0` `__pycache__` directories; every tracked repo file `< 1,000,000 B` (large binary slabs, `.hsaco`, `.exe`, and run queues live under `E:\math-big-bang-v2\`).

---

## 3. Repository Layout

| Directory / File | Role |
| :--- | :--- |
| [`spec/`](spec/) | Formal specifications (`2LTT-SILICON-A.md`, `2LTT-SILICON-B.md`, `SLIR-v3.md`). |
| [`check/`](check/), [`check_b/`](check_b/), [`crates/`](crates/) | Independent C99 and Rust dual checkers (Module A + Module B Cubical). |
| [`verify_v3.py`](verify_v3.py) | Master static, binary, HSACO, JSON, Markdown, and BLAKE3 verifier (`24/24` self-test). |
| [`units/`](units/), [`proposers/`](proposers/), [`kernels/`](kernels/), [`atlas/`](atlas/), [`bench/`](bench/) | Sealed Phase 1–3 proof builders, `SilVM-0` assembler, `DBall<4>` arithmetic, Cubical builders, and benchmark suites. |
| [`hunts/`](hunts/) | Round-1 frontier hunts (Circuit lower bounds `Hunt A`, Weil/Li/Beurling `Hunt B`, Alien identities `Hunt C`). |
| [`hunts_r2/`](hunts_r2/) | Round-2 native C++/HIP dual-stream harvester (`r2_harvester.cpp`) and pure-integer Windows PDH GPU governor (`governor_r2.py`). |
| [`hunts_r3/`](hunts_r3/) | Round-3 / 3.5 / 4 orchestrator (`run_r3_hunt.py`), foundations (`foundations/`), and frontier tracks (`tensor_f2/`, `tensor_z/`, `comb_ckt/`, `silicon_native/`). |
| [`metatheory_lean4/`](metatheory_lean4/) | Round-4 external Lean 4.36.0 mechanization of `2LTT-SILICON-A` core soundness & all 30 primitive silicon axioms (zero Mathlib). |
| [`evidence/`](evidence/), [`tests/`](tests/) | Sealed pure-integer verification receipts and clean-room off-Cert-Plane oracles. |
| [`CODE_REVIEW_2026-11-23.md`](CODE_REVIEW_2026-11-23.md) | Independent code review whose 4 findings (2 P1, 2 P2) were resolved and regression-tested. |

---

## 4. Verified Milestones (Phases 1–3 & Rounds 1–3.5)

| Milestone | Scope & Key Verified Results | Receipt / Report |
| :--- | :--- | :--- |
| **Phase 1–3 Core Kernel & Cubical** | `148/148` Module-A exploit matrix exact-pinned (`C99 == Rust` code parity `148/148`, `0` ASan/UBSan crashes), `25/25` soundness mutants killed; Module-B Cubical `CB01..CB24` verified in both C99 and Rust (`PASS`); `verify_v3.py --self-test` `24/24` canaries rejected. | [`step1c_soundness_matrix.json`](evidence/step1c_soundness_matrix.json), [`step3b_cubical_c99.json`](evidence/step3b_cubical_c99.json), [`step3b_cubical_rust.json`](evidence/step3b_cubical_rust.json) |
| **Round 1 (`hunts/`)** | **Hunt A:** closed all-`$n$` `$B _ 2$` (`$3n \le s + 4d$`, `3072 q10`) and `$U _ 2$` (`$16n/5$`, `3276 q10`) circuit lower bounds (`0` Bucket-1 axioms); **Hunt B:** fixed-width `DBall<4>` Weil positivity & `$\mathrm{Li} _ {1..32}$` / Lagarias–Robin checks; **Hunt C:** universal Module-A and Module-B Cubical identities. | [`hunt_a_pvsnp.json`](evidence/hunts/hunt_a_pvsnp.json), [`hunt_b_rhmin.json`](evidence/hunts/hunt_b_rhmin.json), [`hunt_c_alien.json`](evidence/hunts/hunt_c_alien.json) |
| **Round 2 (`hunts_r2/`)** | 30-minute 3-slot RX 7900 XTX burn-in (`31,365 / 31,365` batches certified, `1.355T` evals, `PASS`) establishing the frozen `r2_harvester.exe` + `governor_r2.py` engine. | [`burnin_summary.json`](evidence/hunts_r2/burnin_summary.json) |
| **Round 3 Foundations (`hunts_r3/foundations/`)** | Standalone zero-float `siv3_pp.exe` == `siv3_pp.py` (`50` real slabs byte-exact); unbounded finite-table `Spec_P_ne_NP_v2` (`15` items, `PrefixExt`, `LEM_Prop` + `LEM_hProp`, `0` Bucket-1 axioms); 100% kernel-internal `DBall<4>` Weil `$W _ {16} > 0$` & `$W _ {32} > 0$` (`20` pure-integer inputs, `0/136` escapes vs 1024-bit `flint.arb`); honest DMV Beurling audit (`11/12` leaks on Round-2 `$I _ {\mathrm{R2}}$`). | [`FOUNDATIONS_AUDIT_REPORT.md`](hunts_r3/foundations/FOUNDATIONS_AUDIT_REPORT.md) |
| **Round 3 Hybrid (`r3_hybrid_30m_20261123`)** | 30 min @ `89.39%` governed duty, `34,949 / 34,949` batches `7/7` cryptographically bound, `876.1B` evals, **`79` dual-CCX `.slab`s**: `tensor_f2` (`<3,3,3>` r23, `<3,3,4>` r29 WR-tied, `<3,4,4>` r39, `<3,4,5>` r49), `tensor_z` (`12` exact `$\mathbb{Z}$`/`$\mathbb{F} _ 3$` slabs), `silicon_native` (`60` slabs across equational magma theorems, `n=6` Bent/balanced Boolean circuits, and `BVLRATR3` bit-vector identities). | [`r3_hybrid_30m_summary.json`](evidence/hunts_r3/r3_hybrid_30m_summary.json) |
| **Round 3.5 Camp-3.5A (`r35_campA_30m_20261123`)** | 30 min @ `89.09%` governed duty, `31,797 / 31,797` batches bound, `1.283T` evals, **`22` `.slab`s**: `tensor_f2` reaches **`<3,4,5>` r48** and **`<4,4,5>` r63** (`<4,4,4>` r49); `comb_ckt` certifies `R(4,5) >= 25` calibration + AES (`G113/A32`), `GF(64)` inverse (`G71/A21`), and SKINNY-4 (`G13/A4`) S-Box circuits. | [`r35_campA_30m_summary.json`](evidence/hunts_r3/r35_campA_30m_summary.json) |
| **Round 3.5 Camp-3.5B (`r35_campB_30m_20261123`)** | 30 min @ `88.55%` governed duty, `30,727 / 30,727` batches bound, `631.9B` evals, **`59` `.slab`s**: `tensor_z` drops **`<3,4,4>` to rank 39** over both exact `$\mathbb{Z}$` and `$\mathbb{F} _ 3$`; `silicon_native` certifies `64` non-trivial magma theorems (`eq_1a`), `2,565` sharp order-minimal magma separations (`eq_1b`), `9` `n=6` Boolean Pareto cells (`bool6`), and `8/8` `BVLRATR3` targets. | [`r35_campB_30m_summary.json`](evidence/hunts_r3/r35_campB_30m_summary.json) |

---

## 5. Round-4 Workstreams

1. **Foundations, Auditor & Orchestrator Hardening (`hunts_r3/foundations/`, `hunts_r3/run_r3_hunt.py`):**
   - `run_r3_hunt.py`: per-hunt `--min-iters` floors (`512 / 96 / 8 / 6`, preventing Camp-3.5A `tensor_z` `inner_iters=5` collapse) + `comb_ckt` `initial_inner_iters = 16`, default `arena_mb` capped at `1536` (`128` for `comb_ckt`, preventing Camp-3.5B `18.73 GiB / 24 GiB` VRAM near-miss), `--merge-drained-run` metadata preservation, and `8/8` regression self-test.
   - `spec_p_ne_np_v2.py`: explicit `PrefixExt(L)` predicate + `LEM_hProp` (`IsProp P -> Or P (P -> Empty)`) alongside Module-A `LEM_Prop` (`15` dual-CCX items, `0` Bucket-1 axioms, `0` warnings).
   - `siv3_pp.c` / `siv3_pp.py`: `lem_strength` (`"none" | "hprop" | "type_level"`) + `STRONG_LEM_WITH_CUBICAL` warning, 100% byte-exact parity.
2. **External Lean 4.36.0 Metatheory (`metatheory_lean4/`):**
   - Zero-Mathlib Lean 4.36.0 / Lake 5.0.0 project formalizing `2LTT-SILICON-A` syntax, typing, all 30 primitive silicon axioms (`0x53..0x70`), semantic soundness, relative consistency (`¬ Nonempty (HasType [] t .Empty)`), and classical Module-A `LEM_Prop` / `LEM_hProp` consistency (with Lake build artifacts kept outside the repo under `E:\math-big-bang-v2\metatheory_lean4_build`).
3. **Frontier GPU + Exact SAT Tracks (`hunts_r3/{tensor_f2,tensor_z,comb_ckt,silicon_native}/`):**
   - Re-seeded Round-4 kernels (`arena_mb = 1536`, `0` FP, `0` `v_div`, `0` scratch/spills) paired with pure-integer exact `CaDiCaL 2.1.2` local rank-reduction / synthesis and dual-CCX `.slab` certification.

---

## 6. Verification & Reproduction Commands (CPU-Only)

All commands below run on CPU without touching the GPU; always set `PYTHONDONTWRITEBYTECODE=1` and `-B`:

```powershell
$env:PYTHONDONTWRITEBYTECODE = "1"

# 1. Master verifier self-test (24/24 Tier-0 canaries rejected)
python -B verify_v3.py --self-test

# 2. Orchestrator P1 #2 cross-run + Round-4 infra regression test (8/8 PASS)
python -B hunts_r3/run_r3_hunt.py --self-test-cross-run

# 3. CPU-only pre-flight check (HSACO ISA, zero-float certifier scans, r2_harvester --self-test-cpu)
python -B hunts_r3/run_r3_hunt.py --dry-run --hunts tensor_f2,tensor_z,silicon_native

# 4. Rebuild & dual-CCX verify Spec_P_ne_NP_v2 (15 items, C99 == Rust + siv3_pp parity)
python -B hunts_r3/foundations/spec_p_ne_np_v2.py

# 5. Inspect any binary .slab directly with the standalone zero-float C99 auditor
E:\math-big-bang-v2\hunts_r3\bin\siv3_pp.exe E:\math-big-bang-v2\hunts_r3\foundations\spec_p_ne_np_v2.slab
E:\math-big-bang-v2\hunts_r3\bin\siv3_pp.exe --json E:\math-big-bang-v2\hunts_r3\foundations\spec_p_ne_np_v2.slab

# 6. Dual-CCX verify any .slab directly with both independent checkers
E:\math-big-bang-v2\bin\c99\siv3_check_gcc_o2.exe verify E:\math-big-bang-v2\hunts_r3\foundations\spec_p_ne_np_v2.slab --nonce 0123456789abcdef0123456789abcdef
E:\math-big-bang-v2\cargo-target\release\siv3.exe verify E:\math-big-bang-v2\hunts_r3\foundations\spec_p_ne_np_v2.slab --nonce 0123456789abcdef0123456789abcdef

# 7. Rust kernel unit tests
cargo test --release
```


## 7. Round-5, Novel Targets, `.slab` -> Lean 4 Bridge & Component Status

### 7.1 Additional Directories & Bridges
- **`hunts_r5/`**: Round-5 frontier campaigns (`SBOXSLP5` S-box synthesis, `tensor_f2`, `tensor_z`, `silicon_native`, `ramsey_wr`). Note: AES `107G/32A` in the `{AND, XOR, XNOR}` gate basis (with XNOR folding) is classified as a **Certified Known Bound / Calibration** relative to Boyar–Peralta (2010, `113G`), Maximov–Ekstrand (2019, `109G`), and Jain et al. (2026, `106G`), rather than an unqualified strict improvement over Jain (2026).
- **`novel_targets_20261124/`**: Constant-weight binary code (`A(n, d, w)`), Ramsey, Schur, and exact flag-algebra / tournament SDP certification pipelines (`pass3/`, `pass4/`). Baseline `A(n, 8, 8)` tables are explicitly annotated against **August 2026 Rosin & Echols (`arXiv:2608.13906`)** so static `Andw.html` snapshots are not confused with post-August-2026 literature records.
- **`.slab` -> Lean 4.36.0 Certificate Bridge (`tools/export_slab_to_lean4.py` -> `metatheory_lean4/Silicon2LTT/ExportedCerts.lean`)**: Parses binary Module-A (`caps = 0`, `axiom_mask = 0x0000`) `.slab` slabs directly via `units.slir_v3.decode_slab`, synthesizes explicit constructive `HasType [] body ty` derivations, and proves `Nonempty (SemValid [] body ty)` via `Silicon2LTT.Soundness.soundness_typing` (8 flagship golden slabs / 32 items, `lake build --wfail` clean with `0` `sorry`, `0` warnings, and `#print axioms <= [propext, Quot.sound]`).

### 7.2 Component Status & Scope Classification
- **Archived / Deprecated (`SILICON-GENESIS` / `Hunt C` Alien Math / `WMMAProposer`)**: `proposers/wmma_proposer.py`, `proposers/train/lakatos_selfplay.py`, and `hunts/hunt_c_alien/retrain_int8.py` are **archived / deprecated** as research prototypes. Their feature encoders have been unified into a strictly causal encoder (`encode_causal_features_i8` / `encode_mtraj_record_causal_i8`) with post-hoc ground-truth fields removed and regression-tested in `tests/test_causal_feature_invariance.py`.
- **Frozen Arithmetic Benchmarks (Finite-`N` RH Positivity Tracks)**: `Hunt B` (`DBall<4>` Weil positivity, `Li`, Lagarias–Robin) and kernel-internal finite-`N` Weil checks (`W16`, `W32`) are **frozen arithmetic benchmarks** for fixed-width interval certification and carry no claim regarding the zeros of `zeta(s)` or `L(s, chi)`.
- **Experimental Opt-In (Module B Cubical, `caps = 1`)**: `check_b/siv3_cubical_check.c` and `crates/siv3-cubical/` (`#![no_std]`, `#![forbid(unsafe_code)]`) are **experimental opt-in** extensions; Module A (`caps = 0`) remains the sole mechanized soundness target under `metatheory_lean4/`.
