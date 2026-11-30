# Round-3 / Round-4 Foundational & Statement-Audit Report (`hunts_r3/foundations/`)

> [!IMPORTANT]
> **Explicit Scope & Scientific Honesty Statement (`AGENTS.md`):**
> - **No route to proving or disproving RH or `$P \neq NP$` is claimed, and none is known.**
> - **Finite-width Weil positivity (`$W _ {16} > 0$`, `$W _ {32} > 0$`) and Beurling tests say NOTHING about Riemann zeta zeros.**
> - **`Spec_P_ne_NP_v2` formalizes the unbounded statement (with prefix-extensionality and both Module-A `LEM_Prop` and Univalence-safe `LEM_hProp`) plus basic sanity/anti-vacuity/step-invariant theorems (`PARITY`, `$P \subseteq NP$`, no mod-`$2^{64}$` wraparound); it constitutes zero progress toward separating `$P$` and `$NP$`.**
> - **External mechanization of `2LTT-SILICON-A` core metatheory + the 30 primitive silicon axioms in Lean 4.36.0 is a dedicated Round-4 workstream (`metatheory_lean4/`); Module B Cubical (`Glue`/Univalence) metatheory and C99/Rust binary-to-spec refinement remain open future work.**

---

## Executive Summary

Track 1 (`hunts_r3/foundations/` + `hunts_r3/run_r3_hunt.py`) addresses Classical Mathematician Critiques #1, #2, #3, and #5 from the Round-2 audit, all four findings from `CODE_REVIEW_2026-11-23.md`, and the Round-3.5 / Round-4 operational and type-theory upgrades, while leaving all sealed Phase 1–3, Round-1 `hunts/`, and Round-2 `hunts_r2/` files untouched.

| Critique / Finding | Diagnosis | Round-3 / Round-4 Resolution | Honest Residual Status |
| :--- | :--- | :--- | :--- |
| **#1 Axiom Ambiguity, Opaque Binary `.slab` & LEM Strength** | Reporting `axiom_mask = 0x0000` concealed internal silicon primitive opcodes (`0x52` `OP_SILVM_EXEC`, `0x53..0x70` `OP_AX_*`), `.slab` statements were unreadable without Python generators, and `LEM_Prop` vs `LEM_hProp` was not distinguished mechanically. | Built standalone zero-float C99 binary `.slab` pretty-printer & Two-Bucket Axiom Auditor (`siv3_pp.c` -> `siv3_pp.exe`) + byte-identical Python reference (`siv3_pp.py`). Round 4 adds **`lem_strength`: `"none" \| "hprop" \| "type_level"`** and **`STRONG_LEM_WITH_CUBICAL`** warning if `type_level` co-occurs with `has_cubical_in_claim_type`. Verified byte-exact across **50 real `.slab` slabs** (25 Mod-A + 25 Mod-B Cubical) and 3 synthetic Cubical LEM tests. | **Transparency, two-bucket audit & LEM-strength auditing closed.** Round 4 adds Lean 4.36.0 `2LTT-SILICON-A` core mechanization (`metatheory_lean4/`); Mod-B Cubical & C99/Rust binary refinement remain **open future work**. |
| **#2 Bounded 64-Bit `Spec_P_ne_NP_v1`, Code Review P1 #1, Prefix-Extensionality & `LEM_hProp`** | `units/complexity/silvm_time_complexity.py` wrapped lengths mod `$2^{64}$`; initial v2 draft used an unrestricted higher-order `delta`; languages lacked an explicit prefix-extensionality constraint; only strong Module-A `LEM_Prop` was formalized. | Built `hunts_r3/foundations/spec_p_ne_np_v2.py` -> `spec_p_ne_np_v2.slab`: concrete first-order finite transition table (`TM := (q_pred, q_acc, q_rej, tlen, TransTable tlen)`, **0** function arrows in `TM`, `$Q = \mathrm{succ}(q _ {\mathrm{pred}})$`, 3-symbol alphabet `$\{0, 1, 2\}$`), unbounded `Nat` polynomials, explicit **`PrefixExt(L)`** in `InP`/`InNP`/`Spec_P_ne_NP_v2`, AND both Module-A `LEM_Prop` and Univalence-safe **`LEM_hProp`** (`IsProp P -> Or P (P -> Empty)`). **0** `Word64`/`WordSlice`/`SilVM`, **0** Bucket-1 axioms, **0** warnings, dual-CCX verified (`15` items, `552 ms`). | **Statement-encoding, unbounded-step, prefix-extensionality & `LEM_hProp` gaps closed.** Strictly Module A (`caps = 0`, no Univalence). Proves sanity, anti-vacuity, prefix-extensionality, and step-bound invariants only; zero progress toward `$P \neq NP$`. |
| **#3 Externally Imported `flint.arb` Tables in Weil `.slab`** | Round-2 Weil positivity slabs imported precomputed `flint.arb` tables via `WORD_SLICE_LIT`, leaving matrix assembly outside the trusted kernel. | Built `hunts_r3/foundations/kernel_internal_weil.py`: a single 7,432-instruction Module-A `SilVM-0` program taking **strictly 20 pure integers** (`magic, N, T_aut, 16, 2..53`), verifying primality and computing `$\ln p$`, `$\pi$`, `$\gamma$`, `$c _ {\mathrm{arch}}$`, `$I _ 0$`, Toeplitz rows, and outward-rounded `DBall<4>` `LDLT` inside `SilVM-0` (`$W _ {16} > 0$` & `$W _ {32} > 0$`), dual-CCX verified + **0/136 escapes** vs 1024-bit `flint.arb` oracle. Round 4 removes the dead unused `SubVM.call()` stub and re-verifies `kernel_internal_weil_z16.slab` dual-CCX. | **Internal construction gap closed** for `$N = 16, 32$` at `$T = 2$`. Fixed-width positivity says nothing about RH. |
| **#5 Synthetic Non-Positive-Measure Beurling Proxies** | Round-2 tested the 7-term `Li` filter against synthetic trigonometric perturbations rather than genuine discrete positive-measure Beurling generalized prime systems. | Constructed **12 genuine positive-measure discrete DMV Beurling generalized prime systems** (`561` to `13,452` explicit discrete primes each, certified positive prime-power measures and certified off-line zeta zeros) in clean-room `tests/oracles/oracle_r3_weil_internal.py` and tested Round-2 `$I _ {\mathrm{R2}}$` honestly. | **Honest negative finding:** Round-2 `$I _ {\mathrm{R2}}$` **FAILS** with **11/12 LEAKS** (false positives) and only **1/12 KILLED**, including leaks where `$\mathrm{Li} _ {19} < 0$`. |
| **Round-3.5 Camp-3.5A/B Orchestrator Hardening (`run_r3_hunt.py`)** | Camp-3.5A experienced a `tensor_z` `inner_iters=5` adaptive collapse; Camp-3.5B peaked at `18.73 GiB / 24 GiB` VRAM with `1792 MiB/stream`; `--merge-drained-run` overwrote `arena_mb_per_stream` and `streams_per_slot` with CLI defaults; Round-4 `r3_comb_ckt.hip` 32-lane upgrade (~`19.7 ms/iter`) tripped the `1,500 ms` Batch-1 hard stop at `initial_inner_iters=96`. | Round 4 wires calibrated per-hunt **`--min-iters`** floors (`tensor_f2: 512`, `tensor_z: 96`, `comb_ckt: 8`, `silicon_native: 6`, CLI-overridable and clamped `<= initial inner_iters`), calibrates `comb_ckt` `initial_inner_iters = 16`, caps default `arena_mb` to **`1536`** (`128` for `comb_ckt`), fixes `merge_drained_summary` metadata preservation, and extends `--self-test-cross-run` to **8/8 PASS**. | **Orchestrator hardening & Round-4 Batch-1 calibration closed.** |

---

## 1. Deliverable 1: Standalone Binary `.slab` Pretty-Printer & Two-Bucket Axiom Auditor (`siv3_pp`)

### Architecture & Implementation

- **C99 binary:** [`hunts_r3/foundations/siv3_pp.c`](siv3_pp.c) (`89,864 B`) compiled with MinGW `gcc -O2 -std=c99 -Wall -Wextra -Werror -D__USE_MINGW_ANSI_STDIO=1` into `E:\math-big-bang-v2\hunts_r3\bin\siv3_pp.o` (`59,229 B`) and static `E:\math-big-bang-v2\hunts_r3\bin\siv3_pp.exe` (`139,705 B`, BLAKE3 `11247b4e9c5d0d7a7d13023fdf616970a3c5a5e22d3d0bff538b8722733fee3e`).
- **Python reference implementation:** [`hunts_r3/foundations/siv3_pp.py`](siv3_pp.py) (`64,572 B`).
- **Zero-float verification:**
  - `verify_v3.inspect_x86_object(siv3_pp.o)` = `[]` (`0` `_fltused`, `0` x86 floating-point instructions).
  - `verify_v3.scan_c_or_hip_file(siv3_pp.c)` = `[]`.
  - `verify_v3.scan_python_file(siv3_pp.py)` = `[]`.

### Direct Wire Decoding, Two-Bucket Audit & Round-4 LEM-Strength Classifier

`siv3_pp` reads binary Zone-A (and Zone-B when present) directly from disk without importing or trusting any Python generator script. It supports both **Module A** (`caps = 0`, opcodes `0x01..0x70`) and **Module B Cubical** (`caps = 1`, opcodes `0x80..0xAD`, including `Path`, `PathLam`, `PathApp`, `HComp`, `Transp`, `Glue`, `PropTrunc`, `IM.bisim`, etc.), rendering readable Lean-like expressions with De Bruijn binder names (`x0, x1, ...`) and full `WordSliceLit[len=..., b3=...]` cryptographic digests.

Every `KIND_DEF` and `KIND_CLAIM` receives an explicit **Two-Bucket Axiom Audit** (both human-readable text and strict zero-float `--json`):

1. **Bucket 1 (`primitive_silicon_axioms_used`):** Exact set and transitive reachable count of `0x52` (`OP_SILVM_EXEC`) and all 30 primitive silicon axioms `0x53..0x70` (`OP_AX_*`) reachable from each claim's type and proof DAG (including transitive imports).
2. **Bucket 2 (`classical_axioms_used`, `lem_strength` & Statement Encoding Flags):**
   - Exact header/effective `axiom_mask` bits (`0x0000` constructive vs opt-in classical `AX_LEM` / `AX_CHOICE` tags).
   - Top-level Pi-spine LEM classification via **`lem_strength`**:
     - `"none"`: no explicit LEM/DNE parameter on the claim's top-level Pi spine (`has_explicit_lem_param_in_claim_type = false`).
     - `"hprop"`: Univalence-compatible excluded middle restricted to mere propositions `IsProp P -> Or P (P -> Empty)` (with `IsProp P := forall x y : P, IdF/EqS/Path P x y`, inline or via `KIND_DEF` application) or `PropTrunc (Or P (P -> Empty))` (`has_explicit_lem_param_in_claim_type = true`).
     - `"type_level"`: strong type-level `LEM_Prop` (`forall P : Sort(F, 0), Or P (P -> Empty)`) or `DNE` across all types in `Sort(F, 0)` (`has_explicit_lem_param_in_claim_type = true`).
   - Structural statement warnings (`claim_type_warnings`):
     - `WORD64_IN_CLAIM_TYPE` (`has_w64_in_claim_type`)
     - `WORDSLICE_IN_CLAIM_TYPE` (`has_wordslice_in_claim_type`)
     - `SILVM_IN_CLAIM_TYPE` (`has_silvm_in_claim_type`)
     - `NONZERO_CLASSICAL_AXIOM_MASK` (`effective_axiom_mask != 0`)
     - **`STRONG_LEM_WITH_CUBICAL`**: emitted whenever `lem_strength == "type_level"` co-occurs with `has_cubical_in_claim_type == true` (flagging the HoTT Book Theorem 3.2.2 incompatibility with Univalence, whereas `lem_strength == "hprop"` with Cubical ops produces zero warning).

### Cross-Corpus Byte-Exact Parity (`siv3_pp.exe == siv3_pp.py`)

Verified **100% byte-for-byte identical output** (both default text mode AND `--json` mode, with `verify_v3.strict_json_loads` = `[]` on every emitted JSON document) across:
- **50 real `.slab` files** spanning Phase 1–3 Module-A, Phase 3B Module-B Cubical (`CB01..CB24` + `module_a_consistency_k1`), Round-2 Module-A, Round-3 `tensor_f2`/`comb_ckt`, updated `spec_p_ne_np_v2.slab`, `kernel_internal_weil_z16.slab`, and `kernel_internal_weil_z32.slab`;
- **3 synthetic Module-B Cubical tests** verifying `STRONG_LEM_WITH_CUBICAL` fires on `LEM_Prop + Path` (`lem_strength = "type_level"`) and does NOT fire on `LEM_hProp + Path` or `PropTrunc(Or P (Not P)) + Path` (`lem_strength = "hprop"`).

---

## 2. Deliverable 2: Unbounded Finite-Table `Nat`-TM Complexity Formalization (`Spec_P_ne_NP_v2`)

### Closing Critique #2, Code Review P1 #1, Prefix-Extensionality & `LEM_hProp`

In Round-2 (`units/complexity/silvm_time_complexity.py`, v1), input lengths passed through `w64_of_nat` and `WordSlice`, collapsing `$n = 2^{64} + 1$` onto `$1$` modulo `$2^{64}$` and pulling 7 primitive silicon axioms (`162` uses) into the claim type. Round-3 closed both the `$2^{64}$` wraparound bug and Code Review P1 #1 (unbounded higher-order transition function) via a concrete first-order finite transition table (`TM` with zero function arrows). Round 4 closes the remaining two specification nitpicks:

[`hunts_r3/foundations/spec_p_ne_np_v2.py`](spec_p_ne_np_v2.py) now formalizes the full unbounded specification inside constructive `2LTT-SILICON-A` using **zero `Word64`, zero `WordSlice`, zero `SilVM-0`, and zero Bucket-1 primitive silicon axioms**:

- **Unbounded input domain:** `BinaryString := Sigma (n : Nat), (Nat -> Bool)` (arbitrary finite length `$n \in \mathbb{N}$`, no `$2^{64}$` ceiling).
- **Explicit prefix-extensionality (`def#25` `PrefixExt`):**
  ```math
  \mathrm{PrefixExt}(L) := \forall n \in \mathbb{N},\; \forall b_1, b_2 : \mathbb{N} \to \mathrm{Bool},\; (\forall i < n,\; b_1(i) = b_2(i)) \to L(n, b_1) = L(n, b_2)
  ```
  Integrated into `InP_unbounded`, `InNP_unbounded`, and `P_eq_NP_v2` (`def#55`: `forall L, PrefixExt L -> InNP_unbounded L -> InP_unbounded L`), matching the TM initial tape convention (which places blanks on all cells `$\ge n$`) and proved both positively (`thm_parity_prefix_ext`) and negatively (`thm_non_prefix_ext_rejected`, refuting `L_read_past_n (n, b) := b n`).
- **Concrete first-order finite transition table (ZERO function arrows inside `TM`):**
  - `TransEntry := Nat * (Nat * (Nat * (Nat * Nat)))` encoding concrete 5-tuples `(q_in, sym_in, q_out, sym_out, dir)`.
  - `TransTable : Nat -> Sort(F, 0)` defined by `Nat.rec` (`TransTable 0 = Unit`, `TransTable (succ k) = TransEntry * TransTable k`).
  - `TM` (`def#36` in `siv3_pp.exe`): `(Nat * (Nat * (Nat * (Sigma (x3 : Nat), (def#35 x3)))))` — **zero `Pi`/`->` function types anywhere in `TM`**.
  - Fixed finite state space `$Q = \mathrm{succ}(q _ {\mathrm{pred}}) \ge 1$` (`\{0, \dots, q _ {\mathrm{pred}}\}`), fixed 3-symbol alphabet `$\{0 = \mathrm{Blank}, 1 = \mathrm{Bit0}, 2 = \mathrm{Bit1}\}$`, and structural `Nat.rec` table scan.
- **Unbounded polynomial time bounds:** `eval_poly(p, n) : Nat` over exact `Nat` addition/multiplication.
- **Both Module-A `LEM_Prop` (`def#6`) AND Univalence-safe `LEM_hProp` (`def#8`):**
  - `IsProp P := forall (x y : P), IdF P x y` (`def#7`).
  - `LEM_hProp := forall (P : Sort(F, 0)), IsProp P -> Or P (P -> Empty)` (`def#8`, exported as `item#1` `def_LEM_hProp`).
  - `Spec_P_ne_NP_v2_classical` (`def#56`, `item#0`) uses `LEM_Prop`; `Spec_P_ne_NP_v2_hprop` (`def#57`, `item#2`) uses `LEM_hProp`; `thm_lem_prop_implies_lem_hprop` (`item#10`) proves `LEM_Prop -> LEM_hProp`.

### Verified Theorems & Opposite-CCX Receipt (`spec_p_ne_np_v2.slab`)

- **Slab:** `E:\math-big-bang-v2\hunts_r3\foundations\spec_p_ne_np_v2.slab` (`20,480 B`, `imports = 91`, `items = 15`, `word_slice_arena_words = 0`, file BLAKE3 `4e2bebfe9f5e3417f34ebb02044e3738c18bbebeefa60553df6254d05d60dbda`).
- **Content Merkle Root:** `36c9330342f8fe85dddd749c54bd9c14a02e846eb72f429b79cce0ad044405d2`.
- **Dual-CCX Parity (`siv3_check_gcc_o2.exe` on `0xff` == `siv3.exe` on `0xff00`):**
  - Fresh 128-bit nonce: `baafe9b81093640ffa9f94455e3a4fa2`
  - Receipt `R_N`: `ddc582a9fbae27c2ae2235a8b24996daaf635d3a522edb71369adddad1851349`
  - `items = 15`, `vm_steps = 0`, `wall_ns = 551,902,700` (~552 ms), `0` dead slices, `0` free hyps, `parity_ok = true`.

| Item | Kind | Name | Proved Statement Summary | `lem_strength` | Bucket-1 Axioms |
| :---: | :---: | :--- | :--- | :---: | :---: |
| `0` | `KIND_DEF` | `def_Spec_P_ne_NP_v2_classical` | Module-A `LEM_Prop`-parameterized `Spec_P_ne_NP_v2` (`Sort(F, 1)`) | `none` | `0` |
| `1` | `KIND_DEF` | `def_LEM_hProp` | `$\forall (P : \mathrm{Sort}(F, 0)), \mathrm{IsProp}\ P \to \mathrm{Or}\ P\ (P \to \mathrm{Empty})$` | `none` | `0` |
| `2` | `KIND_DEF` | `def_Spec_P_ne_NP_v2_hprop` | Univalence-safe `LEM_hProp`-parameterized `Spec_P_ne_NP_v2` (`Sort(F, 1)`) | `none` | `0` |
| `3` | `KIND_CLAIM` | `thm_parity_in_P_unbounded` | Unbounded all-`$n$` `PARITY` in `InP_unbounded` (includes `PrefixExt` + 6-rule TM, `$Q = 4$`) | `none` | `0` |
| `4` | `KIND_CLAIM` | `thm_P_subset_NP_unbounded` | `$\forall L, \mathrm{InP} _ {\mathrm{unbounded}}(L) \to \mathrm{InNP} _ {\mathrm{unbounded}}(L)$` | `none` | `0` |
| `5` | `KIND_CLAIM` | `thm_no_wraparound_2pow64` | `$\mathrm{IdF}\ \mathrm{Nat}\ (2^{64} + 1)\ 1 \to \mathrm{Empty}$` (no mod-`$2^{64}$` collapse) | `none` | `0` |
| `6` | `KIND_CLAIM` | `thm_bad_tm_rejects_empty` | Anti-vacuity: 0-rule always-reject TM cannot decide `L_always_true` (`$\to \mathrm{Empty}$`) | `none` | `0` |
| `7` | `KIND_CLAIM` | `thm_bad_lang_not_decided` | Anti-vacuity: `PARITY` TM cannot decide `L_always_true` (`$\to \mathrm{Empty}$`) | `none` | `0` |
| `8` | `KIND_CLAIM` | `thm_spec_p_ne_np_v2_classical_elim` | `$\mathrm{LEM} _ {\mathrm{Prop}} \to \mathrm{Spec} _ {P \neq NP, \mathrm{v2}} \to (\forall L, \mathrm{PrefixExt}(L) \to \mathrm{InNP}(L) \to \mathrm{InP}(L)) \to \mathrm{Empty}$` | `type_level` | `0` |
| `9` | `KIND_CLAIM` | `thm_spec_p_ne_np_v2_hprop_elim` | `$\mathrm{LEM} _ {\mathrm{hProp}} \to \mathrm{Spec} _ {P \neq NP, \mathrm{hProp}} \to (\forall L, \mathrm{PrefixExt}(L) \to \mathrm{InNP}(L) \to \mathrm{InP}(L)) \to \mathrm{Empty}$` | `hprop` | `0` |
| `10` | `KIND_CLAIM` | `thm_lem_prop_implies_lem_hprop` | `$\mathrm{LEM} _ {\mathrm{Prop}} \to \mathrm{LEM} _ {\mathrm{hProp}}$` | `type_level` | `0` |
| `11` | `KIND_CLAIM` | `thm_tm_step_finite_state_and_alphabet` | `$\forall m\ \mathrm{cfg}, \mathrm{CfgValid}(m, \mathrm{cfg}) \to \mathrm{CfgValid}(m, \mathrm{tm\_step}(m, \mathrm{cfg}))$` | `none` | `0` |
| `12` | `KIND_CLAIM` | `thm_tm_run_finite_state_and_alphabet` | `$\forall m\ x\ k, \mathrm{CfgValid}(m, \mathrm{tm\_run}(m, \mathrm{init\_cfg}(x), k))$` | `none` | `0` |
| `13` | `KIND_CLAIM` | `thm_parity_prefix_ext` | `$\mathrm{PrefixExt}(\mathrm{PARITY} _ {\mathrm{lang}})$` (positive prefix-extensionality proof) | `none` | `0` |
| `14` | `KIND_CLAIM` | `thm_non_prefix_ext_rejected` | `$\mathrm{PrefixExt}(L _ {\mathrm{read\_past\_n}}) \to \mathrm{Empty}$` (negative anti-vacuity proof) | `none` | `0` |

### Side-by-Side `siv3_pp.exe` Audit Diff: `v1` vs `v2`

Saved in `E:\math-big-bang-v2\hunts_r3\foundations\spec_p_ne_np_v1_vs_v2_diff.json` (`verify_v3.strict_json_loads` = `[]`):

| Audit Metric (`siv3_pp.exe --json`) | `Spec_P_ne_NP` v1 (`anti_vac_pvsnp_1.slab`) | `Spec_P_ne_NP` v2 (`spec_p_ne_np_v2.slab`) |
| :--- | :--- | :--- |
| `content_merkle_root` | `238e516bfc6f1c57...3f5d7e483e9a07c` | `36c9330342f8fe85...79cce0ad044405d2` |
| `word_slice_arena_words` | `61` | **`0`** |
| `TM` type in `siv3_pp.exe` | `SilVM` bytecode slice + `w64_of_nat` | `(Nat * (Nat * (Nat * (Sigma (x3 : Nat), (def#35 x3)))))` (0 arrows) |
| `PrefixExt(L)` enforced | No | **Yes (`def#25`, positive + negative anti-vacuity proved)** |
| `primitive_silicon_axiom_distinct_count` | `7` (`0x52, 0x57, 0x5f, 0x61, 0x63, 0x64, 0x67`) | **`0`** |
| `primitive_silicon_axiom_total_uses` | `162` | **`0`** |
| `effective_axiom_mask` | `0x0000000000000000` | `0x0000000000000000` |
| `has_w64_in_claim_type` | `true` (`WORD64_IN_CLAIM_TYPE`) | **`false`** |
| `has_wordslice_in_claim_type` | `true` (`WORDSLICE_IN_CLAIM_TYPE`) | **`false`** |
| `has_silvm_in_claim_type` | `true` (`SILVM_IN_CLAIM_TYPE`) | **`false`** |
| `has_explicit_lem_param_in_claim_type` | `false` | **`true`** |
| `lem_strength` (slab / per-item) | `"none"` | **`"type_level"` (`item#8,10`), `"hprop"` (`item#9`), `"none"` (rest)** |
| `claim_type_warnings` | `["WORD64_IN_CLAIM_TYPE", "WORDSLICE_IN_CLAIM_TYPE", "SILVM_IN_CLAIM_TYPE"]` | **`[]`** |

### Type-Theory Boundary Note: Strong `LEM_Prop` in Module A (`caps = 0`) vs. `LEM_hProp` & Module B Univalence (`caps = 1`)

- **`LEM_Prop` (`def#6`)** quantifies over all types in `Sort(F, 0)` without a mere-proposition side condition. It is consistent in set-theoretic models of Module A (`caps = 0`, no Univalence), but **inconsistent with Module B Univalence** (HoTT Book Theorem 3.2.2).
- **`LEM_hProp` (`def#8`, `item#1`, `item#9`)** restricts excluded middle strictly to mere propositions `IsProp P := forall (x y : P), IdF P x y`, which is the Univalence-compatible classical discipline (together with `PropTrunc` when lifting classical specs to Module B).
- **Mechanical enforcement in `siv3_pp`:** `siv3_pp.exe` and `siv3_pp.py` now classify every claim's top-level Pi spine as `lem_strength = "none" | "hprop" | "type_level"` and emit **`STRONG_LEM_WITH_CUBICAL`** if `"type_level"` ever co-occurs with `has_cubical_in_claim_type`.

---

## 3. Deliverable 3: Self-Contained Kernel-Internal `DBall<4>` Weil Matrix & Honest Discrete Beurling Audit

### 3.1 100% Kernel-Internal `DBall<4>` Explicit-Formula Weil Construction (`kernel_internal_weil.py`)

[`hunts_r3/foundations/kernel_internal_weil.py`](kernel_internal_weil.py) compiles a single **7,432-instruction** `SilVM-0` program (`WORD_SLICE_LIT` BLAKE3 `b36ba10c8ff86861...`) that computes the entire explicit-formula Weil Toeplitz matrix for `$\phi _ k(u) = \cos(\pi k u / T) \cdot \mathbf{1} _ {[-T, T]}(u)$` at `$T = 2$` (`$2T = 4$`) **from scratch inside `SilVM-0`** using outward-rounded 256-bit signed mantissa + dynamic normalized `(r_m: u64, e_r: i30)` radius `DBall<4>` arithmetic. Round 4 removes the dead unused `SubVM.call()` stub (`NotImplementedError`), re-verifies `verify_v3.scan_python_file == []`, and re-confirms opposite-CCX parity on `kernel_internal_weil_z16.slab`.

- **Pure-integer input slice (exactly 20 `u64` words, ZERO `flint.arb` or float values):**
  `[0x5745494C52333031, N, 4, 16, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]`
- **Everything executed inside ONE `SilVM-0` call:** primality & completeness certification (`$\ln(55) > 4$`), outward-rounded `$\ln(p)$`, Machin `$\pi$`, Euler–Maclaurin `$\gamma$` via self-computed Bernoulli numbers, digamma integral `$I _ 0$`, Toeplitz rows, and dense outward-rounded `DBall<4>` `$LDL^T$` factorization (`$\mathrm{lower}(D _ j) > 0$`).

#### Opposite-CCX Verification Receipts & Clean-Room `flint.arb` Oracle Cross-Check

| Slab | `N` | `T` | Input Words | `SilVM-0` Steps (`C99 == Rust == Clean-Room`) | CCX Parity `R_N` (Latest Verified) | Wall Time | `siv3_pp` Bucket-1 Audit | Clean-Room 1024-Bit `flint.arb` Balls Checked / Escapes | Min `LDLT` Pivot (`Q32`) |
| :--- | :---: | :---: | :---: | :---: | :--- | :---: | :--- | :---: | :---: |
| `kernel_internal_weil_z16.slab` | `16` | `2` | `20` pure ints | `52,086,935` | `af2b766f4f6d2192...` (`parity_ok=true`, Round-4 re-check) | `4,247 ms` | `0x52 OP_SILVM_EXEC (x1)`, `ax=0x0000`, `lem=none` | **`52 / 0 escapes`** | `148,506,020` |
| `kernel_internal_weil_z32.slab` | `32` | `2` | `20` pure ints | `124,431,944` | `b236de82f606dadf...` (`parity_ok=true`) | `8,767 ms` | `0x52 OP_SILVM_EXEC (x1)`, `ax=0x0000`, `lem=none` | **`84 / 0 escapes`** | `121,898,660` |

- Receipt files: `E:\math-big-bang-v2\hunts_r3\foundations\kernel_internal_weil_receipt.json` and `E:\math-big-bang-v2\hunts_r3\foundations\oracle_r3_weil_internal_receipt.json` (`verify_v3.strict_json_loads` = `[]`).
- Clean-room off-Cert-Plane oracle: [`tests/oracles/oracle_r3_weil_internal.py`](../../tests/oracles/oracle_r3_weil_internal.py) (`0` repo imports, `0` escapes across all 136 kernel-computed balls).
- *Honest scope reminder:* Fixed-width Weil positivity at `$T = 2$` implies **nothing** about the zeros of `$\zeta(s)$`.

---

### 3.2 Honest Evaluation on True Positive-Measure Discrete Beurling Generalized Prime Systems (Critique #5)

Gate 2 of [`tests/oracles/oracle_r3_weil_internal.py`](../../tests/oracles/oracle_r3_weil_internal.py) constructs **12 genuine positive-measure discrete Diamond–Montgomery–Vorhauer (DMV) Beurling generalized prime systems** (`561` to `13,452` explicit discrete primes each, certified positive discrete prime-power measures and certified off-line zeros `$\rho _ 0 = \beta _ 0 \pm i \gamma _ 0$`, `$\beta _ 0 > 1/2$`), and evaluates the Round-2 7-term `Li` filter:

```math
I_{\mathrm{R2}} = +15\,\mathrm{Li}_1 - 12\,\mathrm{Li}_3 - 4\,\mathrm{Li}_5 - 5\,\mathrm{Li}_6 + 5\,\mathrm{Li}_9 + 4\,\mathrm{Li}_{15} - 1\,\mathrm{Li}_{19}
```

using certified 512-bit `flint.arb_series` arithmetic (reported as exact fixed-point `Q32` integers, `$\lfloor x \cdot 2^{32} \rfloor$`).

- **Riemann zeta baseline (`$\zeta(s)$`):** `$\mathrm{Li} _ 1 \approx 99,195,314 / 2^{32}$`, `$\mathrm{Li} _ {19} \approx 34,161,066,470 / 2^{32}$`, `$I _ {\mathrm{R2}}(\zeta) = +55,387,564,548 / 2^{32} > 0$`.

| Beurling System | Off-Line Zero `$(\beta _ 0, \gamma _ 0)$` | Cutoff `$u _ 0$` | Discrete Primes `$P$` | Positive Measure & Off-Line Zero Certified | Negative `$\mathrm{Li} _ n$` (`$n \le 19$`) | `$\mathrm{Li} _ {19}$` (`Q32`) | Round-2 `$I _ {\mathrm{R2}}$` (`Q32`) | Honest Verdict |
| :--- | :---: | :---: | :---: | :---: | :--- | ---: | ---: | :---: |
| `DMV-Sym-1` | `$(3/4, 2)$` (quad) | `6` | `1,074` | Yes | `[2, 3]` | `+42,501,347,828` | `+51,311,288,924` | **LEAK** |
| `DMV-Sym-2` | `$(3/4, 5)$` (quad) | `6` | `990` | Yes | `[3]` | `+36,526,639,147` | `+83,734,927,515` | **LEAK** |
| `DMV-Sym-3` | `$(3/4, 14)$` (quad) | `6` | `1,027` | Yes | `[1, 3]` | `+33,136,437,547` | `+84,390,278,740` | **LEAK** |
| `DMV-Sym-4` | `$(4/5, 3)$` (quad) | `8` | `561` | Yes | `[2, 5, 6, 11, 12, 13]` | `+12,067,431,513` | `+385,440,276,563` | **LEAK** |
| `DMV-Sym-5` | `$(4/5, 10)$` (quad) | `8` | `644` | Yes | `[2, 5, 6, 11, 12, 13]` | `+18,290,361,427` | `+359,945,743,607` | **LEAK** |
| `DMV-Sym-6` | `$(2/3, 1)$` (quad) | `5` | `1,027` | Yes | `[2, 3, 6, 7, 8, 13, 14, 15]` | `+34,284,652,617` | `+50,715,204,274` | **LEAK** |
| `DMV-Asym-1` | `$(3/4, 2)$` (pair) | `4` | `1,085` | Yes | `[1, 3, 5]` | `+51,210,196,811` | `+56,382,544,097` | **LEAK** |
| `DMV-Asym-2` | `$(3/4, 5)$` (pair) | `4` | `1,002` | Yes | `[1, 3]` | `+36,318,245,912` | `+80,307,716,000` | **LEAK** |
| `DMV-Low-1` | `$(4/5, 1/2)$` (quad) | `8` | `775` | Yes | `[2, 4, 5, 8, 9, 10, 13, 14, 17, 18, 19]` | `-87,130,523,666,773` | `+150,318,427,105,854` | **LEAK** |
| `DMV-Low-2` | `$(5/6, 1/2)$` (quad) | `9` | `1,502` | Yes | `[2, 4, 5, 9, 10, 13, 14, 15, 18, 19]` | `-816,030,906,584,651` | `+760,108,872,075,386` | **LEAK** |
| `DMV-Low-3` | `$(3/4, 1/4)$` (quad) | `6` | `1,134` | Yes | `[1, 3, 6, 9, 10, 12, 13, 15, 16, 18, 19]` | `-21,659,064,394,065,945` | `+17,877,767,757,369,460` | **LEAK** |
| `DMV-Low-4` | `$(7/8, 1)$` (quad) | `12` | `13,452` | Yes | `[2, 4, 5, 8, 9, 10, 14, 15, 16]` | `+1,804,774,131,718` | `-14,023,720,999,812` | **KILLED** |

- **Result: 11/12 LEAKS, only 1/12 KILLED.** Signed linear combinations of finite `$\mathrm{Li} _ n$` coefficients invert negative `$\mathrm{Li} _ {19}$` into huge false-positive scores; honest positivity tests must check individual `$\mathrm{Li} _ n \ge 0$` or genuine positive-semidefinite Gram/Weil matrices.

---

## 4. Deliverable 4: Turnkey Multi-Slot Orchestrator (`hunts_r3/run_r3_hunt.py`) & Round-3.5 / Round-4 Hardening

[`hunts_r3/run_r3_hunt.py`](../run_r3_hunt.py) reuses the frozen Round-2 native C++/HIP harvester (`E:\math-big-bang-v2\hunts_r2\bin\r2_harvester.exe`, BLAKE3 `e62af129b36b86ea...`) and pure-integer Windows PDH governor (`hunts_r2/governor_r2.py`) across all three GPU slots simultaneously:

| Slot | `hunt_id` | Hunt Name | Round-4 `.hsaco` (BLAKE3-256) | Round-4 `_const.bin` (BLAKE3-256) | Certifier | Default Grid / Threads / Iters | Round-4 `--min-iters` Floor | Round-4 Default `arena_mb` |
| :---: | :---: | :--- | :--- | :--- | :--- | :---: | :---: | :---: |
| `0` | `1` | `tensor_f2` | `4033549524f63119...` | `6631bb34284ccf3e...` | `hunts_r3/tensor_f2/cert_r3_f2.py` | `2048` / `256` / `4096` | **`512`** (`--min-iters-f2`) | **`1536`** |
| `1` | `2` | `tensor_z` | `7e0687553a06d5cc...` | `dce57e5aef5f1ec6...` | `hunts_r3/tensor_z/cert_r3_z.py` | `2048` / `256` / `320` | **`96`** (`--min-iters-z`) | **`1536`** |
| `2` | `3` | `comb_ckt` | `61e4fcfab362181d...` | `32e26b3f0a1b8718...` | `hunts_r3/comb_ckt/cert_r3_comb.py` | `2048` / `256` / `16` | **`8`** (`--min-iters-comb`) | **`128`** |
| `2` | `3` | `silicon_native` | `d57751b2c9009f4e...` | `bc21a6ec451f9049...` | `hunts_r3/silicon_native/cert_r3_native.py` | `2048` / `256` / `16` | **`6`** (`--min-iters-native`) | **`1536`** |

### Verified 30-Minute Multi-Slot Campaigns (Round 3 & Round 3.5)

| Campaign | Summary File | Active Hunts | Batches Certified (`7/7` Bound) | Total Evals | Certified `.slab`s | Mean Governed Duty | Peak Dedicated VRAM |
| :--- | :--- | :--- | :---: | :---: | :---: | :---: | :---: |
| **Round-3 Hybrid** (`r3_hybrid_30m_20261123`) | [`r3_hybrid_30m_summary.json`](../../evidence/hunts_r3/r3_hybrid_30m_summary.json) | `tensor_f2`, `tensor_z`, `silicon_native` | `34,949 / 34,949` | `876.1B` | `79` (`7 + 12 + 60`) | `89.39%` | `17.17 GiB` |
| **Camp-3.5A** (`r35_campA_30m_20261123`) | [`r35_campA_30m_summary.json`](../../evidence/hunts_r3/r35_campA_30m_summary.json) | `tensor_f2`, `tensor_z`, `comb_ckt` | `31,797 / 31,797` | `1,282.5B` | `22` (`6 + 12 + 4`) | `89.09%` | `13.10 GiB` |
| **Camp-3.5B** (`r35_campB_30m_20261123`) | [`r35_campB_30m_summary.json`](../../evidence/hunts_r3/r35_campB_30m_summary.json) | `tensor_f2`, `tensor_z`, `silicon_native` | `30,727 / 30,727` | `631.9B` | `59` (`6 + 12 + 41`) | `88.55%` | `18.73 GiB` |

### Round-4 Infrastructure Fixes & Regression Suite (`--self-test-cross-run`)

1. **Per-hunt `--min-iters` floor & `comb_ckt` Batch-1 calibration:** Passes `--min-iters` to `r2_harvester.exe` with calibrated defaults (`512 / 96 / 8 / 6`, overridable via `--min-iters-{f2,z,comb,native}` and clamped `<= initial inner_iters`) and sets `comb_ckt` `initial_inner_iters = 16` (`~315 ms` Batch-1 under 3-slot contention), eliminating both the Camp-3.5A `tensor_z` `inner_iters=5` collapse and the Round-4 `comb_ckt` Batch-1 hard-stop timeout without modifying frozen `r2_harvester.exe`.
2. **VRAM cap (`arena_mb <= 1536`):** Lowers default per-stream `arena_mb` from `1792` to `1536` for `tensor_f2`, `tensor_z`, and `silicon_native` (and `128` for `comb_ckt`), reclaiming `1.5 GiB` of dedicated VRAM below the Camp-3.5B `18.73 GiB / 24 GiB` peak.
3. **`--merge-drained-run` metadata preservation:** `merge_drained_summary` preserves `arena_mb_per_stream` and `streams_per_slot` from the existing run summary when present rather than overwriting them with CLI defaults.
4. **Expanded regression test (`python -B hunts_r3/run_r3_hunt.py --self-test-cross-run`):** **8/8 PASS** (all 5 original P1 #2 cross-run certificate-theft tests plus 3 new Round-4 assertions for `--min-iters` CLI wiring/clamping, default `arena_mb <= 1536` VRAM cap, and `--merge-drained-run` metadata preservation), with `verify_v3.scan_python_file == []`.

---

## 5. Open Future Work (Explicitly Unresolved)

1. **Full Metatheory & Binary-to-Spec Refinement (Critique #1 Residual):** Round 4 introduces an external Lean 4.36.0 mechanization of the `2LTT-SILICON-A` core and all 30 primitive silicon axioms (`metatheory_lean4/`). Mechanization of **Module B Cubical (`Glue`/Univalence, HITs, `IM`)** and formal refinement from the C99/Rust checker binaries (`check/siv3_check.c`, `check_b/siv3_cubical_check.c`, `crates/siv3/`) to the specification remain open future work.
2. **Higher-Width Kernel-Internal Weil Matrices:** `kernel_internal_weil.py` proves `$W _ {16} > 0$` and `$W _ {32} > 0$` at `$T = 2$` completely inside `SilVM-0`; scaling to larger `$T$` and `$N$` is engineering work only and still cannot yield an asymptotic proof of RH.
3. **Module-B Lift of Classical Specifications:** `spec_p_ne_np_v2.slab` now includes Univalence-safe `LEM_hProp` alongside Module-A `LEM_Prop`, and `siv3_pp` mechanically warns (`STRONG_LEM_WITH_CUBICAL`) against mixing strong `LEM_Prop` with Cubical ops; any future Module-B (`caps = 1`) lift of complexity theorems must remain strictly within `LEM_hProp` / `PropTrunc`.
