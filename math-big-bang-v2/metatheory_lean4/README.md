# `metatheory_lean4`: External Mechanized Soundness & Consistency Proof of `2LTT-SILICON-A`

Machine-checked soundness and relative consistency proof of the **`2LTT-SILICON-A`** Module A core type theory (`required_capabilities = 0`, `axiom_mask = 0x0000`) and **all 30 primitive silicon axioms (`0x53`–`0x70`)** in pure **Lean 4.36.0** with **zero Mathlib dependency** (`Init` / `Std` only).

- **Authoritative spec & kernel references:**
  - `../spec/2LTT-SILICON-A.md` (opcodes `0x01`–`0x70`, stage/universe typing rules, Large-Index Hybrid `IW`, `SilVM-0` ISA, and all 30 primitive silicon axioms `0x53`–`0x70`)
  - `../check/siv3_check.c` (`check_le`, `OP_LIFT`, `conv`, `V_REFL_F`/`V_REFL_S`, `IW`/`IW_REC`, and `OP_AX_*` `0x53`–`0x70`)
  - `../crates/siv3-kernel/src/infer.rs`

## Build & Verification

All Lake build artifacts (`.olean`, `.ilean`, `.c`, IR) are written under `.lake/build` (`lakefile.toml`).

- **Toolchain:** `leanprover/lean4:v4.36.0` (`Lean 4.36.0`, `Lake 5.0.0`)
- **Zero Mathlib**, **zero `sorry`**, **zero custom `axiom`**, **zero `unsafe` / `partial`**, **zero `bv_decide` / `native_decide`**.

```bash
cd math-big-bang-v2/metatheory_lean4
lake build --wfail
```

Expected result: `Build completed successfully` with `0` errors and `0` warnings.

---

## Module & Theorem Inventory

| File | Lines | Bytes | Theorems (Public) | Role |
|---|---:|---:|---:|---|
| `Silicon2LTT/Syntax.lean` | 890 | 42,530 | 2 (2) | Stages (`F`, `S`), bounded universes (`MAX_UNIV = 3`), Church-annotated `Tm` (`0x01`–`0x70`), `IWDesc`, `AxOp` (all 30), capture-avoiding `shift`/`subst`, syntactic macros |
| `Silicon2LTT/SiliconAxioms.lean` | 1,177 | 48,768 | 58 (38) | Constructive executable models of `Word64` (`BitVec 64`), `WordSlice` (`len <= 2^21`), `VmState`, 21-opcode `SilVM-0` (`silvm_step`/`silvm_exec`), and proofs of **all 30 `OP_AX_*`** (`0x53`–`0x70`) |
| `Silicon2LTT/Typing.lean` | 970 | 54,299 | 8 (8) | `Type`-valued derivations `CtxOk`, `AxArgsOk`, `HasType`, `Conv` (`SubSort`, `Lift`, eta for `Unit`/`Pi`/`Sigma`/`Lift`, canonical `ReflF`/`ReflS`, `IW`/`IWRec`) + negative metatheorems |
| `Silicon2LTT/Semantics.lean` | 722 | 39,071 | 27 (9) | Constructive inverse-limit semantics of Large-Index Hybrid `IW` (`PureIW.IWVal.{uI, uA, uB}` and `PureIW.iwRec` / `iwRec_sup`) across arbitrary index universes |
| `Silicon2LTT/Model.lean` | 1,560 | 84,164 | 49 (42) | Universe-stratified `SemTy : Type 5` (`semSort`, `semPi`, `semSigma`, `semLift`, `semEq`, `semUnitAt`, `decodeTy`/`encodeTy`), full 9-case `IWBundle` (`iwSup`, `iwRec`, `iwRec_sup`) |
| `Silicon2LTT/Denote.lean` | 2,093 | 135,720 | 33 (30) | Constructive `Denotes` / `TyDenotes` / `TyInterp` / `AxDenotes` (connecting all 30 `Silicon.OP_AX_*`), `denotes_unique`, `tyInterp_unique`, `denotes_shift`, `denotes_subst` |
| `Silicon2LTT/DenoteMacros.lean` | 1,779 | 113,553 | 86 (86) | Denotation characterization lemmas for all syntactic macros (`arr`, `appArr`, `prod`, `boolIte`, `UnitAt`, `ttAt`, `natStepTy`, `w64BinStepTy`, `w64ExtHypTy`, and all 14 `IWDesc` macros via `IWEnvOk`) |
| `Silicon2LTT/Soundness.lean` | 2,010 | 162,969 | 26 (21) | Constructive mutual soundness (`soundness_ctx`, `soundness_ax`, `soundness_typing`, `soundness_conv`) and **`silicon_2ltt_a_consistent`** (ZERO `Classical.choice`) |
| `Silicon2LTT/ClassicalModel.lean` | 481 | 25,931 | 17 (17) | Module-A (`caps = 0`) soundness & relative consistency of `LEM_Prop`, `LEM_hProp`, Module-A `LEM`, `DNE_Prop`, `DNE_hProp` (`silicon_2ltt_a_classical_consistent`, transparently using `Classical.choice`) |
| `Silicon2LTT/ExportedCerts.lean` | 452 | 29,900 | 34 (34) | Auto-generated `.slab` -> Lean 4.36.0 bridge certifying 8 flagship Module-A `.slab` slabs (`32` items, `0` `Classical.choice`) |
| `Silicon2LTT/TournamentInducibility.lean` | 1,066 | 53,539 | 31 (31) | Machine-checked Razborov `N = 5` Flag-Algebra proofs + constructive blow-up witnesses for all **6 exact rational 5-vertex tournament inducibilities** (`1`, `5/16`, `15/128`, `3/8`, `1/16`, `1/16`), plus the `T5_06` `12/12` quasirandomness-forcing identity (`0` `Classical.choice`) |
| `Silicon2LTT.lean` | 23 | 1,592 | 0 (0) | Root umbrella import module |

---

## Headline Proved Theorems

### 1. Core Constructive Metatheorems (`Silicon2LTT.Typing` & `Silicon2LTT.Soundness`)

- **`Silicon2LTT.not_sub_S_F`:** `∀ u : Nat, ¬ SubSort (.S, u) (.F, u)` — strict/exo sorts never coerce into fibrant sorts.
- **`Silicon2LTT.not_sub_S_F_any`:** `∀ u v : Nat, ¬ SubSort (.S, u) (.F, v)` — generalized across arbitrary levels.
- **`Silicon2LTT.not_cumulativity`:** `¬ SubSort (.F, 0) (.F, 1)` — no implicit universe cumulativity (`Lift` is mandatory).
- **`Silicon2LTT.not_cumulativity_general`:** `∀ s1 s2 u v, u ≠ v → ¬ SubSort (s1, u) (s2, v)`.
- **`Silicon2LTT.Soundness.soundness_typing`:** `HasType Γ t A → SemValid Γ t A` — constructive semantic soundness of every Module A typing rule (including `SubSort`, `Lift`, `IW`/`IWIntro`/`IWRec`, `IdF`/`Jf`, `EqS`/`Js`/`Ks`, `Word64`/`WordSlice`/`VmState`/`SilVM-0`, and all 30 `AxOp`s).
- **`Silicon2LTT.Soundness.soundness_conv`:** `Conv Γ A t1 t2 → SemConv Γ A t1 t2` — constructive soundness of definitional conversion, including type-directed $\eta$ for `Unit`, $\Pi$, $\Sigma$, `Lift`, proof-irrelevant canonical `ReflF`/`ReflS`, all $\beta$-rules (incl. `betaIWRec`, `betaW64BinPos`, `betaSilvmExecHalf`, `betaSilvmStepGround`), and all structural congruences.
- **`Silicon2LTT.Soundness.soundness_ax`:** `AxArgsOk Γ w op args → SemAxOk Γ w op args` — constructive soundness of all 30 primitive silicon axioms `0x53`–`0x70`.
- **`Silicon2LTT.silicon_2ltt_a_consistent`:** `∀ t : Tm, ¬ Nonempty (HasType [] t .Empty)` — **relative consistency of `2LTT-SILICON-A` (Module A, `caps = 0`, `axiom_mask = 0x0000`)**, proved **100% constructively** (`[propext, Quot.sound]` only, **zero `Classical.choice`**).

### 2. Module-A Classical Extension (`Silicon2LTT.ClassicalModel`)

- **`Silicon2LTT.Classical.silicon_2ltt_a_classical_consistent`:** `∀ t : Tm, ¬ Nonempty (HasType classicalAxCtx t .Empty)` — relative consistency of `2LTT-SILICON-A` + all 30 primitive silicon axioms + all 15 classical axioms simultaneously (`LEM_Prop` at strict `Sort S u`, `LEM_hProp` at fibrant `Sort F u`, unrestricted Module-A `LEM` at fibrant `Sort F u`, `DNE_Prop`, and `DNE_hProp`, across all quantifiable universe levels `u ∈ {0, 1, 2}`).
- **`Silicon2LTT.Classical.lem_prop_consistent`:** `u < 3 → ∀ t, ¬ Nonempty (HasType [tmLemPropTy u] t .Empty)`.
- **`Silicon2LTT.Classical.lem_hprop_consistent`:** `u < 3 → ∀ t, ¬ Nonempty (HasType [tmLemHPropTy u] t .Empty)`.
- **`Silicon2LTT.Classical.lem_closed_type_inhabited`:** for every closed well-typed `HasType [] A (.Sort s u)` (`u < 3`), `A + ¬A` is semantically inhabited.
- **`Silicon2LTT.Classical.sem_lem_prop_sound` & `sem_lem_hprop_sound`:** standalone semantic soundness at every level `u ≤ 3` (including top level `u = 3`).

---

## Complete Mapping of All 30 Primitive Silicon Axioms (`0x53`–`0x70`)

Every kernel axiom opcode in `spec/2LTT-SILICON-A.md` §8.5 and `check/siv3_check.c` maps 1-to-1 to a constructively proved theorem in `Silicon2LTT.SiliconAxioms` (zero `Classical.choice`, zero `sorryAx`) and is wired into `Denote.AxDenotes` and `Soundness.soundness_ax`:

| Opcode | Dec | Spec Rule | Lean 4 Theorem (`Silicon2LTT.Silicon.*`) | Lean Axioms |
|---|---:|---|---|---|
| `0x53` | 83 | `R-AX-BINREC-F` | `OP_AX_W64_BIN_REC_STEP_F` | `[propext, Quot.sound]` |
| `0x54` | 84 | `R-AX-BINREC-S` | `OP_AX_W64_BIN_REC_STEP_S` | `[propext, Quot.sound]` |
| `0x55` | 85 | `R-AX-SILVM-EXEC` | `OP_AX_SILVM_EXEC_STEP` | `[propext, Quot.sound]` |
| `0x56` | 86 | `R-AX-VM-ETA` | `OP_AX_VM_STATE_ETA` | *(none)* |
| `0x57` | 87 | `R-AX-W64-EXT` | `OP_AX_W64_EXT` | `[propext, Quot.sound]` |
| `0x58` | 88 | `R-AX-SLICE-LEN-SET` | `OP_AX_SLICE_LEN_SET` | `[propext]` |
| `0x59` | 89 | `R-AX-SLICE-GET-SET-EQ` | `OP_AX_SLICE_GET_SET_EQ` | `[propext]` |
| `0x5A` | 90 | `R-AX-SLICE-GET-SET-NE` | `OP_AX_SLICE_GET_SET_NE` | `[propext, Quot.sound]` |
| `0x5B` | 91 | `R-AX-SLICE-GET-OOB` | `OP_AX_SLICE_GET_OOB` | `[propext]` |
| `0x5C` | 92 | `R-AX-SLICE-SET-OOB` | `OP_AX_SLICE_SET_OOB` | `[propext]` |
| `0x5D` | 93 | `R-AX-SLICE-LEN-ZERO` | `OP_AX_SLICE_LEN_ZERO` | `[propext]` |
| `0x5E` | 94 | `R-AX-SLICE-GET-ZERO` | `OP_AX_SLICE_GET_ZERO` | `[propext]` |
| `0x5F` | 95 | `R-AX-ALU-AND` | `OP_AX_W64_AND_BIT` | `[propext, Quot.sound]` |
| `0x60` | 96 | `R-AX-ALU-OR` | `OP_AX_W64_OR_BIT` | `[propext, Quot.sound]` |
| `0x61` | 97 | `R-AX-ALU-XOR` | `OP_AX_W64_XOR_BIT` | `[propext, Quot.sound]` |
| `0x62` | 98 | `R-AX-ALU-SHL` | `OP_AX_W64_SHL_BIT` | `[propext, Quot.sound]` |
| `0x63` | 99 | `R-AX-ALU-SHR` | `OP_AX_W64_SHR_BIT` | `[propext, Quot.sound]` |
| `0x64` | 100 | `R-AX-ALU-CMOV` | `OP_AX_W64_CMOV_SPEC` | `[propext]` |
| `0x65` | 101 | `R-AX-ALU-EQ-REFL` | `OP_AX_W64_EQ_REFL` | `[propext]` |
| `0x66` | 102 | `R-AX-ALU-EQ-SOUND` | `OP_AX_W64_EQ_SOUND` | `[propext]` |
| `0x67` | 103 | `R-AX-ALU-LT` | `OP_AX_W64_LT_SPEC` | `[propext, Quot.sound]` |
| `0x68` | 104 | `R-AX-ALU-CLZ` | `OP_AX_W64_CLZ_SPEC` | `[propext, Quot.sound]` |
| `0x69` | 105 | `R-AX-ALU-ADD-LO` | `OP_AX_W64_ADD_LO_SPEC` | `[propext, Quot.sound]` |
| `0x6A` | 106 | `R-AX-ALU-ADD-COUT` | `OP_AX_W64_ADD_COUT_SPEC` | `[propext, Quot.sound]` |
| `0x6B` | 107 | `R-AX-ALU-SUB-LO` | `OP_AX_W64_SUB_LO_SPEC` | `[propext, Quot.sound]` |
| `0x6C` | 108 | `R-AX-ALU-SUB-BOUT` | `OP_AX_W64_SUB_BOUT_SPEC` | `[propext, Quot.sound]` |
| `0x6D` | 109 | `R-AX-ALU-MUL-LO` | `OP_AX_W64_MUL_LO_SPEC` | `[propext, Quot.sound]` |
| `0x6E` | 110 | `R-AX-ALU-MUL-HI` | `OP_AX_W64_MUL_HI_SPEC` | `[propext, Quot.sound]` |
| `0x6F` | 111 | `R-AX-ALU-CLMUL-LO` | `OP_AX_W64_CLMUL_LO_SPEC` | `[propext, Quot.sound]` |
| `0x70` | 112 | `R-AX-ALU-CLMUL-HI` | `OP_AX_W64_CLMUL_HI_SPEC` | `[propext, Quot.sound]` |

---

## Exact `#print axioms` Verification Output

Verified directly against Lean 4.36.0 via `lake env lean --stdin`:

```text
'Silicon2LTT.silicon_2ltt_a_consistent' depends on axioms: [propext, Quot.sound]
'Silicon2LTT.Soundness.soundness_typing' depends on axioms: [propext, Quot.sound]
'Silicon2LTT.Soundness.soundness_conv' depends on axioms: [propext, Quot.sound]
'Silicon2LTT.Soundness.soundness_ax' depends on axioms: [propext, Quot.sound]
'Silicon2LTT.not_sub_S_F' does not depend on any axioms
'Silicon2LTT.not_sub_S_F_any' does not depend on any axioms
'Silicon2LTT.not_cumulativity' does not depend on any axioms
'Silicon2LTT.not_cumulativity_general' does not depend on any axioms
'Silicon2LTT.Silicon.OP_AX_W64_BIN_REC_STEP_F' depends on axioms: [propext, Quot.sound]
'Silicon2LTT.Silicon.OP_AX_W64_BIN_REC_STEP_S' depends on axioms: [propext, Quot.sound]
'Silicon2LTT.Silicon.OP_AX_SILVM_EXEC_STEP' depends on axioms: [propext, Quot.sound]
'Silicon2LTT.Silicon.OP_AX_VM_STATE_ETA' does not depend on any axioms
'Silicon2LTT.Silicon.OP_AX_W64_EXT' depends on axioms: [propext, Quot.sound]
'Silicon2LTT.Silicon.OP_AX_SLICE_LEN_SET' depends on axioms: [propext]
'Silicon2LTT.Silicon.OP_AX_SLICE_GET_SET_EQ' depends on axioms: [propext]
'Silicon2LTT.Silicon.OP_AX_SLICE_GET_SET_NE' depends on axioms: [propext, Quot.sound]
'Silicon2LTT.Silicon.OP_AX_SLICE_GET_OOB' depends on axioms: [propext]
'Silicon2LTT.Silicon.OP_AX_SLICE_SET_OOB' depends on axioms: [propext]
'Silicon2LTT.Silicon.OP_AX_SLICE_LEN_ZERO' depends on axioms: [propext]
'Silicon2LTT.Silicon.OP_AX_SLICE_GET_ZERO' depends on axioms: [propext]
'Silicon2LTT.Silicon.OP_AX_W64_AND_BIT' depends on axioms: [propext, Quot.sound]
'Silicon2LTT.Silicon.OP_AX_W64_OR_BIT' depends on axioms: [propext, Quot.sound]
'Silicon2LTT.Silicon.OP_AX_W64_XOR_BIT' depends on axioms: [propext, Quot.sound]
'Silicon2LTT.Silicon.OP_AX_W64_SHL_BIT' depends on axioms: [propext, Quot.sound]
'Silicon2LTT.Silicon.OP_AX_W64_SHR_BIT' depends on axioms: [propext, Quot.sound]
'Silicon2LTT.Silicon.OP_AX_W64_CMOV_SPEC' depends on axioms: [propext]
'Silicon2LTT.Silicon.OP_AX_W64_EQ_REFL' depends on axioms: [propext]
'Silicon2LTT.Silicon.OP_AX_W64_EQ_SOUND' depends on axioms: [propext]
'Silicon2LTT.Silicon.OP_AX_W64_LT_SPEC' depends on axioms: [propext, Quot.sound]
'Silicon2LTT.Silicon.OP_AX_W64_CLZ_SPEC' depends on axioms: [propext, Quot.sound]
'Silicon2LTT.Silicon.OP_AX_W64_ADD_LO_SPEC' depends on axioms: [propext, Quot.sound]
'Silicon2LTT.Silicon.OP_AX_W64_ADD_COUT_SPEC' depends on axioms: [propext, Quot.sound]
'Silicon2LTT.Silicon.OP_AX_W64_SUB_LO_SPEC' depends on axioms: [propext, Quot.sound]
'Silicon2LTT.Silicon.OP_AX_W64_SUB_BOUT_SPEC' depends on axioms: [propext, Quot.sound]
'Silicon2LTT.Silicon.OP_AX_W64_MUL_LO_SPEC' depends on axioms: [propext, Quot.sound]
'Silicon2LTT.Silicon.OP_AX_W64_MUL_HI_SPEC' depends on axioms: [propext, Quot.sound]
'Silicon2LTT.Silicon.OP_AX_W64_CLMUL_LO_SPEC' depends on axioms: [propext, Quot.sound]
'Silicon2LTT.Silicon.OP_AX_W64_CLMUL_HI_SPEC' depends on axioms: [propext, Quot.sound]
'Silicon2LTT.Classical.silicon_2ltt_a_classical_consistent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Silicon2LTT.Classical.lem_prop_consistent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Silicon2LTT.Classical.lem_hprop_consistent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Silicon2LTT.Classical.lem_closed_type_inhabited' depends on axioms: [propext, Classical.choice, Quot.sound]
'Silicon2LTT.Classical.sem_lem_prop_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Silicon2LTT.Classical.sem_lem_hprop_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## Honest Scope & Trust Boundary

### What IS Mechanically Proved Here
1. **Relative Consistency of `2LTT-SILICON-A` (Module A, `caps = 0`, `axiom_mask = 0x0000`):** Relative to Lean 4's constructive type theory (`propext` + `Quot.sound`, zero `Classical.choice`), no closed derivation of `Empty` exists in the `2LTT-SILICON-A` core calculus with all 30 primitive silicon axioms (`0x53`–`0x70`), Large-Index Hybrid `IW`/`IWRec`, stage-polymorphic `Lift`, head-only `Sort F u <= Sort S u`, type-directed $\eta$ for `Unit`/`Pi`/`Sigma`/`Lift`, fibrant `IdF`/`Jf`, and strict `EqS`/`Js`/`Ks`.
2. **Exact Constructive Verification of All 30 Primitive Silicon Axioms (`0x53`–`0x70`):** Every ALU bit/recurrence law, every clamped `WordSlice` law (`len <= 2^21`), `w64_bin_rec` binary halving, `SilVM-0` halving recurrence (`silvm_exec`), `VmState` eta, and `Word64` bit extensionality is constructively proved directly against executable `BitVec 64` / `List (BitVec 64)` / 21-opcode `SilVM-0` models.
3. **Stage & Universe Discipline Negative Metatheorems:** Strict `Sort S u` cannot coerce to fibrant `Sort F v`, and distinct universe levels never coerce (`u ≠ v` requires explicit `Lift`).
4. **Module-A Classical Consistency (`LEM_Prop`, `LEM_hProp`, Module-A `LEM`):** Adding `LEM_Prop` (in strict `Sort S u`), `LEM_hProp` (on fibrant h-propositions), and Module-A unrestricted `LEM` (valid while `caps = 0` and Univalence is absent) remains relatively consistent relative to Lean 4 + `Classical.choice`.

### What Remains Open Future Work (NOT Claimed Here)
1. **Phase-3B Module B (`CAP_CUBICAL_I`, opcodes `0x80`–`0xFF`, `Glue`, Univalence):** This development covers Module A (`caps = 0`) only. Soundness of Cubical interval contexts, `transp`/`hcomp`/`Glue`, and Univalence (where unrestricted fibrant `LEM` fails while `LEM_hProp` and `LEM_Prop` remain compatible) requires a cubical/simplicial presheaf model and is out of scope here.
2. **Universe Hierarchy Depth & Universe-Polymorphic `DEF`s:** The semantic universe hierarchy in `Model.lean` is explicitly instantiated at concrete levels $0, 1, 2, 3$ (`MAX_UNIV = 3`, representing concrete `Module A _ {<K}` instances into Lean `Type 0 .. Type 3`), whereas the wire kernel supports universe-polymorphic `DEF` imports and `LEVEL_MAX = 65534`. Extending the fixed-depth semantic model to arbitrary finite $K < 65534$ and non-recursive `DEF` import DAGs is standard future work.
3. **C99 / Rust Binary-to-Spec Refinement:** This proof verifies the mathematical type theory and all 30 silicon axioms against the formal specification; it does **not** formally verify the C99 (`check/siv3_check.c`) or Rust (`crates/siv3-kernel/`) NbE implementation, binary TLV/SLIR-v3 parser, or `R-BUDGET-*` resource counters against the Lean AST.
