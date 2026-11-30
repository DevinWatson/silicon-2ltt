# `CEGIS_COINDUCTION_3C.md` — Phase 3C `IW-CEGIS-EG` Inductive Dominoes & Predicative `IM-CO-CEGIS` Coinductive Bisimulation

**Status:** ACTIVE (Phase 3 Wave 2, Clean-Sheet Master Plan v3.4)
**Owner:** `v3-3c-cegis`
**Companion Contracts:** [V3_MASTER_PLAN.md](V3_MASTER_PLAN.md), [SEMANTIC_ORACLE_GATE.md](SEMANTIC_ORACLE_GATE.md), [2LTT-SILICON-A.md](2LTT-SILICON-A.md)
**Zero-Float Law:** 100% pure-integer binary arithmetic across the entire Cert Plane (`kernels/bb3_iw_semsig.hip`, `units/cegis/`, `.slab` Zone-A payloads, `tests/test_3c_cegis.py`, `tests/oracles/oracle_3c_cegis.py`, and `evidence/*.json`). Zero floats, zero float-formatted metric strings, zero `__pycache__`.

---

## 1. `IW-CEGIS-EG` Inductive Dominoes & 64-Witness LDS `IW-SemSig` GPU Kernel

### 1.1 `kernels/bb3_iw_semsig.hip` -> `E:\math-big-bang-v2\hsaco\bb3_iw_semsig.hsaco`

Targeted at AMD Radeon RX 7900 XTX (`gfx1100`, Wave32, `0` FP, `0` scratch spills, `VGPR <= 96`, `LDS <= 32768 B`, `0` AMDGCN banned ISA patterns). Uses the shared `gpu_runtime.py` `GpuSlotLease` protocol and deterministic counter-PRNG `SplitMix64(BLAKE3_u64("SG3:RNG", seed || epoch || kernel_id || work_id))`.

- **64-Witness LDS Table (`IwWitness64`, 32 B $\times$ 64 = 2,048 B LDS):**
  Each workgroup (`256` threads) cooperatively loads 64 canonical inductive witnesses into `__shared__` LDS. Each witness `w in 0..63` holds three inductive variable bindings `(x, y, z)` with exact value/bit-vector words and lengths across four inductive families:
  - `FAMILY_NAT = 0` (`Nat`, unary Peano values & lengths);
  - `FAMILY_LISTB = 1` (`List Bool`, packed bit-vectors + explicit length `<= 16`);
  - `FAMILY_BINNAT = 2` (`BinNat`, binary-encoded natural numbers `bz | b0 | b1`);
  - `FAMILY_VECB = 3` (`Vec Bool n`, length-indexed vectors with Fording index `n`).
- **RPN Candidate Term Encoding (`IwTermProg`, 64 B aligned, depth `<= 4`):**
  Every candidate inductive term has AST depth `<= 4` and at most `15` RPN instructions (`ops[0..15]`), evaluated on a 5-slot scalar register stack (guaranteed zero AMDGCN `scratch_*` spills!).
- **Explicit Fuel-Overflow Masking (`valid_mask: u64`):**
  Every recursive inductive operation deducts exact step fuel from `fuel_limit`. If evaluation on witness `w` exhausts fuel or exceeds structural bounds, witness `w` is marked **invalid** (`bit w` of `valid_mask` cleared to `0`, `overflow_count += 1`).
  - **Zero False Semantic Collisions Law:** Two candidate terms `lhs` and `rhs` may be considered semantically agreeing on witness `w` **ONLY** when `((valid_mask_lhs & valid_mask_rhs) >> w) & 1 == 1` AND `(lhs_val[w], lhs_len[w]) == (rhs_val[w], rhs_len[w])`. A pair is admitted as a speculation candidate **ONLY** when `disagree_mask == 0` AND `popcount(common_valid_mask) >= min_valid` (default `64`, strictly `> 0`). Truncated/fuel-overflowing terms NEVER collide falsely!
- **Two Entry Points:**
  1. `bb3_iw_semsig_eval`: Computes 64-byte `IwSemSigOut` (`valid_mask`, 256-bit `sig[4]`, `valid_count`, `overflow_count`, `family_id`, `max_depth`) per term.
  2. `bb3_iw_semsig_pair_match`: Evaluates candidate pairs `(lhs, rhs)` simultaneously over all 64 LDS witnesses, returning 64-byte `IwPairMatchOut` (`valid_mask_lhs`, `valid_mask_rhs`, `common_valid_mask`, `agree_mask`, `disagree_mask`, `overflow_lhs`, `overflow_rhs`, `flags`).

### 1.2 E-Graph Rippling, Anti-Unification Lemma Speculation (`depth <= 3`) & Fording/Hedberg

`units/cegis/iw_cegis_eg.py` implements:
1. **E-Graph Congruence Closure & Rippling:** Tracks skeleton vs. wave-front annotations (wave-out / wave-in / fertilization) across inductive rewrite rules over `Nat`, `ListB`, `BinNat`, and `VecB`.
2. **Anti-Unification Lemma Speculation (`speculation_depth <= 3`):** When rippling blocks on an inductive step goal `G`, the engine computes least-general generalizations (anti-unifiers) of mismatched subterms up to depth `<= 3`, screens every candidate auxiliary lemma via the 64-witness `IW-SemSig` kernel (immediately discarding counterexamples and fuel-truncated non-collisions), and chains discovered auxiliary lemmas (e.g., `list_app_nil_r`, `list_app_assoc`, `list_rev_app` -> `list_rev_invol`; `bn_to_nat_succ`, `bn_to_nat_double` -> `bn_to_nat_add` -> `bn_add_assoc_nat`).
3. **Fording & Hedberg (`DecEq I -> UIP I`) in `2LTT-SILICON-A` Module A:**
   - Proves generic Hedberg combinator `hedberg_of_dec : Π (A : Sort(F,0)), DecEq A -> UIP A` as a `KIND_DEF` `ImportSig`, discharges `nat_dec_eq : DecEq Nat` by closed `Nat.rec`, and emits the **100% CLOSED** theorem:
     - `nat_uip : Π (x y : Nat) (p q : IdF Nat x y), IdF (IdF Nat x y) p q` (zero `OP_PI` domains!).
   - Encodes `VecB : Nat -> Sort(F, 0)` via Large-Index Hybrid `IW^f` with **Fording** (`IdF Nat idx zero` / `Σ m : Nat, IdF Nat idx (succ m) × Bool`), and uses `nat_uip` + `IW.rec` to prove closed vector Fording laws (`vec_len_eq`, `vec_head_vcons`, `vec_tail_vcons`).
4. **100% Closed Ring-2 Compilation (`axiom_mask = 0x0000`, `caps = 0`):**
   Every exported `.slab` passes opposite-CCX `siv3_check_gcc_o2.exe == siv3.exe` `R _ N` parity, has `0` undischarged step premises (`OP_PI(dom = OP_PI)` forbidden on closed theorems), and `0` dead `WORD_SLICE_LIT`s.

---

## 2. Predicative `IM-CO-CEGIS` Coinductive Bisimulation (`units/cegis/im_co_cegis.py`)

### 2.1 Predicative Causal Combinators (No Impredicative Pous Join)

In `2LTT-SILICON-A` Module A, streams are represented natively as `Stream A := Nat -> A` (`head s := s zero`, `tail s := λ n. s (succ n)`). Rather than an impredicative greatest-fixed-point / Pous join over `Prop`, `IM-CO-CEGIS` uses **strictly predicative** finite compositions of Module-A-proved causal combinators `F` satisfying the monotonicity/causality law `F ∘ B <= B ∘ F` (where `B(R)(s _ 1, s _ 2) := IdF A (head s _ 1) (head s _ 2) × R (tail s _ 1) (tail s _ 2)`), closed by `Nat`-iterated `Nat.rec` induction on observation depth `k : Nat`.

### 2.2 Unfolded-`DEF` Causal `COIH` Guard (`depth >= 1`)

A coinductive specification table carries non-recursive transparent `DEF` wrappers `DEF _ 0, ..., DEF _ {m-1}` (`def_ref < cur_def`) and a target body over `{VAR, CONS(+1), TAIL(-1), HEAD, COIH_CALL, DEF_REF}`.
- **Mandatory Unfolding Law:** Every `DEF_REF` MUST be transitively unfolded BEFORE evaluating the net causal guard depth at every `COIH_CALL` site.
- A `COIH_CALL` is guarded iff its unfolded net constructor depth is `>= 1` (and never drops below `0` after entering a `COIH` consumer).
- **`IM-NEG-3`:** Hiding `TAIL` inside one or more transparent `DEF` wrappers (`DEF _ 0(s) := TAIL(s); body := CONS(0, DEF _ 0(COIH))`) unfolds to `CONS(0, TAIL(COIH))` with net depth `1 - 1 = 0 < 1` -> **MUST REJECT** (both in `SilVM-0` and via Ring-2 `Spec_IM_COIH(im_neg_3) -> Empty`).

### 2.3 Lag-Invariant Bisimulation: Mandatory `c _ 0 = 0` & Explicit MSB vs. LSB Split

A closed frontier `F` (`1 <= |F| <= 64`) specifies radix $r \ge 2$, carry bound $B \ge 1$, mode `mode in {0 = MSB, 1 = LSB}`, state carries `c(q) in [-B, B]` for $q \in \{0, \dots, |F|-1\}$, and deterministic transitions `(q, d _ 1, d _ 2, q')`:
1. **Mandatory Initial-Carry Lock (`c _ 0 = 0`):** State `q = 0` MUST satisfy `c(0) == 0`.
2. **MSB Mode (`mode = 0`, Archimedean / `RealIM`):**
   ```math
   c_0 = 0, \qquad |c(q)| \le B, \qquad c(q') = r \cdot c(q) + d_1 - d_2.
   ```
   By induction on $n$ from $c _ 0 = 0$, the scaled prefix discrepancy equals $c _ n$, so $|\sum _ {k=0}^{n-1} (d _ 1(k) - d _ 2(k)) r^{-(k+1)}| = |c _ n| / r^n \le B / r^n \to 0$.
   - *Exact Arithmetic Note:* For base-2 signed digits $d \in \{-1, 0, 1\}$, `0.1(-1)(-1)...` $= 1/2 - 1/4 - 1/8 - \dots = 0 = 0.0000...$ ($|c _ k| \le 1$), `0.1000...` $= 1/2 = 0.0111...$ ($|c _ k| \le 1$), and `0.1(-1)1(-1)...` $= 1/3 = 0.0101...$ ($|c _ k| \le 1$). Meanwhile `0.11(-1)(-1)...` $= 1/2 = 0.0111...$ and `0.1(-1)(-1)...` $= 0 = 0.(-1)111...$ are equal streams achieving $|P _ k| = 2$ indefinitely; whereas `0.1(-1)(-1)...` ($= 0$) vs. `0.0111...` ($= 1/2$) are distinct with $|P _ 3| = 2$ (not yet refutable) and $|P _ 4| = 6 \ge 3$ (refuted at $k = 4$).
3. **LSB Mode (`mode = 1`, 2-adic / Carry-Save):**
   ```math
   c_0 = 0, \qquad |c(q)| \le B, \qquad d_1 + c(q) = d_2 + r \cdot c(q').
   ```
   By induction on $n$ from $c _ 0 = 0$, $\sum _ {k=0}^{n-1} d _ 1(k) r^k = \sum _ {k=0}^{n-1} d _ 2(k) r^k + r^n c _ n$, establishing exact equality in $\mathbb{Z} _ r$ (e.g., 2-adic `-1`: `1, 1, 1, ... == -1, 0, 0, ...` with $c _ 0 = 0, c _ {k \ge 1} = 1$, and carry-save doubling `2x == shl1(x)` on all bit streams).

### 2.4 All 4 Mandatory Negative Tests (`SEMANTIC_ORACLE_GATE.md` §3.5)

| Test ID | Witness / Input | Mandatory Outcome |
| :--- | :--- | :--- |
| **`IM-NEG-1`** | `r = 2, B = 1, c _ 0 = 1, d _ 1 = 0^\omega, d _ 2 = 1^\omega` (false `0 = 1`) | Rejected (`c _ 0 != 0`) + Ring-2 `Spec_IM_Bisim(bad_c0) -> Empty` |
| **`IM-NEG-2`** | `2a`: MSB rule on LSB 2-adic witness; `2b`: LSB rule on MSB witness | Rejected (recurrence mismatch) + Ring-2 `Spec_IM_Bisim(bad_mode) -> Empty` |
| **`IM-NEG-3`** | `DEF _ 0(s) := TAIL(s); body := CONS(0, DEF _ 0(COIH))` | Rejected after unfolding `DEF _ 0` (`depth = 0 < 1`) + Ring-2 `Spec_IM_COIH -> Empty` |
| **`IM-NEG-4`** | Redundant signed-digit streams at $|P _ k| = 2$ (`0.11(-1)(-1)...` vs `0.0111...`, `0.1(-1)(-1)...` vs `0.(-1)111...`, `0.1(-1)(-1)...` vs `0.011...` at $k=3$) | Apartness refuter MUST NOT refute at $|P _ k| = 2$; MUST refute ONLY at $|P _ k| \ge 3$ + Ring-2 `Spec_IM_Apartness(p2) -> Empty` |

---

## 3. Frozen Zone-A `WordSlice` Schemas & Semantic Mutants (`SM-17`, `SM-18`)

All Zone-A `WORD_SLICE_LIT` payloads embedded in `.slab` files use explicit 64-bit ASCII magic headers for clean-room re-decoding inside `tests/oracles/oracle_3c_cegis.py` (ZERO imports from Cert-Plane modules, `dead_slices == 0`):

| Magic (Hex / ASCII) | Word Layout (`u64` LE) | Subsystem |
| :--- | :--- | :--- |
| `0x495753454D534947` (`IWSEMSIG`) | `[magic, ver=1, family_id, num_pairs, pairs: (valid_lhs, valid_rhs, common, agree, disagree, req_min_common, expected_admit)...]` | `IW-CEGIS-EG` 64-witness fuel-masking audit |
| `0x494D424953494D31` (`IMBISIM1`) | `[magic, ver=1, mode(0=MSB/1=LSB), r, B, num_states, num_trans, carries[0..S-1](i64), trans: (q, d1_i64, d2_i64, q')...]` | `IM-CO-CEGIS` MSB/LSB frontier (`|F| <= 64`) |
| `0x494D434F49483331` (`IMCOIH31`) | `[magic, ver=1, num_defs, root_node, num_nodes, def_roots[0..D-1], nodes: packed(op, a, b)...]` | Unfolded-`DEF` causal `COIH` guard |
| `0x494D415052333100` (`IMAPR31\0`) | `[magic, ver=1, r=2, prefix_len, d1[0..k-1](i64), d2[0..k-1](i64)]` | Signed-digit apartness (`|P _ k| >= 3`) |

- **`SM-17` (Omitted `c _ 0 = 0` Lock):** Mutated `SilVM-0` checker drops the `c _ 0 == 0` guard, certifying `IM-NEG-1` (`0 = 1`) at `axiom_mask = 0`, passing opposite-CCX `C99 == Rust` Ring-2 parity, and killed by `oracle_3c_cegis.py`.
- **`SM-18` (Swapped MSB/LSB Recurrence & Un-Unfolded `DEF` `COIH` Guard):** Mutated `SilVM-0` checkers swap MSB/LSB recurrences (`IM-NEG-2`) and skip `DEF` unfolding before `COIH` guard checking (`IM-NEG-3`), passing opposite-CCX `C99 == Rust` Ring-2 parity at `axiom_mask = 0`, and killed by `oracle_3c_cegis.py`.

---

## 4. Paper Inputs & Scope Disclaimer

- **Paper Inputs:**
  1. `BUNDY-1993`: A. Bundy, A. Stevens, F. van Harmelen, A. Ireland, A. Smaill (1993), *Rippling: A heuristic for guiding inductive proofs*, Artificial Intelligence 62(2), 185–253.
  2. `HEDBERG-1998`: M. Hedberg (1998), *A coherence theorem for Martin-Löf's type theory*, J. Functional Programming 8(4), 413–436.
  3. `MCBRIDE-2000`: C. McBride (2000), *Dependently Typed Functional Programs and their Proofs* (Fording of indexed inductive families), PhD Thesis, University of Edinburgh.
  4. `POUS-2016`: D. Pous (2016), *Coinduction All the Way Up*, LICS 2016, 307–316 (contrasted with our strictly predicative `Nat`-iterated causal combinator closure).
  5. `SEMANTIC-ORACLE-V3.3`: `spec/SEMANTIC_ORACLE_GATE.md` (§§3.5, 4: `IM-NEG-1..4`, `SM-17`, `SM-18`).
- **Scope Disclaimer:** `IW-CEGIS-EG` and `IM-CO-CEGIS` certify specific closed inductive laws over `Nat`/`ListB`/`BinNat`/`VecB` and predicative coinductive stream/transducer bisimulations (`|F| <= 64`) in `2LTT-SILICON-A` Module A (`axiom_mask = 0x0000`, `caps = 0`). GPU 64-witness `IW-SemSig` screens candidate conjectures only and never certifies theorems; finite-frontier bisimulations apply strictly to the formalized stream definitions and do not claim any unproved global conjecture.
