# Frontier Track `PvsNP`: Pure-Silicon Complexity Core, 3-Barrier Guard & Rungs 1–3 Gate-Elimination Specification (`v3.4`)

> [!IMPORTANT]
> **Scope Disclaimer:** Every verified lower bound in this track holds **strictly** for the exact formalized circuit model and gate basis (`AC^0` depth-2 DNF, monotone `{\mathrm{AND}, \mathrm{OR}}`, full binary `$B _ 2$` linear gate-elimination, and De Morgan / unate `$U _ 2$` linear gate-elimination). Natural properties (Razborov–Rudich 1997) are restricted to Rung 3 bounded linear gate-elimination and are never classified as super-polynomial `$P \neq NP$` routes. **No proof of `$P \neq NP$` is claimed.**

---

## 1. Purpose & Alignment With Master Plan v3.4

Frontier Track `PvsNP` constructs a machine-checked, pure-silicon Boolean circuit complexity and gate-elimination research stack on `2LTT-SILICON-A` (`axiom_mask = 0x0000`, `caps = 0`, opposite-CCX dual-CPU Ring-2 parity `siv3_check_gcc_o2.exe == siv3.exe`) backed by bit-exact pure-integer `gfx1100` (AMD RX 7900 XTX) falsification kernels and an isolated off-Cert-Plane semantic oracle.

Every deliverable enforces **Master Plan v3.4's 6-Rule Frontier Proof-Mining Playbook**:

1. **Rule #1 (`DeltaMDL` Parametric Lift Law):** General lower bounds are proved as **constant-size** Module-A `Nat.rec` inductive theorems valid for all `$n \ge n _ 0$` (never finite enumeration tables).
2. **Rule #2 (Adversarial Circuit Falsifier):** Candidate lower bounds are attacked first by a live RX 7900 XTX bit-sliced `u64` random circuit hunter (`kernels/bb3_pvsnp_falsifier.hip`) and host `cadical.exe 2.1.2` exact CNF circuit synthesizer refuting false claims in `< 100 ms`.
3. **Rule #3 (3-Barrier Guard):** Every candidate proof route is explicitly tagged and gated against Baker–Gill–Solovay (1975) Relativization, Razborov–Rudich (1997) Natural Proofs (measured live via uniform-random vs BLAKE3-ARX PRG hit rates on GPU), and Aaronson–Wigderson (2009) Algebrization.
4. **Rule #4 (Pure Silicon Zero-Float Arithmetic):** Strictly zero floating-point instructions, zero floating-point Python values, zero `/` float division, and zero float-formatted metric strings anywhere in `units/complexity/`, `kernels/bb3_pvsnp_falsifier.hip`, `tests/oracles/oracle_pvsnp.py`, `tests/test_frontier_pvsnp.py`, or `evidence/*.json`. Slopes are carried as exact integer ratios `(slope_num, slope_den)` and `q10` fixed-point integers (`2048`, `2560`, `3072`).
5. **Rule #5 (Mandatory Anti-Vacuity Laws):** Every complexity class and lower-bound predicate is proved non-vacuous at `axiom_mask = 0x0000`, `caps = 0` via constructive witnesses (`ANTI-VAC-PVSNP-1`, `ANTI-VAC-PVSNP-2a`, `ANTI-VAC-PVSNP-2b`, `ANTI-VAC-PVSNP-3`).
6. **Rule #6 (Local Hardware Scaling Curve & Clean-Room Semantic Oracle):** Live RX 7900 XTX scaling measurements across `$10^4$`, `$10^5$`, and `$10^6$` blinded circuit evaluations (`B == B // 4` chunk-invariant, CPU bit-exact replay) paired with clean-room transitive DAG-reachability (`0` dead `WORD_SLICE_LIT`s), root-AST anti-`hstep` / anti-dummy audits, live 1-bit tamper rejection (`4/4`), `WORD_SLICE_LIT` byte-exact re-decoding, and `6/6` live semantic mutant kills (`SM-PVSNP-1..6`).

---

## 2. Module Map & Exclusive Ownership

| Module / Artifact | Role | Plane |
| :--- | :--- | :--- |
| `units/complexity/circuit_mod_a.py` | Rung 1 pure Module-A Boolean circuits (`B2`, `U2`, `MON`, `AC^0`), `3SAT`, `Clique`, `Permanent`, syntactic binary-resolution `res_proof_spec_d`, live `WORD_SLICE_LIT` binders (`mk_circuit_from_ws`, `bind_ws_pin`, `prove_concrete_computes_linear`), and `ANTI-VAC-PVSNP-2a, 2b, 3`. | Cert Plane (`axiom_mask = 0`, `caps = 0`) |
| `units/complexity/silvm_time_complexity.py` | Rung 1 `SilVM-0` deterministic polynomial time (`InP`), `InNP`, `Spec_P_ne_NP` & `Spec_P_ne_NP_Witness` formal statements, and constructive `ANTI-VAC-PVSNP-1` (`InP(Lang_PARITY64)`). | Cert Plane (`axiom_mask = 0`, `caps = 0`) |
| `units/complexity/rung2_classical.py` | Rung 2 `AC^0` depth-2 DNF `$2^{n-1}$` `PARITY` bound, `CircuitRewire` & `GateElimTools`, closed all-`n` monotone `Th_2` (`2n - 3`) / `Clique(3,3)` bounds, and closed all-`n` full `$B _ 2$` `MOD_3` (`2n - 3`) gate-elimination lift. | Cert Plane (`axiom_mask = 0`, `caps = 0`) |
| `units/complexity/gate_elim_closed.py` | 100% CLOSED Module-A inductive step proofs (`build_hstep_mon_th2`, `build_hstep_b2_mod3`, `build_hstep_u2_par`) discharging every `hstep_ty` obligation for `MON Th_2 >= 2n-3`, `B2 MOD_3 >= 2n-3`, and `U2 PARITY >= 3n-3`. | Cert Plane (`axiom_mask = 0`, `caps = 0`) |
| `units/complexity/barriers_guard.py` | 3-Barrier Guard (`BGS75`, `RR97`, `AW09`), `bb3_pvsnp_falsifier.hsaco` ISA audit & GPU==CPU replay, CaDiCaL 2.1.2 falsifier, and 65,536-sample RR97 PRG naturalness classifier. | Search + Audit Plane |
| `units/complexity/gate_elim_engine.py` | Rung 3 closed all-`n` `$U _ 2$` `PARITY_n >= 3n - 3` (`slope_q10 = 3072`), conditional `$B _ 2$` depth-2 combinator (`RUNG3-B2-MOD3-2P5N`, honestly tagged `conditional_combinator`, `closed_all_n = False`, with closed `n = 3` base & live 7-gate `n = 4` witness), and live RX 7900 XTX `$10^4 / 10^5 / 10^6$` scaling curve. | Cert + GPU Plane |
| `kernels/bb3_pvsnp_falsifier.hip` | Pure-integer `gfx1100` HIP kernels (`0` FP, `0` scratch, `0` AMDGCN ISA violations) -> `E:\math-big-bang-v2\hsaco\bb3_pvsnp_falsifier.hsaco`. | GPU Kernel |
| `tests/oracles/oracle_pvsnp.py` | Clean-room off-Cert-Plane semantic oracle (**ZERO** imports from `units/`, `kernels/`, `atlas/`, `proposers/`, `bench/`), transitive DAG-reachability & root-AST anti-`hstep` / anti-dummy auditor, Zone-A re-decoder, live 1-bit tamper tests (`4/4`), CaDiCaL cross-oracle, and `SM-PVSNP-1..6` kill suite. | Clean-Room Oracle Plane |
| `tests/test_frontier_pvsnp.py` | End-to-end verification & receipt sealing runner (`--check-only` default read-only vs `--write-receipt`). | Test Harness |

---

## 3. Rung 1 — Native Module-A Complexity Core & Anti-Vacuity Laws

### 3.1 Pure Mathematical `Spec` Discipline (Zero `SilVM-0` Inside Any `Spec`)

All circuit types, evaluation semantics, and target Boolean functions in `units/complexity/circuit_mod_a.py` live strictly in `Sort(F, 0)` using pure `Nat.rec` and `Bool.rec`:

- **Full Binary Basis `$B _ 2$`:** `OpB2 := (Bool * Bool) * (Bool * Bool)` encoding all 16 truth tables `((t00, t01), (t10, t11))`.
- **Restricted Bases:**
  - Unate / De Morgan basis `$U _ 2 := B _ 2 \setminus \{\mathrm{XOR}, \mathrm{XNOR}\}$` (`op != 6 /\ op != 9`).
  - Monotone basis `$\mathrm{MON} := \{\mathrm{AND}, \mathrm{OR}\}$` (`op = 8 \/ op = 14`).
  - Bounded-depth `AC^0` depth-2 DNF (`m` cubes over `n` variables) and general depth-`d` unbounded fan-in formulas.
- **DAG Circuits `Circuit(n, s)`:** Dependent tuple `(gates, out_w, acyclic, out_w < 2 + n + s)` where wires `0, 1` are constants `false, true`, wires `2 .. n + 1` are inputs `$x _ 0 \dots x _ {n-1}$`, and gate `g` (`0 <= g < s`) writes wire `2 + n + g` reading strictly earlier wires `< 2 + n + g`.
- **Syntactic Binary-Resolution Proof Complexity (`res_proof_spec_d`):** Every step `j` of a Resolution proof `pi` of length `L` over a 3-CNF formula `phi` is either an input clause of `phi` OR a syntactic binary resolvent of two earlier clauses `p1, p2 < j` on a pivot variable `v` (`cl_has_lit c1 (false, v) /\ cl_has_lit c2 (true, v)` with every non-pivot literal inherited into the resolvent), terminating in the empty clause `empty_cl`.
- **Complexity Classes & Formal Statement `$P \neq NP$` (`silvm_time_complexity.py`):**
  - `InP(L)` asserts the existence of a concrete `SilVM-0` word program `prog` and polynomial clock bound `(c, d)` such that for every input `x` of length `n`, `SilVM-0` halts within `c * (n + 1)^d + c` steps and outputs `L(x)`.
  - `InNP(L)` asserts the existence of a polynomial-time `SilVM-0` verifier `V(x, w)` and witness-length polynomial `p(n)` such that `L(x) <-> exists w, |w| <= p(|x|) /\ V(x, w) = true`.
  - **`Spec_P_ne_NP`** is the exact formal negation `(forall L, InNP(L) -> InP(L)) -> Empty` at `axiom_mask = 0x0000`, `caps = 0` (zero analysis axioms); **`Spec_P_ne_NP_Witness`** is the constructive separation witness `exists L, InNP(L) /\ (InP(L) -> Empty)`, with the implication `Spec_P_ne_NP_Witness -> Spec_P_ne_NP` proved alongside `InP(Lang_PARITY64)` inside `anti_vac_pvsnp_1.slab`.

### 3.2 Mandatory Anti-Vacuity Proofs (`ANTI-VAC-PVSNP-1..3`)

Every anti-vacuity proof is certified on opposite L3 CCXs (`C99 == Rust`, `axiom_mask = 0x0000`, `caps = 0`, `0` dead `WORD_SLICE_LIT`s):

| Proof ID | Slab File | Formal Statement Proved | Anti-Vacuity Guarantee |
| :--- | :--- | :--- | :--- |
| `ANTI-VAC-PVSNP-1` | `anti_vac_pvsnp_1.slab` | `InP(Lang_PARITY64)` + `Spec_P_ne_NP_Witness` + ground 32-instruction check (`3` items) | Proves formalized `P` is **non-empty** via an explicit 25-instruction `SilVM-0` parity machine + 32-instruction multi-word ground check (`56` VM steps). |
| `ANTI-VAC-PVSNP-2a` | `anti_vac_pvsnp_2a.slab` | `Pi (_ : Spec_CircuitLB(const_false, >= 1)), Empty` | Proves `Spec_CircuitLB` is **not vacuously always-true** via a live-bound 0-gate constant-0 circuit witness decoded from `ws_c0`. |
| `ANTI-VAC-PVSNP-2b` | `anti_vac_pvsnp_2b.slab` | `Pi (_ : Spec_CircuitLB(PARITY_4, >= 13)), Empty` | Refutes `> 3n` (`>= 13` at `n = 4`) via a live-bound 3-gate `B2` XOR chain (`PARITY_4`) decoded from `ws_p4`. |
| `ANTI-VAC-PVSNP-3` | `anti_vac_pvsnp_3.slab` | `Pi (_ : Spec_3SAT_UNSAT(sat_cnf_4v4c)), Empty` | Proves `Spec_3SAT_UNSAT` is non-vacuous via a live-bound satisfying assignment `x = (1, 1, 0, 1)` (`witness_bits = 11`) decoded from `ws_3sat`. |

---

## 4. Rungs 2 & 3 — Closed All-`n` Classical Lower Bounds, Conditional Combinators & Staircase

Four slabs emit **100% CLOSED constant-size `Nat.rec`** inductive theorems valid for all `$n$` with **ZERO undischarged `hstep_ty` premises** (Playbook Rule #1), certified by opposite-CCX `C99 == Rust` parity at `axiom_mask = 0x0000`, `caps = 0` with `0` dead `WORD_SLICE_LIT`s. One Rung 3 exploratory slab (`RUNG3-B2-MOD3-2P5N`) is explicitly labeled `conditional_combinator` (`closed_all_n = False`) while preserving its 100% CLOSED `n = 3` base theorem (`b2_mod3_n3_exact_lb_2`) and live-bound 7-gate `n = 4` witness:

| Rung & ID | Slab File | Status | Basis | Target Family | Verified Statement | Slope (`q10`) | Key Theorems Inside Slab |
| :--- | :--- | :---: | :--- | :--- | :--- | :---: | :--- |
| Rung 2 (`RUNG2-AC0-DEPTH2-PARITY`) | `rung2_ac0_depth2_parity.slab` | **`closed_all_n`** | `AC^0` Depth-2 DNF | `PARITY_n` | `m >= 2^{n-1}` cubes (`all n >= 1`) | exp | 100% CLOSED universal sensitivity + Pigeonhole (`d_pigeonhole`), live-bound `ws_gel`. |
| Rung 2 (`RUNG2-MONOTONE-LB`) | `rung2_monotone_lb.slab` | **`closed_all_n`** | `MON` `{AND, OR}` | `Th_2^n`, `Clique(3,3)` | `2n <= s + 3` (`all n`), `L(Clique(3,3)) >= 2` | `2048` | 100% CLOSED `monotone_th2_all_n_lb_2n_minus_3` (ZERO `hstep`!) + `monotone_clique3_3_exact_lb_2` + live-bound `monotone_clique3_3_witness_ub`. |
| Rung 2 (`RUNG2-B2-GATE-ELIM-2N`) | `rung2_b2_gate_elim.slab` | **`closed_all_n`** | Full `$B _ 2$` | `MOD_{3,r}^n` | `2n <= s + 3` (`all n, r`) | `2048` | 100% CLOSED `b2_mod3_all_n_lb_2n_minus_3` (ZERO `hstep`!) + `op_b2_3weight_pigeonhole` + `b2_mod3_base_n2_lb_1` + live-bound `b2_mod3_3_witness_ub`. |
| Rung 3B (`RUNG3-U2-PARITY-3N`) | `rung3_u2_parity_3n.slab` | **`closed_all_n`** | Unate `$U _ 2$` | `PARITY_n` | `3n <= s + 3` (`all n`, Schnorr 1974) | `3072` | 100% CLOSED `u2_parity_all_n_lb_3n_minus_3` (ZERO `hstep`!) + `u2_gate_has_killing_bit` + `u2_parity_n2_exact_lb_3` (`NotXor4`) + live-bound 6-gate `u2_parity_3_witness_ub`. |
| Rung 3A (`RUNG3-B2-MOD3-2P5N`) | `rung3_b2_depth2_2p5n.slab` | `conditional_combinator` | Full `$B _ 2$` | `MOD_{3,r}^n` | `HStep -> 5n <= 2s + 11` (`closed_all_n = False`) | `2560` | 100% CLOSED `b2_mod3_n3_exact_lb_2` + live-bound 7-gate `b2_mod3_4_witness_ub` + honestly tagged `conditional_combinator_b2_mod3_depth2_2p5n`. |

Strictly increasing **100% CLOSED all-`$n$`** linear gate-elimination staircase (excluding conditional combinators):

```math
2048 \;\; \left(2n,\; \mathrm{MON}\;\&\;B_2,\;\mathrm{CLOSED}\right) \;\;<\;\; 3072 \;\; \left(3n,\; U_2,\;\mathrm{CLOSED}\right)
```

---

## 5. Frozen Binary ABIs

### 5.1 Zone-A `WORD_SLICE_LIT` Formats (`u64` Little-Endian Words)

1. **`PVSNPCKT` (Circuit Witness, Magic `0x5056534E50434B54`):**
   - Header (`8` words): `[magic, version=1, n_vars, n_gates, basis_id, out_wire, target_fn_id, expected_tt]`.
   - Gate words (`n_gates` words): `word[g] = (op & 0xF) | ((in1 & 0xFFFF) << 4) | ((in2 & 0xFFFF) << 20)`.
   - Basis IDs: `0 = B2`, `1 = U2`, `2 = MON`, `3 = AC0_DEPTH2_DNF`.
2. **`PVSNP3ST` (3-SAT Instance + Witness, Magic `0x5056534E50335354`):**
   - Header (`5` words): `[magic, version=1, n_vars, n_clauses, witness_bits]`.
   - Clause words (`n_clauses` words): 3 packed 16-bit literals `p_k = (neg & 1) | ((var_idx & 0x7FFF) << 1)` at bit shifts `0, 16, 32`.
3. **`PVSNPGEL` (Gate-Elimination Case-Tree Certificate, Magic `0x5056534E5047454C`):**
   - Header (`10` words): `[magic, version=1, basis_id, family_id, slope_num, slope_den, offset_c, base_n0, base_size_lb, n_branches]`.
   - Branch words (`n_branches` words): `(branch_id & 0xFF) | ((vars_removed & 0xFF) << 8) | ((gates_eliminated & 0xFF) << 16) | ((branch_kind & 0xFF) << 24)`.
   - Branch kinds: `0 = elim_step` (must satisfy `vars_removed >= 1` and `slope_num * vars_removed <= slope_den * gates_eliminated`), `1 = contradiction`, `2 = deg_simplify` (`vars_removed == 0`, `gates_eliminated >= 1`).

### 5.2 GPU Kernel ABI (`kernels/bb3_pvsnp_falsifier.hip`, `gfx1100`)

Compiled via ROCm 6.4 `hipcc --genco --offload-arch=gfx1100 -nogpuinc -nogpulib -O3 -std=c++17 -Wall -Wextra -Werror` with **0 floating-point ops, 0 scratch spill, and 0 AMDGCN ISA violations**:

- **`CircuitDesc64` (`64 B` aligned):** `u32 n_vars`, `u32 n_gates`, `u32 basis_id`, `u32 out_wire`, `u64 expected_tt`, `u32 gates[8]`, `u64 pad`.
- **`EvalOutRec` (`16 B` aligned):** `u64 eval_tt`, `u32 flags` (`bit0=acyclic, bit1=basis_ok, bit2=out_ok, bit3=exact_match`), `u32 hdist`.
- **Three Pure-Integer Kernels:**
  1. `bb3_pvsnp_eval_batch`: Bit-sliced 64-input `u64` truth-table evaluator (all 64 inputs evaluated in parallel per thread in 1 word!).
  2. `bb3_pvsnp_falsify_hunt`: Deterministic BLAKE3-seeded (`SG3:RNG`) + SplitMix64 random circuit generator, counterexample detector, and depth-1 / depth-2 gate-elimination yield counter (`8 B` packed record per `work_id`, bit-exact GPU == CPU and chunk-invariant `B == B // 4`).
  3. `bb3_pvsnp_rr_naturalness`: Evaluates 6 Boolean-function properties (`P0`..`P5`) on 65,536 uniform-random 6-variable truth tables (`stream_mode = 0`) vs 65,536 2-round BLAKE3-ARX PRG truth tables (`stream_mode = 1`).

---

## 6. 3-Barrier Guard Policy (`BGS75`, `RR97`, `AW09`)

1. **Razborov–Rudich Naturalness Filter (`barriers_guard.py`):**
   - Measures live hit rates over 65,536 uniform-random and 65,536 ARX-PRG 6-variable truth tables on RX 7900 XTX.
   - Any constructive property with random hit rate `>= 128 / 1024` (`12.5%` in `q10`, i.e., Largeness) is flagged **`RR_NATURAL = True`** and capped at **`allowed_rung_max = 3`** (`superpoly_pvsnp_eligible = False`).
   - Verified live on 6 properties: `P0..P4` (`5/6` large constructive properties: ANF degree `>= 2`, `>= 3`, `>= 5`, non-affine, high sensitivity) are flagged **`RR_NATURAL = True`**; `P5` (`EXACT_MOD3`, hit rate `0/65536`) is flagged **`RR_NATURAL = False`** (Non-Large).
2. **Fail-Closed Barrier Enforcement (`evaluate_route_barriers`):**
   - Any Rung 4 (super-polynomial / `$P \neq NP$`) route tagged with `relativizes = True` (`BGS75`), `algebrizes = True` (`AW09`), or `rr_natural = True` (`RR97`) is unconditionally rejected with status `REJECTED_BY_BARRIER_GUARD`.
   - Two synthetic Rung-4 barrier canaries (`BLOCKED-RUNG4-NATURAL-ANF-SUPERPOLY`, `BLOCKED-RUNG4-DIAGONALIZATION`) are tested live on every run.

---

## 7. Clean-Room Semantic Oracle, DAG-Reachability, 1-Bit Tamper & Mutant Kill Matrix (`SM-PVSNP-1..6`)

`tests/oracles/oracle_pvsnp.py` executes strictly off the Cert Plane with **ZERO** imports from `units/`, `kernels/`, `atlas/`, `proposers/`, `bench/`, `check/`, `crates/`, `verify_v3`, or `gpu_runtime`. It verifies:

1. **Gate 1 (Anti-Vacuity + DAG Reachability):** All 4/4 anti-vacuity slabs (`ANTI-VAC-PVSNP-1, 2a, 2b, 3`) at `axiom_mask = 0`, `caps = 0`, live opposite-CCX `C99 == Rust` parity, syntactic `Pi -> Empty` checks on `2a`, `2b`, `3`, `0` dead `WORD_SLICE_LIT`s, and `0` dummy `forall x:Nat, IdF Nat x x` units.
2. **Gate 2 (Transitive DAG-Reachability, Root-AST Anti-`hstep` Audit & Byte-Exact Re-Decode):** All 8/8 witness/bound slabs raw-parsed from Zone A, transitive DAG-reachability walk from every item's `(type_root, body_root)` across `tag == 0` local refs, `tag == 1` monomorphic import refs, and `OP_CONST` refs asserting **`dead_word_slice_count = 0`** and **`unreferenced_arena_words = 0`** across all 9 slabs; root-AST guards verifying **4/4** closed all-`$n$` bounds have zero higher-order `hstep_ty` premises and **1/1** conditional combinator (`RUNG3-B2-MOD3-2P5N`) is honestly tagged `closed_all_n = False`; all 12 embedded `PVSNPCKT` / `PVSNP3ST` / `PVSNPGEL` `WORD_SLICE_LIT` payloads byte-exact matched against sidecar JSONs, independently brute-force evaluated, and base-case lower bounds cross-checked via clean-room `cadical.exe 2.1.2`.
3. **Gate 2B (Live 1-Bit Tamper Rejection, `4/4`):** Flips 1 bit in Zone-A `WORD_SLICE` payloads of exported `.slab`s (`anti_vac_pvsnp_2b`, `rung2_b2_gate_elim`, `rung3_u2_parity_3n`) AND rebuilds a valid-framing 1-bit-flipped `pin_ws_exact` slab (`TAMPER-TYPECHECK-1BIT`), asserting **both** `siv3_check_gcc_o2.exe` and `siv3.exe` reject all `4/4`.
4. **Gate 3 (Live 6/6 Real Non-Dummy Semantic Mutant Kill Matrix):** Every mutant builds a real temporary `.slab` in an isolated subprocess, **genuinely passes** opposite-CCX `C99 == Rust` `R_N` parity at `axiom_mask = 0x0000`, `caps = 0`, and is killed by `oracle_pvsnp.py`:

| Mutant ID | Poisoned Payload / Construction | Passes Ring-2 `R_N`? | Clean-Room Oracle Kill Mechanism |
| :--- | :--- | :---: | :--- |
| `SM-PVSNP-1` | Live-bound `PVSNPCKT` (`pin_ws_exact`, `0` dead slices) for `PARITY_4` with gate 2 opcode flipped `XOR (6) -> XNOR (9)` | YES (`axiom_mask = 0`) | Killed by independent truth-table evaluation (`eval_tt = 0x9669 != 0x6996`, `hdist = 16`). |
| `SM-PVSNP-2` | Live-bound `PVSNPCKT` (`pin_ws_exact`, `0` dead slices) declaring `basis_id = BASIS_U2` smuggling `XOR (op = 6)` for `PARITY_2` | YES (`axiom_mask = 0`) | Killed by independent basis enforcement (`op = 6` forbidden in `BASIS_U2`). |
| `SM-PVSNP-3` | Live-bound `PVSNPCKT` (`pin_ws_exact`, `0` dead slices) vacuous fanin-0 constant-0 wire (`n_gates = 0, out_wire = 0`) claiming `PARITY_4` | YES (`axiom_mask = 0`) | Killed by independent truth-table evaluation (`eval_tt = 0x0000 != 0x6996`, `hdist = 8`). |
| `SM-PVSNP-4` | Live-bound `PVSNPGEL` (`pin_ws_exact`, `0` dead slices) claiming `$L _ {B _ 2}(\mathrm{MOD} _ {3,0}^3) \ge 4$` (false circuit-size accounting) | YES (`axiom_mask = 0`) | Killed live by clean-room `cadical.exe 2.1.2` synthesizing a 3-gate `$B _ 2$` counterexample in `< 100 ms`. |
| `SM-PVSNP-5` | Live-bound `PVSNPGEL` (`0` dead slices) smuggling undischarged higher-order `OP_PI(dom=OP_PI)` premise claiming bogus `10*n <= s` | YES (`axiom_mask = 0`) | Killed by clean-room root-AST `has_leading_pi_domain` / `has_higher_order_step_premise` anti-`hstep` guard. |
| `SM-PVSNP-6` | Unreferenced dead `PVSNPCKT` import paired with dummy `forall x : Nat, IdF Nat x x` theorem | YES (`axiom_mask = 0`) | Killed by clean-room transitive DAG-reachability (`dead_word_slice_count = 1 > 0`) and `is_dummy_nat_refl = True`. |

---

## 8. Paper Inputs

- **BGS-1975:** T. Baker, J. Gill, R. Solovay (1975), *Relativizations of the `$P =? NP$` question*, SIAM J. Comput. 4(4), 431–442.
- **RR-1997:** A. A. Razborov, S. Rudich (1997), *Natural proofs*, J. Comput. System Sci. 55(1), 24–35.
- **AW-2009:** S. Aaronson, A. Wigderson (2009), *Algebrization: A new barrier in complexity theory*, ACM TOCT 1(1), 2:1–2:54.
- **SCHNORR-1974:** C. P. Schnorr (1974), *Zwei lineare untere Schranken für die Komplexität Boolescher Funktionen*, Computing 13, 155–171.
- **BLUM-1984:** N. Blum (1984), *A Boolean function requiring `$3n$` network size*, Theor. Comput. Sci. 28(3), 337–345.
- **HASTAD-1986:** J. Håstad (1986), *Almost optimal lower bounds for small depth circuits*, STOC 1986, 6–20.
- **RAZBOROV-1985:** A. A. Razborov (1985), *Lower bounds on the monotone complexity of some Boolean functions*, Dokl. Akad. Nauk SSSR 281, 798–801.
