# Mechanism Card — Live RX 7900 XTX Frontier Hunt A (`PvsNP` Rung 3: Constructive `$B _ 2$` & `$U _ 2$` Gate-Elimination Past `$2.5n \to 3n \to 4n$`)

> [!IMPORTANT]
> **Explicit Scope Disclaimer:** Every lower bound sought, tested, or formally proved in Hunt A holds **strictly** for the exact formalized finite-basis Boolean circuit model (`$B _ 2$` full 16-gate binary basis and `$U _ 2 = B _ 2 \setminus \{\mathrm{XOR}, \mathrm{XNOR}\}$` unate binary basis) in the linear Rung 3 gate-elimination regime. Every gate-elimination invariant audited here is explicitly scoped under the Razborov–Rudich (1997) Natural Proofs barrier (`allowed_rung_max = 3`, `superpoly_pvsnp_eligible = False`). Finite circuit synthesis (`$n \le 7$`) and GPU screening (`$\ge 10^7$` evaluations) are strictly search/falsification inputs and never certify an all-`$n$` theorem; only Ring-2 opposite-CCX Module-A proofs (`axiom_mask = 0x0000`, `caps = 0`, `0` undischarged `hstep` premises) certify universal all-`$n$` bounds. **Hunt A does NOT claim a proof of `$P \neq NP$` or any super-linear circuit lower bound.**

---

## 1. Mechanism Card v1 Fields (Pre-Compute Registration)

1. **Mechanism ID & Owner:** `HUNT-A-PVSNP-RUNG3-GE-20261123` (`hunt-a-pvsnp`, exclusive write territory `hunts/hunt_a_pvsnp/`, `E:\math-big-bang-v2\hunts\hunt_a\`, `E:\math-big-bang-v2\hunts\hsaco\`, `evidence/hunts/hunt_a_pvsnp.json`).
2. **Target Mathematical Objects:**
   - **Full Binary Basis `$B _ 2$` (all 16 binary Boolean operators):**
     - Symmetric modular families `$\mathrm{MOD} _ {3,r}^n(x) := [\sum _ {k=0}^{n-1} x _ k \equiv r \pmod 3]$`, `$\mathrm{MOD} _ {4,r}^n$`, and parity-coupled / threshold-coupled symmetric families (`$\mathrm{MOD} _ {3,r}^n \oplus \mathrm{PARITY} _ n$`, `$\mathrm{Th} _ k^n$`).
     - Quadratic and affine-invariant families `$Q _ {2,n}$` (inner-product / bilinear forms over `$\mathbb{F} _ 2$`), multi-output symmetric bundles (`$(\mathrm{MOD} _ {3,0}^n, \mathrm{MOD} _ {3,1}^n)$`, `$(\mathrm{PARITY} _ n, \mathrm{Th} _ 2^n)$`, `$(\mathrm{PARITY} _ n, \mathrm{MOD} _ {3,r}^n)$`), and explicit affine-disperser small-`$n$` instances.
     - **Objective A1 Target:** Discharge `$B _ 2$` slope `$\ge 5/2$` (`2560 q10`, e.g., `$5n \le 2s + c$`) as a **100% CLOSED zero-axiom all-`$n$` Module-A theorem** with ZERO undischarged `hstep` premises.
     - **Objective A2 `$B _ 2$` Frontier Target:** Push `$B _ 2$` strictly past `2560 q10` toward `3072 q10` (`$3n - c$`) via amortized potential vectors and depth-2 / affine-substitution case-trees.
   - **Unate / De Morgan Basis `$U _ 2 = B _ 2 \setminus \{\mathrm{XOR}, \mathrm{XNOR}\}$`:**
     - Wave 1 closed `$L _ {U _ 2}(\mathrm{PARITY} _ n) \ge 3n - 3$` (`3072 q10`).
     - **Objective A2 `$U _ 2$` Frontier Target:** Push `$U _ 2$` strictly past `3072 q10` toward `3584 q10` (`$3.5n - c$`) and `4096 q10` (`$4n - c$`, e.g., Zwick-type `$\mathrm{MOD} _ {3,r}^n$` or coupled symmetric families) as a **100% CLOSED zero-axiom all-`$n$` Module-A theorem**.
   - **Amortized Gate-Elimination Potential Vectors:** Exact integer potential functionals
     ```math
     \Phi(C) = w_g \cdot s(C) + w_{\mathrm{in}} \cdot \sum_{i} \mathbf{1}[\mathrm{fo}(x_i) \ge 2] + w_{\mathrm{fan2}} \cdot |\{g : \mathrm{fo}(g) \ge 2\}| + w_{\mathrm{xor}} \cdot |\{g : \mathrm{op}(g) \in \{\mathrm{XOR}, \mathrm{XNOR}\}\}|
     ```
     parametrized over exact integers `(w_g, w_in, w_fan2, w_xor)` with `w_g >= 1` and exact rational slope `(slope_num, slope_den)` (`slope_q10 = (slope_num * 1024) // slope_den`), ZERO floats anywhere.
3. **Named Finite Objects for GPU & SAT Compute:**
   - **Object F1 (`bb3_pvsnp_falsifier.hsaco`):** Existing Phase-3 verified `gfx1100` kernel (`E:\math-big-bang-v2\hsaco\bb3_pvsnp_falsifier.hsaco`) executing bit-sliced 64-input `u64` random circuit hunts (`n = 3..6`, `s = 1..8`, bases `B2`/`U2`/`MON`) and 65,536-sample RR97 PRG naturalness probes.
   - **Object F2 (`bb3_hunt_a_miner.hsaco`):** Dedicated pure-integer `gfx1100` Hunt-A GPU kernel (`hunts/hunt_a_pvsnp/bb3_hunt_a_miner.hip` -> `E:\math-big-bang-v2\hunts\hsaco\bb3_hunt_a_miner.hsaco`, compiled with `-nogpuinc -nogpulib -O3 -std=c++17 -Wall -Wextra -Werror`, audited to `0` AMDGCN FP/scratch/ISA violations by `verify_v3.inspect_hsaco_file`). Evaluates `>= 10^7` bit-sliced `u64` circuits up to `n <= 6`, `s <= 14` gates, tracking exact 1-variable constant restriction (`x_i = b`), 2-variable constant restriction (`(x_i, x_j) = (a, b)`), 2-variable opposite-bit affine substitution (`x_i = ~x_j`, preserving `MOD_3`!), exact killing-bit cascade propagation, minimal-circuit degeneracy/dead-gate filtering, and exact integer potential drops `DeltaPhi` across parameterized `(w_g, w_in, w_fan2, w_xor)` vectors.
   - **Object F3 (`cadical.exe 2.1.2` Exact SAT Circuit Synthesizer & Case-Tree Refuter):** Exact normal-form + co-lex CNF circuit synthesis (`n = 2..6`, `s = 1..15`) computing exact minimal circuit sizes `$L _ {B _ 2}(f)$` and `$L _ {U _ 2}(f)$` and checking every proposed gate-elimination case-tree invariant against small minimal circuits (`n = 3..6`) to synthesize adversarial counterexample circuits whenever an invariant leaks!
4. **Bit-Exact Replay & Hardware Resource Contract:**
   - Every GPU run acquires `gpu_runtime.GpuSlotLease` (`Global\CodexThetaDisplayGPU-slots-v1`, `<= 6 GiB` VRAM per slot), logs to `ai-council/GPU-BOARD.md`, and verifies BOTH **100% bit-exact GPU == CPU BLAKE3 replay** on sampled/full lanes AND **`B == B // 4` chunk-invariance**.
   - Never touches TDR thresholds, driver, power, or display settings.
5. **Exact Falsification Harness & Failure Criteria:**
   - Every candidate lower-bound claim `$L _ B(f) \ge \alpha n - c$` and every candidate gate-elimination rule ("every minimal circuit in family `F` has a restriction eliminating `>= dg` gates per `dv` variables or lowering potential by `>= dPhi`") is attacked first by:
     1. Live RX 7900 XTX `>= 10^7` circuit evaluations searching for counterexample circuits and worst-case minimal topologies;
     2. Host `cadical.exe 2.1.2` exact synthesis finding either an exact smaller circuit (refuting the conjectured bound) OR an exact minimal circuit matching the target function that violates the conjectured elimination rule (refuting the rule!).
   - Every refuted conjecture and its exact minimal counterexample circuit (explicit gate list, basis, truth table, and verification receipt) is logged verbatim in `evidence/hunts/hunt_a_pvsnp.json` and `hunts/hunt_a_pvsnp/HUNT_A_DOSSIER.md`.
6. **Razborov–Rudich 3-Barrier Guard (`BGS75`, `RR97`, `AW09`):**
   - Every candidate gate-elimination property is evaluated against the 3-Barrier Guard (`units.complexity.barriers_guard`):
     - **BGS-1975 (Relativization):** Circuit gate-elimination is non-relativizing as a non-uniform finite model, yet yields strictly linear Rung 3 bounds.
     - **RR-1997 (Natural Proofs):** Sensitivity, non-linearity, high ANF degree, and subfunction-richness properties are Large (`>= 128/1024` on random 6-var truth tables) and Constructive (`poly(2^n)`), hence flagged **`RR_NATURAL = True`** and strictly capped at **`allowed_rung_max = 3`** (`superpoly_pvsnp_eligible = False`). Sparse exact-family properties (`EXACT_MOD3`, `EXACT_PARITY`) are Non-Large (`RR_NATURAL = False`) but do not generalize to super-linear bounds under local fanout-based gate elimination.
     - **AW-2009 (Algebrization):** Gate-elimination does not bypass algebrization for `P != NP`.
7. **Ring-2 Opposite-CCX Verification Contract (Certification Plane):**
   - Every promoted universal all-`$n$` theorem is compiled into a standalone Module-A `.slab` in `E:\math-big-bang-v2\hunts\hunt_a\` (with raw sidecar `.json`) and certified by:
     - Independent C99 (`E:\math-big-bang-v2\bin\c99\siv3_check_gcc_o2.exe`) and Rust (`E:\math-big-bang-v2\cargo-target\release\siv3.exe`) checkers pinned to opposite AMD L3 CCXs with a fresh 128-bit CSPRNG nonce (`C99 == Rust`, identical `R_N`);
     - `axiom_mask = 0x0000`, `caps = 0`, ZERO `SilVM-0` inside any `Spec`;
     - **ZERO undischarged `hstep` premises** (`has_leading_pi_domain = False`, `has_higher_order_step_premise = False`, i.e., `0` outer `OP_PI(dom=OP_PI)`!);
     - **ZERO dead `WORD_SLICE_LIT`s** and **`0` unreferenced arena words** via clean-room transitive DAG-reachability;
     - **Live 1-bit tamper rejection** (`C99` and `Rust` both reject 1-bit Zone-A flips on every exported Hunt-A `.slab`).
8. **Zero-Float & Hygiene Contract:**
   - Strictly ZERO floats, ZERO `/` float division, ZERO float-formatted metric strings anywhere in `hunts/hunt_a_pvsnp/` or `evidence/hunts/hunt_a_pvsnp.json`.
   - `PYTHONDONTWRITEBYTECODE=1`, `0` `__pycache__` directories, every tracked file `< 1,000,000 B`, and `verify_v3.scan_python_file` / `scan_json_file` / `scan_markdown_file` / `scan_c_or_hip_file` / `inspect_hsaco_file` = `0` violations.
   - Zero modifications to any Phase 1–3 file (`check/`, `check_b/`, `crates/`, `units/`, `kernels/`, `atlas/`, `proposers/`, `bench/`, `tests/`, `verify_v3.py`, or existing `evidence/*.json`).
9. **Stop & Escalation Conditions:**
   - Stop immediately on any HIP/runtime error code, GPU==CPU replay mismatch, chunk-invariance mismatch, opposite-CCX C99/Rust disagreement, or AMDGCN ISA violation; report honestly without hiding failures.
   - If a candidate slope past `2.5n` (`B2`) or `3n` (`U2`) has an open case-tree gap that cannot be discharged constructively without axioms, report it honestly as an open frontier gap with its exact obstructing circuit topology rather than smuggling an undischarged `hstep` premise.

---

## 2. Paper Inputs

- **SCHNORR-1974:** C. P. Schnorr (1974), *Zwei lineare untere Schranken für die Komplexität Boolescher Funktionen*, Computing 13, 155–171.
- **STOCKMEYER-1977:** L. J. Stockmeyer (1977), *On the combinational complexity of certain symmetric Boolean functions*, Math. Systems Theory 10, 323–336.
- **PAUL-1977:** W. J. Paul (1977), *A `$2.5n$`-lower bound on the combinational complexity of Boolean functions*, SIAM J. Comput. 6(3), 427–443.
- **BLUM-1984:** N. Blum (1984), *A Boolean function requiring `$3n$` network size*, Theor. Comput. Sci. 28(3), 337–345.
- **ZWICK-1991:** U. Zwick (1991), *A `$4n$` lower bound on the combinational complexity of certain symmetric Boolean functions over the basis of unate dyadic Boolean functions*, SIAM J. Comput. 20(3), 499–505.
- **RR-1997:** A. A. Razborov, S. Rudich (1997), *Natural proofs*, J. Comput. System Sci. 55(1), 24–35.
- **BGS-1975:** T. Baker, J. Gill, R. Solovay (1975), *Relativizations of the `$P =? NP$` question*, SIAM J. Comput. 4(4), 431–442.
- **AW-2009:** S. Aaronson, A. Wigderson (2009), *Algebrization: A new barrier in complexity theory*, ACM TOCT 1(1), 2:1–2:54.
- **DK-2011:** E. Demenkov, A. S. Kulikov (2011), *An elementary proof of a `$3n - o(n)$` lower bound on the circuit complexity of affine dispersers*, MFCS 2011, 256–265.
- **FGHK-2016:** M. G. Find, A. Golovnev, E. A. Hirsch, A. S. Kulikov (2016), *A better-than-`$3n$` lower bound for the circuit complexity of an explicit function*, FOCS 2016, 89–98.
- **LY-2022:** J. Li, T. Yang (2022), *`$3.1n - o(n)$` circuit lower bounds for explicit functions*, STOC 2022, 1180–1193.
