# Mechanism Card — Round-2 High-Duty-Cycle RX 7900 XTX Frontier Track A (`PvsNP`: `$B _ 2$`/`$U _ 2$` Circuit Falsifier, Gate-Elimination Case-Tree & Rung-4 Non-Natural Probe Miner)

> [!IMPORTANT]
> **Explicit Scope & Scientific Honesty Disclaimer (`AGENTS.md`):**
> Every circuit synthesis witness, gate-elimination potential tuple, `$\mathbb{F} _ 2$` tensor-rank decomposition, and Razborov–Rudich non-naturalness probe mined in Round-2 Track A holds **strictly** for the exact finite-`$n$` / finite-dimension binary objects evaluated (`$n \in \{6, 7, 8\}$` circuits over `$B _ 2$` and `$U _ 2 = B _ 2 \setminus \{\mathrm{XOR}, \mathrm{XNOR}\}$`, bilinear tensors over `$\mathbb{F} _ 2$` up to `$3 \times 3$` matrix multiplication, and `64`-bit Boolean properties on `$n = 6$`). **Finite-`$n$` and bounded-model lower bounds or decompositions say NOTHING beyond what is formally proved.** GPU evaluations are strictly pure-integer search/screening and never certify a theorem; only standalone Module-A `.slab` certificates dual-verified on opposite AMD L3 CCXs (`siv3_check_gcc_o2.exe == siv3.exe`, `axiom_mask = 0x0000`, `caps = 0`, `0` undischarged `hstep` premises, `0` dead `WORD_SLICE_LIT`s) certify formal statements. **Track A does NOT claim a proof of `$P \neq NP$` or any super-linear circuit lower bound.**

---

## 1. Mechanism Card v1 Fields (Pre-Compute Registration)

1. **Mechanism ID & Owner:**
   - `HUNT-R2-A-PVSNP-20261123` (`r2-hunt-a`).
   - Exclusive source directory: `c:\Users\devin\Desktop\math\math-big-bang-v2\hunts_r2\hunt_a_pvsnp\`.
   - Heavy binary/queue/cert directory: `E:\math-big-bang-v2\hunts_r2\` (`hsaco/r2_hunt_a_pvsnp.hsaco`, `const/hunt_a_const.bin`, `queue/hunt_a/*.r2q`, `cert/hunt_a/`).
   - Shared frozen ABI contract: `hunts_r2/native/r2_abi.h` (`R2_ABI_V1`, `R2_ABI_MAGIC = 0x3156494241325200ULL`, `hunt_id = 1`).
2. **Target Mathematical Objects (4 Concurrent `kind_id` Sub-Tracks):**
   - **`kind_id = 1` (`$B _ 2$` Affine-Disperser `$3.1n+$` Falsifier, `$n = 6$`, up to `24` binary gates):**
     Bit-sliced `64`-bit truth-table DAGs over full `$B _ 2$` (all 16 binary Boolean operators, 10 non-degenerate ops + output polarity folding) evolving via persistent on-device simulated annealing + elitist crossover against 16 hard `$n = 6$` affine-disperser / quadratic-cubic / `$\mathbb{F} _ {64}$` trace & inversion targets to pin exact minimal `$B _ 2$` circuit sizes and falsify inflated lower-bound conjectures.
   - **`kind_id = 2` (`$U _ 2$` `$4n$`–`$5n$` Wire-Bundle / `$\mathrm{MOD} _ 3$`/`$\mathrm{MOD} _ 5$`/Symmetric Falsifier, `$n = 6$`, up to `28` binary gates):**
     Bit-sliced `64`-bit DAGs strictly over `$U _ 2 = B _ 2 \setminus \{\mathrm{XOR}, \mathrm{XNOR}\}$` targeting `$\mathrm{MOD} _ {3,r}^6$`, `$\mathrm{MOD} _ {5,r}^6$`, `$\mathrm{Exact} _ k^6$`, `$\mathrm{PARITY} _ 6$` (exact optimum `15` control), `$\mathrm{MOD} _ {4,r}^6$`, and Zwick-regime symmetric functions, tracking exact active gate counts and 1-variable constant restriction eliminations to falsify over-optimistic `$U _ 2$` potential functions.
   - **`kind_id = 3` (`$n = 7$`/`$n = 8$` `256`-Bit Hard-Target & Gate-Elimination Potential Miner):**
     - **Sub-mode 3A (`$n = 7, 8$` minimal-circuit falsifier):** Evaluates `128`-bit (`$n = 7$`) and `256`-bit (`$n = 8$`, `4 x uint64_t`) truth tables up to `28` gates over `$B _ 2$` and `$U _ 2$` via zero-bank-conflict LDS chunked evaluation (`$\mathrm{MOD} _ 3^7$`, `$\mathrm{MOD} _ 3^8$`, `$\mathrm{GF}(2^7)$`/`$\mathrm{GF}(2^8)$` AES inversion bit 0, `$\mathrm{PARITY} _ 7$`, `$\mathrm{PARITY} _ 8$`).
     - **Sub-mode 3B (Gate-Elimination potential tuple miner):** Evolves exact integer potential tuples `$(w _ g, w _ {\mathrm{deg}1}, w _ {\mathrm{deg}2}, w _ {\mathrm{xor}}, w _ {\mathrm{bundle}})$` with fixed power-of-2 denominator `$w _ g = 16$` against `64` pinned adversarial `$B _ 2$`/`$U _ 2$` minimal sub-DAG topologies in `const_buf`, testing exact 1-variable constant restrictions, 2-variable constant restrictions, and 1-equation affine substitutions `$x _ j := x _ i \oplus c$` to seek candidate zero-violation `$\ge 3.1n$` (`$B _ 2$`) and `$\ge 4.0n$` (`$U _ 2$`) amortization witnesses.
   - **`kind_id = 4` (Rung-4 Algebraic `$\mathbb{F} _ 2$` Tensor-Rank Falsifier & `MCSP`/`RR97` Non-Naturalness Probe Miner):**
     - **Sub-mode 4A (`$\mathbb{F} _ 2$` matrix-multiplication tensor-rank falsifier):** Bit-sliced rank-1 bilinear triple decompositions `$(u, v, w) \in \mathbb{F} _ 2^9 \times \mathbb{F} _ 2^9 \times \mathbb{F} _ 2^9$` up to rank `24` (packed in `24 x uint32_t`) using exact `$\mathbb{F} _ 2$` flip-graph transitions and targeted bit flips across `$\langle 2,2,2 \rangle$` (Strassen rank-7 control), `$\langle 2,2,3 \rangle$`, `$\langle 2,3,2 \rangle$`, `$\langle 2,3,3 \rangle$`, `$\langle 3,2,3 \rangle$`, full `$\langle 3,3,3 \rangle$` (`$3 \times 3$` MM over `$\mathbb{F} _ 2$`, searching rank `$\le 23$` and `$\le 22$`), and `$4 \times 4$` block sub-tensors.
     - **Sub-mode 4B (`MCSP` vs `RR97` non-naturalness probe miner):** Evaluates parameterized pure-integer algebraic/spectral predicates (exact 6-var ANF Mobius transform degree & top-degree weight, total Boolean influence, derivative flatness, subfunction count) across `1,024` uniform-random and `1,024` small-circuit BLAKE3-ARX PRG `64`-bit truth tables pinned in `const_buf`, screening strictly for **Non-Large** predicates failing the Razborov–Rudich largeness criterion yet separating hard explicit targets or PRG outputs.
3. **Named Finite Objects & Persistent Memory Architecture:**
   - **Compiled Kernel:** `E:\math-big-bang-v2\hunts_r2\hsaco\r2_hunt_a_pvsnp.hsaco` (`gfx1100`, Wave32, `0` AMDGCN FP instructions, `0` scratch spills, `<= 96` VGPRs, `30,720 B <= 32,768 B` LDS, verified via `verify_v3.inspect_hsaco_file`).
   - **Constant Buffer:** `E:\math-big-bang-v2\hunts_r2\const\hunt_a_const.bin` generated deterministically by `build_const_a.py` with official BLAKE3-256 manifest.
   - **Persistent Arena (`state_arena`):** Adaptive `num_slots = cfg->arena_bytes >> 7` (`128 B` per `R2ArenaSlotA`, 64-byte aligned). At `1,879,048,192 B` (`1.75 GiB` per stream, `3.5 GiB` across 2 async streams), holds **`14,680,064` persistent islands per stream (`29,360,128` across 2 streams, exceeding `>= 8,388,608`)**, strictly inside the `6 GiB` per-slot VRAM ceiling.
   - **Throughput & Duty-Cycle Target:** Scales linearly with `cfg->inner_iters` to `~350 ms` per async dispatch at **`>= 2e10` circuit/tensor evaluations per minute (`>= 333,333,334` evals/s)** per slot across the 3-slot 90%-duty-cycle architecture.
4. **Bit-Exact Replay & Determinism Contract:**
   - Every arena slot `s` evolves strictly from `(cfg->seed_u64, s)` + `const_buf` + its own persistent 128-byte state (including archived elite genome), eliminating cross-thread write-read races and making `r2_init_state` + `r2_step_batch` **100% bit-exact deterministic** between RX 7900 XTX (`r2_hunt_a_pvsnp.hsaco`) and the pure-integer CPU mirror (`replay_hunt_a.py`).
   - Block-wide LDS reduction aggregates `evals_completed`, `hits_total`, `digest_xor_lo`, `digest_xor_hi`, `metric_a`, and `metric_b` with a CAS-capped `records_emitted <= cfg->max_out_records` guard.
   - Smoke tests acquire `gpu_runtime.GpuSlotLease` (`Global\CodexThetaDisplayGPU-slots-v1`), log to `ai-council/GPU-BOARD.md`, release immediately (`< 5 s`), and never alter TDR, driver, power, or display settings.
5. **Exact Falsification Harness & Async Certification Pipeline (`cert_hunt_a.py`):**
   - Polls `E:\math-big-bang-v2\hunts_r2\queue\hunt_a\*.r2q`, verifies `R2_QUEUE_FILE_MAGIC`, header framing, and trailing 32-byte `BLAKE3-256` digest.
   - Re-evaluates every `R2CandidateRecord` payload bit-for-bit on CPU (`replay_hunt_a.verify_candidate_record`), rejecting any unverified or corrupted record.
   - Cross-checks discovered minimal small-`$n$` circuits via `cadical.exe 2.1.2` exact CNF synthesis (`units.complexity.barriers_guard.synthesize_circuit_cadical`) and audits candidate properties through the 3-Barrier Guard (`units.complexity.barriers_guard.evaluate_route_barriers`).
   - Compiles certified minimal-circuit and `$\mathbb{F} _ 2$` tensor-rank discoveries into standalone Module-A `.slab` certificates (`PVSNPCKT` / `PVSNPGEL` live-pinned `WORD_SLICE_LIT`, `0` dead slices, `0` undischarged `hstep`), dual-verified on opposite AMD L3 CCXs (`siv3_check_gcc_o2.exe == siv3.exe` with fresh 128-bit CSPRNG `--nonce`).
6. **Razborov–Rudich 3-Barrier Guard (`BGS75`, `RR97`, `AW09`):**
   - All `$B _ 2$`/`$U _ 2$` gate-elimination properties (`kind_id = 1, 2, 3`) remain capped at `allowed_rung_max = 3` (`superpoly_pvsnp_eligible = False`).
   - `kind_id = 4` `MCSP`/`RR97` probes explicitly measure empirical largeness on `1,024` random truth tables and `1,024` BLAKE3-ARX PRG truth tables; any property passing largeness (`>= 128 / 1024`) is flagged `RR_NATURAL = True` and capped at Rung 3, while sparse non-large probes are logged strictly as empirical Rung-4 screening candidates requiring full formal proof.
7. **Zero-Float & Hygiene Contract:**
   - Strictly ZERO floats (`float`/`double`), ZERO `/` float division, ZERO `pow` with dynamic/negative exponents, ZERO `time.perf_counter()`, ZERO float-string metrics in JSON across ALL `hunts_r2/hunt_a_pvsnp/` files and `E:\math-big-bang-v2\hunts_r2\cert\hunt_a\summary.json`.
   - `PYTHONDONTWRITEBYTECODE=1`, `0` `__pycache__` directories, every repo file `< 1,000,000 B`, and `0` violations across `verify_v3.scan_python_file`, `scan_c_or_hip_file`, `scan_json_file`, `scan_markdown_file`, and `inspect_hsaco_file`.
   - Zero edits to any sealed Phase 1–3 file or Round-1 `hunts/` file.
8. **Target Metrics & Pre-Flight Acceptance Criteria:**
   - `r2_hunt_a_pvsnp.hsaco`: `0` FP instructions, `0` scratch/spill violations, `<= 96` VGPRs, `<= 32,768 B` LDS.
   - Smoke test (`< 5 s`): `100%` bit-exact `GPU == CPU` match on `R2BatchStats`, sorted `R2CandidateRecord`s, and arena digest; live throughput benchmark `>= 333,333,334` evals/s (`>= 2e10` evals/min); `cert_hunt_a.py --once` end-to-end verification + dual-CCX Module-A `.slab` certification (`C99 == Rust`).
9. **Stop & Escalation Conditions:**
   - Stop immediately on any HIP/runtime error, kernel `error_code != 0`, `GPU != CPU` replay mismatch, `.r2q` BLAKE3 mismatch, AMDGCN ISA/VGPR/scratch violation, or opposite-CCX `C99 != Rust` disagreement. Report honestly without masking or relaxing gates.

---

## 2. Paper Inputs

- **STRASSEN-1969:** V. Strassen (1969), *Gaussian elimination is not optimal*, Numer. Math. 13, 354–356.
- **LADERMAN-1976:** J. D. Laderman (1976), *A noncommutative algorithm for multiplying `$3 \times 3$` matrices using 23 multiplications*, Bull. AMS 82(1), 126–128.
- **ZWICK-1991:** U. Zwick (1991), *A `$4n$` lower bound on the combinational complexity of certain symmetric Boolean functions over the basis of unate dyadic Boolean functions*, SIAM J. Comput. 20(3), 499–505.
- **RR-1997:** A. A. Razborov, S. Rudich (1997), *Natural proofs*, J. Comput. System Sci. 55(1), 24–35.
- **DK-2011:** E. Demenkov, A. S. Kulikov (2011), *An elementary proof of a `$3n - o(n)$` lower bound on the circuit complexity of affine dispersers*, MFCS 2011, 256–265.
- **FGHK-2016:** M. G. Find, A. Golovnev, E. A. Hirsch, A. S. Kulikov (2016), *A better-than-`$3n$` lower bound for the circuit complexity of an explicit function*, FOCS 2016, 89–98.
- **LY-2022:** J. Li, T. Yang (2022), *`$3.1n - o(n)$` circuit lower bounds for explicit functions*, STOC 2022, 1180–1193.
- **KM-2023:** M. Kauers, J. Moosbauer (2023), *Flip graphs for matrix multiplication*, ISSAC 2023, 381–388.
