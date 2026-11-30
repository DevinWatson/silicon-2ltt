# Mechanism Card — Round-5 Slot-2 ETP Sharp Magma (`n = 8..16`), Open `bool7` MC & Hard BV Engine (`hunts_r5/etp_native/`)

> [!IMPORTANT]
> **Explicit Scope, 2026 ETP Novelty Framing & Scientific Honesty Disclaimer (`AGENTS.md`):**
> Every discovery emitted by Round-5 Slot 2 (`hunt_id = 3`, `etp_native`) is judged strictly by **objective, mathematically universal binary criteria** — with **ZERO floating-point arithmetic, ZERO classical axioms, ZERO bloat rewards, live parallel `CaDiCaL 2.1.2` sharp-order verification, and post-drain global-champion dual-CCX (`C99 == Rust`) Module-A `.slab` certification**:
> - **2026 Equational Theories Project (ETP) Novelty Framing:** Terence Tao et al.'s Equational Theories Project (2024–2025) completed the full implication graph of all `4,694` single-operation magma equations with at most `4` operations (`ops <= 4`). Accordingly, our `256`-law corpus (`222` laws with `ops <= 4` and `34` laws with `ops >= 5`: `9` exact `5`-op laws + `25` `6`-op laws) and our `29`-shape generator (covering all `23` binary trees with `ops <= 4` plus `6` depth-3 `5`-op trees) explicitly track `ops_l1`, `ops_l2`, and `beyond_etp_4op = (max(ops_l1, ops_l2) >= 5)` on every candidate:
>   * Pairs with **at least one `>= 5`-operation law** (`beyond_etp_4op = True`) lie strictly **beyond Tao's completed `<= 4`-op ETP corpus** and are tagged `BEYOND_TAO_ETP_4OP_CORPUS`.
>   * Pairs with **both laws `<= 4` ops** (`beyond_etp_4op = False`) are framed candidly as **exact minimal finite separating model order (`n >= 8..16`) discoveries** (`EXACT_MINIMAL_FINITE_MODEL_ORDER_WITHIN_4OP_CORPUS`) or **universal Module-A proof certificates** (`UNIVERSAL_MOD_A_WITHIN_4OP_CORPUS`) — NEVER as "unsolved ETP implications".
> - **Sharpness Honesty Invariant (`PROVED_SHARP_AT_n` vs `UPPER_BOUND_AT_n`):**
>   * Class 1B (`SHARP_MODEL_SEPARATION`, `n <= 16`) runs exhaustive CPU screening on ALL `16` order-2 magmas AND ALL `19,683` order-3 magmas (via all `3,330` $S _ 3$ isomorphism classes), plus a live 6-worker parallel `CaDiCaL 2.1.2` SAT pool (`k = 4..n-1`) with 100% sound failing-triple $S _ {k - nv _ 2}$ orbit-prefix symmetry breaking.
>   * A separation is labeled **`PROVED_SHARP_AT_n`** (`sharp_at_reported = True`, `true_min_sep_order = n`) **IF AND ONLY IF** every order `2 <= k < n` is proved `UNSAT_NO_COUNTERMODEL` (including concrete verified SAT model promotion when `CaDiCaL` proves `2..k-1` UNSAT and extracts a verified order-`k` witness for `k >= 5`).
>   * If ANY order `4 <= k < n` hits conflict/time/CNF budget (`UNKNOWN`), the separation is honestly labeled **`UPPER_BOUND_AT_n`** (`sharp_at_reported = False`, `true_min_sep_order = 0`, exact `proved_no_sep_le` recorded) and ranked strictly below ALL `PROVED_SHARP_AT_n` discoveries in `eq_1b_separations_top`.
> - **Track 1A (`SURVIVING_CONJECTURE` -> Universal Infinite-Magma Module-A Theorem):** Only complete constructive equational proofs over non-trivial, non-singleton premises (`0` singleton-forcing premises) with **`proof_steps >= 8`** graduate into `eq_1a_proved_top` and up to `12` zero-SilVM, zero-axiom dependent-type Module-A `.slab` theorems ($\forall A : \mathrm{Sort}(F, 0), \forall \mathrm{op} : A \to A \to A, (\forall x y z, L _ 1) \to (\forall x y z, L _ 2)$).
> - **Track 2 (`bool7` Open Multiplicative Complexity Frontier, `s <= 18`):** Exact 128-bit (`n = 7`) Boolean circuits seeded from `16` verified Campaign 4B dual-CCX winners, hunting balanced `deg = 5/6, NL = 56` at `mc <= 6` and `deg = 4/5, NL = 56` at `mc = 4` / fewer total gates; 100% of global Pareto cells graduate to dual-CCX `BOOL7PR3` `.slab`s. Finite fixed-width Boolean circuit bounds say nothing about $P \neq NP$.
> - **Track 3 (`bv14` — `popcount8` Closure + 3 Ultra-Hard Cryptographic Bit-Slice Targets, `s <= 14`):** Direct minimum-gate straight-line synthesis over 14-bit ops (`{+, -, *, ^, &, |, ~, <<, >>, clmul_lo}`, shifts `1..32`, 7 SWAR input wires `{x, 0, 1, 0x55, 0x33, 0x0F, 0x01010101}`) for `0: popcount8 (W=32, in=8)`, `1: bitrev8 (W=8, in=8)`, `2: sbox4_present_bit1 (W=8, in=4)`, and `3: aes_xtime8 (W=8, in=8)`. Every solved target is proved over 100% of inputs by `CaDiCaL 2.1.2` LRAT UNSAT and compiled into an end-to-end zero-trust `SilVM-0` `BVLRATR5` Module-A `.slab`.
> GPU execution is strictly pure-integer search and screening and never certifies a theorem. No route to proving or disproving RH, $P \neq NP$, or any asymptotic conjecture is claimed.

---

## 1. Mechanism Card v1 Fields (Pre-Compute Registration)

1. **Mechanism ID & Owner:**
   - `HUNT-R5-SLOT2-ETP-NATIVE-20261124` (`r5-etp-native`).
   - Exclusive source directory: `c:\Users\devin\Desktop\math\math-big-bang-v2\hunts_r5\etp_native\` (every file `< 1,000,000 B`).
   - Heavy binary/const/queue/cert directory: `E:\math-big-bang-v2\hunts_r5\` (`const/r5_etp_native_const.bin`, `const/r5_etp_native_const_manifest.json`, `hsaco/r5_etp_native.hsaco`, `hsaco/r5_etp_native_hsaco_audit.json`, `runs/<run_id>/{queue,cert}/etp_native/`).
   - Shared frozen ABI contract: `hunts_r2/native/r2_abi.h` (`R2_ABI_V1`, `R2_ABI_MAGIC = 0x3156494241325200ULL`, `hunt_id = 3`, Slot 2) driven by frozen `E:\math-big-bang-v2\hunts_r2\bin\r2_harvester.exe` (WDDM-balanced defaults: `grid_blocks = 512`, `block_threads = 256`, `initial_inner_iters = 3`, `min_iters = 1`, `max_iters = 4`, `arena_mb = 1536`).

2. **Target Mathematical Objects (Non-Divergent Pure-Silicon Objective Frontiers):**
   Workgroups partition cleanly by `wgid mod 20` (shift-subtract, zero intra-warp divergence):
   - **`kind_id = 1` (`wgid mod 20 in 0..11`, 60% of GPU) — ETP Sharp `n = 8..16` Magma Hunter + Deep Universal Theorem Engine:**
     * Curated `etp_law_pool[256]` (`222` laws `ops <= 4`, `34` laws `ops >= 5`: `9` `5`-op + `25` `6`-op) covering classic ETP quasigroup, loop, Moufang, Bol, Steiner, Tarski, Ward, medial/entropic, central-groupoid, self-distributive, affine-groupoid, and hard ETP identities, plus fresh `29`-shape mutated pairs up to `5` ops per side.
     * Deep on-device screening across ALL `16` order-2 magmas plus `order3_bank[128]`, `order4_bank[128]`, `order5_bank[64]`, `order6_bank[64]`, and `order7_bank[64]` immediately rejects pairs splitting at `n <= 7` and focuses compute on `n = 8..16`.
     * Wave32 parallel `n = 8..16` witness search: `20` algebraic/structured lanes (affine mod-`n` for `n = 8..16`, `GF(8)`, `GF(9)`, `GF(16)`, Frobenius, dihedral $D _ m$ isotopes, quadratic mod-`n`, central-groupoid / 2-block magmas) AND `12` general stochastic tabu/SA Cayley-table lanes (`n = 8..12`), backed by a persistent `24`-model `n = 8..16` archive (`16 x 4`-bit nibble rows = `128 B` = `16` `uint64_t` words packed directly into `R2CandidateRecord.payload_u64[4..19]`). To eliminate WDDM tail stragglers (`16^3 = 4,096`-triple sweeps), a uniform-SGPR `has_3var_s` guard caps 3-variable law pairs to `n <= 10` across Phase 1 archive, Phase 2 affine, Phase 2 non-affine (`n_tries = 1`), and Phase 2 tabu/SA (`n_atk <= 10`), while preserving full `n = 8..16` coverage for all 2-variable laws (`n^2 <= 256`).
     * **Starvation-Proof 5-Bucket Emission Throttle (`MAX_EMIT_PER_BATCH = 14`):** Enforced lock-free via a 32-bit atomic quota word at `arena[0].u.raw[439]` (byte offset `4088`, 17-bit nonzero `batch_seq` tag + five 3-bit dedicated bucket counters: `2` `eq_1b` routine `n = 8 <= 4`-op + `2` `eq_1a` + `5` `eq_1b` elite `n >= 9 / beyond_4op` + `3` `bool7` + `2` `bv14` = `14` max/batch), preventing faster `bool7` warps from starving ETP warps while keeping `cert_r5_etp.py` live-drained (`pending = 0`).
     * **Offline Verified Sharp `n = 9` Discovery:** `(x * (x * (x * (y * x)))) = y  =/=>  (x * y) = (y * x)` (`l1 = 0x404000017243fc40`, `l2 = 0x64c0003164c00034`, `ops_l1 = 4, ops_l2 = 2`, `EXACT_MINIMAL_FINITE_MODEL_ORDER_WITHIN_4OP_CORPUS`), proved `UNSAT` on ALL orders `n = 2..8` (`n = 2, 3` exhaustive + `n = 4..8` `CaDiCaL 2.1.2`) and witnessed at `n = 9` by the mod-9 affine quasigroup `x * y = 8x + 2y (mod 9)` (`PROVED_SHARP_AT_9`, dual-CCX `EQSEPR5` `.slab` verified in `28,285` VM steps).
   - **`kind_id = 2` (`wgid mod 20 in 12..16`, 25% of GPU) — Open `bool7` Multiplicative Complexity Frontier (`s <= 18`):**
     * Seeded from `16` verified Campaign 4B dual-CCX `bool7` Pareto winners (including `bal1_deg4_nl56_mc5_s9`, `bal0_deg6_nl56_mc6_s10`, `bal0_deg7_nl55_mc6_s8`) plus fresh random restarts; `3` Wave32 FWHT128/AC probes per step using LDS (`wires[8][32][15]`, `31,168 B <= 32,768 B`), hunting balanced `deg = 5/6, NL = 56` at `mc <= 6` and `deg = 4/5, NL = 56` at `mc = 4`.
   - **`kind_id = 3` (`wgid mod 20 in 17..19`, 15% of GPU) — 4 Hard Cryptographic / ISA BV Targets (`s <= 14`, 14-Bit ISA):**
     * `0: popcount8 (W=32, in=8)`, `1: bitrev8 (W=8, in=8)`, `2: sbox4_present_bit1 (W=8, in=4)`, `3: aes_xtime8 (W=8, in=8)` with 7 SWAR input wires `{x, 0, 1, 0x55, 0x33, 0x0F, 0x01010101}` and 5-bit shifts `1..32`.

3. **Named Finite Objects & Persistent Memory Architecture:**
   - **Compiled Kernel:** `E:\math-big-bang-v2\hunts_r5\hsaco\r5_etp_native.hsaco` (`134,040 B`, BLAKE3 `18ec90fb32a17397f412a97d1831e639b0965095222f94e19c427ad690458148`, source `r5_etp_native.hip` `138,850 B` BLAKE3 `915fcb18f71a2b51648c79bd64e5337c0a2bd68f4ab6f12df0862775e06bac9d`).
     * `gfx1100`, Wave32, `0` AMDGCN FP, `0` `v_div`, `0` scratch/spills, `uses_dynamic_stack = False`, `verify_v3.inspect_hsaco_file == []`.
     * `r2_init_state`: `VGPR = 68`, `SGPR = 42`, `LDS = 31,168 B`, `priv = 0`.
     * `r2_step_batch`: `VGPR = 94 <= 96`, `SGPR = 107`, `LDS = 31,168 B <= 32,768 B`, `priv = 0`.
   - **Constant Buffer:** `E:\math-big-bang-v2\hunts_r5\const\r5_etp_native_const.bin` (`CONST_VERSION = 5`, `16,384 B` exact, BLAKE3 `d616d38af696c332c57e54b5dba9ff3e02a0566671980fc62c22b5dbbff3ef2d`, manifest `r5_etp_native_const_manifest.json`).
   - **Persistent Arena (`state_arena`):** `4,096 B` per Wave32 warp (`16 MiB` active state per stream at `512 x 256`, well within `arena_mb = 1536` per stream).

4. **Bit-Exact Replay & Self-Contained Binary Payload Contract:**
   - Zero cross-warp search-state races inside `state_arena` (the single shared 32-bit atomic batch-quota word at `arena[0]` offset `4088` gates emission quotas only and never mutates any warp's RNG or search state) -> **100% bit-exact deterministic** `r2_init_state` + `r2_step_batch` mirrored in pure-integer Python CPU (`replay_r5_etp.py`), independently re-evaluating every emitted `n <= 16` magma table, `bool7` 128-bit truth table/ANF/FWHT/AC, and `bv14` 64-vector digest.

5. **Async CPU Certification & Post-Drain Global-Champion Module-A `.slab` Pipeline (`cert_r5_etp.py` + `prover_r5_etp.py`):**
   - Full `run_r5_hunt.py` CLI contract (`--const-file`/`--const-bin`, `--queue-dir`, `--cert-dir`, `--summary-out`, `--run-id`, `--hsaco`, `--keep-processed`, `--stop-file`, `--poll-ms`, `--finalize-timeout-sec`, `--no-slabs`, `--once`, `--self-test`).
   - Enforces P1 #2 (7/7 cryptographic run/HSACO/digest binding; fail-closed on mixed/zero `hsaco_blake3`) and P2 #3 (`acked_batches.json`, `--keep-processed` idempotence, cross-`run_id` rejection, `40 x 25 ms` Win32 retry).
   - Live 6-worker parallel `CaDiCaL 2.1.2` pool (`EQ1B_CADICAL_WORKERS = 6`, `MAX_EQ1B_INFLIGHT_FUTURES = 18`), fast `prove_eq_implication` search budget (`max_steps = 7`, `max_len = 11`, `max_nodes = 650`), plus bounded post-drain deep polish on top `UPPER_BOUND_AT_n` (`n = 8..11`) candidates so `eq_1b_pending_cadical_count == 0` at shutdown.
   - Post-drain dual-CCX (`siv3_check_gcc_o2.exe == siv3.exe` on opposite AMD L3 CCXs, 128-bit CSPRNG `--nonce`, negative canary, 1-bit Zone-A tamper rejection, `siv3_pp.exe` audit) `.slab` graduation:
     * Up to `12` deepest non-trivial, non-singleton `eq_1a` universal theorems (`proof_steps >= 8`, `0` SilVM, `0` axioms),
     * Up to `12` top `eq_1b` `EQSEPR5` (`4 <= n <= 16`, 4-bit RPN stack + zero-trust `ny/nz` token scan) `.slab`s (`PROVED_SHARP_AT_n` strictly ahead of `UPPER_BOUND_AT_n`),
     * **100%** of global Pareto `bool7` cells (`BOOL7PR3`, `s <= 18`),
     * **100%** of solved Round-5 `bv` targets (`BVLRATR5`, zero-trust `SilVM-0` Tseitin CNF + LRAT RUP verifier).

6. **Mathematical References (Objective Verification Benchmarks Only):**
   - Equational magma implication graph & universal algebra: Tao et al., *Equational Theories Project* (2024–2025, completed all `<= 4`-op implications); Knuth–Bendix completion (1970).
   - 7-variable Boolean nonlinearity and Multiplicative Complexity: Rothaus (1976); Boyar–Peralta–Turan; Çalık–Turan–Peralta.
   - Cryptographic bit-slice & ISA synthesis: Bogdanov et al. (PRESENT 4-bit S-box); NIST FIPS-197 (AES `xtime`); Warren (*Hacker's Delight*); Biere (*CaDiCaL 2.1.2* LRAT UNSAT certificates).

7. **Zero-Float & Hygiene Contract:**
   - Strictly ZERO floats (`verify_v3` Tier-1 = `0`), ZERO `/` true division, ZERO float-string JSON metrics across ALL `hunts_r5/etp_native/` files and emitted JSONs.
   - `PYTHONDONTWRITEBYTECODE=1`, `python -B`, `0` `__pycache__`/`.pyc`, every repo file `< 1,000,000 B`, zero edits outside `hunts_r5/etp_native/`.

8. **Pre-Flight Acceptance Criteria (Offline Compile + CPU Verification Only):**
   - `r5_etp_native.hsaco`: `0` `verify_v3.inspect_hsaco_file` viols (`VGPR = 94 <= 96`, `LDS = 31,168 B <= 32,768 B`, `0` FP/`v_div`/scratch/spills, Wave32).
   - `replay_r5_etp.py --cpu-self-test`: deterministic CPU-only multi-batch replay & independent record verifier PASS (`0` record failures).
   - `cert_r5_etp.py --self-test`: `13/13` regression PASS (CLI aliases, P1 #2 7-field crypto binding, P2 #3 idempotence, `n=3` leak rejection, `PROVED_SHARP_AT_9` + `UPPER_BOUND_AT_16` honesty & ranking with dual-CCX `EQSEPR5` `.slab`s, `eq_1a` `< 8`-step/singleton filtering + 8-step `BEYOND_TAO_ETP_4OP_CORPUS` Mod-A `.slab`, `bool7` `s=17->9` dual-CCX `BOOL7PR3` `.slab`, all 4 `BVLRATR5` dual-CCX `.slab`s, and zero-float JSON).
   - `run_r5_hunt.py --dry-run --hunts etp_native`: `preflight.ok == True`, `errors == []`.

9. **Stop & Escalation Conditions:**
   - Stop immediately on any HIP/runtime error, kernel `error_code != 0`, `GPU != CPU` replay mismatch, `.r2q` BLAKE3 mismatch, AMDGCN ISA/VGPR/scratch violation, SAT contradiction, or opposite-CCX `C99 != Rust` disagreement. Never relax gates or mask errors; never alter TDR, driver, power, or display settings.
