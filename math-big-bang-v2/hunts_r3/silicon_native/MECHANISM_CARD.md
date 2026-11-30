# Mechanism Card — Round-4 Slot-2 Pure-Silicon Native Discovery Engine (`hunts_r3/silicon_native/`)

> [!IMPORTANT]
> **Explicit Scope & Scientific Honesty Disclaimer (`AGENTS.md`):**
> Every discovery emitted by Round-4 Slot 2 (`hunt_id = 3`, `silicon_native`) is judged strictly by **objective, mathematically universal binary criteria** — with **ZERO floating-point arithmetic, ZERO classical axioms, ZERO bloat rewards, live parallel `CaDiCaL` sharp-order screening, and post-drain global-champion dual-CCX certification**:
> - **Sub-Track 1A (`SURVIVING_CONJECTURE` -> Universal Equational Theorem):** Only when our pure-integer Knuth–Bendix / bidirectional equational prover derives a complete constructive proof AND compiles it into a closed, zero-axiom Module-A `.slab` theorem ($\forall A : \mathrm{Sort}(F, 0), \forall \mathrm{op} : A \to A \to A, (\forall x y z, L _ 1) \to (\forall x y z, L _ 2)$) dual-verified `siv3_check_gcc_o2.exe == siv3.exe` on opposite AMD L3 CCXs is an equational implication called a theorem. All proved laws are counted transparently in `totals`; ONLY non-trivial, non-singleton premises (`0` singleton-forcing premises, verified against order-2 & all 19,683 order-3 magmas + witness table) with **`proof_steps >= 6`** qualify for `eq_1a_proved_top` and Top-16 `.slab` graduation.
> - **Sub-Track 1B (`SHARP_MODEL_SEPARATION`):** GPU screening checks ALL `16` order-2 magmas, a dense `128`-magma order-3 bank (`order3_bank[128]`), a curated `128`-magma order-4 bank (`order4_bank[128]`), AND dedicated GPU `n = 3` (`6` lanes) + `n = 4` (`10` lanes, half bank-seeded) hill-climbing attack lanes before emitting Class 1B (`n _ {\mathrm{sep}} \in \{4, 5, 6, 7, 8\}`), prioritizing genuine `n >= 5` candidates. CPU certification runs an **EXHAUSTIVE check over ALL `16` order-2 magmas AND ALL `19,683` order-3 magmas** (via all `3,330` $S _ 3$ isomorphism classes) PLUS a **bounded 6-worker parallel `CaDiCaL 2.1.2` pool** (`ThreadPoolExecutor`, sound $S _ n$ symmetry breaking + verified concrete SAT model promotion for sharp `k >= 5`) probing `4 <= k < n_sep` **LIVE during drain** (highest `n_sep` first) and draining remaining top candidates in parallel at finalization. **Hard invariant:** ONLY pairs with `sharp_at_reported == True` (`true_min_sep_order == n_sep >= 4`, UNSAT at every smaller order) enter `eq_1b_separations_top` (strictly ranked by `(-true_min_sep_order, -n_sep, ...)` so ANY verified sharp `n >= 5` strictly outranks `n = 4`) and Top-8 `MAGSEPR3` `.slab` graduation.
> - **Sub-Track 2 (`BOOL6_PARETO` + Open `BOOL7_PARETO` Multiplicative Complexity Frontier):**
>   - `bool6` (`n = 6`, 64-bit, `s <= 14` gates) proves exact finite upper bounds on `(s_live, mc_live, AC_max)` per `(bal, deg, nl)` cell (`BOOL6PR3`).
>   - `bool7` (`n = 7`, 128-bit `(tt_lo, tt_hi)`, `s <= 16` gates) hunts the open 7-variable Boolean Multiplicative Complexity frontier (`mc <= 6, 7`, high nonlinearity `NL >= 52..56`, high algebraic degree `deg = 5, 6, 7`, balanced & unbalanced) with exact 7-stage Möbius ANF, 128-point signed integer FWHT, and Wiener–Khinchin AC, minimizing `(mc_live, s_live, AC_max)` per cell (`BOOL7PR3`).
>   - **EVERY** global Pareto cell (`bool6` AND `bool7`) graduates into a dual-CCX `.slab` on final shutdown. Finite fixed-width circuit data say nothing about $P \neq NP$.
> - **Sub-Track 3 (`BV_FIXED_TARGET_MIN` — Hard Cryptographic & ISA Bit-Slice Synthesis):** Direct minimum-gate straight-line circuit synthesis (`s = 2..12` ops over `{+, -, *, ^, &, |, ~, <<, >>, clmul_lo}`, inputs `{x, y, 0, 1}`) against **6 hard cryptographic/ISA targets + 2 fast regression guards** (`W \in \{8, 16, 32, 64\}`, `in_width \in \{4, 8, 64\}`): `0: aes_xtime8`, `1: popcount8` (`W=32`), `2: gf16_mul` (`GF(2^4)` mod `0x13`), `3: sat_add_u8` (`W=16`), `4: branchless_avg_floor_u64` (guard), `5: ctz4`, `6: morton_interleave_4` (guard), `7: sbox4_present_bit0`. Every global champion is proved exact over `100%` of inputs by bit-blasted `CaDiCaL` UNSAT + LRAT and compiled into an end-to-end zero-trust `SilVM-0` `BVLRATR3` Module-A `.slab` (`C99 == Rust`).
> GPU execution is strictly pure-integer search and screening and never certifies a theorem. No route to proving or disproving RH, $P \neq NP$, or any asymptotic open conjecture is claimed.

---

## 1. Mechanism Card v1 Fields (Pre-Compute Registration)

1. **Mechanism ID & Owner:**
   - `HUNT-R4-SLOT2-SILICON-NATIVE-20261124` (`r4-silicon-native`).
   - Exclusive source directory: `c:\Users\devin\Desktop\math\math-big-bang-v2\hunts_r3\silicon_native\` (every file `< 1,000,000 B`).
   - Heavy binary/const/queue/cert directory: `E:\math-big-bang-v2\hunts_r3\` (`const/r3_silicon_native_const.bin`, `hsaco/r3_silicon_native.hsaco`, `queue/silicon_native/*.r2q`, `cert/silicon_native/`).
   - Shared frozen ABI contract: `hunts_r2/native/r2_abi.h` (`R2_ABI_V1`, `R2_ABI_MAGIC = 0x3156494241325200ULL`, `hunt_id = 3`, Slot 2) driven by frozen `E:\math-big-bang-v2\hunts_r2\bin\r2_harvester.exe` (`arena_mb = 1536` per stream compatible).

2. **Target Mathematical Objects (Non-Divergent Pure-Silicon Objective Frontiers):**
   Workgroups split cleanly by `wgid mod 20` (pure shift-subtract, zero warp divergence):
   - **`kind_id = 1` (`wgid mod 20 in 0..6`, 35% of WGs) — Adversarial Equational Theory & Sharp `n >= 5..8` Separating Model Engine:**
     * Curated `etp_law_pool[64]` (2–3 variables, 2–5 ops, verified non-degenerate finite models) plus mutated `k_tot in 2..5` magma equations.
     * Persistent `96`-model Adversarial Magma Archive (`n \in \{4, 5, 6, 7, 8\}`) plus `32`-equation pool.
     * Wave32 parallel `sep_exists_order2_wave` (all `16` order-2 magmas), `sep_exists_order3_fast` (`order3_bank[128]`), `sep_exists_order4_fast` (`order4_bank[128]`), AND Phase-2 parallel attack lanes (`6` `n=3`, `10` `n=4` half bank-seeded, `6` `n=5`, `4` `n=6`, `3` `n=7`, `3` `n=8`) aggressively kill trivial `n=2, 3, 4` countermodels on-device and prioritize emitting true `n >= 5` candidates.
   - **`kind_id = 2` (`wgid mod 20 in 7..13`, 35% of WGs) — Boolean-Hypercube Exact Circuit & Open 7-Var MC Pareto Frontiers:**
     * `wgid mod 20 in {7, 8}` (`bool6`, `n = 6`, 64-bit, `s <= 14` gates): calibration + exact minimum-gate Pareto frontier.
     * `wgid mod 20 in {9..13}` (`bool7`, `n = 7`, 128-bit `(tt_lo, tt_hi)`, `s <= 16` gates, 25% of GPU): 2-pass 64-bit half-cube LDS evaluator (`wires[8][32][15]`, `31,168 B` LDS `<= 32,768 B`), 7-stage register Möbius ANF, Wave32 128-point exact integer FWHT & Wiener–Khinchin AC (`w32_fwht_ac128`), targeting low-MC (`mc <= 6, 7`), high-NL (`NL >= 52..56`), high-degree (`deg = 5, 6, 7`) balanced & unbalanced 7-var Boolean functions.
   - **`kind_id = 3` (`wgid mod 20 in 14..19`, 30% of WGs) — Hard Cryptographic / ISA Bit-Vector Circuit Minimization (`8` Targets):**
     * Warp `warp_gid & 7` directly evolves minimal-gate straight-line circuits (`s = 2..12` ops) against fixed target `tgt_id \in \{0..7\}`:
       `0: aes_xtime8` (`W=8, in=8`), `1: popcount8` (`W=32, in=8`), `2: gf16_mul` (`W=8, in=4`), `3: sat_add_u8` (`W=16, in=8`), `4: branchless_avg_floor_u64` (`W=64, in=64`, guard), `5: ctz4` (`W=8, in=4`), `6: morton_interleave_4` (`W=8, in=8`, guard), `7: sbox4_present_bit0` (`W=8, in=4`).
     * `bv_vecs[0..15]` covers ALL `16` low-nibble values `0..15` (`vx & 0xF`) for exhaustive `in_width = 4` screening alongside `u8`/`u64` edge cases across `64` vectors.

3. **Named Finite Objects & Persistent Memory Architecture:**
   - **Compiled Kernel:** `E:\math-big-bang-v2\hunts_r3\hsaco\r3_silicon_native.hsaco` (`gfx1100`, Wave32, `0` AMDGCN FP, `0` `v_div`, `0` scratch/spills, `r2_init_state` `VGPR = 57`, `r2_step_batch` `VGPR = 96 <= 96`, `LDS = 31,168 B <= 32,768 B`, `verify_v3.inspect_hsaco_file == []`).
   - **Constant Buffer:** `E:\math-big-bang-v2\hunts_r3\const\r3_silicon_native_const.bin` (`CONST_VERSION = 3`, `8,192 B` exact, 64-byte aligned: `21` binary tree shapes, `6`-var ANF masks, `64` deterministic 64-bit test vectors, `27` variable-substitution maps, `order3_bank[128]`, `order4_bank[128]`, `etp_law_pool[64]`, and exact target outputs/metadata `bv_target_out[8][64]` + `bv_target_meta[8][4]`).
   - **Persistent Arena (`state_arena`):** `4,096 B` per Wave32 warp (`64 MiB` active state per stream at `2048 x 256`, well inside `arena_mb = 1536` per stream).

4. **Bit-Exact Replay & Self-Contained Binary Payload Contract:**
   - Zero cross-warp mutable state inside `state_arena` -> **100% bit-exact deterministic** `r2_init_state` + `r2_step_batch` mirrored in pure-integer Python CPU (`replay_r3_native.py`) across Track 1 (`order3_bank` + `order4_bank` + `etp_law_pool`), Track 2 (`bool6` + `bool7`), and Track 3 (`in_width in {4, 8, 64}`, `W in {8, 16, 32, 64}`).

5. **Async CPU Certification & Post-Drain Global-Champion Module-A `.slab` Pipeline (`cert_r3_native.py`):**
   - Preserves all P1 #2 (7/7 cryptographic run/HSACO/digest binding) and P2 #3 (`acked_batches.json`, `--keep-processed`, `40 x 25 ms` Win32 retry, cross-`run_id` rejection) invariants.
   - Eliminates `eq_1b_pending_cadical` backlog via a bounded 6-worker `ThreadPoolExecutor` (`EQ1B_CADICAL_WORKERS = 6`, `MAX_EQ1B_INFLIGHT_FUTURES = 18`) launching `CaDiCaL 2.1.2` LIVE during drain (highest `n_sep` first) and draining remaining candidates in parallel (`MAX_EQ1B_FINAL_CADICAL_PROBES = 512`, `45 s` budget) during `certify_final_champions()`.
   - Defers ALL `.slab` compilation into `certify_final_champions()` on clean shutdown / `--once` covering 100% of global winners across all 5 frontiers:
     * Top `16` deepest non-trivial, non-singleton `eq_1a` universal magma theorems (`proof_steps >= 6`),
     * Top `8` genuinely verified-sharp `eq_1b` separating models (`sharp_at_reported == True`, strictly sorted by `(-true_min_sep_order, -n_sep, ...)` so `n >= 5` strictly outranks `n = 4`),
     * **EVERY** global Pareto-optimal `bool6` champion cell (`BOOL6PR3`),
     * **EVERY** global Pareto-optimal `bool7` 128-bit MC champion cell (`BOOL7PR3`),
     * **EVERY** solved global minimum-gate `bv` champion across all `8` targets (`BVLRATR3`, zero-trust `SilVM-0` Tseitin CNF + LRAT RUP verifier).
   - Every `.slab` is dual-verified `siv3_check_gcc_o2.exe == siv3.exe` on opposite AMD L3 CCXs with fresh 128-bit CSPRNG `--nonce`, negative canary check, 1-bit Zone-A tamper rejection, and `siv3_pp.exe` audit.

6. **Mathematical References (Objective Verification Benchmarks Only):**
   - Equational magma implication graph & universal algebra: Tao et al., *Equational Theories Project* (2024–2026); Knuth–Bendix completion (1970).
   - 6- & 7-variable Boolean nonlinearity and Multiplicative Complexity: Rothaus (1976); Boyar–Peralta–Turan; Çalık–Turan–Peralta (MC of 7-var Boolean functions).
   - Cryptographic bit-slice & ISA circuit synthesis: Bogdanov et al. (PRESENT 4-bit S-box); NIST FIPS-197 (AES `xtime`); Warren (*Hacker's Delight*); Biere (*CaDiCaL 2.1.2* LRAT UNSAT certificates).

7. **Zero-Float & Hygiene Contract:**
   - Strictly ZERO floats (`verify_v3` Tier-1 = `0`), ZERO `/` true division, ZERO float-string JSON metrics across ALL `hunts_r3/silicon_native/` files and `summary.json`.
   - `PYTHONDONTWRITEBYTECODE=1`, `python -B`, `0` `__pycache__`, every repo file `< 1,000,000 B`, `0` `verify_v3` Tier-1 / HSACO violations, zero edits outside `hunts_r3/silicon_native/`.

8. **Pre-Flight Acceptance Criteria (Offline Compile + CPU Verification):**
   - `r3_silicon_native.hsaco`: `0` `verify_v3.inspect_hsaco_file` viols (`VGPR <= 96`, `LDS <= 32,768 B`, `0` scratch/FP/`v_div`, `Wave32`).
   - `replay_r3_native.py --cpu-replay-test`: deterministic CPU-only multi-batch replay & independent record verifier PASS (`0` record failures).
   - `cert_r3_native.py --self-test`: `12/12` regression PASS (P1 #2, P2 #3, `n=3` leak rejection, `eq_1a` trivial/singleton/`< 6`-step filtering + `>= 6`-step universal `.slab`, post-drain replacement on `bool6` & `aes_xtime8`, live 6-worker parallel `CaDiCaL` pool + sharp `n=5 > n=4` ranking, `bool7` 128-bit MC ratchet + `BOOL7PR3` `.slab`, and all 6 new hard crypto/ISA `bv` targets `BVLRATR3` dual-CCX `.slab`s).

9. **Stop & Escalation Conditions:**
   - Stop immediately on any HIP/runtime error, kernel `error_code != 0`, `GPU != CPU` replay mismatch, `.r2q` BLAKE3 mismatch, AMDGCN ISA/VGPR/scratch violation, SAT verification contradiction, or opposite-CCX `C99 != Rust` disagreement. Never relax gates or mask errors; never alter TDR, driver, power, or display settings.
