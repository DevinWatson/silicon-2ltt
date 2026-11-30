# Mechanism Card — Round-4 Slot-2 Open Classical Combinatorics & Cryptographic S-Box Circuit Minimization Harvester (`hunts_r3/comb_ckt/`)

> [!IMPORTANT]
> **Explicit Scope & Scientific Honesty Disclaimer (`AGENTS.md`):**
> Every finite Ramsey witness graph `$G$` on `$n \le 49$` vertices and every finite cryptographic S-Box straight-line program (SLP) over `$\{\mathrm{XOR}, \mathrm{XNOR}, \mathrm{AND}\}$` mined in Round-4 Slot 2 holds **strictly** for the exact finite binary object evaluated (`$R(s, t) \ge n + 1$` via an explicit `$n$`-vertex graph avoiding `$K _ s$` and `$\overline{K _ t}$`, or an explicit `$m$`-gate / `$k$`-`$\mathrm{AND}$` SLP matching all `$2^n$` truth-table entries). **Finite witnesses say NOTHING beyond the exact finite lower bound or circuit-size upper bound formally proved.** GPU runs are strictly pure-integer search and screening and never certify a theorem; only standalone Module-A `.slab` certificates dual-verified on opposite AMD L3 CCXs (`siv3_check_gcc_o2.exe == siv3.exe`, `axiom_mask = 0x0000`, `caps = 0`, `0` dead slices, fresh 128-bit CSPRNG `--nonce`, plus 1-bit tamper rejection and negative-canary rejection) certify formal statements. No route to proving or disproving RH, `$P \neq NP$`, or any asymptotic open conjecture is claimed.

---

## 1. Mechanism Card v1 Fields (Pre-Compute Registration — Round-4 Upgrade)

1. **Mechanism ID & Owner:**
   - `HUNT-R4-SLOT2-COMB-CKT-20261124` (upgraded from `HUNT-R3-SLOT2-COMB-CKT-20261123`).
   - Exclusive source directory: `c:\Users\devin\Desktop\math\math-big-bang-v2\hunts_r3\comb_ckt\` (every file `< 1,000,000 B`).
   - Heavy binary/const/queue/cert directory: `E:\math-big-bang-v2\hunts_r3\` (`const/r3_comb_ckt_const.bin`, `hsaco/r3_comb_ckt.hsaco`, `hsaco/r3_comb_ckt_audit.json`, `queue/comb_ckt/*.r2q`, `cert/comb_ckt/`).
   - Shared frozen ABI contract: `hunts_r2/native/r2_abi.h` (`R2_ABI_V1`, `R2_ABI_MAGIC = 0x3156494241325200ULL`, `hunt_id = 3`, Slot 2) driven by frozen `E:\math-big-bang-v2\hunts_r2\bin\r2_harvester.exe`.

2. **Target Mathematical Objects (2 Concurrent 50%/50% Classical Witness Frontiers):**
   - **Sub-Track A (`kind_id = 1`, Even Workgroups, 50% of Slot 2) — Open Classical Small Ramsey Number Lower Bounds (Radziszowski Dynamic Survey Rev. 18, April 2026):**
     Symmetric loopless graphs on `$n \le 49$` vertices stored as `$n$` `uint64_t` bitmasks in LDS (`400 B` per Wave32 warp) with **512-byte persistent arena slots** storing both active `cur_ut[19]` and persistent `best_ut[19]` + `best_ks/kt/E`, evolved via Wave32-cooperative Simulated Annealing + Tabu + **2-edge degree-preserving vertex-shared swaps** (`delete (u,v) + add (u,w)`) + **circulant & 2-block-circulant orbit flips** (`25%` of warps, `warp_id >= 6`) minimizing exact integer violation energy `$E = w _ s \cdot \#K _ s(G) + w _ t \cdot \#K _ t(\overline{G})$` toward `$E = 0$`.
     - **Round-4 Batch-1 Baseline & Zero-Regression Fix:** Designated baseline warps (`wg_a = 0..5, warp_id = 0`) start at `seed_idx = 0` (`min_seed_E`) and emit the untouched baseline BEFORE hot SA (`n_steps = 0` on batch 1), and every subsequent emission unpacks persistent `best_ut[19]` rather than heated working `adj`, guaranteeing `best_E <= min_seed_E` on every target (`R(4,6) <= 72`, `R(3,10) <= 40`, `R(3,11) <= 47`, `R(5,5) <= 387`, `R(4,7) <= 392`, `R(4,5) <= 36`).
     - **Round-4 Period-40 Wide-Gap Schedule (~90% Open Wide-Gap Targets):**
       * `ridx = 4` (`16/40 = 40.0%`, **OPEN WORLD RECORD**): `$R(4, 7) \ge 50$` on `$n = 49$` (survey: `$49 \le R(4, 7) \le 58$`, `min_seed_E = 392`).
       * `ridx = 1` (`10/40 = 25.0%`, **OPEN WORLD RECORD**): `$R(4, 6) \ge 37$` on `$n = 36$` (survey: `$36 \le R(4, 6) \le 41$`, `min_seed_E = 72`).
       * `ridx = 3` (`5/40 = 12.5%`, **OPEN WORLD RECORD**): `$R(3, 10) \ge 41$` on `$n = 40$` (survey: `$40 \le R(3, 10) \le 42$`, `min_seed_E = 40`; unified 32-lane parallel candidate evaluation + O(1) triangle-preserving 3-retry draw & forbid/penalty when `cur_ks == 0` or `cur_ks <= 8`).
       * `ridx = 5` (`5/40 = 12.5%`, **OPEN WORLD RECORD**): `$R(3, 11) \ge 48$` on `$n = 47$` (survey: `$47 \le R(3, 11) \le 50$`, `min_seed_E = 47`; unified 32-lane parallel candidate evaluation + O(1) triangle-preserving 3-retry draw & forbid/penalty).
       * `ridx = 0` (`2/40 = 5.0%`, **Sanity Calibration Target**): `$R(4, 5) \ge 25$` on `$n = 24$` (survey: `$R(4, 5) = 25$`, seeded strictly from non-solutions with `min_seed_E = 36 >= 12`).
       * `ridx = 2` (`2/40 = 5.0%`, **OPEN WORLD RECORD**): `$R(5, 5) \ge 44$` on `$n = 43$` (survey: `$43 \le R(5, 5) \le 46$`, standing since Exoo 1989, `min_seed_E = 387`).
   - **Sub-Track B (`kind_id = 2`, Odd Workgroups, 50% of Slot 2) — Minimal Multiplicative Complexity (`AND`-count) & Total Gate Count (`AND + XOR/XNOR`) for Cryptographic S-Boxes & Hard Boolean Functions:**
     Bit-sliced pure-integer straight-line program (SLP) minimization over `$\{\mathrm{XOR}, \mathrm{XNOR}, \mathrm{AND}\}$` with **ALL 9/9 targets seeded with verified 0-error SLPs**, **ALL 9/9 emitting untouched batch-1 baselines** (`wg_b = 1..9, warp_id = 0`), and **ALL 32 lanes active across every S-Box kernel** (zero `if (lane != 0) return;` idle lanes!):
     * `cidx = 0` (**AES `$8 \times 8$` S-Box**, `256`-bit = `4 x uint64_t` per wire):
       Pinned baseline: exact `113`-gate (`32` `AND` + `81` `XOR`/`XNOR`) Boyar–Peralta normal-basis tower-field SLP (`U: 8 -> 22` in `23` `XOR`s, `D: 13 -> 6` in `16` `XOR`s, `B: 18 -> 8` in `29` `XOR`/`XNOR`s), verified `256/256` against FIPS-197.
       - `sub = 0` (`mode_tag = 10/11/12`): **True expanded-basis BP / RNBP / A1 / A2 linear minimizer** using exact 64-bit `rep[ti]` masks, 512-bit bloom-accelerated exact `d = 0 / 1 / 2` checks, instant O(1) `d = 1` extraction, and 32-lane exhaustive pair scanning over all `$(i, j)$` pairs (`4` scoring modes: `0 = BP`, `1 = RNBP`, `2 = A1`, `3 = A2`).
       - `sub = 1` (`mode_tag = 0 / 4`): **32-lane persistent multi-batch AES full-circuit local rewrite & 2-gate XOR-tree re-association** (`slot->u64[7..38]`), 4x2-input bit-sliced screening on all 32 lanes + ballot exact 256/256 verification, self-contained `mode_tag = 4` diff packing (`<= 40` `(g_idx, pk)` diffs).
     * `cidx = 1` (**4-Bit Cryptographic S-Boxes**, `16`-bit bit-sliced, `24` gate slots, lanes `0..15` single-gate + lanes `16..31` coupled 2-gate peephole & XOR re-association, persistent `best_gates` in `slot->u64[32..38]`):
       - `sub = 0`: `SKINNY-4` — verified seed **`13G / 4A`** (benchmark `4` `AND`s, hunting `<= 12` gates).
       - `sub = 1`: `PRESENT` — verified seed **`18G / 4A`** (CaDiCaL MC=4 + zero-const1 normalization, hunting `<= 14` gates).
       - `sub = 2`: `PRINCE` — verified seed **`24G / 5A`** (CaDiCaL proved MC=4 UNSAT on this table; exact MC=5 seed).
       - `sub = 3`: `GF16-INV` (`$\mathrm{GF}(2^4)$` inversion) — verified seed **`20G / 5A`** (proved exact `MC = 5` `AND`s, hunting `<= 16` gates).
     * `cidx = 2` (**6-Bit `$\mathrm{GF}(2^6)$` Inversion & Hard Symmetrics**, `64`-bit = `1 x uint64_t` per wire, ALL 32 lanes active):
       - `sub = 0`: `GF64-INV` — verified seed **`71G / 21A`**, 32-lane 4x2-input screening + 2-gate XOR re-association + exact `64/64` verification.
       - `sub = 1`: `EXACT_3_6` (`$\mathrm{Exact} _ 3^6$`) — verified seed **`15G / 4A`**, 32-lane 4x16-bit exact `64/64` steepest-descent hunting `MC = 3`.
       - `sub = 2`: `TH_3_6` (`$\mathrm{Th} _ 3^6$`) — verified seed **`19G / 5A`**, 32-lane 4x16-bit exact `64/64` steepest-descent hunting `MC = 3`.
       - `sub = 3`: `MOD3_0_6` (`$\mathrm{MOD} _ {3,0}^6$`) — verified seed **`21G / 5A`**, 32-lane 4x16-bit exact `64/64` steepest-descent hunting `MC = 3`.

3. **Named Finite Objects, Hashes & Persistent Memory Architecture (Round-4 Verified):**
   - **HIP Source:** `c:\Users\devin\Desktop\math\math-big-bang-v2\hunts_r3\comb_ckt\r3_comb_ckt.hip` — BLAKE3 `4e266dfde14fdea47b27e0a8c04b762a3a1f26a1d30b6a23a68fe51a6783fdd9` (`verify_v3.scan_c_or_hip_file == []`).
   - **Compiled Kernel:** `E:\math-big-bang-v2\hunts_r3\hsaco\r3_comb_ckt.hsaco` (`87,320 B`, BLAKE3 `61e4fcfab362181de96afd436097f74e20626be0a2ae596c04c98832592a65f6`, `gfx1100`, Wave32, `verify_v3.inspect_hsaco_file == []`):
     * `r2_init_state`: `vgpr = 23`, `sgpr = 24`, `lds = 0 B`, `private_segment = 0`, `wavefront = 32`.
     * `r2_step_batch`: `vgpr = 91 <= 96`, `sgpr = 66`, `lds = 16,192 B <= 16,384 B` (**16 waves/SIMD max occupancy!**), `private_segment = 0`, `wavefront = 32`, `total_disasm_insns = 15,679`, `0` FP, `0` `v_div`, `0` scratch/spills.
     * **Latency-Safe Bounds:** Orbit flips (`move_mode = 2`, `(step_cnt & 31) == 15`, deterministic `8192` iters/lane + `cur + 128` abort cap) and 2-edge swaps (`move_mode = 1`) are gated strictly to `t <= 7`; `R(3,10)` & `R(3,11)` run fast 32-lane triangle-preserving single flips (`move_mode = 0`); S-Box step budgets scale linearly with `inner_iters` (`ep_steps = clamp(inner_iters >> 2, 1, 16)`, `lin_in_base_xor2` pair-scan capped at `nb <= 34`).
   - **Constant Buffer:** `E:\math-big-bang-v2\hunts_r3\const\r3_comb_ckt_const.bin` (`14,272 B` exact, `CONST_VERSION = 2`, BLAKE3 `32e26b3f0a1b871807dda12609ef0f31f1127f7d483b19418fe7a023ad4594ea`; `6/6` Ramsey targets x `8` verified warm-start graphs + `9/9` verified 0-error S-Box seeds).
   - **Persistent Arena (`state_arena`):** `512 B` per Wave32 warp slot (`8 MiB` at `grid_blocks = 2048, block_threads = 256`), fitting effortlessly inside both `64 MB` and `128 MB` per-stream arenas.
   - **Queue Flood Prevention:** `MAX_EMIT_PER_BATCH = 64` priority slots (non-priority `16`), cadence-gated Ramsey improvements (`E <= 32` or `E + 8 <= last_emit_E`, `E <= min_seed_E - 1`), so `cert_r3_comb.py` drains `>= 5x` faster than real time.

4. **Bit-Exact Replay & Exact Provenance Contract:**
   - Every Wave32 warp evolves strictly from `(cfg->seed_u64, warp_global_id)` + `const_buf` + its own 512-byte persistent arena slot, with zero cross-warp mutable state -> **100% bit-exact deterministic** between RX 7900 XTX (`r3_comb_ckt.hsaco`) and CPU (`replay_r3_comb.py`).
   - **Direct Witness Packing in `payload_u64[0..23]` (`192 B`):**
     * Ramsey graphs (`n <= 49`): full upper triangle (`19 x uint64_t`) in `payload_u64[4..22]`.
     * AES linear layers (`U`, `D`, `B`, `mode_tag = 10/11/12`), all `4`-bit S-Box SLPs (`<= 24` gates), and all `6`-bit SLPs (`<= 80` gates including `GF64-INV` `71` gates): full gate list packed in `payload_u64[4..23]`.
     * AES full-circuit improvements (`cidx = 0, sub = 1, mode_tag = 4`): self-contained diff packing of up to `40` `(g_idx:8 | pk:16)` gate edits vs `seed_gates` in `payload_u64[4..23]` (`diff_cnt` in `payload_u64[1] >> 32`).

5. **Async CPU Certification, AES Linear Auto-Splice & Dual-CCX Module-A `.slab` Pipeline (`cert_r3_comb.py`):**
   - Polls `E:\math-big-bang-v2\hunts_r3\queue\comb_ckt\*.r2q` with 40-retry x `25 ms` pure-integer Win32 `os.replace` & read retries.
   - Verifies `R2_QUEUE_FILE_MAGIC`, framing, `BLAKE3-256`, exact Ramsey clique counts, and `100%` of `256/256`, `64/64`, or `16/16` S-Box inputs.
   - **Automatic Cross-Layer AES Splicing + Pure-Integer CPU RNBP Post-Pass:** `CombCktCertifier` maintains best verified `(U, D, B)` layers across all GPU records (and runs optional pure-integer CPU RNBP/BP/A1-A2 post-pass `--aes-postpass-trials N`); whenever `U < 23`, `D < 16`, or `B < 29`, it automatically combines `(best_U, best_D, best_B)` via `assemble_aes_from_linear_layers`, verifies `256/256` FIPS-197 inputs, and certifies a `< 113`-gate dual-CCX `.slab` replacing dominated slabs!
   - Compiles standalone Module-A `.slab` certificates (`RAMSEYR3` exhaustive clique verifier; `SBOXSLP3` bit-sliced SLP verifier) dual-verified `siv3_check_gcc_o2.exe == siv3.exe` on opposite AMD L3 CCXs with fresh 128-bit CSPRNG `--nonce`, negative canary check, and 1-bit Zone-A tamper check, with replace-on-improvement for all `9/9` S-Box targets.

6. **Pinned Reference Benchmarks (External Literature):**
   - **Radziszowski (2026), Dynamic Survey DS1 Rev. 18:** `$R(4, 5) = 25$`, `$36 \le R(4, 6) \le 41$`, `$43 \le R(5, 5) \le 46$`, `$40 \le R(3, 10) \le 42$`, `$49 \le R(4, 7) \le 58$`, `$47 \le R(3, 11) \le 50$`.
   - **FIPS-197 (2001), Boyar–Peralta (2010, 2012), Maximov (2019), Li–Sun–Wang (2019), Tan–Peyrin (2019):** AES `$8 \times 8$` S-Box (`113` gates / `32` `AND`s baseline; RNBP / A1–A2 linear minimization).
   - **Boyar–Peralta (2008), Stoffelen (2016), Calik–Turan (2019):** `SKINNY-4` / `PRESENT` / `PRINCE` / `GF16-INV` / `GF64-INV` / `$\mathrm{Exact} _ 3^6$` / `$\mathrm{Th} _ 3^6$` / `$\mathrm{MOD} _ {3,0}^6$`.

7. **Zero-Float & Hygiene Contract:**
   - Strictly ZERO floats, ZERO `/` float division, ZERO `scipy`/`numpy`, ZERO float-string metrics in JSON across ALL `hunts_r3/comb_ckt/` files and `summary.json`.
   - `PYTHONDONTWRITEBYTECODE=1`, `0` `__pycache__` directories, every repo file `< 1,000,000 B`, `0` `verify_v3` Tier-1 / HSACO violations, zero edits outside `hunts_r3/comb_ckt/`.

8. **Pre-Flight Acceptance Criteria (Round-4 CPU + Offline ISA Validation):**
   - `build_const_r3_comb.py`: `6/6` Ramsey + `9/9` S-Box 0-error seeds verified (`14,272 B`).
   - `r3_comb_ckt.hsaco`: `0` `verify_v3.inspect_hsaco_file` violations (`0` FP, `0` `v_div`, `0` scratch/spills, `VGPR = 91 <= 96`, `LDS = 16,192 B`, `Wave32`).
   - `replay_r3_comb.py --cpu-self-test`: PASS (`6/6` Ramsey non-regression + swap/orbit invariants + `9/9` S-Box baselines + `mode_tag = 4` diff + `U/D/B` linear splice).
   - `cert_r3_comb.py --self-test`: PASS (`12/12` checks including `6/6` Ramsey non-regression, `9/9` S-Box dual-CCX `.slab` certification, AES linear auto-splice + post-pass, `SKINNY-4` replace-on-improvement, and `RAMSEYR3` dual-CCX `.slab`).

9. **Stop & Escalation Conditions:**
   - Stop immediately on any HIP/runtime error, kernel `error_code != 0`, `GPU != CPU` replay mismatch, `.r2q` BLAKE3 mismatch, AMDGCN ISA/VGPR/scratch violation, or opposite-CCX `C99 != Rust` disagreement. Never relax gates or mask errors; never alter TDR, driver, power, or display settings.
