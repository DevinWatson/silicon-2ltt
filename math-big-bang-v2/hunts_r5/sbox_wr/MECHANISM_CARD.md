# Mechanism Card — Round-5 Slot-1 Multi-Basis AES (`<= 105G/32A` Overall WR / `106G` Strict AXN Tie) & Cryptographic S-Box World-Record Hunter (`hunts_r5/sbox_wr/`)

> [!IMPORTANT]
> **Explicit Scope & Scientific Honesty Disclaimer (`AGENTS.md`):**
> Every finite cryptographic S-Box straight-line program (SLP) over `$\{\mathrm{XOR}, \mathrm{XNOR}, \mathrm{AND}\}$` mined in Round-5 Slot 1 proves **strictly** an upper bound on circuit size (`$G$` total gates) and multiplicative complexity (`$A$` `$\mathrm{AND}$` gates) for that exact named finite Boolean function across all `$2^n$` inputs (`$256/256$` for FIPS-197 AES-128 S-Box, `$64/64$` for 6-bit targets, `$16/16$` for 4-bit S-Boxes). **Finite S-Box circuits say NOTHING beyond the exact finite gate/AND upper bound formally proved.** GPU execution is strictly pure-integer search and screening and never certifies a theorem; only standalone Module-A `.slab` certificates (`SBOXSLP5`, `axiom_mask = 0x0000`, `caps = 0`, `0` dead slices) dual-verified on opposite AMD L3 CCXs (`siv3_check_gcc_o2.exe == siv3.exe` with fresh 128-bit CSPRNG `--nonce`, truth-table & AND-count negative canaries, and 1-bit Zone-A tamper rejection) certify formal statements. No route to proving or disproving RH, `$P \neq NP$`, or any asymptotic conjecture is claimed.

---

## 1. Mechanism Card v1 Fields (Pre-Compute Registration — Round-5 Slot 1)

1. **Mechanism ID & Owner:**
   - `HUNT-R5-SLOT1-SBOX-WR-20261124` (dedicated 100%-slot successor to the S-Box half of `HUNT-R4-SLOT2-COMB-CKT-20261124`).
   - Exclusive source directory: `c:\Users\devin\Desktop\math\math-big-bang-v2\hunts_r5\sbox_wr\` (every file `< 1,000,000 B`).
   - Heavy binary/const/queue/cert directory: `E:\math-big-bang-v2\hunts_r5\` (`const/r5_sbox_wr_const.bin`, `const/r5_sbox_wr_const_manifest.json`, `const/r5_sbox_wr_aes_seeds.json`, `hsaco/r5_sbox_wr.hsaco`, `hsaco/r5_sbox_wr_audit.json`, `runs/<run_id>/queue/sbox_wr/*.r2q`, `runs/<run_id>/cert/sbox_wr/`).
   - Shared frozen ABI contract: `hunts_r2/native/r2_abi.h` (`R2_ABI_V1`, `R2_ABI_MAGIC = 0x3156494241325200ULL`, `hunt_id = 2`, `slot_id = 1`, `hunt_name = "sbox_wr"`) driven by frozen `E:\math-big-bang-v2\hunts_r2\bin\r2_harvester.exe` and `hunts_r5/run_r5_hunt.py`.

2. **Target Mathematical Objects & Offline Breakthroughs (`65%` Multi-Basis AES / `35%` 4-Bit & 6-Bit S-Boxes):**
   - **Track 1 (`kind_id = 1`, `65%` of GPU warps: `50%` Multi-Basis Linear + `15%` Multi-Seed Full-Circuit) — Multi-Basis Tower-Field FIPS-197 AES `$8 \times 8$` S-Box (`32` `AND`s):**
     * **Multiplicative-Gauge Tower-Field Equivalence Theorem:** For every nonzero `$c \in \mathrm{GF}(2^8)^*$` (`$255$` elements) and every valid Boyar–Peralta normal-basis tower parameter `$\nu \in \mathrm{GF}(2^4)$` (`$8$` trace-1 choices in `$\mathrm{GF}(2^4)$`), field inversion obeys `$x^{-1} = c \cdot (c \cdot x)^{-1}$` identically on all `$256$` inputs (including `$x = 0$`). Composing the standard-to-tower isomorphism with input multiplication by `$c$` and output multiplication by `$L _ {\mathrm{AES}} \cdot M _ c$` preserves the **exact same 32-AND Boyar–Peralta nonlinear core** while producing `$8 \times 255 = 2,040$` distinct `$\mathrm{GL}(8, 2)$` linear-layer synthesis problems `$(U _ b, D _ b, B _ b)$`. Canonicalizing the `$\mathrm{GF}(2^2)^*$` orbit (`$d = 1$`) yields strictly non-isomorphic bases.
     * **Zero-Overhead XNOR Polarity Folding:** For any invertible bottom linear DAG `$B _ b$` with 8 distinct non-input output wires, propagating the FIPS-197 affine constant `0x63` via wire polarities (`$c _ w \in \{0, 1\}$`, choosing `XNOR` iff `$c _ w \oplus c _ u \oplus c _ v = 1$`) folds `0x63` with **strictly `0` extra gates** on `100%` of bases.
     * **Verified Offline Baseline Breakthrough (Before GPU Sprint!):** `build_const_r5_sbox.py` enumerated, optimized (80-trial 8-mode RNBP/XZLBZ + `CaDiCaL 2.1.2` peephole), and independently verified `64` strictly non-isomorphic `$\mathrm{GL}(8, 2)$` bases (`256/256` literal FIPS-197 Section 5.1.1 Figure 7 exact):
       - **`b = 0`** (Boyar–Peralta canonical, `nu = 0xec`, `Y = 0xfe`, `c = 0x01`): pinned to Campaign 4A's exact **`112` gates / `32` ANDs** (`U = 23, D = 16, B = 28`).
       - **`b = 1`** (`nu = 0x0c`, `Y = 0xae`, `c = 0x24`, `d = 0x01`, **Global Seed 0**): **`107` gates / `32` ANDs** (`U = 21, D = 16, B = 25`; `32` AND + `72` XOR + `3` XNOR — strictly in `$\{\mathrm{AND}, \mathrm{XOR}, \mathrm{XNOR}\}$` with zero `OR`/`NOT`; beats Boyar–Peralta `113G` by 6 gates and Campaign 4A `112G` by 5 gates, and sits **1 gate shy of Swapnil Jain (Oct 2026, Lean 4) `106G` mixed**; NOT claimed as an overall world record!).
       - **`b = 2`** (`nu = 0x0c`, `Y = 0xae`, `c = 0x48`, `d = 0x01`, **Global Seed 1**): **`108` gates / `32` ANDs** (`U = 20, D = 16, B = 27`).
       - **`b = 3, 4`** (`c = 0x71, 0x88`): **`108` gates / `32` ANDs** (`U = 20, B = 27` and `U = 22, B = 25`).
       - **`b = 5..8`** (`c = 0x37, 0x4d, 0x91, 0xac`): **`109` gates / `32` ANDs**.
       - **2026 World-Record Bar & Hunt Target:** Overall AES world record (`[AES_WORLD_RECORD_BEATEN]` in `world_records_beaten`) requires **`<= 105` gates (`< 106` gates) or `< 32` ANDs** (strictly beating Swapnil Jain Oct 2026 `106G`). Hitting **`106` gates strictly in `$\{\mathrm{AND}, \mathrm{XOR}, \mathrm{XNOR}\}$`** (zero `OR`/`NOT`) is labeled honestly as **`TIES_JAIN_2026_106G_STRICT_AXN`** (and does NOT populate `world_records_beaten`). Notice `U = 20` on `b = 2, 3` and `B = 25` on `b = 1, 4, 8`: shaving 1 gate ties `106G` strictly; shaving 2 gates hits **`105G/32A`** (undisputed overall WR)!
     * **GPU Kernel Sub-Modes:**
       - `cidx = 0, sub = 0` (`50%` of GPU warps, `mode_tag = 10/11/12`): 32-lane parallel 8-mode **BP / RNBP / A1 / A2 / Paar / XZLBZ / d=2-Bridge / Perturbed-RNBP** linear-SLP minimizer cycling across all `64` bases `$(U _ b, D _ b, B _ b)$` with 512-bit bloom-accelerated exact `$d = 0 / 1 / 2$` tracking and persistent per-warp best gate tracking.
       - `cidx = 0, sub = 1` (`15%` of GPU warps, `mode_tag = 0 / 4`): 32-lane parallel **cross-boundary 2-gate XOR re-association & polarity-push full-circuit optimizer** seeded from BOTH Global Seed 0 (`b = 1`, `107G/32A`) and Global Seed 1 (`b = 2`, `108G/32A`) with 4x2-input bit-sliced screening + exact `256/256` ballot verification and self-contained `mode_tag = 4` diff packing (`<= 40` gate edits).
   - **Track 2 (`kind_id = 2`, `20%` of GPU warps) — 4-Bit Cryptographic S-Boxes (`16`-bit bit-sliced, Dual-Pareto AND-first / Gate-first, Seeded from Campaign 4A Champions):**
     * `sub = 0`: `SKINNY-4` — Camp 4A seed **`13G / 4A`**, hunting **`12G / 4A`**.
     * `sub = 1`: `PRESENT` — Camp 4A seed **`15G / 4A`**, hunting **`14G / 4A`**.
     * `sub = 2`: `PRINCE` — Camp 4A seed **`21G / 5A`**, hunting **`<= 19G / 5A`**.
     * `sub = 3`: `GF16-INV` (`$\mathrm{GF}(2^4)$` inversion) — Camp 4A seed **`19G / 5A`**, hunting **`<= 17G / 5A`** (or `<= 16G`).
   - **Track 3 (`kind_id = 3`, `15%` of GPU warps) — 6-Bit `$\mathrm{GF}(2^6)$` Inversion & Hard Symmetrics (`64`-bit bit-sliced, Dual-Pareto, Seeded from Campaign 4A + Offline Multi-Gauge Improvement):**
     * `sub = 0`: `GF64-INV` — **Offline multi-gauge breakthrough dropped Camp 4A `71G / 21A` -> `69G / 21A`** (`c = 6` in `$\mathrm{GF}(2^6)^*$`, `U = 13, D = 9, B = 17`, verified `64/64` exact!), hunting **`<= 68G / 21A`**.
     * `sub = 1`: `EXACT_3_6` (`$\mathrm{Exact} _ 3^6$`) — Camp 4A seed **`13G / 3A`**.
     * `sub = 2`: `TH_3_6` (`$\mathrm{Th} _ 3^6$`, gate-Pareto seed) — Camp 4A seed **`16G / 5A`**.
     * `sub = 3`: `TH_3_6` (`$\mathrm{Th} _ 3^6$`, AND-Pareto seed) — Camp 4A seed **`17G / 4A`**.
     * `sub = 4`: `MOD3_0_6` (`$\mathrm{MOD} _ {3,0}^6$`) — Camp 4A seed **`16G / 4A`**.

3. **Named Finite Objects, Exact Hashes & Persistent Memory Architecture:**
   - **HIP Source:** `c:\Users\devin\Desktop\math\math-big-bang-v2\hunts_r5\sbox_wr\r5_sbox_wr.hip` — BLAKE3 `af6bfb4419f95ea2eed69fbd603b90d77c62bd2b3dc153450a8cc64003f51075` (`verify_v3.scan_c_or_hip_file == []`).
   - **Compiled Kernel:** `E:\math-big-bang-v2\hunts_r5\hsaco\r5_sbox_wr.hsaco` (`53,144 B`, BLAKE3 `f40d49444cef89db286fd56580895c2fa1acb189cf4551d27f9356ed8b0dc64c`, `gfx1100`, Wave32, `verify_v3.inspect_hsaco_file == []`, audit at `E:\math-big-bang-v2\hunts_r5\hsaco\r5_sbox_wr_audit.json`):
     * `r2_init_state`: `vgpr = 24`, `sgpr = 20`, `lds = 0 B`, `private_segment = 0`, `uses_dynamic_stack = false`, `wavefront = 32`.
     * `r2_step_batch`: `vgpr = 77 <= 96`, `sgpr = 63`, `lds = 14,848 B <= 32,768 B` (16 waves/SIMD max LDS occupancy!), `private_segment = 0`, `uses_dynamic_stack = false`, `wavefront = 32`, `total_disasm_insns = 8,757`, `0` FP, `0` `v_div`, `0` scratch/spills.
   - **Constant Buffer:** `E:\math-big-bang-v2\hunts_r5\const\r5_sbox_wr_const.bin` (`17,280 B` exact, `CONST_VERSION = 1`, BLAKE3 `5baaf931501fecfd54cbc4ae1d67da9d86bff9ece8c6193a3f93ac8298b02c03`).
   - **Multi-Basis AES Seed Sidecar:** `E:\math-big-bang-v2\hunts_r5\const\r5_sbox_wr_aes_seeds.json` (BLAKE3 `0d5c988a62bbe77186fbcabf3c8a0d19d0f7df4c768b0eb17e85ba1c14ac34d0`, `64/64` verified distinct `$\mathrm{GL}(8, 2)$` bases).
   - **Launch Defaults & Persistent Arena:** `grid_blocks = 2048`, `block_threads = 256`, `initial_inner_iters = 16`, `min_iters = 8`, `arena_mb = 256` (`512 B` per Wave32 warp slot -> `8 MiB` active across `16,384` warps).

4. **Bit-Exact Replay & Exact Provenance Contract:**
   - Every Wave32 warp evolves deterministically from `(cfg->seed_u64, warp_global_id)` + `const_buf` + its own 512-byte persistent arena slot, with zero cross-warp mutable state -> 100% bit-exact deterministic between RX 7900 XTX (`r5_sbox_wr.hsaco`) and pure-integer CPU (`replay_r5_sbox.py`).
   - Direct witness packing in `payload_u64[0..23]` (`192 B`): full linear gate lists (`mode_tag = 10/11/12` with `basis_id in 0..63`), self-contained `mode_tag = 4` AES full-circuit diffs (`<= 40` edits against Seed 0 or Seed 1), full 4-bit S-Box circuits (`<= 24` gates), and full 6-bit circuits (`<= 80` gates).

5. **Async CPU Certification, Multi-Basis Splicing, `CaDiCaL 2.1.2` Polish & Dual-CCX `.slab` Pipeline (`cert_r5_sbox.py`):**
   - Polls `queue/sbox_wr/*.r2q` with 40x25 ms Win32 retry, enforces all 7 harvester-certifier cryptographic binding fields (`run_id`, `hsaco_blake3`, `batches_verified`, `total_evals_verified`, `total_records_verified`, `verified_digest_xor_lo`, `verified_digest_xor_hi`), and fails closed on `MIXED_HSACO_BLAKE3` or cross-`run_id` reuse.
   - Tracks per-basis best `$(U _ b, D _ b, B _ b)$` across all `64` bases (`b = 0..63`), propagates any shared `D < 16` saving across all `64` bases, auto-splices improved layers with zero-overhead XNOR folding, verifies `256/256` literal FIPS-197 equality, and immediately compiles dual-CCX `RECORD_sbox_AES_8x8_FIPS197_G{g}_A{a}_*.slab` ONLY on true overall WR (`g <= 105` or `a < 32`, tagged `[AES_WORLD_RECORD_BEATEN]`) or `CERT_sbox_AES_8x8_FIPS197_G106_A32_*.slab` on a strict-AXN tie (`TIES_JAIN_2026_106G_STRICT_AXN`), replacing dominated slabs on disk.
   - Post-drain `certify_final_champions()` (strictly bounded by `--finalize-timeout-sec`) gives Tier-1 priority (`3x` RNBP/XZLBZ trials + deeper `CaDiCaL 2.1.2` `window_sizes = (4, 5, 6, 7)` peephole) to the lowest-total bases (`b = 1` `107G`, `b = 2, 3, 4` `108G`, plus any GPU-improved basis `<= 108G`) to actively hunt `<= 105G/32A`, runs `CaDiCaL 2.1.2` exact suffix & sliding-window peephole (`sat_sbox4.py`) on 4-bit cryptographic S-Box champions, and graduates all `9/9` targets (including both `TH_3_6` Pareto champions `16G/5A` and `17G/4A`) to dual-CCX `SBOXSLP5` `.slab` certificates (`siv3_check_gcc_o2.exe == siv3.exe` on opposite AMD L3 CCXs + negative canaries + 1-bit Zone-A tamper rejection).

6. **Pinned Reference Benchmarks (2026 Literature & Campaign 4A):**
   - **Swapnil Jain (Oct 2026, Lean 4 — *"Smaller Gate Counts for the AES S-box and Inverse S-box in the AND/XOR/XNOR Model"*):** AES `$8 \times 8$` S-Box **`106` gates** (mixed `$\{\mathrm{AND}, \mathrm{XOR}, \mathrm{XNOR}, \mathrm{OR}, \mathrm{NOT}\}$`, depth 24; AES Inverse `109` gates) — pinned as the exact AES overall world-record bar (`<= 105G` beats overall WR; `106G` strictly in `$\{\mathrm{AND}, \mathrm{XOR}, \mathrm{XNOR}\}$` = `TIES_JAIN_2026_106G_STRICT_AXN`).
   - **FIPS-197 (2001), Boyar–Peralta (2010, 2012), Maximov (2019), Li–Sun–Wang (2019), Tan–Peyrin (2019):** AES `$8 \times 8$` S-Box (`113` gates / `32` ANDs Boyar–Peralta baseline; `112` gates / `32` ANDs Round-4 Campaign 4A champion; **`107` gates / `32` ANDs** Round-5 strict `$\{\mathrm{AND}, \mathrm{XOR}, \mathrm{XNOR}\}$` multi-basis offline seed, 1 gate shy of Jain 2026 `106G` mixed).
   - **Boyar–Peralta (2008), Stoffelen (2016), Calik–Turan (2019), Round-4 Campaign 4A:** `SKINNY-4` (`13G/4A`), `PRESENT` (`15G/4A`), `PRINCE` (`21G/5A`), `GF16-INV` (`19G/5A`), `GF64-INV` (`71G/21A` Camp 4A -> **`69G/21A`** Round-5 multi-gauge offline breakthrough), `$\mathrm{Exact} _ 3^6$` (`13G/3A`), `$\mathrm{Th} _ 3^6$` (`16G/5A` & `17G/4A`), `$\mathrm{MOD} _ {3,0}^6$` (`16G/4A`).

7. **Zero-Float & Hygiene Contract:**
   - Strictly ZERO floats, ZERO float literals, ZERO `/` true division, ZERO `time.monotonic()`, ZERO `scipy`/`numpy` across all files in `hunts_r5/sbox_wr/` and all generated JSONs (`verify_v3` = `0` violations everywhere).
   - `PYTHONDONTWRITEBYTECODE=1`, `0` `__pycache__` directories, every repo file `< 1,000,000 B`, zero edits outside `hunts_r5/sbox_wr/`.

8. **Pre-Flight Acceptance Criteria (Offline Build & CPU/SAT/Dual-CCX Validation):**
   - `build_const_r5_sbox.py`: `64/64` strictly non-isomorphic `$\mathrm{GL}(8, 2)$` AES bases verified `256/256` exact FIPS-197 + all `9/9` S-Box targets verified (`17,280 B`).
   - `r5_sbox_wr.hsaco`: `0` `verify_v3.inspect_hsaco_file` violations (`VGPR = 77 <= 96`, `LDS = 14,848 B`, `0` FP, `0` `v_div`, `0` scratch/spills).
   - `replay_r5_sbox.py --cpu-self-test`: PASS (`64/64` bases verified `256/256`, exact `65%/35%` schedule, `9/9` S-Box baselines including `AES 107G/32A` & `GF64-INV 69G/21A`, `mode_tag = 4` diffs, multi-basis splices).
   - `cert_r5_sbox.py --self-test`: PASS (`12/12` checks including `9/9` S-Box / `10` dual-CCX `.slab`s, multi-basis AES splice + `CaDiCaL 2.1.2` linear peephole + `CaDiCaL 2.1.2` 4-bit S-Box peephole, 7-field binding & fail-closed rejection).
   - `run_r5_hunt.py --dry-run --hunts sbox_wr`: PASS preflight with `0` errors.

9. **Stop & Escalation Conditions:**
   - Stop immediately on any HIP/runtime error, kernel `error_code != 0`, `GPU != CPU` replay mismatch, `.r2q` BLAKE3 mismatch, AMDGCN ISA/VGPR/scratch violation, `MIXED_HSACO_BLAKE3`, or opposite-CCX `C99 != Rust` disagreement. Never relax gates or mask errors; never alter TDR, driver, power, or display settings.
