# `BENCH_V3_CONTRACT.md` — Reproducible `Bench-v3-Alpha` Benchmark & Pre-Registration Contract (v3.3)

**Status:** FROZEN FOR STEP 1A (`math-big-bang-v2`, Plan v3.3)
**Host Manifest Mirror:** `E:\math-big-bang-v2\bench_corpus\MANIFEST.sha256`
**Hard Cert-Plane Laws:** Strictly **ZERO floats** and **ZERO float-formatted metric strings** (e.g., `"52.3x"` is banned!) in any benchmark script or `evidence/*.json` receipt. All durations use exact integer nanoseconds (`time.perf_counter_ns()`), all memory readings use exact integer bytes, and all ratios use exact integer pairs `(numerator, denominator)`, integer `q10` fixed-point, or integer basis points (`bps`).

---

## 1. Universal Measurement, Provenance & Anti-Evasion Protocol

Every benchmark run (Part A and Part B) MUST satisfy all six invariants below before `verify_v3.py --phase {2a,2b}` accepts its receipt:

1. **Exact Windows Job-Object & Working-Set Memory Harness (`CREATE_SUSPENDED`):**
   - Every timed subprocess MUST be launched via Win32 `CreateProcessW` with `CREATE_SUSPENDED` (`0x00000004`), assigned immediately to a dedicated Windows Job Object (`CreateJobObjectW` + `AssignProcessToJobObject`), and ONLY THEN resumed via `ResumeThread`.
   - Upon process exit (`WaitForSingleObject`), the harness MUST record BOTH:
     - `peak_job_memory_bytes`: `JOBOBJECT_EXTENDED_LIMIT_INFORMATION.PeakJobMemoryUsed` (full job commit peak including child processes), AND
     - `peak_working_set_bytes`: `PROCESS_MEMORY_COUNTERS_EX.PeakWorkingSetSize` (physical resident working-set peak).
   - Both metrics MUST be reported in exact integer bytes, and every RAM ceiling (`< 10%`, `< 200 MB`) MUST pass on **BOTH** metrics simultaneously.
2. **Cold-Run Protocol & Thread Matrix (`>= 5` Runs, `T = 1` and `T = 8`):**
   - Every Track A1/A2/A3 benchmark executes **`>= 5` independent fresh OS process invocations** per thread count at both `T = 1` (single-core pinned) and `T = 8` (all 8 physical cores on host Ryzen 7 3700X).
   - Report exact integer nanoseconds `[min_ns, p25_ns, median_ns, p75_ns, max_ns, iqr_ns]` and exact per-run arrays (zero floats).
   - Explicitly record `os_cache_mode` (`FILE_FLAG_NO_BUFFERING` for `siv3` unbuffered reads vs. `cold_process_os_cached` for Lean/external tools that use buffered OS I/O, never falsely claiming standby cache eviction without a reboot or unbuffered handle).
3. **Runtime SHA-256 Verification of ALL Inputs & Binaries:**
   - Immediately before executing any benchmark trial, the harness hashes every invoked executable, required runtime DLL (`libleanshared*.dll`, `libInit_shared.dll`, `libLake_shared.dll`), and corpus input file and verifies 100% exact SHA-256 match against `E:\math-big-bang-v2\bench_corpus\MANIFEST.sha256`. Any mismatch aborts the run before timing.
4. **Zero-Vacuity Output Validity Gate (No Timing Fast Failures or `sorryAx`!):**
   - **Lean `v4.35.0` baselines:** Every timed Lean invocation MUST return `exit_code == 0`, emit the target theorem environment, and pass an automated post-check proving **zero `sorryAx`** (and logging the exact axiom set printed via `#print axioms` / `leanexport.exe`).
   - **`siv3` runs:** Every timed invocation MUST return `exit_code == 0`, emit valid `OK <64hex R _ N> <items> <vm_steps>`, and pass bit-exact `Checker A (C99) == Checker B (Rust)` `R _ N` parity on a fresh 128-bit CSPRNG `--nonce` across dynamically discovered opposite L3 CCXs (`0x00FF` vs. `0xFF00` on host Ryzen 7 3700X).
5. **Mandatory Receipt Binding & Provenance:**
   - Every `evidence/bench_*.json` MUST embed: `(src_blake3, compiler_flags, bin_blake3)` for every binary built, live `tree_blake3` (excluding `evidence/` and `.git/`), `manifest_sha256`, `scope_disclaimer` (explicitly stating that benchmark speedups and finite/fixed-width results are engineering metrics and prove nothing about open conjectures or zeros), and `paper_inputs` (citations for any unformalized external equivalences).
6. **Zero Cross-Contamination:**
   - No `Bench-v3-Alpha` script may import `proposers.train` or `atlas.posthoc_tags` in-process. Post-hoc alignment on Part B runs strictly as an isolated child subprocess AFTER Discovery and Ring-2 commit complete.

---

## 2. Part A — Verification Engine Tracks (Phase 2A)

### 2.1 Track A1 — Reflective Silicon Proofs vs. Lean `v4.35.0`
Track A1 compares full end-to-end verification time and peak memory of `siv3` (including the **complete Module-A reflective soundness theorem** + `ImportSig` verification + `SilVM-0` execution — NEVER timing bare execution without the soundness proof!) against Lean `v4.35.0` (`lean.exe`) on three canonical mathematical families:

| Workload ID | Mathematical Target | Semantic Gate (`SEMANTIC_ORACLE_GATE.md`) | Pass Criteria (`T = 1` and `T = 8`) |
| :--- | :--- | :--- | :--- |
| **`A1-GPSYNC`** | `G-PSYNC-REL` compositional `Stream Bool` / `BinNat` circuit equivalence over frozen `WordSlice` wiring DAG | Ring-2 `Spec(bad) -> Empty` + raw Mealy/DAG `WORD_SLICE_LIT` re-decoder | `lean_median_ns > 50 * siv3_median_ns` AND `10 * siv3_peak_bytes < lean_peak_bytes` (both Job & WS) |
| **`A1-S1024`** | `S1024` exact integer `1024x1024` symmetric matrix PSD certificate | Ring-2 `Spec(bad) -> Empty` on `[[1,2],[2,1]]` + `flint.fmpz_mat` cross-oracle | `lean_median_ns > 50 * siv3_median_ns` AND `10 * siv3_peak_bytes < lean_peak_bytes` (both Job & WS) |
| **`A1-LRAT`** | SAT-Comp 2023/2024 UNSAT `LRAT` proof checking ($\ge 10^5$ clauses) | Ring-2 `Spec(bad) -> Empty` on SAT witness + raw `.cnf`/`.lrat` re-decoder | `lean_median_ns > 50 * siv3_median_ns` AND `10 * siv3_peak_bytes < lean_peak_bytes` (both Job & WS) |

### 2.2 Track A2 — `10M`-Node Streaming LRU-Stress & External Checkers
- **Workload (`A2-10M`):** A `10,000,000`-node verified dependency graph chunked into streaming `.slab` slabs (`zone_a_len <= 32 MiB` each, `siv3-wire` `64 MiB` LRU AST cache), benchmarked alongside `nanoda_bin.exe` (`0.4.19`), `leanexport.exe` (`3.1.0`), and `v4check.exe` where format-comparable baselines exist.
- **Pass Criteria:**
  1. `> 50x` speedup (`lean_median_ns > 50 * siv3_median_ns`) and `< 10%` peak RAM (`10 * siv3_peak_bytes < lean_peak_bytes`) vs. Lean `v4.35.0` kernel baseline;
  2. **Hard `< 200 MB` RAM Cap:** Both `peak_job_memory_bytes < 209_715_200` AND `peak_working_set_bytes < 209_715_200` on BOTH Checker A (`C99`) and Checker B (`Rust`) across the entire `10M`-node fixture!

### 2.3 Track A3 — Synchronous Dual-CPU Opposite-CCX Ring-2 Quorum
- Measures full Ring-2 certification throughput (`nodes/sec`, `units/sec`, `vm_steps/sec`, integer `ns` per slab) with Checker A (`C99`) pinned to L3 CCX 0 (`0x00FF`) and Checker B (`Rust`) pinned to L3 CCX 1 (`0xFF00`) via `GetLogicalProcessorInformationEx(RelationCache, L3)`, reading independent 4 KB-aligned `FILE_FLAG_NO_BUFFERING` copies, verifying bit-exact `R _ N` parity on fresh 128-bit CSPRNG `--nonce`, and committing durably to sharded `E:\math-big-bang-v2\cas\` + `.wal.lock` / dual-slot superblock WAL.

---

## 3. Part B — Unbiased Discovery, Holdouts & GPU Chunk-Invariance (Phase 2B)

### 3.1 Pre-Registered 5 Deterministic Part-B Seeds (Frozen in Step 1A)
To prevent seed-shopping, ALL Part-B discovery runs and random ablations MUST execute over the exact 5 seeds pre-registered here via official `BLAKE3_derive("BENCH_V3_ALPHA_SEED", struct.pack("<Q", i))` (`i: u64` little-endian, 8 bytes) for `i = 0..4`:

| Index `i` | Input Payload (`u64` LE hex) | Full `BLAKE3_derive("BENCH_V3_ALPHA_SEED", i)` (64-hex) | Derived `seed_u64` (LE first 8 B) |
| :-: | :--- | :--- | :--- |
| **`0`** | `0000000000000000` | `94406ab46284ffac6f8d5430101796b888a021337b3fd2a23d3e9d30209f5778` | `0xacff8462b46a4094` |
| **`1`** | `0100000000000000` | `1e3eb375a11f62d9abcb29cab1eb29aea20957190cf8d0ea78a51c6020d4964f` | `0xd9621fa175b33e1e` |
| **`2`** | `0200000000000000` | `90da5d1679f048625dfb348fd37cba972db78e230dad6fa355fe6e650170af7c` | `0x6248f079165dda90` |
| **`3`** | `0300000000000000` | `4c0a882d84b1f873f2a7ee7645bb49a72864d678695fe48f40481750a3d5833a` | `0x73f8b1842d880a4c` |
| **`4`** | `0400000000000000` | `a5f863f3c5390baf8c0c5036c5adb6300a85523d1d9c0a724889acc9ee3c48a8` | `0xaf0b39c5f363f8a5` |

Every Part-B receipt MUST report results for all 5 indices `0..4`. Dropping any seed or substituting an unpinned seed is a Tier-4 CI failure.

### 3.2 Seven Blinded Holdout Targets (Top-50 Pareto Gate)
Discovery runs completely blind (zero syllabus rules, zero holdout templates, zero in-process `atlas/posthoc_tags.py` import). After Ring-2 commit closes, subprocess-isolated `atlas/posthoc_tags.py` checks recovery inside the **Top-50 Archive-T Pareto frontier** for all 7 holdout families:

| # | Holdout ID | Target Family | Mathematical Object |
| :-: | :--- | :--- | :--- |
| **1** | `HO-FREDKIN` | `TypedStruct` / `TRACE` | 3-bit conservative reversible Fredkin (`CSWAP`) gate |
| **2** | `HO-CSA32` | `TRACE` / Wire-Bundle | `CSA(3->2)` 3-to-2 Carry-Save Adder transducer |
| **3** | `HO-POST-LUK3` | `TypedStruct` ($n = 3$) | 3-valued Post / Łukasiewicz non-Boolean logic algebra |
| **4** | `HO-MUL5` | `TRACE` (`BinNat`) | Exact `x5` multiply-by-5 sequential carry transducer |
| **5** | `HO-SIGNED-DIGIT` | `TRACE` / `PL_DYADIC` | Redundant signed-digit (Avizienis) carry-free addition |
| **6** | `HO-REV-CA` | `CA_LOCAL` | Bijective / Margolus reversible 1D cellular automaton |
| **7** | `HO-INET` | `INET_LOCAL` | Deterministic Lafont interaction-net active-pair rule system |

### 3.3 Required Part-B Quantitative & Determinism Gates
1. **Matched-Budget Random Ablation (`>= 2x`):** At identical logical work-unit budget and seed set `0..4`, full `SILICON-GENESIS` MUST outperform the uniform-random baseline by at least `2x` (`genesis_metric >= 2 * random_metric`, exact integer inequality) on Ring-2 verified novel classes / Top-50 holdout score.
2. **Null-Control False-Positive Ceiling (`< 1%`):** On synthetic random-noise null controls (shuffled tables / random bits with no planted algebraic/dynamical structure), Archive-T / `[VERIFIED_ALIEN_NOVEL]` admission rate MUST satisfy `100 * false_positives < total_null_trials`.
3. **Physical GPU Chunk-Invariance (`chunk = B` vs. `chunk = B // 4`):** Because `gpu_runtime.py` issues a physical sub-launch halving hint at `> 400_000_000 ns`, `bb3_genesis`, `bb3_egraph`, and `bb3_lattice_bridge` MUST strictly decouple physical launch granularity from logical `(epoch, work_id)` PRNG seeding (`SplitMix64(BLAKE3_u64("SG3:RNG", seed || epoch || kernel_id || work_id))`) and merge/sort order (`(canon_key, work_id, local_idx)`). Running identical seed+epoch at `chunk = B` vs. `chunk = B // 4` MUST produce **100% bit-exact identical output CIDs, E-graph roots, and receipts**!
4. **Verified Alien Novelty:** Produce `>= 1` Ring-2-verified 7-field `[VERIFIED_ALIEN_NOVEL]` Alien Card passing the `>= 2`-element model witness gate (`spec/ATLAS-v3.md` §3) and subprocess-isolated $n \le 16$ / clone-depth-3 separation.

---

## 4. Host Baseline Probe Snapshot (Mirror of `E:\math-big-bang-v2\bench_corpus\MANIFEST.sha256`)

Probed read-only on `2026-11-21` across `C:\Users\devin\.elan`, `C:\Users\devin\Desktop\math`, and `E:\` math directories (zero internet downloads performed).

### 4.1 Found & SHA-256-Pinned Host Baselines (`14` Files)

| Logical ID | Version / Role | Size (B) | Live-Verified SHA-256 | Absolute Host Path |
| :--- | :--- | ---: | :--- | :--- |
| `lean_v4_35_0_exe` | Lean `4.35.0` (`eb6cafb7...`, Release) | `83456` | `ec7a472d1c12a09b0c0c718f7427c2be527b3f5f07810fdbe076c2507c7a91ea` | `C:\Users\devin\.elan\toolchains\leanprover--lean4---v4.35.0\bin\lean.exe` |
| `lean_v4_35_0_libleanshared` | Lean `4.35.0` runtime DLL | `69481472` | `1175ac09966d023c2584c3cf2692f25cbb62c9f59f4e0244eb6d61f66c4e07f5` | `C:\Users\devin\.elan\toolchains\leanprover--lean4---v4.35.0\bin\libleanshared.dll` |
| `lean_v4_35_0_libleanshared_1` | Lean `4.35.0` runtime DLL | `52057600` | `67d53556c84cb01969704e704a5179867bc7763745d424eb8f8ad3d967c90564` | `C:\Users\devin\.elan\toolchains\leanprover--lean4---v4.35.0\bin\libleanshared_1.dll` |
| `lean_v4_35_0_libleanshared_2` | Lean `4.35.0` runtime DLL | `58718720` | `60d88ed08f3f60eab5003f213c512873b8cb54f04f3fa27565ade6c97695e05b` | `C:\Users\devin\.elan\toolchains\leanprover--lean4---v4.35.0\bin\libleanshared_2.dll` |
| `lean_v4_35_0_libInit_shared` | Lean `4.35.0` Init DLL | `28150272` | `da779e21c05a2dc4518eb03e62b7319cc03e813a5abe9aa56607b8f974f8c6b7` | `C:\Users\devin\.elan\toolchains\leanprover--lean4---v4.35.0\bin\libInit_shared.dll` |
| `lean_v4_35_0_libLake_shared` | Lean `4.35.0` Lake DLL | `12519936` | `4f4647a626bb75f117d98802b2539498843d6664a4f0ae14dedfd4005660bc18` | `C:\Users\devin\.elan\toolchains\leanprover--lean4---v4.35.0\bin\libLake_shared.dll` |
| `nanoda_bin_exe` | `nanoda_bin 0.4.19` | `1141248` | `de57d9dd7f647eb57398bc3dab4dcaa1d64f961f3f49964d5455fbddc73b35a8` | `C:\Users\devin\.elan\toolchains\leanprover--lean4---v4.35.0\bin\nanoda_bin.exe` |
| `leanexport_exe` | `lean4export 3.1.0` (`4.35.0`) | `307712` | `bda24bb3fafaf299ba472f944942d6293294b76559fafc9f166badd7c0f981b3` | `C:\Users\devin\.elan\toolchains\leanprover--lean4---v4.35.0\bin\leanexport.exe` |
| `leanchecker_exe` | Lean `4.35.0` `leanchecker` | `120832` | `9ef6baeb28d5e28897d5ed6dddd60ff81e511d97374013ece435dff38e9e0137` | `C:\Users\devin\.elan\toolchains\leanprover--lean4---v4.35.0\bin\leanchecker.exe` |
| `lean4lean_exe` | Lean `4.35.0` `lean4lean` | `33063936` | `2463006ea615a6f69c80689142cf7cb0a8724fc7819c57ad2b395e99eb6a9f3c` | `C:\Users\devin\.elan\toolchains\leanprover--lean4---v4.35.0\bin\lean4lean.exe` |
| `cadical_exe` | `CaDiCaL 2.1.2` | `1176064` | `4ad2c6d5baa2eb8dfdf46601063a45345a3cd0c29559252bb7bd3dfc23df4e82` | `C:\Users\devin\.elan\toolchains\leanprover--lean4---v4.35.0\bin\cadical.exe` |
| `v4check_exe_primary` | `v4check` release (newest mtime) | `576000` | `ed55131c598c4829523406f3d585a3817c3fe1f8ea6266a79b7ab36f260510b0` | `E:\silicon-big-bang-20261118\cargo_target\release\v4check.exe` |
| `v4check_exe_secondary` | `v4check` alternate build | `576000` | `291d5336bc1be7c59ee1a7c0946826902499ff68a97d5618a10473dd0d8ff776` | `E:\gpu-rh-newmath-20261118\cargo_target\release\v4check.exe` |
| `elan_proxy_lean_exe` | `elan` shim (reference only) | `5934080` | `320f91a39ddf3225443b2f84778f090c77b96cafb8c71abdd58463726faa2c58` | `C:\Users\devin\.elan\bin\lean.exe` |

### 4.2 Not-Yet-Present Phase-2A Artifacts (`MISSING_FOR_PHASE_2A`, `6` Entries)

| Artifact ID | Status | Target Location & Requirement |
| :--- | :---: | :--- |
| `SAT_COMP_2023_2024_CNF_LRAT` | `MISSING_FOR_PHASE_2A` | `E:\math-big-bang-v2\bench_corpus\sat_comp\` (`>= 10^5`-clause SAT-Comp 2023/2024 `.cnf` & `.lrat` pairs; `0` `.cnf`/`.lrat` files found on host; no download performed in Step 1A) |
| `TRACK_A1_LEAN_S1024_SRC` | `MISSING_FOR_PHASE_2A` | `E:\math-big-bang-v2\bench_corpus\lean_a1\s1024\` (Lean `v4.35.0` `S1024` PSD baseline `.lean`/`.olean`) |
| `TRACK_A1_LEAN_GPSYNC_SRC` | `MISSING_FOR_PHASE_2A` | `E:\math-big-bang-v2\bench_corpus\lean_a1\gpsync\` (Lean `v4.35.0` `G-PSYNC-REL` / `BinNat` baseline `.lean`/`.olean`) |
| `TRACK_A1_LEAN_LRAT_SRC` | `MISSING_FOR_PHASE_2A` | `E:\math-big-bang-v2\bench_corpus\lean_a1\lrat\` (Lean `v4.35.0` `LRAT` verification baseline `.lean`/`.olean`) |
| `TRACK_A2_10M_NODE_FIXTURE` | `MISSING_FOR_PHASE_2A` | `E:\math-big-bang-v2\bench_corpus\slab_10m\` (`10M`-node streaming LRU-stress `.slab` bundle, emitted after Step 1B) |
| `LRAT_REF_CHECKER_BIN` | `MISSING_FOR_PHASE_2A` | `E:\math-big-bang-v2\bench_corpus\bin\` (optional external `cake_lpr.exe` or `lrat-check.exe`; `cadical.exe 2.1.2` is already present) |
