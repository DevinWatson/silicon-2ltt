# Mechanism Card — Round-4 Slot-1 Characteristic-0 (`$\mathbb{Z}$` Bounded `{-3..+3}` & `$\mathbb{F} _ 3$`) Matrix-Multiplication Tensor-Rank Open World-Record Harvester (`r3-tensor-z`)

> [!IMPORTANT]
> **Explicit Scope & Scientific Honesty Disclaimer (`AGENTS.md`):**
> Every bilinear decomposition mined and certified in Round-4 Slot 1 holds **strictly** for the exact finite matrix-multiplication tensor `$\langle n, m, p \rangle$` over the stated coefficient ring (`$\mathbb{Z}$` with exact bounded small-integer entries `$\{-3, \dots, +3\}$` on GPU / up to `$\{-7, \dots, +7\}$` in `R3ZTNSR2`, exact `$\mathbb{F} _ 3$` in `$\{-1, 0, +1\}$`, or Hensel-lifted `$\mathbb{Z}$` / `$\mathbb{Q}$`). Finding a rank-`$r$` scheme establishes an **upper bound** `$\mathrm{rank} _ R(\langle n, m, p \rangle) \le r$` and says NOTHING about lower bounds, asymptotic exponent `$\omega$` beyond the implied Schönhage / Strassen bound, or unrelated shapes. GPU execution is pure-integer search/screening and never certifies a theorem; every reported discovery is reassembled directly from its deterministic multi-chunk records, exhaustively verified on CPU across all `$n m \cdot m p \cdot n p$` basis entries, optionally sharpened by exact pure-integer `CaDiCaL` SAT local rank reduction and `$3$`-adic Hensel lifting, and compiled into a standalone Module-A `.slab` certificate (`R3ZTNSR2`) dual-verified on opposite AMD L3 CCXs (`siv3_check_gcc_o2.exe == siv3.exe`, `axiom_mask = 0x0000`, `caps = 0`, `0` undischarged `hstep`, `0` dead slices, negative canary verified, 1-bit Zone-A tamper rejected).

---

## 1. Mechanism Card v1 Fields (Pre-Compute Registration)

1. **Mechanism ID & Owner:**
   - `HUNT-R4-TENSOR-Z-20261124` (`r3-tensor-z`, Slot 1, Round-4 upgrade).
   - Exclusive source directory: `c:\Users\devin\Desktop\math\math-big-bang-v2\hunts_r3\tensor_z\`.
   - Heavy binary/const/queue/cert directory: `E:\math-big-bang-v2\hunts_r3\` (`hsaco/r3_tensor_z.hsaco`, `const/r3_tensor_z_const.bin`, `const/r3_tensor_z_const.json`, `queue/tensor_z/*.r2q`, `cert/tensor_z/`).
   - Frozen host/device ABI contract: `hunts_r2/native/r2_abi.h` (`R2_ABI_V1`, `R2_ABI_MAGIC = 0x3156494241325200ULL`, `hunt_id = 2`, Slot 1), launched by the frozen `E:\math-big-bang-v2\hunts_r2\bin\r2_harvester.exe`.

2. **Target Mathematical Objects & Round-4 Dual-Mode Exact Arithmetic + Upgrades:**
   - Two strictly mode-isolated concurrent exact algebraic flip-graph lanes (`50%` of warps in each), unified by a 3-bit two's-complement bit-sliced representation `(b0, b1, b2)` packed into 60 bits per vector (`dim <= 20`, `-4` forbidden):
     - **`kind_id = 1` (`MODE_Z`):** Exact `$\mathbb{Z}$` bounded small-integer `$\{-3, -2, -1, 0, +1, +2, +3\}$` flip-graph with exact primitive GCD scale-`2`/`3` canonicalization into `$w$`, ternary-biased vs. full `$\{-3 \dots +3\}$` walker diversity, single-pass 1-step flip-to-reduce lookahead, exact signed partner-guided `split` + immediate flip, **Round-4 chained `+1`/`+2`/`+3` `plus` tunneling** (`max_slack` up to `best_rank + 4` capped at `MAX_RANK - 1 = 83`) with mixing cooldown & pullback, and **Round-4 overflow-safe `$\mathrm{SL} _ n(\mathbb{Z})$` shear + signed-swap (`$\det = +1$`) diversity** (automatic opposite-sign shear retry on `$\mathbb{Z}$` overflow plus `$\{-1, 0, +1\}`-preserving signed-swap fallback so `100%` of symmetry steps succeed even on dense `$\max |c| = 2$`/`3` `$\mathbb{Z}$` schemes).
     - **`kind_id = 2` (`MODE_F3`):** Fast bit-sliced `$\mathbb{F} _ 3$` `$\{-1, 0, +1\}$` (`b1 == b2 == neg`, `b0 == nz`) flip-graph with chained `+1`/`+2`/`+3` tunneling, `$\mathrm{GL} _ n(\mathbb{F} _ 3)$` shear + signed-swap diversity, direct `$\mathbb{Z}$` exactness checking, exact pure-integer `CaDiCaL` SAT local rank reduction, and exact pure-integer `$3$`-adic Hensel lifting (`$\mathbb{F} _ 3 \to \mathbb{Z}/3^k\mathbb{Z} \to \mathbb{Z}/\mathbb{Q}$`) inside `cert_r3_z.py`.
   - **Mode-Isolated Constant Bank v3 (`48` verified seeds = `6` shapes `x` `2` modes `x` `4` slots):**
     - `MODE_Z` (`sm = (tidx << 1) | 0`) is strictly isolated from `MODE_F3` (`sm = (tidx << 1) | 1`): `MODE_Z` NEVER loads any non-`$\mathbb{Z}$` `$\mathbb{F} _ 3$` seed, and `MODE_F3` strictly enforces `$\{-1, 0, +1\}$` (`b1 == b2 == neg, b0 == nz`). Both build-time assertions and device `r2_init_state` seed-flag guards (`R3Z_ERR_BAD_CONST`) enforce zero cross-mode leakage.
     - Re-seeded `<3,4,4>` directly from the certified Round-3.5 champions (`r35z_t2_z_r39.txt` with `$\max |c| = 2$` for `MODE_Z`; `r35z_t2_f3_r39.txt` AND `r35z_t2_z_r39` reduced mod `$3$` for `MODE_F3`) and upgraded `<3,4,5>` `seed_idx = 2` from rank `52` to rank `51` via `<3,4,4>`-r39 + 12-term column extension. Universal `seed_idx = 3` schoolbook calibration is preserved across all `12` `(shape, mode)` pairs.
     - Weighted 16-slot Round-4 warp schedule: `(1, 3, 4, 2, 3, 3)` across `<3,3,3>`, `<3,3,4>`, `<3,4,4>`, `<4,4,4>`, `<3,4,5>`, `<4,4,5>` (concentrating `25%` of warps on `<3,4,4>` rank `39 -> <= 37` and `18%` each on `<3,3,4>`, `<3,4,5>`, `<4,4,5>`).

     | `tidx` | Shape `$\langle n,m,p \rangle$` | Dims `$(d _ A, d _ B, d _ C)$` | Schedule Slots (of 16) | Schoolbook (`seed_idx = 3`) | Open Target (`$\mathbb{Z}$`) | `MODE_Z` Seed Ranks (`s0, s1, s2, s3`) | `MODE_F3` Seed Ranks (`s0, s1, s2, s3`) |
     |---|---|---|---|---|---|---|---|
     | `0` | `$\langle 3,3,3 \rangle$` | `$(9, 9, 9)$` | `1` | `27` | `$\le 22$` | `23, 23, 23, 27` | `23, 23, 23, 27` |
     | `1` | `$\langle 3,3,4 \rangle$` | `$(9, 12, 12)$` | `3` | `36` | `$\le 28$` | `30, 30, 32, 36` | `30, 30, 32, 36` |
     | `2` | `$\langle 3,4,4 \rangle$` | `$(12, 16, 12)$` | `4` | `48` | `$\le 37$` | `39, 39, 39, 48` (`r35z_t2_z_r39`, `$\max\|c\|=2$`) | `39, 39, 39, 48` (`r35z_t2_f3_r39` + `z_r39 mod 3`) |
     | `3` | `$\langle 4,4,4 \rangle$` | `$(16, 16, 16)$` | `2` | `64` | `$\le 48$` | `49, 49, 49, 64` | `49, 49, 49, 64` |
     | `4` | `$\langle 3,4,5 \rangle$` | `$(12, 20, 15)$` | `3` | `60` | `$\le 46$` | `51, 51, 51, 60` (`r35z_t2_z_r39 + col`) | `51, 51, 51, 60` (`r35z_t2_f3_r39 + col`) |
     | `5` | `$\langle 4,4,5 \rangle$` | `$(16, 20, 20)$` | `3` | `80` | `$\le 59$` | `65, 65, 65, 80` | `65, 65, 65, 80` |

3. **Named Finite Objects & Persistent Memory Architecture:**
   - **Compiled Kernel:** `E:\math-big-bang-v2\hunts_r3\hsaco\r3_tensor_z.hsaco` (`91,336 B`, BLAKE3 `7e0687553a06d5cc4e2445f33cee7cd5fa6e84400259e927059d56fa5467406d`, `gfx1100`, Wave32, `0` AMDGCN FP instructions, `0` `v_div`, `0` scratch/VGPR spills):
     - `r2_init_state`: `VGPR = 51`, `SGPR = 74`, `LDS = 448 B`, `priv = 0`, `wf = 32`.
     - `r2_step_batch`: `VGPR = 90 <= 96`, `SGPR = 107`, `LDS = 26,816 B <= 32,768 B`, `priv = 0`, `wf = 32`.
     - Hot-loop optimization: hoists warp-uniform `chosen_i` vectors `(ui, vi, wi, nwi)`, lookahead targets, and loop scalars into SGPRs via `__builtin_amdgcn_readfirstlane`, and merges Wave32 flip-scan checks into single-load LDS reads (`VGPR` reduced from `92` to `90`).
     - `verify_v3.inspect_hsaco_file`: `0` violations.
   - **Constant Buffer:** `E:\math-big-bang-v2\hunts_r3\const\r3_tensor_z_const.bin` (`98,752 B`, `version = 3`, `magic = 0x5A335254534E4303`, BLAKE3 `dce57e5aef5f1ec6613e15705c90db6d5e25400db0f9af2c7aa867fbb4bf10a2`, `48` verified mode-isolated seed schemes, manifest at `r3_tensor_z_const.json`).
   - **Persistent Arena & 32-Bucket Ping-Pong Elite Beam (`state_arena`):** `8,192 B` `R3ZArenaGlobalHeader` (`best_even[12]/best_odd[12]` + `champ_even[384]/champ_odd[384]` = `32` diverse ping-pong champion buckets per `(shape, mode)`, switched via race-free stream-local `bank_seq[2]`) + `4,096 B` per `R3ZWalkerSlot`. Compatible with Round-4 `arena_mb = 1536` (`1,610,612,736 B` per stream = **`393,214` persistent walkers/stream**, **`786,428` walkers across 2 streams**, `3,072 MiB` total VRAM).
   - **Flat Wave32 LDS Layout:** `block_threads = 256` (`8` Wave32 warps/WG, `1` warp = `1` walker), single flat `s_lds[8 * 838]` (`26,816 B <= 32,768 B`), zero register spills.

4. **Bit-Exact Replay & Multi-Chunk Direct Witness Emission (`R2_ABI_V1` Unchanged):**
   - Pinned ping-pong champion walkers (`is_pinned == 1`) keep their `best_U/V/W` snapshot read-only during that batch, preserving **100% bit-exact `GPU == CPU` determinism** across `r2_init_state`, multi-batch `r2_step_batch`, `state_arena` bytes, and emitted `R2CandidateRecord`s.
   - Every emitted scheme atomically claims `n_chunks = ceil(rank / 7)` (`4..12`) contiguous `R2CandidateRecord`s carrying all exact 60-bit `(U[k], V[k], W[k])` triples plus canonical 128-bit digest `(sig_lo, sig_hi)`. `R3Z_NON_WR_REC_CAP = 512` prevents queue flooding while reserving `512..max_out_records` exclusively for `[WORLD_RECORD_BEATEN]` breakthroughs.

5. **Exact CPU Verification, CaDiCaL SAT Local Rank Reduction, 3-Adic Hensel Lifting & Normalized `.slab` Certification (`cert_r3_z.py` + `sat_local_reduce_z.py`):**
   - **Pure-Integer `CaDiCaL` SAT Local Rank Reducer (`sat_local_reduce_z.py`):**
     - Uses `CaDiCaL 2.1.2` (`C:\Users\devin\.elan\toolchains\leanprover--lean4---v4.36.0\bin\cadical.exe`) with exact pure-integer Tseitin CNF encodings for **both** `$\mathbb{F} _ 3$` (`{-1, 0, +1}` binary mod-3 adder chain) and exact `$\mathbb{Z}$` (`{-1, 0, +1}` ternary variables with arc-consistent one-hot DP partial-sum counters supporting arbitrary integer core target entries including `$\pm 2$` and `$\pm 3$`).
     - Applies active subspace compression (exact `$\mathbb{F} _ 3$` RREF row-basis compression; exact `$\mathbb{Z}$` signed-slice + greedy unit-pivot unimodular compression), instant algebraic unfolding-rank pruning (mod `3` for `$\mathbb{F} _ 3$`, mod `1009` for `$\mathbb{Z}$`), sign canonicalization (`first_nz_positive` on `$u _ r$` and `$v _ r$`), lexicographic ordering symmetry breaking, span-membership-guided subset selection (`$k \in \{4, 5, 6, 7\}$`), strict conflict & wall-ms caps, and mandatory full-tensor verification after splicing any `$k \to k - 1$` replacement.
   - **Wired into `cert_r3_z.py` (`certify_final_champions`):**
     - On clean drain (`--once` or `--stop-file`), runs bounded `sat_local_reduce_z` on every `(shape, mode)` final champion (default `--sat-ms-per-champ 3000 --sat-conflicts 20000`, disableable via `--no-sat-reduce`), re-verifies every drop, runs exact `$3$`-adic Hensel lifting on `MODE_F3` champions (promoting exact `{-7..+7}` `$\mathbb{Z}$` lifts into `t{tidx}_z`), exports `.txt` formulas, emits `[WORLD_RECORD_BEATEN]` alerts on WR drops, and compiles standalone dual-CCX `SilVM-0` (`R3ZTNSR2`) `.slab` certificates (replacing/unlinking dominated `.slab`s).
   - **Normalized Summary Schema (`cert_summary.json`):**
     - Every entry in `best_by_shape_mode` explicitly populates **both** `slab_name` / `slab_path` / `slab_blake3` AND `slab_name` / `slab_path` / `slab_blake3` (identical values, null only when uncertified), plus `all_best_shape_modes_certified`, `sat_reduce_attempts_count`, and `sat_reductions_found`, eliminating downstream harvester summary schema drift.
   - Preserves ALL P1 #2 (`run_id`, `hsaco_blake3`, `batches_verified`, `total_evals_verified`, `total_records_verified`, `verified_digest_xor_lo/hi`, mixed-HSACO fail-closed) and P2 #3 (`acked_batches.json`, `--keep-processed`, `--stop-file` clean drain, 40-retry Win32 Defender resilience) guarantees.

6. **GPU Safety & Slot Coordination (`AGENTS.md`):**
   - Production runs acquire `Global\CodexThetaDisplayGPU-slots-v1` via `r2_harvester.exe`, log to `ai-council/GPU-BOARD.md`, enforce `<= 6 GiB` VRAM per slot (`3,072 MiB` at `arena_mb = 1536`, 2 streams), obey the `r2_harvester.exe` sync guard, and NEVER modify TDR, driver, power, or display settings.
   - Round-4 preparation executed **zero** live GPU kernels; all compilation, ISA inspection, replay verification, SAT verification, and `.slab` certification ran 100% offline on CPU.

7. **Zero-Float & Hygiene Contract:**
   - Strictly ZERO floats (`float`/`double`), ZERO `/` true division, ZERO dynamic/negative `**`/`pow`, ZERO `time.perf_counter()`/`time.monotonic()`, ZERO `scipy`/`numpy`, ZERO float-string metrics in JSON across ALL `hunts_r3/tensor_z/` files and outputs.
   - `PYTHONDONTWRITEBYTECODE=1`, `0` `__pycache__` directories, `< 1,000,000 B` per repo file, `0` `verify_v3` violations across `.py`, `.hip`, `.md`, `.json`, and `.hsaco`.

8. **Round-4 Offline Verification Evidence (CPU-Only, 100% Pass):**
   - `verify_v3.inspect_hsaco_file(r3_tensor_z.hsaco)`: `0` violations (`r2_init_state`: VGPR `51`, SGPR `74`, LDS `448 B`; `r2_step_batch`: VGPR `90 <= 96`, SGPR `107`, LDS `26,816 B <= 32,768 B`, `0` FP, `0` `v_div`, `0` spills, Wave32).
   - `replay_r3_z.py --self-test`: **`PASS` (`7/7` checks)**: `arena_1536_mib_bytes = 1,610,612,736` (`393,214` walkers/stream), all `48` v3 seeds verified with zero cross-mode leakage, `24/24` shear+`SL`-swap checks on `<3,4,4>` Z r39 & F3 r39 (`0` errs), `+3` tunneling chain on Z r39 (`39 -> 42` exact `$\mathbb{Z}$`), flip-to-reduce recovery (`24 -> 23`), `11,520` multi-batch evals, `48/48` live walkers exhaustively verified (`max_tunnel_slack_observed = 4`), schoolbook calibration `aux_flags = 0x11` (`10,141` flips, `42` plus, `0` errs).
   - `sat_local_reduce_z.py --self-test`: **`PASS` (`6/6` checks)**: synthetic exact-`$\mathbb{Z}$` `5 -> 4`, exact-`$\mathbb{Z}$` driver, irreducible rank-3 `2x2x2` UNSAT on both `$\mathbb{Z}$` and `$\mathbb{F} _ 3$`, genuinely `$\mathbb{F} _ 3$`-only `5 -> 4`, `$\mathbb{F} _ 3$` driver, exact-`$\mathbb{Z}$` `$\pm 2$` core target SAT + range-bound UNSAT.
   - **30-Second Offline `CaDiCaL 2.1.2` Probe on Round-3.5 Champions (`--max-wall-ms 10000 --conflict-limit 20000 --max-candidates 400 --max-core-vol 216` each):**
     - `r35z_t2_z_r39.txt` (`<3,4,4>`, exact `$\mathbb{Z}$`, `$\max|c|=2$`, rank `39`): `184` candidates, `79` pruned by unfolding rank, `28` `CaDiCaL` queries (`18` proved locally irreducible `UNSAT`, `10` conflict-capped `UNKNOWN`, `0` drops).
     - `r35z_t2_f3_r39.txt` (`<3,4,4>`, exact `$\mathbb{F} _ 3$`, rank `39`): `227` candidates, `138` pruned by unfolding rank, `19` `CaDiCaL` queries (`4` `UNSAT`, `15` `UNKNOWN`, `0` drops).
     - `r35z_t1_z_r30.txt` (`<3,3,4>`, exact `$\mathbb{Z}$`, rank `30`): `142` candidates, `63` pruned by unfolding rank, `27` `CaDiCaL` queries (`15` `UNSAT`, `12` `UNKNOWN`, `0` drops).
     - Combined: `74` exact `CaDiCaL` queries (`37` `UNSAT`, `37` `UNKNOWN`, `0` immediate drops — confirming local subset rigidity of the Round-3.5 champions under small-subset `k <= 7` ternary substitution and motivating Round-4 deeper `+2/+3` GPU tunneling + `SL`-swap diversification to enter new flip-graph basins).
   - `cert_r3_z.py --self-test`: **`PASS` (`12/12` checks)** including normalized `slab_name`/`slab_path` == `slab_name`/`slab_path`, `R3ZTNSR2` dual-CCX `C99 == Rust` verification, `$3$`-adic Hensel lift, and end-to-end `CaDiCaL` SAT local rank drop (`9 -> 8`) inside `certify_final_champions`.

9. **Stop & Escalation Conditions:**
   - Stop immediately on any HIP/runtime error, kernel `error_code != 0`, `GPU != CPU` replay mismatch, `.r2q` BLAKE3 mismatch, HSACO ISA/VGPR/scratch violation, tensor verification error, cross-mode seed flag mismatch (`R3Z_ERR_BAD_CONST`), or opposite-CCX `C99 != Rust` disagreement.

---

## 2. Paper Inputs

- **STRASSEN-1969:** V. Strassen (1969), *Gaussian elimination is not optimal*, Numer. Math. 13, 354–356 (`$\langle 2,2,2 \rangle = 7$`, `$\langle 4,4,4 \rangle \le 49$` over `$\mathbb{Z}$`).
- **WINOGRAD-1971:** S. Winograd (1971), *On multiplication of `$2 \times 2$` matrices*, Linear Algebra Appl. 4, 381–388 (15-addition `$\{-1, 0, +1\}$` variant of `$\langle 2,2,2 \rangle = 7$`).
- **HK-1971:** J. E. Hopcroft, L. R. Kerr (1971), *On minimizing the number of multiplications necessary for matrix multiplication*, SIAM J. Appl. Math. 20(1), 30–36 (`$\langle 2,3,3 \rangle = 15$` over `$\mathbb{Z}$`).
- **LADERMAN-1976:** J. D. Laderman (1976), *A noncommutative algorithm for multiplying `$3 \times 3$` matrices using 23 multiplications*, Bull. AMS 82(1), 126–128 (`$\langle 3,3,3 \rangle \le 23$` over `$\{-1, 0, +1\}$`).
- **SMIRNOV-2013:** A. V. Smirnov (2013), *The bilinear complexity and practical algorithms for matrix multiplication*, Comput. Math. Math. Phys. 53, 1781–1795 (`$\langle 3,3,4 \rangle \le 29$`, `$\langle 3,4,4 \rangle \le 38$`).
- **ALPHATENSOR-2022:** A. Fawzi et al. (2022), *Discovering faster matrix multiplication algorithms with reinforcement learning*, Nature 610, 47–53 (`$\langle 4,4,4 \rangle \le 47$` over `$\mathbb{F} _ 2$`, does not lift to `$\mathbb{Z}$`).
- **KM-2023:** M. Kauers, J. Moosbauer (2023), *Flip graphs for matrix multiplication*, ISSAC 2023, 381–388.
- **KMP-2025:** M. Kauers, J. Moosbauer, M. Poole (2025) & A. Novikov et al. (2025, AlphaEvolve), *$\langle 4,4,4 \rangle \le 48$ over `$\mathbb{C}$` (`1/2` / complex entries)*, leaving `$\langle 4,4,4 \rangle \le 48$` over `$\mathbb{Z}$` open.
- **BIERE-2024:** A. Biere et al. (2024), *CaDiCaL 2.0*, CAV 2024 (`CaDiCaL 2.1.2` CDCL SAT solver used for exact local `$k \to k - 1$` bilinear tensor rank reduction).
