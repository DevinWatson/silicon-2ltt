# Mechanism Card — Round-4 Slot-0 90%-Duty-Cycle `$\mathbb{F} _ 2$` Matrix-Multiplication Tensor-Rank Open World-Record Harvester (`hunts_r3/tensor_f2`)

> [!IMPORTANT]
> **Explicit Scope & Mathematical Honesty Disclaimer (`AGENTS.md`):**
> Every bilinear matrix-multiplication scheme mined and certified in `hunts_r3/tensor_f2` holds **strictly** for the exact finite shape `$\langle n, m, p \rangle$` over the finite field `$\mathbb{F} _ 2$`. A low-rank decomposition over `$\mathbb{F} _ 2$` does **not** automatically lift to `$\mathbb{Z}$`, `$\mathbb{Q}$`, or `$\mathbb{R}$` (for example, `$\langle 4,4,4 \rangle$` has rank `47` over `$\mathbb{F} _ 2$` via AlphaTensor while rank `<= 48` over `$\mathbb{Z}$` remains open; Strassen gives `49`). Finite-shape matrix-multiplication rank improvements say nothing beyond the exact bilinear tensor identity formally verified on all basis matrix pairs `$(E _ {i, k _ 1}, E _ {k _ 2, j})$`. GPU search and SAT sub-tensor search are strictly pure-integer exploration and never certify a theorem on their own; every reported witness is independently reconstructed on CPU, verified over all `$(nm)(mp)$` basis pairs with `0` errors, exported as a human-readable bilinear `.txt` formula, and compiled into a standalone Module-A `SilVM-0` `.slab` certificate dual-verified on opposite AMD L3 CCXs (`siv3_check_gcc_o2.exe == siv3.exe`, fresh 128-bit CSPRNG `--nonce`, `axiom_mask = 0x0000`, `caps = 0`, `0` dead slices, `0` undischarged `hstep`).

---

## 1. Mechanism Card v1 Fields (Pre-Compute Registration)

1. **Mechanism ID & Owner:**
   - `HUNT-R4-S0-TENSOR-F2-20261124` (`r4-tensor-f2-z`).
   - Exclusive source directory: `c:\Users\devin\Desktop\math\math-big-bang-v2\hunts_r3\tensor_f2\`.
   - Heavy binary/const/queue/cert directory: `E:\math-big-bang-v2\hunts_r3\` (`hsaco/r3_tensor_f2.hsaco`, `const/r3_tensor_f2_const.bin`, `queue/tensor_f2/*.r2q`, `cert/tensor_f2/`).
   - Shared frozen host driver & ABI contract: `E:\math-big-bang-v2\hunts_r2\bin\r2_harvester.exe` via frozen `R2_ABI_V1` (`hunts_r2/native/r2_abi.h`, `R2_ABI_MAGIC = 0x3156494241325200ULL`, `hunt_id = 1`, Slot 0).
2. **Target Mathematical Objects, Round-3.5 Champion Re-Seeding & Pinned 2025/2026 `$\mathbb{F} _ 2$` World-Record Benchmarks:**
   Every target shape `$\langle n, m, p \rangle$` represents the exact matrix-multiplication tensor `$T _ {\langle n, m, p \rangle} \in \mathbb{F} _ 2^{nm} \otimes \mathbb{F} _ 2^{mp} \otimes \mathbb{F} _ 2^{np}$` with all three factor dimensions `$\le 25$` so every factor vector `$(u _ l, v _ l, w _ l)$` fits cleanly in one `uint32_t` (`MAX_RANK = 128`). Walkers are allocated across shapes using the Round-4 16-slot weighted nibble schedule `0x5432543276543210ULL` (`12/16 = 75%` concentrated on the four WR-adjacent targets `$\langle 3,4,4 \rangle$`, `$\langle 4,4,4 \rangle$`, `$\langle 3,4,5 \rangle$`, `$\langle 4,4,5 \rangle$`, while mapping `walker_idx = 0..7 -> tidx = 0..7` 1-to-1 for guaranteed `8/8` batch-1 baseline certification):

   | `tidx` | Shape `$\langle n, m, p \rangle$` | Dims `(a, b, c)` | Walker Weight | Round-4 Seed Ranks `[S0, S1, S2, S3]` | Pinned 2025/2026 `$\mathbb{F} _ 2$` Record | Record Source | Hunt Target |
   |---:|---|---|---:|---|---:|---|---:|
   | `0` | `$\langle 3,3,3 \rangle$` | `(9, 9, 9)` | `1/16` | `[23, 23, 23, 27]` (Laderman + R3.5 Camp A/B r23) | `23` | Laderman 1976 (`$\mathbb{F} _ 2$`: `23`, `< 23` open) | `<= 22` |
   | `1` | `$\langle 3,3,4 \rangle$` | `(9, 12, 12)` | `1/16` | `[29, 29, 29, 36]` (R3.5 Camp A/B WR-29) | `29` | Smirnov / Kauers–Moosbauer (`29`) | `<= 28` |
   | `2` | `$\langle 3,4,4 \rangle$` | `(12, 16, 12)` | `3/16` | `[39, 39, 39, 48]` (R3.5 r39 + transposed/GL-sheared) | `38` | Kauers–Moosbauer (`38`) | `<= 37` |
   | `3` | `$\langle 4,4,4 \rangle$` | `(16, 16, 16)` | `3/16` | `[49, 50, 49, 64]` (Strassen + non-Strassen + GL/transposed) | `47` | AlphaTensor 2022 (`47` over `$\mathbb{F} _ 2$`) | `<= 46` |
   | `4` | `$\langle 3,4,5 \rangle$` | `(12, 20, 15)` | `3/16` | `[48, 48, 48, 60]` (R3.5 Camp A/B distinct r48!) | `47` | Kauers–Moosbauer (`47`) | `<= 46` |
   | `5` | `$\langle 4,4,5 \rangle$` | `(16, 20, 20)` | `3/16` | `[63, 63, 63, 80]` (R3.5 Camp A/B distinct r63!) | `60` | Kauers–Moosbauer (`60`) | `<= 59` |
   | `6` | `$\langle 4,5,5 \rangle$` | `(20, 25, 20)` | `1/16` | `[81, 83, 81, 100]` (Uneven-Strassen 81 + R3.5-445-lifted 83) | `76` | Kauers–Moosbauer / Moosbauer–Poole (`76`) | `<= 75` |
   | `7` | `$\langle 5,5,5 \rangle$` | `(25, 25, 25)` | `1/16` | `[101, 106, 101, 125]` | `93` | Moosbauer–Poole 2025 (`93` over `$\mathbb{F} _ 2$`) | `<= 92` |

   - **Round-4 Wave32 GPU Search & Hybrid Pure-Integer `CaDiCaL 2.1.2` Local SAT Rank-Reduction:**
     1. **Unbiased 8-Probe Weight-Capped Flip + Cooldown-Gated 1-Step Lookahead (`$r \to r$` or `$r \to r - 1$`):** Across all 32 lanes via `__builtin_amdgcn_ballot_w32`, scans 8 randomized-stride candidate pivots, prioritizing direct equal-pair merges, cooldown-gated 1-step reduction lookahead, and sparsity-preserving flips (`w_cap in {2, 3, 32, 32}`).
     2. **6-Chain Cascading Collinear `merge` & Zero-Deletion (`$r \to r - 1$` .. `$r - 6$`):** Immediately deletes any zero factor and merges any collinear pair sharing two identical factors via `warp_drain_reduce_queue`.
     3. **Round-4 Deeper `+2 / +3 / +4` Tunneling Chains + Pre/Post `GL`-Shear / Cyclic-Transpose Kicks (`slack_lim <= best_rank + 5`, capped at `R3_F2_MAX_RANK - 1 = 127`):** Expands `max_slack in {2, 3, 4, 5}` (`(walker_mode >> 1) & 3`) and drives chained `+2`, `+3`, and `+4` mixtures of XOR-closure `plus`, min-Hamming `plus`, and partner-guided `split`+flip jumps, bracketed by pre-kick (50% on `+3/+4`, 25% on `+1/+2`) and post-kick (25% on `+3/+4`) exact `$\mathrm{GL}(n, \mathbb{F} _ 2) \times \mathrm{GL}(m, \mathbb{F} _ 2) \times \mathrm{GL}(p, \mathbb{F} _ 2)$` elementary shear conjugations / square cyclic-transposes, with depth-scaled mixing cooldown `tunnel_cool in {0..48}` before lookahead re-engages!
     4. **Guaranteed `8/8` Batch-1 Baseline Coverage (`t0..t7`):** On `batch_seq == 1` (`aux_flags & 0x10 == 0`), walkers `0..7` (mapped 1-to-1 onto `tidx = 0..7` at `sidx = 0`) snapshot and emit their verified `S0` baseline (automatically upgraded if they drop strictly lower during batch 1), guaranteeing `8/8` shapes (`t0..t7`, including `$\langle 4,5,5 \rangle$` and `$\langle 5,5,5 \rangle$`) appear in `best_by_shape` and graduate to dual-CCX `.slab` certificates (`35` total baseline records in batch 1).
     5. **Hybrid Pure-Integer `CaDiCaL 2.1.2` Local Sub-Tensor Rank-Reduction (`sat_local_reduce_f2.py` wired into `cert_r3_f2.py`):** During `certify_final_champions()`, selects tightly coupled `k`-triple subsets (`k = 4..8`) via GF(2) RREF linear-span closure + support overlap, compresses each residual sub-tensor `T_sub` onto its exact minimal 3-way matricization subspaces `(r_A, r_B, r_C)` (instant linear-algebra prune whenever `max(r_A, r_B, r_C) >= k`, instant direct collapse when any axis `<= 1`), encodes rank `k - 1` into pure-integer DIMACS Tseitin CNF (factored 2-way `P[l,a,b]` / `Q[l,a,b,c]`, 3/4-var XOR parity chains, non-empty basis coverage, and `(f2, f1)` lexicographic permutation symmetry breaking), and runs bounded `CaDiCaL 2.1.2` (`-q -c <budget>` via stdin). Every `SAT` reduction is lifted back via the exact RREF bases, spliced, simplified, exhaustively verified `verify_gf2_mm == 0`, exported as `.txt`, and immediately dual-CCX `.slab`-certified!
3. **Named Finite Objects & Persistent Memory Architecture:**
   - **Compiled Kernel:** `E:\math-big-bang-v2\hunts_r3\hsaco\r3_tensor_f2.hsaco` (`55,376 B`, `blake3 = 4033549524f63119d36f461c4f5763d08a209160693f1a10f8725473476facdf`, `gfx1100`, Wave32, `0` AMDGCN FP instructions, `0` `v_div`, `0` scratch/spills, `r2_init_state`: `VGPR = 40`, `SGPR = 32`, `LDS = 448 B`; `r2_step_batch`: `VGPR = 87 <= 128`, `SGPR = 68`, `LDS = 14,336 B <= 32,768 B`, `0` `verify_v3.inspect_hsaco_file` violations).
   - **Constant Buffer:** `E:\math-big-bang-v2\hunts_r3\const\r3_tensor_f2_const.bin` (`51,776 B`, `blake3 = 6631bb34284ccf3e01a8aa7f41394079b555683f2976b2f30fb9f7b9a93f2b5d`) generated by `build_const_r3_f2.py`, holding `32` verified (`0` GF(2) basis-pair errors) seeds across all `8` shapes directly re-seeded from Round-3.5 Camp A & Camp B champions (`<3,3,4>` r29, `<3,4,4>` r39, `<3,4,5>` r48, `<4,4,5>` r63) plus diverse transposed/`GL`-sheared non-Strassen bases and universal schoolbook calibration (`seed_idx = 3`).
   - **Persistent Arena & `arena_mb = 1536` Compatibility:** `4,096 B` global header (`best_even/odd[8]` + `champ_even/odd[64]` + stream-local `bank_seq[2]` ping-pong stamps) + `4,096 B` per persistent walker slot. At `arena_mb = 1536` (`1,610,612,736 B` per stream), holds `393,215` persistent walkers per stream (`786,430` across 2 async streams); scales seamlessly to any `arena_mb >= 1`.
4. **Bit-Exact Replay & Exact Multi-Chunk Witness Packing (`R2_ABI_V1` Unchanged):**
   - `replay_r3_f2.py` mirrors `r2_init_state` and `r2_step_batch` (including batch-1 `8/8` baseline emission, `+2/+3/+4` tunneling chains, pre/post `GL`-shear/cyclic-transpose kicks, and stream-local ping-pong champion beam) 100% bit-for-bit.
   - Multi-chunk packing (`n_chunks = ceil(rank / 14)`, `14` exact `(U, V, W)` triples per `R2CandidateRecord`) reassembles and verifies any rank `<= 128` in `< 0.5 ms` with zero trajectory replay.
5. **Post-Drain Global-Champion SAT Polishing & `.slab` Certification (`cert_r3_f2.py`):**
   - Preserves all P1 #2 (7/7 cryptographic binding: `run_id`, `hsaco_blake3`, `batches_verified`, `total_evals_verified`, `total_records_verified`, `verified_digest_xor_lo/hi`, mixed-HSACO fail-closed) and P2 #3 (`acked_batches.json` same-`run_id` guard, `--keep-processed` idempotency, 40x25ms pure-integer Win32 `Sleep` retries).
   - Populates BOTH `slab_name`/`slab_path` AND `slab_name`/`slab_path` on every `best_by_shape` entry.
   - Runs bounded `CaDiCaL 2.1.2` local rank-reduction on every global champion inside `certify_final_champions()`, upgrading `.txt` and compiling dual-CCX `C99 == Rust` `.slab` certificates (`axiom_mask = 0x0000`, `caps = 0`, negative canary, 1-bit Zone-A tamper rejection) for `100%` of shapes (`8/8`).
6. **Self-Verification & Offline SAT Probe Results:**
   - `sat_local_reduce_f2.py --self-test`: `PASS` (`4/4`: `<2,2,2>` schoolbook `8 -> 7` Strassen discovered purely by `CaDiCaL`, `<2,2,2>` rank-5 `UNSAT` soundness, synthetic non-trivial `5 -> 4` sub-tensor `SAT`, and full pure-SAT driver on `<3,3,3>` schoolbook dropping `27 -> 24` with `3` consecutive `SAT` hits and `0` flips!).
   - Bounded offline probes on Round-3.5 champions (`<3,4,5>` r48 Camp A/B, `<3,4,4>` r39, `<4,4,5>` r63 Camp A/B): `608` total compressed sub-tensors checked across single-pass + multi-pass flip-diversified runs (`410 UNSAT`, `198 UNKNOWN`, `0` drops at `k <= 8` on those pre-stripped R3.5 vertices), confirming that GPU `+3/+4` barrier tunneling to new basins is needed alongside SAT local polishing.
   - `replay_r3_f2.py --cpu-self-test`: `PASS` (`8/8` shapes covered in batch 1 with `35` records, `0` verification errors, `max_plus_done_norm = 58`, `arena_1536mb_walkers_per_stream = 393,215`).
   - `cert_r3_f2.py --self-test`: `PASS` (all regression tests + end-to-end `CaDiCaL` `27 -> <= 26` `.slab` reduction test + `8/8` shape batch-1 dual-CCX certification test).
7. **Zero-Float & Repository Hygiene Contract:**
   - Strictly ZERO floats (`float`/`double`), ZERO `/` float division, ZERO dynamic/negative `**`/`pow`, ZERO `time.perf_counter()`, ZERO `scipy`/`numpy`, ZERO `__pycache__`, `0` violations across `verify_v3.scan_python_file`, `verify_v3.scan_c_or_hip_file`, `verify_v3.scan_markdown_file`, and `verify_v3.inspect_hsaco_file`.
8. **Target Metrics & Pre-Flight Acceptance Criteria:**
   - `r3_tensor_f2.hsaco`: `0` FP, `0` `v_div`, `0` scratch/spills, `VGPR = 87 <= 128`, `LDS = 14,336 B <= 32,768 B`, `Wave32`.
   - `best_by_shape`: `8/8` shapes certified (`all_best_shapes_certified == true`, `all_slabs_dual_ccx_ok == true`).
9. **Stop & Escalation Conditions:**
   - Stop immediately on any HIP/runtime error, kernel `error_code != 0`, `GPU != CPU` replay mismatch, `.r2q` BLAKE3 mismatch, non-zero `$\mathbb{F} _ 2$` tensor error, AMDGCN ISA/VGPR/scratch violation, or opposite-CCX `C99 != Rust` disagreement. Never alter Windows TDR, driver, power, or display settings.

---

## 2. Paper Inputs

- **STRASSEN-1969:** V. Strassen (1969), *Gaussian elimination is not optimal*, Numer. Math. 13, 354-356.
- **LADERMAN-1976:** J. D. Laderman (1976), *A noncommutative algorithm for multiplying `$3 \times 3$` matrices using 23 multiplications*, Bull. AMS 82(1), 126-128.
- **SMIRNOV-2013:** A. V. Smirnov (2013), *The bilinear complexity and practical algorithms for matrix multiplication*, Comput. Math. Math. Phys. 53(12), 1781-1795.
- **ALPHATENSOR-2022:** A. Fawzi et al. (2022), *Discovering faster matrix multiplication algorithms with reinforcement learning*, Nature 610, 47-53 (`$\langle 4,4,4 \rangle$` rank `47` over `$\mathbb{F} _ 2$`).
- **KM-2023:** M. Kauers, J. Moosbauer (2023), *Flip graphs for matrix multiplication*, ISSAC 2023, 381-388.
- **KM-2025:** M. Kauers, J. Moosbauer (2025), *Some new algorithms for matrix multiplication over `$\mathbb{F} _ 2$`*, flip-graph + `plus` search.
- **MP-2025:** J. Moosbauer, M. Poole (2025), *Flip graphs with reductions and `plus` transitions for `$\langle 5,5,5 \rangle$`* (`$\mathbb{F} _ 2$` rank `93`).
- **CADICAL-2024:** A. Biere et al. (2024), *CaDiCaL 2.1.2*, CDCL SAT solver (pure-integer DIMACS CNF).
