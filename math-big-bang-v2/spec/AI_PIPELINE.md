# `AI_PIPELINE.md` — Pure-Silicon Phase-3A `INT8` WMMA Proposer, `.mweights` Schema, External-Proposer Port & Sleep/Consolidation Specification (v3.4)

**Status:** ACTIVE FOR PHASE 3 WAVE 1 (`math-big-bang-v2`, Clean-Sheet Master Plan v3.4)
**Owned Kernel (`E:\math-big-bang-v2\hsaco\`):** `bb3_wmma_int8.hsaco` (compiled from `kernels/bb3_wmma_int8.hip`)
**Owned Cert-Plane Module:** `proposers/wmma_proposer.py` (ZERO floats, ZERO `proposers.train` import, ZERO `atlas.posthoc_tags` import)
**Owned Offline Training Sandbox:** `proposers/train/` (strictly write-jailed to `E:\math-big-bang-v2\train_out\`)
**Hard Laws:** Floating point may suggest only inside the offline write-jailed trainer `proposers/train/`; it NEVER enters the online Cert/Discovery Plane (`proposers/wmma_proposer.py`), `kernels/bb3_wmma_int8.hip`, `.mweights` binaries, `ProposalRing`, `.slab` proofs, or receipts. Every GPU WMMA launch is 100% bit-identical to pure-integer CPU replay and chunk-invariant (`chunk = B` vs. `chunk = B // 4`).

---

## 1. `gfx1100` `INT8` WMMA Kernel Contract (`kernels/bb3_wmma_int8.hip`)

Compiled with ROCm 6.4 (`%HIP_PATH%\bin\hipcc.exe`) using exact flags:

```text
--genco --offload-arch=gfx1100 -nogpuinc -nogpulib -O3 -std=c++17 -Wall -Wextra -Werror
```

### 1.1 Mandatory AMDGCN ISA & Resource Gates (`verify_v3.inspect_hsaco_file`)
1. Disassembly (`llvm-objdump -d`) MUST emit genuine `v_wmma_i32_16x16x16_iu8` instructions via `__builtin_amdgcn_wmma_i32_16x16x16_iu8_w32`.
2. Zero violations across EVERY kernel symbol in the unbundled `hipv4-amdgcn-amd-amdhsa--gfx1100` ELF:
   - `0` `scratch_*` / `s_scratch_*`, `.private_segment_fixed_size == 0`, `.uses_dynamic_stack == false`.
   - `0` `*_bf16*`, `v_fma*`, `v_rsq*`, `v_sqrt*`, `v_log*`, `v_exp*`, `v_cmp_*_f*`, `v_*_f*`, `v_rcp_*`, `v_cvt_*_f*`, `v_div_*`.
   - `.wavefront_size == 32`, `.vgpr_count <= 96`, `.group_segment_fixed_size <= 32768`.
3. Zero hardware integer division: 1D workgroup index `wg` maps to 2D `16x16` output tiles via power-of-two bitmasking (`tile_n = wg & ((1u << tiles_n_log2) - 1u)`, `tile_m = wg >> tiles_n_log2`), exiting cleanly when `tile_n >= tiles_n || tile_m >= tiles_m`.

### 1.2 Exact Pure-Integer GEMM & `INT8_Q16` Re-Quantization Equations
Both `bb3_wmma_gemm_i8_i32` and `bb3_wmma_forward` compute row-major `A[M, K] * W[N, K]^T` over signed 8-bit operands $A _ {m,k}, W _ {n,k} \in [-128, 127]$ with arbitrary non-16 dimensions $(M, N, K)$ zero-padded cleanly out-of-bounds:

```math
\mathrm{acc} _ {m,n} = \mathrm{clamp} _ {\mathrm{i32}}\!\left(\mathrm{bias} _ n + \sum _ {k=0}^{K-1} \mathrm{int32}(A _ {m,k}) \cdot \mathrm{int32}(W _ {n,k})\right)
```

For $K \le 4096$, extrema $A _ {m,k} = W _ {n,k} = -128$ reach $+67{,}108{,}864 \ll 2^{31}-1$ (and $(-128)(127)$ reaches $-66{,}584{,}576 \gg -2^{31}$), guaranteeing exact `i32` accumulation with zero overflow corruption (`clamp = false` on `v_wmma_i32_16x16x16_iu8`).

For fused `bb3_wmma_forward` with `scale_q16` $\in [1, 2^{31}-1]$, `shift_bits` $\in [0, 31]$, `shift_i8` $\in [-128, 127]$, and `relu_flag` $\in \{0, 1\}$:

```math
v _ {m,n} = \begin{cases} \max(0, \mathrm{acc} _ {m,n}) & \text{if } \mathrm{relu\_flag} \ne 0 \\ \mathrm{acc} _ {m,n} & \text{otherwise} \end{cases}
```

```math
s = 16 + (\mathrm{shift\_bits} \ \& \ 31), \qquad q _ {m,n} = \left\lfloor \frac{v _ {m,n} \cdot \mathrm{scale\_q16} + 2^{s-1}}{2^s} \right\rfloor + \mathrm{shift\_i8}
```

```math
\mathrm{out\_i8} _ {m,n} = \mathrm{clamp} _ {[-128, 127]}(q _ {m,n})
```

The floor division by $2^s$ is computed via exact UB-free `floor_rshift_i64` (matching Python integer `>>` bit-for-bit across all negative and positive 64-bit intermediates), with $|v _ {m,n} \cdot \mathrm{scale\_q16}| \le 2^{31}(2^{31}-1) < 2^{62}$, eliminating all `i64` overflow hazard.

---

## 2. Frozen `.mweights` Binary Schema (`MWT3` `INT8_Q16`)

Validated mechanically by `verify_v3.validate_mweights_binary` and `proposers/wmma_proposer.py`. All multi-byte fields are strictly little-endian.

### 2.1 File Header (`64 B`, offset `0..64`)

| Offset | Size | Type | Field | Contract |
| :-: | :-: | :--- | :--- | :--- |
| `0` | `8` | `u8[8]` | `magic` | Must equal `b"MWT3\x01\x00\x00\x00"` |
| `8` | `4` | `u32` | `tensor_count` | Number of `64 B` tensor descriptors (`> 0`) |
| `12` | `4` | `u32` | `flags` | Bit `0`: `0 = PROVER`, `1 = FALSIFIER`; Bits `8..15`: arch version (`1`) |
| `16` | `8` | `u64` | `payload_bytes` | Exact byte length of payload section; file len MUST equal `64 + 64 * tensor_count + payload_bytes` |
| `24` | `8` | `u64` | `total_params` | Total trainable integer parameter count (Phase 3A requires `>= 2,000,000`) |
| `32` | `32` | `u8[32]` | `weights_body_cid` | `BLAKE3_derive("SG3:MWEIGHTS_BODY", header[0..32] \|\| descriptors \|\| payload)` |

### 2.2 Tensor Descriptor (`64 B` each, offset `64 + 64 * idx`)

| Offset | Size | Type | Field | Contract |
| :-: | :-: | :--- | :--- | :--- |
| `0` | `4` | `u32` | `scale_q16` | Positive Q16 requantization multiplier (`1 <= scale_q16 <= 0x7FFFFFFF`) |
| `4` | `1` | `u8` | `quant_fmt` | Must equal `1` (`INT8_Q16`) |
| `5` | `1` | `u8` | `shift_bits` | Additional right-shift bits (`0..31`, total shift `16 + shift_bits`) |
| `6` | `1` | `i8` | `shift_i8` | Signed 8-bit zero-point / shift offset (`-128..127`) |
| `7` | `1` | `u8` | `act_kind` | `0 = LINEAR_I8`, `1 = RELU_I8`, `2 = BIAS_I32` |
| `8` | `4` | `u32` | `rows` | Output dimension $N$ |
| `12` | `4` | `u32` | `cols` | Input dimension $K$ (`1` for bias tensors) |
| `16` | `8` | `u64` | `data_offset` | 64-byte aligned offset inside payload (`data_offset + data_bytes <= payload_bytes`) |
| `24` | `8` | `u64` | `data_bytes` | Exact tensor payload size (`rows * cols` for `i8`, `rows * 4` for `i32` bias) |
| `32` | `32` | `u8[32]` | `name_utf8` | NUL-padded ASCII tensor name (e.g., `fc0.weight`, `fc0.bias`, ...) |

### 2.3 Canonical Phase-3A `2.2M`-Parameter Architecture
Both `prover_wmma_v1.mweights` and `falsifier_wmma_v1.mweights` instantiate a 4-layer `INT8_Q16` MLP (`64 -> 1024 -> 1024 -> 1024 -> 32`):
- `fc0`: `1024 x 64` `i8` (`65,536`) + `1024` `i32` bias, `RELU_I8`
- `fc1`: `1024 x 1024` `i8` (`1,048,576`) + `1024` `i32` bias, `RELU_I8`
- `fc2`: `1024 x 1024` `i8` (`1,048,576`) + `1024` `i32` bias, `RELU_I8`
- `fc3`: `32 x 1024` `i8` (`32,768`) + `32` `i32` bias, `LINEAR_I8` (also reads exact `i32` logits)
- **Total parameters per model:** `2,198,560` (`>= 2,000,000` gate), `~2.21 MiB` on disk (`E:\math-big-bang-v2\train_out\`), well under `6 GiB` VRAM per slot.

---

## 3. Online `WMMAProposer` & `ProposalBatchCID` Pinning

`WMMAProposer` operates strictly on the Zero-Float Cert/Discovery Plane (`proposers/wmma_proposer.py`):
1. **Blind Feature Encoding (`64 x int8` per `AISlot`):** Encodes purely generic structural/dynamical fields (`family_id`, `stratum`, `mdl_gain_q10`, `bridge_flow_q10`, `eff_depth_q10`, `sat_popcount`, `SemSig-v3` lane popcounts, `anchor_lsh64` rarity, `dyn_desc`, `archive_flags`). ZERO holdout labels or syllabus tags.
2. **GPU `INT8` WMMA Evaluation:** Scores all occupied `AISlot`s through the Prover `.mweights` and Falsifier `.mweights` on `bb3_wmma_int8.hsaco` (via `gpu_runtime.HipModuleRunner` under `GpuSlotLease`, chunk-invariant `B` vs. `B // 4`).
3. **Lakatos Net Scoring:** Combines Prover predicted `DeltaMDL` value logit, Falsifier counterexample-risk penalty logit, and `anchor_lsh64` rarity bonus strictly in exact integer arithmetic (`q10`), retaining a 12.5% blind exploration floor when parents exist (and 100% blind exploration in Epoch 1 when `AISlot` is empty).
4. **Cryptographic Pinning into `ProposalBatchCID`:**
   - Every emitted `ProposalSlot.seed_mix` commits to both weight file digests via per-epoch key `epoch_pin_key = BLAKE3_u64("SG3:WMMA_SLOT", prover_b3 || falsifier_b3 || seed || epoch)` mixed per slot via `SplitMix64(epoch_pin_key ^ SplitMix64(work_id + 0x9E3779B97F4A7C15) ^ raw_mix)`.
   - The standard `ProposalBatchCID` (`PROPOSAL_RING.md` §2) hashes `header[0..24] || slots_bytes`, and `WmmaProposalBatch.pinned_batch_cid` additionally seals:
     ```math
     \mathrm{PinnedBatchCID} = \mathrm{BLAKE3 _ {derive}}(\text{"SG3:WMMA\_PROPOSAL\_BATCH"}, \mathrm{ProposalBatchCID} \,\|\, \mathrm{prover\_b3} \,\|\, \mathrm{falsifier\_b3})
     ```
   - Any 1-bit change in either `.mweights` file changes BOTH `ProposalBatchCID` and `PinnedBatchCID`.

---

## 4. External-Proposer Ingestion Port (`ExternalProposerPort`)

Provides a fail-closed, zero-float ingestion API accepting top-down mathematical sketches from external proposers into `ProposalRing` and Ring-2 certification:
1. **Strict Schema Validation:** Rejects any float value, unknown `sketch_kind`, out-of-range field (`family_id not in 0..4`, `stratum not in 0..3`, `op_mode not in 0..4`, `budget_steps not in 1..256`), or invalid `sketch_cid`.
2. **`sketch_kind = "PROPOSAL_SLOT"`:** Converts validated mutation/lemma hints into `ProposalSlot` records tagged with `BLAKE3_u64("SG3:EXT_SKETCH_MIX", sketch_cid || work_id)` inside a content-addressed `ProposalBatch` for GPU discovery evaluation.
3. **`sketch_kind = "EGRAPH_LEMMA"`:** Compiles validated equational rewrite sketches into `EGraphProblem` (`4096 B`), saturates on `bb3_egraph.hsaco` (verified bit-exact against CPU replay), extracts shortest Boruvka `EProofTape` (`DeltaMDL` shortening), compiles to Ring-2 Module-A `.slab` (`Spec_EProof` + `SilVM-0`), and verifies opposite-CCX `siv3_check_gcc_o2.exe == siv3.exe` `R _ N` parity!

---

## 5. Sleep/Consolidation Pass (Master Plan v3.4 Playbook Rule #4)

`run_sleep_consolidation_pass(...)` executes a **zero-search** anti-bloat pass (ZERO `bb3_genesis` launches, ZERO random/evolutionary exploration) exclusively over a batch of Ring-2 `.slab` proof slabs:
1. **DAG Canonicalization & Sound Proof-Term Reduction (`compress_slab_dag`):**
   - Decodes each `.slab` via `units.slir_v3.decode_slab`.
   - Applies sound proof-term reductions strictly to `body_root` (preserving `type_root` syntax and `ClaimCID` bit-for-bit!): beta-reduction of non-duplicating redexes, `fst`/`snd` projection on `pair`, `lift_lower (lift_intro ...)` cancellation, `bool_rec`/`nat_rec` constructor reduction, and canonical inline-primitive/inline-var folding (`TermRef.inline_prim`, `TermRef.inline_var`).
   - Runs bottom-up structural hash-consing deduplication (`canon_hash`-keyed DAG node sharing), unreachable dead-node pruning, and cross-item `WordSliceArena` deduplication.
2. **E-Graph Proof-Tape Shortening (`compress_eproof_batch`):**
   - Re-saturates verbose multi-step `EGraphProblem` chains through `bb3_egraph.hsaco` to extract minimal Boruvka proof-forest steps and compiles compacted `Spec_EProof` `.slab` proofs.
3. **Mandatory Ring-2 Verification & Invariant Lock:**
   - Every input and consolidated `.slab` is verified live on opposite L3 CCXs (`0x00ff` vs. `0xff00`) via `siv3_check_gcc_o2.exe == siv3.exe` with fresh CSPRNG `--nonce`.
   - Asserts `100%` identical `ClaimCID`s for every `KIND_THM` item, `total_nodes_after < total_nodes_before` (`DeltaMDL_nodes > 0`), and `total_zone_a_bytes_after <= total_zone_a_bytes_before`.
