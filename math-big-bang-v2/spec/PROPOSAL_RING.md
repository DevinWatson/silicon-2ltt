# `PROPOSAL_RING.md` — Double-Buffered VRAM Proposal Ring & L2 `AISlot` Mirror Contract (v3.3)

**Status:** FROZEN FOR PHASE 2B (`math-big-bang-v2`, Clean-Sheet Master Plan v3.3)
**Consumers:** `kernels/bb3_genesis.hip`, `kernels/gpu_bridge.py`, `proposers/proposer_v0.py`, `atlas/atlas_store.py`, `run_bb3_genesis.py`
**Hard Laws:** Zero floats on the Cert/Replay Plane. All structures are strictly little-endian, 64-byte aligned, content-addressed via `BLAKE3-256`, and synchronized strictly across `hipGraphLaunch` host fences at Ring-2 epoch boundaries. Ring-1 `TentativeProved` objects NEVER enter `AISlot`.

---

## 1. `ProposalSlot` Binary ABI (`64 B`, `alignas(64)`)

Each online proposal submitted by `Proposer v0` (Phase 2B) or the `INT8` WMMA Proposer (Phase 3A) occupies exactly **64 bytes** (`struct` format `"<QQIBBBBIIQQIIQ"`):

| Offset | Size | Type | Field | Semantics |
| :-: | :-: | :--- | :--- | :--- |
| `0` | `8` | `u64` | `proposal_id` | Monotonic logical work/proposal identifier (`work_id`) |
| `8` | `8` | `u64` | `parent_slot_hash` | First 8 bytes LE of parent `AISlot.canon_class_cid` (`0` = pure blind) |
| `16` | `4` | `u32` | `epoch` | Discovery epoch index $e$ |
| `20` | `1` | `u8` | `family_id` | `0=TypedStruct`, `1=TRACE`, `2=CA_LOCAL`, `3=INET_LOCAL`, `4=PL_DYADIC` |
| `21` | `1` | `u8` | `stratum` | `0..3` (`S0..S3`) |
| `22` | `1` | `u8` | `op_mode` | `0=BLIND_GEN`, `1=MUTATE_PARAM`, `2=COMPOSE`, `3=CROSSOVER`, `4=CEGAR_REFINE` |
| `23` | `1` | `u8` | `flags` | Bit `0`: `PREFER_REVERSIBLE`; Bit `1`: `PREFER_PARTIAL`; Bit `2`: `LSB_ELSE_MSB`; Bit `3`: `ENABLE_GPSYNC_T2`; Bits `4..7`: `0` |
| `24` | `4` | `u32` | `def_mask` | Partial-operator `DefMask` guard bitmask |
| `28` | `4` | `u32` | `param_shape` | Packed `[sorts/k_in:8 | ops/k_out:8 | carrier_n/Q:8 | aux_dim:8]` |
| `32` | `8` | `u64` | `seed_mix` | Pure-integer proposer mutation salt (`0` in pure blind mode) |
| `40` | `8` | `u64` | `target_anchor_mask` | Optional 64-bit `AnchorBits` band-0 focus mask (`0` = unconstrained) |
| `48` | `4` | `u32` | `priority_q10` | Integer `q10` proposer priority (`0..1048576`) |
| `52` | `4` | `u32` | `budget_steps` | Maximum construction/rollout budget ($\le 256$) |
| `56` | `8` | `u64` | `reserved` | Must be `0` |

---

## 2. 64 B-Aligned VRAM `ProposalArena` & Host-Fenced Double-Buffered `ProposalBatchCID`

To prevent CPU/GPU read-write races and guarantee bit-exact replay provenance across `hipGraphLaunch` executions:

1. **Double-Buffered VRAM Arena (`buf[0]`, `buf[1]`):**
   - `ProposalArena` allocates two disjoint 64 B-aligned VRAM rings (`buf_idx = epoch & 1`), each sized to `MAX_PROPOSALS_PER_BATCH * 64 B` (default `65,536 * 64 B = 4 MiB` per buffer, `8 MiB` total — well within the `6 GiB` per-slot VRAM pool ceiling enforced by `gpu_runtime.VramPoolTracker`).
   - While GPU executes a captured `hipGraphLaunch` reading `buf[k & 1]`, the host may assemble the next batch strictly in host staging memory and upload to `buf[(k + 1) & 1]` ONLY after the prior fence on `buf[(k + 1) & 1]` has completed (`hipStreamSynchronize`).
2. **`ProposalBatchHeader` (`64 B`, `alignas(64)`, `"<8sQII32sQ"`):**
   | Offset | Size | Type | Field | Semantics |
   | :-: | :-: | :--- | :--- | :--- |
   | `0` | `8` | `u8[8]` | `magic` | `b"PRING3\x01\x00"` |
   | `8` | `8` | `u64` | `batch_epoch` | Epoch $e$ owning this proposal batch |
   | `16` | `4` | `u32` | `slot_count` | Number of valid `ProposalSlot` records in payload |
   | `20` | `4` | `u32` | `buffer_idx` | `0` or `1` (active double-buffer half) |
   | `24` | `32` | `u8[32]` | `batch_cid` | `ProposalBatchCID` (see below) |
   | `56` | `8` | `u64` | `fence_seq` | Monotonic host-fenced sequence counter |
3. **Content-Addressed `ProposalBatchCID`:**
   ```math
   \mathrm{ProposalBatchCID} = \mathrm{BLAKE3 _ {derive}}(\text{"SG3:PROPOSAL\_BATCH"}, \mathrm{header}[0..24] \,\|\, \mathrm{slots}[0 .. 64 \cdot \mathrm{slot\_count}])
   ```
   Every `.mtraj` trajectory record embeds its originating `ProposalBatchCID` (`spec/MTRAJ-v1.md`) so every candidate and negative action is cryptographically linked back to the exact proposal batch that produced it.

---

## 3. `AISlot` L2-Resident Atlas Mirror (`256 B x 16,384 = 4 MiB`)

The GPU discovery engine reads Ring-2-admitted Atlas context solely through a fixed-size, L2-resident table of **`16,384` `AISlot` records (`4,194,304 B = 4 MiB`)**, fitting comfortably inside the RX 7900 XTX (`gfx1100`) `6 MiB` L2 cache.

### 3.1 `AISlot` Binary Layout (`256 B`, Little-Endian, `alignas(64)`)

Struct pack format: `"<32s16QQQIIIIIIIIHHHH32sQ"`.

| Offset | Size | Type | Field | Semantics |
| :-: | :-: | :--- | :--- | :--- |
| `0` | `32` | `u8[32]` | `canon_class_cid` | Ring-2 admitted `CanonClassCID` (`32 x 0x00` if vacant) |
| `32` | `128` | `u64[16]` | `semsig` | Full 1024-bit `SemSig-v3` (`AnchorBits[0..7] || DynamicBits[8..15]`) |
| `160` | `8` | `u64` | `anchor_lsh64` | 64-bit folded `AnchorBits` LSH |
| `168` | `8` | `u64` | `canon_key` | 64-bit canonical structural key (`CanonIndexKey[0..8]` LE) |
| `176` | `4` | `u32` | `admitted_epoch` | Ring-2 commit epoch $e$ |
| `180` | `4` | `u32` | `eff_depth_q10` | Post-shrinker `EffDepth` (`q10`) |
| `184` | `4` | `u32` | `bridge_flow_q10` | Bi-interp-quotiented `Bridge_Flow` (`q10`) |
| `188` | `4` | `u32` | `mdl_gain_q10` | Admitted `DeltaMDL` gain (`q10`) |
| `192` | `4` | `u32` | `sat_popcount` | `popcount(semsig[0..15])` (`>= 64` for admitted theories) |
| `196` | `4` | `u32` | `def_mask` | Partial-operator `DefMask` |
| `200` | `4` | `u32` | `param_shape` | Packed `[sorts/k_in:8 | ops/k_out:8 | carrier_n/Q:8 | aux_dim:8]` |
| `204` | `4` | `u32` | `dyn_desc` | Packed `[sym_bin:8 | orbit_class:8 | quotient_id:8 | gate_t_flags:8]` |
| `208` | `2` | `u16` | `family_id` | `0..4` |
| `210` | `2` | `u16` | `archive_flags` | Bit `0`: `ARCHIVE_S`; Bit `1`: `ARCHIVE_T`; Bit `2`: `ARCHIVE_P`; Bit `3`: `HAS_MODEL_GE2`; Bit `4`: `RING2_VERIFIED`; Bit `5`: `OCCUPIED` |
| `212` | `2` | `u16` | `deg_in` | Clamped `P1` in-degree ($\le 64$) |
| `214` | `2` | `u16` | `deg_out` | Clamped `P1` out-degree ($\le 64$) |
| `216` | `32` | `u8[32]` | `compact_payload` | Compact 32-byte structural prefix for direct GPU mutation |
| `248` | `8` | `u64` | `slot_checksum64` | `BLAKE3_u64("SG3:AISLOT", bytes[0..248])` |

### 3.2 `hipGraphLaunch` Fence & Rollback Invariance Protocol
1. `AISlot` VRAM updates occur **exclusively** between `hipGraphLaunch` fence boundaries (after `hipStreamSynchronize` confirms zero in-flight kernels and Ring-2 WAL commit for Epoch $e$ has flushed).
2. Slot assignment is deterministic: occupied `AISlot`s are exported from Atlas `Z1` Realm Clusters sorted ascending by `(canon_class_cid)` and truncated/padded to `16,384` slots (`4 MiB`), with digest:
   ```math
   H _ {\mathrm{AISlot}}(e) = \mathrm{BLAKE3 _ {derive}}(\text{"ATLAS3:AISLOT"}, \mathrm{aislot\_image}[0 .. 4194304])
   ```
   matching `ATLAS-v3.md` §1 and §7.2 rollback invariance checks.
3. On `siv3 rollback --epoch e`, the host reloads the exact Epoch-$e$ `AISlot` image into VRAM before issuing the next `hipGraphLaunch`.
