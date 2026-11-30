# `MTRAJ-v1.md` — Trajectory Index (`.mtraj`) & Negative-Action Payload Shard (`.mpay`) Specification (v3.3)

**Status:** FROZEN FOR PHASE 2B (`math-big-bang-v2`, Clean-Sheet Master Plan v3.3)
**Storage Root (Outside Repo):** `E:\math-big-bang-v2\mtraj\`
**Hard Laws:** Zero floats in `.mtraj` headers, records, or index manifests. Fixed-width `128 B` `.mtraj` records index zstd-rotated `.mpay` negative-action shards under a strict integer byte disk quota. Offline training (`proposers/train/`, Phase 3A) reads `.mtraj`/`.mpay` strictly read-only after offline Ring-2/Atlas `DeltaMDL` join.

---

## 1. Directory & Quota Layout (`E:\math-big-bang-v2\mtraj\`)

```text
E:\math-big-bang-v2\mtraj\
  manifest.json                    # Strict zero-float shard index + quota accounting
  traj_000000.mtraj                # 128 B header + N * 128 B fixed-width records
  shard_000000.mpay                # Active uncompressed payload shard (rotated at threshold)
  shard_000000.mpay.zst            # Closed zstd-compressed payload shard
```

- **Disk Quota Enforcement:** Every writer checks `total_mtraj_bytes + next_write_bytes <= quota_bytes` (default `17,179,869,184` B = `16 GiB`, configurable via exact integer byte cap). When the cap is reached, the oldest closed `.mpay[.zst]` shard (not referenced by the active uncommitted epoch) is rotated/pruned deterministically before allocating a new shard, recording the updated live byte total in `manifest.json`.
- **Shard Rotation:** When an active `.mpay` shard exceeds `SHARD_ROTATE_BYTES` (default `67,108,864` B = `64 MiB`, configurable for tests), the writer seals the shard, compresses it with `zstd` (when host `zstandard` is available; else stores raw `.mpay` with `MPAY_ZSTD = 0`), verifies its `BLAKE3-256` digest, and advances `mpay_shard_id += 1`.

---

## 2. Frozen `.mtraj` File Header (`128 B`, Little-Endian)

Struct pack format: `"<8sIIQQQIIQ72s"`.

| Offset | Size | Type | Field | Semantics |
| :-: | :-: | :--- | :--- | :--- |
| `0` | `8` | `u8[8]` | `magic` | `b"MTRJ\x01\x00\x00\x00"` |
| `8` | `4` | `u32` | `version` | `1` |
| `12` | `4` | `u32` | `record_size` | `128` |
| `16` | `8` | `u64` | `seed_u64` | Pre-registered discovery seed |
| `24` | `8` | `u64` | `epoch_start` | Starting epoch of this `.mtraj` log |
| `32` | `8` | `u64` | `record_count` | Number of `128 B` records following header |
| `40` | `4` | `u32` | `shard_id` | Current `.mpay` shard ID |
| `44` | `4` | `u32` | `compression_kind` | `0 = raw .mpay`, `1 = zstd .mpay.zst` |
| `48` | `8` | `u64` | `quota_bytes` | Configured integer byte disk quota |
| `56` | `72` | `u8[72]` | `reserved` | Zero-filled (`72 x 0x00`) |

---

## 3. Frozen `.mtraj` Record Layout (`128 B`, Little-Endian)

Struct pack format: `"<QQII32s32sQIIiHBBQQ"`.

| Offset | Size | Type | Field | Semantics |
| :-: | :-: | :--- | :--- | :--- |
| `0` | `8` | `u64` | `traj_seq` | Monotonic trajectory sequence ID |
| `8` | `8` | `u64` | `seed_u64` | Discovery seed (`BENCH_V3_ALPHA_SEED` index `0..4`) |
| `16` | `4` | `u32` | `epoch` | Discovery epoch $e$ |
| `20` | `4` | `u32` | `work_id` | Logical `work_id` (`SplitMix64` origin) |
| `24` | `32` | `u8[32]` | `proposal_batch_cid` | Originating `ProposalBatchCID` (`spec/PROPOSAL_RING.md`) |
| `56` | `32` | `u8[32]` | `candidate_cid` | `BLAKE3` digest of canonical candidate / `CanonClassCID` |
| `88` | `8` | `u64` | `mpay_offset` | Byte offset inside `.mpay` shard (`0xFFFFFFFFFFFFFFFF` if no payload) |
| `96` | `4` | `u32` | `mpay_len` | Uncompressed payload length in bytes |
| `100` | `4` | `u32` | `mpay_shard_id` | Numeric `.mpay` shard ID (`shard_<id:06d>.mpay[.zst]`) |
| `104` | `4` | `i32` | `delta_mdl_q10` | Signed `DeltaMDL` joined offline from Ring-2/Atlas (`0` until joined) |
| `108` | `2` | `u16` | `action_outcome` | Outcome enum (Section 3.1) |
| `110` | `1` | `u8` | `family_id` | `0..4` (`TypedStruct..PL_DYADIC`) |
| `111` | `1` | `u8` | `flags` | Bit `0`: `NEGATIVE_ACTION`; Bit `1`: `DELTA_MDL_JOINED`; Bit `2`: `MPAY_ZSTD`; Bits `3..7`: `0` |
| `112` | `8` | `u64` | `canon_key` | Candidate 64-bit `canon_key` |
| `120` | `8` | `u64` | `record_mac64` | `BLAKE3_u64("SG3:MTRAJ", bytes[0..120])` |

### 3.1 `action_outcome` Codes

| Code | Name | Negative Action (`bit 0`) | Meaning |
| :-: | :--- | :-: | :--- |
| `0` | `REJECT_GEN` | `1` | Failed structural / construction validity in `bb3_genesis` |
| `1` | `REJECT_GPSYNC` | `1` | Failed Tier-1 or Tier-2 `G-PSYNC` filter |
| `2` | `REJECT_EGRAPH` | `1` | Failed `bb3_egraph` saturation or `EProof` guard check |
| `3` | `REJECT_MODEL_LT2` | `1` | Quarantined by Atlas `>= 2`-element non-constant model witness gate |
| `4` | `REJECT_RING2` | `1` | Failed Ring-2 dual-CPU C99/Rust certification |
| `5` | `ADMIT_ARCHIVE_S` | `0` | Admitted into Archive `S` (Structural/Dynamical Map) |
| `6` | `ADMIT_ARCHIVE_T` | `0` | Admitted into Archive `T` (Theory/Law Pareto Frontier) |
| `7` | `ADMIT_ARCHIVE_P` | `0` | Admitted into Archive `P` (Bridge/Proof Pareto Frontier) |
| `8` | `ADMIT_ALIEN_NOVEL` | `0` | Admitted with Ring-2 + `>= 2`-model + post-hoc `[VERIFIED_ALIEN_NOVEL]` |

---

## 4. `.mpay` Negative-Action Payload Framing & Offline Ring-2/Atlas `DeltaMDL` Join

### 4.1 `.mpay` Frame Layout
Each frame stored at `(mpay_shard_id, mpay_offset)` inside `.mpay` has a `16 B` header (`"<4sIIHBB"`: `magic=b"MPY1"`, `payload_len: u32`, `work_id: u32`, `action_outcome: u16`, `family_id: u8`, `reserved: u8 = 0`) followed by `payload_len` bytes of diagnostic payload (rejected `GenesisCandidate` bytes, counterexample witness, or failing `EProof` step), followed by an `8 B` trailer `BLAKE3_u64("SG3:MPAY", frame_header || payload)`.

### 4.2 Offline Ring-2 / Atlas `DeltaMDL` Join
1. Online discovery emits `.mtraj` records with `delta_mdl_q10 = 0` and `DELTA_MDL_JOINED = 0`.
2. After Ring-2 WAL commit and Atlas Epoch-$e$ close (`ATLAS-v3.md` §4), the offline joiner matches each `.mtraj` record by `(epoch, candidate_cid)` against Atlas `P1`/`P2` admitted `mdl_gain_q10` (for admitted classes) or negative penalty `-cost_q10` (for rejected negative actions), writes a new immutable joined `.mtraj` file (or appends joined sidecar records with `DELTA_MDL_JOINED = 1`), and recomputes `record_mac64`.
3. `proposers/train/` (Phase 3A) consumes joined `.mtraj` + `.mpay` shards strictly read-only to train next-generation `INT8_Q16` `.mweights` proposals under write-jail (`E:\math-big-bang-v2\train_out\`).
