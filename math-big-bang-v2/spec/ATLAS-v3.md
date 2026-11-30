# `ATLAS-v3.md` — 4-Plane, 5-Zoom Pure-Silicon Mathematical Atlas Specification (v3.3)

**Status:** FROZEN FOR STEP 1A (`math-big-bang-v2`, Plan v3.3)
**Scope:** Canonical specification of `atlas/` (4-Plane `P1..P4`, 5-Zoom `Z0..Z4`, Ring-2 Admission Gate with `>= 2`-element model witness check, epoch-batched Tarjan SCC + `CanonClassCID` forwarding deltas, $d \le 64$ FCA hub splitting, atomic WAL-replay / epoch-snapshot rewind for `siv3 rollback --epoch e`, LSM-CSR + zero-float `16x64b` MIH Query-by-Object, subprocess-isolated `atlas/posthoc_tags.py` 4-state alignment, 7-field Alien Cards, and WL-hard separation tests).
**Hard Cert-Plane Laws:** Strictly **ZERO floats** anywhere in `atlas/` or Atlas snapshots/receipts (fixed-point `q10`, `u64`, `i64`, `BLAKE3-256` only). Atlas is strictly downstream of Ring-2 dual-CPU certification; Ring-1 `TentativeProved` artifacts NEVER enter `P1..P4` or `AISlot`.

---

## 1. 4-Plane Architecture (`P1..P4`)

Every Atlas state at epoch $e \in \mathbb{N}$ is partitioned into four orthogonal planes anchored to the Ring-2 WAL commit sequence `committed_seq` and bounded by a single canonical root digest:

```math
\mathrm{AtlasStateDigest}(e) = \mathrm{BLAKE3 _ {derive}}(\text{"ATLAS3:STATE"}, e _ {\mathrm{le}} \,\|\, \mathrm{seq} _ {\mathrm{le}} \,\|\, H _ {P1} \,\|\, H _ {P2} \,\|\, H _ {P3} \,\|\, H _ {P4} \,\|\, H _ {\mathrm{AISlot}})
```

| Plane | Name | Authoritative Contents | Mutability & Visibility |
| :-: | :--- | :--- | :--- |
| **`P1`** | SCC & Subsumption DAG | Ring-2-verified `CanonClassCID` equivalence classes, directed `Impl` subsumption edges, FCA synthetic hubs ($d \le 64$), append-only `ClaimCID -> CanonClassCID` forwarding deltas. | Updated only at Ring-2 epoch boundaries; visible to Discovery via `AISlot`. |
| **`P2`** | Horn & Bridge Hypergraph | Multi-premise `Horn` clauses, verified `Interp` morphisms, autonomous interpretability bridges, and wire-bundle morphisms (`(Antecedents[], Consequent, ProofCID, Kind)`), subject to $d \le 64$ FCA hub splitting. | Updated only at Ring-2 epoch boundaries; visible to Discovery via `AISlot`. |
| **`P3`** | Structural & Semantic Index | De Bruijn-level AC-flattened `CanonIndexKey` LSM-CSR index, zero-float `16x64b` Multi-Index Hashing (MIH) Query-by-Object index over `SemSig-v3`, and `WL + individualization` canonical graph/algebra index ($n \le 64$). | Updated only at Ring-2 epoch boundaries; queryable by online Proposers and `siv3`. |
| **`P4`** | Post-Hoc Alignment & Alien Cards | Subprocess-isolated 4-state classical alignment labels (`atlas/posthoc_tags.py`) and 7-field `[VERIFIED_ALIEN_NOVEL]` Alien Cards. | **Strictly post-hoc advisory.** NEVER read or imported by Discovery, GPU kernels, online Proposers, or Ring-2 TCB. |

---

## 2. 5-Zoom Hierarchy (`Z0..Z4`) & Deterministic Memory Caps

Atlas organizes `P1..P3` into five resolution levels so RX 7900 XTX host RAM stays strictly bounded while scaling cleanly to $10^9+$ archived classes:

| Zoom | Layer Name | Scale Bound | Backing Representation | Hard RAM / Disk Budget |
| :-: | :--- | :---: | :--- | :--- |
| **`Z0`** | Galaxy Hubs | $\le 10^2$ nodes | Top-level FCA root concepts & cross-realm bridge hubs. | `< 64 KiB` pinned RAM |
| **`Z1`** | Realm Clusters | $\le 10^4$ nodes | Macro-cluster centroids, `Bridge_Flow _ q10` leaders, and GPU `AISlot` export set (`16,384 x 256 B = 4 MiB` L2-resident mirror). | `< 4 MiB` RAM (+ `4 MiB` VRAM `AISlot`) |
| **`Z2`** | Family Neighborhoods | $\le 10^5$ nodes | Active `CanonClassCID` local neighborhoods, immediate `P1`/`P2` frontier, and Archive `S`/`T`/`P` index. | `< 32 MiB` RAM |
| **`Z3`** | Hot Skeleton | $\le 10^7$ nodes | Full in-memory `P1`/`P2` CSR adjacency, `CanonClassCID` forwarding table, and `16x64b` MIH inverted posting bands. | **`<= 1,374,389,534` B (`1.28 GiB`) hard cap** |
| **`Z4`** | Warm LSM + Cold CAS | $10^9+$ nodes | Fixed-width `48 B` Warm NVMe/HDD LSM summary records (`E:\math-big-bang-v2\atlas\z4_lsm\`) pointing into sharded Cold `.slab` CAS (`E:\math-big-bang-v2\cas\`). | Bounded `48 B/class` Warm LSM + Cold CAS |

### 2.1 Frozen `48 B` `Z4` Warm LSM Record Layout (Little-Endian)

| Offset | Size | Field | Semantics |
| :-: | :-: | :--- | :--- |
| `0` | `16` | `canon_class_prefix[16]` | First 16 bytes of `CanonClassCID` (LSM sort key prefix). |
| `16` | `8` | `class_id: u64` | Monotonic epoch-assigned integer class ID. |
| `24` | `4` | `admitted_epoch: u32` | Epoch $e$ when this class entered Atlas. |
| `28` | `2` | `flags: u16` | Bit `0`: `IS_FCA_HUB`; Bit `1`: `HAS_MODEL_WITNESS_GE2`; Bit `2`: `IS_DYNAMICAL`; Bits `3..15`: reserved `0`. |
| `30` | `2` | `deg_in: u16` | Clamped `P1` in-degree ($\le 64$ after FCA split). |
| `32` | `2` | `deg_out: u16` | Clamped `P1` out-degree ($\le 64$ after FCA split). |
| `34` | `2` | `cold_shard_hi: u16` | CAS shard prefix (`merkle[0..2]`) for cold `.slab` lookup. |
| `36` | `4` | `eff_depth_q10: u32` | Post-shrinker effective depth in `q10` fixed-point. |
| `40` | `8` | `anchor_lsh64: u64` | 64-bit locality summary folded from `AnchorBits[0..511]`. |

---

## 3. Ring-2 Admission Gate (Anti-Vacuous SCC Collapse Contract)

An incoming Zone-B `0xB005` (`ATLAS_EDGES_V1`) property edge `(SubjectCID, PredicateCID, ProofCID)` or new theory class `T` MUST pass **all five deterministic admission checks** before touching `P1`, `P2`, `P3`, `P4`, or `AISlot`:

1. **Ring-2 Certification Check:** `ProofCID` MUST exist in the durable Ring-2 WAL at `seq <= committed_seq` with bit-exact dual-CPU `R _ N` parity (`Checker A C99 == Checker B Rust`), active `tcb_epoch` (`>= max_revoked_epoch`), and zero active `CONFLICT_TRIPWIRE` on `ProofCID`, `SubjectCID`, `PredicateCID`, or any transitive dependency.
2. **Zone-A Root Head Syntactic Check:** The verified Zone-A root type of `ProofCID` MUST have syntactic head constructor in `{Equiv, Impl, Horn, Interp}`. Advisory Zone-B tags without a matching Ring-2 Zone-A head are rejected.
3. **Capability & Axiom-Mask Compatibility:**
   - For `Equiv(A, B)`: `A.caps == B.caps`, `A.axiom_mask == B.axiom_mask`, `A.kind == B.kind`, and `ProofCID` proves both directions (or canonical `Equiv` record) at the same `(caps, axiom_mask)`.
   - For `Impl(A, B)` / `Horn(A _ 1, ..., A _ m -> B)`: `(A _ i.caps & ~B.caps) == 0` and `(A _ i.axiom_mask & ~B.axiom_mask) == 0` for all premises, and every endpoint carries matching mathematical kind.
4. **Mandatory `>= 2`-Element Model Witness Gate (Non-Constant `Interp`):**
   - **Threat blocked:** An inconsistent theory `T` (where `T -> Empty` is provable) or a 1-element trivial theory (`∀ x y, x = y`) proves `Impl(T, U)` for arbitrary `U`, which would collapse unrelated theories into a single Tarjan SCC and poison `CanonClassCID` and `[VERIFIED_ALIEN_NOVEL]`.
   - **Admission Law:** Before ANY theory `T` may participate in a `P1` `Impl` or `Equiv` edge OR receive a `P4` `[VERIFIED_ALIEN_NOVEL]` card, Atlas MUST verify a **non-trivial model witness** `ModelWitness(T)`:
     - Either a Ring-2-certified `Interp(T, M)` into a concrete verified model `M` equipped with a Ring-2 proof of `∃ x y : Carrier(M), IdF (Carrier M) x y -> Empty` (i.e., `|M| >= 2` and the interpretation is non-constant across carrier elements),
     - OR a deterministic exact-replay-verified finite model `M` (`2 <= |M| <= 64`, stored by canonical operation tables + `BLAKE3` `ModelCID`) satisfying every axiom of `T` with at least two distinct elements and non-degenerate operation tables (`DefMask` witnessed).
   - Theories lacking a verified `>= 2`-element model witness are quarantined in `UNRESOLVED_CANDIDATE` and **strictly barred** from `P1` SCC merges, `P1` subsumption edges, `AISlot` promotion, and `[VERIFIED_ALIEN_NOVEL]` certification.
5. **No Cross-`caps` Contradiction:** Neither `SubjectCID` nor `PredicateCID` may share `(canon_hash(type), univ_arity)` with an active `CertifiedRefuted` claim at any comparable `(caps, axiom_mask)`.

---

## 4. Epoch-Batched Tarjan SCC, `CanonClassCID` & `$d \le 64$` FCA Hub Splitting

### 4.1 Epoch-Batched Tarjan SCC & `CanonClassCID` Election
1. Admissions arriving during Epoch $e$ are staged in deterministic WAL sequence order (`seq _ {e-1} < seq <= seq _ e`).
2. At Epoch $e$ close, Atlas builds the deterministic directed graph $G _ e = (V _ e, E _ e)$ over all `>= 2`-witnessed nodes sorted ascending by `(ClaimCID)` and runs iterative (non-recursive) Tarjan SCC.
3. For each strongly connected component $C \subseteq V _ e$, elect the unique canonical representative:
   ```math
   \mathrm{CanonClassCID}(C) = \min _ {\mathrm{lex}} \{ (\mathrm{CanonIndexKey}(v), \mathrm{ClaimCID}(v)) \mid v \in C \}
   ```
   where comparison is unsigned big-endian byte-lexicographic over the 64-byte pair `(CanonIndexKey[32], ClaimCID[32])`.
4. Every non-canonical member $v \in C \setminus \{\mathrm{CanonClassCID}(C)\}$ emits an append-only forwarding delta record:
   ```text
   ForwardDelta { epoch: u64, member_cid: [u8; 32], canon_class_cid: [u8; 32], scc_proof_cids_merkle: [u8; 32] }
   ```
5. Historical Epoch `< e` snapshots are **never mutated in place**. All `P2` hyperedges and `P3` postings reference canonical class IDs via the Epoch-$e$ view, while retaining the exact pre-merge `ForwardDelta` lineage so rewind to any Epoch $e' < e$ is exact.

### 4.2 `$d \le 64$` FCA Hub Splitting
Whenever any node $u$ in `P1` or `P2` has outgoing adjacency or hyperedge incidence degree $d(u) > 64$:
1. Collect the sorted set of incident targets $N(u) = \{v _ 1 < v _ 2 < \dots < v _ d\}$ and their 512-bit `AnchorBits[0..511]` + `CanonIndexKey` intent attributes.
2. Partition $N(u)$ deterministically via formal concept splitting (`PCbO` extent-intent concepts, selecting the lex-min maximal concept of size $2 \le |X| \le 64$ maximizing shared intent bits, breaking ties by smallest `CanonClassCID` in $X$; falling back to contiguous chunks of size `64` in sorted `CanonClassCID` order when intents are disjoint).
3. Mint a deterministic synthetic hub identifier:
   ```math
   \mathrm{FCA\_HUB\_CID} = \mathrm{BLAKE3 _ {derive}}(\text{"ATLAS3:FCA"}, \mathrm{plane} _ {\mathrm{u8}} \,\|\, u _ {\mathrm{cid}} \,\|\, |X| _ {\mathrm{u32\_le}} \,\|\, v _ {i _ 1} \,\|\, \dots \,\|\, v _ {i _ {|X|}})
   ```
4. Replace direct edges `u -> X` with `u -> FCA_HUB_CID -> X` and iterate recursively until every node in `P1` and `P2` satisfies $d \le 64$.
5. Because partitioning depends strictly on sorted `CanonClassCID`s and immutable `AnchorBits`, replaying WAL through Epoch $e$ produces bit-identical FCA hub CIDs and tree depth.

---

## 5. `P3` Structural/Semantic Index: LSM-CSR, Zero-Float `16x64b` MIH & WL-Hard Canonicalization

### 5.1 LSM-CSR Keyed by `CanonIndexKey`
- Every `TypedStruct` / theory / dynamical system computes a 32-byte `CanonIndexKey`:
  1. Alpha-normalize binders to canonical De Bruijn levels (`0, 1, 2, ...`).
  2. Flatten associative-commutative (`AC`) operator bags and sort arguments ascending by canonical child digest (preserving multiplicities — never set-deduplicating!).
  3. Hash `BLAKE3_derive("ATLAS3:INDEX_KEY", family_tag:u8 || sort_arity_header || canonical_ast_bytes)`.
- `P3` stores CSR adjacency & reverse-lookup tables inside sorted immutable LSM runs (`L0..L3`) with deterministic BLAKE3 run checksums.

### 5.2 Zero-Float `16x64b` MIH Query-by-Object
- Each class $\Theta$ carries a 1024-bit `SemSig-v3` vector partitioned into 16 64-bit bands:
  - Bands `0..7` (`512 b`): Immutable `AnchorBits = L0 || L2` (seeded solely from `BLAKE3_derive("SG3:ANCHOR", i)` over canonical $n \le 16$ structures and short `SilVM-0` streams; pinned by `AnchorProbeCID`).
  - Bands `8..15` (`512 b`): Append-only `DynamicBits = L1 (CEGAR) || L3 (perm-ARX)` (pinned by `DynamicProbeCID`).
- **Bit-Exact MIH Posting & Query-by-Object Protocol:**
  1. For each object $O$ with satisfaction bitmask `Row(O): u64[16]` and each candidate theory $\Theta$ with required-bitmask `Req(Θ): u64[16]` (gated on `popcount(Sat(Θ)) >= 64` for theory-masked conjectures):
  2. Multi-index probe splits `Req(Θ)` into 16 64-bit bands (sub-indexed by 16-bit slice buckets in `Z3` Hot Skeleton) and evaluates the exact bit-parallel predicate across all 16 words:
     ```text
     exact_bit_subset(Row(O), Req(Θ))  <=>  for all b in 0..15: (Row(O)[b] & Req(Θ)[b]) == Req(Θ)[b]
     ```
  3. Every MIH hit is confirmed by exact finite-model axiom evaluation on $O$'s concrete operation tables (zero floating-point distances, zero cosine similarity, zero approximate ANN recall drops).

### 5.3 WL + Individualization Canonicalization (`n <= 64`) & WL-Hard Separation Tests
- Finite structures and graphs of size $n \le 64$ are canonicalized via 1-WL color refinement coupled with deterministic individualization-refinement backtracking (selecting the first non-discrete color class of minimum size $\ge 2$, individualizing each vertex in that class in turn, refining to stability, and taking the byte-lexicographically smallest canonical adjacency/table serialization across the search tree, bounded by deterministic node-visit budget `WL_MAX_NODES = 65536`).
- **Mandatory WL-Hard Separation Test Suite (Gated in Phase 2B):**
  1. **Shrikhande Graph vs. `4x4` Rook Graph ($n = 16$):**
     - Both are strongly regular graphs with identical parameters $\mathrm{srg}(16, 6, 2, 2)$ and identical 1-WL / 2-WL degree-distance colorings.
     - **Shrikhande vertex set:** $\mathbb{Z} _ 4 \times \mathbb{Z} _ 4$ indexed $4a + b$; edges between $(a, b)$ and $(a + da \bmod 4, b + db \bmod 4)$ for $(da, db) \in \{(\pm 1, 0), (0, \pm 1), (1, 1), (3, 3)\}$ (every open neighborhood is isomorphic to $C _ 6$).
     - **`4x4` Rook vertex set:** $\mathbb{Z} _ 4 \times \mathbb{Z} _ 4$ indexed $4a + b$; edges between distinct $(a, b)$ and $(a', b')$ iff $a = a'$ or $b = b'$ (every open neighborhood is isomorphic to $2 \cdot K _ 3$).
     - **Assertion:** `canon_hash(Shrikhande) != canon_hash(Rook_4x4)`.
  2. **$C _ 6$ vs. $2 \cdot K _ 3$ ($n = 6$):**
     - Both are 2-regular 6-vertex graphs indistinguishable by 1-WL.
     - **Assertion:** `canon_hash(C_6) != canon_hash(2*K_3)`.
  3. **Permutation Invariance:** Across 64 deterministic `SplitMix64` random vertex permutations $\pi \in S _ n$ of each of the 4 graphs, `canon_hash(π(G)) == canon_hash(G)` with 100% invariance.

---

## 6. `P4` Subprocess-Isolated 4-State Alignment & 7-Field Alien Cards

### 6.1 Subprocess Isolation (`atlas/posthoc_tags.py`)
- **Zero Human Syllabus Leakage Law:** Discovery engines (`bb3_genesis.hip`, `bb3_egraph.hip`, `bb3_lattice_bridge.hip`, `run_bb3_genesis.py`), online Proposers (`proposers/` outside `proposers/train/`), and Ring-2 checkers (`check/`, `crates/`) MUST NEVER import `atlas.posthoc_tags` or read the classical alignment corpus.
- `verify_v3.py` Tier-1 statically verifies the entire Python import DAG: any import of `atlas.posthoc_tags` or reference to the classical corpus path outside `atlas/posthoc_tags.py` (and its unit test) is a hard CI failure.
- `atlas/posthoc_tags.py` executes strictly as an out-of-process CLI invocation (`python atlas/posthoc_tags.py --snapshot <epoch_snap> --corpus <corpus_dir> --out <p4_out>`) AFTER Discovery and Ring-2 commit for Epoch $e$ have closed.

### 6.2 4-State Alignment Contract
Alignment runs against a SHA-256-pinned classical algebraic/relational/dynamical corpus (`classical_corpus_sha256`, structures up to $n \le 16$, term-clone equivalence depth $\le 3$):

| State | Exact Qualification Rule |
| :--- | :--- |
| **`CLASSICAL_EXACT`** | Exact `WL+individualization` isomorphism or verified `Equiv` (term-clone depth $\le 3$) to a pinned classical corpus entry over $n \le 16$. |
| **`CLASSICAL_VARIANT`** | Verified `Impl`, quotient, subdirect factor, or definitional `Interp` extension within clone depth $\le 3$ of a pinned classical corpus entry. |
| **`UNRESOLVED_CANDIDATE`** | Admitted or staged item lacking either a verified `>= 2`-element model witness OR completed $n \le 16$ / clone-depth-3 separation check. |
| **`[VERIFIED_ALIEN_NOVEL]`** | Passes ALL of: (1) Ring-2 `C99 == Rust` verified (`axiom_mask = 0x0000`), (2) verified `>= 2`-element non-constant model witness, (3) zero match across full $n \le 16$ & clone-depth-3 classical corpus with explicit separating witness model $M _ {\mathrm{sep}}$ (`|M _ sep| <= 16`), (4) Archive-T / `< 1%` null-control survivor. |

### 6.3 Frozen 7-Field Alien Card Schema (Strict Zero-Float JSON)
Every `[VERIFIED_ALIEN_NOVEL]` entry in `P4` MUST serialize as strict zero-float JSON (no floats, no duplicate keys, no float-formatted strings) containing exactly these 7 top-level logical fields:

| # | Field Name | Required Integer / Hex / String Subfields |
| :-: | :--- | :--- |
| **1** | `identity` | `canon_class_cid`, `claim_cid`, `proof_cid`, `epoch`, `tcb_epoch`, `caps`, `axiom_mask` |
| **2** | `structure_spec` | `family` (`TypedStruct`/`TRACE`/`CA_LOCAL`/`INET_LOCAL`/`PL_DYADIC`), `canon_index_key`, `sort_count`, `op_count`, `def_mask_hex`, `eff_depth_q10`, `item_node_count` |
| **3** | `witness_model` | `carrier_size` (`>= 2`), `is_non_constant` (`true`), `model_cid`, `witness_proof_cid`, `operation_tables_hex` |
| **4** | `semsig_profile` | `anchor_bits_hex` (`128` hex chars = `512` b), `dynamic_bits_hex` (`128` hex chars = `512` b), `anchor_probe_cid`, `dynamic_probe_cid`, `sat_popcount` (`>= 64`), `neg_inv_lsh` (`16` `u64`s) |
| **5** | `atlas_neighborhood` | `p1_parents` (`CanonClassCID[]`), `p1_children` (`CanonClassCID[]`), `p2_bridges` (`{proof_cid, kind, target_cid}[]`), `bridge_flow_q10`, `fca_hub_depth` |
| **6** | `alignment_verdict` | `state` (`"[VERIFIED_ALIEN_NOVEL]"`), `classical_corpus_sha256`, `checked_n_max` (`16`), `checked_clone_depth` (`3`), `nearest_classical_id`, `hamming_gap_bits`, `separation_model_cid` |
| **7** | `provenance` | `slab_merkle_root`, `ring2_rn_c99`, `ring2_rn_rust`, `discovery_seed_hex`, `scope_disclaimer`, `paper_inputs` |

---

## 7. Atomic Rollback Contract (`siv3 rollback --epoch e`) & Rollback Invariance Test

### 7.1 Atomic Epoch Snapshot & WAL-Replay Rewind Protocol
To eliminate dangling `EquivClassID`s, ghost `P3` MIH postings, stale `AISlot` buffers, or orphaned `[VERIFIED_ALIEN_NOVEL]` cards after `siv3 rollback --epoch e`:

1. **Immutable Epoch Snapshots:** Closing Epoch $e$ writes an immutable manifest `E:\math-big-bang-v2\atlas\epochs\epoch_<e:010d>.manifest.json` pinning `(epoch, committed_seq, tcb_epoch, H _ P1, H _ P2, H _ P3, H _ P4, H _ AISlot, AtlasStateDigest)` plus immutable content-addressed shard files. Snapshots at Epoch $\le e$ are NEVER overwritten by Epoch $> e$.
2. **Two-Phase Rewind (`siv3 rollback --epoch e`):**
   - **Step 1 (Lock):** Acquire exclusive `.wal.lock` and `.atlas.lock` (read-only `siv3 inspect` reads the active `CURRENT_EPOCH` pointer without stalling).
   - **Step 2 (WAL Intent):** Append `WAL_OP_ROLLBACK_BEGIN(target_epoch=e, target_seq=seq _ e)` chained with `prev_mac[16]` and `blake3_16[16]`, flush via `FlushFileBuffers`, and update the dual-slot 4 KB WAL superblock.
   - **Step 3 (Hermetic Rebuild / Verify Stage):** Stage a fresh directory `E:\math-big-bang-v2\atlas\staging_rollback_<e>_<pid>\` either by restoring verified immutable Epoch-$e$ snapshot shards OR by deterministic full WAL replay from Epoch `0` through `seq _ e`, rebuilding `P1` (Tarjan SCC + `CanonClassCID` + forwarding deltas), `P2` (Horn/bridges + FCA hubs), `P3` (LSM-CSR + `16x64b` MIH), `P4` (Alien Cards strictly $\le e$), `Z0..Z4`, and `AISlot`.
   - **Step 4 (Digest Gate):** Recompute `AtlasStateDigest(staging)` and hard-fail if it differs from the recorded Epoch-$e$ `AtlasStateDigest`.
   - **Step 5 (Atomic Pointer Swap & Commit):** Write `CURRENT_EPOCH.tmp.<pid>`, `FlushFileBuffers`, atomically replace `CURRENT_EPOCH` (plus parent-dir `FlushFileBuffers` with `FILE_FLAG_BACKUP_SEMANTICS`), append `WAL_OP_ROLLBACK_COMMIT(epoch=e, state_digest)` + dual-slot superblock flush, then remove post-$e$ delta shards and staging directories.
3. **Crash Recovery:** On startup under `.wal.lock` + `.atlas.lock`, if the last committed WAL op is `WAL_OP_ROLLBACK_BEGIN(e)` with no matching `WAL_OP_ROLLBACK_COMMIT(e)`, recovery automatically cleans stale `staging_rollback_*` directories and deterministically completes Steps 3–5 to Epoch $e$ before serving any query or accepting new epochs.

### 7.2 Mandatory Rollback Invariance Test Specification (Tier-3 CI Gate)
Every Phase 2B+ CI run MUST execute the following deterministic **Atlas Rollback Invariance Test**:
1. **Baseline Epoch $e$:** Admit two distinct verified theories `A` and `B` (each with verified `>= 2`-element model witnesses), close Epoch $e$, and capture complete byte-level golden dumps of `P1`, `P2`, `P3` (LSM-CSR + MIH), `P4`, `Z0..Z4`, `CanonClassCID` map, `AISlot`, and `AtlasStateDigest(e)`.
2. **Mutating Epoch $e + 1$:** Admit in Epoch $e + 1$:
   - Bidirectional `Impl(A, B)` + `Impl(B, A)` causing a Tarjan SCC merge (`CanonClassCID(A) -> B` forwarding delta);
   - `65` verified outgoing `Impl` edges from a hub node triggering a `$d > 64$` FCA hub split;
   - New `P3` MIH postings and `CanonIndexKey` entries;
   - A `P4` `[VERIFIED_ALIEN_NOVEL]` Alien Card backed by an Epoch-$(e+1)$ `ProofCID`;
   - Regenerated `AISlot` export image.
   Verify Epoch $e+1$ indeed mutated all five surfaces (`AtlasStateDigest(e+1) != AtlasStateDigest(e)`).
3. **Clean Rewind & Mid-Rollback Crash Rewind:**
   - Case A (Clean): Run `siv3 rollback --epoch e`.
   - Case B (Crash Injection): Re-apply Epoch $e+1$, launch `siv3 rollback --epoch e`, inject `TerminateProcess` at each of 4 fault points (`post-ROLLBACK_BEGIN`, `mid-staging`, `post-swap pre-ROLLBACK_COMMIT`, `post-ROLLBACK_COMMIT pre-cleanup`), then run recovery.
4. **Bit-Exact Invariance Assertion:** In both Case A and all 4 Case B fault points, assert **bit-for-bit equality** of:
   - `AtlasStateDigest == AtlasStateDigest(e)`;
   - `CanonClassCID(A) == A` and `CanonClassCID(B) == B` (zero dangling forwarding deltas);
   - Exact byte equality of `P1`, `P2`, `P3` (zero ghost MIH postings), `P4` (zero Epoch-$(e+1)$ Alien cards), `Z0..Z4`, FCA hub set, and `AISlot` binary buffer.
