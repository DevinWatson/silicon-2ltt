# `DISCOVERY_V3.md` — `SILICON-GENESIS` Pure-Silicon Discovery Engine Specification (v3.3)

**Status:** FROZEN FOR PHASE 2B (`math-big-bang-v2`, Clean-Sheet Master Plan v3.3)
**Owned Kernels (`E:\math-big-bang-v2\hsaco\`):** `bb3_genesis.hsaco`, `bb3_egraph.hsaco`, `bb3_lattice_bridge.hsaco`
**Cert-Plane Wrapper & Exact CPU Replay:** `kernels/gpu_bridge.py`
**Hard Laws:** Zero floats anywhere on the Cert/Replay Plane (integer `u64`/`i64`/`q10`, bitwise arithmetic, `BLAKE3-256`, `SplitMix64` only). Every GPU kernel passes `verify_v3.py` Tier-2 unbundled AMDGCN ISA/YAML verification (`0` FP/BF16/transcendental/div/scratch ops, `.private_segment_fixed_size == 0`, `.uses_dynamic_stack == false`, `.wavefront_size == 32`, `.group_segment_fixed_size <= 32768`, `.vgpr_count <= 96`, and `<= 36` VGPRs / `0` LDS / `0` scratch on `PCbO`), and produces **100% bit-identical BLAKE3 digests** against exact CPU replay independent of physical launch chunk size (`chunk = B` vs. `chunk = B // 4`).

---

## 1. Zero-Human-Bias 5-Family Generator (`bb3_genesis.hip`)

Discovery operates strictly blind (zero syllabus rules, zero holdout templates, zero in-process import of `atlas.posthoc_tags` or `proposers.train`). Every logical work unit `(seed, epoch, kernel_id, work_id)` derives its private pure-integer stream strictly from:

```math
\mathrm{rng\_seed} = \mathrm{BLAKE3 _ {u64}}(\text{"SG3:RNG"}, \mathrm{seed} _ {\mathrm{le64}} \,\|\, \mathrm{epoch} _ {\mathrm{le64}} \,\|\, \mathrm{kernel\_id} _ {\mathrm{le64}} \,\|\, \mathrm{work\_id} _ {\mathrm{le64}})
```

followed by canonical `SplitMix64` (`state += 0x9E3779B97F4A7C15; z = splitmix64_mix(state)`). Physical batch splitting (`chunk = B` vs. `chunk = B // 4`, or adaptive halving triggered by `gpu_runtime.py` at `> 400_000_000 ns`) never alters `work_id`, `rng_seed`, or canonical output sort order.

### 1.1 Five Mathematical Families (`family_id` `0..4`)

| `family_id` | Family Name | Mathematical Domain & Bounds | Strata `0..3` |
| :-: | :--- | :--- | :--- |
| **`0`** | `TypedStruct` | Multi-sorted finite algebraic/relational structures: $s \le 4$ sorts, $\le 8$ operations, partial-op `DefMask: u32`, construction budget $\le 256$ steps. | `S0`: 1-sort total $n = 3$ algebras (uniform random / evolutionary tables); `S1`: 1-sort total $n = 4$ algebras; `S2`: partial (`DefMask`) & multi-sort $s = 2$, $n = 3$ algebras; `S3`: general 3-bit maps $\{0, \dots, 7\} \to \{0, \dots, 7\}$ (24-bit uniform random / evolutionary tables). |
| **`1`** | `TRACE` | LSB + MSB sequential finite-state transducers `TRACE(k_in <= 8, k_out <= 4, Q <= 64)` (`dir_flag = 0` LSB, `1` MSB). | `S0`: general 3-in $\to$ 2-out 16-bit tables screened for $S _ 3$ input symmetry & 4-output surjectivity; `S1`: uniform random $Q \in \{2, \dots, 8\}$ LSB/MSB sequential transducers screened for exact additive homomorphism $T(a + b) = T(a) + T(b) \pmod{2^{12}}$; `S2`: general 3-symbol dual-output 3x3 tables $(t, w)$ over $\{-1, 0, +1\}$ screened for radix-2 conservation & extreme absorption; `S3`: general $3 \to 3$ 24-bit combinational maps. |
| **`2`** | `CA_LOCAL` | 64-cell 1D cellular automata (`uint64_t` ring state, radius $1..2$ or block-partitioned local rules). | `S0`: elementary 8-bit 1D rules (`0..255`) screened for non-trivial mass conservation; `S1`: general 16-bit 2-time-step rules $R(L, C, R, \mathrm{Prev}) \to \{0, 1\}$ screened for local invertibility & 16-step exact backward reversibility; `S2`: general 64-bit 4-cell Margolus block tables screened for bijectivity & 16-step alternating-phase reversibility; `S3`: general 24-bit 3-cell partitioned block tables. |
| **`3`** | `INET_LOCAL` | Deterministic Lafont interaction nets: $3 \le n \le 6$ agents (`<= 8`), uniform random active-pair rule table over `{ANNIH=0, COMM=1, ERASE=2, DUP=3, SWAP=4}`, verified by a genuine 2-strategy (lowest-slot vs. highest-slot) 8-slot active-pair reduction simulator (24-step fuel; slot overflow or non-zero net = divergence). | `S0`: 3-agent; `S1`: 4-agent; `S2`: 5-agent; `S3`: 6-agent interaction systems screened for 4/4 termination, Church–Rosser confluence across both strategies on 2 test nets, $\ge 3$ exercised rule classes, and eraser/annihilator-commutator structure. |
| **`4`** | `PL_DYADIC` | General asymmetric 2-piece piecewise-linear dyadic maps in dimension $d \le 4$ over exact fixed-point integer coordinates. | `S0`–`S3`: $d = 1 + \mathrm{stratum}$ asymmetric 2-piece integer maps screened for odd symmetry $T(-x) = -T(x)$, boundedness on 2 orbits, and non-trivial period $3 \le P \le 12$. |

- **Anti-Leakage & Unbiased Evaluation Lock:** `filter_mode = 0` (Guided Evolutionary Genesis honoring `ProposalSlot.op_mode` `0..4` against L2 `AISlot` mirror), `filter_mode = 1` (Matched-Budget Uniform Random Ablation forcing `op_mode = 0`), and `filter_mode = 2` (Null-Control Scrambled Noise forcing `op_mode = 0` + pre-evaluator raw-table scramble) execute the **EXACT SAME** unbiased decoder, algebraic/dynamical evaluator, generic integer `soft_fitness_q10` (stored in `GenesisCandidate.payload[6]`), `Gate_T`, and real probe-evaluated `SemSig-v3`. ZERO holdout templates, ZERO holdout constants, ZERO holdout-specific depth bonuses, and ZERO hash-coin bypasses exist anywhere in the generator or evaluator.

### 1.2 Two-Tier `G-PSYNC` Filter

Every candidate undergoes a fast two-tier pure-integer `G-PSYNC` filter inside `bb3_genesis.hip`:

1. **Tier 1 (`GPSYNC_T1_PASS`, flag bit `0`):** Exact finite-horizon evaluation (horizon $H = 16$ steps for dynamical families; full carrier table audit for `TypedStruct`). Verifies non-constancy (`>= 2` distinct reachable outputs/elements), `DefMask` guard consistency, determinism, and extracts bit-exact algebraic/dynamical invariants (reversibility, conservation, confluence, carry-boundedness).
2. **Tier 2 (`GPSYNC_T2_PASS`, flag bit `1`):** Exact state-quotient minimization (`q_min <= Q`) and bounded-lag (`lag <= 15`, zero unproductive `⊥`-stutter) behavioral equivalence check over the dynamical family's canonical input probe streams, emitting the packed 32-bit dynamical descriptor:
   - `dyn_desc = [sym_bin: u8 (bits 0..7) | orbit_mixing_class: u8 (bits 8..15) | quotient_lattice_id: u8 (bits 16..23) | gate_t_flags: u8 (bits 24..31)]`.

---

## 2. Four-Lane `SemSig-v3` (1024 Bits = `u64[16]`)

Every candidate and Atlas class carries an exact 1024-bit (`128 B`) semantic signature split into an immutable 512-bit anchor half and an append-only 512-bit dynamic half:

| Word Range | Bit Range | Lane | Seed / Provenance | Role |
| :-: | :-: | :-: | :--- | :--- |
| `semsig[0..3]` | `0..255` | **`L0`** | `BLAKE3_derive("SG3:ANCHOR", i)` (`i = 0..255`) | Immutable canonical small-structure probes ($n \le 16$). |
| `semsig[4..7]` | `256..511` | **`L2`** | `BLAKE3_derive("SG3:ANCHOR", 256 + i)` (`i = 0..255`) | Immutable short `SilVM-0` / dynamical stream probes. |
| `semsig[8..11]` | `512..767` | **`L1`** | `DynamicProbeCID` (CEGAR counterexample bank) | Append-only counterexample-driven refinement probes. |
| `semsig[12..15]` | `768..1023` | **`L3`** | `DynamicProbeCID` (perm-ARX orbit bank) | Append-only permutation-invariant ARX & orbit probes. |

- **`AnchorBits[0..511] = L0 || L2`** (`semsig[0..7]`): Strictly immutable across all epochs; never depends on discovered theories or human corpus labels.
- **`DynamicBits[512..1023] = L1 || L3`** (`semsig[8..15]`): Strictly append-only, pinned per epoch by `DynamicProbeCID`.
- **Theory Satisfaction Gate:** Any theory-masked conjecture or Archive-T admission MUST satisfy `popcount(Sat(T)) >= 64` (`sat_popcount >= 64`).
- **Pairwise-XOR `NegInv_LSH[16]` (`u64[16]`):** For each band $b \in \{0, \dots, 15\}$:
  ```text
  NegInv_LSH[b] = splitmix64_mix((semsig[b] ^ semsig[(b + 1) & 15]) ^ (0x9E3779B97F4A7C15 * (b + 1)))
  ```
  providing exact integer locality hashing of pairwise band differences for negative-invariant novelty indexing.
- **`anchor_lsh64: u64`:** Deterministic XOR-rotate fold over `semsig[0..7]` matching `ATLAS-v3.md` §2.1 `Z4` offset 40.

---

## 3. Canonical Compaction, Overflow Retry & `GenesisCandidate` Binary ABI (`256 B`)

### 3.1 `GenesisCandidate` Layout (`256 B`, Little-Endian, `alignas(64)`)

Struct pack format: `"<QIIBBHIIIIIII16QQQ64s"`.

| Offset | Size | Type | Field | Description |
| :-: | :-: | :--- | :--- | :--- |
| `0` | `8` | `u64` | `canon_key` | Deterministic canonical structural key (primary sort key) |
| `8` | `4` | `u32` | `work_id` | Logical work unit ID (secondary sort key; chunk-invariant) |
| `12` | `4` | `u32` | `local_idx` | Candidate index inside `work_id` (tertiary sort key) |
| `16` | `1` | `u8` | `family_id` | `0=TypedStruct`, `1=TRACE`, `2=CA_LOCAL`, `3=INET_LOCAL`, `4=PL_DYADIC` |
| `17` | `1` | `u8` | `stratum` | `0..3` |
| `18` | `2` | `u16` | `flags` | Bit `0`: `GPSYNC_T1`; Bit `1`: `GPSYNC_T2`; Bit `2`: `HAS_MODEL_GE2`; Bit `3`: `REVERSIBLE`; Bit `4`: `CONFLUENT`; Bit `5`: `SAT_GE_64`; Bit `6`: `GATE_T_DYN` |
| `20` | `4` | `u32` | `def_mask` | Partial-operator `DefMask` |
| `24` | `4` | `u32` | `param_shape` | `[sorts/k_in:8 | ops/k_out:8 | carrier_n/Q:8 | aux_dim:8]` |
| `28` | `4` | `u32` | `dyn_desc` | `[sym_bin:8 | orbit_class:8 | quotient_id:8 | gate_t_flags:8]` |
| `32` | `4` | `u32` | `sat_popcount` | `popcount(semsig[0..15])` (`0..1024`) |
| `36` | `4` | `u32` | `raw_complexity_q10` | Construction complexity in `q10` |
| `40` | `4` | `u32` | `eff_depth_q10` | Post-shrinker effective depth in `q10` |
| `44` | `4` | `u32` | `gpsync_lag_qmin` | `[lag_max:16 | q_min:16]` |
| `48` | `128` | `u64[16]` | `semsig` | Full 1024-bit `SemSig-v3` (`AnchorBits[0..7] || DynamicBits[8..15]`) |
| `176` | `8` | `u64` | `anchor_lsh64` | 64-bit folded `AnchorBits` LSH |
| `184` | `8` | `u64` | `neg_inv_lsh0` | `NegInv_LSH[0]` |
| `192` | `64` | `u8[64]` | `payload` | Canonical finite-structure / transducer / CA / INET / PL-dyadic encoding |

### 3.2 Canonical Compaction & Clean VRAM Reset on `overflow_count > 0`
1. Output buffer counters (`u32[4]`): `[emitted_count, overflow_count, total_evaluated, gpsync_t2_passed]`.
2. When `slot >= out_cap`, threads do NOT write out of bounds; they increment `overflow_count` atomically.
3. If `overflow_count > 0` after a batch completes, `kernels/gpu_bridge.py` doubles `out_cap` (`cap = max(2 * cap, emitted_count)`), allocates/zeros a clean VRAM output buffer + counter buffer (`hipMemsetAsync(0)`), and replays the exact logical range `[work_start, work_start + work_count)`.
4. After zero-overflow completion, all `emitted_count` candidates are sorted strictly ascending by the 128-bit total order key `(canon_key: u64, work_id: u32, local_idx: u32)` via `bb3_genesis_sort_step` (on GPU) and verified bit-identical to CPU replay.

---

## 4. 60-Bit Split-SoA Bank-Padded LDS E-Graph & Borůvka `EProof` Compiler (`bb3_egraph.hip`)

### 4.1 Split-SoA Bank-Padded LDS Representation
Each Wave32 workgroup (`block_x = 32`, `wavefront_size = 32`) saturates one `EGraphProblem` (`<= 128` E-nodes) entirely in bank-padded LDS (`stride = 132` `u32`s per SoA lane, total LDS `< 12 KiB <= 32 KiB`, `0` scratch spills):
- Split-SoA node words (`enode_lo[132]`, `enode_hi[132]`) pack each 60-bit E-node (`hi[27:0] || lo[31:0]`):
  - `op: u12` (`hi[27:16]`): `op[11] = 0` for direct nodes (`VAR=0, CONST=1, UNARY=2, BIN_NONCOMM=3, BIN_ASSOC=4, BIN_AC=5, PARTIAL=6, WIRE_TUPLE=7`); `op[11] = 1` for CSR indirection (`op[10:8] = 0`: `ACBagPool`, `1`: `HyperEdgePool`, `2`: `AssocChainPool`).
  - `sort_id: u4` (`hi[15:12]`): strict carrier sort tag (`0..15`).
  - `def_guard: u4` (`hi[11:8]`): required partial-op `DefMask` bit index (`0` = total, `1..15` = guarded).
  - `flags: u8` (`hi[7:0]`): wire-order / arity metadata.
  - `lo[15:0]` = `child0` (or `csr_off` when `op[11] = 1`); `lo[31:16]` = `child1` (or `csr_len` when `op[11] = 1`).
- Immutable `ENode_Orig` copies (`enode_orig_lo[132]`, `enode_orig_hi[132]`) are preserved untouched throughout saturation so Borůvka proof-forest extraction cites exact original terms.

### 4.2 Mandatory Semantic Anti-Vacuity Laws (`SEMANTIC_ORACLE_GATE.md` `SM-09..SM-12`)
1. **Strict Multiset Preservation in `ACBagPool` (`SM-09`):** `ACBagPool` entries store `(child_eclass: u16, multiplicity: u16)` sorted by `child_eclass`. Flattening sums multiplicities (`m1 + m2`) and NEVER set-deduplicates; therefore AC-only operators NEVER derive false idempotence $x * x = x$.
2. **Associative-Only Order Preservation (`SM-10`):** `BIN_ASSOC` and `AssocChainPool` preserve exact left-to-right operand order and NEVER lower through commutative AC bags; therefore associative-only operators NEVER derive $a * b = b * a$.
3. **Strict `DefMask` & Sort Guards (`SM-11`):** Every rewrite rule checks `(problem.def_mask_proven & rule.req_def_mask) == rule.req_def_mask` AND `lhs_sort == node_sort == rhs_sort`. Unguarded partial rewrites (e.g., $1 / 0$) and cross-sort `INST` steps are hard-rejected.
4. **Positional Multi-Output `HyperEdgePool` Matching (`SM-12`):** Multi-output hyperedges store ordered input wires followed by ordered output wires (`out[0], out[1], ..., out[k-1]`). Output matching is strictly positional; swapping `Fredkin` outputs is hard-rejected.

### 4.3 Prefix-Sum Deterministic `union_idx`, Topological `EProofTape` & Pure Module-A `Spec_EProof`
- Within each saturation iteration, Wave32 ballot + exclusive prefix-sum (`popcount(ballot_w32(pred) & ((1u << lane) - 1u))`) assigns deterministic `union_idx` indices to proposed unions; unions are applied in ascending `union_idx` order uniting `max(ra, rb) -> min(ra, rb)` while recording both Borůvka proof-forest edges and a complete topological union log `(na, nb, step_kind, rule_id)` so every congruence/Assoc/AC step is strictly preceded by all justifying child unions.
- When `find(query_lhs) == find(query_rhs)`, the kernel emits a `2048 B` `EProofTape` (`8 x u64` header + up to `62` `4 x u64` steps). `kernels/gpu_bridge.py` packs `(EGraphProblem, EProofTape)` into the self-contained `EProofInstance` `WordSlice` (`[magic, status, N, R, C, S, ql, qr, def_mask_proven, prob_flags] || nodes[N] || rules[4*R] || csr[C] || steps[4*S]`) and compiles it to a Ring-2 Module-A `.slab` (`axiom_mask = 0x0000`, `caps = 0`, verified opposite-CCX `siv3_check_gcc_o2.exe == siv3.exe`) certifying BOTH the full-semantic `SilVM-0` checker (`status == 1 && r0 == 1`) AND the pure mathematical Module-A `Spec_EProof(target_instance)` (`ZERO` `SilVM-0` inside `Spec_EProof`)! All 4 `ANTI-VAC-EPROOF-1..4` `.slab`s import the exact same `Spec_EProof` `DEF` and prove `Spec_EProof(bad_i) -> Empty` + `SilVM-0(bad_i) == 1 -> Empty` on concrete forged `EProofInstance` traps.

### 4.4 `EGraphProblem` (`4096 B`) & `EProofTape` (`2048 B`) Binary ABI
- `EGraphProblem` (`4096 B`): `header[64 B]` (`<16I`: `num_nodes, num_rules, csr_len, max_iters, query_lhs, query_rhs, def_mask_proven, flags, reserved[8]`) + `enodes_lo[128 x u32]` + `enodes_hi[128 x u32]` + `rules[32 x 32 B]` (`<8I`: `rule_id, rule_kind, lhs_op_sort, rhs_op_sort, req_def_mask, lhs_pattern, rhs_pattern, wire_flags`) + `csr_offsets[128 x u32]` + `csr_pool[368 x u32]`.
- `EProofTape` (`2048 B`): `header[64 B]` (`<8Q`: `magic=0x0001334652504500, status, num_steps, query_lhs, query_rhs, def_mask_proven, roots_packed, stats_packed`) + `steps[62 x 32 B]` (`<4Q`: `meta_packed, nodes_packed, from_orig_packed, to_orig_packed`).

---

## 5. Wave32 BFS `PCbO`, Frozen `q10` Math & 3-Archive Pareto (`bb3_lattice_bridge.hip`)

### 5.1 Wave32 BFS `PCbO` (`<= 36` VGPRs, `0` LDS, `0` Scratch)
- Operates over binary formal context $I \subseteq G \times M$ (`|G| <= 64`, `|M| <= 64`, encoded as `attr_extents[64]: u64`).
- `PcboConcept` (`32 B`, `"<QQIIII"`): `(extent: u64, intent: u64, min_attr: u32, depth: u32, extent_pop: u32, intent_pop: u32)`.
- Kernel `bb3_pcbo_bfs_step` maps 1 thread per `(frontier_idx, attr_j)` (`c = gid >> 6`, `j = gid & 63`, zero integer division!), computes closure `new_extent = extent & attr_extents[j]`, `new_intent`, tests Ganter canonicality `((new_intent & ~intent) & prefix_mask(j)) == 0`, and compacts surviving child concepts with `overflow_count` detection.
- Hard AMDGCN budget verified by `verify_v3.py`: **`.vgpr_count <= 36`, `.group_segment_fixed_size == 0`, `.private_segment_fixed_size == 0`**.

### 5.2 Frozen Pure-Integer `ilog2_q10` & `log2_binom_q10`
- `Q10` scale is exact integer `1024` (`1 << 10`).
- `LOG2_LUT_Q10[65]` (`u16[65]`) is frozen as the exact pure-integer nearest-rounded `log2(1 + i/64) * 1024` table (`2^(2k+1) * 64^2048 > (64 + i)^2048`, zero floats) for `i = 0..64`:
  ```text
  [  0,  23,  45,  68,  90, 111, 132, 153, 174, 194, 214, 234, 254, 273, 292, 311,
   330, 348, 366, 384, 402, 419, 436, 454, 470, 487, 504, 520, 536, 552, 568, 584,
   599, 614, 629, 644, 659, 674, 689, 703, 717, 731, 745, 759, 773, 787, 800, 813,
   827, 840, 853, 866, 879, 891, 904, 916, 929, 941, 953, 965, 977, 989, 1001, 1012, 1024]
  ```
- `ilog2_q10(x: u64)`:
  - If `x == 0`: return `0`.
  - `lz = clz64(x)`, `int_part = (63 - lz) << 10`, `norm = x << lz` (MSB at bit 63).
  - `idx = (norm >> 57) & 63`, `sub = (norm >> 49) & 255`.
  - `lo = LUT[idx]`, `hi = LUT[idx + 1]`, `frac = lo + (((hi - lo) * sub) >> 8)`.
  - Return `int_part + frac`.
- `log2_binom_q10(n, k)` (`0 <= k <= n <= 1024`):
  - Exact integer prefix sum `LOG2_FACT_Q10[0] = 0`, `LOG2_FACT_Q10[m] = LOG2_FACT_Q10[m - 1] + ilog2_q10(m)`.
  - `log2_binom_q10(n, k) = LOG2_FACT_Q10[n] - LOG2_FACT_Q10[k] - LOG2_FACT_Q10[n - k]`.

### 5.3 Post-Shrinker `EffDepth`, Bi-Interp-Quotiented `Bridge_Flow`, 3-Archive `S`/`T`/`P` & Dynamical `Gate_T`
- **Post-Shrinker `EffDepth` (`eff_depth_q10`):** Effective algebraic/transducer depth measured strictly *after* redundant-op / unreachable-state shrinking (so bloated dead-code expressions cannot inflate depth).
- **Bi-Interp-Quotiented `Bridge_Flow` (`bridge_flow_q10`):** Counts directed `AnchorBits` implication reachability strictly across distinct `AnchorBits` quotient classes (`AnchorBits(A) != AnchorBits(B)`), eliminating clone-duplication inflation.
- **3-Archive `S`/`T`/`P` ($d \le 2$ $\epsilon$-Pareto, `epsilon_q10 = 16`):**
  - **Archive `S` (Structural/Dynamical Map):** MAP-Elites grid keyed by `(family_id, sym_bin, orbit_mixing_class, quotient_lattice_id)`, keeping the lowest-complexity / highest-MDL elite per cell.
  - **Archive `T` (Theories/Laws):** $d \le 2$ $\epsilon$-Pareto frontier over `(mdl_score_q10, -eff_depth_q10)` restricted to candidates passing `Gate_T` (algebraic `HAS_MODEL_GE2` + `sat_popcount >= 64`, OR dynamical `GPSYNC_T1 & GPSYNC_T2` + `sat_popcount >= 64` + non-trivial `(sym_bin, orbit_class, quotient_id)`).
  - **Archive `P` (Proofs & Bridges):** $d \le 2$ $\epsilon$-Pareto frontier over `(bridge_flow_q10, -raw_complexity_q10)`.
- **`ArchiveScoreRec` (`64 B`, `"<QIIIIIIIIIIQQ"`):** `(canon_key, work_id, local_idx, info_bits_q10, mdl_score_q10, bridge_flow_q10, eff_depth_q10, archive_s_bin, archive_mask, pareto_rank, dyn_desc, neg_inv_lsh_fold, score_hash64)`.

---

## 6. Frozen `kernels/gpu_bridge.py` Entrypoints

`kernels/gpu_bridge.py` exports the canonical Cert-Plane API consumed by `run_bb3_genesis.py` and `tests/test_gpu_replay_v3.py`:
- `build_anchor_probes() -> Tuple[bytes, Tuple[int, ...]]` (`AnchorProbeCID` + `512` `u64` words from `BLAKE3_derive("SG3:ANCHOR", i)`).
- `build_dynamic_probes(cegar_seeds=()) -> Tuple[bytes, Tuple[int, ...]]` (`DynamicProbeCID` + `512` `u64` words).
- `bb3_genesis_run(runner, seed, epoch, work_start, work_count, *, kernel_id=1, proposals=b"", ai_slots=b"", anchor_probes=None, dynamic_probes=None, filter_mode=0, physical_chunk=None, init_cap=None, synthetic_sync_ns=None)` -> `GenesisResult(candidates_bytes, candidates_blake3, emitted_count, retry_count, sublaunch_count, sync_decisions)`.
- `cpu_genesis_run(...)` -> bit-exact CPU reference replay returning identical `GenesisResult`.
- `bb3_egraph_run(runner, problems_bytes, *, physical_chunk=None)` / `cpu_egraph_run(problems_bytes)` -> `EGraphResult(tapes_bytes, tapes_blake3, proved_count)`.
- `bb3_pcbo_run(runner, attr_extents_64, max_depth=4, init_cap=1024)` / `cpu_pcbo_run(...)` -> `PcboResult(concepts_bytes, concepts_blake3, total_concepts)`.
- `bb3_lattice_score_run(runner, candidates_bytes, *, epsilon_q10=16, physical_chunk=None)` / `cpu_lattice_score_run(...)` -> `ScoreResult(scores_bytes, scores_blake3, archive_s_count, archive_t_count, archive_p_count)`.
- `compile_eproof_tape_to_slab(problem_bytes, tape_bytes)` & `build_eproof_antivac_slabs()` -> Ring-2 `.slab` builders verified by opposite-CCX `siv3_check_gcc_o2.exe == siv3.exe`!
