# Unified Architecture Plan: `math-big-bang-v2` × `math-items`
*(Pure Silicon Binary Math Discovery Engine + Lean 4 Replacement — Consolidated Canonical Spec)*

> **Single Unified Workspace:** `c:\Users\devin\Desktop\math\math-big-bang-v2\` (all heavy binaries, Cargo `target/`, `.hsaco`, and `.mpak` stress caches on `E:\math-big-bang-v2\`).
> **Consolidated From:** Sibling session `0f00f249` (`math-items` Lean 4 replacement plan) + `math-big-bang-v2` (GPU multi-realm discovery & cross-realm bridge engine) + User-approved Corrections 1–3 (`2026-11-21`).
> **Core Primitive:** **Items** — pure, immutable, content-addressed, composable binary math, proof, and executable function units (`ItemCID = BLAKE3-256`).
> **Hardware Priority:** AMD ROCm/HIP (`gfx1100` / Radeon RX 7900 XTX) first, with bit-exact host CPU replay (`g++` / Rust `no_std` / standalone C99 `< 2,500 LOC`) and portable headers ready for CUDA/SPIR-V.
> **Design Priority:** **AI-First & GPU-First Always** (in-VRAM GPU proof environment & finite-model counterexample killer; human syntax strictly a thin view layer).
> **Axiomatic Baseline:** **100% Pure Silicon Constructive Binary Math (`axiom_mask = 0x0000`)** — zero floats in TCB, zero Lean 4 runtime dependency, zero ad-hoc domain opcodes in the TCB. *(Per `AGENTS.md`, "units" remains internal/local workspace naming unless explicitly changed for public releases.)*

---

## 1. Unified Three-Tier `Item-Core-0` Atom Architecture (Frozen Core ISA)

| Core Tier | Frozen Atoms Included | Role in Unified System |
| :--- | :--- | :--- |
| **Tier 0A: Explicit-Witness Dependent Core (`EW-CIC`)** | `Sort`, `Var` (De Bruijn), `Const(ItemCID)`, `App`, `Lam`, `Pi`, `Let`, `Subst`, `Ind`/`Ctor`/`Rec`, `Cast(conv_witness)`, `ProofIrrel` | Full dependent type theory expressive power (polymorphism, unbounded quantifiers, proofs-as-items, zero `Type:Type`, strict universe hierarchy `Sort(i) : Sort(i+1)`). Every rule checks in **O(1)** time with zero recursion. Eliminates Lean 4 completely. |
| **Tier 0B: Big Bang Binary Structural Atoms + `P_SYNC`** | `Bit0`, `Bit1`, `Mux`, `BinZero`, `BinOne`, `BinScan` ($k$-bit state, $k \le 4$), `BinRec`, + **`PSyncWitness` O(1) kernel rule** | Preserves Big Bang's zero-seed autonomous discovery (`BBit` + canonical leading-zero-free `BPos`/`BBin`) and embeds `P_SYNC` finite-state product-automaton bisimulation (up to 16 states) directly as a kernel-checked universal proof rule. |
| **Tier 0C: Silicon Word-Accelerated Exact ALU** | `U64` (exact 64-bit word mod 2^64, isomorphic to 64-bit `BBin` slice), `WordSlice` (immutable `U64` limb array), total exact ALU ops (`add_carry`, `sub_borrow`, `mul_wide`, `and`, `or`, `xor`, `shl`, `shr`, `eq`, `lt`, `clmul_wide` — zero C UB on shifts >= 64 or div/mod by 0) | Drives multi-limb `BigInt`, `Q`, `S256`/`S512`/`S1024` dyadic balls, `F_2[x]` polynomials, finite-model witnesses, and exact matrices at full native AMD `gfx1100` 64-bit silicon speed. |

> **Strict TCB Minimality Rule (Correction 1):** No ad-hoc domain opcodes (`BITREL_AXIOM_CERT`, `CAYLEY_AXIOM_CERT`, `GALOIS_CERT`, `HOM_CONGRUENCE_CERT`, etc.) may ever enter the `Item-Core-0` TCB. Finite witnesses and realm theorems are expressed strictly in Tier 0A/0B/0C DAGs, with extra metadata kept strictly in non-critical `ADVISORY` TLV sections.

---

## 2. Canonical `SLIR v1.0` Binary Wire Format (`.mpak`)

Fixed little-endian, 64-byte cache-line aligned, zero pointers, zero parsing — identical on disk, RAM, and AMD `gfx1100` VRAM.

### 2.1 `MpakHeader` (128 Bytes = 2 Cache Lines)

| Offset | Size | Field | Purpose |
| :--- | :--- | :--- | :--- |
| `0..8` | 8 B | `magic` | `ITEM\x00\x00\x01\x00` |
| `8..12` | 4 B | `format_major`, `format_minor` | Container format SemVer (`u16 = 1`, `u16 = 0`) |
| `12..16` | 4 B | `core_isa_version`, `flags` | Frozen `Item-Core-0` version (`1`), alignment/encoding flags |
| `16..24` | 8 B | `required_capabilities` | Bitmask of required `CRITICAL` extensions (`0` = pure `Item-Core-0`) |
| `24..32` | 8 B | `axiom_mask` | Transitive closure of logical axioms (`0x0000` = 100% pure silicon constructive) |
| `32..48` | 16 B | `section_dir_offset`, `section_count`, `item_count` | 64-byte aligned TLV section directory & exported item count |
| `48..64` | 16 B | `total_file_bytes`, `arena_bytes` | Exact bounds check before `mmap` / VRAM DMA |
| `64..96` | 32 B | `content_merkle_root` | **BLAKE3-256 over `CRITICAL` sections only** (canonical mathematical `ItemCID`) |
| `96..128` | 32 B | `file_blake3_mac` | **BLAKE3-256 over entire file** (with bytes `96..128` zeroed during MAC computation) |

### 2.2 16-Byte Structure-of-Arrays (SoA) DAG Node Layout
Coalesced for AMD `gfx1100` Wave32/Wave64 and CPU AVX2/AVX-512:
- `node_tag: [u8; N]` — frozen Tier 0A / 0B / 0C opcode (`0..63`).
- `node_flags: [u8; N]` — immutable verified properties (`IS_PROP`, `IS_CLOSED`, `IS_NATIVE_VAL`, `IS_CANONICAL`).
- `node_meta: [u16; N]` — immediate parameter (De Bruijn count, constructor tag, ALU sub-op, `BIN_SCAN` mode/state-width, universe level ID).
- `node_a: [u32; N]`, `node_b: [u32; N]`, `node_c: [u32; N]` — strictly topological child node IDs (`< self_id`), limb-pool offsets, and bottom-up verified type node IDs.
- **Footprint:** **16 bytes/node** -> 100M deduplicated nodes = 1.6 GB flat contiguous RAM/VRAM.

### 2.3 Verified Item Descriptor (`ItemEntry`)
- `signature_cid: [u8; 32]` (BLAKE3-256 of type + statement + `axiom_mask` — invariant under proof edits -> **0 downstream rebuilds**).
- `body_cid: [u8; 32]` (BLAKE3-256 of proof term or computational body).
- `axiom_mask: u64` (`0` = pure constructive silicon).
- `certified_law_mask: u64` (`LAW_COMM`, `LAW_ASSOC`, `LAW_ID0`, `LAW_ANNIH0`, `LAW_IDEMP`, `LAW_NILPOT`, `LAW_CANCEL`, `LAW_INVOL`, etc. — **every set bit backed by a kernel-verified proof `ItemCID`**).
- `root_type_node: u32`, `root_proof_node: u32`.

### 2.4 Permanent Backwards AND Forwards Compatibility + Zero Data Loss
1. **Identity by `ItemCID` (`BLAKE3-256`):** Human names, docs, source spans, and AI embeddings live strictly in `ADVISORY` TLV sections (`Name -> ItemCID`).
2. **Backwards Compatibility:** `Item-Core-0` (~36 frozen opcodes) and `MABI-1` calling convention are frozen at `v1.0` forever.
3. **Forwards Compatibility:** Unknown `ADVISORY` TLV sections are skipped safely without invalidating `content_merkle_root`; published packs always carry the lowered `Item-Core-0` proof stream and portable `MABI-1` bytecode stream alongside any newer extensions.
4. **Crash-Safe Store:** Atomic temp-write + `fsync` + rename CAS + BLAKE3-framed WAL.

---

## 3. Unified Repository Layout (`c:\Users\devin\Desktop\math\math-big-bang-v2\`)

```text
math-big-bang-v2/
  Cargo.toml                      # Rust 2024 workspace (target dir on E:\math-big-bang-v2\cargo-target)
  spec/                           # Canonical SLIR v1.0, Item-Core-0, MABI-1 specs + unified plan
  check/
    bb2_unit_check.c              # Standalone < 2,500 LOC C99 reference Item-Core-0 verifier (TCB anchor)
  crates/
    item-wire/                    # Zero-copy mmap .mpak, 16B SoA tables, BLAKE3 CAS, crash-safe WAL
    item-kernel/                  # no_std Rust parallel wavefront CPU verifier (Tiers 0A + 0B + 0C)
    item-gpu-hip/                 # Rust host driver for AMD gfx1100 .hsaco + GPU slot lease + replay
    item-ai-env/                  # AI-first 16B binary actions, 64B CoW arena, in-VRAM 65k rollout engine
    item-math-core/               # Pure silicon math items (Big Bang bootstrap, multi-realm universe, BigInt/Q/DyadicBall/F2[x]/LRAT)
    item-codegen/                 # MABI-1 deterministic register VM + native CPU + verified HIP codegen
    item-elab/                    # Pure parallel elaborator, flat structural bundles, zero-cascade incremental builds
    item-surface/                 # Thin human syntax parser/printer (pure view over SLIR + ADVISORY names)
    item-cli/                     # `item` CLI (verify, inspect, ai-serve, build, bench, cas-check)
  kernels/
    item_verify.hip               # AMD gfx1100 opcode-bucketed warp-coherent Item-Core-0 verifier
    item_ai_sim.hip               # AMD gfx1100 65,536-state in-VRAM CoW proof simulator + on-chip P_SYNC/ALU closer
    bb2_realms.hip                # Stage 1: exhaustive bit-packed relations/orders/topologies + 20-axiom algebras
    bb2_bridges.hip               # Stage 2: Galois/Birkhoff/congruence/functorial bridges + simplicial homology, diff rings, finite metrics
    bb2_conjecture_gpu.hip        # Stage 3: expanded medium+infinite counterexample killer + unseeded axiom/variety discovery + MDL/MAP-Elites
  units/                          # Python Item-Core-0 reference encoder/verifier + core universe builders
  gpu_runtime.py                  # Zero-float AMD HIP driver + Global\CodexThetaDisplayGPU-slots-v1 lease + GPU-BOARD.md
  run_stage1_realms.py            # Big Bang 2.0 Stage 1 driver
  run_stage2_bridges.py           # Big Bang 2.0 Stage 2 driver
  run_stage3_discover_and_prove.py# Big Bang 2.0 Stage 3 autonomous discovery -> verified .mpak items
  verify_bb2.py                   # Master triple-checker, zero-float, zero-Lean, coverage & novelty auditor
  evidence/                       # Compact (< 1 MB) verified JSON receipts, model banks, coverage & frontier reports
  benchmarks/                     # Throughput, RAM, gfx1100 occupancy, and backwards/forwards compat suites
```

---

## 4. Integrated Execution Roadmap & Quantified Exit Gates

- **Wave 1 (Active Now — Foundation & C99 TCB Anchor):**
  - `bb2-stage1-realms`: `gpu_runtime.py`, `kernels/bb2_realms.hip`, `run_stage1_realms.py` (bit-packed relations up to $n = 5$ + 20-axiom algebra/perturbation explorer on $n = 2..6$, bit-exact GPU == CPU == Python).
  - `bb2-item-core`: canonical `SLIR v1.0` spec, standalone `< 2,500 LOC` C99 `Item-Core-0` reference verifier (`check/bb2_unit_check.c`, pure `EW-CIC` + `P_SYNC` + `U64` ALU + `BLAKE3-256`, zero ad-hoc domain opcodes), Python independent verifier, constructive core universe + 6 bridge `.mpak` items (`axiom_mask = 0x0000`), and full adversarial mutant battery.
  - **Immediate Gate 1 (`@reviewer`, `gemini-4-neon-xhigh`):** Adversarial TCB soundness red-team hunting for `False` derivations, De Bruijn capture bugs, `Cast`/`P_SYNC` bypasses, C99 UB, or BLAKE3/law-mask tampering before freezing `SLIR v1.0` opcodes.
- **Wave 2A (Triple-Verified TCB — Rust `no_std` CPU + AMD `gfx1100` Wavefront GPU Verifier + Crash-Safe CAS/WAL):**
  - `crates/item-wire/` (zero-copy `mmap` `.mpak`, atomic BLAKE3 CAS, crash-safe WAL, `item inspect` disassembler) + `crates/item-kernel/` (`no_std` Rust parallel wavefront verifier) + `crates/item-cli/`.
  - `kernels/item_verify.hip` + `crates/item-gpu-hip/` (opcode-bucketed warp-coherent AMD `gfx1100` wavefront verifier).
  - **Gate 2A:** 100% bit-exact parity across **all 4 checkers** (`item_verify.hip` GPU == `item-kernel` Rust == `bb2_unit_check.c` C99 == Python) on all valid + adversarial mutated `.mpak` packs; `SIGKILL` WAL/CAS crash recovery tests pass; zero floats in TCB.
- **Wave 2B (Big Bang 2.0 GPU Cross-Realm Bridges, Added Realms & Unseeded Discovery):**
  - `bb2-stage2-bridges`: `kernels/bb2_bridges.hip` + `run_stage2_bridges.py` — Galois adjunctions, Birkhoff distributive lattices, congruence quotients, functorial bridges, PLUS **Simplicial Chain Complexes ($\partial^2 = 0$, exact Betti numbers & Euler–Poincaré $\chi$)**, **Differential Rings (Leibniz rule, $\ker D$, Wronskian)**, and **Finite Metric Spaces (ultrametric, tree-metric, graph shortest-path metric)** -> verified `.mpak` units.
  - `bb2-stage3-discover`: `kernels/bb2_conjecture_gpu.hip` + `run_stage3_discover_and_prove.py` — **Expanded Medium & Infinite Witness Bank** ($Q _ 8, D _ 4, A _ 4, S _ 4, A _ 5, \mathbb{F} _ 8, \mathbb{F} _ 9, M _ 2(\mathbb{F} _ 2), M _ 2(\mathbb{Z}), \mathbb{Z}, \mathbb{F} _ 2[x]$) + **Unseeded GPU Axiom & Derived-Operation Discovery Loop** + E-graph/`P_SYNC` prover compiling proved laws & separation witnesses into verified `.mpak` items + DreamCoder MDL proof compression + MAP-Elites diversity archive + Frontier Gap mining.
- **Wave 3 (AI-First In-VRAM GPU Proof Engine & Pure Silicon Math Core — `math-items` Phases 3–4):**
  - `crates/item-ai-env/` + `kernels/item_ai_sim.hip`: 16-byte binary action protocol, legal action masks, 64-byte CoW arena branching, 65,536-state in-VRAM `gfx1100` rollout simulator, on-chip `P_SYNC` & ALU auto-closers, GPU premise & `certified_law_mask` index, in-VRAM finite-model counterexample killer, and zero-copy HIP device-pointer tensor bridge.
  - `crates/item-math-core/`: Native zero-Lean Big Bang Epoch 0–6 bootstrap (`MUX`/`BIN_SCAN`/`BIN_REC`/`P_SYNC`), proven `BBin <-> U64/WordSlice` limb bridge, certified `BigInt`, `Q`, `DyadicBall` (`S256`/`S512`/`S1024`), `F_2[x]` carry-less twin, NTT, and GPU-verified LRAT checker — all verified `.mpak` units.
- **Wave 4 (Composable `MABI-1` Codegen, Backwards/Forwards Compatibility, Parallel Elaborator, & Final Audit — `math-items` Phases 5–7):**
  - `crates/item-codegen/`: Portable deterministic `MABI-1` register VM + native CPU (`x86_64`) + verified AMD HIP GPU kernel codegen + frozen `v1.0 <-> v1.1-ext` golden compatibility matrix.
  - `crates/item-elab/` + `crates/item-surface/`: Pure parallel elaborator (`ContextCID`, flat structural bundles, `SignatureCID` zero-cascade rebuilds) + thin bidirectional human syntax view over `.mpak` + `ADVISORY` names.
  - `verify_bb2.py`, `benchmarks/`, `README.md` (Mother-Structure Coverage Matrix, Cross-Realm Bridge Graph, Frontier Gap Report, Novelty Report, and Throughput/Memory Benchmarks), plus final full read-only audit by **`@reviewer` (`gemini-4-neon-xhigh`)**.
