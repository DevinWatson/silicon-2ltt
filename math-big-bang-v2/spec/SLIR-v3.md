# SLIR v3.3 — Item Binary Intermediate Representation & Wire Specification

**Status:** FROZEN (Phase 1A, Clean-Sheet Master Plan v3.3)
**Scope:** Exact byte-level wire format for `.slab` (`ProofSlab`), cryptographic hashing (`BLAKE3-256`), syntactic `canon_hash`, `ClaimCID`/`DefCID`, Zone-B AI TLVs, acyclic rank-ordered product-semilattice CRDT, Windows-safe sharded CAS & tamper-evident WAL, and standalone Checker CLI / `R_N` ABI.
**Companion Typing & Semantics Spec:** [2LTT-SILICON-A.md](2LTT-SILICON-A.md)

> [!IMPORTANT]
> Clean-room Checkers A (`check/siv3_check.c`) and B (`crates/siv3-kernel/`) MUST be implemented strictly from this specification and `spec/2LTT-SILICON-A.md` without cross-reading each other or `units/slir_v3.py`. Every multi-byte integer in this specification is **little-endian (LE)** unless explicitly noted as a hex CLI string.

---

## 1. Container Model, Endianness & Hard Slab Limits

1. **Units:**
   - **`.slab` (`ProofSlab`):** The atomic TCB verification unit. Composed of **Zone A** (exact bytes `[0 .. zone_a_len)`, cryptographically bound into `content_merkle_root` and verified by the TCB) followed optionally by **Zone B** (bytes `[zone_a_len .. file_len)`, advisory metadata & AI TLVs, strictly ignored by Checkers A & B at `+0 LOC`).
   - **`.mpak`:** Phase-2+ non-TCB multi-slab archive bundle (unpacked into individual `.slab` blobs prior to TCB verification).
   - **Zone C (`LOCAL_EXEC_CACHE`):** External host caches, `.mtraj`/`.mpay` trajectories, native JIT/GPU buffers; NEVER stored inside `.slab` and NEVER hashed into any mathematical CID.
2. **Endianness:** All fixed-width integers (`u16`, `u32`, `u64`, `i8`) on disk, in TLV payloads, in `canon_hash` preimages, in `ClaimCID`/`DefCID`/`proof_cid`, in `R _ 0`/`R _ {k+1}`, and in CAS/WAL frames are **little-endian**.
3. **Hard Streaming Limits:**
   - `MAX_ZONE_A_LEN = 33_554_432` (`32 MiB = 2^25` bytes).
   - `MIN_ZONE_A_LEN = 4096` (`4 KiB`). `zone_a_len` MUST be a multiple of `4096`.
   - `file_len >= zone_a_len` (no upper bound imposed by TCB on `file_len`; large Zone-B payloads NEVER split TCB parity).
   - `MAX_SLAB_NODES = 16_777_216` (`2^24` total DAG nodes summed across all `ImportSig` AST slices and all items in the slab).
   - `MAX_ITEM_COUNT = 1_048_576` (`2^20`), `item_count >= 1`.
   - `MAX_TLV_COUNT = 64` in Zone A, `tlv_count >= 1`.
   - `MAX_IMPORT_SIGS = 65_536` (`2^16`, stored as `u32`).
   - `MAX_UNIV_ARITY = 64`.
   - `MAX_SLICE_WORDS = 2_097_152` (`2^21` `u64` words = `16 MiB` per `WordSlice`).

---

## 2. Zone-A 64-Byte Header (`offset 0..64`)

| Offset | Size | Type | Field | Exact Constraint |
|---:|---:|---|---|---|
| `0` | `8` | `[u8; 8]` | `magic` | Exact ASCII+bytes `4D 53 4C 42 03 01 00 00` (`"SLAB\x03\x01\x00\x00"`). |
| `8` | `4` | `u32` | `proto` | Exact `0x00000301` (`769`). |
| `12` | `4` | `u32` | `flags` | MUST be `0x00000000` (all bits reserved-zero). |
| `16` | `8` | `u64` | `slab_caps` | Capability bitmask required by this slab. Module A MUST reject if `slab_caps != 0`. (`bit 0 = 0x0001` reserved for Phase-3B `CAP_CUBICAL_I`.) |
| `24` | `4` | `u32` | `zone_a_len` | `4096 <= zone_a_len <= 33_554_432`, `(zone_a_len & 4095) == 0`, and `file_len >= zone_a_len`. |
| `28` | `4` | `u32` | `item_count` | `1 <= item_count <= 1_048_576`. |
| `32` | `2` | `u16` | `tlv_count` | `1 <= tlv_count <= 64`. |
| `34` | `30` | `[u8; 30]` | `pad` | MUST be all `0x00` bytes. |

`content_merkle_root` is NEVER stored inside Zone A (preventing hash circularity). It is defined as:

```text
content_merkle_root = BLAKE3_derive("SLIR3:SLAB", zone_a[0 .. zone_a_len])
```

---

## 3. Zone-A TLV Directory & Payload Layout

Immediately following the 64-byte header (at offset `64`), Zone A contains `tlv_count` directory entries of **16 bytes each**:

| Offset | Size | Type | Field | Exact Constraint |
|---:|---:|---|---|---|
| `0` | `2` | `u16` | `tag` | Strictly ascending unique known Zone-A tag (`tlv[i].tag > tlv[i-1].tag`). |
| `2` | `2` | `u16` | `flags` | MUST be `0x0001` (`TLV_FLAG_CRITICAL`). Any other value is rejected (`ERR TLV 302`). |
| `4` | `4` | `u32` | `off` | Byte offset from start of Zone A; MUST be 64-byte aligned (`(off & 63) == 0`). |
| `8` | `4` | `u32` | `len` | Exact payload byte length; `off + len <= zone_a_len` (checked in `u64` to prevent `u32` overflow). |
| `12` | `4` | `u32` | `pad` | MUST be `0x00000000`. |

### 3.1 Alignment, Non-Overlap, Zeroed-Gap Invariants & Exact TLV Check Order

Let `dir_end = 64 + 16 * tlv_count` and `align64(x) = (x + 63) & ~63`. Stage 3 (`TLV`) validates the Zone-A TLV directory and table headers in this **exact deterministic order** (guaranteeing identical `ERR TLV` codes on multi-fault slabs):
1. **Directory bounds (`301`):** Assert `dir_end <= zone_a_len`.
2. **Per-entry directory scan (`i = 0 .. tlv_count - 1`):** For each entry `i` in order, check:
   - `flags == 0x0001` and `pad == 0` (`ERR TLV 302`, `item_idx = i, node_idx = 0`),
   - known Zone-A tag in `0x0001..0x0007` (`ERR TLV 303`, `item_idx = i, node_idx = tag`),
   - strictly ascending unique tag (`i == 0 || tlv[i].tag > tlv[i - 1].tag`) (`ERR TLV 304`, `item_idx = i, node_idx = tag`),
   - 64-byte alignment `(off & 63) == 0`, non-overlap (`off >= align64(dir_end)` for `i == 0`, `off >= align64(prev_end)` for `i > 0`), and `u64` overflow-safe bounds `(u64)off + (u64)len <= (u64)zone_a_len` (`ERR TLV 305`, `item_idx = i, node_idx = 0`).
3. **Zeroed gaps (`306`):** After all `tlv_count` directory entries pass steps 1–2, assert every gap byte equals `0x00` (eliminating covert channels and unhashed padding malleability):
   - `[dir_end .. tlv[0].off)`
   - `[tlv[i - 1].off + tlv[i - 1].len .. tlv[i].off)` for all `1 <= i < tlv_count`
   - `[tlv[tlv_count - 1].off + tlv[tlv_count - 1].len .. zone_a_len)`
4. **Required TLVs (`307`):** Assert `0x0006` (`ITEM_TABLE`) and `0x0007` (`ITEM_DAG_ARENA`) are present, and if `0x0001` has `count > 0`, assert `0x0004` (`IMPORT_AST_ARENA`) is present.
5. **Table header/stride lengths (`308`), empty Phase 1–3 cut tables (`309`), `ItemEntry` field validation (`310`), and Stage-3 count/node limits (`311`):**
   - Stage 3 (`TLV 311`) checks `import_sig_count <= 65536` and `sum _ {k=0}^{item_count-1} item[k].node_count <= 2^24`.
   - The combined slab node total `sum(item.node_count) + sum(imp.node_count) <= 2^24` is checked incrementally during Stage 4 (`IMPORT`) as each `ImportSig` slice header is read, rejecting overflow with **`ERR IMPORT 404` (`imp_idx, 0`)** (strictly preserving `TLV (3xx) -> IMPORT (4xx)` monotonicity).

### 3.2 Exact Zone-A TLV Registry (`0x0001`–`0x0007`)

| Tag (Hex) | Tag (Dec) | Name | Required? | Exact Payload Framing |
|---|---:|---|---|---|
| `0x0001` | `1` | `TLV_CRIT_IMPORT_SIGS` | Optional (default count `0`) | `count:u32, pad:u32=0`, followed by `count` entries of **64 B `ImportSigEntry`**. Exact `len == 8 + 64 * count`, `count <= 65536`. |
| `0x0002` | `2` | `TLV_CRIT_IMPORT_CUTS` | Optional (default count `0`) | `count:u32, pad:u32=0`, followed by `count` entries of **128 B `ImportCutEntry`**. Exact `len == 8 + 128 * count`. **Phases 1–3: MUST reject if `count != 0` (`ERR TLV 309`).** |
| `0x0003` | `3` | `TLV_CRIT_EXPORT_CUTS` | Optional (default count `0`) | `count:u32, pad:u32=0`, followed by `count` entries of **64 B `ExportCutEntry`**. Exact `len == 8 + 64 * count`. **Phases 1–3: MUST reject if `count != 0` (`ERR TLV 309`).** |
| `0x0004` | `4` | `TLV_CRIT_IMPORT_AST_ARENA` | Required iff `import_sig_count > 0` | Disjoint contiguous serialized DAG slices for `ImportSigEntry[0..import_sig_count-1]`. If `import_sig_count == 0`, may be omitted or present with `len == 0`. |
| `0x0005` | `5` | `TLV_CRIT_WORD_SLICES` | Optional (default `0` words) | Raw 64-byte-aligned array of LE `u64` words. Exact `len % 8 == 0`; `arena_word_count = len / 8`. |
| `0x0006` | `6` | `TLV_CRIT_ITEM_TABLE` | **REQUIRED** | Exact `item_count` entries of **64 B `ItemEntry`**. Exact `len == 64 * item_count`. |
| `0x0007` | `7` | `TLV_CRIT_ITEM_DAG_ARENA` | **REQUIRED** | Contiguous serialized DAG frames for `ItemEntry[0..item_count-1]`. |

---

## 4. Exact Entry Layouts (`ImportSig`, `ImportCut`, `ExportCut`, `ItemEntry`)

### 4.1 `ImportSigEntry` (64 Bytes, `TLV 0x0001`)

| Offset | Size | Type | Field | Constraints |
|---:|---:|---|---|---|
| `0` | `32` | `[u8; 32]` | `cid` | Expected `ClaimCID` (if `kind == 0`) or `DefCID` (if `kind == 1`); recomputed from `ImportAstArena` slice and checked equal (`ERR IMPORT 407`). |
| `32` | `8` | `u64` | `caps` | `(caps & ~slab_caps) == 0`; Module A rejects `caps != 0`. |
| `40` | `8` | `u64` | `axiom_mask` | Module A rejects `axiom_mask != 0`. |
| `48` | `4` | `u32` | `max_rank` | Declared rank upper bound. Must be `>= lower_bound` from imports referenced inside this entry's AST slice (`ERR IMPORT 406`). |
| `52` | `2` | `u16` | `univ_arity` | `<= 64`. |
| `54` | `2` | `u16` | `kind_flags` | `bits[1:0]`: `0 = THM`, `1 = DEF` (`2, 3` invalid). `bit 2` (`0x0004`): `KIND_FLAG_PRELUDE_TIER0` (Phase-4 hot-shard broadcast hint; accepted and ignored by TCB). `bits[15:3]`: MUST be `0`. |
| `56` | `4` | `u32` | `ast_off` | Byte offset into `TLV_CRIT_IMPORT_AST_ARENA`. Strictly contiguous: `entry[0].ast_off == 0`, `entry[i].ast_off == entry[i-1].ast_off + entry[i-1].ast_len`. |
| `60` | `4` | `u32` | `ast_len` | Byte length of slice; final `ast_off + ast_len == import_ast_arena.len`. |

**`ImportAstArena` Slice Framing:**
- For `kind == 0 (THM)`: `node_count:u32` (`>= 1`), `type_root:u32` (`< node_count`), followed by `node_count` DAG nodes consuming exact `ast_len` bytes.
- For `kind == 1 (DEF)`: `node_count:u32` (`>= 1`), `type_root:u32` (`< node_count`), `body_root:u32` (`< node_count`), followed by `node_count` DAG nodes consuming exact `ast_len` bytes.
- Inside slice `i`:
  - `00`-local refs are **slice-local** and strictly backward: `j < cur_node_idx`.
  - `01`-import refs and `OP_CONST` refs MUST be strictly prior: `imp_ref < i` (guaranteeing acyclicity of `ImportSigTable`).
  - For every referenced `j < i`: `(imp[j].caps & ~imp[i].caps) == 0` and `(imp[j].axiom_mask & ~imp[i].axiom_mask) == 0`.
  - Intra-slab cross-item dependencies MUST route through `ImportSigTable` (each item's local DAG is strictly self-scoped).

### 4.2 `ImportCutEntry` (128 Bytes, `TLV 0x0002`, Phase-4 Reserved)

| Offset | Size | Type | Field | Notes |
|---:|---:|---|---|---|
| `0` | `32` | `[u8; 32]` | `producer_slab_cid` | `content_merkle_root` of producing `.slab`. |
| `32` | `32` | `[u8; 32]` | `cut_sig_cid` | `ClaimCID` or `DefCID` exported at `producer_export_idx`. |
| `64` | `8` | `u64` | `caps` | Required capability mask. |
| `72` | `8` | `u64` | `axiom_mask` | Required axiom mask. |
| `80` | `4` | `u32` | `rank` | Producer's certified rank. |
| `84` | `2` | `u16` | `univ_arity` | Universe parameter arity (`<= 64`). |
| `86` | `2` | `u16` | `flags` | `bits[1:0] ∈ {0=THM, 1=DEF}`, upper bits reserved zero. |
| `88` | `4` | `u32` | `producer_export_idx` | Index into producer's `ExportCutTable`. |
| `92` | `4` | `u32` | `ast_off` | Byte offset into `ImportAstArena`. |
| `96` | `4` | `u32` | `ast_len` | Byte length of cut signature AST slice. |
| `100` | `28` | `[u8; 28]` | `reserved_zero` | MUST be all `0x00`. |

**Phases 1–3 Rule:** `TLV_CRIT_IMPORT_CUTS` MUST either be absent or have `count == 0` (`len == 8`, `pad == 0`). Non-empty tables are rejected with `ERR TLV 309`.

### 4.3 `ExportCutEntry` (64 Bytes, `TLV 0x0003`, Phase-4 Reserved)

| Offset | Size | Type | Field | Notes |
|---:|---:|---|---|---|
| `0` | `32` | `[u8; 32]` | `cut_sig_cid` | Exported `ClaimCID` or `DefCID`. |
| `32` | `4` | `u32` | `item_idx` | Local item index (`< item_count`). |
| `36` | `4` | `u32` | `rank` | Item's certified rank. |
| `40` | `8` | `u64` | `caps` | Item's capability mask. |
| `48` | `8` | `u64` | `axiom_mask` | Item's axiom mask. |
| `56` | `2` | `u16` | `univ_arity` | Item's universe arity (`<= 64`). |
| `58` | `2` | `u16` | `flags` | `bits[1:0] ∈ {0=THM, 1=DEF}`, upper bits reserved zero. |
| `60` | `4` | `[u8; 4]` | `reserved_zero` | MUST be all `0x00`. |

**Phases 1–3 Rule:** `TLV_CRIT_EXPORT_CUTS` MUST either be absent or have `count == 0` (`len == 8`, `pad == 0`). Non-empty tables are rejected with `ERR TLV 309`.

### 4.4 `ItemEntry` (64 Bytes, `TLV 0x0006`)

| Offset | Size | Type | Field | Exact Constraint |
|---:|---:|---|---|---|
| `0` | `4` | `u32` | `kind_flags` | `bits[1:0] ∈ {0=THM, 1=DEF}`; `bits[31:2] == 0`. |
| `4` | `2` | `u16` | `univ_arity` | `<= 64`. |
| `6` | `2` | `u16` | `pad0` | MUST be `0`. |
| `8` | `8` | `u64` | `caps` | `(caps & ~slab_caps) == 0`; Module A rejects `caps != 0`. |
| `16` | `8` | `u64` | `axiom_mask` | Module A rejects `axiom_mask != 0`. |
| `24` | `4` | `u32` | `dag_off` | Byte offset into `TLV_CRIT_ITEM_DAG_ARENA`. Strictly contiguous: `item[0].dag_off == 0`, `item[k].dag_off == item[k-1].dag_off + item[k-1].dag_len`. |
| `28` | `4` | `u32` | `dag_len` | Byte length of item `k`'s DAG frame (`>= 1`); final end `== item_dag_arena.len`. |
| `32` | `4` | `u32` | `node_count` | `1 <= node_count <= 2^24`; sum across slab `<= 2^24`. |
| `36` | `4` | `u32` | `type_root` | `< node_count`. |
| `40` | `4` | `u32` | `body_root` | `< node_count` (proof root if `THM`, definition body root if `DEF`). |
| `44` | `20` | `[u8; 20]` | `reserved_zero` | MUST be all `0x00`. |

---

## 5. DAG Node Framing, Minimal ULEB128 & 2-Bit LSB Operand Tags

Each DAG frame (in `ItemDagArena` or `ImportAstArena`) encodes `node_count` consecutive DAG nodes indexed `cur_node_idx = 0, 1, ..., node_count - 1`. Each node starts with a 1-byte opcode `op: u8` followed by its opcode-specific payload and `TermRef` operands (exact table in `spec/2LTT-SILICON-A.md` §3).

### 5.1 Minimal ULEB128 (`uleb32`)

Every variable-length unsigned 32-bit integer (`uleb32`) is decoded LSB-first, 7 payload bits per byte (`b & 0x7F`), continuation bit `0x80`:
1. Length MUST be `1..=5` bytes (`> 5` bytes -> `ERR DAG 504`).
2. **No truncation:** EOF before a byte with `(b & 0x80) == 0` -> `ERR DAG 501`.
3. **Minimal encoding:** If `byte_count > 1` and the final byte is `0x00` -> **REJECT (`ERR DAG 503`)**.
4. **No `u32` overflow:** If `byte_count == 5` and `(b4 & 0xF0) != 0` (i.e., `b4 > 0x0F`) -> **REJECT (`ERR DAG 504`)**.

Full 64-bit literals (`OP_W64_LIT`) are ALWAYS encoded as **8-byte raw LE `u64`** (never ULEB128). `OP_VAR` carries `db_idx: uleb32` and MUST satisfy `db_idx < 65536` (any `db_idx >= 65536` is rejected with **`ERR DAG 509`**). `WordSlice` literals (`OP_WORD_SLICE_LIT`) carry `(word_off: uleb32, word_len: uleb32)` indexing `TLV_CRIT_WORD_SLICES`, checked using **`u64` overflow-safe arithmetic**: `word_len <= 2_097_152` and `(u64)word_off + (u64)word_len <= (u64)arena_word_count` (else **`ERR DAG 512`**).

### 5.2 2-Bit LSB Term Operand Encoding (`TermRef`)

Every child term operand is a `uleb32` raw value `raw` decoded as:
- `tag = raw & 0x3` (2-bit LSB tag)
- `val = raw >> 2` (30-bit unsigned payload, `0 .. 2^30 - 1`)

| `tag` (`bits[1:0]`) | Meaning | Exact Validation & Semantics |
|---|---|---|
| `0b00` (`0`) | Local DAG node | Strict topological backward reference: MUST satisfy `val < cur_node_idx` (`ERR DAG 506`). |
| `0b01` (`1`) | Monomorphic `ImportSig` | MUST satisfy `val < import_sig_count` (and `val < cur_import_idx` inside `ImportAstArena`) AND `imp[val].univ_arity == 0` (`ERR DAG 507`). Semantically and `canon_hash`-identical to `OP_CONST(val, [])`. |
| `0b10` (`2`) | `ImportCut` reference | Phases 1–3: **REJECT (`ERR DAG 508`)**. |
| `0b11` (`3`) | Inline primitive or De Bruijn `Var` | `val ∈ 0x0000_0000 ..= 0x0000_00FF`: inline 0-ary primitive enum (table below). `val ∈ 0x0000_0100 ..= 0x0001_00FF`: inline De Bruijn `Var(db_idx)` with `db_idx = val - 256` (`0 <= db_idx < 65536`). Any other `val`: **REJECT (`ERR DAG 509`)**. |

### 5.3 Inline `11`-Tag Primitive Enum (`val ∈ 0..255`)

Every inline primitive has the EXACT same typing, NbE semantics, and `canon_hash` as its corresponding 0-ary DAG opcode:

| Inline `val` (`11`-tag) | Raw `TermRef` (`(val<<2)\|3`) | Equivalent DAG Opcode | Symbol |
|---:|---:|---|---|
| `1` (`0x01`) | `7` | `0x11` (`OP_EMPTY`) | `Empty` |
| `2` (`0x02`) | `11` | `0x13` (`OP_UNIT`) | `Unit` |
| `3` (`0x03`) | `15` | `0x14` (`OP_TT`) | `tt` |
| `4` (`0x04`) | `19` | `0x15` (`OP_BOOL`) | `Bool` |
| `5` (`0x05`) | `23` | `0x16` (`OP_FALSE`) | `false` |
| `6` (`0x06`) | `27` | `0x17` (`OP_TRUE`) | `true` |
| `7` (`0x07`) | `31` | `0x19` (`OP_NAT`) | `Nat` |
| `8` (`0x08`) | `35` | `0x1A` (`OP_ZERO`) | `zero` |
| `9` (`0x09`) | `39` | `0x30` (`OP_WORD64`) | `Word64` |
| `10` (`0x0A`) | `43` | `0x32` (`OP_WORD_SLICE`) | `WordSlice` |
| `11` (`0x0B`) | `47` | `0x34` (`OP_VM_STATE`) | `VMState` |
| `256 + k` (`0 <= k < 65536`) | `((256 + k) << 2) \| 3` | `0x01` (`OP_VAR(k)`) | `Var(k)` |

All other inline `val` codes (`0`, `12..255`, `>= 65792`) are reserved and MUST be rejected (`ERR DAG 509`).

### 5.4 Wire Level Encoding (Canonical Level NF)

A universe level `L` on the wire is encoded as:
- `c_eff: uleb32` (MUST be `< 65535`, pre-op check -> `ERR DAG 510`)
- `k: uleb32` (MUST be `<= univ_arity` and `<= 64` -> `ERR DAG 510`)
- Repeated `k` times (`i = 0 .. k-1`):
  - `param[i]: uleb32` (MUST be `< univ_arity`; if `i > 0`, MUST satisfy `param[i] > param[i - 1]` -> `ERR DAG 510` / `511`)
  - `off[i]: uleb32` (MUST be `< 65535` -> `ERR DAG 510`)
- **Canonical absorption check (`ERR DAG 511`):** If `k > 0`, let `max_off = max _ {0 <= i < k} off[i]`. Then `c_eff` MUST satisfy `(c_eff == 0) || (c_eff > max_off)`.

### 5.5 Reachability & Zero Dead Nodes

For every DAG frame (both `ImportAstArena` slices and `ItemDagArena` frames):
1. All bytes in `[off .. off + len)` MUST be consumed exactly (`ERR DAG 501`/`502`).
2. Compute `max_free_var[i]` bottom-up (`0 .. node_count - 1`) and assert `max_free_var[root] == 0` for each root (`ERR DAG 513`).
3. Reverse-mark reachability from roots (`type_root`, and `body_root` if present) down `i = node_count - 1 .. 0`. If ANY node `0 .. node_count - 1` is unmarked (dead/unreachable), **REJECT (`ERR DAG 514`)**.

---

## 6. Official `BLAKE3-256` Mode, Domain Registry & `canon_hash`

### 6.1 Verbatim `BLAKE3-256` & Domain Context Registry

All cryptographic hashes use **verbatim official `BLAKE3-256`** (`32`-byte output) in standard `hash`, `keyed_hash`, or `derive_key` mode as specified in the official BLAKE3 specification (2020-01-09). All `derive_key` context strings are **exact NUL-free ASCII byte sequences** (never include trailing `'\0'` in C99 `strlen` / `sizeof`!).

| Context String | Length | Usage |
|---|---:|---|
| `"SLIR3:SLAB"` | `10` | `content_merkle_root = BLAKE3_derive("SLIR3:SLAB", zone_a[0..zone_a_len])` |
| `"SLIR3:NODE"` | `10` | (a) Node hashing key `K_NODE = BLAKE3_derive("SLIR3:NODE", "")` (32 B constant key for `BLAKE3_keyed(K_NODE, ...)` in `canon_hash`), AND (b) direct `BLAKE3_derive("SLIR3:NODE", res_mem_words_le)` (exact `derive_key` mode, NOT `BLAKE3_keyed(K_NODE, ...)`) for the 32-byte memory digest inside `R-VM-SUMMARY` (`spec/2LTT-SILICON-A.md` §8.4). |
| `"SLIR3:THM"` | `9` | `ClaimCID` framing |
| `"SLIR3:DEF"` | `9` | `DefCID` framing |
| `"SLIR3:PROOF"` | `11` | CRDT `proof_cid` framing |
| `"SLIR3:MAC"` | `9` | `R _ 0` and `R _ {k+1}` verification transcript chaining & WAL record/superblock MAC |
| `"SLIR3:STEP"` | `10` | `vm_summary` streaming digest over verified closed ground `SilVM-0` AST nodes |

**Mandatory Step 1A Multi-Chunk Test Vectors:** `units/blake3_vectors.json` embeds official BLAKE3-256 test vectors (both unkeyed `hash` and `derive_key`) at exact lengths `{0, 1, 64, 65, 1024, 1025, 2048, 2049, 102400}` bytes (covering single-block, 2-block, single-chunk, 2-chunk, 3-chunk, and deep-tree boundaries). Both Checker A and Checker B MUST pass all 18 vectors in self-tests.

### 6.2 Exact Syntactic Bottom-Up `canon_hash`

`canon_hash(n)` is a **syntactic (unreduced)**, sharing-invariant, bottom-up $O(|V|)$ 32-byte digest computed on DAG nodes (required for exported `THM.type`, `DEF.type`, `DEF.body`, and `ImportSig` CID verification, and for `proof_cid` in Ring-2 CRDT).

Let `K_NODE = BLAKE3_derive("SLIR3:NODE", "")` (32 bytes). For any node `n` with canonical opcode `tag: u8`:

```text
canon_hash(n) = BLAKE3_keyed(K_NODE, tag:u8 || payload_bytes || child_hash[0][32] || ... || child_hash[m-1][32])
```

Exact `payload_bytes` encoding per opcode class (ALL integers LE):
- **0-ary primitives (`0x11, 0x13..0x17, 0x19..0x1A, 0x30, 0x32, 0x34`)** and their **`11`-tag inline equivalents**: `payload_bytes` is empty (`0` bytes), `m = 0` children. (Thus `11`-tag inline `Bool` hashes identically to `00`-local `OP_BOOL`.)
- **`OP_VAR(db_idx)` (`0x01`)** and **`11`-tag inline `Var(db_idx)`**: `payload_bytes = db_idx:u32` (4 B LE), `m = 0`.
- **`OP_CONST(imp_idx, [L_0..L_{a-1}])` (`0x02`)** and **`01`-tag `ImportSig(imp_idx)`** (with `a = 0`):
  `payload_bytes = imp[imp_idx].cid[32] || a:u16 || enc_level(L_0) || ... || enc_level(L_{a-1})`, `m = 0`.
  (Hashes by `imp[imp_idx].cid[32]`, NEVER by slab-local slot index `imp_idx`!)
- **Canonical level hash encoding `enc_level(L)`:**
  `c_eff:u32 || k:u16 || (param[0]:u16 || off[0]:u32) || ... || (param[k-1]:u16 || off[k-1]:u32)`.
- **`OP_SORT(stage, L)` (`0x03`):** `payload_bytes = stage:u8 || enc_level(L)`, `m = 0`.
- **`OP_LIFT(u, v; A)` (`0x0B`) and `OP_LIFT_INTRO(u, v; A, x)` (`0x0C`):**
  `payload_bytes = enc_level(u) || enc_level(v)`, followed by child hashes (`[A]` or `[A, x]`).
- **`OP_IW(stage; I, A, k_fin, r_fin, has_inf, B, r_inf, idx)` (`0x20`):**
  `payload_bytes = stage:u8`, followed by the 8 child hashes in exact order.
- **`OP_W64_LIT(val)` (`0x31`):** `payload_bytes = val:u64` (8 B LE), `m = 0`.
- **`OP_WORD_SLICE_LIT(word_off, word_len)` (`0x33`):**
  `payload_bytes = word_len:u32 || words[0]:u64 || ... || words[word_len-1]:u64` (8 B LE each; hashes the actual slice contents, NEVER `word_off`!).
- **`OP_VM_REG(reg_idx; s)` (`0x38`):** `payload_bytes = reg_idx:u8`, followed by `child_hash(s)[32]`.
- **All other structural/eliminator/ALU/slice/VM/axiom opcodes:** `payload_bytes` is empty (`0` bytes), followed by exact ordered child hashes `child_hash[0..m-1][32]`.

### 6.3 Exact `ClaimCID`, `DefCID`, and `proof_cid`

- **`ClaimCID` (`THM`, 50 B preimage):**
  ```text
  ClaimCID = BLAKE3_derive("SLIR3:THM", caps:u64 || axiom_mask:u64 || univ_arity:u16 || canon_hash(type_root)[32])
  ```
  `ClaimCID` is strictly opaque inside NbE, `SilVM-0`, and Ring-3 (never depends on proof body).
- **`DefCID` (`DEF`, 82 B preimage):**
  ```text
  DefCID = BLAKE3_derive("SLIR3:DEF", caps:u64 || axiom_mask:u64 || univ_arity:u16 || canon_hash(type_root)[32] || canon_hash(body_root)[32])
  ```
- **`proof_cid` (CRDT proof identity, 68 B preimage):**
  ```text
  proof_cid = BLAKE3_derive("SLIR3:PROOF", ClaimCID[32] || rank:u32 || canon_hash(body_root)[32])
  ```
  `cost: u64 = item.node_count` (as `u64`).

---

## 7. Zone-B Framing & Multi-Item Advisory AI TLVs (`+0 LOC` in TCB)

Checkers A & B MUST NOT read, parse, or validate any byte at `offset >= zone_a_len` (asserting only `file_len >= zone_a_len`). Zone-B tools (`siv3 inspect`, `atlas/`, GPU discovery) parse Zone B starting at `offset = zone_a_len`:

### 7.1 Zone-B 64-Byte Header (`offset = zone_a_len`)

| Offset | Size | Type | Field | Description |
|---:|---:|---|---|---|
| `0` | `4` | `[u8; 4]` | `magic` | `"SZB3"` (`4D 5A 42 33`). |
| `4` | `4` | `u32` | `zone_b_len` | Total byte length of Zone B (`>= 64`, `zone_a_len + zone_b_len == file_len`). |
| `8` | `4` | `u32` | `tlv_count` | Number of Zone-B TLV entries (`16 B` directory entries starting at `zone_a_len + 64`). |
| `12` | `4` | `u32` | `flags` | Reserved `0`. |
| `16` | `32` | `[u8; 32]` | `zone_a_merkle` | Advisory copy of Zone A's `content_merkle_root` (verified by non-TCB tools against Zone A). |
| `48` | `16` | `[u8; 16]` | `pad` | Reserved `0`. |

Zone-B TLV directory entries use the exact same 16-byte layout `{tag:u16, flags:u16=0, off:u32, len:u32, pad:u32=0}` with `off` relative to `zone_a_len`, 64-byte aligned, strictly ascending unique tags:

| Tag | Name | 64-Byte Aligned Table Header & Entry Schema |
|---|---|---|
| `0xB001` | `TLV_ADV_SEMSIG_V1` | 128 B header: `{count:u32, flags:u32, anchor_probe_cid[32], dynamic_probe_cid[32], pad[56]=0}`. Followed by `count` entries sorted strictly ascending by `item_idx:u32` (192 B/entry): `{item_idx:u32, valid_mask_flags:u32, anchor_bits[64], dynamic_bits[64], pad[56]=0}`, where `AnchorBits[0..511] = L0 \|\| L2` (immutable Block 0) and `DynamicBits[512..1023] = L1 (CEGAR) \|\| L3 (perm-ARX)`. |
| `0xB002` | `TLV_ADV_STRUCT_SKETCH_V1` | 64 B header: `{count:u32, hops:u16=2, flags:u16=0, seed_cid[32], pad[24]=0}`. Followed by `count` entries sorted strictly ascending by `item_idx:u32` (128 B/entry): `{item_idx:u32, flags:u32, wl_simhash: [u64; 8], pad[56]=0}`, where `wl_simhash` is the BLAKE3-seeded 2-hop Weisfeiler–Lehman SimHash over `canon_hash` and import CIDs. |
| `0xB003` | `TLV_ADV_LATENT_V1` | **64 B-padded header:** `{count:u32, scale_q16:u32, encoder_cid[32], dim:u16, stride:u16, quant_fmt:u8, shift_i8:i8, pad[18]=0}` (`scale_q16 > 0`, `stride >= dim` and `stride % 8 == 0`; `quant_fmt`: `1 = INT8`, `2 = INT4`). Followed by `count` entries sorted by `item_idx`: `{item_idx:u32, pad:u32=0, vec[stride]}`. |
| `0xB004` | `TLV_ADV_NAMES_V1` | Advisory UTF-8 names table sorted by `item_idx`. |
| `0xB005` | `TLV_ADV_ATLAS_EDGES_V1` | Advisory `(SubjectCID[32], PredicateCID[32], ProofCID[32], edge_kind:u8, pad[3])` edges, admitted into Atlas ONLY after Ring-2 verification per `spec/ATLAS-v3.md`. |

---

## 8. Acyclic Rank Propagation, Product-Semilattice CRDT & `CONFLICT_TRIPWIRE`

### 8.1 Unified Acyclic Rank Propagation (Eliminating `THM -> DEF -> THM` Cycles)

For every item `m` (both `DEF` and `THM`), let `refs(m)` be the set of all `ImportSigEntry` entries referenced anywhere in `m`'s reachable DAG (`type_root` and `body_root`):

```text
rank(m) = max( {0}
             ∪ { imp.max_rank + 1 | imp ∈ refs(m) ∧ imp.kind == THM }
             ∪ { imp.max_rank     | imp ∈ refs(m) ∧ imp.kind == DEF } )
```

Overflow check: if any referenced `THM` import has `imp.max_rank == 0xFFFF_FFFF` (or if `imp[i].max_rank` violates its dependency lower bound), **REJECT**:
- During Stage 4 (`IMPORT`) on `ImportSig[i]`: **`ERR IMPORT 406`** (`item_idx = imp_idx, node_idx = 0`).
- During Stage 5 (`DAG`) on `Item[k]`: **`ERR DAG 515`** (`item_idx = k, node_idx`).

**Proof of Global Acyclicity:**
1. Pure `DEF` cycles are impossible because `DefCID` hashes `canon_hash(body_root)` (cryptographic Merkle DAG) and within a slab `imp_ref < cur_import_idx`.
2. Any hypothetical cycle containing at least one `THM` node `T` has an incoming edge `m -> T` where `m` (whether `THM` or `DEF`) imports `T` (`kind == THM`), forcing `rank(m) >= rank(T) + 1`, while every other edge satisfies `rank(u) >= rank(v)`. Summing around the cycle forces `rank(T) >= rank(T) + 1`, a contradiction.
3. Pure `DEF` chains stay at `rank = 0` without inflating theorem ranks.

### 8.2 Ring-2 Admission & Pending-Dep Quarantine

A standalone checker certifies a `.slab` *conditionally* on its declared `ImportSigTable`. Before Ring-2 Admission proitems any item `m` in a verified `.slab` into the CRDT:
1. Every `imp ∈ refs(m)` MUST already be present in the local Ring-2 verified store with exact matching `(cid, caps, axiom_mask, kind)` and `certified_rank(imp) <= imp.max_rank`.
2. If any dependency is not yet locally admitted (out-of-order gossip), the slab enters a **bounded pending-dep quarantine queue** (max `4096` slabs, FIFO/LRU eviction on overflow, never mutating CRDT state until dependency-closed).
3. Ring 3 (Gold-Anchor Release) requires `import_sig_count == 0` and `axiom_mask == 0`.

### 8.3 Commutative Product-Semilattice CRDT

Per-`ClaimCID` state is a commutative, associative, idempotent product semilattice:

```text
State(ClaimCID) = ( max_revoked_epoch : u16,
                    best_proved       : Option<ProofWitness>,
                    best_refuted      : Option<ProofWitness> )
```

where `ProofWitness = (tcb_epoch: u16, rank: u32, cost: u64, proof_cid: [u8; 32], slab_cid: [u8; 32])`:
1. **`max_revoked_epoch` join:** `max(e1, e2)`. Any witness with `w.tcb_epoch <= max_revoked_epoch` is masked to `None` during effective projection (preventing stale lower-cost `e = 1` resurrection after a `tcb_epoch` rollback!).
2. **`best_proved` join:** After masking witnesses with `tcb_epoch <= max_revoked_epoch`, join `Option<ProofWitness>` via `min_by(rank, cost, proof_cid)` (lexicographic unsigned tuple order; `Some` dominates `None`).
3. **`best_refuted` join:** Independently join `Option<ProofWitness>` via `min_by(rank, cost, proof_cid)`.
4. **Syntactic Refutation Lock:** A Ring-2 verified item `R` may populate `best_refuted` for `ClaimCID(A)` **ONLY IF** `R`'s Zone-A `type_root` is syntactically `OP_PI(A', Empty)` where:
   - `canon_hash(A') == canon_hash(A)` (exact unreduced syntactic match),
   - `R.caps == A.caps`, `R.axiom_mask == A.axiom_mask`, `R.univ_arity == A.univ_arity`,
   - `Empty` is `OP_EMPTY` (or inline `11`-tag `Empty`).
   Heuristic/finite/uncertified refutations (`HeuristicRefuted`, `UNSAT(n)`) stay strictly Zone-B advisory and NEVER enter `best_refuted`.
5. **Cross-`caps` `CONFLICT_TRIPWIRE`:**
   A conflict exists whenever:
   - **Same-`ClaimCID` collision:** Both `best_proved` and `best_refuted` are `Some` (post-revocation masking) on the same `ClaimCID`, **OR**
   - **Cross-`(caps, axiom_mask)` collision:** An active `best_proved` for `(canon_hash(T), univ_arity, caps1, ax1)` and an active `best_refuted` for `(canon_hash(T), univ_arity, caps2, ax2)` exist where `(caps1, ax1)` and `(caps2, ax2)` are comparable (`(caps1 & ~caps2) == 0 && (ax1 & ~ax2) == 0`, or vice versa — catching Module-A vs. Module-B contradictions!).
   Because `best_proved` and `best_refuted` each join commutatively via `min_by`, `CONFLICT_TRIPWIRE(best_proved, best_refuted)` is **100% commutative, associative, and idempotent** across arbitrary network partitions. On tripwire trigger, the node halts CRDT promotion and exports both `.slab` blobs + Ring-2 `R _ N` transcripts to `evidence/tripwire_<ts>/`.

---

## 9. Windows-Safe Sharded CAS & Tamper-Evident WAL (`crates/siv3-wire/`)

### 9.1 Sharded CAS Protocol

1. **Path Layout:** `E:\math-big-bang-v2\cas\<h[0..2]>\<h[2..4]>\<merkle_64hex>.slab` (2-level hex prefix sharding to prevent NTFS flat-directory degradation).
2. **Atomic Write Sequence (Active-Reader Safe):**
   - Write full `.slab` bytes to `<shard_dir>\<merkle_64hex>.tmp.<pid>.<seq>`.
   - Call `FlushFileBuffers` on the temp file handle and close it (`zero` active mappings/handles).
   - Call **`MoveFileExW(tmp, dst, 0)`** (MUST NOT pass `MOVEFILE_REPLACE_EXISTING`, which fails with `ERROR_ACCESS_DENIED`/`ERROR_SHARING_VIOLATION` under external `fopen("rb")` readers!).
   - If `MoveFileExW` fails with `ERROR_ALREADY_EXISTS` or `ERROR_ACCESS_DENIED`: read `dst`, recompute `BLAKE3_derive("SLIR3:SLAB", zone_a)`, assert exact match with `<merkle>`, and delete `tmp` (hard-fail if `dst` hash mismatches!).
   - Open `<shard_dir>` with `CreateFileW(..., FILE_FLAG_BACKUP_SEMANTICS, ...)` and call **`FlushFileBuffers`** on the parent directory handle to persist the rename entry.

### 9.2 Tamper-Evident WAL & Dual-Slot Superblock

1. **Locking:** Guard all WAL writes, checkpoints, and recovery with an exclusive `LockFileEx` on a **separate lock file `<wal_dir>\.wal.lock`** (never lock data bytes of the WAL log itself, so read-only `siv3 inspect` and `siv3 cas-check` never deadlock).
2. **Hash-Chained WAL Record Frame (LE):**
   ```text
   { magic: u32 = 0x57414C33 ("3LAW"),
     seq: u64 (strictly monotonic 1, 2, ...),
     op: u16 (1=COMMIT_SLAB, 2=CRDT_PROMOTE, 3=EPOCH_REVOKE, 4=ATLAS_EPOCH,
              5=ROLLBACK_BEGIN, 6=ROLLBACK_COMMIT),
     pad: u16 = 0,
     len: u32,
     prev_mac: [u8; 16],   // blake3_16 of record (seq - 1), or [0; 16] for seq == 1
     payload: [u8; len],
     blake3_16: [u8; 16] } // first 16 B of BLAKE3_derive("SLIR3:MAC", header_36B || payload)
   ```
   Every append writes the record and calls `FlushFileBuffers` on the WAL file handle.
3. **Dual-Slot 4 KB-Aligned WAL Superblock (`wal.sb`, 8192 bytes = Slot 0 `[0..4096)` + Slot 1 `[4096..8192)`):**
   Each 4096-byte slot contains:
   ```text
   { magic: u32 = 0x57534233 ("3BSW"),
     slot_gen: u64,
     committed_seq: u64,
     committed_off: u64,
     last_record_mac: [u8; 16],
     sb_mac: [u8; 16],       // first 16 B of BLAKE3_derive("SLIR3:MAC", bytes[0..44])
     pad_zero: [u8; 4036] }
   ```
   After flushing a WAL batch up to `(seq, off, mac)`, write to the *older* superblock slot (`slot_gen = active_gen + 1`) and call `FlushFileBuffers`.
4. **Crash Recovery Algorithm (under exclusive `.wal.lock`):**
   - Validate both superblock slots; select the valid slot with higher `slot_gen` (if both corrupt and WAL non-empty -> **HARD FAIL**).
   - Replay WAL records from offset `0`: verify `magic`, strictly monotonic `seq`, `prev_mac` chain, and `blake3_16`.
   - **Hard-fail** on ANY interior corruption, ANY corruption at `offset < committed_off`, or if valid log ends before `committed_off` / `committed_seq` (blocking 1-bit committed-tail flips from masquerading as torn tails!).
   - Truncate ONLY uncommitted partial trailing bytes strictly at `offset >= committed_off` (`SetEndOfFile` + `FlushFileBuffers`).
   - Re-hash referenced CAS `.slab` shards (`BLAKE3_derive("SLIR3:SLAB", zone_a)`); **hard-fail** on any missing shard or bit-rot.
   - Purge stale `*.tmp.*` files in CAS shard directories only while holding `.wal.lock` (so live writers' temp files are never deleted).

---

## 10. Standalone Checker CLI ABI, `R _ N` Chaining, Unbuffered I/O & Error Precedence

### 10.1 CLI Invocation & Output Grammar

```text
<checker_bin> verify <slab_path> [--cas <dir>] --nonce <32hex>
```

- `--nonce <32hex>`: REQUIRED, exact 32 hex chars (`[0-9a-fA-F]{32}`), decoded big-endian pairs into `nonce[0..16]`.
- Optional `--expect-ccx <mask_hex>` (or harness affinity pinning): on Windows, Checkers A and B discover distinct L3 cache masks dynamically via `GetLogicalProcessorInformationEx(RelationCache, L3)` (never hardcoding `LP 0`/`LP 8`!) and assert via `GetCurrentProcessorNumberEx` that the running thread executes within its assigned L3 CCX mask.
- **Single-Pass Unbuffered Load-and-Hash:** Checkers MUST open `<slab_path>` with `CreateFileW(..., FILE_FLAG_NO_BUFFERING | FILE_FLAG_SEQUENTIAL_SCAN, ...)` (on Windows), allocate a 4 KB-aligned private heap buffer (`VirtualAlloc` / `_aligned_malloc`), read Zone A in a **single pass** (rounding the OS read length up to the next 4096-byte sector multiple while hashing exact `zone_a_len` bytes), and NEVER re-read the file from disk (eliminating Windows Unified Cache sharing and Pass-1/Pass-2 TOCTOU). `siv3-kernel` accepts this single-pass reader through its 0-dep `SlabRead::read_exact_at` trait (or `&[u8]` slice in tests).
- **Stdout on Success (Exit `0`):**
  ```text
  OK <64_lowercase_hex_R_N> <item_count> <slab_vm_steps>
  ```
- **Stdout on Error (Exit `1` = REJECT, `2` = BUDGET, `3` = IO):**
  ```text
  ERR <phase> <code_id> <item_idx> <node_idx>
  ```

### 10.2 Exact LE `R _ 0` and `R _ {k+1}` Verification Transcript Framing

- **`R _ 0` (60-byte preimage -> 32-byte digest):**
  ```text
  R_0 = BLAKE3_derive("SLIR3:MAC",
          nonce[16] || proto:u32 || slab_caps:u64 || content_merkle_root[32])
  ```
  Size check: `16 + 4 + 8 + 32 = 60` bytes.
- **`R _ {k+1}` for each verified item `k = 0 .. item_count - 1` (104-byte preimage -> 32-byte digest):**
  ```text
  R_{k+1} = BLAKE3_derive("SLIR3:MAC",
              R_k[32] || item_idx:u32 || kind:u8 || pad[3]=0 || cid[32]
              || rank:u32 || caps:u64 || axiom_mask:u64 || node_count:u32 || vm_summary:u64)
  ```
  Size check: `32 + 4 + 1 + 3 + 32 + 4 + 8 + 8 + 4 + 8 = 104` bytes.
  - `kind`: `0` for `THM`, `1` for `DEF`.
  - `cid`: `ClaimCID` if `THM`, `DefCID` if `DEF`.
  - `vm_summary: u64`: Deterministic AST-order digest over closed ground `OP_SILVM_STEP` / `OP_SILVM_EXEC` AST nodes in item `k` (`0` if item `k` has no closed ground VM calls; exact algorithm in `spec/2LTT-SILICON-A.md` §8.4).
- Final receipt hash is `R _ N` where `N = item_count`.

### 10.3 Canonical Error Precedence & Complete Numeric `ERR` Table

Multi-fault slabs MUST be validated in the strict sequential pipeline order:

```text
IO (1xx) -> HDR (2xx) -> TLV (3xx) -> IMPORT (4xx) -> DAG (5xx) -> INFER (6xx) / CONV (7xx) -> BUDGET (8xx)
```

Specifically: Stage 5 (`DAG`) runs across ALL items `0 .. item_count - 1` BEFORE Stage 6 (`INFER`/`CONV`/`BUDGET`) runs on item `0`.

| Exit | Phase | `code_id` | Constant Name | Trigger Condition (`item_idx`, `node_idx`) |
|---:|---|---:|---|---|
| `3` | `IO` | `101` | `ERR_IO_CLI_ARGS` | Invalid CLI syntax or `--nonce` not 32 hex chars (`0, 0`). |
| `3` | `IO` | `102` | `ERR_IO_OPEN_FAILED` | Failed to open `<slab_path>` (`0, 0`). |
| `3` | `IO` | `103` | `ERR_IO_STAT_FAILED` | Failed to stat file or `file_len < 64` (`0, 0`). |
| `3` | `IO` | `104` | `ERR_IO_READ_FAILED` | OS read failure or short read (`0, 0`). |
| `3` | `IO` | `105` | `ERR_IO_ALLOC_FAILED` | 4 KB-aligned buffer allocation failed (`0, 0`). |
| `3` | `IO` | `106` | `ERR_IO_CCX_AFFINITY` | Dynamic L3 CCX discovery or affinity assertion failed (`0, 0`). |
| `1` | `HDR` | `201` | `ERR_HDR_BAD_MAGIC` | `magic != "SLAB\x03\x01\x00\x00"` (`0, 0`). |
| `1` | `HDR` | `202` | `ERR_HDR_BAD_PROTO` | `proto != 0x0301` (`0, 0`). |
| `1` | `HDR` | `203` | `ERR_HDR_NONZERO_FLAGS` | `flags != 0` (`0, 0`). |
| `1` | `HDR` | `204` | `ERR_HDR_UNSUPPORTED_CAPS` | `slab_caps != 0` in Module A (`0, 0`). |
| `1` | `HDR` | `205` | `ERR_HDR_BAD_ZONE_A_LEN` | `zone_a_len < 4096`, unaligned, `> 32 MiB`, or `file_len < zone_a_len` (`0, 0`). |
| `1` | `HDR` | `206` | `ERR_HDR_BAD_ITEM_COUNT` | `item_count == 0` or `> 2^20` (`0, 0`). |
| `1` | `HDR` | `207` | `ERR_HDR_BAD_TLV_COUNT` | `tlv_count == 0` or `> 64` (`0, 0`). |
| `1` | `HDR` | `208` | `ERR_HDR_NONZERO_PAD` | Nonzero byte in `header.pad[30]` (`0, 0`). |
| `1` | `TLV` | `301` | `ERR_TLV_DIR_OOB` | `64 + 16 * tlv_count > zone_a_len` (`0, 0`). |
| `1` | `TLV` | `302` | `ERR_TLV_BAD_FLAGS` | Zone-A TLV `flags != 0x0001` or `pad != 0` (`tlv_idx, 0`). |
| `1` | `TLV` | `303` | `ERR_TLV_UNKNOWN_TAG` | Unknown critical TLV tag (`tlv_idx, tag`). |
| `1` | `TLV` | `304` | `ERR_TLV_TAG_ORDER` | Duplicate or non-ascending TLV tag (`tlv_idx, tag`). |
| `1` | `TLV` | `305` | `ERR_TLV_BAD_ALIGN_OR_BOUNDS` | `(off & 63) != 0`, overlap, or `off + len > zone_a_len` (`tlv_idx, 0`). |
| `1` | `TLV` | `306` | `ERR_TLV_NONZERO_GAP` | Nonzero byte in directory pad, inter-TLV gap, or Zone-A tail (`0, 0`). |
| `1` | `TLV` | `307` | `ERR_TLV_MISSING_REQUIRED` | Missing `0x0006`, `0x0007`, or missing `0x0004` when `import_sig_count > 0` (`0, 0`). |
| `1` | `TLV` | `308` | `ERR_TLV_BAD_TABLE_LEN` | Table header pad nonzero, length/stride mismatch, or `WORD_SLICES` `len % 8 != 0` (`tlv_idx, 0`). |
| `1` | `TLV` | `309` | `ERR_TLV_CUTS_NONEMPTY` | `IMPORT_CUTS` or `EXPORT_CUTS` has `count != 0` in Phases 1–3 (`0, 0`). |
| `1` | `TLV` | `310` | `ERR_TLV_BAD_ITEM_ENTRY` | Invalid `ItemEntry` field, non-contiguous `dag_off`/`dag_len`, or unsupported `caps`/`axiom_mask` (`item_idx, 0`). |
| `1` | `TLV` | `311` | `ERR_TLV_SLAB_NODE_LIMIT` | Stage-3 `sum(item.node_count) > 2^24` or `import_sig_count > 65536` (`0, 0`). |
| `1` | `IMPORT` | `401` | `ERR_IMP_BAD_FLAGS` | Invalid `kind_flags` or `univ_arity > 64` (`imp_idx, 0`). |
| `1` | `IMPORT` | `402` | `ERR_IMP_UNSUPPORTED_CAPS_OR_AXIOM` | Unsupported `caps` or `axiom_mask` (`imp_idx, 0`). |
| `1` | `IMPORT` | `403` | `ERR_IMP_AST_SLICE_BOUNDS` | Non-contiguous or OOB `ast_off`/`ast_len` in `ImportAstArena` (`imp_idx, 0`). |
| `1` | `IMPORT` | `404` | `ERR_IMP_AST_DECODE` | DAG decode/acyclicity/dead-node/unbound-var/`imp_ref >= imp_idx` error or combined `sum(item.node_count) + sum(imp.node_count) > 2^24` inside `ImportSig` slice (`imp_idx, node_idx`). |
| `1` | `IMPORT` | `405` | `ERR_IMP_MONOTONICITY` | Referenced prior import has `caps` or `axiom_mask` not subset of `imp[i]` (`imp_idx, node_idx`). |
| `1` | `IMPORT` | `406` | `ERR_IMP_RANK_VIOLATION` | `ImportSig[i].max_rank` below dependency lower bound or `u32` rank overflow (`imp_idx, 0`). |
| `1` | `IMPORT` | `407` | `ERR_IMP_CID_MISMATCH` | Recomputed `ClaimCID`/`DefCID` != `imp[i].cid` (`imp_idx, 0`). |
| `1` | `IMPORT` | `408` | `ERR_IMP_ILL_TYPED` | `ImportSig` type or `DEF` body failed typechecking/conv (`imp_idx, node_idx`). *(Note: resource budget exhaustion during `ImportSig` validation propagates directly as `ERR BUDGET 801..805` with Exit `2`, `item_idx = imp_idx`, NEVER as `IMPORT 408`!)* |
| `1` | `DAG` | `501` | `ERR_DAG_TRUNCATED` | Unexpected EOF in item DAG frame (`item_idx, node_idx`). |
| `1` | `DAG` | `502` | `ERR_DAG_TRAILING_BYTES` | Unconsumed trailing bytes in item DAG frame (`item_idx, node_idx`). |
| `1` | `DAG` | `503` | `ERR_DAG_ULEB_OVERLONG` | Non-minimal ULEB128 (`item_idx, node_idx`). |
| `1` | `DAG` | `504` | `ERR_DAG_ULEB_OVERFLOW` | ULEB128 exceeds `u32` (`item_idx, node_idx`). |
| `1` | `DAG` | `505` | `ERR_DAG_UNKNOWN_OPCODE` | Unknown AST opcode, `stage >= 2`, or `vm_reg >= 16` (`item_idx, node_idx`). |
| `1` | `DAG` | `506` | `ERR_DAG_BAD_LOCAL_REF` | `00`-local ref `idx >= cur_node_idx` (`item_idx, node_idx`). |
| `1` | `DAG` | `507` | `ERR_DAG_BAD_IMPORT_REF` | Bad `01`-import or `OP_CONST` index or `univ_arity` mismatch (`item_idx, node_idx`). |
| `1` | `DAG` | `508` | `ERR_DAG_CUT_UNSUPPORTED` | `10`-cut operand used in Phases 1–3 (`item_idx, node_idx`). |
| `1` | `DAG` | `509` | `ERR_DAG_BAD_INLINE` | Invalid `11`-inline enum payload OR `OP_VAR` `db_idx >= 65536` (`item_idx, node_idx`). |
| `1` | `DAG` | `510` | `ERR_DAG_LEVEL_OVERFLOW` | Wire level `c_eff >= 65535`, `off >= 65535`, `k > univ_arity`, or `param >= univ_arity` (`item_idx, node_idx`). |
| `1` | `DAG` | `511` | `ERR_DAG_LEVEL_NON_CANON` | Wire level params not strictly ascending or unabsorbed `c_eff <= max(off)` (`item_idx, node_idx`). |
| `1` | `DAG` | `512` | `ERR_DAG_SLICE_OOB` | `OP_WORD_SLICE_LIT` `word_len > 2^21` or `u64` overflow-safe `(u64)word_off + (u64)word_len > (u64)arena_word_count` (`item_idx, node_idx`). |
| `1` | `DAG` | `513` | `ERR_DAG_UNBOUND_VAR` | Free De Bruijn variable escapes root (`item_idx, node_idx`). |
| `1` | `DAG` | `514` | `ERR_DAG_DEAD_NODE` | Unreachable dead node in DAG frame (`item_idx, node_idx`). |
| `1` | `DAG` | `515` | `ERR_DAG_IMP_MONOTONICITY_OR_RANK` | Item references an import violating item `caps`/`axiom_mask` or `Item[k]` rank `u32` overflow (`item_idx, node_idx`). |
| `1` | `INFER` | `601` | `ERR_INFER_LEVEL_OVERFLOW` | `level_succ` or `level_subst` exceeds `65534` (`item_idx, node_idx`). |
| `1` | `INFER` | `602` | `ERR_INFER_EXPECTED_SORT` | Expected `Sort(s, u)` (`item_idx, node_idx`). |
| `1` | `INFER` | `603` | `ERR_INFER_EXPECTED_PI` | Expected `Pi(A, B)` (`item_idx, node_idx`). |
| `1` | `INFER` | `604` | `ERR_INFER_EXPECTED_SIGMA` | Expected `Sigma(A, B)` (`item_idx, node_idx`). |
| `1` | `INFER` | `605` | `ERR_INFER_EXPECTED_LIFT` | Expected `Lift.{u, v} A` (`item_idx, node_idx`). |
| `1` | `INFER` | `606` | `ERR_INFER_EXPECTED_IW` | Expected `IW(...)` (`item_idx, node_idx`). |
| `1` | `INFER` | `607` | `ERR_INFER_STAGE_MISMATCH` | Strict stage rule violated (`S` where `F` required, `F` where `S` required, or `S ≼ F` attempted) (`item_idx, node_idx`). |
| `1` | `INFER` | `608` | `ERR_INFER_LIFT_LEVEL_MISMATCH` | `Lift.{u, v} A` / `lift.{u, v} A x` where `infer(A) = Sort(s, u')` has `u' ≢ u` (`item_idx, node_idx`). |
| `1` | `INFER` | `609` | `ERR_INFER_MOTIVE_MALFORMED` | Eliminator motive does not match required dependent signature (`item_idx, node_idx`). |
| `1` | `INFER` | `610` | `ERR_INFER_DB_OOB` | De Bruijn index out of context bounds (`item_idx, node_idx`). |
| `1` | `CONV` | `701` | `ERR_CONV_MISMATCH` | Type-directed `conv` returned `false` (`item_idx, node_idx`). |
| `2` | `BUDGET` | `801` | `ERR_BUDGET_NBE_STEPS` | `nbe_steps > 2^24` (`item_idx, node_idx`). |
| `2` | `BUDGET` | `802` | `ERR_BUDGET_ARENA` | `arena_slots > 2^22` (`item_idx, node_idx`). |
| `2` | `BUDGET` | `803` | `ERR_BUDGET_STACK` | `stack_depth > 4096` (`item_idx, node_idx`). |
| `2` | `BUDGET` | `804` | `ERR_BUDGET_SLICE_WORDS` | `live_slice_words > 2^23` (`item_idx, node_idx`). |
| `2` | `BUDGET` | `805` | `ERR_BUDGET_VM_STEPS` | `slab_vm_steps > 2^30` (`item_idx, node_idx`). |
