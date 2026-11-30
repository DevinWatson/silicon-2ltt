# BB2 Item-Core-0 bridge: format, rules, and trust boundary

Scope: `math-big-bang-v2`. No Lean 4, no floats. Two independent checkers: `check/bb2_unit_check.c` (C99, static) and the
Python reference verifier in `units/unit_core0.py`. They share one rule set, check order and error-code table.
Internal name "units" stays local, per `AGENTS.md`.

## 1. Wire format (little-endian, 8-byte aligned, zero pointers)

Header, 128 bytes: `magic = "ITEM\0\0\1\0"`; u16 `format_major=1`, `format_minor=0`, `core_isa_version=1`, `flags=0`;
u64 `required_capabilities` (must be 0); u64 `axiom_mask` (must equal the OR of all entries); u64 `section_dir_offset=128`;
u32 `section_count=8`; u32 `item_count`; u64 `total_file_bytes`; u64 `arena_bytes = 16*N`;
`content_merkle_root[32]` = SHA-256 of bytes `[320, total)` (all section payloads including zero padding);
`file_mac[32]` = SHA-256 of the whole file with this field zeroed. (Keyless integrity code; it detects corruption, it is not authentication.)

Directory: 8 entries of 24 bytes (`u32 kind, u32 count, u64 offset, u64 bytes`), kinds 1..8 in order, payloads contiguous
from offset 320, each padded with zeros to 8 bytes. Kinds: 1 `node_tag u8[N]`, 2 `node_flags u8[N]` (must be 0), 3 `node_meta u16[N]`,
4/5/6 `node_a/b/c u32[N]`, 7 item table (96 bytes per entry), 8 advisory names (NUL-terminated, exactly `item_count` NULs).

ItemEntry (96 bytes): `signature_cid[32]`, `body_cid[32]`, u64 `axiom_mask`, u64 `certified_law_mask`, u32 `root_type_node`,
u32 `root_proof_node`, 8 reserved zero bytes.

CIDs (SHA-256, content addressed): node hash = H(0x4E, tag, flags, meta, per field: child hash for R fields, item signature CID for
the `CONST` index, raw u32 otherwise). `SignatureCID = H("SIG" || hash(root_type))`, `BodyCID = H("BODY" || SignatureCID || hash(root_proof))`.
A proof-body edit changes `BodyCID` only; dependents refer to `SignatureCID`.

## 2. Node language

Every child field refers to a smaller node id (strict acyclicity, checked per node). Field kinds: R (node ref), I (immediate), Z (must be 0).

Terms (Tier 0A, EW-CIC, locally nameless): `SORT(level)`, `BVAR(i)`, `FVAR(id, type)`, `CONST(item)`, `PI(dom, cod)`, `LAM(dom, body, pi_ty)`,
`APP(fn, arg, res_ty)`, `EQ(ty, l, r)`, `REFL(ty, v, T)`, `EQ_SYM`, `EQ_TRANS`, `CONGR_APP`, `CONGR_ARG`, `CAST(term, eq, target)`,
`AND`, `AND_INTRO`, `AND_ELIM_L/R`, `IFF`, `IFF_INTRO`, `IFF_MP`, `IFF_MPR`, `AXIOM(type; meta = bit)`, `PIRR`.
Proof-term nodes carry their claimed type as an annotation; the judgement rule checks it by node-id equality.

`SUBST(body, arg, result; meta = k)` is a certified substitution fact: `result = body[k := arg]`. It is valid only if every child
has a prior fact (or is unaffected, `lbr <= k`), so the checker never recurses; a lookup table keyed `(body, arg, k)` memoises facts.
`lbr` (loose bound variable range) and `fvm` (64-bit free-variable bloom mask) are computed per node bottom-up.

Judgements (tags 60..86) are nodes with premise fields; each yields `(term, type)`. Rules are local: `J_SORT`, `J_FVAR`, `J_CONST`,
`J_PI`, `J_LAM`, `J_APP`, `J_EQ`, `J_REFL`, `J_SYM`, `J_TRANS`, `J_CGARG`, `J_CGAPP`, `J_CAST`, `J_AND`, `J_ANDI`, `J_ANDL/R`, `J_IFF`,
`J_IFFI`, `J_IFFMP`, `J_IFFMPR`, `J_AXIOM`, `J_PROOFP`, `J_PIRR`. Binders are checked by opening with a fresh free variable
(`SUBST(abs, x, 0) = open`, `x` absent from the abstraction by `fvm`). Equality of types is node-id equality; there is no reduction in the TCB.
`Sort l : Sort (l+1)` only; `PI` lands in `imax`. `J_CONST` requires the dependency's root proof to precede the use and to type as its root type.
`axiom_mask` of a judgement is the OR over its premises, `J_AXIOM` adds its bit, `J_CONST` inherits the dependency's mask.
A item is accepted only if: its root judgement types as `root_type`, both are closed (`lbr = 0`, `fvm = 0`), the claimed mask equals the
computed mask exactly, the claimed law mask equals the computed law mask, and both CIDs match.

Tier 0B: `BIN_SCAN(next_table, out_table|init|nstates)` is a Mealy transducer on LSB-first bit streams `(x, y)`, up to 4 states.
`BIN_EQV(M1, M2)` states `forall x y, M1(x,y) = M2(x,y)` on infinite streams. `J_PSYNC(stmt; c = witness)` checks, in at most 64 table
lookups, that the 16-bit pair set contains the initial pair pair-product and is closed under all `(bx, by)` in `{0,1}^2` with equal outputs.
`meta = 1` (law `COMM`) is accepted only if `M2` is exactly `M1` with its inputs swapped.

Tier 0C: `U64_LIT`, `U64_STMT(op; x, y, r)` with ops ADD SUB MUL AND OR XOR SHL SHR EQ LT CLMUL, rechecked by `J_U64`;
`CAYLEY(n <= 4, table)` rechecked by `J_CAYLEY` (closure, associativity, identity, inverses by exhaustive loops).

## 3. Error codes (shared)

1 truncated, 2 magic, 3 version, 4 capabilities, 5 total size, 6 MAC, 7 Merkle root, 8 directory, 9 section layout,
10 unknown tag, 11 flags/meta/unused field, 12 child id not smaller / out of range, 13 BVAR/CONST range, 14 SORT duplicate / node 0,
15 SUBST fact, 16 typing rule, 17 Sort-in-Sort, 18 entry, 19 axiom mask, 20 CID, 21 law mask, 22 P_SYNC, 23 U64, 24 Cayley,
25 names, 26 free variable, 27 root not closed.

## 4. Trust boundary and open items

Trusted: `bb2_unit_check.c` (488 lines, 0 floats) and the SHA-256 it embeds; the Python verifier is a second implementation, not an
independent proof of the rules. The soundness of the rule set itself is argued above (locally nameless typing with explicit substitution
facts, no reduction) and tested by 30 adversarial mutants plus a 1,500-case differential fuzz. It has not been mechanised.
Not implemented: Sigma types (`PAIR/FST/SND`), standalone `BIT0/BIT1/MUX` nodes (table-form `BIN_SCAN` subsumes them),
`BITREL/GALOIS/HOM` finite-model certificate tags, Lawvere-Tierney meet-preservation for double negation. Nothing here makes a claim about zeros of zeta.
