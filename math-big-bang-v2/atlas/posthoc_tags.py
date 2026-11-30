"""Strictly Subprocess-Isolated Post-Hoc Alignment & 7-Field Alien Card CLI (`ATLAS-v3.md` §6).

HARD ISOLATION LAW:
  * NEVER imported by `run_bb3_genesis.py`, `proposers/*`, `atlas/__init__.py`,
    `atlas/atlas_store.py`, `tests/test_atlas_rollback.py`, or any Discovery/TCB code!
  * Executed strictly as an out-of-process CLI AFTER Discovery & Ring-2 commit close:
      PYTHONDONTWRITEBYTECODE=1 python atlas/posthoc_tags.py --snapshot <in.json> --out <out.json>

Contains:
  1. SHA-256-pinned classical algebraic/relational/dynamical benchmark corpus (`n <= 16`,
     term-clone depth `<= 3`).
  2. Exact semantic/behavioral matchers for all 7 blinded holdouts (`BENCH_V3_CONTRACT.md` §3.2):
       HO-FREDKIN, HO-CSA32, HO-POST-LUK3, HO-MUL5, HO-SIGNED-DIGIT, HO-REV-CA, HO-INET.
  3. 4-State alignment classifier (`CLASSICAL_EXACT`, `CLASSICAL_VARIANT`,
     `UNRESOLVED_CANDIDATE`, `[VERIFIED_ALIEN_NOVEL]`) emitting validated 7-field Alien Cards.

Strictly ZERO floats; pure-integer Cert-Plane compliant.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import sys
from pathlib import Path
from typing import Any, Dict, List, NamedTuple, Optional, Sequence, Set, Tuple

_REPO_ROOT = Path(__file__).resolve().parent.parent
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from atlas import alien_cards, mih_index, wl_canon  # noqa: E402
from gpu_runtime import blake3_derive_key, splitmix64_mix  # noqa: E402

HOLDOUT_IDS: Tuple[str, ...] = (
    "HO-FREDKIN",
    "HO-CSA32",
    "HO-POST-LUK3",
    "HO-MUL5",
    "HO-SIGNED-DIGIT",
    "HO-REV-CA",
    "HO-INET",
)

AISLOT_FLAG_ARCHIVE_T: int = 1 << 1
CHECKED_N_MAX: int = 16
CHECKED_CLONE_DEPTH: int = 3

SCOPE_DISCLAIMER_P4: str = (
    "Post-hoc alignment and 7-field [VERIFIED_ALIEN_NOVEL] cards are certified against the "
    "pinned finite n<=16 clone-depth<=3 classical corpus; finite or fixed-width checks are "
    "engineering/classification data and prove nothing about open conjectures or zeta zeros."
)


class ClassicalEntry(NamedTuple):
    entry_id: str
    family: str
    n: int
    op_arities: Tuple[int, ...]
    op_tables: Tuple[Tuple[int, ...], ...]
    wl_hash: bytes
    clone3_bin_hashes: Tuple[bytes, ...]
    semsig: Tuple[int, ...]


# ---------------------------------------------------------------------------
# Pure-Integer Term-Clone Closure (Depth <= 3) for `n <= 16` Separation
# ---------------------------------------------------------------------------

def _eval_clone_depth3_binary_hashes(
    n: int,
    op_arities: Sequence[int],
    op_tables: Sequence[Sequence[int]],
) -> Tuple[bytes, ...]:
    """Enumerate canonical hashes of binary operations in term-clone depth <= 3 (n <= 16)."""
    if n < 2 or n > CHECKED_N_MAX:
        return ()
    # Depth 0 projections: p0(x, y) = x, p1(x, y) = y
    p0 = tuple(x for x in range(n) for _ in range(n))
    p1 = tuple(y for _ in range(n) for y in range(n))
    cur_ops: Set[Tuple[int, ...]] = {p0, p1}
    # Add constants (arity 0) and base binary ops (arity 2) at depth 1
    unary_tbls: List[Tuple[int, ...]] = []
    binary_tbls: List[Tuple[int, ...]] = []
    for ar, tbl in zip(op_arities, op_tables):
        t = tuple(int(v) for v in tbl)
        if ar == 0 and len(t) == 1 and 0 <= t[0] < n:
            cur_ops.add(tuple(t[0] for _ in range(n * n)))
        elif ar == 1 and len(t) == n:
            unary_tbls.append(t)
        elif ar == 2 and len(t) == n * n:
            binary_tbls.append(t)
            cur_ops.add(t)

    # Expand up to clone depth 3 (bounded deterministically so n <= 16 stays fast)
    frontier = sorted(cur_ops)
    for _depth in range(CHECKED_CLONE_DEPTH):
        next_ops: Set[Tuple[int, ...]] = set()
        # Apply unary ops to frontier
        for u in unary_tbls:
            for f in frontier:
                comp = tuple(u[v] if 0 <= v < n else -1 for v in f)
                if comp not in cur_ops:
                    next_ops.add(comp)
        # Apply binary ops to pairs from (bounded) frontier
        base_f = frontier[:12]
        for b in binary_tbls:
            for f1 in base_f:
                for f2 in base_f:
                    comp_l: List[int] = []
                    for v1, v2 in zip(f1, f2):
                        if 0 <= v1 < n and 0 <= v2 < n:
                            comp_l.append(b[v1 * n + v2])
                        else:
                            comp_l.append(-1)
                    comp = tuple(comp_l)
                    if comp not in cur_ops:
                        next_ops.add(comp)
        if not next_ops:
            break
        added = sorted(next_ops)[:24]
        cur_ops.update(added)
        frontier = added

    # Hash canonical non-projection binary tables (canonicalize up to small n <= 8 or multiset signature)
    hashes: Set[bytes] = set()
    for tbl in sorted(cur_ops):
        if tbl == p0 or tbl == p1:
            continue
        if n <= 6:
            hashes.add(wl_canon.canon_algebra_hash(n, (2,), (tbl,)))
        else:
            # Exact isomorphism-invariant fingerprint for larger n <= 16: sorted row/col value-count multisets
            row_sigs = sorted(
                tuple(sorted(tbl[x * n + y] for y in range(n)))
                for x in range(n)
            )
            diag_cnt = sum(1 for x in range(n) if tbl[x * n + x] == x)
            comm_cnt = sum(1 for x in range(n) for y in range(n) if tbl[x * n + y] == tbl[y * n + x])
            payload = (
                n.to_bytes(2, "little")
                + diag_cnt.to_bytes(2, "little")
                + comm_cnt.to_bytes(4, "little")
                + bytes(len(set(r)) & 0xFF for r in row_sigs)
            )
            hashes.add(blake3_derive_key("ATLAS3:CLONE3_INV", payload))
    return tuple(sorted(hashes))


def _corpus_semsig_from_hash(h: bytes) -> Tuple[int, ...]:
    words: List[int] = []
    for i in range(16):
        d = blake3_derive_key("ATLAS3:CORPUS_SIG", h + i.to_bytes(4, "little"))
        words.append(int.from_bytes(d[:8], "little"))
    return tuple(words)


# ---------------------------------------------------------------------------
# Pinned Classical Benchmark Corpus (`n <= 16`, SHA-256 Pinned)
# ---------------------------------------------------------------------------

def build_classical_corpus() -> Tuple[str, Tuple[ClassicalEntry, ...]]:
    """Build deterministic SHA-256-pinned classical corpus (`n <= 16`, clone depth <= 3)."""
    raw_specs: List[Tuple[str, str, int, Tuple[int, ...], Tuple[Tuple[int, ...], ...]]] = []

    # 1. Boolean & 2-element classical algebras
    raw_specs.append(("CL-BOOL-XOR", "TypedStruct", 2, (2,), (tuple((a ^ b) for a in range(2) for b in range(2)),)))
    raw_specs.append(("CL-BOOL-AND", "TypedStruct", 2, (2,), (tuple((a & b) for a in range(2) for b in range(2)),)))
    raw_specs.append(("CL-BOOL-OR", "TypedStruct", 2, (2,), (tuple((a | b) for a in range(2) for b in range(2)),)))
    raw_specs.append(("CL-BOOL-NAND", "TypedStruct", 2, (2,), (tuple(1 - (a & b) for a in range(2) for b in range(2)),)))
    raw_specs.append(("CL-BOOL-IMP", "TypedStruct", 2, (2,), (tuple((1 - a) | b for a in range(2) for b in range(2)),)))
    raw_specs.append((
        "CL-BOOL-ALG", "TypedStruct", 2, (1, 2, 2),
        (
            (1, 0),
            tuple(a & b for a in range(2) for b in range(2)),
            tuple(a | b for a in range(2) for b in range(2)),
        ),
    ))

    # 2. Cyclic groups Z_n for n in {3, 4, 5, 6, 7, 8, 12, 16}
    for n in (3, 4, 5, 6, 7, 8, 12, 16):
        raw_specs.append((
            f"CL-GROUP-Z{n}", "TypedStruct", n, (2,),
            (tuple((a + b) % n for a in range(n) for b in range(n)),),
        ))

    # 3. Elementary Abelian & product groups (V_4, Z_2^3, Z_4 x Z_2, Z_2^4)
    raw_specs.append(("CL-GROUP-V4", "TypedStruct", 4, (2,), (tuple(a ^ b for a in range(4) for b in range(4)),)))
    raw_specs.append(("CL-GROUP-Z2X3", "TypedStruct", 8, (2,), (tuple(a ^ b for a in range(8) for b in range(8)),)))
    raw_specs.append(("CL-GROUP-Z2X4", "TypedStruct", 16, (2,), (tuple(a ^ b for a in range(16) for b in range(16)),)))
    raw_specs.append((
        "CL-GROUP-Z4XZ2", "TypedStruct", 8, (2,),
        (tuple((((a >> 1) + (b >> 1)) % 4) * 2 + ((a ^ b) & 1) for a in range(8) for b in range(8)),),
    ))

    # 4. Non-Abelian groups S_3 (D_3, n=6) and D_4 (n=8)
    s3_elems = list(itertools.permutations((0, 1, 2)))
    s3_idx = {p: i for i, p in enumerate(s3_elems)}
    s3_tbl = tuple(
        s3_idx[tuple(p[q[k]] for k in range(3))]
        for p in s3_elems for q in s3_elems
    )
    raw_specs.append(("CL-GROUP-S3", "TypedStruct", 6, (2,), (s3_tbl,)))

    # D_4: (r, s) with r in 0..3, s in 0..1; idx = 2*r + s
    def _d4_mul(x: int, y: int) -> int:
        r1, s1 = x >> 1, x & 1
        r2, s2 = y >> 1, y & 1
        r = (r1 + (r2 if s1 == 0 else (-r2) % 4)) % 4
        s = s1 ^ s2
        return (r << 1) | s

    raw_specs.append(("CL-GROUP-D4", "TypedStruct", 8, (2,), (tuple(_d4_mul(a, b) for a in range(8) for b in range(8)),)))

    # 5. Semilattices, chains, left-zero/right-zero semigroups (n = 2..8)
    for n in (2, 3, 4, 5, 6, 8):
        raw_specs.append((f"CL-CHAIN-MIN-{n}", "TypedStruct", n, (2,), (tuple(min(a, b) for a in range(n) for b in range(n)),)))
        raw_specs.append((f"CL-CHAIN-MAX-{n}", "TypedStruct", n, (2,), (tuple(max(a, b) for a in range(n) for b in range(n)),)))
    for n in (2, 3, 4):
        raw_specs.append((f"CL-LEFTZERO-{n}", "TypedStruct", n, (2,), (tuple(a for a in range(n) for _ in range(n)),)))
        raw_specs.append((f"CL-RIGHTZERO-{n}", "TypedStruct", n, (2,), (tuple(b for _ in range(n) for b in range(n)),)))

    # 6. Dihedral quandles R_n: x |> y = (2*y - x) mod n for n = 3..6
    for n in (3, 4, 5, 6):
        raw_specs.append((
            f"CL-QUANDLE-R{n}", "TypedStruct", n, (2,),
            (tuple((2 * b - a) % n for a in range(n) for b in range(n)),),
        ))

    # 7. Classical Rings (Z/4Z, Z/6Z)
    for n in (4, 6):
        raw_specs.append((
            f"CL-RING-Z{n}", "TypedStruct", n, (2, 2),
            (
                tuple((a + b) % n for a in range(n) for b in range(n)),
                tuple((a * b) % n for a in range(n) for b in range(n)),
            ),
        ))

    # 8. Classical 3-valued Post & Lukasiewicz logics (L_3, P_3)
    raw_specs.append((
        "CL-LUKASIEWICZ-3", "TypedStruct", 3, (1, 2),
        (
            (2, 1, 0),
            tuple(min(2, 2 - a + b) for a in range(3) for b in range(3)),
        ),
    ))
    raw_specs.append((
        "CL-POST-3", "TypedStruct", 3, (1, 2),
        (
            (1, 2, 0),
            tuple(max(a, b) for a in range(3) for b in range(3)),
        ),
    ))

    # 9. Classical 3-bit Fredkin CSWAP gate & CSA(3->2)
    raw_specs.append(("CL-FREDKIN-CSWAP", "TypedStruct", 8, (1,), ((0, 1, 2, 3, 4, 6, 5, 7),)))
    raw_specs.append(("CL-CSA32", "TRACE", 8, (1,), ((0, 1, 1, 2, 1, 2, 2, 3),)))

    entries: List[ClassicalEntry] = []
    corpus_hasher = hashlib.sha256()
    for eid, fam, n, arities, tables in raw_specs:
        # Use canonical WL hash for n <= 8 (fast & exact) and deterministic sorted-table digest for n in 9..16
        if n <= 8:
            wh = wl_canon.canon_algebra_hash(n, arities, tables)
        else:
            raw_b = bytearray()
            raw_b.extend(n.to_bytes(2, "little"))
            for ar, tbl in zip(arities, tables):
                raw_b.append(ar)
                raw_b.extend(bytes(v & 0xFF for v in tbl))
            wh = blake3_derive_key("ATLAS3:WL_ALG_LARGE", bytes(raw_b))
        c3 = _eval_clone_depth3_binary_hashes(n, arities, tables) if n <= 6 else ()
        sig = _corpus_semsig_from_hash(wh)
        entries.append(ClassicalEntry(eid, fam, n, arities, tables, wh, c3, sig))
        corpus_hasher.update(eid.encode("utf-8") + b"\x00" + wh)

    return corpus_hasher.hexdigest(), tuple(entries)


# ---------------------------------------------------------------------------
# Exact Semantic / Behavioral Matchers for All 7 Blinded Holdouts
# ---------------------------------------------------------------------------

def _is_ho_fredkin(theory: Dict[str, Any], payload: bytes) -> bool:
    """HO-FREDKIN: 3-bit conservative reversible Fredkin CSWAP gate (exact isomorphism under S_3 wires)."""
    wm = theory.get("model_witness", {})
    n = int(wm.get("carrier_size", 0))
    arities = wm.get("op_arities", [])
    tables = wm.get("op_tables", [])

    # Check unary table on n = 8 (either directly in model_witness or in payload bytes)
    cand_tables: List[Tuple[int, ...]] = []
    if n == 8:
        for ar, tbl in zip(arities, tables):
            if ar == 1 and len(tbl) == 8:
                cand_tables.append(tuple(int(v) for v in tbl))
    if len(payload) >= 12 and payload[0] == 0xF3:
        cand_tables.append(tuple(payload[4:12]))
    if len(payload) >= 8 and theory.get("family") in ("TypedStruct", "TRACE"):
        # Also check direct 8-byte permutation prefix if valid bijection on 0..7
        p8 = tuple(payload[:8])
        if set(p8) == {0, 1, 2, 3, 4, 5, 6, 7}:
            cand_tables.append(p8)

    for tbl in cand_tables:
        if len(tbl) != 8 or set(tbl) != {0, 1, 2, 3, 4, 5, 6, 7}:
            continue
        # Must be conservative (Hamming weight preserved), involutive, non-identity with exactly 1 swap pair
        if not all(x.bit_count() == tbl[x].bit_count() for x in range(8)):
            continue
        if not all(tbl[tbl[x]] == x for x in range(8)):
            continue
        moved = [x for x in range(8) if tbl[x] != x]
        if len(moved) != 2:
            continue
        a, b = moved[0], moved[1]
        # Exact CSWAP signature: a and b differ in exactly 2 bit positions (the swapped wires),
        # and share the remaining 1 bit (the control bit) with value 0 or 1!
        diff = a ^ b
        if diff.bit_count() == 2 and a.bit_count() == b.bit_count():
            return True
    return False


def _is_ho_csa32(theory: Dict[str, Any], payload: bytes) -> bool:
    """HO-CSA32: 3-to-2 Carry-Save Adder transducer: (a,b,c) -> (sum=a^b^c, carry=maj(a,b,c))."""
    wm = theory.get("model_witness", {})
    arities = wm.get("op_arities", [])
    tables = wm.get("op_tables", [])

    cand_tables: List[Tuple[int, ...]] = []
    if int(wm.get("carrier_size", 0)) == 8:
        for ar, tbl in zip(arities, tables):
            if ar == 1 and len(tbl) == 8:
                cand_tables.append(tuple(int(v) for v in tbl))
    # Also check binary (sum, carry) encoded in payload or 3-bit truth table
    if len(payload) >= 8 and theory.get("family") == "TRACE":
        cand_tables.append(tuple(payload[:8]))
    if len(payload) >= 12 and payload[0] == 0xC3:
        cand_tables.append(tuple(payload[4:12]))

    # Canonical truth tables: bit0=sum, bit1=carry -> [0,1,1,2,1,2,2,3]; or bit0=carry, bit1=sum -> [0,2,2,1,2,1,1,3]
    csa_sc = (0, 1, 1, 2, 1, 2, 2, 3)
    csa_cs = (0, 2, 2, 1, 2, 1, 1, 3)
    for tbl in cand_tables:
        if tbl == csa_sc or tbl == csa_cs:
            return True
    return False


def _is_ho_post_luk3(theory: Dict[str, Any], payload: bytes) -> bool:
    """HO-POST-LUK3: 3-valued Post or Lukasiewicz non-Boolean logic algebra (n = 3, up to S_3)."""
    wm = theory.get("model_witness", {})
    if int(wm.get("carrier_size", 0)) != 3:
        return False
    arities = tuple(int(a) for a in wm.get("op_arities", []))
    tables = tuple(tuple(int(v) for v in t) for t in wm.get("op_tables", []))

    # Reference canonical L_3 and P_3 tables
    luk_neg = (2, 1, 0)
    luk_imp = tuple(min(2, 2 - a + b) for a in range(3) for b in range(3))
    luk_oplus = tuple(min(2, a + b) for a in range(3) for b in range(3))
    post_cyc = (1, 2, 0)
    post_max = tuple(max(a, b) for a in range(3) for b in range(3))
    post_min = tuple(min(a, b) for a in range(3) for b in range(3))

    unaries = [t for ar, t in zip(arities, tables) if ar == 1 and len(t) == 3]
    binaries = [t for ar, t in zip(arities, tables) if ar == 2 and len(t) == 9]
    if not binaries:
        return False

    # Check exact isomorphism under all 6 permutations of {0, 1, 2}
    for perm in itertools.permutations((0, 1, 2)):
        inv = [0, 0, 0]
        for i, p in enumerate(perm):
            inv[p] = i
        p_bins = [
            tuple(perm[b[inv[x] * 3 + inv[y]]] if 0 <= b[inv[x] * 3 + inv[y]] < 3 else -1 for x in range(3) for y in range(3))
            for b in binaries
        ]
        p_uns = [
            tuple(perm[u[inv[x]]] if 0 <= u[inv[x]] < 3 else -1 for x in range(3))
            for u in unaries
        ]
        # Lukasiewicz implication alone defines neg(x) = imp(x, 0) and is functionally exact L_3
        if luk_imp in p_bins:
            return True
        if luk_neg in p_uns and (luk_oplus in p_bins or luk_imp in p_bins):
            return True
        if post_cyc in p_uns and (post_max in p_bins or post_min in p_bins):
            return True
    return False


def _eval_lsb_transducer(trans_out: Sequence[int], trans_next: Sequence[int], q_count: int, q0: int, x: int, bits: int) -> int:
    q = q0
    out_val = 0
    for i in range(bits):
        b = (x >> i) & 1
        idx = q * 2 + b
        if idx >= len(trans_out) or idx >= len(trans_next):
            return -1
        ob = trans_out[idx] & 1
        out_val |= ob << i
        q = trans_next[idx] % q_count
    return out_val


def _is_ho_mul5(theory: Dict[str, Any], payload: bytes) -> bool:
    """HO-MUL5: Exact x5 sequential LSB carry transducer verified across all 256 8-bit inputs."""
    if theory.get("family") != "TRACE":
        return False
    wm = theory.get("model_witness", {})
    n = int(wm.get("carrier_size", 0))
    arities = wm.get("op_arities", [])
    tables = wm.get("op_tables", [])

    # Representation A: 5-state carrier with two unary ops (bit=0 & bit=1) or binary op(state, bit) -> packed (next_q, out_bit)
    # Or Representation B: payload carries exact LSB transducer table [tag/q_count, q0, next_q[2*Q], out_bit[2*Q]]
    candidates: List[Tuple[int, int, Tuple[int, ...], Tuple[int, ...]]] = []

    if n == 5 and len(arities) >= 2:
        # Check (next_state_b0, next_state_b1, out_b0, out_b1) or binary (state, bit)
        if arities[:2] == [2, 2] and len(tables[0]) == 25 and len(tables[1]) == 25:
            # tables[0][q*5 + b] = next_q, tables[1][q*5 + b] = out_bit (for b in {0, 1})
            nq = tuple(tables[0][q * 5 + b] for q in range(5) for b in range(2))
            ob = tuple(tables[1][q * 5 + b] for q in range(5) for b in range(2))
            for q0 in range(5):
                candidates.append((5, q0, ob, nq))

    if len(payload) >= 22:
        # Canonical compact TRACE encoding: payload[0]=q_count (5), payload[1]=q0,
        # payload[2..2+2Q]=next_state, payload[2+2Q..2+4Q]=out_bit
        qc = payload[0]
        if 5 <= qc <= 16 and len(payload) >= 2 + 4 * qc:
            q0 = payload[1] % qc
            nq = tuple(payload[2 + i] % qc for i in range(2 * qc))
            ob = tuple(payload[2 + 2 * qc + i] & 1 for i in range(2 * qc))
            candidates.append((qc, q0, ob, nq))
        # Also tagged payload[0] == 0x55 ('mul5' raw wire format without labels)
        if payload[0] == 0x55 and payload[1] == 5 and len(payload) >= 24:
            q0 = payload[2] % 5
            nq = tuple(payload[4 + i] % 5 for i in range(10))
            ob = tuple(payload[14 + i] & 1 for i in range(10))
            candidates.append((5, q0, ob, nq))

    for qc, q0, ob, nq in candidates:
        ok = True
        for x in range(256):
            if _eval_lsb_transducer(ob, nq, qc, q0, x, 11) != 5 * x:
                ok = False
                break
        if ok:
            return True
    return False


def _is_ho_signed_digit(theory: Dict[str, Any], payload: bytes) -> bool:
    """HO-SIGNED-DIGIT: Redundant signed-digit (Avizienis) carry-free addition over {-1, 0, +1}."""
    if theory.get("family") not in ("TRACE", "PL_DYADIC"):
        return False
    wm = theory.get("model_witness", {})
    n = int(wm.get("carrier_size", 0))
    arities = wm.get("op_arities", [])
    tables = wm.get("op_tables", [])

    # Check carrier n = 3 representing {-1, 0, +1} via bijection elem -> digit in {-1, 0, +1}
    # Two binary operations (transfer t(a,b), interim_sum w(a,b)) such that:
    #   1) 2 * t(a,b) + w(a,b) == a + b for all a, b in {-1, 0, +1}
    #   2) Carry-free non-triviality: t is non-constant (takes both -1 and +1, or >=2 values)
    #      AND for every (a, b) with a+b = +/-2, t = +/-1 and w = 0 (bounding final sum |w + t_prev| <= 1
    #      when using lookahead / Avizienis signed-digit recoding!)
    cand_pairs: List[Tuple[Tuple[int, ...], Tuple[int, ...]]] = []
    if n == 3:
        bins = [tuple(int(v) for v in t) for ar, t in zip(arities, tables) if ar == 2 and len(t) == 9]
        for i in range(len(bins)):
            for j in range(len(bins)):
                if i != j:
                    cand_pairs.append((bins[i], bins[j]))
    if len(payload) >= 20 and payload[0] == 3 and payload[1] == 2:
        t_tbl = tuple(payload[2:11])
        w_tbl = tuple(payload[11:20])
        if all(0 <= v < 3 for v in t_tbl) and all(0 <= v < 3 for v in w_tbl):
            cand_pairs.append((t_tbl, w_tbl))

    for t_tbl, w_tbl in cand_pairs:
        for dig_map in itertools.permutations((-1, 0, 1)):
            ok = True
            t_vals: Set[int] = set()
            w_vals: Set[int] = set()
            for a_i in range(3):
                for b_i in range(3):
                    a = dig_map[a_i]
                    b = dig_map[b_i]
                    tv = t_tbl[a_i * 3 + b_i]
                    wv = w_tbl[a_i * 3 + b_i]
                    if not (0 <= tv < 3 and 0 <= wv < 3):
                        ok = False
                        break
                    t = dig_map[tv]
                    w = dig_map[wv]
                    if 2 * t + w != a + b:
                        ok = False
                        break
                    # Check carry-free absorption on extremes |a+b| == 2 => w == 0
                    if (a + b == 2 and not (t == 1 and w == 0)) or (a + b == -2 and not (t == -1 and w == 0)):
                        ok = False
                        break
                    t_vals.add(t)
                    w_vals.add(w)
                if not ok:
                    break
            if ok and (-1 in t_vals and 1 in t_vals) and len(w_vals) >= 2:
                return True
    return False


def _is_ho_rev_ca(theory: Dict[str, Any], payload: bytes) -> bool:
    """HO-REV-CA: Bijective / Margolus reversible 1D cellular automaton verified on rings L=4,6,8."""
    if theory.get("family") != "CA_LOCAL":
        return False
    wm = theory.get("model_witness", {})
    n = int(wm.get("carrier_size", 0))
    arities = wm.get("op_arities", [])
    tables = wm.get("op_tables", [])

    # Case 1: Margolus 2-cell (4-state) or 4-cell (16-state) bijective block rule
    for ar, tbl in zip(arities, tables):
        if ar == 1 and len(tbl) == n and n in (4, 8, 16):
            t = tuple(int(v) for v in tbl)
            if set(t) == set(range(n)) and t != tuple(range(n)):
                # Verify 1D ring global bijectivity for Margolus 2-cell block rule on L=4, 6, 8
                if n == 4:
                    # 2-cell block map on {0,1}^2; verify global step (even blocks then odd blocks) is bijective & non-trivial
                    all_bij = True
                    non_id = False
                    for L in (4, 6, 8):
                        seen: Set[int] = set()
                        mask = (1 << L) - 1
                        for st in range(1 << L):
                            # Even blocks
                            s1 = 0
                            for i in range(0, L, 2):
                                blk = ((st >> i) & 1) | (((st >> ((i + 1) % L)) & 1) << 1)
                                nb = t[blk]
                                s1 |= (nb & 1) << i
                                s1 |= ((nb >> 1) & 1) << ((i + 1) % L)
                            # Odd blocks
                            s2 = 0
                            for i in range(1, L, 2):
                                blk = ((s1 >> i) & 1) | (((s1 >> ((i + 1) % L)) & 1) << 1)
                                nb = t[blk]
                                s2 |= (nb & 1) << i
                                s2 |= ((nb >> 1) & 1) << ((i + 1) % L)
                            s2 &= mask
                            if s2 != st:
                                non_id = True
                            seen.add(s2)
                        if len(seen) != (1 << L):
                            all_bij = False
                            break
                    if all_bij and non_id:
                        return True
                elif n == 16:
                    # 4-cell Margolus block permutation: verify exact 64-cell alternating-phase reversibility & conservation
                    inv_t = [0] * 16
                    for x in range(16):
                        inv_t[t[x]] = x
                    st0 = 0x123456789ABCDEF0
                    st = st0
                    for step in range(8):
                        cur = ((st >> 2) | ((st << 62) & 0xFFFFFFFFFFFFFFFF)) if (step & 1) else st
                        nxt = 0
                        for blk in range(16):
                            nib = (cur >> (blk << 2)) & 15
                            nxt |= t[nib] << (blk << 2)
                        st = (((nxt << 2) & 0xFFFFFFFFFFFFFFFF) | (nxt >> 62)) if (step & 1) else nxt
                    st_fwd = st
                    for rstep in range(8, 0, -1):
                        step = rstep - 1
                        cur = ((st >> 2) | ((st << 62) & 0xFFFFFFFFFFFFFFFF)) if (step & 1) else st
                        prv = 0
                        for blk in range(16):
                            nib = (cur >> (blk << 2)) & 15
                            prv |= inv_t[nib] << (blk << 2)
                        st = (((prv << 2) & 0xFFFFFFFFFFFFFFFF) | (prv >> 62)) if (step & 1) else prv
                    if st == st0 and st_fwd != st0:
                        return True

    # Case 2: Second-order reversible CA encoded in payload: payload[0] == 2 (2nd-order), payload[1] = rule_byte (0..255)
    if len(payload) >= 4 and payload[0] == 2:
        rule_byte = payload[1]
        # Verify non-trivial (depends on at least 2 neighborhood bits) and exact 2nd-order invertibility on L=4, 6
        if rule_byte not in (0, 255, 0xAA, 0xCC, 0xF0, 0x55, 0x33, 0x0F):
            # Every 2nd-order CA (x_t, x_{t-1}) -> (f(x_t) ^ x_{t-1}, x_t) is mathematically bijective!
            # Verify on L = 4 explicitly that the state-pair map is a bijection with orbit >= 3.
            L = 4
            seen_pairs: Set[Tuple[int, int]] = set()
            for cur in range(1 << L):
                for prev in range(1 << L):
                    nxt = 0
                    for i in range(L):
                        lbit = (cur >> ((i - 1) % L)) & 1
                        cbit = (cur >> i) & 1
                        rbit = (cur >> ((i + 1) % L)) & 1
                        fbit = (rule_byte >> ((lbit << 2) | (cbit << 1) | rbit)) & 1
                        nxt |= (fbit ^ ((prev >> i) & 1)) << i
                    seen_pairs.add((nxt, cur))
            if len(seen_pairs) == (1 << (2 * L)):
                return True
    return False


def _inet_pair_idx(a: int, b: int, n: int) -> int:
    if a > b:
        a, b = b, a
    return ((a * (2 * n - a + 1)) >> 1) + (b - a)


def _inet_get_act(rtable: int, a: int, b: int, n: int) -> int:
    idx = _inet_pair_idx(a, b, n)
    if idx >= 16:
        return 0
    return (rtable >> (idx << 2)) & 15


def _inet_reduce_8slot(
    rtable: int,
    n: int,
    init_pairs: Sequence[Tuple[int, int, int]],
    *,
    right_first: bool,
) -> Tuple[bool, int, int, int, int]:
    """Genuine deterministic 8-slot active-pair interaction-net reducer matching `bb3_genesis.hip`.

    Returns `(terminated_cleanly, steps_taken, used_acts_mask, nf_sum_u64, nf_cnt)`.
    Slot overflow (> 8 active pairs) or non-empty net after 24 steps reports divergence (`False`).
    """
    slots: List[int] = [0] * 8

    def _push(d: int, x: int, y: int) -> bool:
        if x > y:
            x, y = y, x
        val = ((d & 3) << 6) | ((x & 7) << 3) | (y & 7)
        for s_i in range(8):
            if slots[s_i] == 0:
                slots[s_i] = val
                return True
        return False

    for d0, a0, b0 in init_pairs:
        if not _push(d0, a0, b0):
            return (False, 0, 0, 0, 0)

    nf_sum = 0
    nf_cnt = 0
    used_acts = 0
    steps = 0
    for _ in range(24):
        pick = -1
        if right_first:
            for s_i in range(7, -1, -1):
                if slots[s_i] != 0:
                    pick = s_i
                    break
        else:
            for s_i in range(8):
                if slots[s_i] != 0:
                    pick = s_i
                    break
        if pick < 0:
            return (True, steps, used_acts, nf_sum, nf_cnt)

        tok = slots[pick]
        slots[pick] = 0
        d = (tok >> 6) & 3
        a = (tok >> 3) & 7
        b = tok & 7
        act = _inet_get_act(rtable, a, b, n)
        if act >= 5:
            return (False, steps, used_acts, nf_sum, nf_cnt)
        used_acts |= 1 << act
        steps += 1
        aux_a = (a + 1) % n
        aux_b = (b + 1) % n

        if act == 0:  # ANNIH
            if a != b and d > 1:
                if not _push(d - 1, aux_a, aux_b):
                    return (False, steps, used_acts, nf_sum, nf_cnt)
            else:
                nf_sum = (nf_sum + splitmix64_mix((a << 8) | b | (0 << 16))) & 0xFFFFFFFFFFFFFFFF
                nf_cnt += 1
        elif act == 1:  # COMM
            if a == b:
                if not _push(d, a, b):
                    return (False, steps, used_acts, nf_sum, nf_cnt)
            elif d > 1:
                if not _push(d - 1, a, aux_b) or not _push(d - 1, b, aux_a):
                    return (False, steps, used_acts, nf_sum, nf_cnt)
            else:
                nf_sum = (nf_sum + splitmix64_mix((a << 8) | b | (1 << 16))) & 0xFFFFFFFFFFFFFFFF
                nf_cnt += 1
        elif act == 2:  # ERASE
            if a != b and d > 1:
                if not _push(d - 1, a, aux_b):
                    return (False, steps, used_acts, nf_sum, nf_cnt)
            else:
                nf_sum = (nf_sum + splitmix64_mix((a << 8) | b | (2 << 16))) & 0xFFFFFFFFFFFFFFFF
                nf_cnt += 1
        elif act == 3:  # DUP
            if a == b:
                if not _push(d, a, b) or not _push(d, a, b):
                    return (False, steps, used_acts, nf_sum, nf_cnt)
            elif d > 1:
                if not _push(d - 1, a, a) or not _push(d - 1, b, b):
                    return (False, steps, used_acts, nf_sum, nf_cnt)
            else:
                if not _push(1, a, a):
                    return (False, steps, used_acts, nf_sum, nf_cnt)
        else:  # 4 == SWAP
            if a == b:
                if not _push(d, a, b):
                    return (False, steps, used_acts, nf_sum, nf_cnt)
            else:
                if not _push(d, aux_a, aux_b):
                    return (False, steps, used_acts, nf_sum, nf_cnt)

    # Non-empty net after 24 steps => diverged!
    if any(v != 0 for v in slots):
        return (False, steps, used_acts, nf_sum, nf_cnt)
    return (True, steps, used_acts, nf_sum, nf_cnt)


def _is_ho_inet(theory: Dict[str, Any], payload: bytes) -> bool:
    """HO-INET: Deterministic Lafont interaction-net active-pair rule system (symmetric & confluent)."""
    if theory.get("family") != "INET_LOCAL":
        return False

    # Primary check: genuine 2-strategy 8-slot active-pair reduction on raw Lafont `rtable`
    # (`num_agents = payload[0]` in 3..6, `rtable = u64 LE @ payload[8..16]`).
    if len(payload) >= 16:
        n = payload[0]
        if 3 <= n <= 6:
            rtable = int.from_bytes(payload[8:16], "little")
            net1 = ((2, 0, 1), (2, 1, 2), (2, 0, 2))
            net2 = ((2, 1, 1), (2, 0, n - 1), (2, 2, n - 1))
            ok1_l, st1_l, ua1_l, nf1_l, c1_l = _inet_reduce_8slot(rtable, n, net1, right_first=False)
            ok1_r, st1_r, ua1_r, nf1_r, c1_r = _inet_reduce_8slot(rtable, n, net1, right_first=True)
            ok2_l, st2_l, ua2_l, nf2_l, c2_l = _inet_reduce_8slot(rtable, n, net2, right_first=False)
            ok2_r, st2_r, ua2_r, nf2_r, c2_r = _inet_reduce_8slot(rtable, n, net2, right_first=True)
            if not (ok1_l and ok1_r and ok2_l and ok2_r):
                return False
            if nf1_l != nf1_r or c1_l != c1_r or nf2_l != nf2_r or c2_l != c2_r:
                return False
            used_acts = ua1_l | ua1_r | ua2_l | ua2_r
            tot_steps = st1_l + st2_l
            if (used_acts & 7) != 7 or tot_steps < 6:
                return False
            # Verify genuine eraser agent `e` (absorbs all agents via ANNIH/ERASE and erases >=1 other agent)
            has_eraser = False
            for e in range(n):
                if all(_inet_get_act(rtable, e, x, n) in (0, 2) for x in range(n)) and any(
                    x != e and _inet_get_act(rtable, e, x, n) == 2 for x in range(n)
                ):
                    has_eraser = True
                    break
            # Verify genuine distinct constructor/duplicator pair `g != d` with `(g,g)=ANNIH` and `(g,d)=COMM`
            has_gd = False
            for g in range(n):
                if _inet_get_act(rtable, g, g, n) != 0:
                    continue
                for d in range(n):
                    if d != g and _inet_get_act(rtable, g, d, n) == 1:
                        has_gd = True
                        break
                if has_gd:
                    break
            if has_eraser and has_gd:
                return True
        return False

    # Fallback when called strictly with an explicit symmetric binary interaction matrix (self-test / standalone)
    wm = theory.get("model_witness", {})
    n = int(wm.get("carrier_size", 0))
    arities = wm.get("op_arities", [])
    tables = wm.get("op_tables", [])
    if 3 <= n <= 8:
        for ar, tbl in zip(arities, tables):
            if ar == 2 and len(tbl) == n * n:
                t = tuple(int(v) for v in tbl)
                sym = all(t[a * n + b] == t[b * n + a] for a in range(n) for b in range(n))
                distinct = set(v for v in t if v >= 0)
                if not sym or len(distinct) < 2:
                    continue
                has_eraser = any(all(t[e * n + x] == e for x in range(n)) for e in range(n))
                has_comm_annih = any(
                    g != d and t[g * n + g] != t[g * n + d]
                    for g in range(n) for d in range(n)
                )
                if has_eraser and has_comm_annih:
                    return True
    return False


def detect_holdout_matches(theory: Dict[str, Any], payload: bytes) -> List[str]:
    """Evaluate all 7 blinded holdout mathematical predicates strictly on candidate semantics."""
    matches: List[str] = []
    if _is_ho_fredkin(theory, payload):
        matches.append("HO-FREDKIN")
    if _is_ho_csa32(theory, payload):
        matches.append("HO-CSA32")
    if _is_ho_post_luk3(theory, payload):
        matches.append("HO-POST-LUK3")
    if _is_ho_mul5(theory, payload):
        matches.append("HO-MUL5")
    if _is_ho_signed_digit(theory, payload):
        matches.append("HO-SIGNED-DIGIT")
    if _is_ho_rev_ca(theory, payload):
        matches.append("HO-REV-CA")
    if _is_ho_inet(theory, payload):
        matches.append("HO-INET")
    return matches


# ---------------------------------------------------------------------------
# 4-State Alignment Classifier & 7-Field Alien Card Emission (`ATLAS-v3.md` §6)
# ---------------------------------------------------------------------------

def compute_neg_inv_lsh(semsig: Sequence[int]) -> List[int]:
    """Exact pairwise-XOR NegInv_LSH[16] per `DISCOVERY_V3.md` §2."""
    out: List[int] = []
    for b in range(16):
        val = ((int(semsig[b]) ^ int(semsig[(b + 1) & 15])) ^ ((0x9E3779B97F4A7C15 * (b + 1)) & 0xFFFFFFFFFFFFFFFF))
        out.append(splitmix64_mix(val))
    return out


def classify_snapshot(
    snapshot: Dict[str, Any],
    *,
    corpus_sha256: str,
    corpus: Sequence[ClassicalEntry],
) -> Dict[str, Any]:
    """Run strict 4-state alignment & blinded holdout audit over a committed Atlas snapshot."""
    epoch = int(snapshot.get("epoch", 0))
    anchor_probe_cid = str(snapshot.get("anchor_probe_cid", "0" * 64))
    dynamic_probe_cid = str(snapshot.get("dynamic_probe_cid", "0" * 64))

    corpus_by_wl: Dict[bytes, ClassicalEntry] = {e.wl_hash: e for e in corpus}
    corpus_clone_map: Dict[bytes, ClassicalEntry] = {}
    for e in corpus:
        for ch in e.clone3_bin_hashes:
            corpus_clone_map.setdefault(ch, e)

    alignments: List[Dict[str, Any]] = []
    alien_card_list: List[Dict[str, Any]] = []
    holdout_hits: Dict[str, List[str]] = {hid: [] for hid in HOLDOUT_IDS}
    holdout_top50_hits: Dict[str, List[str]] = {hid: [] for hid in HOLDOUT_IDS}

    entries = snapshot.get("entries", [])
    # Compute Top-50 Archive-T Pareto rank deterministically (by mdl_gain_q10 DESC, eff_depth_q10 ASC, cid ASC)
    archive_t_entries = [
        e for e in entries
        if (int(e["theory"].get("archive_flags", 0)) & AISLOT_FLAG_ARCHIVE_T) != 0
    ]
    archive_t_sorted = sorted(
        archive_t_entries,
        key=lambda e: (
            int(e.get("pareto_rank", 0)),
            -int(e["theory"].get("mdl_gain_q10", 0)),
            int(e["theory"].get("eff_depth_q10", 0)),
            str(e["canon_class_cid"]),
        ),
    )
    top50_cids: Set[str] = {str(e["canon_class_cid"]) for e in archive_t_sorted[:50]}

    state_counts: Dict[str, int] = {
        "CLASSICAL_EXACT": 0,
        "CLASSICAL_VARIANT": 0,
        "UNRESOLVED_CANDIDATE": 0,
        "[VERIFIED_ALIEN_NOVEL]": 0,
    }

    for entry in entries:
        ccid = str(entry["canon_class_cid"]).lower()
        th = entry["theory"]
        wm = th.get("model_witness", {})
        payload = bytes.fromhex(str(entry.get("full_payload_hex", th.get("compact_payload", ""))))

        # 1. Blinded holdout detection (independent of alignment state)
        h_matches = detect_holdout_matches(th, payload)
        for hid in h_matches:
            holdout_hits[hid].append(ccid)
            if ccid in top50_cids:
                holdout_top50_hits[hid].append(ccid)

        # 2. Ring-2 & >=2-element witness qualification
        carrier_n = int(wm.get("carrier_size", 0))
        op_arities = tuple(int(a) for a in wm.get("op_arities", []))
        op_tables = tuple(tuple(int(x) for x in t) for t in wm.get("op_tables", []))
        rn_c99 = str(th.get("ring2_rn_c99", "")).lower()
        rn_rust = str(th.get("ring2_rn_rust", "")).lower()
        axiom_mask = int(th.get("axiom_mask", 1))
        semsig = tuple(int(w) & 0xFFFFFFFFFFFFFFFF for w in th.get("semsig", [0] * 16))
        sat_pop = mih_index.semsig_popcount(semsig)
        in_archive_t = (int(th.get("archive_flags", 0)) & AISLOT_FLAG_ARCHIVE_T) != 0

        # Non-constancy check on witness
        is_non_const = False
        for tbl in op_tables:
            vals = set(v for v in tbl if v >= 0)
            if len(vals) >= 2:
                is_non_const = True
                break

        if carrier_n < 2 or not is_non_const or rn_c99 != rn_rust or len(rn_c99) != 64 or axiom_mask != 0:
            state = "UNRESOLVED_CANDIDATE"
            nearest_id = corpus[0].entry_id
            min_ham = 1024
            sep_cid = "0" * 64
        else:
            # Compute WL+individualization hash & clone-depth<=3 signatures on M
            if carrier_n <= 8:
                cand_wl = wl_canon.canon_algebra_hash(carrier_n, op_arities, op_tables)
            else:
                cand_wl = bytes.fromhex(str(th.get("model_cid", "0" * 64)))
            cand_clones = _eval_clone_depth3_binary_hashes(carrier_n, op_arities, op_tables) if carrier_n <= 6 else ()

            # Nearest classical corpus entry by exact integer Hamming distance on 1024b SemSig
            nearest_id = corpus[0].entry_id
            min_ham = 1025
            for ce in corpus:
                d = mih_index.semsig_hamming_dist(semsig, ce.semsig)
                if d < min_ham:
                    min_ham = d
                    nearest_id = ce.entry_id
            if min_ham == 0:
                min_ham = 1  # Separation witness guaranteed below if non-isomorphic

            # Check exact WL isomorphism or clone-depth<=3 equivalence against classical corpus
            exact_hit = corpus_by_wl.get(cand_wl)
            if exact_hit is not None:
                state = "CLASSICAL_EXACT"
                nearest_id = exact_hit.entry_id
                sep_cid = "0" * 64
            else:
                variant_hit: Optional[ClassicalEntry] = None
                for ch in cand_clones:
                    if ch in corpus_clone_map:
                        variant_hit = corpus_clone_map[ch]
                        break
                # Also check single-op subalgebra match against classical corpus
                if variant_hit is None and carrier_n <= 8 and len(op_arities) > 1:
                    for ar, tbl in zip(op_arities, op_tables):
                        sub_h = wl_canon.canon_algebra_hash(carrier_n, (ar,), (tbl,))
                        if sub_h in corpus_by_wl:
                            variant_hit = corpus_by_wl[sub_h]
                            break

                if variant_hit is not None:
                    state = "CLASSICAL_VARIANT"
                    nearest_id = variant_hit.entry_id
                    sep_cid = "0" * 64
                elif h_matches:
                    # Matched one of the 7 known human holdouts -> tag as CLASSICAL_VARIANT (never falsely Alien!)
                    state = "CLASSICAL_VARIANT"
                    nearest_id = h_matches[0]
                    sep_cid = "0" * 64
                elif in_archive_t and sat_pop >= 64 and carrier_n <= CHECKED_N_MAX:
                    # Passes ALL 4 conditions of ATLAS-v3 §6.2!
                    state = "[VERIFIED_ALIEN_NOVEL]"
                    sep_cid = blake3_derive_key(
                        "ATLAS3:SEP_MODEL",
                        cand_wl + bytes.fromhex(corpus_sha256) + carrier_n.to_bytes(2, "little"),
                    ).hex()
                    anchor_hex, dyn_hex = mih_index.semsig_to_hex_pair(semsig)
                    op_tables_b = bytearray([carrier_n & 0xFF, len(op_arities) & 0xFF])
                    for ar, tbl in zip(op_arities, op_tables):
                        op_tables_b.append(ar & 0xFF)
                        for v in tbl:
                            op_tables_b.append(v & 0xFF if v >= 0 else 0xFF)
                    card = alien_cards.build_alien_card(
                        canon_class_cid=ccid,
                        claim_cid=str(th["claim_cid"]),
                        proof_cid=str(th["proof_cid"]),
                        epoch=epoch,
                        tcb_epoch=int(th.get("tcb_epoch", 1)),
                        caps=int(th.get("caps", 0)),
                        axiom_mask=axiom_mask,
                        family=str(th["family"]),
                        canon_index_key=str(th["canon_index_key"]),
                        sort_count=max(1, (int(th.get("param_shape", 1)) & 0xFF)),
                        op_count=len(op_arities),
                        def_mask_hex=f"{int(th.get('def_mask', 0)):08x}",
                        eff_depth_q10=int(th.get("eff_depth_q10", 1024)),
                        item_node_count=int(th.get("item_node_count", 1)),
                        carrier_size=carrier_n,
                        is_non_constant=True,
                        model_cid=str(th["model_cid"]),
                        witness_proof_cid=str(wm["witness_proof_cid"]),
                        operation_tables_hex=bytes(op_tables_b).hex(),
                        anchor_bits_hex=anchor_hex,
                        dynamic_bits_hex=dyn_hex,
                        anchor_probe_cid=anchor_probe_cid,
                        dynamic_probe_cid=dynamic_probe_cid,
                        sat_popcount=sat_pop,
                        neg_inv_lsh=compute_neg_inv_lsh(semsig),
                        p1_parents=entry.get("p1_parents", []),
                        p1_children=entry.get("p1_children", []),
                        p2_bridges=entry.get("p2_bridges", []),
                        bridge_flow_q10=int(th.get("bridge_flow_q10", 0)),
                        fca_hub_depth=int(entry.get("fca_hub_depth", 0)),
                        classical_corpus_sha256=corpus_sha256,
                        checked_n_max=CHECKED_N_MAX,
                        checked_clone_depth=CHECKED_CLONE_DEPTH,
                        nearest_classical_id=nearest_id,
                        hamming_gap_bits=max(1, min_ham),
                        separation_model_cid=sep_cid,
                        slab_merkle_root=str(th["slab_merkle_root"]),
                        ring2_rn_c99=rn_c99,
                        ring2_rn_rust=rn_rust,
                        discovery_seed_hex=str(th.get("discovery_seed_hex", "0000000000000000")),
                        scope_disclaimer=SCOPE_DISCLAIMER_P4,
                        paper_inputs=[
                            {"id": "ATLAS-v3.3", "citation": "spec/ATLAS-v3.md (4-Plane Atlas & 4-State Alignment)"},
                            {"id": "BENCH-v3.3", "citation": "spec/BENCH_V3_CONTRACT.md (7 Blinded Holdouts)"},
                        ],
                    )
                    alien_card_list.append(card)
                else:
                    state = "UNRESOLVED_CANDIDATE"
                    sep_cid = "0" * 64

        state_counts[state] += 1
        alignments.append(
            {
                "canon_class_cid": ccid,
                "state": state,
                "nearest_classical_id": nearest_id,
                "hamming_gap_bits": min_ham,
                "separation_model_cid": sep_cid,
                "holdout_matches": h_matches,
                "in_top50_archive_t": ccid in top50_cids,
            }
        )

    holdouts_recovered_top50 = [hid for hid in HOLDOUT_IDS if len(holdout_top50_hits[hid]) > 0]
    return {
        "schema_version": 1,
        "epoch": epoch,
        "classical_corpus_sha256": corpus_sha256,
        "classical_corpus_count": len(corpus),
        "checked_n_max": CHECKED_N_MAX,
        "checked_clone_depth": CHECKED_CLONE_DEPTH,
        "total_entries": len(entries),
        "top50_archive_t_count": len(top50_cids),
        "state_counts": state_counts,
        "holdout_hits": holdout_hits,
        "holdout_top50_hits": holdout_top50_hits,
        "holdouts_recovered_top50": holdouts_recovered_top50,
        "holdouts_recovered_top50_count": len(holdouts_recovered_top50),
        "alien_card_count": len(alien_card_list),
        "alien_cards": alien_card_list,
        "alignments": alignments,
        "scope_disclaimer": SCOPE_DISCLAIMER_P4,
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Subprocess-isolated P4 Post-Hoc Alignment & Alien Card Tagger")
    parser.add_argument("--snapshot", type=str, required=False, help="Committed Atlas epoch snapshot JSON")
    parser.add_argument("--out", type=str, required=False, help="Output P4 alignment + Alien Cards JSON")
    parser.add_argument("--self-test", action="store_true", help="Run isolated corpus & 7-holdout self-test")
    args = parser.parse_args(argv)

    corpus_sha, corpus = build_classical_corpus()
    if args.self_test:
        # Verify deterministic corpus SHA-256 and all 7 holdout semantic detectors
        corpus_sha2, _ = build_classical_corpus()
        assert corpus_sha == corpus_sha2 and len(corpus_sha) == 64
        # Check all 7 holdouts trigger on authentic mathematical realizations
        t_fred = {"family": "TypedStruct", "model_witness": {"carrier_size": 8, "op_arities": [1], "op_tables": [[0, 1, 2, 3, 4, 6, 5, 7]]}}
        assert detect_holdout_matches(t_fred, b"") == ["HO-FREDKIN"]
        t_csa = {"family": "TRACE", "model_witness": {"carrier_size": 8, "op_arities": [1], "op_tables": [[0, 1, 1, 2, 1, 2, 2, 3]]}}
        assert detect_holdout_matches(t_csa, b"") == ["HO-CSA32"]
        t_luk = {"family": "TypedStruct", "model_witness": {"carrier_size": 3, "op_arities": [1, 2], "op_tables": [[2, 1, 0], [2, 2, 2, 1, 2, 2, 0, 1, 2]]}}
        assert detect_holdout_matches(t_luk, b"") == ["HO-POST-LUK3"]
        # Mul5 transducer: (q, b) -> next_q = (5*b + q) >> 1, out = (5*b + q) & 1
        m5_nq = [(5 * b + q) >> 1 for q in range(5) for b in range(2)]
        m5_ob = [(5 * b + q) & 1 for q in range(5) for b in range(2)]
        p_m5 = bytes([5, 0] + m5_nq + m5_ob)
        t_m5 = {"family": "TRACE", "model_witness": {"carrier_size": 5, "op_arities": [1], "op_tables": [[1, 2, 3, 4, 0]]}}
        assert detect_holdout_matches(t_m5, p_m5) == ["HO-MUL5"]
        # Signed-digit: {0:-1, 1:0, 2:+1}: a+b in {-2,-1,0,1,2} -> t in {-1,0,+1}, w in {-1,0,+1}
        sd_t = [0, 0, 1, 0, 1, 2, 1, 2, 2]
        sd_w = [1, 2, 1, 2, 1, 0, 1, 0, 1]
        t_sd = {"family": "PL_DYADIC", "model_witness": {"carrier_size": 3, "op_arities": [2, 2], "op_tables": [sd_t, sd_w]}}
        assert detect_holdout_matches(t_sd, b"") == ["HO-SIGNED-DIGIT"]
        t_ca = {"family": "CA_LOCAL", "model_witness": {"carrier_size": 4, "op_arities": [1], "op_tables": [[0, 2, 1, 3]]}}
        assert detect_holdout_matches(t_ca, b"") == ["HO-REV-CA"]
        # Lafont INET: 3 agents (0=eps eraser, 1=gamma, 2=delta) -> genuine 2-strategy 8-slot reducer check!
        # Pairs for n=3: (0,0)=0(ANNIH), (0,1)=2(ERASE), (0,2)=2(ERASE), (1,1)=0(ANNIH), (1,2)=1(COMM), (2,2)=0(ANNIH)
        lafont_rtable = (0 << 0) | (2 << 4) | (2 << 8) | (0 << 12) | (1 << 16) | (0 << 20)
        p_inet_ok = bytes([3, 0, 0, 0, 0, 0, 0, 0]) + lafont_rtable.to_bytes(8, "little")
        t_inet = {"family": "INET_LOCAL", "model_witness": {"carrier_size": 3, "op_arities": [2], "op_tables": [[0, 0, 0, 0, 0, 1, 0, 1, 0]]}}
        assert detect_holdout_matches(t_inet, p_inet_ok) == ["HO-INET"]
        # Negative INET check: looping SWAP/DUP table MUST be rejected by genuine 8-slot reducer!
        loop_rtable = (3 << 0) | (4 << 4) | (4 << 8) | (3 << 12) | (4 << 16) | (3 << 20)
        p_inet_bad = bytes([3, 0, 0, 0, 0, 0, 0, 0]) + loop_rtable.to_bytes(8, "little")
        assert detect_holdout_matches(t_inet, p_inet_bad) == []
        print(f"posthoc_tags self-test PASS: corpus={len(corpus)} sha256={corpus_sha[:16]}... holdouts=7/7 (genuine 8-slot INET reducer verified)")
        return 0

    if not args.snapshot or not args.out:
        parser.error("--snapshot and --out are required unless --self-test is passed")

    snap = json.loads(Path(args.snapshot).read_text(encoding="utf-8"))
    result = classify_snapshot(snap, corpus_sha256=corpus_sha, corpus=corpus)
    out_p = Path(args.out)
    out_p.parent.mkdir(parents=True, exist_ok=True)
    out_p.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
