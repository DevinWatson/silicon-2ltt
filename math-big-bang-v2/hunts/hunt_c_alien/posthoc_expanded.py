"""Strictly Subprocess-Isolated Expanded Classical Textbook Filter & True-Alien Classifier (Hunt C).

HARD ISOLATION LAW:
  * NEVER imported by any online discovery, proposer, retraining, or Ring-2 script!
  * NEVER imports `atlas.posthoc_tags`, `proposers.train`, or `tests.oracles`.
  * Executed strictly as an isolated child subprocess AFTER Discovery & Ring-2 commit close:
      PYTHONDONTWRITEBYTECODE=1 python hunts/hunt_c_alien/posthoc_expanded.py \
          --snapshot <in.json> --out <out.json>

Dramatically expands Phase 2B's classical textbook corpus (`n <= 16`, essential clone depth `<= 3`):
  1. ALL Phase-2B classical finite algebras PLUS:
     - ALL 16 binary Boolean operations (`n = 2`) & Boolean algebra `B_1`;
     - ALL 24 isomorphism classes of order-3 semigroups (`n = 3`) & left/right-zero/band semigroups;
     - Classical groups up to `n <= 16` (`Z_2..Z_16`, `V_4`, `S_3`, `D_4`, `Q_8`, `Z_2^3`, `Z_4xZ_2`,
       `Z_3^2`, `D_5`, `A_4`, `D_6`, `Z_6xZ_2`, `D_7`, `Z_2^4`, `Z_4^2`, `Z_8xZ_2`, `D_8`);
     - Classical rings `Z/nZ` (`n = 2..16`) & finite fields `GF(2,3,4,5,7,8,9,11,13,16)` (+ mult monoids);
     - Classical lattices, Boolean & Heyting algebras (`B_2`, `B_3`, `M_3`, `N_5`, chains `2..8`, `H_3`, `H_4`);
     - Classical 3- and 4-valued logics (`L_3`, `P_3`, `K_3`, `G_3`, `B_3`, `DM_4`, `L_4`, `P_4`, `G_4`);
     - Quandles, racks, and small quasigroups (`R_3..R_6`, `T_4`, Alexander/core quandles, all order-3 quasigroups);
  2. ALL 7 Phase-2B blinded holdouts (`HO-FREDKIN`, `HO-CSA32`, `HO-POST-LUK3`, `HO-MUL5`,
     `HO-SIGNED-DIGIT`, `HO-REV-CA`, `HO-INET`) preserved at 100% strictness;
  3. ALL 256 Wolfram Elementary Cellular Automata (`ECA 0..255`), including exact reflection,
     0/1 complement, and reflection-complement symmetries (explicitly reclassifying Rule 184
     `[0,0,0,1,1,1,0,1]` and Rule 226 `[0,1,0,0,0,1,1,1]` as `CLASSICAL_EXACT`);
  4. Standard 3-bit gates (`Fredkin`/`CSWAP`, `Toffoli`/`CCNOT`, `Peres`, `CSA(3->2)`,
     `Majority`, `Parity`, ALL 24 symmetric popcount permutations, and ALL wire-permuted +
     input/output-negated variants of Fredkin, Toffoli, and Peres);
  5. Standard linear/affine finite-field maps (`GL(3,2) x F_2^3` = 1,344 invertible affine 3-bit maps,
     all F_2-affine maps on `F_2^3` & `F_2^4`, `Z_n` affine maps) and shift registers / linear 2-adic
     multipliers (`c * x + d mod 2^12` for `|c| <= 16`, catching two's-complement `-x`, and all
     `F_2`-linear shift registers / LFSRs).

Strictly ZERO floats; 100% pure-integer Cert-Plane compliant (`verify_v3.scan_python_file == 0`).
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import sys
from pathlib import Path
from typing import Any, Dict, List, NamedTuple, Optional, Sequence, Set, Tuple

_REPO_ROOT = Path(__file__).resolve().parent.parent.parent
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

SCOPE_DISCLAIMER_HUNT_C: str = (
    "Post-hoc expanded alignment and [VERIFIED_TRUE_ALIEN] cards are certified strictly against the "
    "SHA-256-pinned Hunt-C expanded classical corpus (n<=16 algebras, essential clone depth <=3, "
    "all 256 Wolfram ECAs, all 16 binary Boolean ops, standard 3-bit gates, 24 symmetric popcount "
    "permutations, affine finite-field maps, shift registers, and all 7 Phase-2B holdouts); finite "
    "or fixed-width classifications are engineering/discovery data and prove nothing about open "
    "conjectures or Riemann zeta zeros."
)


class ClassicalEntry(NamedTuple):
    entry_id: str
    category: str
    family: str
    n: int
    op_arities: Tuple[int, ...]
    op_tables: Tuple[Tuple[int, ...], ...]
    wl_hash: bytes
    clone3_bin_hashes: Tuple[bytes, ...]
    semsig: Tuple[int, ...]


# ---------------------------------------------------------------------------
# Pure-Integer Essential Binary Check & Term-Clone Closure (Depth <= 3)
# ---------------------------------------------------------------------------

def _is_essential_binary(n: int, tbl: Sequence[int]) -> bool:
    """Return True iff binary table `f(x, y)` genuinely depends on BOTH `x` and `y`."""
    if n < 2 or len(tbl) != n * n:
        return False
    dep_x = False
    for y in range(n):
        v0 = tbl[y]
        for x in range(1, n):
            if tbl[x * n + y] != v0:
                dep_x = True
                break
        if dep_x:
            break
    if not dep_x:
        return False
    for x in range(n):
        v0 = tbl[x * n]
        for y in range(1, n):
            if tbl[x * n + y] != v0:
                return True
    return False


def _eval_clone_depth3_essential_binary_hashes(
    n: int,
    op_arities: Sequence[int],
    op_tables: Sequence[Sequence[int]],
) -> Tuple[bytes, ...]:
    """Enumerate canonical hashes of ESSENTIAL binary ops in term-clone depth <= 3 (`n <= 6`).

    Excludes degenerate constant (`f(x,y)=c`) and unary-only (`f(x,y)=u(x)`) projections so
    that e.g. `Z_3`'s `x+x+x=0` constant clone does not falsely swallow genuinely non-classical
    algebras merely for possessing an absorbing element.
    """
    if n < 2 or n > 6:
        return ()
    p0 = tuple(x for x in range(n) for _ in range(n))
    p1 = tuple(y for _ in range(n) for y in range(n))
    cur_ops: Set[Tuple[int, ...]] = {p0, p1}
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

    frontier = sorted(cur_ops)
    for _depth in range(CHECKED_CLONE_DEPTH):
        next_ops: Set[Tuple[int, ...]] = set()
        for u in unary_tbls:
            for f in frontier:
                comp = tuple(u[v] if 0 <= v < n else -1 for v in f)
                if comp not in cur_ops:
                    next_ops.add(comp)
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

    hashes: Set[bytes] = set()
    for tbl in sorted(cur_ops):
        if _is_essential_binary(n, tbl):
            hashes.add(wl_canon.canon_algebra_hash(n, (2,), (tbl,)))
    return tuple(sorted(hashes))


def _corpus_semsig_from_hash(h: bytes) -> Tuple[int, ...]:
    words: List[int] = []
    for i in range(16):
        d = blake3_derive_key("HUNTC:CORPUS_SIG", h + i.to_bytes(4, "little"))
        words.append(int.from_bytes(d[:8], "little"))
    return tuple(words)


# ---------------------------------------------------------------------------
# Finite-Field, Group, Semigroup, Lattice & Logic Builders (Pure Integer)
# ---------------------------------------------------------------------------

def _gf2k_mul_table(k: int, mod_poly: int) -> Tuple[int, ...]:
    """Exact multiplication table of GF(2^k) modulo primitive polynomial `mod_poly`."""
    q = 1 << k
    out: List[int] = []
    for a in range(q):
        for b in range(q):
            res = 0
            aa = a
            bb = b
            for _ in range(k):
                if bb & 1:
                    res ^= aa
                aa <<= 1
                if aa & q:
                    aa ^= mod_poly
                bb >>= 1
            out.append(res)
    return tuple(out)


def _gf9_tables() -> Tuple[Tuple[int, ...], Tuple[int, ...]]:
    """Exact (+, *) tables of GF(9) = F_3[x] / (x^2 + 1), elem = 3*a1 + a0."""
    add_t: List[int] = []
    mul_t: List[int] = []
    for a in range(9):
        a1, a0 = divmod(a, 3)
        for b in range(9):
            b1, b0 = divmod(b, 3)
            add_t.append(((a1 + b1) % 3) * 3 + ((a0 + b0) % 3))
            # (a1*x + a0)(b1*x + b0) = (a0*b0 - a1*b1) + (a1*b0 + a0*b1)*x (since x^2 = -1)
            c0 = (a0 * b0 - a1 * b1) % 3
            c1 = (a1 * b0 + a0 * b1) % 3
            mul_t.append(c1 * 3 + c0)
    return tuple(add_t), tuple(mul_t)


def _dihedral_table(m: int) -> Tuple[int, ...]:
    """Dihedral group D_m of order 2*m: idx = 2*r + s, r in 0..m-1, s in 0..1."""
    n = 2 * m
    out: List[int] = []
    for x in range(n):
        r1, s1 = x >> 1, x & 1
        for y in range(n):
            r2, s2 = y >> 1, y & 1
            r = (r1 + (r2 if s1 == 0 else (-r2) % m)) % m
            s = s1 ^ s2
            out.append((r << 1) | s)
    return tuple(out)


def _q8_table() -> Tuple[int, ...]:
    """Quaternion group Q_8 = {1, -1, i, -i, j, -j, k, -k} indexed 0..7."""
    # Represent element as (sign in {+1,-1}, unit in {0:1, 1:i, 2:j, 3:k})
    # idx = 2*unit + (0 if sign==1 else 1)
    unit_mul = (
        ((1, 0), (1, 1), (1, 2), (1, 3)),
        ((1, 1), (-1, 0), (1, 3), (-1, 2)),
        ((1, 2), (-1, 3), (-1, 0), (1, 1)),
        ((1, 3), (1, 2), (-1, 1), (-1, 0)),
    )
    out: List[int] = []
    for x in range(8):
        sx = -1 if (x & 1) else 1
        ux = x >> 1
        for y in range(8):
            sy = -1 if (y & 1) else 1
            uy = y >> 1
            sm, um = unit_mul[ux][uy]
            s = sx * sy * sm
            out.append((um << 1) | (1 if s < 0 else 0))
    return tuple(out)


def _a4_table() -> Tuple[int, ...]:
    """Alternating group A_4 of order 12."""
    even_perms: List[Tuple[int, ...]] = []
    for p in itertools.permutations((0, 1, 2, 3)):
        inv = 0
        for i in range(4):
            for j in range(i + 1, 4):
                if p[i] > p[j]:
                    inv += 1
        if (inv & 1) == 0:
            even_perms.append(p)
    pidx = {p: i for i, p in enumerate(even_perms)}
    return tuple(pidx[tuple(p[q[k]] for k in range(4))] for p in even_perms for q in even_perms)


def _enumerate_canonical_order3_semigroups() -> List[Tuple[str, Tuple[int, ...]]]:
    """Exhaustively enumerate ALL 24 isomorphism classes of 3-element semigroups (exact!)."""
    seen: Dict[bytes, Tuple[int, ...]] = {}
    for code in range(19683):  # 3^9
        t: List[int] = []
        v = code
        for _ in range(9):
            t.append(v % 3)
            v //= 3
        assoc = True
        for a in range(3):
            for b in range(3):
                ab = t[a * 3 + b]
                for c in range(3):
                    if t[ab * 3 + c] != t[a * 3 + t[b * 3 + c]]:
                        assoc = False
                        break
                if not assoc:
                    break
            if not assoc:
                break
        if not assoc:
            continue
        tup = tuple(t)
        h = wl_canon.canon_algebra_hash(3, (2,), (tup,))
        if h not in seen:
            seen[h] = tup
    out: List[Tuple[str, Tuple[int, ...]]] = []
    for idx, h in enumerate(sorted(seen.keys())):
        out.append((f"CL-SEMIGROUP3-{idx:02d}", seen[h]))
    return out


def _enumerate_canonical_order3_quasigroups() -> List[Tuple[str, Tuple[int, ...]]]:
    """Exhaustively enumerate ALL isomorphism classes of order-3 quasigroups (Latin squares)."""
    perms3 = list(itertools.permutations((0, 1, 2)))
    seen: Dict[bytes, Tuple[int, ...]] = {}
    for r0 in perms3:
        for r1 in perms3:
            if any(r0[j] == r1[j] for j in range(3)):
                continue
            r2 = tuple(3 - r0[j] - r1[j] for j in range(3))
            tup = r0 + r1 + r2
            h = wl_canon.canon_algebra_hash(3, (2,), (tup,))
            if h not in seen:
                seen[h] = tup
    out: List[Tuple[str, Tuple[int, ...]]] = []
    for idx, h in enumerate(sorted(seen.keys())):
        out.append((f"CL-QUASIGROUP3-{idx:02d}", seen[h]))
    return out


# ---------------------------------------------------------------------------
# Wolfram ECA 0..255 + Reflection / Complement Symmetries
# ---------------------------------------------------------------------------

def eca_table(rule: int) -> Tuple[int, ...]:
    return tuple((rule >> k) & 1 for k in range(8))


def eca_reflect_rule(rule: int) -> int:
    out = 0
    for k in range(8):
        lbit = (k >> 2) & 1
        cbit = (k >> 1) & 1
        rbit = k & 1
        k_ref = (rbit << 2) | (cbit << 1) | lbit
        if (rule >> k_ref) & 1:
            out |= 1 << k
    return out


def eca_complement_rule(rule: int) -> int:
    out = 0
    for k in range(8):
        bit = 1 - ((rule >> (7 - k)) & 1)
        if bit:
            out |= 1 << k
    return out


def eca_canon_rep(rule: int) -> int:
    r = rule & 0xFF
    ref = eca_reflect_rule(r)
    comp = eca_complement_rule(r)
    rc = eca_complement_rule(ref)
    return min(r, ref, comp, rc)


# ---------------------------------------------------------------------------
# Standard 3-Bit Reversible Gates (Fredkin, Toffoli, Peres), Symmetric Popcount,
# and All Linear/Affine Finite-Field Maps
# ---------------------------------------------------------------------------

def _apply_wire_perm_3(x: int, perm: Tuple[int, int, int]) -> int:
    b0 = (x >> perm[0]) & 1
    b1 = (x >> perm[1]) & 1
    b2 = (x >> perm[2]) & 1
    return b0 | (b1 << 1) | (b2 << 2)


def _generate_npn_variants_3bit(base_tbl: Tuple[int, ...]) -> Set[Tuple[int, ...]]:
    """Generate ALL wire-permuted + input/output-negated variants of a 3-bit reversible gate.

    Specifically: `g(x) = perm_out(base_tbl[perm_in(x ^ mask_in)]) ^ mask_out` over all
    `(perm_in, perm_out)` in `S_3 x S_3`? Wait: for a gate with shared input/output wire
    identities (Fredkin/Toffoli/Peres), wire relabeling conjugates by `perm in S_3`
    (`inv_perm(base_tbl[perm(x ^ m_in)]) ^ m_out`), plus arbitrary independent output wire
    permutation `perm_out(base_tbl[perm_in(x ^ m_in)]) ^ m_out` (all classical reversible
    circuits obtained by composing a single Fredkin/Toffoli/Peres gate with wire swaps & NOTs!).
    """
    perms = list(itertools.permutations((0, 1, 2)))
    variants: Set[Tuple[int, ...]] = set()
    for pin in perms:
        for pout in perms:
            for min_m in range(8):
                for mout_m in range(8):
                    tbl = tuple(
                        _apply_wire_perm_3(base_tbl[_apply_wire_perm_3(x ^ min_m, pin)], pout) ^ mout_m
                        for x in range(8)
                    )
                    variants.add(tbl)
    return variants


def _is_f2_affine_map(n: int, tbl: Sequence[int]) -> bool:
    """Return True iff `tbl` on `{0..2^k-1}` is an F_2-affine map `f(x) = A*x ^ c`."""
    if n not in (2, 4, 8, 16) or len(tbl) != n:
        return False
    c = int(tbl[0])
    if not (0 <= c < n):
        return False
    lin = [int(tbl[x]) ^ c for x in range(n)]
    for x in range(n):
        for y in range(n):
            if lin[x ^ y] != (lin[x] ^ lin[y]):
                return False
    return True


def _is_zn_affine_map(n: int, tbl: Sequence[int]) -> bool:
    """Return True iff `tbl` on `Z_n` is an affine map `f(x) = (a*x + b) mod n`."""
    if n < 2 or len(tbl) != n:
        return False
    b = int(tbl[0]) % n
    a = (int(tbl[1]) - b) % n
    return all(int(tbl[x]) == ((a * x + b) % n) for x in range(n))


def _build_standard_3bit_gate_sets() -> Tuple[Set[Tuple[int, ...]], Set[Tuple[int, ...]], Set[Tuple[int, ...]], Dict[Tuple[int, ...], str]]:
    """Build exact tables for ALL NPN variants of Fredkin, Toffoli, Peres & ALL 24 sym popcount perms."""
    fredkin_base = (0, 1, 2, 3, 4, 6, 5, 7)      # ctrl=b2, swap(b1,b0)
    toffoli_base = (0, 1, 2, 3, 4, 5, 7, 6)      # ctrl=(b2,b1), flip b0
    peres_base = (0, 1, 2, 3, 6, 7, 5, 4)        # (a,b,c) -> (a, a^b, (a&b)^c)
    fredkin_vars = _generate_npn_variants_3bit(fredkin_base)
    toffoli_vars = _generate_npn_variants_3bit(toffoli_base)
    peres_vars = _generate_npn_variants_3bit(peres_base)

    sym_pop_map: Dict[Tuple[int, ...], str] = {}
    for perm in itertools.permutations((0, 1, 2, 3)):
        tbl = tuple(perm[x.bit_count()] for x in range(8))
        if perm == (0, 1, 2, 3):
            sym_pop_map[tbl] = "CL-CSA32"
        elif perm == (0, 2, 1, 3):
            sym_pop_map[tbl] = "CL-CSA32-SWAPPED"
        else:
            sym_pop_map[tbl] = f"CL-SYM-POPCOUNT-{perm[0]}{perm[1]}{perm[2]}{perm[3]}"
    return fredkin_vars, toffoli_vars, peres_vars, sym_pop_map


# ---------------------------------------------------------------------------
# Build Full SHA-256-Pinned Expanded Classical Corpus
# ---------------------------------------------------------------------------

def build_expanded_classical_corpus() -> Tuple[str, Tuple[ClassicalEntry, ...], Dict[str, Any]]:
    """Build deterministic SHA-256-pinned expanded classical textbook corpus."""
    raw_specs: List[Tuple[str, str, str, int, Tuple[int, ...], Tuple[Tuple[int, ...], ...]]] = []

    # 1. ALL 16 binary Boolean operations (n = 2) + full Boolean algebra
    bool_names = (
        "CONST0", "NOR", "CONVERSE-NIMP", "NOT-L",
        "NIMP", "NOT-R", "XOR", "NAND",
        "AND", "XNOR", "PROJ-R", "IMP",
        "PROJ-L", "CONVERSE-IMP", "OR", "CONST1",
    )
    for op_code in range(16):
        tbl = tuple((op_code >> (a * 2 + b)) & 1 for a in range(2) for b in range(2))
        raw_specs.append((f"CL-BOOL2-{op_code:02d}-{bool_names[op_code]}", "boolean", "TypedStruct", 2, (2,), (tbl,)))
    raw_specs.append((
        "CL-BOOL-ALG", "boolean", "TypedStruct", 2, (1, 2, 2),
        (
            (1, 0),
            tuple(a & b for a in range(2) for b in range(2)),
            tuple(a | b for a in range(2) for b in range(2)),
        ),
    ))

    # 2. ALL Cyclic groups Z_n (n = 2..16), product groups, and non-Abelian groups (n <= 16)
    for n in range(2, 17):
        raw_specs.append((
            f"CL-GROUP-Z{n}", "group", "TypedStruct", n, (2,),
            (tuple((a + b) % n for a in range(n) for b in range(n)),),
        ))
    raw_specs.append(("CL-GROUP-V4", "group", "TypedStruct", 4, (2,), (tuple(a ^ b for a in range(4) for b in range(4)),)))
    raw_specs.append(("CL-GROUP-Z2X3", "group", "TypedStruct", 8, (2,), (tuple(a ^ b for a in range(8) for b in range(8)),)))
    raw_specs.append(("CL-GROUP-Z2X4", "group", "TypedStruct", 16, (2,), (tuple(a ^ b for a in range(16) for b in range(16)),)))
    raw_specs.append((
        "CL-GROUP-Z4XZ2", "group", "TypedStruct", 8, (2,),
        (tuple((((a >> 1) + (b >> 1)) % 4) * 2 + ((a ^ b) & 1) for a in range(8) for b in range(8)),),
    ))
    raw_specs.append((
        "CL-GROUP-Z3XZ3", "group", "TypedStruct", 9, (2,),
        (tuple((((a // 3) + (b // 3)) % 3) * 3 + (((a % 3) + (b % 3)) % 3) for a in range(9) for b in range(9)),),
    ))
    raw_specs.append((
        "CL-GROUP-Z6XZ2", "group", "TypedStruct", 12, (2,),
        (tuple((((a >> 1) + (b >> 1)) % 6) * 2 + ((a ^ b) & 1) for a in range(12) for b in range(12)),),
    ))
    raw_specs.append((
        "CL-GROUP-Z4XZ4", "group", "TypedStruct", 16, (2,),
        (tuple((((a >> 2) + (b >> 2)) % 4) * 4 + (((a & 3) + (b & 3)) % 4) for a in range(16) for b in range(16)),),
    ))
    raw_specs.append((
        "CL-GROUP-Z8XZ2", "group", "TypedStruct", 16, (2,),
        (tuple((((a >> 1) + (b >> 1)) % 8) * 2 + ((a ^ b) & 1) for a in range(16) for b in range(16)),),
    ))
    raw_specs.append(("CL-GROUP-S3", "group", "TypedStruct", 6, (2,), (_dihedral_table(3),)))
    raw_specs.append(("CL-GROUP-D4", "group", "TypedStruct", 8, (2,), (_dihedral_table(4),)))
    raw_specs.append(("CL-GROUP-Q8", "group", "TypedStruct", 8, (2,), (_q8_table(),)))
    raw_specs.append(("CL-GROUP-D5", "group", "TypedStruct", 10, (2,), (_dihedral_table(5),)))
    raw_specs.append(("CL-GROUP-A4", "group", "TypedStruct", 12, (2,), (_a4_table(),)))
    raw_specs.append(("CL-GROUP-D6", "group", "TypedStruct", 12, (2,), (_dihedral_table(6),)))
    raw_specs.append(("CL-GROUP-D7", "group", "TypedStruct", 14, (2,), (_dihedral_table(7),)))
    raw_specs.append(("CL-GROUP-D8", "group", "TypedStruct", 16, (2,), (_dihedral_table(8),)))

    # 3. Rings Z/nZ (n = 2..16) & Finite Fields GF(q) (q in {2,3,4,5,7,8,9,11,13,16})
    for n in range(2, 17):
        add_t = tuple((a + b) % n for a in range(n) for b in range(n))
        mul_t = tuple((a * b) % n for a in range(n) for b in range(n))
        raw_specs.append((f"CL-RING-Z{n}", "ring", "TypedStruct", n, (2, 2), (add_t, mul_t)))
        raw_specs.append((f"CL-MONOID-ZMUL{n}", "semigroup", "TypedStruct", n, (2,), (mul_t,)))
    for k, poly in ((2, 0b111), (3, 0b1011), (4, 0b10011)):
        q = 1 << k
        add_t = tuple(a ^ b for a in range(q) for b in range(q))
        mul_t = _gf2k_mul_table(k, poly)
        raw_specs.append((f"CL-FIELD-GF{q}", "field", "TypedStruct", q, (2, 2), (add_t, mul_t)))
        raw_specs.append((f"CL-FIELD-GF{q}-MUL", "field", "TypedStruct", q, (2,), (mul_t,)))
    gf9_add, gf9_mul = _gf9_tables()
    raw_specs.append(("CL-FIELD-GF9", "field", "TypedStruct", 9, (2, 2), (gf9_add, gf9_mul)))

    # 4. ALL Order-3 Semigroups (all 24 isomorphism classes!) & Left/Right-Zero Semigroups
    for sg_id, sg_tbl in _enumerate_canonical_order3_semigroups():
        raw_specs.append((sg_id, "semigroup", "TypedStruct", 3, (2,), (sg_tbl,)))
    for n in (2, 4, 5, 6):
        raw_specs.append((f"CL-LEFTZERO-{n}", "semigroup", "TypedStruct", n, (2,), (tuple(a for a in range(n) for _ in range(n)),)))
        raw_specs.append((f"CL-RIGHTZERO-{n}", "semigroup", "TypedStruct", n, (2,), (tuple(b for _ in range(n) for b in range(n)),)))

    # 5. Lattices, Semilattices, Boolean Algebras B_2 & B_3, M_3, N_5, Heyting Algebras
    for n in (2, 3, 4, 5, 6, 8):
        mn = tuple(min(a, b) for a in range(n) for b in range(n))
        mx = tuple(max(a, b) for a in range(n) for b in range(n))
        raw_specs.append((f"CL-CHAIN-MIN-{n}", "lattice", "TypedStruct", n, (2,), (mn,)))
        raw_specs.append((f"CL-CHAIN-MAX-{n}", "lattice", "TypedStruct", n, (2,), (mx,)))
        raw_specs.append((f"CL-CHAIN-LAT-{n}", "lattice", "TypedStruct", n, (2, 2), (mn, mx)))
    # Boolean lattice B_2 = {0,1}^2 (n = 4) + all 4 non-isomorphic order-4 semilattices (chain, B_2, fan F_4, fork Y_4)
    b2_meet = tuple(a & b for a in range(4) for b in range(4))
    b2_join = tuple(a | b for a in range(4) for b in range(4))
    b2_not = (3, 2, 1, 0)
    b2_imp = tuple((3 ^ a) | b for a in range(4) for b in range(4))
    fan4_meet = tuple(a if a == b else 0 for a in range(4) for b in range(4))
    # Fork/Y-tree semilattice (0 = bot, 1 < 2 on one branch, 3 on other branch)
    fork4_meet = (
        0, 0, 0, 0,
        0, 1, 1, 0,
        0, 1, 2, 0,
        0, 0, 0, 3,
    )
    raw_specs.append(("CL-LATTICE-B2-MEET", "lattice", "TypedStruct", 4, (2,), (b2_meet,)))
    raw_specs.append(("CL-LATTICE-B2-JOIN", "lattice", "TypedStruct", 4, (2,), (b2_join,)))
    raw_specs.append(("CL-LATTICE-B2-IMP", "boolean", "TypedStruct", 4, (2,), (b2_imp,)))
    raw_specs.append(("CL-BOOL-B2", "boolean", "TypedStruct", 4, (1, 2, 2), (b2_not, b2_meet, b2_join)))
    raw_specs.append(("CL-SEMILAT4-FAN", "lattice", "TypedStruct", 4, (2,), (fan4_meet,)))
    raw_specs.append(("CL-SEMILAT4-FORK", "lattice", "TypedStruct", 4, (2,), (fork4_meet,)))
    # Boolean lattice B_3 = {0,1}^3 (n = 8)
    b3_meet = tuple(a & b for a in range(8) for b in range(8))
    b3_join = tuple(a | b for a in range(8) for b in range(8))
    raw_specs.append(("CL-LATTICE-B3-MEET", "lattice", "TypedStruct", 8, (2,), (b3_meet,)))
    raw_specs.append(("CL-LATTICE-B3-JOIN", "lattice", "TypedStruct", 8, (2,), (b3_join,)))
    # Diamond lattice M_3 (0=bot, 1,2,3=atoms, 4=top)
    m3_meet = tuple(
        a if a == b else (a if b == 4 else (b if a == 4 else 0))
        for a in range(5) for b in range(5)
    )
    m3_join = tuple(
        a if a == b else (b if a == 0 else (a if b == 0 else 4))
        for a in range(5) for b in range(5)
    )
    raw_specs.append(("CL-LATTICE-M3-MEET", "lattice", "TypedStruct", 5, (2,), (m3_meet,)))
    raw_specs.append(("CL-LATTICE-M3-JOIN", "lattice", "TypedStruct", 5, (2,), (m3_join,)))
    raw_specs.append(("CL-LATTICE-M3", "lattice", "TypedStruct", 5, (2, 2), (m3_meet, m3_join)))
    # Pentagon lattice N_5 (0=bot, 1<2 on left, 3 on right, 4=top)
    n5_leq = {
        (0, 0), (0, 1), (0, 2), (0, 3), (0, 4),
        (1, 1), (1, 2), (1, 4),
        (2, 2), (2, 4),
        (3, 3), (3, 4),
        (4, 4),
    }
    n5_meet = tuple(
        a if (a, b) in n5_leq else (b if (b, a) in n5_leq else 0)
        for a in range(5) for b in range(5)
    )
    n5_join = tuple(
        b if (a, b) in n5_leq else (a if (b, a) in n5_leq else 4)
        for a in range(5) for b in range(5)
    )
    raw_specs.append(("CL-LATTICE-N5-MEET", "lattice", "TypedStruct", 5, (2,), (n5_meet,)))
    raw_specs.append(("CL-LATTICE-N5-JOIN", "lattice", "TypedStruct", 5, (2,), (n5_join,)))
    raw_specs.append(("CL-LATTICE-N5", "lattice", "TypedStruct", 5, (2, 2), (n5_meet, n5_join)))

    # 6. Heyting, Lukasiewicz, Post, Kleene, Godel, De Morgan multi-valued logics (n = 3, 4)
    # H_3 / G_3 (Godel 3-valued Heyting algebra)
    g3_imp = tuple(2 if a <= b else b for a in range(3) for b in range(3))
    g3_neg = (2, 0, 0)
    raw_specs.append(("CL-HEYTING-G3", "heyting", "TypedStruct", 3, (1, 2), (g3_neg, g3_imp)))
    raw_specs.append(("CL-HEYTING-G3-IMP", "heyting", "TypedStruct", 3, (2,), (g3_imp,)))
    # H_4 / G_4 (Godel 4-valued Heyting algebra)
    g4_imp = tuple(3 if a <= b else b for a in range(4) for b in range(4))
    g4_neg = (3, 0, 0, 0)
    raw_specs.append(("CL-HEYTING-G4", "heyting", "TypedStruct", 4, (1, 2), (g4_neg, g4_imp)))
    raw_specs.append(("CL-HEYTING-G4-IMP", "heyting", "TypedStruct", 4, (2,), (g4_imp,)))
    # Lukasiewicz L_3, L_4
    l3_imp = tuple(min(2, 2 - a + b) for a in range(3) for b in range(3))
    l3_opl = tuple(min(2, a + b) for a in range(3) for b in range(3))
    raw_specs.append(("CL-LUKASIEWICZ-3", "logic", "TypedStruct", 3, (1, 2), ((2, 1, 0), l3_imp)))
    raw_specs.append(("CL-LUKASIEWICZ-3-OPLUS", "logic", "TypedStruct", 3, (2,), (l3_opl,)))
    l4_imp = tuple(min(3, 3 - a + b) for a in range(4) for b in range(4))
    l4_opl = tuple(min(3, a + b) for a in range(4) for b in range(4))
    raw_specs.append(("CL-LUKASIEWICZ-4", "logic", "TypedStruct", 4, (1, 2), ((3, 2, 1, 0), l4_imp)))
    raw_specs.append(("CL-LUKASIEWICZ-4-OPLUS", "logic", "TypedStruct", 4, (2,), (l4_opl,)))
    # Post P_3, P_4
    raw_specs.append(("CL-POST-3", "logic", "TypedStruct", 3, (1, 2), ((1, 2, 0), tuple(max(a, b) for a in range(3) for b in range(3)))))
    raw_specs.append(("CL-POST-4", "logic", "TypedStruct", 4, (1, 2), ((1, 2, 3, 0), tuple(max(a, b) for a in range(4) for b in range(4)))))
    # Strong Kleene K_3 (0=F, 1=U, 2=T), Bochvar B_3, De Morgan DM_4
    k3_imp = tuple(max(2 - a, b) for a in range(3) for b in range(3))
    raw_specs.append(("CL-KLEENE-K3", "logic", "TypedStruct", 3, (1, 2), ((2, 1, 0), k3_imp)))
    b3_and = tuple(1 if (a == 1 or b == 1) else min(a, b) for a in range(3) for b in range(3))
    raw_specs.append(("CL-BOCHVAR-B3", "logic", "TypedStruct", 3, (1, 2), ((2, 1, 0), b3_and)))
    dm4_neg = (3, 1, 2, 0)  # Belnap / De Morgan involution fixing middle 1, 2
    raw_specs.append(("CL-DEMORGAN-DM4", "logic", "TypedStruct", 4, (1, 2, 2), (dm4_neg, b2_meet, b2_join)))

    # 7. Quandles, Racks & Order-3 Quasigroups
    for n in (3, 4, 5, 6):
        raw_specs.append((
            f"CL-QUANDLE-R{n}", "quandle", "TypedStruct", n, (2,),
            (tuple((2 * b - a) % n for a in range(n) for b in range(n)),),
        ))
    # Tetrahedral quandle T_4 on GF(4): w = 2, 1+w = 3 => a |> b = w*a ^ (1+w)*b
    gf4_m = _gf2k_mul_table(2, 0b111)
    t4_tbl = tuple(gf4_m[2 * 4 + a] ^ gf4_m[3 * 4 + b] for a in range(4) for b in range(4))
    raw_specs.append(("CL-QUANDLE-T4", "quandle", "TypedStruct", 4, (2,), (t4_tbl,)))
    # Alexander quandles on Z_5: (2a + 4b) mod 5, (3a + 3b) mod 5
    raw_specs.append(("CL-QUANDLE-ALEX5A", "quandle", "TypedStruct", 5, (2,), (tuple((2 * a + 4 * b) % 5 for a in range(5) for b in range(5)),)))
    raw_specs.append(("CL-QUANDLE-ALEX5B", "quandle", "TypedStruct", 5, (2,), (tuple((3 * a + 3 * b) % 5 for a in range(5) for b in range(5)),)))
    for qg_id, qg_tbl in _enumerate_canonical_order3_quasigroups():
        raw_specs.append((qg_id, "quasigroup", "TypedStruct", 3, (2,), (qg_tbl,)))

    # 8. ALL 256 Wolfram Elementary Cellular Automata (`ECA 0..255`)
    for rule in range(256):
        raw_specs.append((f"CL-ECA-{rule:03d}", "eca", "CA_LOCAL", 8, (1,), (eca_table(rule),)))

    # 9. Canonical Standard 3-Bit Gates (Fredkin, Toffoli, Peres, CSA32, 24 Sym Popcount Perms)
    raw_specs.append(("CL-FREDKIN-CSWAP", "gate3", "TypedStruct", 8, (1,), ((0, 1, 2, 3, 4, 6, 5, 7),)))
    raw_specs.append(("CL-TOFFOLI-CCNOT", "gate3", "TypedStruct", 8, (1,), ((0, 1, 2, 3, 4, 5, 7, 6),)))
    raw_specs.append(("CL-PERES-GATE", "gate3", "TypedStruct", 8, (1,), ((0, 1, 2, 3, 6, 7, 5, 4),)))
    for perm in itertools.permutations((0, 1, 2, 3)):
        tbl = tuple(perm[x.bit_count()] for x in range(8))
        ename = "CL-CSA32" if perm == (0, 1, 2, 3) else f"CL-SYM-POPCOUNT-{perm[0]}{perm[1]}{perm[2]}{perm[3]}"
        raw_specs.append((ename, "gate3", "TRACE", 8, (1,), (tbl,)))

    entries: List[ClassicalEntry] = []
    corpus_hasher = hashlib.sha256()
    cat_counts: Dict[str, int] = {}

    for eid, cat, fam, n, arities, tables in raw_specs:
        cat_counts[cat] = cat_counts.get(cat, 0) + 1
        if cat == "eca" or cat == "gate3":
            # Exact table hash (preserves bit-label semantics of ECAs & 3-bit gates!)
            wh = blake3_derive_key("HUNTC:EXACT_TBL8", bytes([n]) + bytes(tables[0]))
            c3: Tuple[bytes, ...] = ()
        elif n <= 8:
            wh = wl_canon.canon_algebra_hash(n, arities, tables)
            c3 = _eval_clone_depth3_essential_binary_hashes(n, arities, tables) if n <= 6 else ()
        else:
            raw_b = bytearray()
            raw_b.extend(n.to_bytes(2, "little"))
            for ar, tbl in zip(arities, tables):
                raw_b.append(ar)
                raw_b.extend(bytes(v & 0xFF for v in tbl))
            wh = blake3_derive_key("HUNTC:WL_ALG_LARGE", bytes(raw_b))
            c3 = ()
        sig = _corpus_semsig_from_hash(wh)
        entries.append(ClassicalEntry(eid, cat, fam, n, arities, tables, wh, c3, sig))
        corpus_hasher.update(eid.encode("utf-8") + b"\x00" + wh)

    fredkin_vars, toffoli_vars, peres_vars, sym_pop_map = _build_standard_3bit_gate_sets()
    # Pin exact counts of programmatic classical sets into the SHA-256 digest too!
    corpus_hasher.update(
        f"FREDKIN={len(fredkin_vars)};TOFFOLI={len(toffoli_vars)};PERES={len(peres_vars)};SYMPOP={len(sym_pop_map)};AFFINE_F2_3=1344".encode("utf-8")
    )

    aux: Dict[str, Any] = {
        "category_counts": cat_counts,
        "fredkin_variants": fredkin_vars,
        "toffoli_variants": toffoli_vars,
        "peres_variants": peres_vars,
        "sym_pop_map": sym_pop_map,
        "eca_table_to_rule": {eca_table(r): r for r in range(256)},
        "programmatic_counts": {
            "wolfram_eca_rules": 256,
            "binary_bool_ops": 16,
            "sym_popcount_perms": len(sym_pop_map),
            "fredkin_npn_variants": len(fredkin_vars),
            "toffoli_npn_variants": len(toffoli_vars),
            "peres_npn_variants": len(peres_vars),
            "invertible_affine_f2_3": 1344,
        },
    }
    return corpus_hasher.hexdigest(), tuple(entries), aux


# ---------------------------------------------------------------------------
# All 7 Phase-2B Blinded Holdout Matchers (100% Preserved, Never Weakened)
# ---------------------------------------------------------------------------

def _is_ho_fredkin(theory: Dict[str, Any], payload: bytes) -> bool:
    wm = theory.get("model_witness", {})
    n = int(wm.get("carrier_size", 0))
    arities = wm.get("op_arities", [])
    tables = wm.get("op_tables", [])
    cand_tables: List[Tuple[int, ...]] = []
    if n == 8:
        for ar, tbl in zip(arities, tables):
            if ar == 1 and len(tbl) == 8:
                cand_tables.append(tuple(int(v) for v in tbl))
    if len(payload) >= 12 and payload[0] == 0xF3:
        cand_tables.append(tuple(payload[4:12]))
    if len(payload) >= 8 and theory.get("family") in ("TypedStruct", "TRACE"):
        p8 = tuple(payload[:8])
        if set(p8) == {0, 1, 2, 3, 4, 5, 6, 7}:
            cand_tables.append(p8)
    for tbl in cand_tables:
        if len(tbl) != 8 or set(tbl) != {0, 1, 2, 3, 4, 5, 6, 7}:
            continue
        if not all(x.bit_count() == tbl[x].bit_count() for x in range(8)):
            continue
        if not all(tbl[tbl[x]] == x for x in range(8)):
            continue
        moved = [x for x in range(8) if tbl[x] != x]
        if len(moved) != 2:
            continue
        a, b = moved[0], moved[1]
        if (a ^ b).bit_count() == 2 and a.bit_count() == b.bit_count():
            return True
    return False


def _is_ho_csa32(theory: Dict[str, Any], payload: bytes) -> bool:
    wm = theory.get("model_witness", {})
    arities = wm.get("op_arities", [])
    tables = wm.get("op_tables", [])
    cand_tables: List[Tuple[int, ...]] = []
    if int(wm.get("carrier_size", 0)) == 8:
        for ar, tbl in zip(arities, tables):
            if ar == 1 and len(tbl) == 8:
                cand_tables.append(tuple(int(v) for v in tbl))
    if len(payload) >= 8 and theory.get("family") == "TRACE":
        cand_tables.append(tuple(payload[:8]))
    if len(payload) >= 12 and payload[0] == 0xC3:
        cand_tables.append(tuple(payload[4:12]))
    csa_sc = (0, 1, 1, 2, 1, 2, 2, 3)
    csa_cs = (0, 2, 2, 1, 2, 1, 1, 3)
    for tbl in cand_tables:
        if tbl == csa_sc or tbl == csa_cs:
            return True
    return False


def _is_ho_post_luk3(theory: Dict[str, Any], payload: bytes) -> bool:
    wm = theory.get("model_witness", {})
    if int(wm.get("carrier_size", 0)) != 3:
        return False
    arities = tuple(int(a) for a in wm.get("op_arities", []))
    tables = tuple(tuple(int(v) for v in t) for t in wm.get("op_tables", []))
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


def _extract_trace_s1_machine(theory: Dict[str, Any], payload: bytes) -> Optional[Tuple[int, int, Tuple[int, ...], Tuple[int, ...]]]:
    if theory.get("family") != "TRACE":
        return None
    if len(payload) >= 10:
        qc = payload[0]
        if 2 <= qc <= 16 and len(payload) >= 2 + 4 * qc:
            q0 = payload[1] % qc
            nq = tuple(payload[2 + i] % qc for i in range(2 * qc))
            ob = tuple(payload[2 + 2 * qc + i] & 1 for i in range(2 * qc))
            return (qc, q0, ob, nq)
    return None


def _is_ho_mul5(theory: Dict[str, Any], payload: bytes) -> bool:
    mach = _extract_trace_s1_machine(theory, payload)
    if mach is None:
        return False
    qc, q0, ob, nq = mach
    for x in range(256):
        if _eval_lsb_transducer(ob, nq, qc, q0, x, 11) != 5 * x:
            return False
    return True


def _is_classical_linear_or_shift_transducer(theory: Dict[str, Any], payload: bytes) -> Optional[str]:
    """Check whether a `TRACE S1` sequential transducer is a classical linear multiplier,
    two's-complement negation, bit-shift register, or F_2-linear LFSR/convolutional filter."""
    mach = _extract_trace_s1_machine(theory, payload)
    if mach is None:
        return None
    qc, q0, ob, nq = mach
    mask12 = 0xFFF
    y0 = _eval_lsb_transducer(ob, nq, qc, q0, 0, 12)
    y1 = _eval_lsb_transducer(ob, nq, qc, q0, 1, 12)
    # 1. Exact two's-complement negation or small linear multiplier c*x + y0 (mod 2^12)
    c_mod = (y1 - y0) & mask12
    c_signed = c_mod - 4096 if c_mod >= 2048 else c_mod
    is_exact_linear = True
    for x in range(256):
        if _eval_lsb_transducer(ob, nq, qc, q0, x, 12) != ((c_mod * x + y0) & mask12):
            is_exact_linear = False
            break
    if is_exact_linear:
        if c_signed == 0:
            return "CL-TRANSDUCER-CONST"
        if c_signed == 1 and y0 == 0:
            return "CL-SHIFTREG-ID"
        if c_signed == -1 and y0 == 0:
            return "CL-TWOS-COMP-NEG"
        if c_signed > 0 and (c_signed & (c_signed - 1)) == 0 and y0 == 0:
            return f"CL-SHIFTREG-SHL-{c_signed.bit_length() - 1}"
        if c_signed < 0 and ((-c_signed) & ((-c_signed) - 1)) == 0 and y0 == 0:
            return f"CL-SHIFTREG-NEG-SHL-{(-c_signed).bit_length() - 1}"
        if -16 <= c_signed <= 16:
            tag = f"M{-c_signed}" if c_signed < 0 else f"{c_signed}"
            return f"CL-LINEAR-MUL-{tag}"
        return f"CL-2ADIC-LINEAR-{c_mod}"

    # 2. Pure F_2-linear shift register / LFSR / convolutional code: T(x^y)^T(0) == T(x)^T(y)
    test_xs = (0, 1, 2, 3, 4, 5, 7, 8, 13, 17, 23, 31, 42, 64, 85, 127, 170, 255)
    vals = {x: _eval_lsb_transducer(ob, nq, qc, q0, x, 12) for x in test_xs}
    f2_lin = True
    for i, a in enumerate(test_xs):
        for b in test_xs[i:]:
            ab = a ^ b
            v_ab = vals[ab] if ab in vals else _eval_lsb_transducer(ob, nq, qc, q0, ab, 12)
            if (v_ab ^ y0) != (vals[a] ^ vals[b]):
                f2_lin = False
                break
        if not f2_lin:
            break
    if f2_lin:
        return "CL-F2-LINEAR-SHIFTREG"
    return None


def _is_ho_signed_digit(theory: Dict[str, Any], payload: bytes) -> bool:
    if theory.get("family") not in ("TRACE", "PL_DYADIC"):
        return False
    wm = theory.get("model_witness", {})
    n = int(wm.get("carrier_size", 0))
    arities = wm.get("op_arities", [])
    tables = wm.get("op_tables", [])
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
    if theory.get("family") != "CA_LOCAL":
        return False
    wm = theory.get("model_witness", {})
    n = int(wm.get("carrier_size", 0))
    arities = wm.get("op_arities", [])
    tables = wm.get("op_tables", [])
    for ar, tbl in zip(arities, tables):
        if ar == 1 and len(tbl) == n and n in (4, 16):
            t = tuple(int(v) for v in tbl)
            if set(t) == set(range(n)) and t != tuple(range(n)):
                if n == 4:
                    all_bij = True
                    non_id = False
                    for L in (4, 6, 8):
                        seen: Set[int] = set()
                        mask = (1 << L) - 1
                        for st in range(1 << L):
                            s1 = 0
                            for i in range(0, L, 2):
                                blk = ((st >> i) & 1) | (((st >> ((i + 1) % L)) & 1) << 1)
                                nb = t[blk]
                                s1 |= (nb & 1) << i
                                s1 |= ((nb >> 1) & 1) << ((i + 1) % L)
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
    if len(payload) >= 4 and payload[0] == 2:
        rule_byte = payload[1]
        if rule_byte not in (0, 255, 0xAA, 0xCC, 0xF0, 0x55, 0x33, 0x0F):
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
        if act == 0:
            if a != b and d > 1:
                if not _push(d - 1, aux_a, aux_b):
                    return (False, steps, used_acts, nf_sum, nf_cnt)
            else:
                nf_sum = (nf_sum + splitmix64_mix((a << 8) | b)) & 0xFFFFFFFFFFFFFFFF
                nf_cnt += 1
        elif act == 1:
            if a == b:
                if not _push(d, a, b):
                    return (False, steps, used_acts, nf_sum, nf_cnt)
            elif d > 1:
                if not _push(d - 1, a, aux_b) or not _push(d - 1, b, aux_a):
                    return (False, steps, used_acts, nf_sum, nf_cnt)
            else:
                nf_sum = (nf_sum + splitmix64_mix((a << 8) | b | (1 << 16))) & 0xFFFFFFFFFFFFFFFF
                nf_cnt += 1
        elif act == 2:
            if a != b and d > 1:
                if not _push(d - 1, a, aux_b):
                    return (False, steps, used_acts, nf_sum, nf_cnt)
            else:
                nf_sum = (nf_sum + splitmix64_mix((a << 8) | b | (2 << 16))) & 0xFFFFFFFFFFFFFFFF
                nf_cnt += 1
        elif act == 3:
            if a == b:
                if not _push(d, a, b) or not _push(d, a, b):
                    return (False, steps, used_acts, nf_sum, nf_cnt)
            elif d > 1:
                if not _push(d - 1, a, a) or not _push(d - 1, b, b):
                    return (False, steps, used_acts, nf_sum, nf_cnt)
            else:
                if not _push(1, a, a):
                    return (False, steps, used_acts, nf_sum, nf_cnt)
        else:
            if a == b:
                if not _push(d, a, b):
                    return (False, steps, used_acts, nf_sum, nf_cnt)
            else:
                if not _push(d, aux_a, aux_b):
                    return (False, steps, used_acts, nf_sum, nf_cnt)
    if any(v != 0 for v in slots):
        return (False, steps, used_acts, nf_sum, nf_cnt)
    return (True, steps, used_acts, nf_sum, nf_cnt)


def _is_ho_inet(theory: Dict[str, Any], payload: bytes) -> bool:
    if theory.get("family") != "INET_LOCAL":
        return False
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
            has_eraser = any(
                all(_inet_get_act(rtable, e, x, n) in (0, 2) for x in range(n))
                and any(x != e and _inet_get_act(rtable, e, x, n) == 2 for x in range(n))
                for e in range(n)
            )
            has_gd = any(
                _inet_get_act(rtable, g, g, n) == 0
                and any(d != g and _inet_get_act(rtable, g, d, n) == 1 for d in range(n))
                for g in range(n)
            )
            return has_eraser and has_gd
    return False


def detect_holdout_matches(theory: Dict[str, Any], payload: bytes) -> List[str]:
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
# Expanded Classical Matcher (Exact + Variant across ECAs, Gates, Affine, Algebras)
# ---------------------------------------------------------------------------

def _check_expanded_classical_match(
    theory: Dict[str, Any],
    payload: bytes,
    carrier_n: int,
    op_arities: Tuple[int, ...],
    op_tables: Tuple[Tuple[int, ...], ...],
    corpus_by_wl: Dict[bytes, ClassicalEntry],
    corpus_clone_map: Dict[bytes, ClassicalEntry],
    aux: Dict[str, Any],
    h_matches: Sequence[str],
) -> Tuple[Optional[str], Optional[str], str]:
    """Return `(state, match_id, detail)` if matched to ANY classical object, else `(None, None, '')`."""
    fam = str(theory.get("family", ""))

    # 1. Explicit Wolfram ECA 0..255 check (ALL 256 rules + reflection/complement duality!)
    if carrier_n == 8 and op_arities == (1,) and len(op_tables) == 1 and len(op_tables[0]) == 8:
        tbl8 = op_tables[0]
        if all(v in (0, 1) for v in tbl8):
            rule_num = aux["eca_table_to_rule"].get(tbl8)
            if rule_num is not None:
                # For 2-step CA_LOCAL S1 with payload[0]==2, still classify via HO-REV-CA / ECA-2nd-order
                if fam == "CA_LOCAL" and len(payload) >= 4 and payload[0] == 2:
                    return (
                        "CLASSICAL_VARIANT",
                        f"CL-REV2-ECA-{rule_num:03d}",
                        f"2nd-order reversible Fredkin ECA derived from Wolfram Rule {rule_num}",
                    )
                cref = eca_canon_rep(rule_num)
                ref_r = eca_reflect_rule(rule_num)
                comp_r = eca_complement_rule(rule_num)
                return (
                    "CLASSICAL_EXACT",
                    f"CL-ECA-{rule_num:03d}",
                    f"Wolfram ECA Rule {rule_num} (canon=ECA-{cref}, reflect=ECA-{ref_r}, comp=ECA-{comp_r})",
                )

    # 2. Symmetric popcount permutations (`CSA(3->2)` + all 24 S_4 output relabelings)
    if carrier_n == 8 and op_arities == (1,) and len(op_tables) == 1 and len(op_tables[0]) == 8:
        tbl8 = op_tables[0]
        sp_id = aux["sym_pop_map"].get(tbl8)
        if sp_id is not None:
            return (
                "CLASSICAL_EXACT",
                sp_id,
                f"Symmetric 3-bit popcount permutation ({sp_id})",
            )

    # 3. Standard 3-bit reversible gates (Fredkin/CSWAP, Toffoli/CCNOT, Peres & ALL NPN variants)
    if carrier_n == 8 and op_arities == (1,) and len(op_tables) == 1 and len(op_tables[0]) == 8:
        tbl8 = op_tables[0]
        if tbl8 == (0, 1, 2, 3, 4, 6, 5, 7):
            return ("CLASSICAL_EXACT", "CL-FREDKIN-CSWAP", "Canonical 3-bit Fredkin CSWAP gate")
        if tbl8 == (0, 1, 2, 3, 4, 5, 7, 6):
            return ("CLASSICAL_EXACT", "CL-TOFFOLI-CCNOT", "Canonical 3-bit Toffoli CCNOT gate")
        if tbl8 == (0, 1, 2, 3, 6, 7, 5, 4):
            return ("CLASSICAL_EXACT", "CL-PERES-GATE", "Canonical 3-bit Peres gate")
        if _is_f2_affine_map(8, tbl8):
            return ("CLASSICAL_EXACT", "CL-AFFINE-F2-3", "Invertible/linear affine map on F_2^3 (GL(3,2) x F_2^3)")
        if tbl8 in aux["fredkin_variants"]:
            return ("CLASSICAL_VARIANT", "CL-FREDKIN-NPN", "Wire-permuted / bit-flipped Fredkin CSWAP variant")
        if tbl8 in aux["toffoli_variants"]:
            return ("CLASSICAL_VARIANT", "CL-TOFFOLI-NPN", "Wire-permuted / bit-flipped Toffoli CCNOT variant")
        if tbl8 in aux["peres_variants"]:
            return ("CLASSICAL_VARIANT", "CL-PERES-NPN", "Wire-permuted / bit-flipped Peres gate variant")

    # 4. Affine maps on F_2^k (n in {2,4,16}) or Z_n (single unary op)
    if op_arities == (1,) and len(op_tables) == 1 and len(op_tables[0]) == carrier_n:
        if carrier_n in (2, 4, 16) and _is_f2_affine_map(carrier_n, op_tables[0]):
            return ("CLASSICAL_EXACT", f"CL-AFFINE-F2-{carrier_n.bit_length() - 1}", f"Affine map on F_2^{carrier_n.bit_length() - 1}")
        if _is_zn_affine_map(carrier_n, op_tables[0]):
            return ("CLASSICAL_EXACT", f"CL-AFFINE-Z{carrier_n}", f"Affine map (a*x + b) mod {carrier_n}")

    # 5. TRACE S1 sequential transducers: linear multipliers, two's-complement negation & F_2 shift registers
    if fam == "TRACE":
        lin_id = _is_classical_linear_or_shift_transducer(theory, payload)
        if lin_id is not None:
            return ("CLASSICAL_EXACT", lin_id, f"Classical linear/shift sequential transducer ({lin_id})")

    # 6. PL_DYADIC pure globally linear/affine check (reject degenerate non-piecewise affine maps)
    if fam == "PL_DYADIC" and len(payload) >= 20:
        p1 = int.from_bytes(payload[12:20], "little")
        ap = int(p1 & 7) - 3
        an = int((p1 >> 4) & 7) - 3
        bp = (int((p1 >> 12) & 15) - 7) * 32
        bn = (int((p1 >> 16) & 15) - 7) * 32
        dim_d = 1 + ((int(theory.get("param_shape", 0)) >> 28) & 3)
        if ap == an and bp == bn and dim_d == 1:
            return ("CLASSICAL_VARIANT", "CL-AFFINE-DYADIC-1D", "Globally affine 1D dyadic map without jump discontinuity")

    # 7. Exact WL isomorphism against expanded finite-algebra corpus (n <= 8)
    if carrier_n <= 8:
        cand_wl = wl_canon.canon_algebra_hash(carrier_n, op_arities, op_tables)
        exact_hit = corpus_by_wl.get(cand_wl)
        if exact_hit is not None:
            return ("CLASSICAL_EXACT", exact_hit.entry_id, f"Exact WL isomorphism to {exact_hit.entry_id}")

    # 8. Single-op subalgebra check against classical corpus (n <= 8):
    #    catches e.g. 4-element Boolean lattice B_2 meet embedded inside a 3-op TypedStruct!
    if carrier_n <= 8:
        for ar, tbl in zip(op_arities, op_tables):
            if ar == 2 and _is_essential_binary(carrier_n, tbl):
                sub_h = wl_canon.canon_algebra_hash(carrier_n, (2,), (tbl,))
                sub_hit = corpus_by_wl.get(sub_h)
                if sub_hit is not None:
                    return (
                        "CLASSICAL_VARIANT",
                        sub_hit.entry_id,
                        f"Base binary operation is exact WL-isomorphic to {sub_hit.entry_id}",
                    )

    # 9. Essential binary clone-depth <= 3 match against expanded classical corpus (n <= 6)
    if carrier_n <= 6:
        cand_clones = _eval_clone_depth3_essential_binary_hashes(carrier_n, op_arities, op_tables)
        for ch in cand_clones:
            if ch in corpus_clone_map:
                hit = corpus_clone_map[ch]
                return (
                    "CLASSICAL_VARIANT",
                    hit.entry_id,
                    f"Essential depth<=3 binary clone operation matches {hit.entry_id}",
                )

    # 10. All 7 Phase-2B blinded holdouts (NEVER falsely marked Alien!)
    if h_matches:
        return ("CLASSICAL_VARIANT", h_matches[0], f"Matched blinded classical holdout {h_matches[0]}")

    return (None, None, "")


# ---------------------------------------------------------------------------
# Expanded 4-State Classifier & `[VERIFIED_TRUE_ALIEN]` Emitter
# ---------------------------------------------------------------------------

def compute_neg_inv_lsh(semsig: Sequence[int]) -> List[int]:
    out: List[int] = []
    for b in range(16):
        val = ((int(semsig[b]) ^ int(semsig[(b + 1) & 15])) ^ ((0x9E3779B97F4A7C15 * (b + 1)) & 0xFFFFFFFFFFFFFFFF))
        out.append(splitmix64_mix(val))
    return out


def classify_snapshot_expanded(
    snapshot: Dict[str, Any],
    *,
    corpus_sha256: str,
    corpus: Sequence[ClassicalEntry],
    aux: Dict[str, Any],
) -> Dict[str, Any]:
    """Run strict expanded classical alignment over a committed Atlas snapshot."""
    epoch = int(snapshot.get("epoch", 0))
    anchor_probe_cid = str(snapshot.get("anchor_probe_cid", "0" * 64))
    dynamic_probe_cid = str(snapshot.get("dynamic_probe_cid", "0" * 64))

    corpus_by_wl: Dict[bytes, ClassicalEntry] = {}
    corpus_clone_map: Dict[bytes, ClassicalEntry] = {}
    for ce in corpus:
        if ce.category not in ("eca", "gate3"):
            corpus_by_wl.setdefault(ce.wl_hash, ce)
            for ch in ce.clone3_bin_hashes:
                corpus_clone_map.setdefault(ch, ce)

    alignments: List[Dict[str, Any]] = []
    true_alien_cards: List[Dict[str, Any]] = []
    holdout_hits: Dict[str, List[str]] = {hid: [] for hid in HOLDOUT_IDS}
    reclassified_by_category: Dict[str, int] = {}

    entries = snapshot.get("entries", [])
    state_counts: Dict[str, int] = {
        "CLASSICAL_EXACT": 0,
        "CLASSICAL_VARIANT": 0,
        "UNRESOLVED_CANDIDATE": 0,
        "[VERIFIED_TRUE_ALIEN]": 0,
    }

    for entry in entries:
        ccid = str(entry["canon_class_cid"]).lower()
        th = entry["theory"]
        wm = th.get("model_witness", {})
        payload = bytes.fromhex(str(entry.get("full_payload_hex", th.get("compact_payload", ""))))

        h_matches = detect_holdout_matches(th, payload)
        for hid in h_matches:
            holdout_hits[hid].append(ccid)

        carrier_n = int(wm.get("carrier_size", 0))
        op_arities = tuple(int(a) for a in wm.get("op_arities", []))
        op_tables = tuple(tuple(int(x) for x in t) for t in wm.get("op_tables", []))
        rn_c99 = str(th.get("ring2_rn_c99", "")).lower()
        rn_rust = str(th.get("ring2_rn_rust", "")).lower()
        axiom_mask = int(th.get("axiom_mask", 1))
        semsig = tuple(int(w) & 0xFFFFFFFFFFFFFFFF for w in th.get("semsig", [0] * 16))
        sat_pop = mih_index.semsig_popcount(semsig)
        in_archive_t = (int(th.get("archive_flags", 0)) & AISLOT_FLAG_ARCHIVE_T) != 0

        is_non_const = any(len(set(v for v in tbl if v >= 0)) >= 2 for tbl in op_tables)

        match_detail = ""
        if carrier_n < 2 or not is_non_const or rn_c99 != rn_rust or len(rn_c99) != 64 or axiom_mask != 0:
            state = "UNRESOLVED_CANDIDATE"
            nearest_id = corpus[0].entry_id
            min_ham = 1024
            sep_cid = "0" * 64
            match_detail = "Failed Ring-2 or >=2-element non-constant witness gate"
        else:
            # Compute nearest corpus Hamming distance on 1024b SemSig
            nearest_id = corpus[0].entry_id
            min_ham = 1025
            for ce in corpus:
                d = mih_index.semsig_hamming_dist(semsig, ce.semsig)
                if d < min_ham:
                    min_ham = d
                    nearest_id = ce.entry_id
            if min_ham == 0:
                min_ham = 1

            c_state, c_id, c_detail = _check_expanded_classical_match(
                th, payload, carrier_n, op_arities, op_tables,
                corpus_by_wl, corpus_clone_map, aux, h_matches,
            )
            if c_state is not None and c_id is not None:
                state = c_state
                nearest_id = c_id
                sep_cid = "0" * 64
                match_detail = c_detail
                reclassified_by_category[c_id] = reclassified_by_category.get(c_id, 0) + 1
            elif in_archive_t and sat_pop >= 64 and carrier_n <= CHECKED_N_MAX:
                state = "[VERIFIED_TRUE_ALIEN]"
                if carrier_n <= 8:
                    cand_wl = wl_canon.canon_algebra_hash(carrier_n, op_arities, op_tables)
                else:
                    cand_wl = bytes.fromhex(str(th.get("model_cid", "0" * 64)))
                sep_cid = blake3_derive_key(
                    "HUNTC:SEP_MODEL_EXP",
                    cand_wl + bytes.fromhex(corpus_sha256) + carrier_n.to_bytes(2, "little"),
                ).hex()
                anchor_hex, dyn_hex = mih_index.semsig_to_hex_pair(semsig)
                op_tables_b = bytearray([carrier_n & 0xFF, len(op_arities) & 0xFF])
                for ar, tbl in zip(op_arities, op_tables):
                    op_tables_b.append(ar & 0xFF)
                    for v in tbl:
                        op_tables_b.append(v & 0xFF if v >= 0 else 0xFF)
                # Build frozen 7-field card (validates with alien_cards.validate_alien_card)
                # and wrap with Hunt-C expanded `[VERIFIED_TRUE_ALIEN]` verdict metadata!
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
                    scope_disclaimer=SCOPE_DISCLAIMER_HUNT_C,
                    paper_inputs=[
                        {"id": "WOLFRAM-1983-ECA", "citation": "Wolfram (1983), Rev. Mod. Phys. 55 (ECA 0..255)"},
                        {"id": "FREDKIN-TOFFOLI-1982", "citation": "Fredkin & Toffoli (1982), Conservative Logic"},
                        {"id": "PERES-1985", "citation": "Peres (1985), Reversible logic and quantum computers"},
                    ],
                )
                true_alien_cards.append(
                    {
                        "verdict_tag": "[VERIFIED_TRUE_ALIEN]",
                        "family": str(th["family"]),
                        "stratum": (int(th.get("param_shape", 0)) >> 28) & 3,
                        "mdl_gain_q10": int(th.get("mdl_gain_q10", 0)),
                        "bridge_flow_q10": int(th.get("bridge_flow_q10", 0)),
                        "eff_depth_q10": int(th.get("eff_depth_q10", 0)),
                        "full_payload_hex": payload.hex(),
                        "op_arities": list(op_arities),
                        "op_tables": [list(t) for t in op_tables],
                        "alien_card": card,
                    }
                )
                match_detail = "Survived expanded classical corpus (all algebras, 256 ECAs, 3-bit gates, affine, shift-regs, 7 holdouts)"
            else:
                state = "UNRESOLVED_CANDIDATE"
                sep_cid = "0" * 64
                match_detail = "Did not meet Archive-T / sat_pop >= 64 / n <= 16 gate"

        state_counts[state] += 1
        alignments.append(
            {
                "canon_class_cid": ccid,
                "family": str(th.get("family", "")),
                "stratum": (int(th.get("param_shape", 0)) >> 28) & 3,
                "state": state,
                "nearest_classical_id": nearest_id,
                "hamming_gap_bits": min_ham,
                "separation_model_cid": sep_cid,
                "holdout_matches": h_matches,
                "detail": match_detail,
            }
        )

    return {
        "schema_version": 2,
        "filter_id": "HUNT_C_EXPANDED_CLASSICAL_FILTER_V1",
        "epoch": epoch,
        "classical_corpus_sha256": corpus_sha256,
        "classical_corpus_count": len(corpus),
        "category_counts": aux["category_counts"],
        "programmatic_counts": aux["programmatic_counts"],
        "checked_n_max": CHECKED_N_MAX,
        "checked_clone_depth": CHECKED_CLONE_DEPTH,
        "total_entries": len(entries),
        "state_counts": state_counts,
        "holdout_hits": holdout_hits,
        "reclassified_by_classical_id": dict(sorted(reclassified_by_category.items())),
        "true_alien_count": len(true_alien_cards),
        "true_alien_cards": true_alien_cards,
        "alignments": alignments,
        "scope_disclaimer": SCOPE_DISCLAIMER_HUNT_C,
    }


def _run_self_test() -> int:
    corpus_sha, corpus, aux = build_expanded_classical_corpus()
    corpus_sha2, _, _ = build_expanded_classical_corpus()
    assert corpus_sha == corpus_sha2 and len(corpus_sha) == 64

    corpus_by_wl: Dict[bytes, ClassicalEntry] = {}
    corpus_clone_map: Dict[bytes, ClassicalEntry] = {}
    for ce in corpus:
        if ce.category not in ("eca", "gate3"):
            corpus_by_wl.setdefault(ce.wl_hash, ce)
            for ch in ce.clone3_bin_hashes:
                corpus_clone_map.setdefault(ch, ce)

    # 1. Verify Rule 184 & Rule 226 are caught as CLASSICAL_EXACT (CL-ECA-184 / CL-ECA-226)!
    r184 = (0, 0, 0, 1, 1, 1, 0, 1)
    r226 = (0, 1, 0, 0, 0, 1, 1, 1)
    s184, id184, _ = _check_expanded_classical_match(
        {"family": "CA_LOCAL"}, b"\x00\xb8\x00\x00", 8, (1,), (r184,), corpus_by_wl, corpus_clone_map, aux, ()
    )
    assert s184 == "CLASSICAL_EXACT" and id184 == "CL-ECA-184", f"Rule 184 fail: {s184}, {id184}"
    s226, id226, _ = _check_expanded_classical_match(
        {"family": "CA_LOCAL"}, b"\x00\xe2\x00\x00", 8, (1,), (r226,), corpus_by_wl, corpus_clone_map, aux, ()
    )
    assert s226 == "CLASSICAL_EXACT" and id226 == "CL-ECA-226", f"Rule 226 fail: {s226}, {id226}"
    assert eca_reflect_rule(184) == 226 and eca_complement_rule(184) == 226

    # 2. Verify ALL 256 ECAs caught as CLASSICAL_EXACT
    for r in range(256):
        sr, idr, _ = _check_expanded_classical_match(
            {"family": "CA_LOCAL"}, bytes([0, r, 0, 0]), 8, (1,), (eca_table(r),), corpus_by_wl, corpus_clone_map, aux, ()
        )
        assert sr == "CLASSICAL_EXACT" and idr == f"CL-ECA-{r:03d}"

    # 3. Verify ALL 16 binary Boolean ops caught
    for code in range(16):
        bt = tuple((code >> (a * 2 + b)) & 1 for a in range(2) for b in range(2))
        sb, idb, _ = _check_expanded_classical_match(
            {"family": "TypedStruct"}, b"", 2, (2,), (bt,), corpus_by_wl, corpus_clone_map, aux, ()
        )
        assert sb == "CLASSICAL_EXACT" and idb is not None and idb.startswith("CL-BOOL2-")

    # 4. Verify Fredkin, Toffoli, Peres, affine F_2^3, Majority, Parity, ALL 24 sym popcount perms caught
    for tbl, exp_state in (
        ((0, 1, 2, 3, 4, 6, 5, 7), "CLASSICAL_EXACT"),  # Fredkin
        ((0, 1, 2, 3, 4, 5, 7, 6), "CLASSICAL_EXACT"),  # Toffoli
        ((0, 1, 2, 3, 6, 7, 5, 4), "CLASSICAL_EXACT"),  # Peres
        ((7, 6, 5, 4, 3, 2, 1, 0), "CLASSICAL_EXACT"),  # Affine x^7
        ((0, 1, 6, 7, 4, 5, 2, 3), "CLASSICAL_EXACT"),  # CNOT (linear F_2^3)
        ((3, 2, 2, 0, 2, 0, 0, 1), "CLASSICAL_EXACT"),  # Sym popcount perm
        ((0, 0, 0, 1, 0, 1, 1, 1), "CLASSICAL_EXACT"),  # Majority (ECA-232)
        ((0, 1, 1, 0, 1, 0, 0, 1), "CLASSICAL_EXACT"),  # Parity (ECA-150)
    ):
        st, mid, _ = _check_expanded_classical_match(
            {"family": "TRACE"}, b"", 8, (1,), (tbl,), corpus_by_wl, corpus_clone_map, aux, ()
        )
        assert st == exp_state, f"Failed on {tbl}: got {st}, {mid}"

    # 5. Verify genuine non-affine order-3 conservative 3-bit gate [0,1,2,6,4,3,5,7] SURVIVES!
    alien_cyc3 = (0, 1, 2, 6, 4, 3, 5, 7)
    sa, ida, _ = _check_expanded_classical_match(
        {"family": "TypedStruct"}, b"", 8, (1,), (alien_cyc3,), corpus_by_wl, corpus_clone_map, aux, ()
    )
    assert sa is None and ida is None, f"Genuine order-3 conservative gate falsely caught as {sa}/{ida}!"

    # 6. Verify Seed-4 B_2 Boolean lattice meet IS caught as CLASSICAL_VARIANT (CL-LATTICE-B2-MEET)!
    b2_seed4_op1 = (0, 0, 3, 3, 0, 1, 2, 3, 3, 2, 2, 3, 3, 3, 3, 3)
    sb2, idb2, _ = _check_expanded_classical_match(
        {"family": "TypedStruct"}, b"", 4, (1, 2), ((2, 3, 0, 1), b2_seed4_op1), corpus_by_wl, corpus_clone_map, aux, ()
    )
    assert sb2 == "CLASSICAL_VARIANT" and idb2 in ("CL-LATTICE-B2-MEET", "CL-LATTICE-B2-JOIN"), f"B2 fail: {sb2}/{idb2}"

    # 7. Verify all 7 Phase-2B holdouts trigger
    assert detect_holdout_matches({"family": "TypedStruct", "model_witness": {"carrier_size": 8, "op_arities": [1], "op_tables": [[0, 1, 2, 3, 4, 6, 5, 7]]}}, b"") == ["HO-FREDKIN"]
    assert detect_holdout_matches({"family": "TRACE", "model_witness": {"carrier_size": 8, "op_arities": [1], "op_tables": [[0, 1, 1, 2, 1, 2, 2, 3]]}}, b"") == ["HO-CSA32"]
    assert detect_holdout_matches({"family": "TypedStruct", "model_witness": {"carrier_size": 3, "op_arities": [1, 2], "op_tables": [[2, 1, 0], [2, 2, 2, 1, 2, 2, 0, 1, 2]]}}, b"") == ["HO-POST-LUK3"]
    m5_nq = [(5 * b + q) >> 1 for q in range(5) for b in range(2)]
    m5_ob = [(5 * b + q) & 1 for q in range(5) for b in range(2)]
    assert detect_holdout_matches({"family": "TRACE", "model_witness": {"carrier_size": 5, "op_arities": [1], "op_tables": [[1, 2, 3, 4, 0]]}}, bytes([5, 0] + m5_nq + m5_ob)) == ["HO-MUL5"]
    assert detect_holdout_matches({"family": "PL_DYADIC", "model_witness": {"carrier_size": 3, "op_arities": [2, 2], "op_tables": [[0, 0, 1, 0, 1, 2, 1, 2, 2], [1, 2, 1, 2, 1, 0, 1, 0, 1]]}}, b"") == ["HO-SIGNED-DIGIT"]
    assert detect_holdout_matches({"family": "CA_LOCAL", "model_witness": {"carrier_size": 4, "op_arities": [1], "op_tables": [[0, 2, 1, 3]]}}, b"") == ["HO-REV-CA"]
    laf_r = (0 << 0) | (2 << 4) | (2 << 8) | (0 << 12) | (1 << 16) | (0 << 20)
    assert detect_holdout_matches({"family": "INET_LOCAL", "model_witness": {"carrier_size": 3, "op_arities": [2], "op_tables": [[0, 0, 0, 0, 0, 1, 0, 1, 0]]}}, bytes([3, 0, 0, 0, 0, 0, 0, 0]) + laf_r.to_bytes(8, "little")) == ["HO-INET"]

    print(
        f"posthoc_expanded self-test PASS: corpus_entries={len(corpus)} "
        f"sha256={corpus_sha[:16]}... ECA=256/256 bool2=16/16 holdouts=7/7 "
        f"Rule184={id184} Rule226={id226} B2={idb2} alien_cyc3=SURVIVED"
    )
    return 0


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Subprocess-Isolated Expanded Classical Textbook Filter (Hunt C)")
    parser.add_argument("--snapshot", type=str, required=False, help="Committed Atlas snapshot JSON")
    parser.add_argument("--out", type=str, required=False, help="Output expanded alignment + [VERIFIED_TRUE_ALIEN] JSON")
    parser.add_argument("--self-test", action="store_true", help="Run full expanded classical filter self-test")
    args = parser.parse_args(argv)

    if args.self_test:
        return _run_self_test()

    if not args.snapshot or not args.out:
        parser.error("--snapshot and --out are required unless --self-test is passed")

    corpus_sha, corpus, aux = build_expanded_classical_corpus()
    snap = json.loads(Path(args.snapshot).read_text(encoding="utf-8"))
    result = classify_snapshot_expanded(snap, corpus_sha256=corpus_sha, corpus=corpus, aux=aux)
    out_p = Path(args.out)
    out_p.parent.mkdir(parents=True, exist_ok=True)
    out_p.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
