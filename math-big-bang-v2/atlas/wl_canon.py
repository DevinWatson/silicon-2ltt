"""Pure-integer Weisfeiler-Lehman + Canonical Individualization (n <= 64) & CanonIndexKey.

Implements `spec/ATLAS-v3.md` §5.1 and §5.3:
  * 1-WL color refinement coupled with deterministic individualization-refinement
    backtracking (bounded by `WL_MAX_NODES = 65536`) for graphs and finite algebras (`n <= 64`).
  * Exact permutation-invariant canonical serialization & BLAKE3-256 digests.
  * Mandatory WL-hard separation suite: Shrikhande vs. `4x4` Rook (`n = 16`, srg(16,6,2,2))
    and `C_6` vs. `2*K_3` (`n = 6`), plus 64-permutation invariance per graph.
  * De Bruijn alpha-normalized, AC-flattened (multiset-preserving) `CanonIndexKey`.

Strictly ZERO floats; pure-integer Cert-Plane compliant.
"""

from __future__ import annotations

import sys
from pathlib import Path
from typing import Any, Dict, List, NamedTuple, Optional, Sequence, Tuple

_REPO_ROOT = Path(__file__).resolve().parent.parent
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from gpu_runtime import SplitMix64, blake3_derive_key  # noqa: E402

WL_MAX_N: int = 64
WL_MAX_NODES: int = 65536

CTX_WL_GRAPH: str = "ATLAS3:WL_GRAPH"
CTX_WL_ALG: str = "ATLAS3:WL_ALG"
CTX_INDEX_KEY: str = "ATLAS3:INDEX_KEY"


class CanonGraphResult(NamedTuple):
    n: int
    directed: bool
    canon_bytes: bytes
    canon_hash: bytes
    order: Tuple[int, ...]  # order[new_idx] = old_vertex
    nodes_visited: int
    budget_hit: bool


class CanonAlgebraResult(NamedTuple):
    n: int
    op_arities: Tuple[int, ...]
    canon_bytes: bytes
    canon_hash: bytes
    order: Tuple[int, ...]  # order[new_elem] = old_elem
    nodes_visited: int
    budget_hit: bool


# ---------------------------------------------------------------------------
# Graph Canonicalization via 1-WL + Individualization-Refinement (`n <= 64`)
# ---------------------------------------------------------------------------

def _validate_graph(n: int, adj_masks: Sequence[int]) -> Tuple[int, ...]:
    if not (1 <= n <= WL_MAX_N):
        raise ValueError(f"graph size n={n} out of range 1..{WL_MAX_N}")
    if len(adj_masks) != n:
        raise ValueError(f"adj_masks len {len(adj_masks)} != n={n}")
    full_mask = (1 << n) - 1
    out = tuple(int(m) & full_mask for m in adj_masks)
    return out


def _build_in_masks(n: int, out_masks: Tuple[int, ...]) -> Tuple[int, ...]:
    in_m = [0] * n
    for u in range(n):
        m = out_masks[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            in_m[v] |= 1 << u
            m ^= lsb
    return tuple(in_m)


def _refine_graph_1wl(
    n: int,
    out_masks: Tuple[int, ...],
    in_masks: Optional[Tuple[int, ...]],
    colors: List[int],
) -> Tuple[List[int], List[List[int]]]:
    """Deterministic 1-WL color refinement until partition stabilizes."""
    cur = list(colors)
    # Normalize initial colors to dense 0..k-1
    uniq_init = sorted(set(cur))
    remap = {c: i for i, c in enumerate(uniq_init)}
    cur = [remap[c] for c in cur]
    num_colors = len(uniq_init)

    while True:
        # Build bitmask per color for O(k) bit-parallel popcount neighbor signatures
        color_masks = [0] * num_colors
        for v in range(n):
            color_masks[cur[v]] |= 1 << v

        sigs: List[Tuple[Any, ...]] = []
        if in_masks is None:
            for v in range(n):
                om = out_masks[v]
                # Neighbor color counts across all current color classes
                counts = tuple((om & cm).bit_count() for cm in color_masks)
                self_loop = (om >> v) & 1
                sigs.append((cur[v], self_loop, counts))
        else:
            for v in range(n):
                om = out_masks[v]
                im = in_masks[v]
                out_counts = tuple((om & cm).bit_count() for cm in color_masks)
                in_counts = tuple((im & cm).bit_count() for cm in color_masks)
                self_loop = (om >> v) & 1
                sigs.append((cur[v], self_loop, out_counts, in_counts))

        uniq_sigs = sorted(set(sigs))
        new_k = len(uniq_sigs)
        sig_to_id = {s: i for i, s in enumerate(uniq_sigs)}
        nxt = [sig_to_id[s] for s in sigs]
        cur = nxt
        if new_k == num_colors or new_k == n:
            num_colors = new_k
            break
        num_colors = new_k

    cells: List[List[int]] = [[] for _ in range(num_colors)]
    for v in range(n):
        cells[cur[v]].append(v)
    return cur, cells


def _quotient_graph_sig(
    n: int,
    out_masks: Tuple[int, ...],
    in_masks: Optional[Tuple[int, ...]],
    cells: List[List[int]],
) -> Tuple[Any, ...]:
    """100% permutation-invariant partition quotient signature for exact sibling pruning."""
    k = len(cells)
    sizes = tuple(len(c) for c in cells)
    cmasks = [0] * k
    for ci, cell in enumerate(cells):
        m = 0
        for v in cell:
            m |= 1 << v
        cmasks[ci] = m

    # Since partition is 1-WL equitable, every v in cell ci has identical edge count to cj.
    q_rows: List[Tuple[int, ...]] = []
    for ci in range(k):
        v0 = cells[ci][0]
        om = out_masks[v0]
        row = tuple((om & cmasks[cj]).bit_count() for cj in range(k))
        if in_masks is not None:
            im = in_masks[v0]
            in_row = tuple((im & cmasks[cj]).bit_count() for cj in range(k))
            q_rows.append(row + in_row)
        else:
            q_rows.append(row)
    return (sizes, tuple(q_rows))


def _serialize_graph_order(n: int, out_masks: Tuple[int, ...], directed: bool, order: Sequence[int]) -> bytes:
    """Pack canonical adjacency matrix (upper triangle for undirected, full for directed) into bytes."""
    inv = [0] * n
    for new_i, old_v in enumerate(order):
        inv[old_v] = new_i

    bits = bytearray()
    acc = 0
    bit_pos = 0

    def _push_bit(b: int) -> None:
        nonlocal acc, bit_pos
        acc = (acc << 1) | (b & 1)
        bit_pos += 1
        if bit_pos == 8:
            bits.append(acc)
            acc = 0
            bit_pos = 0

    if not directed:
        for i in range(n):
            om = out_masks[order[i]]
            for j in range(i, n):
                _push_bit((om >> order[j]) & 1)
    else:
        for i in range(n):
            om = out_masks[order[i]]
            for j in range(n):
                _push_bit((om >> order[j]) & 1)

    if bit_pos > 0:
        bits.append(acc << (8 - bit_pos))
    return bytes(bits)


def _prefix_adj_rows(
    n: int,
    out_masks: Tuple[int, ...],
    directed: bool,
    fixed_order: Sequence[int],
) -> List[int]:
    """Compute exact bit-rows for the already-discrete prefix of vertices `0..m-1`."""
    m = len(fixed_order)
    rows: List[int] = []
    if not directed:
        for i in range(m):
            om = out_masks[fixed_order[i]]
            r = 0
            for j in range(i, m):
                r = (r << 1) | ((om >> fixed_order[j]) & 1)
            rows.append(r)
    else:
        for i in range(m):
            om = out_masks[fixed_order[i]]
            r = 0
            for j in range(m):
                r = (r << 1) | ((om >> fixed_order[j]) & 1)
            rows.append(r)
    return rows


def _compare_prefix_rows(
    cand_rows: List[int],
    best_order: Tuple[int, ...],
    out_masks: Tuple[int, ...],
    directed: bool,
) -> int:
    """Compare prefix matrix against `best_order` restricted to same prefix length m.

    Returns -1 if cand < best, 0 if equal on prefix, +1 if cand > best.
    """
    m = len(cand_rows)
    if not directed:
        for i in range(m):
            om = out_masks[best_order[i]]
            br = 0
            for j in range(i, m):
                br = (br << 1) | ((om >> best_order[j]) & 1)
            if cand_rows[i] != br:
                return -1 if cand_rows[i] < br else 1
    else:
        for i in range(m):
            om = out_masks[best_order[i]]
            br = 0
            for j in range(m):
                br = (br << 1) | ((om >> best_order[j]) & 1)
            if cand_rows[i] != br:
                return -1 if cand_rows[i] < br else 1
    return 0


def canonicalize_graph(
    n: int,
    adj_masks: Sequence[int],
    *,
    directed: bool = False,
    vertex_colors: Optional[Sequence[int]] = None,
    max_nodes: int = WL_MAX_NODES,
) -> CanonGraphResult:
    """Compute canonical WL + individualization-refinement labeling for graph (n <= 64)."""
    out_masks = _validate_graph(n, adj_masks)
    in_masks = _build_in_masks(n, out_masks) if directed else None
    init_colors = [0] * n if vertex_colors is None else [int(c) for c in vertex_colors]
    if len(init_colors) != n:
        raise ValueError("vertex_colors length mismatch")

    root_colors, root_cells = _refine_graph_1wl(n, out_masks, in_masks, init_colors)

    best_bytes: Optional[bytes] = None
    best_order: Optional[Tuple[int, ...]] = None
    # Exact automorphisms discovered at leaves (each is a tuple perm[v] -> v')
    automorphisms: List[Tuple[int, ...]] = []
    nodes_visited = 0
    budget_hit = False

    # Iterative DFS stack: (colors, cells, indiv_history)
    # For invariant child filtering, evaluate children and push only minimal-quotient-sig branches.
    def _explore(colors: List[int], cells: List[List[int]], fixed_verts: Tuple[int, ...]) -> None:
        nonlocal best_bytes, best_order, nodes_visited, budget_hit
        nodes_visited += 1
        if nodes_visited > max_nodes:
            budget_hit = True
            return

        # Count discrete leading prefix of singleton cells
        prefix_order: List[int] = []
        for cell in cells:
            if len(cell) == 1:
                prefix_order.append(cell[0])
            else:
                break

        if best_order is not None and len(prefix_order) >= 2:
            c_rows = _prefix_adj_rows(n, out_masks, directed, prefix_order)
            if _compare_prefix_rows(c_rows, best_order, out_masks, directed) > 0:
                return

        if len(cells) == n:
            order = tuple(c[0] for c in cells)
            ser = _serialize_graph_order(n, out_masks, directed, order)
            if best_bytes is None or ser < best_bytes:
                best_bytes = ser
                best_order = order
            elif ser == best_bytes and best_order is not None and len(automorphisms) < 64:
                # order[i] maps to best_order[i]: automorphism g(best_order[i]) = order[i]
                auto = [0] * n
                for i in range(n):
                    auto[best_order[i]] = order[i]
                auto_t = tuple(auto)
                if auto_t != tuple(range(n)) and auto_t not in automorphisms:
                    automorphisms.append(auto_t)
            return

        # Select first non-discrete cell of minimum size >= 2 (deterministic & permutation-invariant)
        target_ci = -1
        target_sz = n + 1
        for ci, cell in enumerate(cells):
            sz = len(cell)
            if sz >= 2 and sz < target_sz:
                target_sz = sz
                target_ci = ci
        assert target_ci >= 0
        target_cell = cells[target_ci]

        # Compute refined child state & quotient invariant signature for every candidate in target_cell
        candidates: List[Tuple[Tuple[Any, ...], int, List[int], List[List[int]]]] = []
        min_qsig: Optional[Tuple[Any, ...]] = None
        for v in target_cell:
            # Individualize v by splitting target_ci into {v} (color target_ci) and rest (color target_ci+1)
            nc = [c if c < target_ci else (target_ci if u == v else c + 1) for u, c in enumerate(colors)]
            rc, rcells = _refine_graph_1wl(n, out_masks, in_masks, nc)
            qsig = _quotient_graph_sig(n, out_masks, in_masks, rcells)
            if min_qsig is None or qsig < min_qsig:
                min_qsig = qsig
                candidates = [(qsig, v, rc, rcells)]
            elif qsig == min_qsig:
                candidates.append((qsig, v, rc, rcells))

        # Prune vertices equivalent under already-discovered automorphisms fixing `fixed_verts`
        visited_in_cell: List[int] = []
        for _, v, rc, rcells in candidates:
            if budget_hit:
                break
            is_dup_orbit = False
            if visited_in_cell and automorphisms:
                for auto in automorphisms:
                    if all(auto[fv] == fv for fv in fixed_verts):
                        if auto[v] in visited_in_cell:
                            is_dup_orbit = True
                            break
            if is_dup_orbit:
                continue
            visited_in_cell.append(v)
            _explore(rc, rcells, fixed_verts + (v,))

    _explore(root_colors, root_cells, ())
    assert best_bytes is not None and best_order is not None
    header = n.to_bytes(2, "little") + (b"\x01" if directed else b"\x00")
    digest = blake3_derive_key(CTX_WL_GRAPH, header + best_bytes)
    return CanonGraphResult(
        n=n,
        directed=directed,
        canon_bytes=best_bytes,
        canon_hash=digest,
        order=best_order,
        nodes_visited=nodes_visited,
        budget_hit=budget_hit,
    )


def canon_graph_hash(n: int, adj_masks: Sequence[int], *, directed: bool = False) -> bytes:
    """Return 32-byte canonical BLAKE3 digest of graph (n <= 64)."""
    return canonicalize_graph(n, adj_masks, directed=directed).canon_hash


# ---------------------------------------------------------------------------
# Finite Algebra Canonicalization (`n <= 64`, arity 0/1/2/3 ops + optional DefMask)
# ---------------------------------------------------------------------------

def _int_pow(base: int, exp: int) -> int:
    acc = 1
    for _ in range(exp):
        acc *= base
    return acc


def _refine_algebra_1wl(
    n: int,
    op_arities: Tuple[int, ...],
    op_tables: Tuple[Tuple[int, ...], ...],
    colors: List[int],
) -> Tuple[List[int], List[List[int]]]:
    """Deterministic 1-WL color refinement over finite algebraic operation tables."""
    cur = list(colors)
    uniq_init = sorted(set(cur))
    remap = {c: i for i, c in enumerate(uniq_init)}
    cur = [remap[c] for c in cur]
    num_colors = len(uniq_init)

    while True:
        # Build per-element structural signatures over all operations
        per_elem: List[List[Tuple[int, ...]]] = [[] for _ in range(n)]
        for op_idx, (ar, tbl) in enumerate(zip(op_arities, op_tables)):
            if ar == 0:
                val = tbl[0]
                if 0 <= val < n:
                    per_elem[val].append((op_idx, 0, 0))
            elif ar == 1:
                for x in range(n):
                    y = tbl[x]
                    cy = cur[y] if 0 <= y < n else -1
                    per_elem[x].append((op_idx, 1, cy))
                    if 0 <= y < n:
                        per_elem[y].append((op_idx, 2, cur[x]))
            elif ar == 2:
                for x in range(n):
                    base = x * n
                    cx = cur[x]
                    # Diagonal (x, x) -> y
                    yd = tbl[base + x]
                    cyd = cur[yd] if 0 <= yd < n else -1
                    per_elem[x].append((op_idx, 10, cyd))
                    for y in range(n):
                        z = tbl[base + y]
                        cz = cur[z] if 0 <= z < n else -1
                        cy = cur[y]
                        per_elem[x].append((op_idx, 11, cy, cz))
                        per_elem[y].append((op_idx, 12, cx, cz))
                        if 0 <= z < n:
                            per_elem[z].append((op_idx, 13, cx, cy))
            elif ar == 3:
                n2 = n * n
                for x in range(n):
                    bx = x * n2
                    cx = cur[x]
                    for y in range(n):
                        bxy = bx + y * n
                        cy = cur[y]
                        for z in range(n):
                            w = tbl[bxy + z]
                            cw = cur[w] if 0 <= w < n else -1
                            cz = cur[z]
                            per_elem[x].append((op_idx, 21, cy, cz, cw))
                            per_elem[y].append((op_idx, 22, cx, cz, cw))
                            per_elem[z].append((op_idx, 23, cx, cy, cw))
                            if 0 <= w < n:
                                per_elem[w].append((op_idx, 24, cx, cy, cz))
            else:
                raise ValueError(f"Unsupported operation arity {ar} (supported 0..3)")

        sigs: List[Tuple[Any, ...]] = []
        for x in range(n):
            per_elem[x].sort()
            sigs.append((cur[x], tuple(per_elem[x])))

        uniq_sigs = sorted(set(sigs))
        new_k = len(uniq_sigs)
        sig_to_id = {s: i for i, s in enumerate(uniq_sigs)}
        cur = [sig_to_id[s] for s in sigs]
        if new_k == num_colors or new_k == n:
            num_colors = new_k
            break
        num_colors = new_k

    cells: List[List[int]] = [[] for _ in range(num_colors)]
    for x in range(n):
        cells[cur[x]].append(x)
    return cur, cells


def _serialize_algebra_order(
    n: int,
    op_arities: Tuple[int, ...],
    op_tables: Tuple[Tuple[int, ...], ...],
    order: Sequence[int],
) -> bytes:
    """Serialize finite algebra under vertex permutation `order[new_i] = old_x`."""
    inv = [0] * n
    for new_i, old_x in enumerate(order):
        inv[old_x] = new_i

    out = bytearray()
    out.extend(n.to_bytes(2, "little"))
    out.extend(len(op_arities).to_bytes(2, "little"))
    for ar, tbl in zip(op_arities, op_tables):
        out.append(ar & 0xFF)
        if ar == 0:
            v = tbl[0]
            out.append(inv[v] if 0 <= v < n else 0xFF)
        elif ar == 1:
            for i in range(n):
                v = tbl[order[i]]
                out.append(inv[v] if 0 <= v < n else 0xFF)
        elif ar == 2:
            for i in range(n):
                bx = order[i] * n
                for j in range(n):
                    v = tbl[bx + order[j]]
                    out.append(inv[v] if 0 <= v < n else 0xFF)
        elif ar == 3:
            n2 = n * n
            for i in range(n):
                bx = order[i] * n2
                for j in range(n):
                    bxy = bx + order[j] * n
                    for k in range(n):
                        v = tbl[bxy + order[k]]
                        out.append(inv[v] if 0 <= v < n else 0xFF)
        else:
            raise ValueError(f"Unsupported arity {ar}")
    return bytes(out)


def canonicalize_algebra(
    n: int,
    op_arities: Sequence[int],
    op_tables: Sequence[Sequence[int]],
    *,
    max_nodes: int = WL_MAX_NODES,
) -> CanonAlgebraResult:
    """Canonicalize a finite algebra (`n <= 64`, `-1` allowed for undefined partial entries)."""
    if not (1 <= n <= WL_MAX_N):
        raise ValueError(f"algebra carrier size n={n} out of range 1..{WL_MAX_N}")
    arities = tuple(int(a) for a in op_arities)
    tables: List[Tuple[int, ...]] = []
    for ar, tbl in zip(arities, op_tables):
        exp_len = _int_pow(n, ar)
        if len(tbl) != exp_len:
            raise ValueError(f"op arity {ar} expects table len {exp_len}, got {len(tbl)}")
        tables.append(tuple(int(v) for v in tbl))
    tables_t = tuple(tables)

    root_colors, root_cells = _refine_algebra_1wl(n, arities, tables_t, [0] * n)
    best_bytes: Optional[bytes] = None
    best_order: Optional[Tuple[int, ...]] = None
    automorphisms: List[Tuple[int, ...]] = []
    nodes_visited = 0
    budget_hit = False

    def _explore(colors: List[int], cells: List[List[int]], fixed_elems: Tuple[int, ...]) -> None:
        nonlocal best_bytes, best_order, nodes_visited, budget_hit
        nodes_visited += 1
        if nodes_visited > max_nodes:
            budget_hit = True
            return

        if len(cells) == n:
            order = tuple(c[0] for c in cells)
            ser = _serialize_algebra_order(n, arities, tables_t, order)
            if best_bytes is None or ser < best_bytes:
                best_bytes = ser
                best_order = order
            elif ser == best_bytes and best_order is not None and len(automorphisms) < 64:
                auto = [0] * n
                for i in range(n):
                    auto[best_order[i]] = order[i]
                auto_t = tuple(auto)
                if auto_t != tuple(range(n)) and auto_t not in automorphisms:
                    automorphisms.append(auto_t)
            return

        target_ci = -1
        target_sz = n + 1
        for ci, cell in enumerate(cells):
            sz = len(cell)
            if sz >= 2 and sz < target_sz:
                target_sz = sz
                target_ci = ci
        assert target_ci >= 0
        target_cell = cells[target_ci]

        candidates: List[Tuple[Tuple[int, ...], int, List[int], List[List[int]]]] = []
        min_sizes: Optional[Tuple[int, ...]] = None
        for x in target_cell:
            nc = [c if c < target_ci else (target_ci if u == x else c + 1) for u, c in enumerate(colors)]
            rc, rcells = _refine_algebra_1wl(n, arities, tables_t, nc)
            csizes = tuple(len(c) for c in rcells)
            if min_sizes is None or csizes < min_sizes:
                min_sizes = csizes
                candidates = [(csizes, x, rc, rcells)]
            elif csizes == min_sizes:
                candidates.append((csizes, x, rc, rcells))

        visited_in_cell: List[int] = []
        for _, x, rc, rcells in candidates:
            if budget_hit:
                break
            is_dup = False
            if visited_in_cell and automorphisms:
                for auto in automorphisms:
                    if all(auto[fe] == fe for fe in fixed_elems):
                        if auto[x] in visited_in_cell:
                            is_dup = True
                            break
            if is_dup:
                continue
            visited_in_cell.append(x)
            _explore(rc, rcells, fixed_elems + (x,))

    _explore(root_colors, root_cells, ())
    assert best_bytes is not None and best_order is not None
    digest = blake3_derive_key(CTX_WL_ALG, best_bytes)
    return CanonAlgebraResult(
        n=n,
        op_arities=arities,
        canon_bytes=best_bytes,
        canon_hash=digest,
        order=best_order,
        nodes_visited=nodes_visited,
        budget_hit=budget_hit,
    )


def canon_algebra_hash(n: int, op_arities: Sequence[int], op_tables: Sequence[Sequence[int]]) -> bytes:
    """Return 32-byte canonical BLAKE3 digest of a finite algebra (n <= 64)."""
    return canonicalize_algebra(n, op_arities, op_tables).canon_hash


# ---------------------------------------------------------------------------
# `CanonIndexKey` (`ATLAS-v3.md` §5.1): De Bruijn Level + AC-Flattened Multiset
# ---------------------------------------------------------------------------

def _normalize_ast_bytes(ast_node: Any, env: Dict[str, int], next_lvl: int) -> bytes:
    """Alpha-normalize binders to De Bruijn levels & flatten AC bags (preserving multiplicities!)."""
    if isinstance(ast_node, str):
        if ast_node in env:
            return b"V" + env[ast_node].to_bytes(4, "little")
        enc = ast_node.encode("utf-8")
        return b"S" + len(enc).to_bytes(4, "little") + enc
    if isinstance(ast_node, int):
        return b"I" + int(ast_node).to_bytes(8, "little", signed=True)
    if isinstance(ast_node, (tuple, list)) and ast_node:
        tag = str(ast_node[0])
        if tag in ("FORALL", "EXISTS", "LAM", "PI", "SIGMA") and len(ast_node) == 3:
            bname = str(ast_node[1])
            new_env = dict(env)
            new_env[bname] = next_lvl
            body_b = _normalize_ast_bytes(ast_node[2], new_env, next_lvl + 1)
            t_b = tag.encode("utf-8")
            return b"B" + len(t_b).to_bytes(2, "little") + t_b + len(body_b).to_bytes(4, "little") + body_b
        if tag.startswith("AC:"):
            # Flatten nested identical AC operator into a multiset bag (NEVER set-deduplicate!)
            bag: List[Any] = []

            def _collect(item: Any) -> None:
                if isinstance(item, (tuple, list)) and item and str(item[0]) == tag:
                    for ch in item[1:]:
                        _collect(ch)
                else:
                    bag.append(item)

            for ch in ast_node[1:]:
                _collect(ch)
            # Sort normalized children ascending by canonical digest (preserves multiplicity!)
            child_bytes = [_normalize_ast_bytes(c, env, next_lvl) for c in bag]
            child_bytes.sort(key=lambda b: (blake3_derive_key("ATLAS3:AC_CHILD", b), b))
            t_b = tag.encode("utf-8")
            out = bytearray(b"A")
            out.extend(len(t_b).to_bytes(2, "little"))
            out.extend(t_b)
            out.extend(len(child_bytes).to_bytes(4, "little"))
            for cb in child_bytes:
                out.extend(len(cb).to_bytes(4, "little"))
                out.extend(cb)
            return bytes(out)
        # Ordinary ordered node (preserves argument order!)
        t_b = tag.encode("utf-8")
        child_bytes = [_normalize_ast_bytes(c, env, next_lvl) for c in ast_node[1:]]
        out = bytearray(b"N")
        out.extend(len(t_b).to_bytes(2, "little"))
        out.extend(t_b)
        out.extend(len(child_bytes).to_bytes(4, "little"))
        for cb in child_bytes:
            out.extend(len(cb).to_bytes(4, "little"))
            out.extend(cb)
        return bytes(out)
    raise ValueError(f"Unsupported AST node in compute_canon_index_key: {ast_node!r}")


def compute_canon_index_key(
    family_tag: int,
    sort_count: int,
    op_arities: Sequence[int],
    ast_node: Any,
) -> bytes:
    """Compute 32-byte `CanonIndexKey` per `ATLAS-v3.md` §5.1."""
    hdr = bytearray()
    hdr.append(int(family_tag) & 0xFF)
    hdr.extend(int(sort_count).to_bytes(2, "little"))
    hdr.extend(len(op_arities).to_bytes(2, "little"))
    for a in op_arities:
        hdr.append(int(a) & 0xFF)
    canon_ast = _normalize_ast_bytes(ast_node, {}, 0)
    return blake3_derive_key(CTX_INDEX_KEY, bytes(hdr) + canon_ast)


# ---------------------------------------------------------------------------
# Mandatory WL-Hard Benchmark Graphs (`ATLAS-v3.md` §5.3)
# ---------------------------------------------------------------------------

def make_shrikhande_graph() -> Tuple[int, Tuple[int, ...]]:
    """Shrikhande graph srg(16, 6, 2, 2) on Z_4 x Z_4 (open neighborhood ~= C_6)."""
    n = 16
    diffs = ((1, 0), (3, 0), (0, 1), (0, 3), (1, 1), (3, 3))
    adj = [0] * n
    for a in range(4):
        for b in range(4):
            u = 4 * a + b
            m = 0
            for da, db in diffs:
                v = 4 * ((a + da) % 4) + ((b + db) % 4)
                m |= 1 << v
            adj[u] = m
    return n, tuple(adj)


def make_rook_4x4_graph() -> Tuple[int, Tuple[int, ...]]:
    """4x4 Rook graph srg(16, 6, 2, 2) on Z_4 x Z_4 (open neighborhood ~= 2*K_3)."""
    n = 16
    adj = [0] * n
    for a in range(4):
        for b in range(4):
            u = 4 * a + b
            m = 0
            for a2 in range(4):
                for b2 in range(4):
                    if (a2 != a or b2 != b) and (a2 == a or b2 == b):
                        v = 4 * a2 + b2
                        m |= 1 << v
            adj[u] = m
    return n, tuple(adj)


def make_c6_graph() -> Tuple[int, Tuple[int, ...]]:
    """6-cycle C_6 (2-regular, 6 vertices, 1-WL indistinguishable from 2*K_3)."""
    n = 6
    adj = [0] * n
    for i in range(n):
        adj[i] = (1 << ((i + 1) % n)) | (1 << ((i - 1) % n))
    return n, tuple(adj)


def make_2k3_graph() -> Tuple[int, Tuple[int, ...]]:
    """Disjoint union 2*K_3 (2-regular, 6 vertices, 1-WL indistinguishable from C_6)."""
    n = 6
    adj = [0] * n
    for base in (0, 3):
        for i in range(3):
            for j in range(3):
                if i != j:
                    adj[base + i] |= 1 << (base + j)
    return n, tuple(adj)


def permute_graph(n: int, adj_masks: Sequence[int], perm: Sequence[int]) -> Tuple[int, ...]:
    """Return pi(G) where old vertex u is relabeled to perm[u]."""
    out = [0] * n
    for u in range(n):
        nu = perm[u]
        m = adj_masks[u]
        nm = 0
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            nm |= 1 << perm[v]
            m ^= lsb
        out[nu] = nm
    return tuple(out)


def permute_algebra(
    n: int,
    op_arities: Sequence[int],
    op_tables: Sequence[Sequence[int]],
    perm: Sequence[int],
) -> Tuple[Tuple[int, ...], ...]:
    """Return isomorphic algebra where old element x is relabeled to perm[x]."""
    inv = [0] * n
    for old_x, new_x in enumerate(perm):
        inv[new_x] = old_x
    new_tables: List[Tuple[int, ...]] = []
    for ar, tbl in zip(op_arities, op_tables):
        if ar == 0:
            v = tbl[0]
            new_tables.append((perm[v] if 0 <= v < n else -1,))
        elif ar == 1:
            nt = [perm[tbl[inv[i]]] if 0 <= tbl[inv[i]] < n else -1 for i in range(n)]
            new_tables.append(tuple(nt))
        elif ar == 2:
            nt = []
            for i in range(n):
                ox = inv[i] * n
                for j in range(n):
                    v = tbl[ox + inv[j]]
                    nt.append(perm[v] if 0 <= v < n else -1)
            new_tables.append(tuple(nt))
        elif ar == 3:
            n2 = n * n
            nt = []
            for i in range(n):
                ox = inv[i] * n2
                for j in range(n):
                    oxy = ox + inv[j] * n
                    for k in range(n):
                        v = tbl[oxy + inv[k]]
                        nt.append(perm[v] if 0 <= v < n else -1)
            new_tables.append(tuple(nt))
        else:
            raise ValueError(f"Unsupported arity {ar}")
    return tuple(new_tables)


def deterministic_perm(n: int, rng: SplitMix64) -> Tuple[int, ...]:
    """Pure-integer Fisher-Yates shuffle driven by SplitMix64."""
    arr = list(range(n))
    for i in range(n - 1, 0, -1):
        j = rng.next_u64() % (i + 1)
        arr[i], arr[j] = arr[j], arr[i]
    return tuple(arr)


def run_wl_hard_suite(num_perms: int = 64) -> Dict[str, Any]:
    """Execute mandatory ATLAS-v3 §5.3 WL-hard separation & 64-permutation invariance suite."""
    n_sh, g_sh = make_shrikhande_graph()
    n_rk, g_rk = make_rook_4x4_graph()
    n_c6, g_c6 = make_c6_graph()
    n_2k, g_2k = make_2k3_graph()

    res_sh = canonicalize_graph(n_sh, g_sh)
    res_rk = canonicalize_graph(n_rk, g_rk)
    res_c6 = canonicalize_graph(n_c6, g_c6)
    res_2k = canonicalize_graph(n_2k, g_2k)

    sh_vs_rk_separated = res_sh.canon_hash != res_rk.canon_hash
    c6_vs_2k3_separated = res_c6.canon_hash != res_2k.canon_hash
    if not sh_vs_rk_separated:
        raise AssertionError("WL-HARD FAIL: Shrikhande collided with 4x4 Rook!")
    if not c6_vs_2k3_separated:
        raise AssertionError("WL-HARD FAIL: C_6 collided with 2*K_3!")

    rng = SplitMix64.for_work(0x574C_4841_5244_0001, 0, 1, 0)
    graphs = [
        ("shrikhande", n_sh, g_sh, res_sh.canon_hash),
        ("rook_4x4", n_rk, g_rk, res_rk.canon_hash),
        ("c6", n_c6, g_c6, res_c6.canon_hash),
        ("two_k3", n_2k, g_2k, res_2k.canon_hash),
    ]
    perm_checks_passed = 0
    perm_checks_total = 0
    for name, n, g, expected_h in graphs:
        for _ in range(num_perms):
            perm = deterministic_perm(n, rng)
            pg = permute_graph(n, g, perm)
            ph = canon_graph_hash(n, pg)
            perm_checks_total += 1
            if ph != expected_h:
                raise AssertionError(f"Permutation invariance failed for {name}: {ph.hex()} != {expected_h.hex()}")
            perm_checks_passed += 1

    # Also test finite algebra separation (Z_4 vs Klein V_4 = Z_2 x Z_2) + permutation invariance
    z4_tbl = tuple((a + b) % 4 for a in range(4) for b in range(4))
    v4_tbl = tuple((a ^ b) for a in range(4) for b in range(4))
    h_z4 = canon_algebra_hash(4, (2,), (z4_tbl,))
    h_v4 = canon_algebra_hash(4, (2,), (v4_tbl,))
    if h_z4 == h_v4:
        raise AssertionError("Algebra canonicalization collided Z_4 with V_4!")
    alg_perm_passed = 0
    for _ in range(num_perms):
        p = deterministic_perm(4, rng)
        if canon_algebra_hash(4, (2,), permute_algebra(4, (2,), (z4_tbl,), p)) != h_z4:
            raise AssertionError("Z_4 permutation invariance failed!")
        if canon_algebra_hash(4, (2,), permute_algebra(4, (2,), (v4_tbl,), p)) != h_v4:
            raise AssertionError("V_4 permutation invariance failed!")
        alg_perm_passed += 2

    # Check AC-flattening preserves multiset multiplicity (x*x != x) while commuting (a*b == b*a)
    k_xx = compute_canon_index_key(0, 1, (2,), ("FORALL", "x", ("AC:mul", "x", "x")))
    k_x = compute_canon_index_key(0, 1, (2,), ("FORALL", "x", "x"))
    k_ab = compute_canon_index_key(0, 1, (2,), ("FORALL", "a", ("FORALL", "b", ("AC:mul", "a", "b"))))
    k_ba = compute_canon_index_key(0, 1, (2,), ("FORALL", "u", ("FORALL", "v", ("AC:mul", "v", "u"))))
    if k_xx == k_x:
        raise AssertionError("AC CanonIndexKey violated multiset multiplicity (x*x == x)!")
    if k_ab != k_ba:
        raise AssertionError("AC CanonIndexKey failed alpha+AC normalization (a*b != b*a)!")

    return {
        "shrikhande_hash": res_sh.canon_hash.hex(),
        "rook_4x4_hash": res_rk.canon_hash.hex(),
        "shrikhande_nodes_visited": res_sh.nodes_visited,
        "rook_4x4_nodes_visited": res_rk.nodes_visited,
        "shrikhande_vs_rook_separated": sh_vs_rk_separated,
        "c6_hash": res_c6.canon_hash.hex(),
        "two_k3_hash": res_2k.canon_hash.hex(),
        "c6_vs_2k3_separated": c6_vs_2k3_separated,
        "graph_perm_checks_passed": perm_checks_passed,
        "graph_perm_checks_total": perm_checks_total,
        "z4_vs_v4_separated": h_z4 != h_v4,
        "alg_perm_checks_passed": alg_perm_passed,
        "ac_multiset_preserved": k_xx != k_x,
        "ac_alpha_comm_invariant": k_ab == k_ba,
    }


if __name__ == "__main__":
    summary = run_wl_hard_suite(64)
    print(
        f"wl_canon self-test PASS: shrikhande!=rook ({summary['shrikhande_nodes_visited']}/"
        f"{summary['rook_4x4_nodes_visited']} nodes), c6!=2k3, "
        f"perms={summary['graph_perm_checks_passed']}/{summary['graph_perm_checks_total']}"
    )
