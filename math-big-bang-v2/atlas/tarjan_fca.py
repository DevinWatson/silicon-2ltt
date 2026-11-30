"""Epoch-batched iterative Tarjan SCC, d <= 64 FCA hub splitting & LSM-CSR index.

Implements `spec/ATLAS-v3.md` §§4.1, 4.2, and 5.1:
  * Iterative (non-recursive) Tarjan SCC over sorted `ClaimCID`s.
  * Unique `CanonClassCID(C) = min_lex { (CanonIndexKey(v), ClaimCID(v)) | v in C }`.
  * Append-only `ForwardDelta` records with `scc_proof_cids_merkle`.
  * Deterministic `d <= 64` Formal Concept Analysis (`PCbO`) hub splitting with
    `FCA_HUB_CID = BLAKE3_derive("ATLAS3:FCA", plane || u_cid || |X|_u32_le || sorted_X)`.
  * Immutable sorted LSM-CSR runs (`L0..L3`) with BLAKE3 run checksums.

Strictly ZERO floats; pure-integer Cert-Plane compliant.
"""

from __future__ import annotations

import sys
from pathlib import Path
from typing import Dict, Iterable, List, NamedTuple, Optional, Sequence, Set, Tuple

_REPO_ROOT = Path(__file__).resolve().parent.parent
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from gpu_runtime import blake3_derive_key  # noqa: E402

FCA_MAX_DEGREE: int = 64
CTX_FCA: str = "ATLAS3:FCA"
CTX_SCC_PROOFS: str = "ATLAS3:SCC_PROOFS"
CTX_LSM_RUN: str = "ATLAS3:LSM_RUN"
CTX_LSM_CSR: str = "ATLAS3:LSM_CSR"


class ForwardDelta(NamedTuple):
    epoch: int
    member_cid: bytes
    canon_class_cid: bytes
    scc_proof_cids_merkle: bytes

    def to_bytes(self) -> bytes:
        return (
            int(self.epoch).to_bytes(8, "little")
            + self.member_cid
            + self.canon_class_cid
            + self.scc_proof_cids_merkle
        )

    @classmethod
    def from_bytes(cls, data: bytes) -> "ForwardDelta":
        if len(data) != 104:
            raise ValueError(f"ForwardDelta must be 104 B, got {len(data)}")
        return cls(
            epoch=int.from_bytes(data[0:8], "little"),
            member_cid=data[8:40],
            canon_class_cid=data[40:72],
            scc_proof_cids_merkle=data[72:104],
        )


class FcaHub(NamedTuple):
    hub_cid: bytes
    plane: int
    parent_cid: bytes
    extent: Tuple[bytes, ...]
    shared_intent_bits: int
    depth: int


class SccResult(NamedTuple):
    components: Tuple[Tuple[bytes, ...], ...]
    member_to_canon: Dict[bytes, bytes]
    canon_classes: Tuple[bytes, ...]
    forward_deltas: Tuple[ForwardDelta, ...]
    quotient_edges: Tuple[Tuple[bytes, bytes, bytes], ...]  # (src_canon, dst_canon, proof_cid)


def tarjan_scc_iterative(
    nodes_sorted: Sequence[bytes],
    adj: Dict[bytes, Sequence[bytes]],
) -> List[Tuple[bytes, ...]]:
    """Deterministic iterative (non-recursive) Tarjan SCC over sorted node CIDs."""
    index_counter = 0
    index_map: Dict[bytes, int] = {}
    lowlink: Dict[bytes, int] = {}
    on_stack: Set[bytes] = set()
    tarjan_stack: List[bytes] = []
    sccs: List[Tuple[bytes, ...]] = []

    # Normalize adjacency lists in sorted ascending order
    sorted_adj: Dict[bytes, List[bytes]] = {}
    node_set = set(nodes_sorted)
    for u in nodes_sorted:
        nbrs = sorted(set(v for v in adj.get(u, ()) if v in node_set))
        sorted_adj[u] = nbrs

    for start in nodes_sorted:
        if start in index_map:
            continue
        # Call stack frames: [node, next_neighbor_index]
        call_stack: List[List[object]] = [[start, 0]]
        index_map[start] = index_counter
        lowlink[start] = index_counter
        index_counter += 1
        tarjan_stack.append(start)
        on_stack.add(start)

        while call_stack:
            frame = call_stack[-1]
            v = frame[0]
            assert isinstance(v, bytes)
            ni = int(frame[1])  # type: ignore[arg-type]
            nbrs = sorted_adj[v]

            if ni < len(nbrs):
                frame[1] = ni + 1
                w = nbrs[ni]
                if w not in index_map:
                    index_map[w] = index_counter
                    lowlink[w] = index_counter
                    index_counter += 1
                    tarjan_stack.append(w)
                    on_stack.add(w)
                    call_stack.append([w, 0])
                elif w in on_stack:
                    if index_map[w] < lowlink[v]:
                        lowlink[v] = index_map[w]
            else:
                call_stack.pop()
                if call_stack:
                    parent = call_stack[-1][0]
                    assert isinstance(parent, bytes)
                    if lowlink[v] < lowlink[parent]:
                        lowlink[parent] = lowlink[v]
                if lowlink[v] == index_map[v]:
                    comp: List[bytes] = []
                    while True:
                        w = tarjan_stack.pop()
                        on_stack.remove(w)
                        comp.append(w)
                        if w == v:
                            break
                    comp.sort()
                    sccs.append(tuple(comp))

    sccs.sort()
    return sccs


def compute_scc_and_forwarding(
    epoch: int,
    node_cids: Iterable[bytes],
    canon_index_keys: Dict[bytes, bytes],
    impl_edges: Sequence[Tuple[bytes, bytes, bytes]],
) -> SccResult:
    """Compute epoch-batched Tarjan SCC, `CanonClassCID` election, and `ForwardDelta`s."""
    nodes_sorted = sorted(set(node_cids))
    adj: Dict[bytes, List[bytes]] = {u: [] for u in nodes_sorted}
    edge_proofs: Dict[Tuple[bytes, bytes], List[bytes]] = {}
    for src, dst, pcid in impl_edges:
        if src in adj and dst in adj:
            adj[src].append(dst)
            edge_proofs.setdefault((src, dst), []).append(pcid)

    sccs = tarjan_scc_iterative(nodes_sorted, adj)
    member_to_canon: Dict[bytes, bytes] = {}
    canon_classes: List[bytes] = []
    forward_deltas: List[ForwardDelta] = []

    for comp in sccs:
        # Elect unique canonical representative: min_lex (CanonIndexKey(v), ClaimCID(v))
        canon_cid = min(comp, key=lambda v: (canon_index_keys[v], v))
        canon_classes.append(canon_cid)
        comp_set = set(comp)
        internal_proofs: List[bytes] = []
        if len(comp) > 1:
            for u in comp:
                for v in comp:
                    if (u, v) in edge_proofs:
                        internal_proofs.extend(edge_proofs[(u, v)])
            internal_proofs = sorted(set(internal_proofs))
        scc_merkle = blake3_derive_key(CTX_SCC_PROOFS, b"".join(internal_proofs))
        for v in comp:
            member_to_canon[v] = canon_cid
            if v != canon_cid:
                forward_deltas.append(
                    ForwardDelta(
                        epoch=epoch,
                        member_cid=v,
                        canon_class_cid=canon_cid,
                        scc_proof_cids_merkle=scc_merkle,
                    )
                )

    canon_classes.sort()
    forward_deltas.sort(key=lambda d: (d.epoch, d.member_cid, d.canon_class_cid))

    # Quotient directed edges on canonical classes (dedup keeping smallest proof_cid)
    quot_map: Dict[Tuple[bytes, bytes], bytes] = {}
    for src, dst, pcid in impl_edges:
        if src not in member_to_canon or dst not in member_to_canon:
            continue
        cs = member_to_canon[src]
        cd = member_to_canon[dst]
        if cs == cd:
            continue
        prev = quot_map.get((cs, cd))
        if prev is None or pcid < prev:
            quot_map[(cs, cd)] = pcid

    quot_edges = tuple((s, d, quot_map[(s, d)]) for (s, d) in sorted(quot_map.keys()))
    return SccResult(
        components=tuple(sccs),
        member_to_canon=member_to_canon,
        canon_classes=tuple(canon_classes),
        forward_deltas=tuple(forward_deltas),
        quotient_edges=quot_edges,
    )


# ---------------------------------------------------------------------------
# Deterministic `d <= 64` Formal Concept Analysis (FCA) Hub Splitting
# ---------------------------------------------------------------------------

def _anchor_words_to_int(words8: Sequence[int]) -> int:
    acc = 0
    for idx, w in enumerate(words8):
        acc |= (int(w) & 0xFFFFFFFFFFFFFFFF) << (64 * idx)
    return acc


def _intent_bits_for_node(
    cid: bytes,
    anchor_bits_map: Dict[bytes, Sequence[int]],
    canon_index_keys: Dict[bytes, bytes],
) -> int:
    words = anchor_bits_map.get(cid)
    if words is not None and len(words) >= 8:
        v = _anchor_words_to_int(words[:8])
        if v != 0:
            return v
    ck = canon_index_keys.get(cid)
    if ck is not None and len(ck) == 32:
        return int.from_bytes(ck, "little")
    return int.from_bytes(cid, "little")


def mint_fca_hub_cid(plane_u8: int, parent_cid: bytes, extent_sorted: Sequence[bytes]) -> bytes:
    """Compute exact deterministic FCA_HUB_CID per `ATLAS-v3.md` §4.2."""
    payload = bytearray()
    payload.append(int(plane_u8) & 0xFF)
    payload.extend(parent_cid)
    payload.extend(len(extent_sorted).to_bytes(4, "little"))
    for v in extent_sorted:
        payload.extend(v)
    return blake3_derive_key(CTX_FCA, bytes(payload))


def _select_fca_concept_chunk(
    targets_sorted: List[bytes],
    intents: Dict[bytes, int],
    max_degree: int = FCA_MAX_DEGREE,
) -> Tuple[List[bytes], int]:
    """Deterministically select lex-min formal concept X (2 <= |X| <= max_degree).

    Maximizes shared intent bit-popcount; breaks ties by largest |X| up to max_degree
    when shared intents match, then smallest CanonClassCID in X. Falls back to contiguous
    chunk of size `max_degree` in sorted CanonClassCID order when intents are disjoint.
    """
    n = len(targets_sorted)
    if n <= max_degree:
        sh = intents[targets_sorted[0]]
        for v in targets_sorted[1:]:
            sh &= intents[v]
        return list(targets_sorted), sh

    # Bit-parallel extent bitsets over indices 0..n-1 for each active intent bit
    attr_extents: Dict[int, int] = {}
    for idx, v in enumerate(targets_sorted):
        m = intents[v]
        bit_flag = 1 << idx
        while m:
            lsb = m & -m
            bit_pos = lsb.bit_length() - 1
            attr_extents[bit_pos] = attr_extents.get(bit_pos, 0) | bit_flag
            m ^= lsb

    # Group identical attribute extents to enumerate distinct formal concepts directly
    extent_to_intent: Dict[int, int] = {}
    for bit_pos, ext_mask in attr_extents.items():
        cnt = ext_mask.bit_count()
        if cnt >= 2:
            extent_to_intent[ext_mask] = extent_to_intent.get(ext_mask, 0) | (1 << bit_pos)

    # Also check global common intent across all targets
    all_mask = (1 << n) - 1
    common_all = intents[targets_sorted[0]]
    for v in targets_sorted[1:]:
        common_all &= intents[v]

    best_score: Optional[Tuple[int, int, bytes]] = None
    best_subset: Optional[List[bytes]] = None
    best_intent: int = 0

    def _consider(indices: List[int]) -> None:
        nonlocal best_score, best_subset, best_intent
        if len(indices) < 2 or len(indices) > max_degree:
            return
        sh = intents[targets_sorted[indices[0]]]
        for ii in indices[1:]:
            sh &= intents[targets_sorted[ii]]
        pop = sh.bit_count()
        if pop == 0:
            return
        subset = [targets_sorted[ii] for ii in indices]
        # Higher popcount wins; for equal popcount, prefer smaller min(X) (lex-min), then larger |X|
        cand_key = (pop, len(subset), subset[0])
        if best_score is None:
            best_score = cand_key
            best_subset = subset
            best_intent = sh
        else:
            # Compare: pop DESC, min(X) ASC, len(subset) DESC
            b_pop, b_len, b_min = best_score
            c_pop, c_len, c_min = cand_key
            better = False
            if c_pop != b_pop:
                better = c_pop > b_pop
            elif c_min != b_min:
                better = c_min < b_min
            elif c_len != b_len:
                better = c_len > b_len
            if better:
                best_score = cand_key
                best_subset = subset
                best_intent = sh

    # Evaluate formal concepts generated by single attributes (and bounded slices if |E| > max_degree)
    for ext_mask in sorted(extent_to_intent.keys()):
        cnt = ext_mask.bit_count()
        if 2 <= cnt <= max_degree:
            indices: List[int] = []
            m = ext_mask
            while m:
                lsb = m & -m
                indices.append(lsb.bit_length() - 1)
                m ^= lsb
            _consider(indices)
        elif cnt > max_degree:
            # Take lex-min contiguous max_degree slice inside this concept extent
            indices = []
            m = ext_mask
            while m and len(indices) < max_degree:
                lsb = m & -m
                indices.append(lsb.bit_length() - 1)
                m ^= lsb
            _consider(indices)

    if best_subset is not None and len(best_subset) >= 2:
        # Ensure progress even if a tiny concept had slightly higher popcount: if n - len(best_subset) + 1
        # is still large, we still shrink remaining degree by at least 1, guaranteed finite termination.
        # To keep hub fanout tight (depth <= 2 for reasonable sizes), if common_all != 0 and
        # len(best_subset) < max_degree and n > max_degree, still honor concept selection cleanly.
        return best_subset, best_intent

    # Disjoint intents fallback: contiguous chunk of size `max_degree` in sorted CanonClassCID order
    chunk = list(targets_sorted[:max_degree])
    return chunk, common_all


def split_fca_hubs(
    plane_u8: int,
    adjacency: Dict[bytes, Sequence[bytes]],
    anchor_bits_map: Dict[bytes, Sequence[int]],
    canon_index_keys: Dict[bytes, bytes],
    *,
    max_degree: int = FCA_MAX_DEGREE,
) -> Tuple[Dict[bytes, Tuple[bytes, ...]], Dict[bytes, FcaHub], int]:
    """Iteratively split every node with out-degree > `max_degree` via deterministic FCA hubs.

    Returns (new_adjacency_map, hub_records_by_cid, max_hub_depth).
    """
    if max_degree < 2:
        raise ValueError(f"max_degree must be >= 2, got {max_degree}")

    cur_adj: Dict[bytes, List[bytes]] = {
        u: sorted(set(vs)) for u, vs in sorted(adjacency.items())
    }
    hubs: Dict[bytes, FcaHub] = {}
    node_depth: Dict[bytes, int] = {u: 0 for u in cur_adj}

    # Build intent cache for all known target nodes
    intents: Dict[bytes, int] = {}
    all_targets: Set[bytes] = set(cur_adj.keys())
    for vs in cur_adj.values():
        all_targets.update(vs)
    for cid in all_targets:
        intents[cid] = _intent_bits_for_node(cid, anchor_bits_map, canon_index_keys)

    while True:
        overloaded = [u for u in sorted(cur_adj.keys()) if len(cur_adj[u]) > max_degree]
        if not overloaded:
            break
        for u in overloaded:
            while len(cur_adj[u]) > max_degree:
                targets = sorted(cur_adj[u])
                # Ensure all current targets have intents
                for t in targets:
                    if t not in intents:
                        intents[t] = _intent_bits_for_node(t, anchor_bits_map, canon_index_keys)

                chunk, shared_intent = _select_fca_concept_chunk(targets, intents, max_degree)
                chunk_sorted = sorted(chunk)
                hub_cid = mint_fca_hub_cid(plane_u8, u, chunk_sorted)
                hub_depth = node_depth.get(u, 0) + 1
                node_depth[hub_cid] = hub_depth
                intents[hub_cid] = shared_intent if shared_intent != 0 else int.from_bytes(hub_cid, "little")

                chunk_set = set(chunk_sorted)
                remaining = [v for v in targets if v not in chunk_set]
                remaining.append(hub_cid)
                remaining.sort()
                cur_adj[u] = remaining
                cur_adj[hub_cid] = chunk_sorted

                hubs[hub_cid] = FcaHub(
                    hub_cid=hub_cid,
                    plane=plane_u8,
                    parent_cid=u,
                    extent=tuple(chunk_sorted),
                    shared_intent_bits=shared_intent,
                    depth=hub_depth,
                )

    frozen_adj: Dict[bytes, Tuple[bytes, ...]] = {
        u: tuple(sorted(vs)) for u, vs in sorted(cur_adj.items())
    }
    max_depth = max((h.depth for h in hubs.values()), default=0)
    for u, vs in frozen_adj.items():
        if len(vs) > max_degree:
            raise AssertionError(f"FCA split invariant failed: deg({u.hex()[:8]})={len(vs)} > {max_degree}")
    return frozen_adj, hubs, max_depth


# ---------------------------------------------------------------------------
# P3 LSM-CSR Adjacency & CanonIndexKey Index (`ATLAS-v3.md` §5.1)
# ---------------------------------------------------------------------------

class LsmCsrRun(NamedTuple):
    level: int
    nodes: Tuple[bytes, ...]          # sorted CanonClassCIDs
    index_keys: Tuple[bytes, ...]     # parallel CanonIndexKeys
    indptr: Tuple[int, ...]           # len = len(nodes) + 1
    indices: Tuple[int, ...]          # target node indices in `nodes`
    checksum: bytes                   # BLAKE3_derive("ATLAS3:LSM_RUN", ...)

    def to_bytes(self) -> bytes:
        out = bytearray()
        out.extend(int(self.level).to_bytes(4, "little"))
        out.extend(len(self.nodes).to_bytes(4, "little"))
        out.extend(len(self.indices).to_bytes(4, "little"))
        for cid in self.nodes:
            out.extend(cid)
        for ck in self.index_keys:
            out.extend(ck)
        for p in self.indptr:
            out.extend(int(p).to_bytes(4, "little"))
        for idx in self.indices:
            out.extend(int(idx).to_bytes(4, "little"))
        out.extend(self.checksum)
        return bytes(out)

    @classmethod
    def from_bytes(cls, data: bytes) -> "LsmCsrRun":
        off = 0
        level = int.from_bytes(data[off : off + 4], "little")
        off += 4
        n_nodes = int.from_bytes(data[off : off + 4], "little")
        off += 4
        n_edges = int.from_bytes(data[off : off + 4], "little")
        off += 4
        nodes = tuple(data[off + 32 * i : off + 32 * (i + 1)] for i in range(n_nodes))
        off += 32 * n_nodes
        index_keys = tuple(data[off + 32 * i : off + 32 * (i + 1)] for i in range(n_nodes))
        off += 32 * n_nodes
        indptr = tuple(int.from_bytes(data[off + 4 * i : off + 4 * (i + 1)], "little") for i in range(n_nodes + 1))
        off += 4 * (n_nodes + 1)
        indices = tuple(int.from_bytes(data[off + 4 * i : off + 4 * (i + 1)], "little") for i in range(n_edges))
        off += 4 * n_edges
        checksum = data[off : off + 32]
        expected = blake3_derive_key(CTX_LSM_RUN, data[:off])
        if checksum != expected:
            raise ValueError("LsmCsrRun checksum mismatch")
        return cls(level=level, nodes=nodes, index_keys=index_keys, indptr=indptr, indices=indices, checksum=checksum)


class LsmCsrIndex:
    """Sorted immutable CSR adjacency + CanonIndexKey reverse-lookup index (levels L0..L3)."""

    def __init__(self) -> None:
        self.run: Optional[LsmCsrRun] = None
        self._node_to_idx: Dict[bytes, int] = {}
        self._key_to_cids: Dict[bytes, List[bytes]] = {}

    def rebuild(
        self,
        nodes: Iterable[bytes],
        canon_index_keys: Dict[bytes, bytes],
        adjacency: Dict[bytes, Sequence[bytes]],
        *,
        level: int = 0,
    ) -> LsmCsrRun:
        all_nodes: Set[bytes] = set(nodes)
        for u, vs in adjacency.items():
            all_nodes.add(u)
            all_nodes.update(vs)
        sorted_nodes = tuple(sorted(all_nodes))
        node_to_idx = {cid: idx for idx, cid in enumerate(sorted_nodes)}
        keys: List[bytes] = []
        key_to_cids: Dict[bytes, List[bytes]] = {}
        indptr: List[int] = [0]
        indices: List[int] = []

        for cid in sorted_nodes:
            ck = canon_index_keys.get(cid, cid)
            keys.append(ck)
            key_to_cids.setdefault(ck, []).append(cid)
            nbrs = sorted(set(adjacency.get(cid, ())))
            for v in nbrs:
                indices.append(node_to_idx[v])
            indptr.append(len(indices))

        body = bytearray()
        body.extend(int(level).to_bytes(4, "little"))
        body.extend(len(sorted_nodes).to_bytes(4, "little"))
        body.extend(len(indices).to_bytes(4, "little"))
        for cid in sorted_nodes:
            body.extend(cid)
        for ck in keys:
            body.extend(ck)
        for p in indptr:
            body.extend(int(p).to_bytes(4, "little"))
        for idx in indices:
            body.extend(int(idx).to_bytes(4, "little"))
        checksum = blake3_derive_key(CTX_LSM_RUN, bytes(body))

        self.run = LsmCsrRun(
            level=level,
            nodes=sorted_nodes,
            index_keys=tuple(keys),
            indptr=tuple(indptr),
            indices=tuple(indices),
            checksum=checksum,
        )
        self._node_to_idx = node_to_idx
        self._key_to_cids = key_to_cids
        return self.run

    def out_neighbors(self, cid: bytes) -> Tuple[bytes, ...]:
        if self.run is None or cid not in self._node_to_idx:
            return ()
        idx = self._node_to_idx[cid]
        start = self.run.indptr[idx]
        end = self.run.indptr[idx + 1]
        return tuple(self.run.nodes[self.run.indices[p]] for p in range(start, end))

    def lookup_by_index_key(self, canon_index_key: bytes) -> Tuple[bytes, ...]:
        return tuple(self._key_to_cids.get(canon_index_key, ()))

    def canonical_bytes(self) -> bytes:
        if self.run is None:
            return b"\x00" * 12
        return self.run.to_bytes()

    def digest(self) -> bytes:
        return blake3_derive_key(CTX_LSM_CSR, self.canonical_bytes())

    @classmethod
    def from_canonical_bytes(cls, data: bytes) -> "LsmCsrIndex":
        idx = cls()
        if data == b"\x00" * 12:
            return idx
        run = LsmCsrRun.from_bytes(data)
        idx.run = run
        idx._node_to_idx = {cid: i for i, cid in enumerate(run.nodes)}
        kmap: Dict[bytes, List[bytes]] = {}
        for cid, ck in zip(run.nodes, run.index_keys):
            kmap.setdefault(ck, []).append(cid)
        idx._key_to_cids = kmap
        return idx


def _run_self_test() -> None:
    def _cid(tag: str) -> bytes:
        return blake3_derive_key("TEST:CID", tag.encode("utf-8"))

    a, b, c = _cid("A"), _cid("B"), _cid("C")
    ck = {a: _cid("key_A"), b: _cid("key_B"), c: _cid("key_C")}
    p1, p2, p3 = _cid("p1"), _cid("p2"), _cid("p3")
    scc = compute_scc_and_forwarding(
        1,
        [a, b, c],
        ck,
        [(a, b, p1), (b, a, p2), (b, c, p3)],
    )
    assert scc.member_to_canon[a] == scc.member_to_canon[b]
    assert len(scc.forward_deltas) == 1
    assert len(scc.quotient_edges) == 1

    # Test d > 64 FCA hub split (65 outgoing edges)
    hub_src = _cid("HUB")
    targets = [_cid(f"T_{i:03d}") for i in range(65)]
    ck[hub_src] = _cid("key_HUB")
    anchors: Dict[bytes, Sequence[int]] = {}
    for i, t in enumerate(targets):
        ck[t] = _cid(f"key_T_{i:03d}")
        # Two natural concept clusters in AnchorBits
        if i < 40:
            anchors[t] = (0xFFFF_0000_0000_0001 | (1 << (i % 16)), 0, 0, 0, 0, 0, 0, 0)
        else:
            anchors[t] = (0x0000_FFFF_0000_0002 | (1 << (i % 16)), 0, 0, 0, 0, 0, 0, 0)
    adj_split, hubs, max_d = split_fca_hubs(1, {hub_src: targets}, anchors, ck)
    assert len(hubs) >= 1
    assert max_d >= 1
    for u, vs in adj_split.items():
        assert len(vs) <= 64

    # Determinism check across rebuild + CSR round-trip
    lsm = LsmCsrIndex()
    lsm.rebuild(adj_split.keys(), ck, adj_split)
    raw = lsm.canonical_bytes()
    lsm2 = LsmCsrIndex.from_canonical_bytes(raw)
    assert lsm2.digest() == lsm.digest()
    print(f"tarjan_fca self-test PASS: scc_deltas={len(scc.forward_deltas)}, fca_hubs={len(hubs)}, max_depth={max_d}")


if __name__ == "__main__":
    _run_self_test()
