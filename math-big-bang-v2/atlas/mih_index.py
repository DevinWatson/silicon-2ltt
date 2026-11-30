"""Pure-integer 16 x 64b Multi-Index Hashing (MIH) Query-by-Object Index over 1024b SemSig-v3.

Implements `spec/ATLAS-v3.md` §5.2:
  * 1024-bit `SemSig-v3` partitioned into 16 64-bit bands:
      - Bands 0..7  (512 b): Immutable `AnchorBits = L0 || L2` (`anchor_probe_cid`)
      - Bands 8..15 (512 b): Append-only `DynamicBits = L1 || L3` (`dynamic_probe_cid`)
  * Bit-exact 16-band inverted slice buckets (`16 x 4 = 64` 16-bit slice tables) +
    exact bit-parallel inverted bitsets for `exact_bit_subset(Row(O), Req(T))` queries
    (gated on `popcount(Req(T)) >= 64` when requested) and exact Hamming-radius lookup.
  * Zero floating-point distances, zero cosine similarity, zero approximate recall drops.

Strictly ZERO floats; pure-integer Cert-Plane compliant.
"""

from __future__ import annotations

import sys
from pathlib import Path
from typing import Callable, Dict, List, Optional, Sequence, Set, Tuple

_REPO_ROOT = Path(__file__).resolve().parent.parent
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from gpu_runtime import blake3_derive_key  # noqa: E402

NUM_BANDS: int = 16
BITS_PER_BAND: int = 64
TOTAL_BITS: int = 1024
SLICES_PER_BAND: int = 4  # 4 x 16-bit sub-slices per 64-bit band
NUM_SLICES: int = NUM_BANDS * SLICES_PER_BAND  # 64
MASK64: int = 0xFFFFFFFFFFFFFFFF
MASK16: int = 0xFFFF
CTX_MIH: str = "ATLAS3:MIH"


def normalize_semsig(words16: Sequence[int]) -> Tuple[int, ...]:
    """Validate and mask a 16-word (1024-bit) SemSig-v3 vector."""
    if len(words16) != NUM_BANDS:
        raise ValueError(f"SemSig-v3 requires exactly {NUM_BANDS} u64 words, got {len(words16)}")
    return tuple(int(w) & MASK64 for w in words16)


def semsig_popcount(words16: Sequence[int]) -> int:
    """Exact integer popcount of a 1024-bit SemSig-v3 vector."""
    total = 0
    for w in words16:
        total += (int(w) & MASK64).bit_count()
    return total


def semsig_hamming_dist(a16: Sequence[int], b16: Sequence[int]) -> int:
    """Exact integer Hamming distance between two 1024-bit SemSig-v3 vectors."""
    dist = 0
    for i in range(NUM_BANDS):
        dist += ((int(a16[i]) ^ int(b16[i])) & MASK64).bit_count()
    return dist


def exact_bit_subset(row16: Sequence[int], req16: Sequence[int]) -> bool:
    """Bit-exact subset predicate: for all b in 0..15, (Row[b] & Req[b]) == Req[b]."""
    for b in range(NUM_BANDS):
        rb = int(req16[b]) & MASK64
        if (int(row16[b]) & rb) != rb:
            return False
    return True


def fold_anchor_lsh64(anchor_words8: Sequence[int]) -> int:
    """Deterministic 64-bit locality summary folded from AnchorBits[0..511] for Z4 records."""
    if len(anchor_words8) < 8:
        raise ValueError("fold_anchor_lsh64 requires >= 8 u64 words")
    acc = 0
    for i in range(8):
        w = int(anchor_words8[i]) & MASK64
        rot = (i * 7) & 63
        rw = ((w << rot) | (w >> (64 - rot))) & MASK64 if rot > 0 else w
        acc ^= rw
    return acc & MASK64


def semsig_to_bytes(words16: Sequence[int]) -> bytes:
    w = normalize_semsig(words16)
    return b"".join(x.to_bytes(8, "little") for x in w)


def bytes_to_semsig(raw: bytes) -> Tuple[int, ...]:
    if len(raw) != 128:
        raise ValueError(f"SemSig-v3 bytes must be 128 B, got {len(raw)}")
    return tuple(int.from_bytes(raw[8 * i : 8 * (i + 1)], "little") for i in range(NUM_BANDS))


def semsig_to_hex_pair(words16: Sequence[int]) -> Tuple[str, str]:
    """Return (anchor_bits_hex[128 chars], dynamic_bits_hex[128 chars])."""
    raw = semsig_to_bytes(words16)
    return raw[:64].hex(), raw[64:128].hex()


class MihIndex16x64:
    """Pure-integer 16 x 64b Multi-Index Hashing (MIH) index over 1024-bit SemSig-v3."""

    def __init__(
        self,
        anchor_probe_cid: Optional[bytes] = None,
        dynamic_probe_cid: Optional[bytes] = None,
    ) -> None:
        self.anchor_probe_cid: bytes = (
            anchor_probe_cid
            if anchor_probe_cid is not None
            else blake3_derive_key("SG3:ANCHOR", b"DEFAULT_ANCHOR_PROBE_V3")
        )
        self.dynamic_probe_cid: bytes = (
            dynamic_probe_cid
            if dynamic_probe_cid is not None
            else blake3_derive_key("SG3:DYNAMIC", b"DEFAULT_DYNAMIC_PROBE_V3")
        )
        # Authoritative map: cid (32B) -> 16-word SemSig-v3
        self._rows: Dict[bytes, Tuple[int, ...]] = {}
        # 16 exact 64-bit band tables: band_idx -> {u64_val: set(cid)}
        self._band_buckets: List[Dict[int, Set[bytes]]] = [{} for _ in range(NUM_BANDS)]
        # 64 exact 16-bit sub-slice tables: slice_idx -> {u16_val: set(cid)}
        self._slice_buckets: List[Dict[int, Set[bytes]]] = [{} for _ in range(NUM_SLICES)]
        # Exact per-bit inverted sets (lazy-maintained via integer IDs for fast bitset AND)
        self._cid_to_slot: Dict[bytes, int] = {}
        self._slot_to_cid: List[Optional[bytes]] = []
        self._bit_postings: List[int] = [0] * TOTAL_BITS
        self._active_slot_mask: int = 0

    def __len__(self) -> int:
        return len(self._rows)

    def contains(self, cid: bytes) -> bool:
        return cid in self._rows

    def get(self, cid: bytes) -> Optional[Tuple[int, ...]]:
        return self._rows.get(cid)

    def insert(self, cid: bytes, words16: Sequence[int]) -> None:
        """Insert or update `cid -> words16` across all 16x64b bands, 64x16b slices & bit postings."""
        if len(cid) != 32:
            raise ValueError(f"MIH cid must be 32 B, got {len(cid)}")
        w = normalize_semsig(words16)
        if cid in self._rows:
            if self._rows[cid] == w:
                return
            self.remove(cid)

        slot = len(self._slot_to_cid)
        self._slot_to_cid.append(cid)
        self._cid_to_slot[cid] = slot
        self._rows[cid] = w
        slot_bit = 1 << slot
        self._active_slot_mask |= slot_bit

        for b in range(NUM_BANDS):
            wb = w[b]
            self._band_buckets[b].setdefault(wb, set()).add(cid)
            base_slice = b * SLICES_PER_BAND
            for s in range(SLICES_PER_BAND):
                sv = (wb >> (16 * s)) & MASK16
                self._slice_buckets[base_slice + s].setdefault(sv, set()).add(cid)
            # Update per-bit inverted bitsets for nonzero bits
            m = wb
            bit_base = b * BITS_PER_BAND
            while m:
                lsb = m & -m
                bp = lsb.bit_length() - 1
                self._bit_postings[bit_base + bp] |= slot_bit
                m ^= lsb

    def remove(self, cid: bytes) -> bool:
        """Remove `cid` completely leaving zero ghost postings."""
        prev = self._rows.pop(cid, None)
        if prev is None:
            return False
        slot = self._cid_to_slot.pop(cid)
        self._slot_to_cid[slot] = None
        clear_mask = ~(1 << slot)
        self._active_slot_mask &= clear_mask

        for b in range(NUM_BANDS):
            wb = prev[b]
            bset = self._band_buckets[b].get(wb)
            if bset is not None:
                bset.discard(cid)
                if not bset:
                    del self._band_buckets[b][wb]
            base_slice = b * SLICES_PER_BAND
            for s in range(SLICES_PER_BAND):
                sv = (wb >> (16 * s)) & MASK16
                sset = self._slice_buckets[base_slice + s].get(sv)
                if sset is not None:
                    sset.discard(cid)
                    if not sset:
                        del self._slice_buckets[base_slice + s][sv]
            m = wb
            bit_base = b * BITS_PER_BAND
            while m:
                lsb = m & -m
                bp = lsb.bit_length() - 1
                self._bit_postings[bit_base + bp] &= clear_mask
                m ^= lsb
        return True

    def query_by_object_subset(
        self,
        req16: Sequence[int],
        *,
        min_sat_popcount: int = 64,
        verifier_fn: Optional[Callable[[bytes], bool]] = None,
    ) -> List[bytes]:
        """Bit-exact Query-by-Object subset search: `(Row(O) & Req) == Req` across all 16 words.

        Enforces `popcount(Req) >= min_sat_popcount` gate and optional exact finite-model
        `verifier_fn(cid)` confirmation. Returns sorted matching CIDs.
        """
        req = normalize_semsig(req16)
        if semsig_popcount(req) < min_sat_popcount:
            return []

        cand_mask = self._active_slot_mask
        if cand_mask == 0:
            return []

        # Intersect inverted bitsets for every set bit in Req
        for b in range(NUM_BANDS):
            m = req[b]
            bit_base = b * BITS_PER_BAND
            while m:
                lsb = m & -m
                bp = lsb.bit_length() - 1
                cand_mask &= self._bit_postings[bit_base + bp]
                if cand_mask == 0:
                    return []
                m ^= lsb

        hits: List[bytes] = []
        m = cand_mask
        while m:
            lsb = m & -m
            slot = lsb.bit_length() - 1
            m ^= lsb
            cid = self._slot_to_cid[slot]
            if cid is None:
                continue
            row = self._rows[cid]
            if exact_bit_subset(row, req):
                if verifier_fn is None or verifier_fn(cid):
                    hits.append(cid)
        hits.sort()
        return hits

    def query_hamming_radius(self, query16: Sequence[int], max_dist: int) -> List[Tuple[int, bytes]]:
        """Exact pigeonhole 16x64b / 64x16b MIH Hamming-radius search (100% exact recall)."""
        if max_dist < 0:
            return []
        q = normalize_semsig(query16)
        cands: Set[bytes] = set()
        if max_dist < NUM_BANDS:
            # Pigeonhole over 16 x 64b bands: at least one band must match bit-identically
            for b in range(NUM_BANDS):
                hits = self._band_buckets[b].get(q[b])
                if hits:
                    cands.update(hits)
        elif max_dist < NUM_SLICES:
            # Pigeonhole over 64 x 16b sub-slices: at least one 16-bit slice matches identically
            for b in range(NUM_BANDS):
                qb = q[b]
                base_s = b * SLICES_PER_BAND
                for s in range(SLICES_PER_BAND):
                    sv = (qb >> (16 * s)) & MASK16
                    hits = self._slice_buckets[base_s + s].get(sv)
                    if hits:
                        cands.update(hits)
        else:
            cands = set(self._rows.keys())

        results: List[Tuple[int, bytes]] = []
        for cid in cands:
            d = semsig_hamming_dist(self._rows[cid], q)
            if d <= max_dist:
                results.append((d, cid))
        results.sort(key=lambda pair: (pair[0], pair[1]))
        return results

    def canonical_bytes(self) -> bytes:
        """Deterministic canonical serialization (independent of insertion/removal history)."""
        out = bytearray()
        out.extend(b"MIH3")
        out.extend(self.anchor_probe_cid)
        out.extend(self.dynamic_probe_cid)
        cids_sorted = sorted(self._rows.keys())
        out.extend(len(cids_sorted).to_bytes(4, "little"))
        for cid in cids_sorted:
            out.extend(cid)
            out.extend(semsig_to_bytes(self._rows[cid]))
        return bytes(out)

    def digest(self) -> bytes:
        return blake3_derive_key(CTX_MIH, self.canonical_bytes())

    @classmethod
    def from_canonical_bytes(cls, data: bytes) -> "MihIndex16x64":
        if len(data) < 72 or data[:4] != b"MIH3":
            raise ValueError("Invalid MIH3 canonical blob")
        anchor_cid = data[4:36]
        dynamic_cid = data[36:68]
        count = int.from_bytes(data[68:72], "little")
        expected_len = 72 + count * 160
        if len(data) != expected_len:
            raise ValueError(f"MIH3 blob len {len(data)} != expected {expected_len}")
        idx = cls(anchor_probe_cid=anchor_cid, dynamic_probe_cid=dynamic_cid)
        off = 72
        for _ in range(count):
            cid = data[off : off + 32]
            words = bytes_to_semsig(data[off + 32 : off + 160])
            idx.insert(cid, words)
            off += 160
        return idx


def _run_self_test() -> None:
    idx = MihIndex16x64()
    c1 = blake3_derive_key("TEST:MIH", b"obj1")
    c2 = blake3_derive_key("TEST:MIH", b"obj2")
    c3 = blake3_derive_key("TEST:MIH", b"obj3")
    w1 = tuple(0xFFFF_FFFF_0000_FFFF if i < 8 else 0xAAAA_AAAA_AAAA_AAAA for i in range(16))
    w2 = tuple(0xFFFF_FFFF_0000_FFFE if i == 0 else w1[i] for i in range(16))
    w3 = tuple(0x0000_0000_FFFF_0000 for _ in range(16))
    idx.insert(c1, w1)
    idx.insert(c2, w2)
    idx.insert(c3, w3)

    # Subset query with popcount >= 64
    req = tuple(0x00FF_0000_0000_0001 if i < 8 else 0 for i in range(16))
    assert semsig_popcount(req) == 72
    hits = idx.query_by_object_subset(req, min_sat_popcount=64)
    assert hits == [c1], f"expected [c1], got {hits}"

    # Low popcount (< 64) gated out
    req_low = tuple(1 if i == 0 else 0 for i in range(16))
    assert idx.query_by_object_subset(req_low, min_sat_popcount=64) == []

    # Hamming radius 1 finds both c1 (dist 0) and c2 (dist 1)
    h1 = idx.query_hamming_radius(w1, 1)
    assert h1 == [(0, c1), (1, c2)]

    # Remove c2 leaves zero ghost postings
    assert idx.remove(c2)
    assert idx.query_hamming_radius(w1, 1) == [(0, c1)]

    # Round-trip serialization
    raw = idx.canonical_bytes()
    idx2 = MihIndex16x64.from_canonical_bytes(raw)
    assert idx2.digest() == idx.digest()
    print(f"mih_index self-test PASS: digest={idx.digest().hex()[:16]}...")


if __name__ == "__main__":
    _run_self_test()
