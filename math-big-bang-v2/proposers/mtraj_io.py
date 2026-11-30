"""Fixed-Width 128 B `.mtraj` Trajectory Index & `.mpay` Shard Writer/Reader (`MTRAJ-v1.md`).

Implements `spec/MTRAJ-v1.md` byte-for-byte:
  * Storage root strictly outside repo: `E:\\math-big-bang-v2\\mtraj\\` (configurable).
  * 128 B `.mtraj` file header (`<8sIIQQQIIQ72s`, magic `b"MTRJ\\x01\\x00\\x00\\x00"`).
  * 128 B `.mtraj` records (`<QQII32s32sQIIiHBBQQ`, `record_mac64 = BLAKE3_u64("SG3:MTRAJ", bytes[0..120])`).
  * `.mpay` negative-action payload frames (`<4sIIHBB`, magic `b"MPY1"` + payload + `u64`
    `BLAKE3_u64("SG3:MPAY", hdr+payload)`) with shard rotation and exact integer disk quota.
  * Offline Ring-2 / Atlas `DeltaMDL` joiner updating `delta_mdl_q10`, `DELTA_MDL_JOINED`,
    and recomputing `record_mac64`.

Strictly ZERO floats; NEVER imports `proposers.train` or `atlas.posthoc_tags`.
"""

from __future__ import annotations

import json
import os
import struct
import sys
from pathlib import Path
from typing import Any, Dict, List, NamedTuple, Optional, Sequence, Tuple

_REPO_ROOT = Path(__file__).resolve().parent.parent
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from gpu_runtime import blake3_hash, blake3_u64  # noqa: E402

DEFAULT_MTRAJ_DIR = Path(r"E:\math-big-bang-v2\mtraj")

MTRAJ_MAGIC: bytes = b"MTRJ\x01\x00\x00\x00"
MTRAJ_VERSION: int = 1
MTRAJ_HEADER_SIZE: int = 128
MTRAJ_RECORD_SIZE: int = 128
MTRAJ_HEADER_FMT: str = "<8sIIQQQIIQ72s"
MTRAJ_RECORD_FMT: str = "<QQII32s32sQIIiHBBQQ"

MPAY_MAGIC: bytes = b"MPY1"
MPAY_HDR_FMT: str = "<4sIIHBB"
MPAY_HDR_SIZE: int = 16
MPAY_TRAILER_SIZE: int = 8
MPAY_NO_OFFSET: int = 0xFFFFFFFFFFFFFFFF

DEFAULT_QUOTA_BYTES: int = 17_179_869_184  # 16 GiB
DEFAULT_SHARD_ROTATE_BYTES: int = 67_108_864  # 64 MiB

CTX_MTRAJ: str = "SG3:MTRAJ"
CTX_MPAY: str = "SG3:MPAY"

# `action_outcome` codes (`MTRAJ-v1.md` §3.1)
OUTCOME_REJECT_GEN: int = 0
OUTCOME_REJECT_GPSYNC: int = 1
OUTCOME_REJECT_EGRAPH: int = 2
OUTCOME_REJECT_MODEL_LT2: int = 3
OUTCOME_REJECT_RING2: int = 4
OUTCOME_ADMIT_ARCHIVE_S: int = 5
OUTCOME_ADMIT_ARCHIVE_T: int = 6
OUTCOME_ADMIT_ARCHIVE_P: int = 7
OUTCOME_ADMIT_ALIEN_NOVEL: int = 8

NEGATIVE_OUTCOMES = frozenset({
    OUTCOME_REJECT_GEN,
    OUTCOME_REJECT_GPSYNC,
    OUTCOME_REJECT_EGRAPH,
    OUTCOME_REJECT_MODEL_LT2,
    OUTCOME_REJECT_RING2,
})

FLAG_NEGATIVE_ACTION: int = 1 << 0
FLAG_DELTA_MDL_JOINED: int = 1 << 1
FLAG_MPAY_ZSTD: int = 1 << 2


class MtrajHeader(NamedTuple):
    version: int
    record_size: int
    seed_u64: int
    epoch_start: int
    record_count: int
    shard_id: int
    compression_kind: int
    quota_bytes: int

    def pack(self) -> bytes:
        raw = struct.pack(
            "<8sIIQQQIIQ72s",
            MTRAJ_MAGIC,
            int(self.version),
            int(self.record_size),
            int(self.seed_u64) & 0xFFFFFFFFFFFFFFFF,
            int(self.epoch_start) & 0xFFFFFFFFFFFFFFFF,
            int(self.record_count) & 0xFFFFFFFFFFFFFFFF,
            int(self.shard_id) & 0xFFFFFFFF,
            int(self.compression_kind) & 0xFFFFFFFF,
            int(self.quota_bytes) & 0xFFFFFFFFFFFFFFFF,
            b"\x00" * 72,
        )
        assert len(raw) == MTRAJ_HEADER_SIZE
        return raw

    @classmethod
    def unpack(cls, raw: bytes) -> "MtrajHeader":
        if len(raw) != MTRAJ_HEADER_SIZE:
            raise ValueError(f"MtrajHeader must be 128 B, got {len(raw)}")
        magic, ver, rsz, seed, ep, rcnt, sid, ckind, quota, pad = struct.unpack("<8sIIQQQIIQ72s", raw)
        if magic != MTRAJ_MAGIC or ver != MTRAJ_VERSION or rsz != MTRAJ_RECORD_SIZE:
            raise ValueError(f"Bad MtrajHeader magic/version/size: {magic!r}, {ver}, {rsz}")
        if any(b != 0 for b in pad):
            raise ValueError("Non-zero reserved bytes in MtrajHeader")
        return cls(ver, rsz, seed, ep, rcnt, sid, ckind, quota)


class MtrajRecord(NamedTuple):
    traj_seq: int
    seed_u64: int
    epoch: int
    work_id: int
    proposal_batch_cid: bytes
    candidate_cid: bytes
    mpay_offset: int
    mpay_len: int
    mpay_shard_id: int
    delta_mdl_q10: int
    action_outcome: int
    family_id: int
    flags: int
    canon_key: int
    record_mac64: int

    def pack(self) -> bytes:
        body_120 = struct.pack(
            "<QQII32s32sQIIiHBBQ",
            int(self.traj_seq) & 0xFFFFFFFFFFFFFFFF,
            int(self.seed_u64) & 0xFFFFFFFFFFFFFFFF,
            int(self.epoch) & 0xFFFFFFFF,
            int(self.work_id) & 0xFFFFFFFF,
            self.proposal_batch_cid,
            self.candidate_cid,
            int(self.mpay_offset) & 0xFFFFFFFFFFFFFFFF,
            int(self.mpay_len) & 0xFFFFFFFF,
            int(self.mpay_shard_id) & 0xFFFFFFFF,
            int(self.delta_mdl_q10),
            int(self.action_outcome) & 0xFFFF,
            int(self.family_id) & 0xFF,
            int(self.flags) & 0xFF,
            int(self.canon_key) & 0xFFFFFFFFFFFFFFFF,
        )
        assert len(body_120) == 120
        mac = blake3_u64(CTX_MTRAJ, body_120)
        raw = body_120 + mac.to_bytes(8, "little")
        assert len(raw) == MTRAJ_RECORD_SIZE
        return raw

    @classmethod
    def make(
        cls,
        *,
        traj_seq: int,
        seed_u64: int,
        epoch: int,
        work_id: int,
        proposal_batch_cid: bytes,
        candidate_cid: bytes,
        mpay_offset: int,
        mpay_len: int,
        mpay_shard_id: int,
        delta_mdl_q10: int,
        action_outcome: int,
        family_id: int,
        flags: int,
        canon_key: int,
    ) -> "MtrajRecord":
        if len(proposal_batch_cid) != 32 or len(candidate_cid) != 32:
            raise ValueError("CIDs must be 32 bytes")
        body_120 = struct.pack(
            "<QQII32s32sQIIiHBBQ",
            int(traj_seq) & 0xFFFFFFFFFFFFFFFF,
            int(seed_u64) & 0xFFFFFFFFFFFFFFFF,
            int(epoch) & 0xFFFFFFFF,
            int(work_id) & 0xFFFFFFFF,
            proposal_batch_cid,
            candidate_cid,
            int(mpay_offset) & 0xFFFFFFFFFFFFFFFF,
            int(mpay_len) & 0xFFFFFFFF,
            int(mpay_shard_id) & 0xFFFFFFFF,
            int(delta_mdl_q10),
            int(action_outcome) & 0xFFFF,
            int(family_id) & 0xFF,
            int(flags) & 0xFF,
            int(canon_key) & 0xFFFFFFFFFFFFFFFF,
        )
        mac = blake3_u64(CTX_MTRAJ, body_120)
        return cls(
            traj_seq=traj_seq,
            seed_u64=seed_u64,
            epoch=epoch,
            work_id=work_id,
            proposal_batch_cid=proposal_batch_cid,
            candidate_cid=candidate_cid,
            mpay_offset=mpay_offset,
            mpay_len=mpay_len,
            mpay_shard_id=mpay_shard_id,
            delta_mdl_q10=delta_mdl_q10,
            action_outcome=action_outcome,
            family_id=family_id,
            flags=flags,
            canon_key=canon_key,
            record_mac64=mac,
        )

    @classmethod
    def unpack(cls, raw: bytes) -> "MtrajRecord":
        if len(raw) != MTRAJ_RECORD_SIZE:
            raise ValueError(f"MtrajRecord must be 128 B, got {len(raw)}")
        expected_mac = blake3_u64(CTX_MTRAJ, raw[:120])
        vals = struct.unpack("<QQII32s32sQIIiHBBQQ", raw)
        if vals[14] != expected_mac:
            raise ValueError(f"MtrajRecord MAC mismatch: got {vals[14]:016x}, expected {expected_mac:016x}")
        return cls(*vals)


def encode_mpay_frame(work_id: int, action_outcome: int, family_id: int, payload: bytes) -> bytes:
    """Encode `.mpay` frame: 16B header + payload + 8B BLAKE3_u64('SG3:MPAY', hdr+payload)."""
    hdr = struct.pack(
        "<4sIIHBB",
        MPAY_MAGIC,
        len(payload),
        int(work_id) & 0xFFFFFFFF,
        int(action_outcome) & 0xFFFF,
        int(family_id) & 0xFF,
        0,
    )
    mac = blake3_u64(CTX_MPAY, hdr + payload)
    return hdr + payload + mac.to_bytes(8, "little")


def decode_mpay_frame(buf: bytes, offset: int = 0) -> Tuple[int, int, int, bytes, int]:
    """Decode & verify `.mpay` frame at `offset`. Returns (work_id, outcome, family_id, payload, next_off)."""
    if offset + MPAY_HDR_SIZE + MPAY_TRAILER_SIZE > len(buf):
        raise ValueError("Truncated .mpay frame")
    magic, plen, wid, outcome, fam, res = struct.unpack("<4sIIHBB", buf[offset : offset + MPAY_HDR_SIZE])
    if magic != MPAY_MAGIC or res != 0:
        raise ValueError(f"Bad .mpay frame header at offset {offset}")
    pstart = offset + MPAY_HDR_SIZE
    pend = pstart + plen
    tend = pend + MPAY_TRAILER_SIZE
    if tend > len(buf):
        raise ValueError("Truncated .mpay payload/trailer")
    mac = int.from_bytes(buf[pend:tend], "little")
    expected = blake3_u64(CTX_MPAY, buf[offset:pend])
    if mac != expected:
        raise ValueError(f".mpay trailer MAC mismatch at offset {offset}")
    return wid, outcome, fam, buf[pstart:pend], tend


class MtrajShardWriter:
    """Streaming zero-float `.mtraj` + `.mpay` shard writer under strict integer byte quota."""

    def __init__(
        self,
        root_dir: Path = DEFAULT_MTRAJ_DIR,
        *,
        seed_u64: int = 0,
        epoch_start: int = 0,
        traj_id: int = 0,
        quota_bytes: int = DEFAULT_QUOTA_BYTES,
        shard_rotate_bytes: int = DEFAULT_SHARD_ROTATE_BYTES,
    ) -> None:
        self.root_dir = root_dir
        self.seed_u64 = int(seed_u64) & 0xFFFFFFFFFFFFFFFF
        self.epoch_start = int(epoch_start)
        self.traj_id = int(traj_id)
        self.quota_bytes = int(quota_bytes)
        self.shard_rotate_bytes = int(shard_rotate_bytes)

        self.root_dir.mkdir(parents=True, exist_ok=True)
        self.traj_path = self.root_dir.joinpath(f"traj_{self.traj_id:06d}.mtraj")
        self.manifest_path = self.root_dir.joinpath("manifest.json")

        self.shard_id: int = 0
        self.traj_seq: int = 0
        self.records: List[MtrajRecord] = []
        self.closed_shards: List[Dict[str, Any]] = []
        self.pruned_shards: int = 0
        self._active_mpay_path = self._mpay_path(self.shard_id)
        self._active_mpay_size: int = 0
        if self._active_mpay_path.is_file():
            self._active_mpay_path.unlink()

    def _mpay_path(self, sid: int) -> Path:
        return self.root_dir.joinpath(f"shard_{sid:06d}.mpay")

    def _total_dir_bytes(self) -> int:
        total = 0
        for p in self.root_dir.iterdir():
            if p.is_file():
                total += p.stat().st_size
        return total

    def _enforce_quota(self, next_write_bytes: int) -> None:
        while (self._total_dir_bytes() + next_write_bytes) > self.quota_bytes and self.closed_shards:
            oldest = self.closed_shards.pop(0)
            p = self.root_dir.joinpath(oldest["file"])
            if p.is_file():
                p.unlink()
            self.pruned_shards += 1

    def _rotate_mpay_if_needed(self, next_frame_len: int) -> None:
        if self._active_mpay_size > 0 and (self._active_mpay_size + next_frame_len) > self.shard_rotate_bytes:
            raw = self._active_mpay_path.read_bytes()
            self.closed_shards.append(
                {
                    "shard_id": self.shard_id,
                    "file": self._active_mpay_path.name,
                    "bytes": len(raw),
                    "compression_kind": 0,
                    "blake3": blake3_hash(raw).hex(),
                }
            )
            self.shard_id += 1
            self._active_mpay_path = self._mpay_path(self.shard_id)
            self._active_mpay_size = 0

    def append(
        self,
        *,
        epoch: int,
        work_id: int,
        proposal_batch_cid: bytes,
        candidate_cid: bytes,
        action_outcome: int,
        family_id: int,
        canon_key: int,
        payload: bytes = b"",
        delta_mdl_q10: int = 0,
        joined: bool = False,
    ) -> MtrajRecord:
        flags = 0
        if action_outcome in NEGATIVE_OUTCOMES:
            flags |= FLAG_NEGATIVE_ACTION
        if joined:
            flags |= FLAG_DELTA_MDL_JOINED

        mpay_off = MPAY_NO_OFFSET
        mpay_len = 0
        mpay_sid = self.shard_id
        if payload:
            frame = encode_mpay_frame(work_id, action_outcome, family_id, payload)
            self._rotate_mpay_if_needed(len(frame))
            self._enforce_quota(len(frame) + MTRAJ_RECORD_SIZE)
            mpay_off = self._active_mpay_size
            mpay_len = len(payload)
            mpay_sid = self.shard_id
            with open(self._active_mpay_path, "ab") as mf:
                mf.write(frame)
            self._active_mpay_size += len(frame)
        else:
            self._enforce_quota(MTRAJ_RECORD_SIZE)

        rec = MtrajRecord.make(
            traj_seq=self.traj_seq,
            seed_u64=self.seed_u64,
            epoch=epoch,
            work_id=work_id,
            proposal_batch_cid=proposal_batch_cid,
            candidate_cid=candidate_cid,
            mpay_offset=mpay_off,
            mpay_len=mpay_len,
            mpay_shard_id=mpay_sid,
            delta_mdl_q10=delta_mdl_q10,
            action_outcome=action_outcome,
            family_id=family_id,
            flags=flags,
            canon_key=canon_key,
        )
        self.traj_seq += 1
        self.records.append(rec)
        return rec

    def flush(self) -> Dict[str, Any]:
        """Write complete 128 B header + N * 128 B records + strict zero-float manifest.json."""
        hdr = MtrajHeader(
            version=MTRAJ_VERSION,
            record_size=MTRAJ_RECORD_SIZE,
            seed_u64=self.seed_u64,
            epoch_start=self.epoch_start,
            record_count=len(self.records),
            shard_id=self.shard_id,
            compression_kind=0,
            quota_bytes=self.quota_bytes,
        )
        buf = bytearray(hdr.pack())
        for r in self.records:
            buf.extend(r.pack())
        with open(self.traj_path, "wb") as tf:
            tf.write(buf)
            tf.flush()
            os.fsync(tf.fileno())

        total_bytes = self._total_dir_bytes()
        manifest = {
            "schema_version": 1,
            "traj_file": self.traj_path.name,
            "traj_blake3": blake3_hash(bytes(buf)).hex(),
            "record_count": len(self.records),
            "active_shard_id": self.shard_id,
            "active_shard_bytes": self._active_mpay_size,
            "closed_shards": self.closed_shards,
            "pruned_shards": self.pruned_shards,
            "quota_bytes": self.quota_bytes,
            "total_mtraj_bytes": total_bytes,
        }
        self.manifest_path.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        return manifest


def read_mtraj_file(path: Path) -> Tuple[MtrajHeader, List[MtrajRecord]]:
    """Read and MAC-verify a `.mtraj` file (128 B header + N * 128 B records)."""
    raw = path.read_bytes()
    if len(raw) < MTRAJ_HEADER_SIZE:
        raise ValueError(f".mtraj file shorter than 128 B: {len(raw)}")
    hdr = MtrajHeader.unpack(raw[:MTRAJ_HEADER_SIZE])
    expected_len = MTRAJ_HEADER_SIZE + hdr.record_count * MTRAJ_RECORD_SIZE
    if len(raw) != expected_len:
        raise ValueError(f".mtraj byte len {len(raw)} != expected {expected_len}")
    recs: List[MtrajRecord] = []
    off = MTRAJ_HEADER_SIZE
    for _ in range(hdr.record_count):
        recs.append(MtrajRecord.unpack(raw[off : off + MTRAJ_RECORD_SIZE]))
        off += MTRAJ_RECORD_SIZE
    return hdr, recs


def offline_join_delta_mdl(
    in_traj_path: Path,
    out_traj_path: Path,
    admitted_mdl_by_cid: Dict[bytes, int],
    *,
    reject_penalty_q10: int = -128,
) -> Tuple[int, int]:
    """Offline Ring-2 / Atlas `DeltaMDL` joiner (`MTRAJ-v1.md` §4.2)."""
    hdr, recs = read_mtraj_file(in_traj_path)
    joined_recs: List[MtrajRecord] = []
    positive_joined = 0
    negative_joined = 0
    for r in recs:
        if r.candidate_cid in admitted_mdl_by_cid:
            d_mdl = int(admitted_mdl_by_cid[r.candidate_cid])
            positive_joined += 1
        elif (r.flags & FLAG_NEGATIVE_ACTION) != 0:
            d_mdl = int(reject_penalty_q10)
            negative_joined += 1
        else:
            d_mdl = 0
        new_flags = r.flags | FLAG_DELTA_MDL_JOINED
        joined_recs.append(
            MtrajRecord.make(
                traj_seq=r.traj_seq,
                seed_u64=r.seed_u64,
                epoch=r.epoch,
                work_id=r.work_id,
                proposal_batch_cid=r.proposal_batch_cid,
                candidate_cid=r.candidate_cid,
                mpay_offset=r.mpay_offset,
                mpay_len=r.mpay_len,
                mpay_shard_id=r.mpay_shard_id,
                delta_mdl_q10=d_mdl,
                action_outcome=r.action_outcome,
                family_id=r.family_id,
                flags=new_flags,
                canon_key=r.canon_key,
            )
        )
    buf = bytearray(hdr.pack())
    for jr in joined_recs:
        buf.extend(jr.pack())
    out_traj_path.parent.mkdir(parents=True, exist_ok=True)
    out_traj_path.write_bytes(bytes(buf))
    return positive_joined, negative_joined


if __name__ == "__main__":
    import tempfile

    with tempfile.TemporaryDirectory() as td:
        td_p = Path(td)
        w = MtrajShardWriter(td_p, seed_u64=0xACFF8462B46A4094, epoch_start=1, shard_rotate_bytes=128)
        bcid = blake3_hash(b"batch0")
        c1 = blake3_hash(b"cand1")
        c2 = blake3_hash(b"cand2")
        w.append(
            epoch=1, work_id=0, proposal_batch_cid=bcid, candidate_cid=c1,
            action_outcome=OUTCOME_REJECT_MODEL_LT2, family_id=0, canon_key=11,
            payload=b"counterexample_payload_bytes" * 4,
        )
        w.append(
            epoch=1, work_id=1, proposal_batch_cid=bcid, candidate_cid=c2,
            action_outcome=OUTCOME_ADMIT_ARCHIVE_T, family_id=1, canon_key=22,
            payload=b"",
        )
        man = w.flush()
        hdr, recs = read_mtraj_file(w.traj_path)
        assert hdr.record_count == 2 and len(recs) == 2
        # Verify mpay frame round-trip
        mp_buf = td_p.joinpath(f"shard_{recs[0].mpay_shard_id:06d}.mpay").read_bytes()
        wid, outc, fam, pl, _ = decode_mpay_frame(mp_buf, recs[0].mpay_offset)
        assert wid == 0 and outc == OUTCOME_REJECT_MODEL_LT2 and fam == 0 and len(pl) == recs[0].mpay_len
        # Verify offline DeltaMDL join
        joined_p = td_p.joinpath("traj_joined.mtraj")
        pos_n, neg_n = offline_join_delta_mdl(w.traj_path, joined_p, {c2: 2048})
        assert pos_n == 1 and neg_n == 1
        _, jrecs = read_mtraj_file(joined_p)
        assert jrecs[0].delta_mdl_q10 == -128 and jrecs[1].delta_mdl_q10 == 2048
        assert (jrecs[1].flags & FLAG_DELTA_MDL_JOINED) != 0
        print(f"mtraj_io self-test PASS: records={man['record_count']} bytes={man['total_mtraj_bytes']}")
