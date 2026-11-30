"""Phase 2B Atlas Rollback Invariance, WL-Hard Separation & >=2-Element Model-Witness Suite.

Implements mandatory gates from `spec/ATLAS-v3.md` §§3, 5.3, 6, 7.2 and `SEMANTIC_ORACLE_GATE.md` SM-13:
  1. WL-hard separation (`Shrikhande != 4x4 Rook`, `C_6 != 2*K_3`, 256/256 graph permutations,
     `Z_4 != V_4` + 128/128 algebra permutations, AC multiset preservation).
  2. Ring-2 `>= 2`-element non-constant model witness gate (rejects 1-element trivial theories,
     constant-op models, inconsistent theories, and bars quarantined items from P1/AISlot/P4).
  3. Atlas Rollback Invariance (Epoch e baseline -> Epoch e+1 with Tarjan SCC merge A <-> B,
     65-edge d > 64 FCA hub split, new MIH postings, P2 Horn edge, P4 Alien Card, AISlot update
     -> Case A clean `siv3 rollback --epoch e` + Case B all 4 real Win32 `TerminateProcess`
     mid-rollback crash injections -> recovery -> 100% bit-exact equality vs Epoch-e dump &
     `siv3.exe cas-check` CLEAN!).
  4. Subprocess-isolated `atlas/posthoc_tags.py` CLI check + `ProposerV0` / `.mtraj` round-trip.
  5. Writes `evidence/step2b_atlas_rollback.json` (100% zero-float strict JSON).

Strictly ZERO floats; NEVER imports `atlas.posthoc_tags` or `proposers.train`.
"""

from __future__ import annotations

import hashlib
import json
import os
import shutil
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

_REPO_ROOT = Path(__file__).resolve().parent.parent
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from atlas import alien_cards, atlas_store, mih_index, ring2_cert, tarjan_fca, wl_canon  # noqa: E402
from gpu_runtime import blake3_derive_key, blake3_hash  # noqa: E402
from units import builder_v3 as B  # noqa: E402
from proposers import mtraj_io, proposer_v0  # noqa: E402
import verify_v3  # noqa: E402

TMP_WORK_ROOT = Path(r"E:\math-big-bang-v2\tmp-2b\test_atlas_rollback")
MANIFEST_PATH = Path(r"E:\math-big-bang-v2\bench_corpus\MANIFEST.sha256")
EVIDENCE_PATH = _REPO_ROOT.joinpath("evidence", "step2b_atlas_rollback.json")
C99_BIN = atlas_store.DEFAULT_C99_BIN
RUST_BIN = atlas_store.DEFAULT_RUST_BIN

FAULT_POINTS: Tuple[str, ...] = (
    "post-ROLLBACK_BEGIN",
    "mid-staging",
    "post-swap-pre-ROLLBACK_COMMIT",
    "post-ROLLBACK_COMMIT-pre-cleanup",
)


def _deterministic_semsig(tag: str, cluster_mask: int = 0) -> Tuple[int, ...]:
    """Build a deterministic 16 x u64 SemSig-v3 with sat_popcount >= 256."""
    words: List[int] = []
    for i in range(16):
        h = blake3_derive_key("TEST:SEMSIG", f"{tag}:{i}".encode("utf-8"))
        w = int.from_bytes(h[:8], "little") | 0x00FF_00FF_0000_0001
        if i == 0 and cluster_mask != 0:
            w = (w & 0x0000_0000_FFFF_FFFF) | cluster_mask
        words.append(w & 0xFFFFFFFFFFFFFFFF)
    return tuple(words)


def _build_ring2_batch_slab(prefix: str, count: int) -> B.BuiltSlab:
    """Build a genuine SLIR v3.3 `.slab` containing `count` distinct Ring-2 verified theorems."""
    sb = B.SlabBuilder()
    for i in range(count):
        tag_val = int.from_bytes(
            blake3_derive_key("ATLAS_TEST:ITEM", f"{prefix}:{i}".encode("utf-8"))[:8], "little"
        )
        w = B.w64_lit(tag_val)
        # Theorem: IdF Word64 (w64_xor w 0) w, proved by reflF Word64 w (reduces cleanly!)
        ty = B.idf(B.w64(), B.w64_xor(w, B.w64_lit(0)), w)
        pf = B.refl_f(B.w64(), w)
        sb.add_thm(ty, pf, name=f"{prefix}_{i}")
    return sb.build()


def _make_group_witness(n: int, proof_cid: bytes) -> atlas_store.FiniteModelWitness:
    """Valid >= 2-element non-constant finite model witness: (Z_n, +)."""
    tbl = tuple((a + b) % n for a in range(n) for b in range(n))
    return atlas_store.FiniteModelWitness(
        carrier_size=n,
        op_arities=(2,),
        op_tables=(tbl,),
        def_mask=0xFFFF,
        witness_proof_cid=proof_cid,
    )


def _make_alien_witness(proof_cid: bytes) -> atlas_store.FiniteModelWitness:
    """Valid >= 2-element non-constant asymmetric binary magma on n=5 outside classical corpus."""
    n = 5
    # Non-associative, non-commutative, non-quandle, non-semilattice magma with >=2 distinct outputs
    tbl = tuple(((a * a + 2 * b + (1 if a == 0 and b == 3 else 0)) % n) for a in range(n) for b in range(n))
    return atlas_store.FiniteModelWitness(
        carrier_size=n,
        op_arities=(2,),
        op_tables=(tbl,),
        def_mask=0xFFFF,
        witness_proof_cid=proof_cid,
    )


def _build_epoch1_and_epoch2_fixtures() -> Tuple[B.BuiltSlab, B.BuiltSlab]:
    # Epoch 1: 68 distinct theorems -> A(0), B(1), H(2), L_0..L_64(3..67)
    slab_e1 = _build_ring2_batch_slab("ep1_theory", 68)
    # Epoch 2: 70 distinct theorems -> Impl(A,B)(0), Impl(B,A)(1), 65x Impl(H,L_i)(2..66), C_alien(67), Horn(68), NegTest(69)
    slab_e2 = _build_ring2_batch_slab("ep2_mut", 70)
    return slab_e1, slab_e2


def _populate_epoch1(store: atlas_store.AtlasStore, slab_e1: B.BuiltSlab) -> Tuple[atlas_store.Ring2Cert, Dict[str, bytes]]:
    cert_e1, _ = store.commit_verified_slab(slab_e1.slab_bytes)
    cids: Dict[str, bytes] = {}
    names = ["A", "B", "H"] + [f"L_{i:02d}" for i in range(65)]
    for idx, nm in enumerate(names):
        m = slab_e1.items[idx]
        assert m.proof_cid is not None
        ck = wl_canon.compute_canon_index_key(0, 1, (2,), ("FORALL", "x", ("OP", nm, "x")))
        # Two anchor clusters for L_0..L_64 so FCA splits along shared intent concepts cleanly
        cmask = 0
        if nm.startswith("L_"):
            li = int(nm.split("_")[1])
            cmask = 0xFFFF_0000_0000_0000 if li < 35 else 0x0000_FFFF_0000_0000
        n_mod = 3 if nm == "A" else (4 if nm == "B" else 2)
        wm = _make_group_witness(n_mod, m.proof_cid)
        ok, msg = store.admit_theory(
            epoch=1,
            claim_cid=m.cid,
            proof_cid=m.proof_cid,
            cert=cert_e1,
            canon_index_key=ck,
            family="TypedStruct",
            semsig=_deterministic_semsig(f"ep1_{nm}", cluster_mask=cmask),
            model_witness=wm,
            axioms=(
                (("OP:0", "x", "y"), ("OP:0", "y", "x")),  # Commutativity holds on Z_n!
            ),
            eff_depth_q10=1024 + idx * 16,
            bridge_flow_q10=512,
            mdl_gain_q10=2048,
            archive_flags=atlas_store.AISLOT_FLAG_ARCHIVE_T,
            compact_payload=nm.encode("utf-8"),
            item_node_count=m.node_count,
            discovery_seed_hex="acff8462b46a4094",
        )
        if not ok:
            raise AssertionError(f"Epoch 1 admission of {nm} unexpectedly failed: {msg}")
        cids[nm] = m.cid
    store.close_epoch(1)
    return cert_e1, cids


def _apply_epoch2(
    store: atlas_store.AtlasStore,
    slab_e2: B.BuiltSlab,
    cids: Dict[str, bytes],
) -> Tuple[atlas_store.Ring2Cert, bytes]:
    cert_e2, _ = store.commit_verified_slab(slab_e2.slab_bytes)

    # 1. Bidirectional Impl(A, B) + Impl(B, A) -> Tarjan SCC merge (ForwardDelta!)
    m_ab = slab_e2.items[0]
    m_ba = slab_e2.items[1]
    assert m_ab.proof_cid is not None and m_ba.proof_cid is not None
    ok1, r1 = store.admit_p1_edge(
        epoch=2, src_cid=cids["A"], dst_cid=cids["B"], proof_cid=m_ab.proof_cid, cert=cert_e2, head_kind="Impl"
    )
    ok2, r2 = store.admit_p1_edge(
        epoch=2, src_cid=cids["B"], dst_cid=cids["A"], proof_cid=m_ba.proof_cid, cert=cert_e2, head_kind="Impl"
    )
    assert ok1 and ok2, f"SCC edges failed: {r1}, {r2}"

    # 2. 65 outgoing Impl(H, L_0..L_64) edges -> triggers d > 64 FCA hub split!
    for i in range(65):
        mi = slab_e2.items[2 + i]
        assert mi.proof_cid is not None
        ok_e, r_e = store.admit_p1_edge(
            epoch=2,
            src_cid=cids["H"],
            dst_cid=cids[f"L_{i:02d}"],
            proof_cid=mi.proof_cid,
            cert=cert_e2,
            head_kind="Impl",
        )
        assert ok_e, f"Hub edge {i} failed: {r_e}"

    # 3. New Epoch-2 theory C_alien (new MIH posting + CanonIndexKey)
    m_alien = slab_e2.items[67]
    assert m_alien.proof_cid is not None
    ck_alien = wl_canon.compute_canon_index_key(0, 1, (2,), ("FORALL", "x", ("OP", "ALIEN_E2", "x")))
    semsig_alien = _deterministic_semsig("ep2_C_alien")
    wm_alien = _make_alien_witness(m_alien.proof_cid)
    ok_a, r_a = store.admit_theory(
        epoch=2,
        claim_cid=m_alien.cid,
        proof_cid=m_alien.proof_cid,
        cert=cert_e2,
        canon_index_key=ck_alien,
        family="TypedStruct",
        semsig=semsig_alien,
        model_witness=wm_alien,
        eff_depth_q10=3072,
        bridge_flow_q10=4096,
        mdl_gain_q10=8192,
        archive_flags=atlas_store.AISLOT_FLAG_ARCHIVE_T,
        compact_payload=b"ALIEN_E2_TEST",
        item_node_count=m_alien.node_count,
        discovery_seed_hex="acff8462b46a4094",
    )
    assert ok_a, f"C_alien admission failed: {r_a}"

    # 4. P2 Horn hyperedge (A, B -> C_alien)
    m_horn = slab_e2.items[68]
    assert m_horn.proof_cid is not None
    ok_h, r_h = store.admit_p2_hyperedge(
        epoch=2,
        antecedents=(cids["A"], cids["B"]),
        consequent=m_alien.cid,
        proof_cid=m_horn.proof_cid,
        cert=cert_e2,
        kind="Horn",
    )
    assert ok_h, f"Horn hyperedge failed: {r_h}"

    # 5. Validated 7-field P4 [VERIFIED_ALIEN_NOVEL] Alien Card backed by Epoch-2 ProofCID
    anchor_hex, dyn_hex = mih_index.semsig_to_hex_pair(semsig_alien)
    rec_alien = store.theories[m_alien.cid]
    card = alien_cards.build_alien_card(
        canon_class_cid=m_alien.cid.hex(),
        claim_cid=m_alien.cid.hex(),
        proof_cid=m_alien.proof_cid.hex(),
        epoch=2,
        tcb_epoch=1,
        caps=0,
        axiom_mask=0,
        family="TypedStruct",
        canon_index_key=ck_alien.hex(),
        sort_count=1,
        op_count=1,
        def_mask_hex="0000ffff",
        eff_depth_q10=3072,
        item_node_count=m_alien.node_count,
        carrier_size=5,
        is_non_constant=True,
        model_cid=rec_alien.model_cid.hex(),
        witness_proof_cid=m_alien.proof_cid.hex(),
        operation_tables_hex=wm_alien.serialize_tables_bytes().hex(),
        anchor_bits_hex=anchor_hex,
        dynamic_bits_hex=dyn_hex,
        anchor_probe_cid=store.anchor_probe_cid.hex(),
        dynamic_probe_cid=store.dynamic_probe_cid.hex(),
        sat_popcount=mih_index.semsig_popcount(semsig_alien),
        neg_inv_lsh=[i + 1 for i in range(16)],
        p1_parents=[],
        p1_children=[],
        p2_bridges=[],
        bridge_flow_q10=4096,
        fca_hub_depth=1,
        classical_corpus_sha256="5eae56851dbc09e7" + ("0" * 48),
        checked_n_max=16,
        checked_clone_depth=3,
        nearest_classical_id="CL-QUANDLE-R5",
        hamming_gap_bits=91,
        separation_model_cid=rec_alien.model_cid.hex(),
        slab_merkle_root=cert_e2.slab_merkle_root.hex(),
        ring2_rn_c99=cert_e2.rn_c99,
        ring2_rn_rust=cert_e2.rn_rust,
        discovery_seed_hex="acff8462b46a4094",
        scope_disclaimer="Rollback test Alien Card; finite model check proves nothing about open conjectures or zeros.",
        paper_inputs=[{"id": "ATLAS-v3.3", "citation": "spec/ATLAS-v3.md Section 7.2"}],
    )
    ok_c, r_c = store.admit_p4_alien_card(2, card)
    assert ok_c, f"Alien Card admission failed: {r_c}"

    store.close_epoch(2)
    return cert_e2, m_alien.cid


def _run_model_witness_negative_gate(store: atlas_store.AtlasStore, slab_e1: B.BuiltSlab, cert_e1: atlas_store.Ring2Cert) -> Dict[str, Any]:
    """Explicitly assert rejection of 1-element trivial, constant-op, and inconsistent theories (SM-13)."""
    results: Dict[str, Any] = {}
    base_m = slab_e1.items[0]
    assert base_m.proof_cid is not None

    # N1: 1-element trivial theory (carrier_size == 1)
    cid_triv1 = blake3_derive_key("NEG_TEST", b"trivial_1_elem")
    wm_triv1 = atlas_store.FiniteModelWitness(1, (2,), ((0,),), 0xFFFF, base_m.proof_cid)
    ok1, msg1 = store.admit_theory(
        epoch=1, claim_cid=cid_triv1, proof_cid=base_m.proof_cid, cert=cert_e1,
        canon_index_key=cid_triv1, family="TypedStruct", semsig=_deterministic_semsig("triv1"),
        model_witness=wm_triv1,
    )
    assert (not ok1) and (cid_triv1 in store.unresolved_quarantine) and (cid_triv1 not in store.theories)
    results["reject_1_element_trivial"] = {"rejected": not ok1, "reason": msg1}

    # N2: Constant-operation degenerate model (|M| = 3, f(x, y) = 0 for all x, y)
    cid_const = blake3_derive_key("NEG_TEST", b"const_op_3")
    wm_const = atlas_store.FiniteModelWitness(3, (2,), ((0,) * 9,), 0xFFFF, base_m.proof_cid)
    ok2, msg2 = store.admit_theory(
        epoch=1, claim_cid=cid_const, proof_cid=base_m.proof_cid, cert=cert_e1,
        canon_index_key=cid_const, family="TypedStruct", semsig=_deterministic_semsig("const3"),
        model_witness=wm_const,
    )
    assert (not ok2) and (cid_const in store.unresolved_quarantine) and (cid_const not in store.theories)
    results["reject_constant_model"] = {"rejected": not ok2, "reason": msg2}

    # N3: Inconsistent theory (axiom `forall x y, x = y` tested on |M| = 2)
    cid_incon = blake3_derive_key("NEG_TEST", b"inconsistent_eq_all")
    wm_z2 = _make_group_witness(2, base_m.proof_cid)
    ok3, msg3 = store.admit_theory(
        epoch=1, claim_cid=cid_incon, proof_cid=base_m.proof_cid, cert=cert_e1,
        canon_index_key=cid_incon, family="TypedStruct", semsig=_deterministic_semsig("incon"),
        model_witness=wm_z2,
        axioms=(("x", "y"),),
    )
    assert (not ok3) and (cid_incon in store.unresolved_quarantine) and (cid_incon not in store.theories)
    results["reject_inconsistent_theory"] = {"rejected": not ok3, "reason": msg3}

    # N4: Quarantined theory strictly barred from P1 Impl/Equiv edges!
    ok4, msg4 = store.admit_p1_edge(
        epoch=1, src_cid=cid_triv1, dst_cid=base_m.cid, proof_cid=base_m.proof_cid, cert=cert_e1, head_kind="Impl"
    )
    assert not ok4
    results["bar_quarantined_from_p1"] = {"rejected": not ok4, "reason": msg4}
    return results


def _child_rollback_entry(atlas_dir_str: str, target_epoch_str: str, fault_point: str) -> int:
    """Child process entrypoint that runs `rollback_to_epoch` and triggers TerminateProcess."""
    store = atlas_store.AtlasStore(Path(atlas_dir_str))
    store.rollback_to_epoch(int(target_epoch_str), fault_point=fault_point)
    return 0


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            blk = f.read(65536)
            if not blk:
                break
            h.update(blk)
    return h.hexdigest()


def run_full_suite(*, write_receipt: bool = True) -> Dict[str, Any]:
    t0_ns = time.perf_counter_ns()
    if TMP_WORK_ROOT.exists():
        shutil.rmtree(TMP_WORK_ROOT)
    TMP_WORK_ROOT.mkdir(parents=True, exist_ok=True)

    # 1. WL-Hard Separation & 64-Permutation Invariance
    wl_res = wl_canon.run_wl_hard_suite(64)

    # 2. Build genuine Ring-2 verified SLIR v3.3 slabs for Epoch 1 & Epoch 2
    slab_e1, slab_e2 = _build_epoch1_and_epoch2_fixtures()

    # 3. Baseline Atlas at Epoch 1 + Model-Witness Negative Gate + Mutating Epoch 2 + Clean Rollback
    clean_dir = TMP_WORK_ROOT.joinpath("case_clean")
    store = atlas_store.AtlasStore(clean_dir)
    cert_e1, cids = _populate_epoch1(store, slab_e1)
    neg_gate_res = _run_model_witness_negative_gate(store, slab_e1, cert_e1)

    cas_ok_e1, cas_msg_e1 = store.wal.run_siv3_cas_check()
    assert cas_ok_e1, f"Epoch-1 cas-check failed: {cas_msg_e1}"
    dump_e1 = store.capture_golden_dump()
    assert dump_e1["member_to_canon"][cids["A"].hex()] == cids["A"].hex()
    assert dump_e1["member_to_canon"][cids["B"].hex()] == cids["B"].hex()
    assert len(dump_e1["forward_deltas_hex"]) == 0
    assert len(dump_e1["p1_fca_hubs"]) == 0
    assert len(dump_e1["p4_alien_card_cids"]) == 0

    # Apply Epoch 2 mutations
    cert_e2, c_alien_cid = _apply_epoch2(store, slab_e2, cids)
    cas_ok_e2, cas_msg_e2 = store.wal.run_siv3_cas_check()
    assert cas_ok_e2, f"Epoch-2 cas-check failed: {cas_msg_e2}"
    dump_e2 = store.capture_golden_dump()

    # Verify ALL 5 surfaces mutated in Epoch 2
    for field in ("state_digest", "h_p1", "h_p2", "h_p3", "h_p4", "h_aislot", "h_z4"):
        assert dump_e2[field] != dump_e1[field], f"Epoch 2 failed to mutate {field}"
    assert dump_e2["member_to_canon"][cids["A"].hex()] == dump_e2["member_to_canon"][cids["B"].hex()]
    assert len(dump_e2["forward_deltas_hex"]) == 1
    assert len(dump_e2["p1_fca_hubs"]) >= 1
    assert c_alien_cid.hex() in dump_e2["mih_cids"]
    assert c_alien_cid.hex() in dump_e2["p4_alien_card_cids"]

    # Case A: Clean `siv3 rollback --epoch 1`
    store.rollback_to_epoch(1)
    cas_ok_clean, cas_msg_clean = store.wal.run_siv3_cas_check()
    assert cas_ok_clean, f"Post-clean-rollback cas-check failed: {cas_msg_clean}"
    dump_after_clean = store.capture_golden_dump()
    assert dump_after_clean == dump_e1, "Case A clean rollback failed bit-exact equality vs Epoch-1!"
    assert not store.wal.cas_shard_path(cert_e2.slab_merkle_root).exists(), "Orphan Epoch-2 CAS slab not removed!"

    # Case B: All 4 real Win32 `TerminateProcess` mid-rollback crash fault points!
    crash_results: List[Dict[str, Any]] = []
    for fp in FAULT_POINTS:
        fp_dir = TMP_WORK_ROOT.joinpath(f"case_crash_{fp.replace('-', '_')}")
        s_fp = atlas_store.AtlasStore(fp_dir)
        _, cids_fp = _populate_epoch1(s_fp, slab_e1)
        d1_fp = s_fp.capture_golden_dump()
        assert d1_fp["state_digest"] == dump_e1["state_digest"]
        cert_e2_fp, _ = _apply_epoch2(s_fp, slab_e2, cids_fp)
        d2_fp = s_fp.capture_golden_dump()
        assert d2_fp["state_digest"] != d1_fp["state_digest"]

        # Launch real child process that executes rollback and crashes via TerminateProcess(217)
        env = dict(os.environ)
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        child = subprocess.run(
            [sys.executable, str(Path(__file__).resolve()), "--child-rollback", str(fp_dir), "1", fp],
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        assert child.returncode == atlas_store.FAULT_EXIT_CODE, (
            f"Fault point {fp} expected TerminateProcess exit {atlas_store.FAULT_EXIT_CODE}, "
            f"got rc={child.returncode} stdout={child.stdout!r} stderr={child.stderr!r}"
        )

        # Recover fresh AtlasStore instance from crashed disk state
        s_rec = atlas_store.AtlasStore(fp_dir)
        s_rec.recover()
        cas_ok_rec, cas_msg_rec = s_rec.wal.run_siv3_cas_check()
        assert cas_ok_rec, f"Post-crash recovery ({fp}) cas-check failed: {cas_msg_rec}"
        d_rec = s_rec.capture_golden_dump()
        assert d_rec == d1_fp, f"Crash recovery ({fp}) diverged from Epoch-1 golden dump!"
        stale_staging = list(fp_dir.glob("staging_rollback_*"))
        assert len(stale_staging) == 0, f"Stale staging dirs left after recovery ({fp}): {stale_staging}"
        assert not s_rec.wal.cas_shard_path(cert_e2_fp.slab_merkle_root).exists()

        crash_results.append(
            {
                "fault_point": fp,
                "child_terminate_exit_code": child.returncode,
                "siv3_cas_check_clean": cas_ok_rec,
                "bit_exact_equal_epoch_e": d_rec == d1_fp,
                "stale_staging_dirs": len(stale_staging),
                "recovered_state_digest": d_rec["state_digest"],
            }
        )

    # 4. Subprocess-isolated `atlas/posthoc_tags.py` check + `ProposerV0` & `.mtraj` round-trip
    snap_path = TMP_WORK_ROOT.joinpath("epoch1_posthoc_snapshot.json")
    p4_out_path = TMP_WORK_ROOT.joinpath("epoch1_p4_out.json")
    store.export_posthoc_snapshot(snap_path)
    env_sub = dict(os.environ)
    env_sub["PYTHONDONTWRITEBYTECODE"] = "1"
    ph_proc = subprocess.run(
        [
            sys.executable,
            str(_REPO_ROOT.joinpath("atlas", "posthoc_tags.py")),
            "--snapshot",
            str(snap_path),
            "--out",
            str(p4_out_path),
        ],
        env=env_sub,
        capture_output=True,
        text=True,
        check=False,
    )
    assert ph_proc.returncode == 0, f"posthoc_tags subprocess failed: {ph_proc.stderr}"
    ph_data = json.loads(p4_out_path.read_text(encoding="utf-8"))
    assert ph_data["total_entries"] == 68 and len(ph_data["classical_corpus_sha256"]) == 64

    # ProposerV0 reading Epoch-1 4 MiB AISlot image + .mtraj/.mpay round-trip
    prop = proposer_v0.ProposerV0(0xACFF8462B46A4094)
    pbatch = prop.emit_batch(epoch=2, batch_size=64, aislot_image=store.aislot_image)
    assert len(pbatch.slots) == 64 and len(pbatch.batch_cid) == 32
    mtraj_dir = TMP_WORK_ROOT.joinpath("mtraj_test")
    mw = mtraj_io.MtrajShardWriter(mtraj_dir, seed_u64=0xACFF8462B46A4094, epoch_start=1)
    mw.append(
        epoch=1,
        work_id=0,
        proposal_batch_cid=pbatch.batch_cid,
        candidate_cid=cids["A"],
        action_outcome=mtraj_io.OUTCOME_ADMIT_ARCHIVE_T,
        family_id=0,
        canon_key=1,
        payload=b"",
    )
    mw.append(
        epoch=1,
        work_id=1,
        proposal_batch_cid=pbatch.batch_cid,
        candidate_cid=blake3_derive_key("NEG_TEST", b"trivial_1_elem"),
        action_outcome=mtraj_io.OUTCOME_REJECT_MODEL_LT2,
        family_id=0,
        canon_key=2,
        payload=b"rejected_1_elem_trivial",
    )
    m_man = mw.flush()
    joined_path = mtraj_dir.joinpath("traj_joined.mtraj")
    pos_j, neg_j = mtraj_io.offline_join_delta_mdl(mw.traj_path, joined_path, {cids["A"]: 2048})
    assert pos_j == 1 and neg_j == 1

    # 5. Live Opposite-CCX Ring-2 Verification of All 4/4 `ANTI-VAC-ATLAS-1..4` `Spec(bad) -> Empty` Slabs
    antivac_slabs = ring2_cert.build_antivac_atlas_witness_slabs()
    av_dir = TMP_WORK_ROOT.joinpath("antivac_atlas")
    av_dir.mkdir(parents=True, exist_ok=True)
    antivac_records: List[Dict[str, Any]] = []
    for av_id, (av_slab, _bad_ws) in antivac_slabs.items():
        ap = av_dir.joinpath(f"{av_id.lower().replace('-', '_')}.slab")
        ap.write_bytes(av_slab.slab_bytes)
        c_av = atlas_store.certify_slab_ring2(ap, c99_bin=C99_BIN, rust_bin=RUST_BIN)
        assert c_av.rn_c99 == c_av.rn_rust and c_av.item_count == 1
        antivac_records.append(
            {
                "id": av_id,
                "claim_cid": av_slab.items[0].cid.hex(),
                "slab_merkle_root": c_av.slab_merkle_root.hex(),
                "rn_c99": c_av.rn_c99,
                "rn_rust": c_av.rn_rust,
                "vm_steps": c_av.vm_steps,
            }
        )

    elapsed_ns = time.perf_counter_ns() - t0_ns
    c99_src = _REPO_ROOT.joinpath("check", "siv3_check.c")
    rust_src = _REPO_ROOT.joinpath("crates", "siv3-cli", "src", "main.rs")
    live_tree_b3 = verify_v3.compute_canonical_tree_blake3(_REPO_ROOT)
    live_manifest_sha = _sha256_file(MANIFEST_PATH) if MANIFEST_PATH.is_file() else ""

    receipt: Dict[str, Any] = {
        "schema_version": 1,
        "phase": "2b",
        "suite": "tests/test_atlas_rollback.py",
        "manifest_sha256": live_manifest_sha,
        "tree_blake3": live_tree_b3,
        "scope_disclaimer": (
            "Engineering receipt for Phase 2B Atlas 4-Plane/5-Zoom rollback invariance, WL-hard "
            "separation, and >=2-element model witness gating; finite checks prove nothing about "
            "open mathematical conjectures or zeros of zeta/L-functions."
        ),
        "paper_inputs": [
            {"id": "ATLAS-v3.3", "citation": "spec/ATLAS-v3.md (4-Plane Atlas, WL-Hard, Rollback Invariance)"},
            {"id": "SLIR-v3.3", "citation": "spec/SLIR-v3.md (Section 9 Windows WAL/CAS & Section 10 R_N Parity)"},
        ],
        "wl_hard_suite": wl_res,
        "model_witness_gate_negatives": neg_gate_res,
        "anti_vacuity_atlas_slabs": antivac_records,
        "rollback_invariance": {
            "epoch_e": 1,
            "epoch_e_plus_1": 2,
            "epoch_e_state_digest": dump_e1["state_digest"],
            "epoch_e_plus_1_state_digest": dump_e2["state_digest"],
            "epoch_e_plus_1_forward_deltas": len(dump_e2["forward_deltas_hex"]),
            "epoch_e_plus_1_fca_hubs": len(dump_e2["p1_fca_hubs"]),
            "epoch_e_plus_1_mih_count": len(dump_e2["mih_cids"]),
            "epoch_e_plus_1_alien_cards": len(dump_e2["p4_alien_card_cids"]),
            "clean_rollback_bit_exact": dump_after_clean == dump_e1,
            "clean_rollback_cas_clean": cas_ok_clean,
            "crash_fault_points_tested": len(crash_results),
            "crash_fault_points_passed": sum(1 for r in crash_results if r["bit_exact_equal_epoch_e"]),
            "crash_results": crash_results,
        },
        "posthoc_subprocess_check": {
            "exit_code": ph_proc.returncode,
            "classical_corpus_sha256": ph_data["classical_corpus_sha256"],
            "entries_tagged": ph_data["total_entries"],
            "state_counts": ph_data["state_counts"],
        },
        "proposer_v0_and_mtraj_check": {
            "proposal_batch_cid": pbatch.batch_cid.hex(),
            "proposal_slot_count": len(pbatch.slots),
            "mtraj_records": m_man["record_count"],
            "mtraj_total_bytes": m_man["total_mtraj_bytes"],
            "delta_mdl_positive_joined": pos_j,
            "delta_mdl_negative_joined": neg_j,
        },
        "ring2_ccx_parity": {
            "epoch1_slab_merkle": cert_e1.slab_merkle_root.hex(),
            "epoch1_rn_c99": cert_e1.rn_c99,
            "epoch1_rn_rust": cert_e1.rn_rust,
            "epoch1_items": cert_e1.item_count,
            "epoch2_slab_merkle": cert_e2.slab_merkle_root.hex(),
            "epoch2_rn_c99": cert_e2.rn_c99,
            "epoch2_rn_rust": cert_e2.rn_rust,
            "epoch2_items": cert_e2.item_count,
            "ccx_mask_c99_hex": hex(cert_e1.ccx_mask_c99),
            "ccx_mask_rust_hex": hex(cert_e1.ccx_mask_rust),
        },
        "elapsed_ns": elapsed_ns,
        "provenance": {
            "tree_blake3": live_tree_b3,
            "manifest_sha256": live_manifest_sha,
        },
        "artifacts": [
            {
                "name": "checker_a_gcc_o2",
                "src_path": "check/siv3_check.c",
                "src_blake3": blake3_hash(c99_src.read_bytes()).hex(),
                "flags": ["-O2", "-std=c99", "-Wall", "-Wextra", "-Werror", "-D__USE_MINGW_ANSI_STDIO=1", "-static"],
                "bin_path": str(C99_BIN),
                "bin_blake3": blake3_hash(C99_BIN.read_bytes()).hex(),
            },
            {
                "name": "checker_b_rust_release",
                "src_path": "crates/siv3-cli/src/main.rs",
                "src_blake3": blake3_hash(rust_src.read_bytes()).hex(),
                "flags": ["cargo", "build", "--release", "--workspace"],
                "bin_path": str(RUST_BIN),
                "bin_blake3": blake3_hash(RUST_BIN.read_bytes()).hex(),
            },
        ],
        "verdict": "PASS",
    }

    if write_receipt:
        EVIDENCE_PATH.parent.mkdir(parents=True, exist_ok=True)
        EVIDENCE_PATH.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    return receipt


if __name__ == "__main__":
    if len(sys.argv) == 5 and sys.argv[1] == "--child-rollback":
        raise SystemExit(_child_rollback_entry(sys.argv[2], sys.argv[3], sys.argv[4]))
    check_only = "--check-only" in sys.argv[1:]
    rec = run_full_suite(write_receipt=not check_only)
    rb = rec["rollback_invariance"]
    wl = rec["wl_hard_suite"]
    print(
        f"test_atlas_rollback PASS: wl(shrikhande!=rook, c6!=2k3, perms={wl['graph_perm_checks_passed']}/"
        f"{wl['graph_perm_checks_total']}), witness_neg=4/4, antivac_atlas={len(rec['anti_vacuity_atlas_slabs'])}/4, "
        f"clean_rollback={rb['clean_rollback_bit_exact']}, "
        f"crash_points={rb['crash_fault_points_passed']}/{rb['crash_fault_points_tested']}, "
        f"elapsed_ns={rec['elapsed_ns']}"
    )
