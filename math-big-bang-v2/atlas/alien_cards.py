"""Frozen 7-Field `[VERIFIED_ALIEN_NOVEL]` Alien Card Generator & Strict Zero-Float Validator.

Implements `spec/ATLAS-v3.md` §6.3:
  1. `identity`
  2. `structure_spec`
  3. `witness_model`
  4. `semsig_profile`
  5. `atlas_neighborhood`
  6. `alignment_verdict`
  7. `provenance`

Strictly ZERO floats and ZERO float-formatted metric strings.
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

_REPO_ROOT = Path(__file__).resolve().parent.parent
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from gpu_runtime import blake3_derive_key  # noqa: E402

CTX_ALIEN_CARD: str = "ATLAS3:ALIEN_CARD"

ALIEN_CARD_TOP_FIELDS: Tuple[str, ...] = (
    "identity",
    "structure_spec",
    "witness_model",
    "semsig_profile",
    "atlas_neighborhood",
    "alignment_verdict",
    "provenance",
)

VALID_FAMILIES: Tuple[str, ...] = (
    "TypedStruct",
    "TRACE",
    "CA_LOCAL",
    "INET_LOCAL",
    "PL_DYADIC",
)

_HEX_RE = re.compile(r"^[0-9a-f]+$")
_FLOAT_METRIC_EXACT_RE = re.compile(
    r"^\s*[+-]?\d+\.\d+\s*([xX%]|ms|us|ns|s|sec|B|KB|MB|GB|KiB|MiB|GiB|Hz|MHz|GHz|ops/s|nodes/s)?\s*$"
)
_FLOAT_METRIC_INLINE_RE = re.compile(r"(?<![A-Za-z0-9._-])\d+\.\d+[xX%](?![A-Za-z0-9._-])")


def _is_hex(val: Any, length: int) -> bool:
    return isinstance(val, str) and len(val) == length and bool(_HEX_RE.match(val))


def _is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _check_zero_float_tree(obj: Any, path: str, errors: List[str]) -> None:
    if type(obj).__name__ in ("float", "complex"):
        errors.append(f"{path}: banned float/complex value")
    elif isinstance(obj, str):
        if _FLOAT_METRIC_EXACT_RE.match(obj) or _FLOAT_METRIC_INLINE_RE.search(obj):
            errors.append(f"{path}: banned float-formatted string {obj!r}")
    elif isinstance(obj, dict):
        for k, v in obj.items():
            _check_zero_float_tree(v, f"{path}.{k}" if path else str(k), errors)
    elif isinstance(obj, list):
        for i, item in enumerate(obj):
            _check_zero_float_tree(item, f"{path}[{i}]", errors)


def build_alien_card(
    *,
    # 1. identity
    canon_class_cid: str,
    claim_cid: str,
    proof_cid: str,
    epoch: int,
    tcb_epoch: int,
    caps: int,
    axiom_mask: int,
    # 2. structure_spec
    family: str,
    canon_index_key: str,
    sort_count: int,
    op_count: int,
    def_mask_hex: str,
    eff_depth_q10: int,
    item_node_count: int,
    # 3. witness_model
    carrier_size: int,
    is_non_constant: bool,
    model_cid: str,
    witness_proof_cid: str,
    operation_tables_hex: str,
    # 4. semsig_profile
    anchor_bits_hex: str,
    dynamic_bits_hex: str,
    anchor_probe_cid: str,
    dynamic_probe_cid: str,
    sat_popcount: int,
    neg_inv_lsh: Sequence[int],
    # 5. atlas_neighborhood
    p1_parents: Sequence[str],
    p1_children: Sequence[str],
    p2_bridges: Sequence[Dict[str, str]],
    bridge_flow_q10: int,
    fca_hub_depth: int,
    # 6. alignment_verdict
    classical_corpus_sha256: str,
    checked_n_max: int,
    checked_clone_depth: int,
    nearest_classical_id: str,
    hamming_gap_bits: int,
    separation_model_cid: str,
    # 7. provenance
    slab_merkle_root: str,
    ring2_rn_c99: str,
    ring2_rn_rust: str,
    discovery_seed_hex: str,
    scope_disclaimer: str,
    paper_inputs: Sequence[Dict[str, str]],
) -> Dict[str, Any]:
    """Construct and strictly validate a frozen 7-field `[VERIFIED_ALIEN_NOVEL]` Alien Card."""
    card: Dict[str, Any] = {
        "identity": {
            "canon_class_cid": canon_class_cid.lower(),
            "claim_cid": claim_cid.lower(),
            "proof_cid": proof_cid.lower(),
            "epoch": int(epoch),
            "tcb_epoch": int(tcb_epoch),
            "caps": int(caps),
            "axiom_mask": int(axiom_mask),
        },
        "structure_spec": {
            "family": str(family),
            "canon_index_key": canon_index_key.lower(),
            "sort_count": int(sort_count),
            "op_count": int(op_count),
            "def_mask_hex": def_mask_hex.lower(),
            "eff_depth_q10": int(eff_depth_q10),
            "item_node_count": int(item_node_count),
        },
        "witness_model": {
            "carrier_size": int(carrier_size),
            "is_non_constant": bool(is_non_constant),
            "model_cid": model_cid.lower(),
            "witness_proof_cid": witness_proof_cid.lower(),
            "operation_tables_hex": operation_tables_hex.lower(),
        },
        "semsig_profile": {
            "anchor_bits_hex": anchor_bits_hex.lower(),
            "dynamic_bits_hex": dynamic_bits_hex.lower(),
            "anchor_probe_cid": anchor_probe_cid.lower(),
            "dynamic_probe_cid": dynamic_probe_cid.lower(),
            "sat_popcount": int(sat_popcount),
            "neg_inv_lsh": [int(x) & 0xFFFFFFFFFFFFFFFF for x in neg_inv_lsh],
        },
        "atlas_neighborhood": {
            "p1_parents": sorted(p.lower() for p in p1_parents),
            "p1_children": sorted(c.lower() for c in p1_children),
            "p2_bridges": [
                {
                    "proof_cid": str(b["proof_cid"]).lower(),
                    "kind": str(b["kind"]),
                    "target_cid": str(b["target_cid"]).lower(),
                }
                for b in p2_bridges
            ],
            "bridge_flow_q10": int(bridge_flow_q10),
            "fca_hub_depth": int(fca_hub_depth),
        },
        "alignment_verdict": {
            "state": "[VERIFIED_ALIEN_NOVEL]",
            "classical_corpus_sha256": classical_corpus_sha256.lower(),
            "checked_n_max": int(checked_n_max),
            "checked_clone_depth": int(checked_clone_depth),
            "nearest_classical_id": str(nearest_classical_id),
            "hamming_gap_bits": int(hamming_gap_bits),
            "separation_model_cid": separation_model_cid.lower(),
        },
        "provenance": {
            "slab_merkle_root": slab_merkle_root.lower(),
            "ring2_rn_c99": ring2_rn_c99.lower(),
            "ring2_rn_rust": ring2_rn_rust.lower(),
            "discovery_seed_hex": discovery_seed_hex.lower(),
            "scope_disclaimer": str(scope_disclaimer),
            "paper_inputs": [dict(pi) for pi in paper_inputs],
        },
    }
    ok, errs = validate_alien_card(card)
    if not ok:
        raise ValueError(f"Invalid Alien Card: {'; '.join(errs)}")
    return card


def validate_alien_card(card: Dict[str, Any]) -> Tuple[bool, List[str]]:
    """Validate all 7 top-level fields, integer/hex types, Ring-2 parity, and >=2 witness gate."""
    errors: List[str] = []
    if not isinstance(card, dict):
        return False, ["Alien card must be a dict"]

    _check_zero_float_tree(card, "", errors)

    keys = tuple(card.keys())
    if set(keys) != set(ALIEN_CARD_TOP_FIELDS) or len(keys) != 7:
        errors.append(f"top-level keys must be exact 7 fields {ALIEN_CARD_TOP_FIELDS}, got {keys}")
        return False, errors

    # 1. identity
    ident = card["identity"]
    for f in ("canon_class_cid", "claim_cid", "proof_cid"):
        if not _is_hex(ident.get(f), 64):
            errors.append(f"identity.{f} must be 64-char hex")
    for f in ("epoch", "tcb_epoch", "caps", "axiom_mask"):
        if not _is_strict_int(ident.get(f)) or ident[f] < 0:
            errors.append(f"identity.{f} must be non-negative int")
    if ident.get("axiom_mask") != 0:
        errors.append("identity.axiom_mask must be 0 for [VERIFIED_ALIEN_NOVEL]")

    # 2. structure_spec
    spec = card["structure_spec"]
    if spec.get("family") not in VALID_FAMILIES:
        errors.append(f"structure_spec.family invalid: {spec.get('family')!r}")
    if not _is_hex(spec.get("canon_index_key"), 64):
        errors.append("structure_spec.canon_index_key must be 64-char hex")
    for f in ("sort_count", "op_count", "eff_depth_q10", "item_node_count"):
        if not _is_strict_int(spec.get(f)) or spec[f] < 0:
            errors.append(f"structure_spec.{f} must be non-negative int")
    dmh = spec.get("def_mask_hex")
    if not (isinstance(dmh, str) and len(dmh) >= 2 and bool(_HEX_RE.match(dmh))):
        errors.append("structure_spec.def_mask_hex must be lowercase hex")

    # 3. witness_model (>= 2-element non-constant witness law)
    wm = card["witness_model"]
    if not _is_strict_int(wm.get("carrier_size")) or wm["carrier_size"] < 2:
        errors.append("witness_model.carrier_size must be >= 2")
    if wm.get("is_non_constant") is not True:
        errors.append("witness_model.is_non_constant must be true")
    for f in ("model_cid", "witness_proof_cid"):
        if not _is_hex(wm.get(f), 64):
            errors.append(f"witness_model.{f} must be 64-char hex")
    oth = wm.get("operation_tables_hex")
    if not (isinstance(oth, str) and len(oth) >= 2 and (len(oth) % 2 == 0) and bool(_HEX_RE.match(oth))):
        errors.append("witness_model.operation_tables_hex must be even-length hex")

    # 4. semsig_profile
    ss = card["semsig_profile"]
    if not _is_hex(ss.get("anchor_bits_hex"), 128):
        errors.append("semsig_profile.anchor_bits_hex must be 128 hex chars (512 b)")
    if not _is_hex(ss.get("dynamic_bits_hex"), 128):
        errors.append("semsig_profile.dynamic_bits_hex must be 128 hex chars (512 b)")
    for f in ("anchor_probe_cid", "dynamic_probe_cid"):
        if not _is_hex(ss.get(f), 64):
            errors.append(f"semsig_profile.{f} must be 64-char hex")
    if not _is_strict_int(ss.get("sat_popcount")) or ss["sat_popcount"] < 64:
        errors.append("semsig_profile.sat_popcount must be >= 64")
    lsh = ss.get("neg_inv_lsh")
    if not (isinstance(lsh, list) and len(lsh) == 16 and all(_is_strict_int(x) and 0 <= x <= 0xFFFFFFFFFFFFFFFF for x in lsh)):
        errors.append("semsig_profile.neg_inv_lsh must be list of 16 u64 ints")

    # 5. atlas_neighborhood
    nb = card["atlas_neighborhood"]
    for f in ("p1_parents", "p1_children"):
        lst = nb.get(f)
        if not (isinstance(lst, list) and all(_is_hex(x, 64) for x in lst)):
            errors.append(f"atlas_neighborhood.{f} must be list of 64-char hex CIDs")
    brs = nb.get("p2_bridges")
    if not isinstance(brs, list):
        errors.append("atlas_neighborhood.p2_bridges must be list")
    else:
        for i, b in enumerate(brs):
            if not isinstance(b, dict) or not _is_hex(b.get("proof_cid"), 64) or not _is_hex(b.get("target_cid"), 64):
                errors.append(f"atlas_neighborhood.p2_bridges[{i}] invalid")
    for f in ("bridge_flow_q10", "fca_hub_depth"):
        if not _is_strict_int(nb.get(f)) or nb[f] < 0:
            errors.append(f"atlas_neighborhood.{f} must be non-negative int")

    # 6. alignment_verdict
    av = card["alignment_verdict"]
    if av.get("state") != "[VERIFIED_ALIEN_NOVEL]":
        errors.append("alignment_verdict.state must be '[VERIFIED_ALIEN_NOVEL]'")
    if not _is_hex(av.get("classical_corpus_sha256"), 64):
        errors.append("alignment_verdict.classical_corpus_sha256 must be 64-char hex")
    if av.get("checked_n_max") != 16:
        errors.append("alignment_verdict.checked_n_max must be 16")
    if av.get("checked_clone_depth") != 3:
        errors.append("alignment_verdict.checked_clone_depth must be 3")
    if not isinstance(av.get("nearest_classical_id"), str) or not av["nearest_classical_id"]:
        errors.append("alignment_verdict.nearest_classical_id must be non-empty string")
    if not _is_strict_int(av.get("hamming_gap_bits")) or av["hamming_gap_bits"] < 1:
        errors.append("alignment_verdict.hamming_gap_bits must be >= 1")
    if not _is_hex(av.get("separation_model_cid"), 64):
        errors.append("alignment_verdict.separation_model_cid must be 64-char hex")

    # 7. provenance
    pv = card["provenance"]
    for f in ("slab_merkle_root", "ring2_rn_c99", "ring2_rn_rust"):
        if not _is_hex(pv.get(f), 64):
            errors.append(f"provenance.{f} must be 64-char hex")
    if pv.get("ring2_rn_c99") != pv.get("ring2_rn_rust"):
        errors.append("provenance Ring-2 R_N parity mismatch (c99 != rust)")
    if not _is_hex(pv.get("discovery_seed_hex"), 16) and not _is_hex(pv.get("discovery_seed_hex"), 64):
        errors.append("provenance.discovery_seed_hex must be 16 or 64 hex chars")
    if not isinstance(pv.get("scope_disclaimer"), str) or len(pv["scope_disclaimer"]) < 16:
        errors.append("provenance.scope_disclaimer required")
    if not isinstance(pv.get("paper_inputs"), list):
        errors.append("provenance.paper_inputs must be list")

    return (len(errors) == 0), errors


def alien_card_canonical_bytes(card: Dict[str, Any]) -> bytes:
    """Deterministic UTF-8 sorted-key JSON serialization of an Alien Card."""
    return json.dumps(card, sort_keys=True, separators=(",", ":")).encode("utf-8")


def alien_card_digest(card: Dict[str, Any]) -> bytes:
    return blake3_derive_key(CTX_ALIEN_CARD, alien_card_canonical_bytes(card))


if __name__ == "__main__":
    h64 = "a" * 64
    h128 = "b" * 128
    sample = build_alien_card(
        canon_class_cid=h64,
        claim_cid=h64,
        proof_cid=h64,
        epoch=1,
        tcb_epoch=1,
        caps=0,
        axiom_mask=0,
        family="TypedStruct",
        canon_index_key=h64,
        sort_count=1,
        op_count=2,
        def_mask_hex="ffff",
        eff_depth_q10=2048,
        item_node_count=12,
        carrier_size=4,
        is_non_constant=True,
        model_cid=h64,
        witness_proof_cid=h64,
        operation_tables_hex="00010203",
        anchor_bits_hex=h128,
        dynamic_bits_hex=h128,
        anchor_probe_cid=h64,
        dynamic_probe_cid=h64,
        sat_popcount=128,
        neg_inv_lsh=[i + 1 for i in range(16)],
        p1_parents=[],
        p1_children=[],
        p2_bridges=[],
        bridge_flow_q10=1024,
        fca_hub_depth=0,
        classical_corpus_sha256=h64,
        checked_n_max=16,
        checked_clone_depth=3,
        nearest_classical_id="CL-QUANDLE-4",
        hamming_gap_bits=37,
        separation_model_cid=h64,
        slab_merkle_root=h64,
        ring2_rn_c99=h64,
        ring2_rn_rust=h64,
        discovery_seed_hex="acff8462b46a4094",
        scope_disclaimer="Finite verified alien structure card; says nothing about open conjectures or zeta zeros.",
        paper_inputs=[{"id": "ATLAS-v3", "citation": "spec/ATLAS-v3.md"}],
    )
    ok, errs = validate_alien_card(sample)
    assert ok and not errs
    print(f"alien_cards self-test PASS: digest={alien_card_digest(sample).hex()[:16]}...")
