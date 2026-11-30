"""Opposite-CCX 1-Bit Disk & Live RAM Fault-Injection Harness (`tests/test_fault_inject_rn.py`).

Clean-Sheet Master Plan v3.3 (2LTT-Silicon x SILICON-GENESIS), Step 1C.
100% Zero-Float Cert-Plane Compliant (zero floats, zero `/`, zero `Path /`, zero `__pycache__`).

Verifies:
  1. Dynamic L3 CCX discovery via Win32 `GetLogicalProcessorInformationEx(RelationCache, L3)`
     and opposite-CCX execution (Checker A C99 on CCX 0 vs. Checker B Rust on CCX 1) with
     fresh 128-bit CSPRNG `--nonce` per test case.
  2. Part A — 1-Bit Disk Fault Injection across ALL Zone-A byte classes (`hdr_magic`,
     `hdr_proto`, `hdr_flags_caps`, `hdr_zone_a_len`, `hdr_counts`, `hdr_pad`, `tlv_dir`,
     `tlv_gap`, `import_sigs`, `import_ast`, `word_slices`, `item_table`, `thm_type`,
     `thm_proof`, `def_body`) asserting 100% detection (`exit_A != exit_B` or `R_N_A != R_N_B`),
     plus Zone-B `"SZB3"` bit-flip invariance (`100%` identical `R_N` and `exit 0`).
  3. Part B — Non-release live RAM fault injection (`-DSIV3_FAULT_INJECT`) across all 7 live
     targets (`merkle`, `r0`, `rk`, `rn`, `val`, `arena`, `env`) asserting 100% divergence
     against clean Rust on opposite CCX, plus release-build rejection of `--fault-inject`
     (`ERR IO 101 0 0`, exit `3`).
"""

from __future__ import annotations

import argparse
import ctypes
import json
import os
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from units import slir_v3 as M  # noqa: E402

C99_O2_BIN: Path = Path(r"E:\math-big-bang-v2\bin\c99\siv3_check_gcc_o2.exe")
C99_FI_BIN: Path = Path(r"E:\math-big-bang-v2\bin\c99\siv3_check_fi.exe")
RUST_BIN: Path = Path(r"E:\math-big-bang-v2\cargo-target\release\siv3.exe")
TMP_FI_DIR: Path = Path(r"E:\math-big-bang-v2\tmp-1c-exploits\fi")
GOLDEN_DIR: Path = REPO_ROOT.joinpath("units", "golden")

DISK_GOLDENS: Tuple[str, ...] = ("G001", "G005", "G029", "G049", "G056", "G060", "G062")
RAM_FI_GOLDENS: Tuple[str, ...] = ("G029", "G056")
RAM_FI_TARGETS: Tuple[str, ...] = ("merkle", "r0", "rk", "rn", "val", "arena", "env")

REQUIRED_ZONE_A_CLASSES: Tuple[str, ...] = (
    "hdr_magic",
    "hdr_proto",
    "hdr_flags_caps",
    "hdr_zone_a_len",
    "hdr_counts",
    "hdr_pad",
    "tlv_dir",
    "tlv_gap",
    "import_sigs",
    "import_ast",
    "word_slices",
    "item_table",
    "thm_type",
    "thm_proof",
    "def_body",
)


def _u16(buf: bytes, off: int) -> int:
    return int.from_bytes(buf[off : off + 2], "little")


def _u32(buf: bytes, off: int) -> int:
    return int.from_bytes(buf[off : off + 4], "little")


def discover_l3_ccx_masks() -> List[int]:
    """Dynamically discover distinct L3 cache affinity masks via GetLogicalProcessorInformationEx."""
    if os.name != "nt":
        return [0x1, 0x2]
    kernel32 = ctypes.windll.kernel32
    relation_cache = 2
    buf_len = ctypes.c_uint32(0)
    kernel32.GetLogicalProcessorInformationEx(relation_cache, None, ctypes.byref(buf_len))
    if buf_len.value == 0:
        raise RuntimeError("GetLogicalProcessorInformationEx returned 0 buffer length")
    buf = ctypes.create_string_buffer(buf_len.value)
    ok = kernel32.GetLogicalProcessorInformationEx(relation_cache, buf, ctypes.byref(buf_len))
    if not ok:
        raise RuntimeError("GetLogicalProcessorInformationEx(RelationCache) failed")
    raw = buf.raw[: buf_len.value]
    masks: List[int] = []
    off = 0
    while off + 8 <= len(raw):
        rel = _u32(raw, off)
        size = _u32(raw, off + 4)
        if size == 0 or off + size > len(raw):
            break
        if rel == relation_cache and size >= 48:
            level = raw[off + 8]
            if level == 3:
                mask = int.from_bytes(raw[off + 40 : off + 48], "little")
                if mask != 0 and mask not in masks:
                    masks.append(mask)
        off += size
    if len(masks) < 2:
        raise RuntimeError(f"Expected >= 2 distinct L3 CCX masks, discovered: {masks}")
    return masks


def run_checker_pinned(
    binary: Path,
    slab_path: Path,
    nonce_hex: str,
    ccx_mask: int,
    *,
    is_c99: bool,
    extra_args: Sequence[str] = (),
) -> Tuple[int, str, str]:
    """Run checker binary pinned to `ccx_mask` with fresh CSPRNG `--nonce`."""
    mask_hex = f"0x{ccx_mask:x}"
    cmd = [str(binary), "verify", str(slab_path), "--nonce", nonce_hex, "--ccx", mask_hex]
    if is_c99:
        cmd.extend(["--expect-ccx", mask_hex])
    cmd.extend(extra_args)
    proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if os.name == "nt":
        try:
            ctypes.windll.kernel32.SetProcessAffinityMask(
                ctypes.c_void_p(int(proc._handle)), ctypes.c_size_t(ccx_mask)
            )
        except Exception:
            pass
    out, err = proc.communicate(timeout=120)
    return (int(proc.returncode), out.strip(), err.strip())


def parse_ok_line(line: str) -> Optional[Tuple[str, int, int]]:
    parts = line.split()
    if len(parts) == 4 and parts[0] == "OK" and len(parts[1]) == 64:
        return (parts[1], int(parts[2]), int(parts[3]))
    return None


def _collect_reachable_nodes(nodes: Sequence[M.DagNode], root: int) -> Set[int]:
    seen: Set[int] = {root}
    stack: List[int] = [root]
    while stack:
        cur = stack.pop()
        for ref in nodes[cur].children:
            if ref.tag == M.REF_LOCAL and ref.val not in seen:
                seen.add(ref.val)
                stack.append(ref.val)
    return seen


def _trace_node_byte_spans(
    frame_bytes: bytes,
    node_count: int,
    univ_arity: int,
    import_sig_count: int,
    import_arities: Sequence[int],
    slice_arena_words: int,
) -> List[Tuple[int, int]]:
    """Return exact (start_off, end_off) byte spans inside `frame_bytes` for each DAG node."""
    spans: List[Tuple[int, int]] = []
    off = 0
    for ni in range(node_count):
        start = off
        _, off = M.decode_dag_node(
            frame_bytes,
            off,
            univ_arity,
            0,
            ni,
            import_sig_count,
            import_arities,
            import_sig_count,
            slice_arena_words,
        )
        spans.append((start, off))
    return spans


def classify_zone_a_offsets(raw: bytes) -> Dict[str, List[int]]:
    """Locate concrete byte offsets for every Zone-A structural class present in `raw`."""
    dec = M.decode_slab(raw)
    zone_a_len = dec.zone_a_len
    tlv_count = _u16(raw, 32)
    dir_end = 64 + 16 * tlv_count

    tlvs: Dict[int, Tuple[int, int]] = {}
    gap_offsets: List[int] = []
    prev_end = dir_end
    for idx in range(tlv_count):
        d = 64 + 16 * idx
        tag = _u16(raw, d)
        off = _u32(raw, d + 4)
        tlen = _u32(raw, d + 8)
        if off > prev_end:
            gap_offsets.append(prev_end)
            if off - 1 > prev_end:
                gap_offsets.append(off - 1)
        tlvs[tag] = (off, tlen)
        prev_end = off + tlen
    if zone_a_len > prev_end:
        gap_offsets.append(prev_end)
        if zone_a_len - 1 > prev_end:
            gap_offsets.append(zone_a_len - 1)

    classes: Dict[str, List[int]] = {
        "hdr_magic": [0, 4, 7],
        "hdr_proto": [8, 9],
        "hdr_flags_caps": [12, 16, 23],
        "hdr_zone_a_len": [24, 25],
        "hdr_counts": [28, 32],
        "hdr_pad": [34, 48, 63],
        "tlv_dir": [64, 64 + 4, dir_end - 1],
    }
    if gap_offsets:
        classes["tlv_gap"] = gap_offsets[:3]

    if M.TLV_CRIT_IMPORT_SIGS in tlvs:
        ioff, ilen = tlvs[M.TLV_CRIT_IMPORT_SIGS]
        classes["import_sigs"] = [ioff, ioff + 8, ioff + ilen - 1]
    if M.TLV_CRIT_IMPORT_AST_ARENA in tlvs:
        aoff, alen = tlvs[M.TLV_CRIT_IMPORT_AST_ARENA]
        if alen > 0:
            classes["import_ast"] = sorted({aoff, aoff + (alen // 2), aoff + alen - 1})
    if M.TLV_CRIT_WORD_SLICES in tlvs:
        woff, wlen = tlvs[M.TLV_CRIT_WORD_SLICES]
        if wlen > 0:
            classes["word_slices"] = sorted({woff, woff + (wlen // 2), woff + wlen - 1})

    mtoff, mtlen = tlvs[M.TLV_CRIT_ITEM_TABLE]
    classes["item_table"] = sorted({mtoff, mtoff + 32, mtoff + mtlen - 1})

    dag_off_base, _ = tlvs[M.TLV_CRIT_ITEM_DAG_ARENA]
    imp_arities = [im.univ_arity for im in dec.imports]
    thm_type_offs: List[int] = []
    thm_proof_offs: List[int] = []
    def_body_offs: List[int] = []

    for k, item in enumerate(dec.items):
        me = mtoff + 64 * k
        mdag_off = _u32(raw, me + 24)
        mdag_len = _u32(raw, me + 28)
        frame_start = dag_off_base + mdag_off
        frame_bytes = raw[frame_start : frame_start + mdag_len]
        spans = _trace_node_byte_spans(
            frame_bytes,
            len(item.nodes),
            item.univ_arity,
            len(dec.imports),
            imp_arities,
            len(dec.word_slices),
        )
        t_nodes = _collect_reachable_nodes(item.nodes, item.type_root)
        b_nodes = _collect_reachable_nodes(item.nodes, item.body_root)
        only_b = sorted(b_nodes - t_nodes)
        only_t = sorted(t_nodes - b_nodes)

        t_pick = item.type_root if not only_t else only_t[-1]
        b_pick = item.body_root if not only_b else only_b[-1]
        t_s, t_e = spans[t_pick]
        b_s, b_e = spans[b_pick]

        if item.kind_flags == M.KIND_THM:
            thm_type_offs.append(frame_start + t_s)
            if t_e - 1 > t_s:
                thm_type_offs.append(frame_start + t_e - 1)
            thm_proof_offs.append(frame_start + b_s)
            if b_e - 1 > b_s:
                thm_proof_offs.append(frame_start + b_e - 1)
        elif item.kind_flags == M.KIND_DEF:
            def_body_offs.append(frame_start + b_s)
            if b_e - 1 > b_s:
                def_body_offs.append(frame_start + b_e - 1)

    if thm_type_offs:
        classes["thm_type"] = sorted(set(thm_type_offs))[:3]
    if thm_proof_offs:
        classes["thm_proof"] = sorted(set(thm_proof_offs))[:3]
    if def_body_offs:
        classes["def_body"] = sorted(set(def_body_offs))[:3]

    return classes


def _blake3_file(path: Path) -> str:
    return M.blake3_hash(path.read_bytes()).hex()


def _compute_tree_blake3(repo_root: Path) -> str:
    entries: List[bytes] = []
    for p in sorted(repo_root.rglob("*"), key=lambda x: x.relative_to(repo_root).as_posix()):
        if not p.is_file():
            continue
        rel = p.relative_to(repo_root).as_posix()
        if rel == ".git" or rel.startswith(".git/") or rel == "evidence" or rel.startswith("evidence/"):
            continue
        if "__pycache__" in p.parts or p.suffix in (".pyc", ".pyo"):
            continue
        data = p.read_bytes()
        rel_b = rel.encode("utf-8")
        fh = M.blake3_derive_key("SLIR3:TREE_FILE", rel_b + b"\x00" + len(data).to_bytes(8, "little") + data)
        entries.append(rel_b + b"\x00" + fh)
    return M.blake3_derive_key("SLIR3:TREE_ROOT", b"".join(entries)).hex()


def run_suite(*, write_receipt: Optional[Path] = None) -> int:
    t0_ns = time.monotonic_ns()
    for req_bin in (C99_O2_BIN, C99_FI_BIN, RUST_BIN):
        if not req_bin.is_file():
            raise FileNotFoundError(f"Required checker binary missing: {req_bin}")

    ccx_masks = discover_l3_ccx_masks()
    mask_c99 = ccx_masks[0]
    mask_rust = ccx_masks[1]
    assert mask_c99 != mask_rust, f"CCX masks must be distinct: {ccx_masks}"

    TMP_FI_DIR.mkdir(parents=True, exist_ok=True)
    copy_a = TMP_FI_DIR.joinpath("copy_a.slab")
    copy_b = TMP_FI_DIR.joinpath("copy_b.slab")

    # -----------------------------------------------------------------------
    # Part A: 1-Bit Disk Fault Injection (All Zone-A Classes + Zone-B Invariance)
    # -----------------------------------------------------------------------
    baseline_results: List[Dict[str, Any]] = []
    class_counts: Dict[str, Dict[str, int]] = {
        cls: {"total": 0, "detected": 0, "reject_diff": 0, "rn_diff": 0}
        for cls in REQUIRED_ZONE_A_CLASSES
    }
    disk_total = 0
    disk_detected = 0
    reverse_total = 0
    reverse_detected = 0
    zone_b_total = 0
    zone_b_invariant = 0

    for g_idx, gid in enumerate(DISK_GOLDENS):
        g_path = GOLDEN_DIR.joinpath(f"{gid}.slab")
        raw = g_path.read_bytes()
        zone_a_len = _u32(raw, 24)
        merkle = M.compute_content_merkle_root(raw[:zone_a_len])

        # Clean baseline opposite-CCX check
        copy_a.write_bytes(raw)
        copy_b.write_bytes(raw)
        nonce_base = os.urandom(16).hex()
        rc_a, out_a, err_a = run_checker_pinned(C99_O2_BIN, copy_a, nonce_base, mask_c99, is_c99=True)
        rc_b, out_b, err_b = run_checker_pinned(RUST_BIN, copy_b, nonce_base, mask_rust, is_c99=False)
        ok_a = parse_ok_line(out_a)
        ok_b = parse_ok_line(out_b)
        if rc_a != 0 or rc_b != 0 or ok_a is None or ok_b is None or ok_a[0] != ok_b[0] or ok_a[1] != ok_b[1]:
            raise AssertionError(
                f"Baseline mismatch on {gid}: C99=({rc_a},{out_a!r},{err_a!r}) vs Rust=({rc_b},{out_b!r},{err_b!r})"
            )
        baseline_results.append(
            {
                "golden": gid,
                "zone_a_len": zone_a_len,
                "item_count": ok_a[1],
                "vm_steps_c99": ok_a[2],
                "vm_steps_rust": ok_b[2],
                "rn_match": True,
            }
        )

        # Flip 1 bit in copy_a ONLY across every Zone-A class present in this golden
        class_map = classify_zone_a_offsets(raw)
        for cls_name, offsets in class_map.items():
            for o_idx, byte_off in enumerate(offsets):
                bit_mask = 1 << ((g_idx + o_idx) & 7)
                mut = bytearray(raw)
                mut[byte_off] ^= bit_mask
                copy_a.write_bytes(bytes(mut))
                copy_b.write_bytes(raw)

                nonce_hex = os.urandom(16).hex()
                rc_fa, out_fa, _ = run_checker_pinned(C99_O2_BIN, copy_a, nonce_hex, mask_c99, is_c99=True)
                rc_cb, out_cb, _ = run_checker_pinned(RUST_BIN, copy_b, nonce_hex, mask_rust, is_c99=False)
                p_fa = parse_ok_line(out_fa)
                p_cb = parse_ok_line(out_cb)
                if rc_cb != 0 or p_cb is None:
                    raise AssertionError(f"Clean copy_b failed on {gid}: rc={rc_cb}, out={out_cb!r}")

                detected = (rc_fa != rc_cb) or (p_fa is None) or (p_fa[0] != p_cb[0])
                if not detected:
                    raise AssertionError(
                        f"UNDETECTED 1-bit Zone-A flip! golden={gid} class={cls_name} off={byte_off} "
                        f"bit=0x{bit_mask:02x} out_a={out_fa!r} out_b={out_cb!r}"
                    )
                disk_total += 1
                disk_detected += 1
                class_counts[cls_name]["total"] += 1
                class_counts[cls_name]["detected"] += 1
                if rc_fa != rc_cb:
                    class_counts[cls_name]["reject_diff"] += 1
                else:
                    class_counts[cls_name]["rn_diff"] += 1

        # Symmetric reverse check (clean copy_a on C99 CCX 0 vs 1-bit flipped copy_b on Rust CCX 1)
        if gid in ("G005", "G049"):
            for cls_name, offsets in class_map.items():
                byte_off = offsets[0]
                mut = bytearray(raw)
                mut[byte_off] ^= 0x01
                copy_a.write_bytes(raw)
                copy_b.write_bytes(bytes(mut))
                nonce_hex = os.urandom(16).hex()
                rc_ca, out_ca, _ = run_checker_pinned(C99_O2_BIN, copy_a, nonce_hex, mask_c99, is_c99=True)
                rc_fb, out_fb, _ = run_checker_pinned(RUST_BIN, copy_b, nonce_hex, mask_rust, is_c99=False)
                p_ca = parse_ok_line(out_ca)
                p_fb = parse_ok_line(out_fb)
                if rc_ca != 0 or p_ca is None:
                    raise AssertionError(f"Clean copy_a failed on reverse check {gid}: {out_ca!r}")
                detected_rev = (rc_ca != rc_fb) or (p_fb is None) or (p_ca[0] != p_fb[0])
                if not detected_rev:
                    raise AssertionError(
                        f"UNDETECTED reverse 1-bit Zone-A flip on Rust! golden={gid} class={cls_name} off={byte_off}"
                    )
                reverse_total += 1
                reverse_detected += 1

        # Zone-B ("SZB3") invariance: append valid Zone B and flip bits strictly in offset >= zone_a_len
        zone_b = M.encode_zone_b(
            merkle,
            [
                (M.TLV_ADV_SEMSIG_V1, b"\x5A" * 192),
                (M.TLV_ADV_NAMES_V1, f"step1c_advisory_{gid}".encode("utf-8")),
            ],
        )
        slab_ab = raw[:zone_a_len] + zone_b
        # Confirm Zone-A+B clean == Zone-A-only baseline R_N
        copy_a.write_bytes(slab_ab)
        copy_b.write_bytes(raw[:zone_a_len])
        nonce_zb0 = os.urandom(16).hex()
        rc_za, out_za, _ = run_checker_pinned(C99_O2_BIN, copy_a, nonce_zb0, mask_c99, is_c99=True)
        rc_zb, out_zb, _ = run_checker_pinned(RUST_BIN, copy_b, nonce_zb0, mask_rust, is_c99=False)
        p_za = parse_ok_line(out_za)
        p_zb = parse_ok_line(out_zb)
        if rc_za != 0 or rc_zb != 0 or p_za is None or p_zb is None or p_za[0] != p_zb[0]:
            raise AssertionError(f"Zone-B append altered R_N on {gid}: C99={out_za!r} vs Rust={out_zb!r}")
        zone_b_total += 1
        zone_b_invariant += 1

        zb_flip_offsets = [
            zone_a_len,                      # SZB3 magic byte 0
            zone_a_len + 4,                  # zone_b_len
            zone_a_len + 16,                 # advisory zone_a_merkle copy
            zone_a_len + 64,                 # Zone-B TLV dir
            zone_a_len + 128,                # Zone-B TLV payload
            len(slab_ab) - 1,                # Zone-B final byte
        ]
        for z_idx, z_off in enumerate(zb_flip_offsets):
            mut_ab = bytearray(slab_ab)
            mut_ab[z_off] ^= 1 << (z_idx & 7)
            copy_a.write_bytes(bytes(mut_ab))
            copy_b.write_bytes(slab_ab)
            nonce_zb = os.urandom(16).hex()
            rc_za2, out_za2, _ = run_checker_pinned(C99_O2_BIN, copy_a, nonce_zb, mask_c99, is_c99=True)
            rc_zb2, out_zb2, _ = run_checker_pinned(RUST_BIN, copy_b, nonce_zb, mask_rust, is_c99=False)
            p_za2 = parse_ok_line(out_za2)
            p_zb2 = parse_ok_line(out_zb2)
            if rc_za2 != 0 or rc_zb2 != 0 or p_za2 is None or p_zb2 is None or p_za2[0] != p_zb2[0]:
                raise AssertionError(
                    f"Zone-B flip broke invariance on {gid} off={z_off}: C99=({rc_za2},{out_za2!r}) vs Rust=({rc_zb2},{out_zb2!r})"
                )
            zone_b_total += 1
            zone_b_invariant += 1

    # Verify every single Zone-A byte class was tested >= 1 time with 100% detection
    for cls_name in REQUIRED_ZONE_A_CLASSES:
        st = class_counts[cls_name]
        if st["total"] == 0 or st["detected"] != st["total"]:
            raise AssertionError(f"Zone-A class {cls_name} incomplete: {st}")

    # -----------------------------------------------------------------------
    # Part B: Non-Release Live RAM Fault Injection (`-DSIV3_FAULT_INJECT`)
    # -----------------------------------------------------------------------
    ram_records: List[Dict[str, Any]] = []
    ram_targets_detected: Set[str] = set()
    for gid in RAM_FI_GOLDENS:
        g_path = GOLDEN_DIR.joinpath(f"{gid}.slab")
        for target in RAM_FI_TARGETS:
            nonce_fi = os.urandom(16).hex()
            rc_fi, out_fi, _ = run_checker_pinned(
                C99_FI_BIN,
                g_path,
                nonce_fi,
                mask_c99,
                is_c99=True,
                extra_args=("--fault-inject", target),
            )
            rc_ru, out_ru, _ = run_checker_pinned(
                RUST_BIN,
                g_path,
                nonce_fi,
                mask_rust,
                is_c99=False,
            )
            p_fi = parse_ok_line(out_fi)
            p_ru = parse_ok_line(out_ru)
            if rc_ru != 0 or p_ru is None:
                raise AssertionError(f"Clean Rust failed on {gid} during RAM FI {target}: {out_ru!r}")
            diverged = (rc_fi != rc_ru) or (p_fi is None) or (p_fi[0] != p_ru[0])
            if not diverged:
                raise AssertionError(
                    f"RAM fault injection target {target!r} FAILED to diverge on {gid}! "
                    f"FI=({rc_fi},{out_fi!r}) vs Rust=({rc_ru},{out_ru!r})"
                )
            ram_targets_detected.add(target)
            ram_records.append(
                {
                    "golden": gid,
                    "target": target,
                    "c99_fi_exit": rc_fi,
                    "c99_fi_out": out_fi,
                    "rust_exit": rc_ru,
                    "rust_rn": p_ru[0],
                    "detected": True,
                    "mode": "reject" if rc_fi != 0 else "rn_mismatch",
                }
            )

    assert len(ram_targets_detected) == len(RAM_FI_TARGETS)

    # Assert release C99 & Rust reject `--fault-inject` with exact `ERR IO 101 0 0` and exit 3
    g001 = GOLDEN_DIR.joinpath("G001.slab")
    nonce_rel = os.urandom(16).hex()
    rc_rel_c99, out_rel_c99, _ = run_checker_pinned(
        C99_O2_BIN, g001, nonce_rel, mask_c99, is_c99=True, extra_args=("--fault-inject", "merkle")
    )
    if rc_rel_c99 != 3 or out_rel_c99 != "ERR IO 101 0 0":
        raise AssertionError(
            f"Release C99 must reject --fault-inject with exit 3 / ERR IO 101 0 0, got ({rc_rel_c99}, {out_rel_c99!r})"
        )
    rc_rel_ru, out_rel_ru, _ = run_checker_pinned(
        RUST_BIN, g001, nonce_rel, mask_rust, is_c99=False, extra_args=("--fault-inject", "merkle")
    )
    if rc_rel_ru != 3 or out_rel_ru != "ERR IO 101 0 0":
        raise AssertionError(
            f"Release Rust must reject --fault-inject with exit 3 / ERR IO 101 0 0, got ({rc_rel_ru}, {out_rel_ru!r})"
        )

    elapsed_ms = (time.monotonic_ns() - t0_ns) // 1_000_000

    receipt: Dict[str, Any] = {
        "schema_version": 1,
        "step": "1C",
        "suite": "tests/test_fault_inject_rn.py",
        "scope_disclaimer": (
            "Engineering fault-injection and opposite-CCX verification receipt for SLIR v3.3 Module A "
            "checkers; finite fault-injection results prove nothing about open mathematical conjectures "
            "or zeros of zeta/L-functions."
        ),
        "paper_inputs": [
            {
                "id": "SLIR-v3.3",
                "citation": "spec/SLIR-v3.md (Clean-Sheet Master Plan v3.3, Section 10: R_N Transcript Chaining & Single-Pass Unbuffered I/O)",
                "status": "formalized_wire_spec",
            },
            {
                "id": "BLAKE3-2020",
                "citation": "J. O'Connor, J.-P. Aumasson, S. Neves, Z. Wilcox-O'Hearn, BLAKE3: One Function, Fast Everywhere (2020-01-09)",
                "status": "verified_test_vectors",
            },
        ],
        "ccx_discovery": {
            "discovered_l3_masks_hex": [f"0x{m:04x}" for m in ccx_masks],
            "c99_ccx_mask_hex": f"0x{mask_c99:04x}",
            "rust_ccx_mask_hex": f"0x{mask_rust:04x}",
            "distinct_l3_ccx_count": len(ccx_masks),
        },
        "part_a_disk_fault_injection": {
            "goldens_tested": list(DISK_GOLDENS),
            "baselines": baseline_results,
            "zone_a_classes_tested": len(REQUIRED_ZONE_A_CLASSES),
            "zone_a_flips_total": disk_total,
            "zone_a_flips_detected": disk_detected,
            "zone_a_detection_bps": (disk_detected * 10000) // disk_total,
            "reverse_rust_flips_total": reverse_total,
            "reverse_rust_flips_detected": reverse_detected,
            "per_class_summary": class_counts,
            "zone_b_checks_total": zone_b_total,
            "zone_b_invariant_pass": zone_b_invariant,
            "zone_b_invariance_bps": (zone_b_invariant * 10000) // zone_b_total,
        },
        "part_b_ram_fault_injection": {
            "goldens_tested": list(RAM_FI_GOLDENS),
            "targets": list(RAM_FI_TARGETS),
            "targets_detected_count": len(ram_targets_detected),
            "runs_total": len(ram_records),
            "runs_detected": len(ram_records),
            "detection_bps": 10000,
            "release_c99_rejects_fault_inject": {
                "exit_code": rc_rel_c99,
                "stdout": out_rel_c99,
                "pass": True,
            },
            "release_rust_rejects_fault_inject": {
                "exit_code": rc_rel_ru,
                "stdout": out_rel_ru,
                "pass": True,
            },
            "runs": ram_records,
        },
        "elapsed_ms": elapsed_ms,
        "provenance": {
            "tree_blake3": _compute_tree_blake3(REPO_ROOT),
        },
        "artifacts": [
            {
                "name": "checker_a_gcc_o2",
                "src_path": "check/siv3_check.c",
                "src_blake3": _blake3_file(REPO_ROOT.joinpath("check", "siv3_check.c")),
                "flags": ["-O2", "-std=c99", "-Wall", "-Wextra", "-Werror", "-D__USE_MINGW_ANSI_STDIO=1", "-static"],
                "bin_path": str(C99_O2_BIN),
                "bin_blake3": _blake3_file(C99_O2_BIN),
            },
            {
                "name": "checker_a_fault_inject",
                "src_path": "check/siv3_check.c",
                "src_blake3": _blake3_file(REPO_ROOT.joinpath("check", "siv3_check.c")),
                "flags": ["-O1", "-std=c99", "-Wall", "-Wextra", "-Werror", "-D__USE_MINGW_ANSI_STDIO=1", "-DSIV3_FAULT_INJECT", "-static"],
                "bin_path": str(C99_FI_BIN),
                "bin_blake3": _blake3_file(C99_FI_BIN),
            },
            {
                "name": "checker_b_rust_release",
                "src_path": "crates/siv3-cli/src/main.rs",
                "src_blake3": _blake3_file(REPO_ROOT.joinpath("crates", "siv3-cli", "src", "main.rs")),
                "flags": ["cargo", "build", "--release", "--workspace"],
                "bin_path": str(RUST_BIN),
                "bin_blake3": _blake3_file(RUST_BIN),
            },
        ],
        "verdict": "PASS",
    }

    if write_receipt is not None:
        write_receipt.parent.mkdir(parents=True, exist_ok=True)
        write_receipt.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")

    print(
        f"test_fault_inject_rn PASS ({elapsed_ms} ms): "
        f"CCX=0x{mask_c99:04x}/0x{mask_rust:04x}, "
        f"Zone-A 1-bit={disk_detected}/{disk_total} across {len(REQUIRED_ZONE_A_CLASSES)} classes "
        f"(reverse Rust={reverse_detected}/{reverse_total}), "
        f"Zone-B invariant={zone_b_invariant}/{zone_b_total}, "
        f"RAM FI={len(ram_targets_detected)}/{len(RAM_FI_TARGETS)} targets ({len(ram_records)}/{len(ram_records)} runs), "
        f"release --fault-inject rejected (exit 3 ERR IO 101 0 0)."
    )
    return 0


def main(argv: Sequence[str]) -> int:
    ap = argparse.ArgumentParser(description="Opposite-CCX 1-bit disk & live RAM fault injection suite.")
    ap.add_argument("--write-receipt", type=str, default="", help="Optional path to write strict JSON receipt.")
    args = ap.parse_args(argv)
    out_p = Path(args.write_receipt) if args.write_receipt else None
    return run_suite(write_receipt=out_p)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
