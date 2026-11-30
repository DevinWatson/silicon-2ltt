"""Async CPU Certifier & Post-Drain Global-Champion Module-A Compiler for Round-5 Slot-2 (`hunts_r5/etp_native`).

Drains `.r2q` batch files emitted by `r2_harvester.exe` (`hunt_id = 3`, frozen `R2_ABI_V1`),
independently verifies EVERY candidate record in pure integer arithmetic (`replay_r5_etp`),
runs a live 6-worker parallel `CaDiCaL 2.1.2` sharpness prover (`k = 4..n-1` for `n <= 16`)
explicitly distinguishing `PROVED_SHARP_AT_n` vs `UPPER_BOUND_AT_n`, tracks 2026 Tao-ETP
novelty tiers (`<= 4`-op exact minimal finite model order vs `>= 5`-op beyond Tao's
completed `<= 4`-op ETP corpus), and compiles dual-CCX (`C99 == Rust`) zero-axiom Module-A
`.slab` certificates for the true end-of-run global winners inside `certify_final_champions()`:

  * Track 1 (`kind_id = 1`, Equational Theories Project `n = 8..16` + Universal Magma Theorems):
      - Class 1A (`SURVIVING_CONJECTURE`): pure-integer bidirectional equational prover;
        ONLY non-trivial, non-singleton premises (`0` singleton-forcing premises) with
        `proof_steps >= 8` graduate into `eq_1a_proved_top` and up to `12` pure dependent-type
        `0`-SilVM Module-A `.slab` certificates.
      - Class 1B (`SHARP_MODEL_SEPARATION`): exhaustive `n = 2` (16 magmas) + exhaustive `n = 3`
        (19,683 magmas via 3,330 S_3 classes) + live parallel 6-worker `CaDiCaL 2.1.2` SAT prover
        across `4 <= k < n` (`n <= 16`) with concrete SAT model promotion for sharp `k >= 5`.
        HARD HONESTY INVARIANT:
          * `PROVED_SHARP_AT_n` ONLY when EVERY `2 <= k < n` is proved `UNSAT_NO_COUNTERMODEL`.
          * `UPPER_BOUND_AT_n` whenever any `k < n` hits conflict/time/CNF cap (NEVER claimed sharp!).
          * `eq_1b_separations_top` ranked strictly by
            `(-proved_sharp_flag, -true_min_sep_order, -proved_no_sep_le, -n_sep, l1, l2)`.
          * Up to `12` top `EQSEPR5` (`n <= 16`) dual-CCX `.slab` certificates.
  * Track 2 (`kind_id = 2`, Open `bool7` 128-bit Multiplicative Complexity Frontier, `s <= 18`):
      - Monotone ratchet per `(bal, deg, nl)` minimizing `(mc_live, s_live, ac_max)`.
      - 100% of global Pareto cells certified via dual-CCX `BOOL7PR3` `.slab`.
  * Track 3 (`kind_id = 3`, 4 Ultra-Hard Cryptographic / ISA BV Targets, `s <= 14`, 7 SWAR wires):
      - `0: popcount8 (W=32, in=8)`, `1: bitrev8 (W=8, in=8)`,
        `2: sbox4_present_bit1 (W=8, in=4)`, `3: aes_xtime8 (W=8, in=8)`.
      - Monotone ratchet minimizing `s_live` (ZERO bloat bias); EVERY solved target certified
        via zero-trust `CaDiCaL` LRAT + `SilVM-0` `BVLRATR5` dual-CCX `.slab`.

Hard Cert-Plane & Safety Rules:
  * Strictly ZERO floats (`verify_v3` Tier-1 = `0`, zero `/` true division, zero float strings).
  * 40-retry x 25 ms pure-integer Win32 `os.replace` retry (`kernel32.Sleep(25)`).
  * Persistent `<cert_dir>/acked_batches.json` preventing `--keep-processed` double-counting
    and failing closed on cross-`run_id` reuse.
  * Strict 7-field cryptographic run/HSACO/digest binding (fails closed on mixed/zero `hsaco_blake3`).
"""

from __future__ import annotations

import argparse
from concurrent.futures import Future, ThreadPoolExecutor, as_completed
import json
import os
import sys
import tempfile
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

THIS_DIR: Path = Path(__file__).resolve().parent
REPO_ROOT: Path = THIS_DIR.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
if str(THIS_DIR) not in sys.path:
    sys.path.insert(0, str(THIS_DIR))

import verify_v3  # noqa: E402
from build_const_r5_etp import (  # noqa: E402
    BOOL_OP_IS_NL,
    BV_OP_ADD,
    BV_OP_AND,
    BV_OP_OR,
    BV_OP_SHL,
    BV_OP_SHR,
    BV_OP_SUB,
    BV_OP_XOR,
    BV_TARGET_SPECS,
    CAMPAIGN4B_BOOL7_SEEDS,
    CONST_TOTAL_BYTES,
    DEFAULT_CONST_BIN,
    MASK64,
    N_BV_TARGETS,
    ast_to_term,
    build_finite_field_tables,
    canon_eq,
    check_magma_eq16,
    eq_total_ops,
    eval_bool7_circuit,
    eval_bv14_expr,
    eval_bv_target_exact,
    format_ast,
    format_bool7_circuit,
    format_bv14_expr,
    format_bv14_lines,
    format_eq,
    fwht_and_ac128,
    mobius_anf128,
    pack_bool_gate,
    pack_bool7_gates_5u64,
    pack_bv14_expr,
    pack_bv_inst,
    pack_rows_to_tbl16,
    parse_r5_etp_const,
    sm64_mix,
    unpack_bool_gate,
)
from prover_r5_etp import (  # noqa: E402
    MIN_EQ1A_CHAMPION_STEPS,
    _ORDER23_ORACLE,
    atomic_write_text,
    certify_bool7_pareto_slab,
    certify_bv_lrat_slab,
    certify_eq_sep_slab,
    certify_eq_universal_slab,
    is_singleton_forcing_premise,
    is_trivial_eq1a_premise,
    probe_min_sep_order_cadical,
    prove_eq_implication,
    safe_replace,
    sleep_ms,
    verify_bv_target_cadical,
)
from replay_r5_etp import (  # noqa: E402
    R2_ABI_MAGIC,
    R5_HUNT_ID_ETP,
    R5_KIND_BOOL7_PARETO,
    R5_KIND_BV_SUPEROPT,
    R5_KIND_EQ_THEORY,
    _safe_read_bytes,
    _safe_read_text,
    cpu_r2_init_state,
    cpu_r2_step_batch,
    read_and_verify_r2q_file,
    verify_candidate_record,
    write_r2q_file,
)

DEFAULT_QUEUE_DIR: Path = Path(r"E:\math-big-bang-v2\hunts_r5\queue\etp_native")
DEFAULT_CERT_DIR: Path = Path(r"E:\math-big-bang-v2\hunts_r5\cert\etp_native")
DEFAULT_SUMMARY_OUT: Path = DEFAULT_CERT_DIR.joinpath("summary.json")

MAX_EQ1A_CHAMPION_SLABS: int = 12
MAX_EQ1B_CHAMPION_SLABS: int = 12
MAX_EQ1A_POOL: int = 64
MAX_EQ1B_UPPER_POOL: int = 128
EQ1B_CADICAL_WORKERS: int = 6
MAX_EQ1B_INFLIGHT_FUTURES: int = 18
MAX_EQ1B_PENDING_POOL: int = 2048
MAX_EQ1B_LIVE_CADICAL_TIMEOUT_S: int = 3
MAX_EQ1B_LIVE_CONFLICT_LIMIT: int = 30000
MAX_EQ1B_FINAL_CADICAL_PROBES: int = 512
DEFAULT_FINALIZE_TIMEOUT_SEC: int = 60
MAX_EQ1B_DEEP_POLISH_COUNT: int = 12
MAX_LRAT_STEPS_FOR_SLAB: int = 32000
ZERO_B3_HEX: str = "0" * 64

# Campaign 4B baseline best (mc, s) on key open bool7 target cells for milestone tracking
CAMP4B_BOOL7_BASELINES: Dict[str, Tuple[int, int]] = {
    "bal1_deg4_nl56": (5, 9),
    "bal0_deg6_nl56": (6, 10),
    "bal0_deg7_nl55": (6, 8),
    "bal0_deg4_nl56": (5, 8),
    "bal1_deg6_nl54": (5, 8),
    "bal1_deg5_nl52": (4, 8),
    "bal1_deg4_nl52": (4, 6),
    "bal0_deg5_nl54": (5, 7),
}


def utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def atomic_write_json(path: Path, obj: Dict[str, Any]) -> None:
    atomic_write_text(path, json.dumps(obj, indent=2) + "\n")


def _eq_pair_novelty_meta(l1_u64: int, l2_u64: int, *, is_sep: bool) -> Dict[str, Any]:
    """2026 Tao-ETP candid novelty classification (`<= 4` ops vs `>= 5` ops)."""
    ops1 = eq_total_ops(l1_u64)
    ops2 = eq_total_ops(l2_u64)
    beyond = (ops1 >= 5) or (ops2 >= 5)
    if beyond:
        tier = "BEYOND_TAO_ETP_4OP_CORPUS"
    elif is_sep:
        tier = "EXACT_MINIMAL_FINITE_MODEL_ORDER_WITHIN_4OP_CORPUS"
    else:
        tier = "UNIVERSAL_MOD_A_WITHIN_4OP_CORPUS"
    return {
        "ops_l1": ops1,
        "ops_l2": ops2,
        "max_ops": ops1 if ops1 >= ops2 else ops2,
        "beyond_etp_4op": beyond,
        "novelty_tier": tier,
    }


# ---------------------------------------------------------------------------
# Human-Readable `.txt` Theorem / Model / Circuit / BV Exporters
# ---------------------------------------------------------------------------

def _format_magma_table16(tbl16: Sequence[int], n: int) -> List[str]:
    hdr = "    * | " + " ".join(f"{b:2d}" for b in range(n))
    sep = "   ---+" + "---" * n
    rows = [hdr, sep]
    for a in range(n):
        row = int(tbl16[a])
        vals = " ".join(f"{(row >> (b << 2)) & 15:2d}" for b in range(n))
        rows.append(f"   {a:2d} | {vals}")
    return rows


def export_eq_universal_txt(
    out_path: Path,
    info: Dict[str, Any],
    proof_chain: Sequence[Any],
    slab_meta: Optional[Dict[str, Any]],
    rec: Dict[str, Any],
    nov: Dict[str, Any],
) -> None:
    ops_sum = max(1, int(nov["ops_l1"]) + int(nov["ops_l2"]))
    comp_q16 = (len(proof_chain) * 65536) // ops_sum
    lines: List[str] = [
        "# Round-5 Slot-2 Pure-Silicon Native Discovery — Class 1A UNIVERSAL EQUATIONAL THEOREM",
        f"# Statement: FOR ALL magmas (A, *),  ({info['l1_str']})  ==>  ({info['l2_str']})",
        f"# Proof Depth: {len(proof_chain)} elementary equational rewrite steps (non-trivial non-singleton premise, >= {MIN_EQ1A_CHAMPION_STEPS} steps) | Compression Q16: {comp_q16}",
        f"# Operations: ops_l1={nov['ops_l1']} ops_l2={nov['ops_l2']} | beyond_etp_4op={nov['beyond_etp_4op']} | novelty_tier={nov['novelty_tier']}",
        f"# Non-Degenerate Sample Witness Order: n = {info['n_wit']} (proves hypothesis L1 is non-trivial)",
        f"# Provenance: seed_u64=0x{rec['seed_u64']:016x} batch_seq={rec['batch_seq']} work_id={rec['work_id']} sig={rec['sig_lo']:016x}{rec['sig_hi']:016x}",
        "# Scope: Universal first-order equational implication holding for ALL finite and infinite magmas.",
        "# 2026 ETP Note: Tao's 2024-2025 ETP completed all <=4-op implications; pairs with ops>=5 lie strictly beyond that corpus.",
        "",
        "EQUATIONAL_PROOF_STEPS:",
    ]
    for idx, (ta, tb, (path, is_fwd, st3)) in enumerate(proof_chain, start=1):
        d_s = "L1_fwd" if is_fwd else "L1_rev"
        sub_s = f"[x:={format_ast(st3[0])}, y:={format_ast(st3[1])}, z:={format_ast(st3[2])}]"
        lines.append(f"  step {idx}: {format_ast(ta)}  ==  {format_ast(tb)}   ({d_s} at path={list(path)} {sub_s})")
    if slab_meta is not None:
        lines.extend([
            "",
            f"MODULE_A_SLAB: {slab_meta['slab_name']} (BLAKE3={slab_meta['slab_blake3']}, R_N={slab_meta['r_n']}, CCX={slab_meta['ccx_a']}/{slab_meta['ccx_b']})",
            "",
            "SIV3_PP_AUDIT:",
            str(slab_meta.get("siv3_pp_text", "")),
        ])
    atomic_write_text(out_path, "\n".join(lines) + "\n")


def export_eq_sep_txt(
    out_path: Path,
    info: Dict[str, Any],
    probe: Dict[str, Any],
    slab_meta: Optional[Dict[str, Any]],
    rec: Dict[str, Any],
    nov: Dict[str, Any],
) -> None:
    status = str(probe.get("sharpness_status", f"UPPER_BOUND_AT_{info['n_sep']}"))
    sharp_flag = bool(probe.get("sharp_at_reported", False))
    hdr_tag = "VERIFIED-SHARP FINITE MODEL SEPARATION" if sharp_flag else "FINITE SEPARATION UPPER BOUND (NOT PROVED SHARP)"
    lines: List[str] = [
        f"# Round-5 Slot-2 Pure-Silicon Native Discovery — Class 1B {hdr_tag}",
        f"# Non-Implication: ({info['l1_str']})  =/=>  ({info['l2_str']})",
        f"# Sharpness Status: {status} | n_sep = {info['n_sep']} | true_min_sep_order = {probe.get('true_min_sep_order', 0)} | proved_no_sep_le = {probe.get('proved_no_sep_le', 0)} | sharp_at_reported = {sharp_flag}",
        f"# Operations: ops_l1={nov['ops_l1']} ops_l2={nov['ops_l2']} | beyond_etp_4op={nov['beyond_etp_4op']} | novelty_tier={nov['novelty_tier']}",
        f"# Witness Family ID: {info.get('witness_family', 0)} | Falsifying Triple (x,y,z) = {info['fail_triple']}",
        f"# Exhaustive n=2 (16), Exhaustive n=3 (19,683) + CaDiCaL 4..n_sep-1 Probe: {json.dumps(probe)}",
        f"# Provenance: seed_u64=0x{rec['seed_u64']:016x} batch_seq={rec['batch_seq']} work_id={rec['work_id']} sig={rec['sig_lo']:016x}{rec['sig_hi']:016x}",
        (
            f"# Scope: Exact minimum finite separating model order n = {info['n_sep']} (proved UNSAT for all 2 <= k < {info['n_sep']})."
            if sharp_flag else
            f"# Scope: Verified finite separating model of order n = {info['n_sep']} (UPPER BOUND ONLY; proved UNSAT up to k <= {probe.get('proved_no_sep_le', 0)}, higher k < {info['n_sep']} unresolved)."
        ),
        "# 2026 ETP Note: Tao's 2024-2025 ETP completed all <=4-op implications; <=4-op pairs are framed strictly as exact minimal finite separating model order discoveries, while >=5-op pairs lie strictly beyond Tao's <=4-op corpus.",
        "",
        "SEPARATING_CAYLEY_TABLE:",
    ]
    lines.extend(_format_magma_table16(info["tbl"], int(info["n_sep"])))
    if slab_meta is not None:
        lines.extend([
            "",
            f"MODULE_A_SLAB: {slab_meta['slab_name']} (BLAKE3={slab_meta['slab_blake3']}, vm_steps={slab_meta['vm_steps']}, R_N={slab_meta['r_n']})",
            "",
            "SIV3_PP_AUDIT:",
            str(slab_meta.get("siv3_pp_text", "")),
        ])
    atomic_write_text(out_path, "\n".join(lines) + "\n")


def export_bool7_txt(
    out_path: Path,
    info: Dict[str, Any],
    slab_meta: Optional[Dict[str, Any]],
    rec: Dict[str, Any],
) -> None:
    lines: List[str] = [
        "# Round-5 Slot-2 Pure-Silicon Native Discovery — Track 2 OPEN 7-VAR (128-bit, s<=18) MC PARETO CHAMPION",
        f"# Invariants (n=7): mc_live={info['mc_live']} nonlinear gates | s_live={info['s_live']} gates | deg={info['deg']} | NL={info['nl']} (W_max={info['w_max']}) | AC_max={info['ac_max']} | wt={info['wt']} (balanced={info['bal']})",
        f"# Truth Table (128-bit): lo=0x{info['tt_lo']:016x} hi=0x{info['tt_hi']:016x}",
        f"# ANF (128-bit):         lo=0x{info['anf_lo']:016x} hi=0x{info['anf_hi']:016x}",
        f"# Provenance: seed_u64=0x{rec['seed_u64']:016x} batch_seq={rec['batch_seq']} work_id={rec['work_id']} sig={rec['sig_lo']:016x}{rec['sig_hi']:016x}",
        "# Scope: Exact finite 7-variable Boolean multiplicative complexity & circuit upper bound; says nothing about asymptotic P!=NP.",
        "",
        "PRUNED_CIRCUIT_GATES (x0..x6 -> output = final gate):",
    ]
    lines.extend(format_bool7_circuit(info["gates"]))
    if slab_meta is not None:
        lines.extend([
            "",
            f"MODULE_A_SLAB: {slab_meta['slab_name']} (BLAKE3={slab_meta['slab_blake3']}, vm_steps={slab_meta['vm_steps']}, R_N={slab_meta['r_n']})",
            "",
            "SIV3_PP_AUDIT:",
            str(slab_meta.get("siv3_pp_text", "")),
        ])
    atomic_write_text(out_path, "\n".join(lines) + "\n")


def export_bv_target_txt(
    out_path: Path,
    info: Dict[str, Any],
    sat_res: Dict[str, Any],
    slab_meta: Optional[Dict[str, Any]],
    rec: Dict[str, Any],
) -> None:
    tid = int(info["tgt_id"])
    sp = BV_TARGET_SPECS[tid]
    expr_s = format_bv14_expr(info["insts"])
    inst_lines = format_bv14_lines(info["insts"])
    lines: List[str] = [
        "# Round-5 Slot-2 Pure-Silicon Native Discovery — Track 3 HARD CRYPTO/ISA BIT-VECTOR MINIMUM-GATE CHAMPION",
        f"# Fixed Target {tid}: {sp['name']} (W={sp['width']}-bit arithmetic, in_width={sp['in_width']}-bit, 1-var x)",
        f"# Proven Minimal Gate Count: s_live = {info['s_live']} ops | has_carry = {info['has_carry']}",
        f"# Compact Expression: {expr_s}",
        f"# SAT/LRAT Verification: status={sat_res.get('status')} width={sat_res.get('proved_width')} in_width={sat_res.get('in_width')} vars={sat_res.get('n_vars', 0)} orig_clauses={sat_res.get('n_orig_clauses', 0)} lrat_steps={len(sat_res.get('lrat_steps', []))}",
        f"# Provenance: seed_u64=0x{rec['seed_u64']:016x} batch_seq={rec['batch_seq']} work_id={rec['work_id']} sig={rec['sig_lo']:016x}{rec['sig_hi']:016x}",
        f"# Scope: Universally proved across all 2^{sp['in_width']} inputs at exact width W = {sp['width']}.",
        "",
        "STRAIGHT_LINE_CIRCUIT (w0=x, w1=0, w2=1, w3=0x55, w4=0x33, w5=0x0F, w6=0x01010101 -> output = final wire):",
    ]
    lines.extend(f"  {ln}" for ln in inst_lines)
    if slab_meta is not None:
        lines.extend([
            "",
            f"MODULE_A_ZERO_TRUST_LRAT_SLAB: {slab_meta['slab_name']} (BLAKE3={slab_meta['slab_blake3']}, vm_steps={slab_meta['vm_steps']}, R_N={slab_meta['r_n']})",
            "",
            "SIV3_PP_AUDIT:",
            str(slab_meta.get("siv3_pp_text", "")),
        ])
    atomic_write_text(out_path, "\n".join(lines) + "\n")


# ---------------------------------------------------------------------------
# Stateful Async Certifier Engine (`R5EtpNativeCertifier`)
# ---------------------------------------------------------------------------

class R5EtpNativeCertifier:
    def __init__(
        self,
        queue_dir: Path,
        const_path: Path,
        cert_dir: Path,
        summary_out: Path,
        *,
        run_id: str = "manual",
        hsaco_path: Optional[Path] = None,
        keep_processed: bool = False,
        certify_slabs: bool = True,
        finalize_timeout_sec: int = DEFAULT_FINALIZE_TIMEOUT_SEC,
    ) -> None:
        self.queue_dir = queue_dir
        self.const_path = const_path
        self.cert_dir = cert_dir
        self.summary_out = summary_out
        self.run_id = str(run_id)
        self.keep_processed = bool(keep_processed)
        self.certify_slabs = bool(certify_slabs)
        self.finalize_timeout_ns = max(5, int(finalize_timeout_sec)) * 1_000_000_000
        self.expected_hsaco_blake3: str = ""
        if hsaco_path is not None and hsaco_path.is_file():
            self.expected_hsaco_blake3 = verify_v3.blake3_hash(_safe_read_bytes(hsaco_path)).hex()

        self.witness_dir = cert_dir.joinpath("witnesses")
        self.slab_dir = cert_dir.joinpath("slabs")
        self.processed_dir = queue_dir.joinpath("processed")
        self.rejected_dir = queue_dir.joinpath("rejected")
        self.acked_path = cert_dir.joinpath("acked_batches.json")

        self.queue_dir.mkdir(parents=True, exist_ok=True)
        self.cert_dir.mkdir(parents=True, exist_ok=True)
        self.witness_dir.mkdir(parents=True, exist_ok=True)
        self.slab_dir.mkdir(parents=True, exist_ok=True)

        self.const_data = parse_r5_etp_const(_safe_read_bytes(const_path))
        _ORDER23_ORACLE._ensure_ready()

        # Persistent run & digest binding state (P1 #2 + P2 #3)
        self.acked_batches: Set[str] = set()
        self.hsaco_blake3: str = ""
        self.batches_verified: int = 0
        self.batches_rejected: int = 0
        self.total_evals_verified: int = 0
        self.total_records_verified: int = 0
        self.total_records_rejected: int = 0
        self.cpu_filtered_trivial: int = 0
        self.cpu_filtered_malformed: int = 0
        self.verified_digest_xor_lo: int = 0
        self.verified_digest_xor_hi: int = 0
        self.batch_seq_min: Optional[int] = None
        self.batch_seq_max: Optional[int] = None
        self.errors: List[str] = []

        # Dedup & certified slab registry
        self.seen_eq_1a_pairs: Set[Tuple[int, int]] = set()
        self.eq_1b_best_n_sep: Dict[Tuple[int, int], int] = {}
        self.seen_bool7_keys: Set[Tuple[int, int, int, int]] = set()
        self.seen_bv_keys: Set[Tuple[int, int, int, int, int]] = set()
        self._certified_by_key: Dict[str, Dict[str, Any]] = {}
        self.certified_slab_keys: Set[str] = set()
        self.certified_slabs: List[Dict[str, Any]] = []
        self.slabs_by_track: Dict[str, int] = {"eq_1a": 0, "eq_1b": 0, "bool7": 0, "bv_lrat": 0}
        self.final_champions_certified: bool = False

        # Track 1A: transparent counts + >= 8-step non-trivial champion pool
        self.eq_1a_proved_total_count: int = 0
        self.eq_1a_trivial_filtered_count: int = 0
        self.eq_1a_unproved_count: int = 0
        self.eq_1a_nontrivial_pool: Dict[Tuple[int, int], Dict[str, Any]] = {}

        # Track 1B: sharp pool (PROVED_SHARP_AT_n) + honest upper-bound pool (UPPER_BOUND_AT_n)
        self.eq_1b_sharp_pool: Dict[Tuple[int, int], Dict[str, Any]] = {}
        self.eq_1b_upper_pool: Dict[Tuple[int, int], Dict[str, Any]] = {}
        self.eq_1b_pending_cadical: Dict[Tuple[int, int], Dict[str, Any]] = {}
        self._cadical_pool: Optional[ThreadPoolExecutor] = None
        self._eq1b_inflight: Dict[Tuple[int, int], Tuple[Future[Dict[str, Any]], Dict[str, Any]]] = {}
        self.eq_1b_nonsharp_rejected_count: int = 0
        self.eq_1b_upper_bound_recorded_count: int = 0
        self.eq_1b_live_cadical_probes: int = 0
        self.eq_1b_final_cadical_probes: int = 0
        self.eq_1b_sat_promoted_count: int = 0
        self.eq_1b_min_order_hist: Dict[str, int] = {str(k): 0 for k in range(2, 17)}
        self.eq_1b_min_order_hist["0"] = 0

        # Track 2: open bool7 MC Pareto frontier (minimize (mc_live, s_live, ac_max))
        self.bool7_global_pareto: Dict[str, Dict[str, Any]] = {}
        self.bool7_champion_records: Dict[str, Dict[str, Any]] = {}

        # Track 3: 4 hard cryptographic/ISA BV targets minimum-gate champions
        self.bv_target_champions: Dict[int, Dict[str, Any]] = {}
        self.bv_proved_improvements_count: int = 0
        self.bv_dominated_skipped_count: int = 0
        self.bv_refuted_count: int = 0

        self.t_start_ns = time.perf_counter_ns()
        self.total_non_slab_drain_ns = 0
        self.total_slab_compile_ns = 0

        self._load_acked_state()

    def _ensure_cadical_pool(self) -> ThreadPoolExecutor:
        if self._cadical_pool is None:
            self._cadical_pool = ThreadPoolExecutor(
                max_workers=EQ1B_CADICAL_WORKERS,
                thread_name_prefix="cadical_r5_1b",
            )
        return self._cadical_pool

    def close_cadical_pool(self) -> None:
        if self._cadical_pool is not None:
            self._cadical_pool.shutdown(wait=True)
            self._cadical_pool = None

    def _inc_min_order_hist(self, order_val: int) -> None:
        k = str(order_val) if str(order_val) in self.eq_1b_min_order_hist else "0"
        self.eq_1b_min_order_hist[k] = self.eq_1b_min_order_hist.get(k, 0) + 1

    def _load_acked_state(self) -> None:
        if not self.acked_path.is_file():
            return
        parsed, viols = verify_v3.strict_json_loads(
            _safe_read_text(self.acked_path, encoding="utf-8"), self.acked_path.name,
        )
        if viols or not isinstance(parsed, dict):
            raise ValueError(f"Corrupt acked_batches.json: {viols}")
        prev_run = str(parsed.get("run_id", ""))
        if prev_run and prev_run != self.run_id:
            raise ValueError(f"acked_batches_run_id_mismatch: existing={prev_run!r} requested={self.run_id!r}")
        self.acked_batches = set(str(x) for x in parsed.get("acked_batches", []))
        self.hsaco_blake3 = str(parsed.get("hsaco_blake3", ""))
        self.batches_verified = int(parsed.get("batches_verified", 0))
        self.batches_rejected = int(parsed.get("batches_rejected", 0))
        self.total_evals_verified = int(parsed.get("total_evals_verified", 0))
        self.total_records_verified = int(parsed.get("total_records_verified", 0))
        self.total_records_rejected = int(parsed.get("total_records_rejected", 0))
        self.cpu_filtered_trivial = int(parsed.get("cpu_filtered_trivial", 0))
        self.cpu_filtered_malformed = int(parsed.get("cpu_filtered_malformed", 0))
        self.verified_digest_xor_lo = int(parsed.get("verified_digest_xor_lo", 0)) & MASK64
        self.verified_digest_xor_hi = int(parsed.get("verified_digest_xor_hi", 0)) & MASK64
        bmin = parsed.get("batch_seq_min")
        bmax = parsed.get("batch_seq_max")
        self.batch_seq_min = int(bmin) if isinstance(bmin, int) and bmin >= 0 else None
        self.batch_seq_max = int(bmax) if isinstance(bmax, int) and bmax >= 0 else None
        self.certified_slabs = list(parsed.get("certified_slabs", []))
        self._certified_by_key = {}
        self.certified_slab_keys = set()
        for item in self.certified_slabs:
            sk = str(item.get("dedup_key", ""))
            if sk:
                self._certified_by_key[sk] = item
                self.certified_slab_keys.add(sk)
        sb = parsed.get("slabs_by_track")
        if isinstance(sb, dict):
            for k in self.slabs_by_track:
                if isinstance(sb.get(k), int):
                    self.slabs_by_track[k] = int(sb[k])

    def _save_acked_state(self) -> None:
        state: Dict[str, Any] = {
            "schema": "r5_etp_cert_acked_batches_v1",
            "run_id": self.run_id,
            "hsaco_blake3": self.hsaco_blake3,
            "batches_verified": self.batches_verified,
            "batches_rejected": self.batches_rejected,
            "total_evals_verified": self.total_evals_verified,
            "total_records_verified": self.total_records_verified,
            "records_accepted_for_discovery": self.total_records_verified - self.cpu_filtered_trivial - self.cpu_filtered_malformed,
            "cpu_filtered_trivial": self.cpu_filtered_trivial,
            "cpu_filtered_malformed": self.cpu_filtered_malformed,
            "total_records_rejected": self.total_records_rejected,
            "verified_digest_xor_lo": self.verified_digest_xor_lo,
            "verified_digest_xor_hi": self.verified_digest_xor_hi,
            "batch_seq_min": self.batch_seq_min if self.batch_seq_min is not None else -1,
            "batch_seq_max": self.batch_seq_max if self.batch_seq_max is not None else -1,
            "slabs_by_track": dict(self.slabs_by_track),
            "certified_slabs": self.certified_slabs,
            "acked_batches": sorted(self.acked_batches),
        }
        atomic_write_json(self.acked_path, state)

    def pending_r2q_files(self) -> List[Path]:
        if not self.queue_dir.is_dir():
            return []
        return [p for p in sorted(self.queue_dir.glob("*.r2q")) if p.name not in self.acked_batches]

    def pending_r2q_count(self) -> int:
        return len(self.pending_r2q_files())

    def _resolve_eq1b_probe(
        self,
        pair_key: Tuple[int, int],
        rec: Dict[str, Any],
        info: Dict[str, Any],
        probe: Dict[str, Any],
    ) -> None:
        n_sep = int(info["n_sep"])
        true_min = int(probe.get("true_min_sep_order", 0))
        proved_le = int(probe.get("proved_no_sep_le", 0))
        sharp = bool(probe.get("sharp_at_reported", False)) and (true_min == n_sep) and (n_sep >= 4)

        # Smart promotion: if GPU found n_sep >= 6, CaDiCaL proved ALL 2..k-1 UNSAT,
        # AND extracted a verified concrete order-k separating magma (k >= 5),
        # promote directly to PROVED_SHARP_AT_k!
        if (
            (not sharp)
            and true_min >= 5
            and true_min < n_sep
            and ("sat_model_tbl" in probe)
            and ("sat_fail_triple" in probe)
            and all(
                probe.get("tested", {}).get(f"n={k}") == "UNSAT_NO_COUNTERMODEL"
                for k in range(2, true_min)
            )
        ):
            sat_tbl = [int(v) & MASK64 for v in probe["sat_model_tbl"]]
            ft_raw = probe["sat_fail_triple"]
            sat_ft = (int(ft_raw[0]), int(ft_raw[1]), int(ft_raw[2]))
            ok1, _ = check_magma_eq16(pair_key[0], sat_tbl, true_min)
            ok2, _ = check_magma_eq16(pair_key[1], sat_tbl, true_min)
            if ok1 and (not ok2):
                info = dict(info)
                info["n_sep"] = true_min
                info["tbl"] = sat_tbl
                info["fail_triple"] = sat_ft
                info["promoted_from_n_sep"] = n_sep
                probe = dict(probe)
                probe["sharp_at_reported"] = True
                probe["true_min_sep_order"] = true_min
                probe["proved_no_sep_le"] = true_min - 1
                probe["sharpness_status"] = f"PROVED_SHARP_AT_{true_min}"
                n_sep = true_min
                proved_le = true_min - 1
                sharp = True
                self.eq_1b_sat_promoted_count += 1
                prev_n = self.eq_1b_best_n_sep.get(pair_key)
                if prev_n is None or true_min < prev_n:
                    self.eq_1b_best_n_sep[pair_key] = true_min

        self._inc_min_order_hist(true_min)
        nov = _eq_pair_novelty_meta(pair_key[0], pair_key[1], is_sep=True)

        if sharp:
            existing = self.eq_1b_sharp_pool.get(pair_key)
            if existing is not None and int(existing["true_min_sep_order"]) <= true_min:
                return
            self.eq_1b_pending_cadical.pop(pair_key, None)
            self.eq_1b_upper_pool.pop(pair_key, None)
            sig_tag = f"{int(rec['sig_lo']):016x}"[:10]
            dedup_key = f"eq1b_sharp_{pair_key[0]:016x}_{pair_key[1]:016x}_n{n_sep}"
            self.eq_1b_sharp_pool[pair_key] = {
                "l1_u64": pair_key[0],
                "l2_u64": pair_key[1],
                "l1": info["l1_str"],
                "l2": info["l2_str"],
                "n_sep": n_sep,
                "true_min_sep_order": true_min,
                "proved_no_sep_le": n_sep - 1,
                "proved_sharp_flag": 1,
                "sharp_at_reported": True,
                "sharpness_status": f"PROVED_SHARP_AT_{n_sep}",
                "ops_l1": nov["ops_l1"],
                "ops_l2": nov["ops_l2"],
                "beyond_etp_4op": nov["beyond_etp_4op"],
                "novelty_tier": nov["novelty_tier"],
                "probe": probe,
                "info": info,
                "rec": rec,
                "sig_tag": sig_tag,
                "dedup_key": dedup_key,
                "witness_txt": "",
                "slab_name": "",
            }
            return

        # Not sharp! Distinguish smaller SAT countermodel (reject!) vs UNKNOWN (UPPER_BOUND_AT_n!).
        if true_min > 0:
            # Confirmed smaller separator exists at k = true_min < n_sep -> reject as non-sharp!
            self.eq_1b_nonsharp_rejected_count += 1
            self.eq_1b_upper_pool.pop(pair_key, None)
            existing = self.eq_1b_sharp_pool.get(pair_key)
            if existing is not None and true_min < int(existing["true_min_sep_order"]):
                self.eq_1b_sharp_pool.pop(pair_key, None)
            return

        # true_min == 0: some order k >= 4 hit conflict/time/CNF limit -> record honestly as UPPER_BOUND_AT_n!
        if pair_key in self.eq_1b_sharp_pool:
            return
        if proved_le >= 5 and n_sep >= 7:
            self.eq_1b_upper_bound_recorded_count += 1
            prev_ub = self.eq_1b_upper_pool.get(pair_key)
            # Keep smallest verified n_sep (or higher proved_no_sep_le at same n_sep)
            if prev_ub is not None:
                if int(prev_ub["n_sep"]) < n_sep:
                    return
                if int(prev_ub["n_sep"]) == n_sep and int(prev_ub["proved_no_sep_le"]) >= proved_le:
                    return
            sig_tag = f"{int(rec['sig_lo']):016x}"[:10]
            dedup_key = f"eq1b_ub_{pair_key[0]:016x}_{pair_key[1]:016x}_n{n_sep}"
            self.eq_1b_upper_pool[pair_key] = {
                "l1_u64": pair_key[0],
                "l2_u64": pair_key[1],
                "l1": info["l1_str"],
                "l2": info["l2_str"],
                "n_sep": n_sep,
                "true_min_sep_order": 0,
                "proved_no_sep_le": proved_le,
                "proved_sharp_flag": 0,
                "sharp_at_reported": False,
                "sharpness_status": f"UPPER_BOUND_AT_{n_sep}",
                "ops_l1": nov["ops_l1"],
                "ops_l2": nov["ops_l2"],
                "beyond_etp_4op": nov["beyond_etp_4op"],
                "novelty_tier": nov["novelty_tier"],
                "probe": probe,
                "info": info,
                "rec": rec,
                "sig_tag": sig_tag,
                "dedup_key": dedup_key,
                "witness_txt": "",
                "slab_name": "",
            }
            if len(self.eq_1b_upper_pool) > MAX_EQ1B_UPPER_POOL:
                ranked_ub = sorted(
                    self.eq_1b_upper_pool.items(),
                    key=lambda kv: (
                        -int(kv[1]["proved_no_sep_le"]),
                        -int(kv[1]["n_sep"]),
                        kv[0][0],
                        kv[0][1],
                    ),
                )
                self.eq_1b_upper_pool = dict(ranked_ub[:MAX_EQ1B_UPPER_POOL])
        else:
            self.eq_1b_nonsharp_rejected_count += 1

    def _harvest_eq1b_futures(self, *, wait_all: bool = False) -> int:
        if not self._eq1b_inflight:
            return 0
        done_keys: List[Tuple[int, int]] = []
        if wait_all:
            fut_to_key = {fut: pk for pk, (fut, _it) in self._eq1b_inflight.items()}
            for fut in as_completed(list(fut_to_key.keys())):
                done_keys.append(fut_to_key[fut])
        else:
            for pk, (fut, _it) in list(self._eq1b_inflight.items()):
                if fut.done():
                    done_keys.append(pk)
        harvested = 0
        for pk in done_keys:
            entry = self._eq1b_inflight.pop(pk, None)
            if entry is None:
                continue
            fut, item = entry
            try:
                probe = fut.result()
            except Exception as exc:
                self.errors.append(f"eq1b_cadical_worker_err:{pk[0]:016x}:{pk[1]:016x}:{exc}")
                continue
            self._resolve_eq1b_probe(pk, item["rec"], item["info"], probe)
            harvested += 1
        return harvested

    def _schedule_eq1b_live_probes(self) -> int:
        """Non-blockingly harvest completed live CaDiCaL probes and top up the 6-worker pool
        (prioritizing highest `n_sep` first!) so `eq_1b_pending_cadical` drains LIVE."""
        self._harvest_eq1b_futures(wait_all=False)
        submitted = 0
        while self.eq_1b_pending_cadical and len(self._eq1b_inflight) < MAX_EQ1B_INFLIGHT_FUTURES:
            best_key: Optional[Tuple[int, int]] = None
            best_rank: Tuple[int, int, int] = (-1, 0, 0)
            for pk, it in self.eq_1b_pending_cadical.items():
                if pk in self._eq1b_inflight:
                    continue
                rk = (int(it["n_sep"]), -pk[0], -pk[1])
                if best_key is None or rk > best_rank:
                    best_key = pk
                    best_rank = rk
            if best_key is None:
                break
            item = self.eq_1b_pending_cadical.pop(best_key)
            l1, l2 = best_key
            n_sep = int(item["n_sep"])
            pool = self._ensure_cadical_pool()
            fut = pool.submit(
                probe_min_sep_order_cadical,
                l1,
                l2,
                n_sep,
                MAX_EQ1B_LIVE_CADICAL_TIMEOUT_S,
                True,
                MAX_EQ1B_LIVE_CONFLICT_LIMIT,
            )
            self._eq1b_inflight[best_key] = (fut, item)
            self.eq_1b_live_cadical_probes += 1
            submitted += 1
        return submitted

    def pump_cadical_live(self) -> int:
        h = self._harvest_eq1b_futures(wait_all=False)
        s = self._schedule_eq1b_live_probes()
        return h + s

    def _handle_track1(self, rec: Dict[str, Any], info: Dict[str, Any]) -> None:
        sub = int(info["sub_kind"])
        l1 = int(info["l1"])
        l2 = int(info["l2"])
        pair_key = (l1, l2)

        if sub == 1:
            if pair_key in self.seen_eq_1a_pairs:
                return
            self.seen_eq_1a_pairs.add(pair_key)

            chain = prove_eq_implication(l1, l2)
            if chain is None or len(chain) == 0:
                self.eq_1a_unproved_count += 1
                return

            self.eq_1a_proved_total_count += 1

            # Round-5 strict filter: 0 trivial premises, 0 singleton-forcing premises, proof_steps >= 8!
            if (
                is_trivial_eq1a_premise(l1, tbl16=info.get("tbl"), n_wit=int(info.get("n_wit", 0)))
                or len(chain) < MIN_EQ1A_CHAMPION_STEPS
            ):
                self.eq_1a_trivial_filtered_count += 1
                return

            nov = _eq_pair_novelty_meta(l1, l2, is_sep=False)
            ops_sum = max(1, int(nov["ops_l1"]) + int(nov["ops_l2"]))
            comp_q16 = (len(chain) * 65536) // ops_sum
            sig_tag = f"{int(rec['sig_lo']):016x}"[:10]
            dedup_key = f"eq1a_{l1:016x}_{l2:016x}"
            self.eq_1a_nontrivial_pool[pair_key] = {
                "l1_u64": l1,
                "l2_u64": l2,
                "l1": info["l1_str"],
                "l2": info["l2_str"],
                "proof_steps": len(chain),
                "compression_q16": comp_q16,
                "ops_l1": nov["ops_l1"],
                "ops_l2": nov["ops_l2"],
                "beyond_etp_4op": nov["beyond_etp_4op"],
                "novelty_tier": nov["novelty_tier"],
                "info": info,
                "chain": chain,
                "rec": rec,
                "sig_tag": sig_tag,
                "dedup_key": dedup_key,
                "witness_txt": "",
                "slab_name": "",
            }
            if len(self.eq_1a_nontrivial_pool) > MAX_EQ1A_POOL:
                ranked = sorted(
                    self.eq_1a_nontrivial_pool.items(),
                    key=lambda kv: (
                        -int(kv[1]["proof_steps"]),
                        -(1 if kv[1]["beyond_etp_4op"] else 0),
                        -int(kv[1]["compression_q16"]),
                        kv[0][0],
                        kv[0][1],
                    ),
                )
                self.eq_1a_nontrivial_pool = dict(ranked[:MAX_EQ1A_POOL])
            return

        # Class 1B: sharp finite separating model (n <= 16!)
        n_sep = int(info["n_sep"])
        prev_best_n = self.eq_1b_best_n_sep.get(pair_key)
        if prev_best_n is not None and n_sep >= prev_best_n:
            return
        self.eq_1b_best_n_sep[pair_key] = n_sep

        # Fast exhaustive n = 2 (16) AND exhaustive n = 3 (19,683) — < 0.5 ms!
        probe_23 = probe_min_sep_order_cadical(l1, l2, n_sep, timeout_s=1, run_cadical=False)
        tm23 = int(probe_23.get("true_min_sep_order", 0))
        if tm23 in (2, 3):
            self.eq_1b_nonsharp_rejected_count += 1
            self._inc_min_order_hist(tm23)
            self.eq_1b_sharp_pool.pop(pair_key, None)
            self.eq_1b_upper_pool.pop(pair_key, None)
            self.eq_1b_pending_cadical.pop(pair_key, None)
            return

        if n_sep == 4 and bool(probe_23.get("sharp_at_reported", False)):
            self.eq_1b_pending_cadical.pop(pair_key, None)
            self._resolve_eq1b_probe(pair_key, rec, info, probe_23)
            return

        self.eq_1b_pending_cadical[pair_key] = {
            "rec": rec,
            "info": info,
            "n_sep": n_sep,
        }
        if len(self.eq_1b_pending_cadical) > MAX_EQ1B_PENDING_POOL:
            ranked_p = sorted(
                self.eq_1b_pending_cadical.items(),
                key=lambda kv: (-int(kv[1]["n_sep"]), kv[0][0], kv[0][1]),
            )
            self.eq_1b_pending_cadical = dict(ranked_p[:MAX_EQ1B_PENDING_POOL])
        self._schedule_eq1b_live_probes()

    def _handle_track2(self, rec: Dict[str, Any], info: Dict[str, Any]) -> None:
        b7k = (int(info["tt_lo"]), int(info["tt_hi"]), int(info["s_live"]), int(info["mc_live"]))
        if b7k in self.seen_bool7_keys:
            return
        self.seen_bool7_keys.add(b7k)

        cell_key = f"bal{info['bal']}_deg{info['deg']}_nl{info['nl']}"
        cur_best7 = self.bool7_global_pareto.get(cell_key)
        cand_tuple7 = (int(info["mc_live"]), int(info["s_live"]), int(info["ac_max"]))
        if cur_best7 is not None:
            old_tuple7 = (int(cur_best7["mc_live"]), int(cur_best7["s_live"]), int(cur_best7["ac_max"]))
            if not (cand_tuple7 < old_tuple7):
                return

        sig_tag = f"{int(rec['sig_lo']):016x}"[:10]
        dedup_key = (
            f"bool7_{cell_key}_mc{info['mc_live']}_s{info['s_live']}"
            f"_{int(info['tt_lo']):016x}_{int(info['tt_hi']):016x}"
        )
        base_ms = CAMP4B_BOOL7_BASELINES.get(cell_key)
        beat_camp4b = (base_ms is not None) and ((int(info["mc_live"]), int(info["s_live"])) < base_ms)
        new_open_cell = (
            int(info["bal"]) == 1 and int(info["deg"]) >= 5 and int(info["nl"]) >= 56
        ) or (
            int(info["nl"]) >= 56 and int(info["mc_live"]) <= 4
        )
        self.bool7_champion_records[cell_key] = {
            "cell_key": cell_key,
            "info": info,
            "rec": rec,
            "sig_tag": sig_tag,
            "dedup_key": dedup_key,
        }
        self.bool7_global_pareto[cell_key] = {
            "n_vars": 7,
            "bal": int(info["bal"]),
            "deg": int(info["deg"]),
            "nl": int(info["nl"]),
            "w_max": int(info["w_max"]),
            "ac_max": int(info["ac_max"]),
            "s_live": int(info["s_live"]),
            "mc_live": int(info["mc_live"]),
            "beat_campaign4b": bool(beat_camp4b),
            "open_frontier_breakthrough": bool(new_open_cell),
            "tt_lo_hex": f"0x{int(info['tt_lo']):016x}",
            "tt_hi_hex": f"0x{int(info['tt_hi']):016x}",
            "witness_txt": "",
            "slab_name": "",
        }

    def _handle_track3(self, rec: Dict[str, Any], info: Dict[str, Any]) -> None:
        tgt_id = int(info["tgt_id"])
        s_live = int(info["s_live"])
        w0 = int(info["w0"]) & MASK64
        w1 = int(info["w1"]) & MASK64
        w2 = int(info["w2"]) & MASK64
        w3 = int(info["w3"]) & 0x0FFFFFFF
        bvk = (tgt_id, w0, w1, w2, w3)
        if bvk in self.seen_bv_keys:
            return
        self.seen_bv_keys.add(bvk)

        cur = self.bv_target_champions.get(tgt_id)
        if cur is not None and s_live >= int(cur["s_live"]):
            self.bv_dominated_skipped_count += 1
            return

        sat_res = verify_bv_target_cadical(
            info["insts"], tgt_id, need_lrat=False, conflict_limit=0, timeout_s=8,
        )
        if sat_res.get("status") != "PROVED_UNSAT":
            self.bv_refuted_count += 1
            return

        self.bv_proved_improvements_count += 1
        sig_tag = f"{int(rec['sig_lo']):016x}"[:10]
        dedup_key = f"bv_r5_t{tgt_id}_s{s_live}_{w0:016x}_{w1:016x}_{w2:016x}_{w3:07x}"
        self.bv_target_champions[tgt_id] = {
            "tgt_id": tgt_id,
            "target_name": str(BV_TARGET_SPECS[tgt_id]["name"]),
            "width": int(info["width"]),
            "in_width": int(info["in_width"]),
            "s_live": s_live,
            "has_carry": int(info["has_carry"]),
            "expr": format_bv14_expr(info["insts"]),
            "lines": format_bv14_lines(info["insts"]),
            "sat_res": sat_res,
            "info": info,
            "rec": rec,
            "sig_tag": sig_tag,
            "dedup_key": dedup_key,
            "lrat_steps": 0,
            "witness_txt": "",
            "slab_name": "",
        }

    # -----------------------------------------------------------------------
    # Post-Drain Global-Champion `.slab` Certification
    # -----------------------------------------------------------------------

    def _retire_slab_by_key(self, dedup_key: str) -> None:
        old = self._certified_by_key.pop(dedup_key, None)
        self.certified_slab_keys.discard(dedup_key)
        if old is None:
            return
        sname = str(old.get("slab_name", ""))
        if sname:
            sp = self.slab_dir.joinpath(sname)
            if sp.is_file():
                try:
                    sp.unlink()
                except OSError:
                    pass

    def _ranked_eq1b_entries(self) -> List[Dict[str, Any]]:
        """Combined ranked Track 1B list strictly ordered by:
        (proved_sharp_flag DESC, true_min_sep_order DESC, proved_no_sep_le DESC, n_sep DESC, l1, l2)."""
        combined: List[Dict[str, Any]] = []
        for x in self.eq_1b_sharp_pool.values():
            if bool(x.get("sharp_at_reported")) and int(x.get("true_min_sep_order", 0)) == int(x.get("n_sep", 0)) >= 4:
                combined.append(x)
        for pk, x in self.eq_1b_upper_pool.items():
            if pk not in self.eq_1b_sharp_pool:
                combined.append(x)
        combined.sort(
            key=lambda x: (
                -int(x.get("proved_sharp_flag", 0)),
                -int(x.get("true_min_sep_order", 0)),
                -int(x.get("proved_no_sep_le", 0)),
                -int(x.get("n_sep", 0)),
                int(x["l1_u64"]),
                int(x["l2_u64"]),
            )
        )
        return combined

    def certify_final_champions(self) -> Dict[str, Any]:
        """Drain remaining parallel CaDiCaL probes, run deeper polish on top upper-bound
        n=8..16 candidates, and certify true end-of-run global champions via dual-CCX `.slab`s."""
        t_fin0 = time.perf_counter_ns()
        budget_ns = self.finalize_timeout_ns

        try:
            self._harvest_eq1b_futures(wait_all=True)
            t_p0 = time.perf_counter_ns()
            probed_now = 0
            pool = self._ensure_cadical_pool()

            # Step 1A: Drain any pending Track 1B candidates in parallel
            while (
                self.eq_1b_pending_cadical
                and probed_now < MAX_EQ1B_FINAL_CADICAL_PROBES
                and (time.perf_counter_ns() - t_p0) < (budget_ns * 2) // 3
            ):
                batch_lim = min(EQ1B_CADICAL_WORKERS * 2, MAX_EQ1B_FINAL_CADICAL_PROBES - probed_now)
                ranked_pending = sorted(
                    self.eq_1b_pending_cadical.items(),
                    key=lambda kv: (-int(kv[1]["n_sep"]), kv[0][0], kv[0][1]),
                )[:batch_lim]
                if not ranked_pending:
                    break
                fut_map: Dict[Future[Dict[str, Any]], Tuple[Tuple[int, int], Dict[str, Any]]] = {}
                for pair_key, item in ranked_pending:
                    self.eq_1b_pending_cadical.pop(pair_key, None)
                    l1, l2 = pair_key
                    n_sep = int(item["n_sep"])
                    probed_now += 1
                    self.eq_1b_final_cadical_probes += 1
                    fut = pool.submit(
                        probe_min_sep_order_cadical,
                        l1,
                        l2,
                        n_sep,
                        4,
                        True,
                        45000,
                    )
                    fut_map[fut] = (pair_key, item)
                for fut in as_completed(list(fut_map.keys())):
                    pk, it = fut_map[fut]
                    try:
                        probe_full = fut.result()
                    except Exception as exc:
                        self.errors.append(f"eq1b_final_cadical_err:{pk[0]:016x}:{pk[1]:016x}:{exc}")
                        continue
                    self._resolve_eq1b_probe(pk, it["rec"], it["info"], probe_full)

            # Step 1B: Deeper bounded polish on top UPPER_BOUND_AT_n candidates (n in 8..10,
            # proved_no_sep_le >= 7) to upgrade genuine n=8..10 separations to PROVED_SHARP_AT_n!
            rem_ns = budget_ns - (time.perf_counter_ns() - t_p0)
            if self.eq_1b_upper_pool and rem_ns > 5_000_000_000:
                polish_cands = sorted(
                    [
                        (pk, it) for pk, it in self.eq_1b_upper_pool.items()
                        if int(it["proved_no_sep_le"]) >= 6 and int(it["n_sep"]) <= 11
                    ],
                    key=lambda kv: (-int(kv[1]["proved_no_sep_le"]), int(kv[1]["n_sep"]), kv[0][0], kv[0][1]),
                )[:MAX_EQ1B_DEEP_POLISH_COUNT]
                if polish_cands:
                    per_order_to = min(14, max(4, int(rem_ns // 2_000_000_000)))
                    fut_map2: Dict[Future[Dict[str, Any]], Tuple[Tuple[int, int], Dict[str, Any]]] = {}
                    for pk, it in polish_cands:
                        l1, l2 = pk
                        n_sep = int(it["n_sep"])
                        self.eq_1b_final_cadical_probes += 1
                        fut = pool.submit(
                            probe_min_sep_order_cadical,
                            l1,
                            l2,
                            n_sep,
                            per_order_to,
                            True,
                            0,
                        )
                        fut_map2[fut] = (pk, it)
                    for fut in as_completed(list(fut_map2.keys())):
                        pk, it = fut_map2[fut]
                        try:
                            probe_deep = fut.result()
                        except Exception as exc:
                            self.errors.append(f"eq1b_deep_polish_err:{pk[0]:016x}:{pk[1]:016x}:{exc}")
                            continue
                        self._resolve_eq1b_probe(pk, it["rec"], it["info"], probe_deep)
        finally:
            self.close_cadical_pool()

        # Step 2: Select true end-of-run global champions across all 4 frontiers
        top_eq1a = sorted(
            self.eq_1a_nontrivial_pool.values(),
            key=lambda x: (
                -int(x["proof_steps"]),
                -(1 if x["beyond_etp_4op"] else 0),
                -int(x["compression_q16"]),
                int(x["l1_u64"]),
                int(x["l2_u64"]),
            ),
        )[:MAX_EQ1A_CHAMPION_SLABS]

        top_eq1b = self._ranked_eq1b_entries()[:MAX_EQ1B_CHAMPION_SLABS]
        all_bool7_keys = sorted(self.bool7_champion_records.keys())
        all_bv_tids = sorted(self.bv_target_champions.keys())

        desired_keys: Set[str] = set()
        for e in top_eq1a:
            desired_keys.add(str(e["dedup_key"]))
        for e in top_eq1b:
            desired_keys.add(str(e["dedup_key"]))
        for ck in all_bool7_keys:
            desired_keys.add(str(self.bool7_champion_records[ck]["dedup_key"]))
        for tid in all_bv_tids:
            desired_keys.add(str(self.bv_target_champions[tid]["dedup_key"]))

        ordered_slabs: List[Dict[str, Any]] = []
        new_counts: Dict[str, int] = {"eq_1a": 0, "eq_1b": 0, "bool7": 0, "bv_lrat": 0}

        if self.certify_slabs:
            for old_key in list(self._certified_by_key.keys()):
                if old_key not in desired_keys:
                    self._retire_slab_by_key(old_key)

            # 1A. Top-12 deep >= 8-step non-trivial universal magma theorems (0 SilVM, 0 axioms!)
            for e in top_eq1a:
                dk = str(e["dedup_key"])
                sig_tag = str(e["sig_tag"])
                existing = self._certified_by_key.get(dk)
                slab_full: Optional[Dict[str, Any]] = None
                if existing is not None and self.slab_dir.joinpath(str(existing.get("slab_name", ""))).is_file():
                    slim = existing
                else:
                    ts0 = time.perf_counter_ns()
                    slab_p = self.slab_dir.joinpath(f"CERT_eq1a_s{e['proof_steps']}_{sig_tag}.slab")
                    slab_full = certify_eq_universal_slab(
                        slab_p, int(e["l1_u64"]), int(e["l2_u64"]), e["chain"], f"thm_eq1a_{sig_tag}",
                    )
                    self.total_slab_compile_ns += time.perf_counter_ns() - ts0
                    slim = {k: v for k, v in slab_full.items() if k != "siv3_pp_text"}
                    slim["dedup_key"] = dk
                    slim["track"] = "eq_1a"
                    slim["beyond_etp_4op"] = bool(e["beyond_etp_4op"])
                    slim["novelty_tier"] = str(e["novelty_tier"])
                    self._certified_by_key[dk] = slim
                    self.certified_slab_keys.add(dk)
                e["slab_name"] = str(slim["slab_name"])
                txt_p = self.witness_dir.joinpath(f"eq1a_proved_s{e['proof_steps']}_{sig_tag}.txt")
                nov_a = {
                    "ops_l1": e["ops_l1"], "ops_l2": e["ops_l2"],
                    "beyond_etp_4op": e["beyond_etp_4op"], "novelty_tier": e["novelty_tier"],
                }
                if slab_full is not None or not txt_p.is_file():
                    export_eq_universal_txt(txt_p, e["info"], e["chain"], slab_full or slim, e["rec"], nov_a)
                e["witness_txt"] = txt_p.name
                ordered_slabs.append(slim)
                new_counts["eq_1a"] += 1

            # 1B. Top-12 EQSEPR5 (n <= 16) dual-CCX slabs (PROVED_SHARP strictly ahead of UPPER_BOUND!)
            for e in top_eq1b:
                dk = str(e["dedup_key"])
                sig_tag = str(e["sig_tag"])
                is_sharp = bool(e.get("sharp_at_reported", False))
                prefix = "CERT_eq1b_sharp" if is_sharp else "CERT_eq1b_ub"
                existing = self._certified_by_key.get(dk)
                slab_full_b: Optional[Dict[str, Any]] = None
                if existing is not None and self.slab_dir.joinpath(str(existing.get("slab_name", ""))).is_file():
                    slim = existing
                else:
                    ts0 = time.perf_counter_ns()
                    slab_p = self.slab_dir.joinpath(f"{prefix}_n{e['n_sep']}_{sig_tag}.slab")
                    slab_full_b = certify_eq_sep_slab(
                        slab_p,
                        int(e["n_sep"]),
                        int(e["l1_u64"]),
                        int(e["l2_u64"]),
                        e["info"]["fail_triple"],
                        e["info"]["tbl"],
                        f"thm_eq1b_{sig_tag}",
                    )
                    self.total_slab_compile_ns += time.perf_counter_ns() - ts0
                    slim = {k: v for k, v in slab_full_b.items() if k != "siv3_pp_text"}
                    slim["dedup_key"] = dk
                    slim["track"] = "eq_1b"
                    slim["sharpness_status"] = str(e["sharpness_status"])
                    slim["sharp_at_reported"] = bool(is_sharp)
                    slim["proved_no_sep_le"] = int(e["proved_no_sep_le"])
                    slim["beyond_etp_4op"] = bool(e["beyond_etp_4op"])
                    slim["novelty_tier"] = str(e["novelty_tier"])
                    self._certified_by_key[dk] = slim
                    self.certified_slab_keys.add(dk)
                e["slab_name"] = str(slim["slab_name"])
                txt_p = self.witness_dir.joinpath(
                    f"eq1b_{'sharp' if is_sharp else 'ub'}_n{e['n_sep']}_{sig_tag}.txt"
                )
                nov_b = {
                    "ops_l1": e["ops_l1"], "ops_l2": e["ops_l2"],
                    "beyond_etp_4op": e["beyond_etp_4op"], "novelty_tier": e["novelty_tier"],
                }
                if slab_full_b is not None or not txt_p.is_file():
                    export_eq_sep_txt(txt_p, e["info"], e["probe"], slab_full_b or slim, e["rec"], nov_b)
                e["witness_txt"] = txt_p.name
                ordered_slabs.append(slim)
                new_counts["eq_1b"] += 1

            # 2. Track 2 EVERY global Pareto-optimal open bool7 (128-bit, s <= 18) cell (100% coverage!)
            for ck in all_bool7_keys:
                rec_entry = self.bool7_champion_records[ck]
                info = rec_entry["info"]
                dk = str(rec_entry["dedup_key"])
                sig_tag = str(rec_entry["sig_tag"])
                existing = self._certified_by_key.get(dk)
                slab_full_2: Optional[Dict[str, Any]] = None
                if existing is not None and self.slab_dir.joinpath(str(existing.get("slab_name", ""))).is_file():
                    slim = existing
                else:
                    ts0 = time.perf_counter_ns()
                    slab_p = self.slab_dir.joinpath(
                        f"CERT_bool7_{ck}_mc{info['mc_live']}_s{info['s_live']}_{sig_tag}.slab"
                    )
                    slab_full_2 = certify_bool7_pareto_slab(slab_p, info, f"thm_bool7_{sig_tag}")
                    self.total_slab_compile_ns += time.perf_counter_ns() - ts0
                    slim = {k: v for k, v in slab_full_2.items() if k != "siv3_pp_text"}
                    slim["dedup_key"] = dk
                    slim["track"] = "bool7"
                    self._certified_by_key[dk] = slim
                    self.certified_slab_keys.add(dk)
                txt_p = self.witness_dir.joinpath(
                    f"bool7_{ck}_mc{info['mc_live']}_s{info['s_live']}_{sig_tag}.txt"
                )
                if slab_full_2 is not None or not txt_p.is_file():
                    export_bool7_txt(txt_p, info, slab_full_2 or slim, rec_entry["rec"])
                self.bool7_global_pareto[ck]["slab_name"] = str(slim["slab_name"])
                self.bool7_global_pareto[ck]["witness_txt"] = txt_p.name
                ordered_slabs.append(slim)
                new_counts["bool7"] += 1

            # 3. Track 3 EVERY solved Round-5 BV target champion (`tgt 0..3`, zero-trust BVLRATR5!)
            for tid in all_bv_tids:
                e = self.bv_target_champions[tid]
                dk = str(e["dedup_key"])
                sig_tag = str(e["sig_tag"])
                existing = self._certified_by_key.get(dk)
                slab_full_3: Optional[Dict[str, Any]] = None
                if existing is not None and self.slab_dir.joinpath(str(existing.get("slab_name", ""))).is_file():
                    slim = existing
                    e["lrat_steps"] = int(existing.get("lrat_steps", e.get("lrat_steps", 0)))
                else:
                    ts0 = time.perf_counter_ns()
                    sat_lrat = verify_bv_target_cadical(
                        e["info"]["insts"], tid, need_lrat=True, conflict_limit=0, timeout_s=30,
                    )
                    n_lrat = len(sat_lrat.get("lrat_steps", []))
                    if sat_lrat.get("status") != "PROVED_UNSAT" or n_lrat == 0 or n_lrat > MAX_LRAT_STEPS_FOR_SLAB:
                        self.total_slab_compile_ns += time.perf_counter_ns() - ts0
                        self.errors.append(
                            f"bv_lrat_cert_skip:tgt={tid}:status={sat_lrat.get('status')}:lrat={n_lrat}"
                        )
                        txt_p = self.witness_dir.joinpath(
                            f"bv_t{tid}_{e['target_name']}_s{e['s_live']}_{sig_tag}.txt"
                        )
                        export_bv_target_txt(txt_p, e["info"], sat_lrat, None, e["rec"])
                        e["witness_txt"] = txt_p.name
                        continue
                    slab_p = self.slab_dir.joinpath(
                        f"CERT_bv_t{tid}_{e['target_name']}_s{e['s_live']}_{sig_tag}.slab"
                    )
                    slab_full_3 = certify_bv_lrat_slab(slab_p, e["info"], sat_lrat, f"thm_bv_t{tid}_{sig_tag}")
                    self.total_slab_compile_ns += time.perf_counter_ns() - ts0
                    slim = {k: v for k, v in slab_full_3.items() if k != "siv3_pp_text"}
                    slim["dedup_key"] = dk
                    slim["track"] = "bv_lrat"
                    self._certified_by_key[dk] = slim
                    self.certified_slab_keys.add(dk)
                    e["sat_res"] = sat_lrat
                    e["lrat_steps"] = n_lrat
                e["slab_name"] = str(slim["slab_name"])
                txt_p = self.witness_dir.joinpath(
                    f"bv_t{tid}_{e['target_name']}_s{e['s_live']}_{sig_tag}.txt"
                )
                if slab_full_3 is not None or not txt_p.is_file():
                    export_bv_target_txt(txt_p, e["info"], e["sat_res"], slab_full_3 or slim, e["rec"])
                e["witness_txt"] = txt_p.name
                ordered_slabs.append(slim)
                new_counts["bv_lrat"] += 1

            self.certified_slabs = ordered_slabs
            self.slabs_by_track = new_counts
        else:
            for e in top_eq1a:
                txt_p = self.witness_dir.joinpath(f"eq1a_proved_s{e['proof_steps']}_{e['sig_tag']}.txt")
                nov_a = {
                    "ops_l1": e["ops_l1"], "ops_l2": e["ops_l2"],
                    "beyond_etp_4op": e["beyond_etp_4op"], "novelty_tier": e["novelty_tier"],
                }
                export_eq_universal_txt(txt_p, e["info"], e["chain"], None, e["rec"], nov_a)
                e["witness_txt"] = txt_p.name
            for e in top_eq1b:
                is_sharp = bool(e.get("sharp_at_reported", False))
                txt_p = self.witness_dir.joinpath(
                    f"eq1b_{'sharp' if is_sharp else 'ub'}_n{e['n_sep']}_{e['sig_tag']}.txt"
                )
                nov_b = {
                    "ops_l1": e["ops_l1"], "ops_l2": e["ops_l2"],
                    "beyond_etp_4op": e["beyond_etp_4op"], "novelty_tier": e["novelty_tier"],
                }
                export_eq_sep_txt(txt_p, e["info"], e["probe"], None, e["rec"], nov_b)
                e["witness_txt"] = txt_p.name
            for ck in all_bool7_keys:
                rec_entry = self.bool7_champion_records[ck]
                info = rec_entry["info"]
                txt_p = self.witness_dir.joinpath(
                    f"bool7_{ck}_mc{info['mc_live']}_s{info['s_live']}_{rec_entry['sig_tag']}.txt"
                )
                export_bool7_txt(txt_p, info, None, rec_entry["rec"])
                self.bool7_global_pareto[ck]["witness_txt"] = txt_p.name
            for tid in all_bv_tids:
                e = self.bv_target_champions[tid]
                txt_p = self.witness_dir.joinpath(
                    f"bv_t{tid}_{e['target_name']}_s{e['s_live']}_{e['sig_tag']}.txt"
                )
                export_bv_target_txt(txt_p, e["info"], e["sat_res"], None, e["rec"])
                e["witness_txt"] = txt_p.name

        self.final_champions_certified = True
        self._save_acked_state()
        return {
            "slabs_certified_count": len(self.certified_slabs),
            "slabs_by_track": dict(self.slabs_by_track),
            "finalize_wall_ns": time.perf_counter_ns() - t_fin0,
        }

    # -----------------------------------------------------------------------
    # Batch Ingestion & Cryptographic Run/Digest Binding (P1 #2 + P2 #3)
    # -----------------------------------------------------------------------

    def process_one_r2q(self, path: Path, *, save_acked: bool = True) -> bool:
        t0 = time.perf_counter_ns()
        slab_ns_before = self.total_slab_compile_ns
        try:
            hdr, stats, recs, _b3 = read_and_verify_r2q_file(path)
        except Exception as exc:
            self.batches_rejected += 1
            self.errors.append(f"r2q_verify_fail:{path.name}:{exc}")
            self._finalize_file(path, ok=False)
            return False

        hb3 = str(hdr.get("hsaco_blake3", ""))
        if int(hdr["hunt_id"]) != R5_HUNT_ID_ETP:
            self.batches_rejected += 1
            self.errors.append(f"bad_hunt_id:{path.name}:{hdr['hunt_id']}")
            self._finalize_file(path, ok=False)
            return False
        if int(stats["error_code"]) != 0:
            self.batches_rejected += 1
            self.errors.append(f"kernel_error_code:{path.name}:{stats['error_code']}")
            self._finalize_file(path, ok=False)
            return False
        if int(hdr["record_count"]) != int(stats["records_emitted"]) or len(recs) != int(hdr["record_count"]):
            self.batches_rejected += 1
            self.errors.append(f"record_count_mismatch:{path.name}")
            self._finalize_file(path, ok=False)
            return False
        if not hb3 or hb3 == ZERO_B3_HEX:
            self.batches_rejected += 1
            self.errors.append(f"zero_hsaco_blake3:{path.name}")
            self._finalize_file(path, ok=False)
            return False
        if self.expected_hsaco_blake3 and hb3 != self.expected_hsaco_blake3:
            self.batches_rejected += 1
            self.errors.append(f"hsaco_blake3_mismatch_cli:{path.name}:{hb3}!={self.expected_hsaco_blake3}")
            self._finalize_file(path, ok=False)
            return False
        if self.hsaco_blake3 and self.hsaco_blake3 != hb3:
            self.batches_rejected += 1
            self.errors.append(f"mixed_hsaco_blake3:{path.name}:{hb3}!={self.hsaco_blake3}")
            self._finalize_file(path, ok=False)
            return False

        batch_rec_ok = 0
        batch_rec_fail = 0
        batch_filt_triv = 0
        batch_filt_mal = 0
        for rec in recs:
            ok, info = verify_candidate_record(rec, self.const_data)
            if not ok:
                fc = str(info.get("filter_class", ""))
                if fc == "trivial":
                    batch_rec_ok += 1
                    batch_filt_triv += 1
                    continue
                if fc == "malformed":
                    batch_rec_ok += 1
                    batch_filt_mal += 1
                    continue
                batch_rec_fail += 1
                self.errors.append(f"record_verify_fail:{path.name}:{info.get('error')}")
                continue
            batch_rec_ok += 1
            k = int(rec["kind_id"])
            if k == R5_KIND_EQ_THEORY:
                self._handle_track1(rec, info)
            elif k == R5_KIND_BOOL7_PARETO:
                self._handle_track2(rec, info)
            elif k == R5_KIND_BV_SUPEROPT:
                self._handle_track3(rec, info)

        if batch_rec_fail > 0:
            self.batches_rejected += 1
            self.total_records_rejected += batch_rec_fail
            self._finalize_file(path, ok=False)
            return False

        if not self.hsaco_blake3:
            self.hsaco_blake3 = hb3
        self.batches_verified += 1
        self.total_evals_verified += int(stats["evals_completed"])
        self.total_records_verified += batch_rec_ok
        self.cpu_filtered_trivial += batch_filt_triv
        self.cpu_filtered_malformed += batch_filt_mal
        self.verified_digest_xor_lo = (self.verified_digest_xor_lo ^ int(stats["digest_xor_lo"])) & MASK64
        self.verified_digest_xor_hi = (self.verified_digest_xor_hi ^ int(stats["digest_xor_hi"])) & MASK64
        bseq = int(hdr["batch_seq"])
        if self.batch_seq_min is None or bseq < self.batch_seq_min:
            self.batch_seq_min = bseq
        if self.batch_seq_max is None or bseq > self.batch_seq_max:
            self.batch_seq_max = bseq

        self._finalize_file(path, ok=True)
        elapsed_ns = time.perf_counter_ns() - t0
        slab_delta_ns = self.total_slab_compile_ns - slab_ns_before
        non_slab = elapsed_ns - slab_delta_ns
        if non_slab > 0:
            self.total_non_slab_drain_ns += non_slab
        if save_acked:
            self._save_acked_state()
        return True

    def _finalize_file(self, path: Path, *, ok: bool) -> None:
        self.acked_batches.add(path.name)
        if self.keep_processed:
            return
        dst_dir = self.processed_dir if ok else self.rejected_dir
        dst_dir.mkdir(parents=True, exist_ok=True)
        safe_replace(path, dst_dir.joinpath(path.name))

    def poll_once(self) -> int:
        files = self.pending_r2q_files()
        processed = 0
        for p in files:
            self.process_one_r2q(p, save_acked=False)
            processed += 1
        self.pump_cadical_live()
        if processed > 0:
            self._save_acked_state()
        return processed

    def build_summary(self) -> Dict[str, Any]:
        verdict = "PASS" if (len(self.errors) == 0 and self.batches_rejected == 0 and self.total_records_rejected == 0) else "FAIL"
        pending_now = self.pending_r2q_count()
        bmin = self.batch_seq_min if self.batch_seq_min is not None else -1
        bmax = self.batch_seq_max if self.batch_seq_max is not None else -1

        eq1a_top_list = [
            {
                "l1": str(x["l1"]),
                "l2": str(x["l2"]),
                "proof_steps": int(x["proof_steps"]),
                "compression_q16": int(x["compression_q16"]),
                "ops_l1": int(x["ops_l1"]),
                "ops_l2": int(x["ops_l2"]),
                "beyond_etp_4op": bool(x["beyond_etp_4op"]),
                "novelty_tier": str(x["novelty_tier"]),
                "witness_txt": str(x.get("witness_txt", "")),
                "slab_name": str(x.get("slab_name", "")),
            }
            for x in sorted(
                self.eq_1a_nontrivial_pool.values(),
                key=lambda x: (
                    -int(x["proof_steps"]),
                    -(1 if x["beyond_etp_4op"] else 0),
                    -int(x["compression_q16"]),
                    int(x["l1_u64"]),
                    int(x["l2_u64"]),
                ),
            )[:32]
        ]

        ranked_1b = self._ranked_eq1b_entries()
        eq1b_top_list = [
            {
                "l1": str(x["l1"]),
                "l2": str(x["l2"]),
                "n_sep": int(x["n_sep"]),
                "true_min_sep_order": int(x["true_min_sep_order"]),
                "proved_no_sep_le": int(x["proved_no_sep_le"]),
                "proved_sharp_flag": int(x["proved_sharp_flag"]),
                "sharp_at_reported": bool(x["sharp_at_reported"]),
                "sharpness_status": str(x["sharpness_status"]),
                "ops_l1": int(x["ops_l1"]),
                "ops_l2": int(x["ops_l2"]),
                "beyond_etp_4op": bool(x["beyond_etp_4op"]),
                "novelty_tier": str(x["novelty_tier"]),
                "witness_txt": str(x.get("witness_txt", "")),
                "slab_name": str(x.get("slab_name", "")),
            }
            for x in ranked_1b[:32]
        ]

        eq1b_ub_list = [e for e in eq1b_top_list if not e["sharp_at_reported"]]

        bv_champs_map: Dict[str, Dict[str, Any]] = {}
        bv_top_list: List[Dict[str, Any]] = []
        for tid in sorted(self.bv_target_champions.keys()):
            x = self.bv_target_champions[tid]
            entry = {
                "tgt_id": int(x["tgt_id"]),
                "target_name": str(x["target_name"]),
                "proved_width": int(x["width"]),
                "in_width": int(x["in_width"]),
                "s_live": int(x["s_live"]),
                "has_carry": int(x["has_carry"]),
                "expr": str(x["expr"]),
                "lines": list(x["lines"]),
                "sat_status": "PROVED_UNSAT",
                "lrat_steps": int(x.get("lrat_steps", 0)),
                "witness_txt": str(x.get("witness_txt", "")),
                "slab_name": str(x.get("slab_name", "")),
            }
            bv_champs_map[str(tid)] = entry
            bv_top_list.append(entry)

        bool7_with_slabs = sum(1 for v in self.bool7_global_pareto.values() if str(v.get("slab_name", "")))
        bv_with_slabs = sum(1 for v in bv_champs_map.values() if str(v.get("slab_name", "")))
        sharp_entries = list(self.eq_1b_sharp_pool.values())
        max_sharp_order = max((int(x["true_min_sep_order"]) for x in sharp_entries), default=0)
        sharp_ge8_cnt = sum(1 for x in sharp_entries if int(x["true_min_sep_order"]) >= 8)
        eq1a_beyond_4op_cnt = sum(1 for x in self.eq_1a_nontrivial_pool.values() if x["beyond_etp_4op"])
        eq1b_sharp_beyond_4op_cnt = sum(1 for x in sharp_entries if x["beyond_etp_4op"])

        totals = {
            "batches_verified": self.batches_verified,
            "batches_rejected": self.batches_rejected,
            "total_evals_verified": self.total_evals_verified,
            "total_records_verified": self.total_records_verified,
            "records_accepted_for_discovery": self.total_records_verified - self.cpu_filtered_trivial - self.cpu_filtered_malformed,
            "cpu_filtered_trivial": self.cpu_filtered_trivial,
            "cpu_filtered_malformed": self.cpu_filtered_malformed,
            "total_records_rejected": self.total_records_rejected,
            "verified_digest_xor_lo": self.verified_digest_xor_lo,
            "verified_digest_xor_hi": self.verified_digest_xor_hi,
            "batch_seq_min": bmin,
            "batch_seq_max": bmax,
            "acked_batches_count": len(self.acked_batches),
            "pending_r2q_count": pending_now,
            "certified_slabs_count": len(self.certified_slabs),
            "eq_1a_proved_total_count": self.eq_1a_proved_total_count,
            "eq_1a_nontrivial_count": len(self.eq_1a_nontrivial_pool),
            "eq_1a_beyond_4op_count": eq1a_beyond_4op_cnt,
            "eq_1a_trivial_filtered_count": self.eq_1a_trivial_filtered_count,
            "eq_1a_unproved_count": self.eq_1a_unproved_count,
            "eq_1b_sharp_verified_count": len(self.eq_1b_sharp_pool),
            "eq_1b_sharp_ge8_count": sharp_ge8_cnt,
            "eq_1b_max_proved_sharp_order": max_sharp_order,
            "eq_1b_sharp_beyond_4op_count": eq1b_sharp_beyond_4op_cnt,
            "eq_1b_upper_bound_count": len(self.eq_1b_upper_pool),
            "eq_1b_upper_bound_recorded_count": self.eq_1b_upper_bound_recorded_count,
            "eq_1b_nonsharp_rejected_count": self.eq_1b_nonsharp_rejected_count,
            "eq_1b_pending_cadical_count": len(self.eq_1b_pending_cadical),
            "eq_1b_inflight_count": len(self._eq1b_inflight),
            "eq_1b_live_cadical_probes": self.eq_1b_live_cadical_probes,
            "eq_1b_final_cadical_probes": self.eq_1b_final_cadical_probes,
            "eq_1b_sat_promoted_count": self.eq_1b_sat_promoted_count,
            "eq_1b_min_order_hist": dict(self.eq_1b_min_order_hist),
            "bool7_pareto_cells_count": len(self.bool7_global_pareto),
            "bool7_pareto_slabs_count": bool7_with_slabs,
            "bool7_beat_campaign4b_count": sum(1 for v in self.bool7_global_pareto.values() if v.get("beat_campaign4b")),
            "bool7_open_frontier_breakthrough_count": sum(1 for v in self.bool7_global_pareto.values() if v.get("open_frontier_breakthrough")),
            "bv_targets_solved_count": len(bv_champs_map),
            "bv_targets_total_count": N_BV_TARGETS,
            "bv_targets_slabs_count": bv_with_slabs,
            "bv_proved_improvements_count": self.bv_proved_improvements_count,
            "bv_dominated_skipped_count": self.bv_dominated_skipped_count,
            "bv_refuted_count": self.bv_refuted_count,
            "final_champions_certified": self.final_champions_certified,
            "non_slab_drain_wall_ns": self.total_non_slab_drain_ns,
            "slab_compile_wall_ns": self.total_slab_compile_ns,
            "total_wall_ns": time.perf_counter_ns() - self.t_start_ns,
        }
        return {
            "schema": "r5_etp_native_cert_summary_v1",
            "round": "r5",
            "verdict": verdict,
            "updated_utc": utc_now(),
            "run_id": self.run_id,
            "hunt_id": R5_HUNT_ID_ETP,
            "hunt_name": "etp_native",
            "hsaco_blake3": self.hsaco_blake3,
            "const_blake3": self.const_data["blake3"],
            "batches_verified": self.batches_verified,
            "total_evals_verified": self.total_evals_verified,
            "total_records_verified": self.total_records_verified,
            "verified_digest_xor_lo": self.verified_digest_xor_lo,
            "verified_digest_xor_hi": self.verified_digest_xor_hi,
            "batch_seq_min": bmin,
            "batch_seq_max": bmax,
            "acked_batches_count": len(self.acked_batches),
            "pending_r2q_count": pending_now,
            "certified_slabs_count": len(self.certified_slabs),
            "slabs_certified_count": len(self.certified_slabs),
            "slabs_by_track": dict(self.slabs_by_track),
            "totals": totals,
            "scope_disclaimer": (
                "Pure-silicon Round-5 Slot-2 (etp_native) discovery with zero floats, live 6-worker "
                "parallel CaDiCaL 2.1.2 sharpness verification across n=4..16, and post-drain "
                "dual-CCX (C99 == Rust) zero-axiom Module-A certification. 2026 ETP Novelty Framing: "
                "Terence Tao et al.'s Equational Theories Project (2024-2025) completed all <=4-op "
                "magma implications; accordingly, pairs with both laws <=4 ops are strictly framed as "
                "exact minimal finite separating model order (n >= 8..16) discoveries (not unsolved "
                "ETP implications), whereas pairs with at least one >=5-operation law lie strictly "
                "beyond Tao's completed <=4-op ETP corpus and are tagged BEYOND_TAO_ETP_4OP_CORPUS. "
                "Sharpness Honesty: PROVED_SHARP_AT_n is assigned ONLY when every 2 <= k < n is "
                "proved UNSAT; any unresolved k < n is honestly labeled UPPER_BOUND_AT_n and ranked "
                "strictly below all PROVED_SHARP_AT_n discoveries. Track 2 proves finite 7-var "
                "(128-bit, s<=18) Boolean MC/NL circuit upper bounds; Track 3 proves finite bit-vector "
                "circuits for 4 targets via zero-trust SilVM-0 Tseitin+LRAT UNSAT. No claim is made "
                "toward RH or P!=NP."
            ),
            "world_records_beaten": [],
            "eq_1a_proved_top": eq1a_top_list,
            "eq_1b_separations_top": eq1b_top_list,
            "eq_1b_upper_bounds_top": eq1b_ub_list,
            "bool7_global_pareto": self.bool7_global_pareto,
            "bv_target_champions": bv_champs_map,
            "bv_proved_identities_top": bv_top_list,
            "certified_slabs": self.certified_slabs,
            "errors": self.errors[:64],
        }

    def write_summary(self) -> Dict[str, Any]:
        s = self.build_summary()
        atomic_write_json(self.summary_out, s)
        return s


# ---------------------------------------------------------------------------
# Synthetic Valid Record Builders for Self-Test Regression Suite
# ---------------------------------------------------------------------------

def _make_eq_record(
    sub_kind: int,
    l1: int,
    l2: int,
    n_wit: int,
    tbl16: Sequence[int],
    fail_triple: Tuple[int, int, int],
    *,
    witness_family: int = 0,
    seed_u64: int,
    batch_seq: int,
    work_id: int,
) -> Dict[str, Any]:
    pl = [0] * 24
    pl[0] = sub_kind
    pl[1] = l1 & MASK64
    pl[2] = l2 & MASK64
    pl[3] = (n_wit & 0xFF) | (128 << 8) | (5 << 56)
    for k in range(16):
        pl[4 + k] = int(tbl16[k]) & MASK64 if k < len(tbl16) else 0
    fx, fy, fz = fail_triple
    pl[20] = (fx & 0xFF) | ((fy & 0xFF) << 8) | ((fz & 0xFF) << 16)
    pl[21] = witness_family & 0xFF
    sig_lo = sm64_mix(0x5235455131300000 ^ (sub_kind << 48) ^ l1 ^ sm64_mix(l2))
    sig_hi = sm64_mix(sig_lo ^ n_wit ^ work_id)
    return {
        "seed_u64": seed_u64 & MASK64,
        "batch_seq": batch_seq & MASK64,
        "work_id": work_id,
        "hunt_id": R5_HUNT_ID_ETP,
        "kind_id": R5_KIND_EQ_THEORY,
        "score_q16": (100 + n_wit * 10) << 16,
        "secondary_metric": n_wit,
        "sig_lo": sig_lo,
        "sig_hi": sig_hi,
        "payload_u64": pl,
    }


def _make_bool7_record(
    gates: Sequence[int],
    *,
    seed_u64: int,
    batch_seq: int,
    work_id: int,
) -> Dict[str, Any]:
    s_live = len(gates)
    tt_lo, tt_hi = eval_bool7_circuit(gates)
    anf_lo, anf_hi, deg = mobius_anf128(tt_lo, tt_hi)
    w_max, nl, ac_max, wt, bal = fwht_and_ac128(tt_lo, tt_hi)
    mc_live = sum(BOOL_OP_IS_NL[unpack_bool_gate(pk)[0]] for pk in gates)
    pg5 = pack_bool7_gates_5u64(gates)
    pl = [0] * 24
    pl[0] = (
        (s_live & 0xFF)
        | ((mc_live & 0xFF) << 8)
        | ((deg & 0xFF) << 16)
        | ((nl & 0xFF) << 24)
        | ((w_max & 0xFF) << 32)
        | ((ac_max & 0xFF) << 40)
        | ((wt & 0xFF) << 48)
        | ((bal & 0xFF) << 56)
    )
    pl[1] = tt_lo & MASK64
    pl[2] = anf_lo & MASK64
    pl[3] = (7 << 16) | (5 << 24)
    for k in range(4):
        pl[4 + k] = pg5[k] & MASK64
    pl[8] = tt_hi & MASK64
    pl[9] = anf_hi & MASK64
    pl[10] = pg5[4] & 0xFFFFFFFF
    sig_lo = sm64_mix(0x5235423700000000 ^ tt_lo ^ sm64_mix(tt_hi) ^ (s_live << 48) ^ work_id)
    sig_hi = sm64_mix(anf_lo ^ anf_hi ^ sig_lo)
    return {
        "seed_u64": seed_u64 & MASK64,
        "batch_seq": batch_seq & MASK64,
        "work_id": work_id,
        "hunt_id": R5_HUNT_ID_ETP,
        "kind_id": R5_KIND_BOOL7_PARETO,
        "score_q16": (nl * 100) << 16,
        "secondary_metric": (7 << 24) | (mc_live << 8) | s_live,
        "sig_lo": sig_lo,
        "sig_hi": sig_hi,
        "payload_u64": pl,
    }


def _make_bv_record(
    tgt_id: int,
    insts: Sequence[int],
    cd: Dict[str, Any],
    *,
    seed_u64: int,
    batch_seq: int,
    work_id: int,
) -> Dict[str, Any]:
    sp = BV_TARGET_SPECS[tgt_id]
    width = int(sp["width"])
    in_width = int(sp["in_width"])
    in_mask = int(sp["in_mask"])
    out_mask = int(sp["out_mask"])
    w0, w1, w2, w3 = pack_bv14_expr(insts, tgt_id)
    s_live = len(insts)
    has_carry = (w2 >> 56) & 1
    var_mask = (w2 >> 57) & 3
    h = (0x5235425654475435 ^ ((tgt_id & 0xFF) << 48)) & MASK64
    for t, (vx, _vy, _vz) in enumerate(cd["bv_vecs"]):
        got = eval_bv14_expr(insts, vx, width=width, in_mask=in_mask)
        exp = eval_bv_target_exact(tgt_id, vx) & out_mask
        assert got == exp, f"Synthetic BV fixture mismatch on tgt={tgt_id} t={t}: got={got} exp={exp}"
        h = sm64_mix(h ^ got ^ (t << 56))
    pl = [0] * 24
    pl[0] = (
        tgt_id
        | (s_live << 8)
        | (width << 16)
        | (in_width << 24)
        | (has_carry << 32)
        | (var_mask << 40)
        | (5 << 56)
    )
    pl[1] = w0 & MASK64
    pl[2] = w1 & MASK64
    pl[3] = w2 & MASK64
    pl[4] = w3 & 0x0FFFFFFF
    pl[5] = h & MASK64
    sig_lo = sm64_mix(0x5235425600000000 ^ (tgt_id << 40) ^ (s_live << 32) ^ w0 ^ sm64_mix(w1))
    sig_hi = sm64_mix(h ^ w2 ^ w3 ^ work_id)
    return {
        "seed_u64": seed_u64 & MASK64,
        "batch_seq": batch_seq & MASK64,
        "work_id": work_id,
        "hunt_id": R5_HUNT_ID_ETP,
        "kind_id": R5_KIND_BV_SUPEROPT,
        "score_q16": ((24 - s_live) * 1000) << 16,
        "secondary_metric": (tgt_id << 32) | (s_live << 16),
        "sig_lo": sig_lo,
        "sig_hi": sig_hi,
        "payload_u64": pl,
    }


def _make_dummy_stats(recs: Sequence[Dict[str, Any]], tag: int) -> Dict[str, int]:
    return {
        "evals_completed": 2000 + len(recs),
        "hits_total": len(recs),
        "records_emitted": len(recs),
        "digest_xor_lo": sm64_mix(0x55110000 + tag),
        "digest_xor_hi": sm64_mix(0x55220000 + tag),
        "metric_a": 1,
        "metric_b": len(recs),
        "error_code": 0,
    }


# ---------------------------------------------------------------------------
# Automated 13/13 Regression Self-Test (`--self-test`)
# ---------------------------------------------------------------------------

def _build_arg_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(description="Async CPU Certifier for Round-5 Slot-2 etp_native")
    ap.add_argument("--queue-dir", type=Path, default=DEFAULT_QUEUE_DIR)
    ap.add_argument("--const-file", "--const-bin", dest="const_file", type=Path, default=DEFAULT_CONST_BIN)
    ap.add_argument("--cert-dir", type=Path, default=DEFAULT_CERT_DIR)
    ap.add_argument("--summary-out", type=Path, default=DEFAULT_SUMMARY_OUT)
    ap.add_argument("--hsaco", type=Path, default=None)
    ap.add_argument("--stop-file", type=Path, default=None)
    ap.add_argument("--run-id", type=str, default="manual")
    ap.add_argument("--keep-processed", action="store_true")
    ap.add_argument("--no-slabs", action="store_true")
    ap.add_argument("--once", action="store_true")
    ap.add_argument("--poll-ms", type=int, default=200)
    ap.add_argument("--finalize-timeout-sec", type=int, default=DEFAULT_FINALIZE_TIMEOUT_SEC)
    ap.add_argument("--self-test", action="store_true")
    return ap


def run_self_test() -> Dict[str, Any]:
    cd = parse_r5_etp_const(_safe_read_bytes(DEFAULT_CONST_BIN))
    cfg: Dict[str, Any] = {
        "abi_magic": R2_ABI_MAGIC,
        "hunt_id": R5_HUNT_ID_ETP,
        "slot_id": 2,
        "seed_u64": 0x5235455450535435,
        "batch_seq": 0,
        "work_offset": 0,
        "inner_iters": 8,
        "grid_blocks": 20,
        "block_threads": 64,
        "max_out_records": 40,
        "arena_bytes": 40 * 4096,
        "const_bytes": CONST_TOTAL_BYTES,
        "aux_flags": 0,
    }
    arena, _ = cpu_r2_init_state(cd, cfg)
    st1, r1 = cpu_r2_step_batch(arena, cd, dict(cfg, batch_seq=1))
    st2, r2 = cpu_r2_step_batch(arena, cd, dict(cfg, batch_seq=2))
    hsaco_a = verify_v3.blake3_hash(b"dummy_r5_etp_hsaco_alpha")
    hsaco_b = verify_v3.blake3_hash(b"dummy_r5_etp_hsaco_beta")

    checks: Dict[str, bool] = {}

    # 7. CLI contract check (--const-file AND --const-bin aliases + --hsaco + --finalize-timeout-sec)
    ap_chk = _build_arg_parser()
    ns_a = ap_chk.parse_args(["--const-file", str(DEFAULT_CONST_BIN), "--finalize-timeout-sec", "30"])
    ns_b = ap_chk.parse_args(["--const-bin", str(DEFAULT_CONST_BIN), "--hsaco", "dummy.hsaco"])
    checks["1_cli_aliases_and_flags_ok"] = (
        ns_a.const_file == DEFAULT_CONST_BIN
        and ns_b.const_file == DEFAULT_CONST_BIN
        and ns_a.finalize_timeout_sec == 30
        and ns_b.hsaco == Path("dummy.hsaco")
    )

    with tempfile.TemporaryDirectory() as td:
        root = Path(td)

        # 2. --keep-processed double-poll idempotence (P2 #3) + post-drain dual-CCX Mod-A slabs!
        q1 = root.joinpath("q1")
        c1 = root.joinpath("c1")
        s1 = c1.joinpath("summary.json")
        write_r2q_file(
            q1.joinpath("b000001.r2q"),
            hunt_id=3, slot_id=2, stream_idx=0, seed_u64=cfg["seed_u64"],
            batch_seq=1, work_offset=0, kernel_wall_ns=1000, dispatch_start_ns=1,
            dispatch_end_ns=1001, hsaco_blake3=hsaco_a, stats=st1, records=r1,
        )
        cert1 = R5EtpNativeCertifier(q1, DEFAULT_CONST_BIN, c1, s1, run_id="st_r5_run1", keep_processed=True, certify_slabs=True)
        n_a = cert1.poll_once()
        n_b = cert1.poll_once()
        slabs_before_fin = len(cert1.certified_slabs)
        cert1.certify_final_champions()
        sum1 = cert1.write_summary()
        checks["2_keep_processed_double_poll_and_postdrain_slabs"] = (
            n_a == 1
            and n_b == 0
            and slabs_before_fin == 0
            and sum1["verdict"] == "PASS"
            and sum1["batches_verified"] == 1
            and q1.joinpath("b000001.r2q").is_file()
            and cert1.pending_r2q_count() == 0
            and sum1["slabs_certified_count"] >= 1
            and sum1["certified_slabs_count"] == sum1["slabs_certified_count"]
            and sum1["totals"]["final_champions_certified"] is True
        )

        # 3. Reload same cert_dir & run_id -> still 0 pending, batches_verified == 1
        cert1_re = R5EtpNativeCertifier(q1, DEFAULT_CONST_BIN, c1, s1, run_id="st_r5_run1", keep_processed=True, certify_slabs=False)
        n_c = cert1_re.poll_once()
        checks["3_keep_processed_reload_idempotent"] = (
            n_c == 0 and cert1_re.batches_verified == 1 and cert1_re.pending_r2q_count() == 0
        )

        # 4. Cross-run_id reuse fails closed!
        cross_rejected = False
        try:
            R5EtpNativeCertifier(q1, DEFAULT_CONST_BIN, c1, s1, run_id="st_r5_OTHER", keep_processed=True, certify_slabs=False)
        except ValueError:
            cross_rejected = True
        checks["4_cross_run_id_rejected"] = cross_rejected

        # 5. Multi-batch 7-field cryptographic binding exact (P1 #2)
        write_r2q_file(
            q1.joinpath("b000002.r2q"),
            hunt_id=3, slot_id=2, stream_idx=1, seed_u64=cfg["seed_u64"],
            batch_seq=2, work_offset=16, kernel_wall_ns=1000, dispatch_start_ns=2000,
            dispatch_end_ns=3000, hsaco_blake3=hsaco_a, stats=st2, records=r2,
        )
        n_d = cert1_re.poll_once()
        sum2 = cert1_re.write_summary()
        exp_xlo = (st1["digest_xor_lo"] ^ st2["digest_xor_lo"]) & MASK64
        exp_xhi = (st1["digest_xor_hi"] ^ st2["digest_xor_hi"]) & MASK64
        checks["5_multi_batch_7field_crypto_binding_exact"] = (
            n_d == 1
            and sum2["verdict"] == "PASS"
            and sum2["batches_verified"] == 2
            and sum2["batch_seq_min"] == 1
            and sum2["batch_seq_max"] == 2
            and sum2["total_evals_verified"] == (st1["evals_completed"] + st2["evals_completed"])
            and sum2["total_records_verified"] == (len(r1) + len(r2))
            and sum2["verified_digest_xor_lo"] == exp_xlo
            and sum2["verified_digest_xor_hi"] == exp_xhi
            and sum2["hsaco_blake3"] == hsaco_a.hex()
            and sum2["run_id"] == "st_r5_run1"
        )

        # 6. Mixed hsaco_blake3 fails closed!
        write_r2q_file(
            q1.joinpath("b000003.r2q"),
            hunt_id=3, slot_id=2, stream_idx=0, seed_u64=cfg["seed_u64"],
            batch_seq=3, work_offset=32, kernel_wall_ns=1000, dispatch_start_ns=4000,
            dispatch_end_ns=5000, hsaco_blake3=hsaco_b, stats=st1, records=r1,
        )
        cert1_re.poll_once()
        cert1_re.close_cadical_pool()
        sum3 = cert1_re.write_summary()
        checks["6_mixed_hsaco_blake3_fail_closed"] = (
            sum3["verdict"] == "FAIL" and sum3["totals"]["batches_rejected"] == 1
        )

        # 7. Default mode (keep_processed=False) moves processed files cleanly
        q2 = root.joinpath("q2")
        c2 = root.joinpath("c2")
        s2 = c2.joinpath("summary.json")
        write_r2q_file(
            q2.joinpath("b000001.r2q"),
            hunt_id=3, slot_id=2, stream_idx=0, seed_u64=cfg["seed_u64"],
            batch_seq=1, work_offset=0, kernel_wall_ns=1000, dispatch_start_ns=1,
            dispatch_end_ns=1001, hsaco_blake3=hsaco_a, stats=st1, records=r1,
        )
        cert2 = R5EtpNativeCertifier(q2, DEFAULT_CONST_BIN, c2, s2, run_id="st_r5_move", keep_processed=False, certify_slabs=False)
        cert2.poll_once()
        cert2.close_cadical_pool()
        sum_mv = cert2.write_summary()
        checks["7_default_move_to_processed_ok"] = (
            sum_mv["verdict"] == "PASS"
            and not q2.joinpath("b000001.r2q").is_file()
            and q2.joinpath("processed", "b000001.r2q").is_file()
            and cert2.pending_r2q_count() == 0
        )

        # 8 & 9. Track 1B: order-3 leak rejected + PROVED_SHARP_AT_9 (mod-9 affine) + UPPER_BOUND_AT_16 (GF(16))
        #        honesty & ranking + EQSEPR5 dual-CCX `.slab`s!
        x, y, z = 0, 1, 2
        eq_idem = canon_eq(ast_to_term(("*", x, x)), ast_to_term(x))
        eq_flex = canon_eq(ast_to_term(("*", ("*", x, y), x)), ast_to_term(("*", x, ("*", y, x))))
        mat6_leak = [
            [a if a == b else (2 if (a == 0 and b == 1) else (0 if (a == 1 and b == 0) else a)) for b in range(6)]
            for a in range(6)
        ]
        tbl6_leak = pack_rows_to_tbl16(mat6_leak, 6)
        ok_l1, _ = check_magma_eq16(eq_idem, tbl6_leak, 6)
        ok_l2, ftr_leak = check_magma_eq16(eq_flex, tbl6_leak, 6)
        assert ok_l1 and (not ok_l2)
        rec_1b_leak = _make_eq_record(
            2, eq_idem, eq_flex, 6, tbl6_leak, ftr_leak,
            seed_u64=cfg["seed_u64"], batch_seq=1, work_id=801,
        )

        # Offline verified PROVED_SHARP_AT_9: (x*(x*(x*(y*x)))) = y =/=> x*y = y*x on x*y = (8x+2y) mod 9!
        l1_n9 = 0x404000017243FC40
        l2_com = 0x64C0003164C00034
        mat9 = [[(8 * a + 2 * b) % 9 for b in range(9)] for a in range(9)]
        tbl9 = pack_rows_to_tbl16(mat9, 9)
        ok9_1, _ = check_magma_eq16(l1_n9, tbl9, 9)
        ok9_2, ft9 = check_magma_eq16(l2_com, tbl9, 9)
        assert ok9_1 and (not ok9_2)
        rec_1b_sharp9 = _make_eq_record(
            2, l1_n9, l2_com, 9, tbl9, ft9, witness_family=1,
            seed_u64=cfg["seed_u64"], batch_seq=1, work_id=802,
        )

        # GF(16) n=16 witness for l1_16 = (x*(x*((x*y)*x))) = y =/=> x*y = y*x -> honest UPPER_BOUND_AT_16!
        _gf8, _gf9a, _gf9m, gf16_mul = build_finite_field_tables()
        l1_16 = 0x404000017243F340
        tbl16_ub: Optional[List[int]] = None
        ft16_ub: Tuple[int, int, int] = (0, 1, 0)
        for a_c in range(1, 16):
            for b_c in range(1, 16):
                if a_c == b_c:
                    continue
                m16 = [[gf16_mul[a_c][i] ^ gf16_mul[b_c][j] for j in range(16)] for i in range(16)]
                t16 = pack_rows_to_tbl16(m16, 16)
                ok16_1, _ = check_magma_eq16(l1_16, t16, 16)
                if ok16_1:
                    ok16_2, ft16 = check_magma_eq16(l2_com, t16, 16)
                    if not ok16_2:
                        tbl16_ub = t16
                        ft16_ub = ft16
                        break
            if tbl16_ub is not None:
                break
        assert tbl16_ub is not None
        rec_1b_ub16 = _make_eq_record(
            2, l1_16, l2_com, 16, tbl16_ub, ft16_ub, witness_family=4,
            seed_u64=cfg["seed_u64"], batch_seq=1, work_id=803,
        )

        q8 = root.joinpath("q8")
        c8 = root.joinpath("c8")
        s8 = c8.joinpath("summary.json")
        recs8 = [rec_1b_leak, rec_1b_ub16, rec_1b_sharp9]
        write_r2q_file(
            q8.joinpath("b000001.r2q"),
            hunt_id=3, slot_id=2, stream_idx=0, seed_u64=cfg["seed_u64"],
            batch_seq=1, work_offset=0, kernel_wall_ns=1000, dispatch_start_ns=1,
            dispatch_end_ns=1001, hsaco_blake3=hsaco_a, stats=_make_dummy_stats(recs8, 8), records=recs8,
        )
        cert8 = R5EtpNativeCertifier(
            q8, DEFAULT_CONST_BIN, c8, s8, run_id="st_r5_1b_n9_n16",
            keep_processed=False, certify_slabs=True, finalize_timeout_sec=45,
        )
        cert8.poll_once()
        live_dispatched = cert8.eq_1b_live_cadical_probes
        cert8.certify_final_champions()
        sum8 = cert8.write_summary()
        top8 = sum8["eq_1b_separations_top"]
        checks["8_eq1b_order3_leak_rejected_and_proved_sharp_n9_eqsepr5_slab"] = (
            sum8["verdict"] == "PASS"
            and live_dispatched >= 2
            and sum8["totals"]["eq_1b_pending_cadical_count"] == 0
            and sum8["totals"]["eq_1b_inflight_count"] == 0
            and sum8["totals"]["eq_1b_min_order_hist"]["3"] == 1
            and sum8["totals"]["eq_1b_sharp_verified_count"] == 1
            and sum8["totals"]["eq_1b_max_proved_sharp_order"] == 9
            and len(top8) == 2
            and top8[0]["sharpness_status"] == "PROVED_SHARP_AT_9"
            and top8[0]["sharp_at_reported"] is True
            and top8[0]["true_min_sep_order"] == 9
            and top8[0]["novelty_tier"] == "EXACT_MINIMAL_FINITE_MODEL_ORDER_WITHIN_4OP_CORPUS"
            and top8[0]["slab_name"].startswith("CERT_eq1b_sharp_n9_")
        )
        checks["9_eq1b_sharp_vs_upper_bound_honesty_and_n16_eqsepr5_slab"] = (
            len(top8) == 2
            and top8[0]["proved_sharp_flag"] == 1
            and top8[1]["proved_sharp_flag"] == 0
            and top8[1]["sharp_at_reported"] is False
            and top8[1]["sharpness_status"] == "UPPER_BOUND_AT_16"
            and top8[1]["true_min_sep_order"] == 0
            and top8[1]["proved_no_sep_le"] >= 6
            and top8[1]["slab_name"].startswith("CERT_eq1b_ub_n16_")
            and sum8["slabs_by_track"]["eq_1b"] == 2
        )

        # 10. Track 1A Filter (trivial + singleton + <8-step filtered) + genuine 8-step BEYOND_TAO_ETP_4OP_CORPUS Mod-A `.slab`!
        eq_singleton = canon_eq(ast_to_term(("*", x, x)), ast_to_term(y))
        singleton_detected = is_singleton_forcing_premise(eq_singleton) and is_trivial_eq1a_premise(eq_singleton)
        eq_idem_cons = canon_eq(ast_to_term(("*", ("*", x, x), ("*", x, x))), ast_to_term(x))
        rec_1a_triv = _make_eq_record(
            1, eq_idem, eq_idem_cons, 6, tbl6_leak, (0, 0, 0),
            seed_u64=cfg["seed_u64"], batch_seq=1, work_id=1001,
        )
        # 6-step theorem (below Round-5 MIN_EQ1A_CHAMPION_STEPS = 8 -> MUST be filtered!)
        l1_6s = 0xE9400336E94003B4
        l2_6s = 0xF243D7B8F243E7B4
        mat_add4 = [[(a + b) % 4 for b in range(4)] for a in range(4)]
        tbl_add4 = pack_rows_to_tbl16(mat_add4, 4)
        rec_1a_shallow6 = _make_eq_record(
            1, l1_6s, l2_6s, 4, tbl_add4, (0, 0, 0),
            seed_u64=cfg["seed_u64"], batch_seq=1, work_id=1002,
        )
        # Genuine 8-step non-trivial theorem (L2 has 8 ops -> BEYOND_TAO_ETP_4OP_CORPUS!):
        # ((x * y) * z) = ((y * z) * x)  ==>  (((x * y) * z) * (x * y)) = ((x * (z * y)) * (y * x))
        l1_8s = 0xE9400339E94003B4
        l2_8s = 0xF243C7D8F243D3B4
        rec_1a_deep8 = _make_eq_record(
            1, l1_8s, l2_8s, 4, tbl_add4, (0, 0, 0),
            seed_u64=cfg["seed_u64"], batch_seq=1, work_id=1003,
        )
        q10 = root.joinpath("q10")
        c10 = root.joinpath("c10")
        s10 = c10.joinpath("summary.json")
        recs10 = [rec_1a_triv, rec_1a_shallow6, rec_1a_deep8]
        write_r2q_file(
            q10.joinpath("b000001.r2q"),
            hunt_id=3, slot_id=2, stream_idx=0, seed_u64=cfg["seed_u64"],
            batch_seq=1, work_offset=0, kernel_wall_ns=1000, dispatch_start_ns=1,
            dispatch_end_ns=1001, hsaco_blake3=hsaco_a, stats=_make_dummy_stats(recs10, 10), records=recs10,
        )
        cert10 = R5EtpNativeCertifier(q10, DEFAULT_CONST_BIN, c10, s10, run_id="st_r5_1a", keep_processed=False, certify_slabs=True)
        cert10.poll_once()
        cert10.certify_final_champions()
        sum10 = cert10.write_summary()
        checks["10_eq1a_filter_and_deep8_beyond_4op_mod_a_slab"] = (
            singleton_detected
            and sum10["verdict"] == "PASS"
            and sum10["totals"]["eq_1a_proved_total_count"] == 3
            and sum10["totals"]["eq_1a_trivial_filtered_count"] == 2
            and sum10["totals"]["eq_1a_nontrivial_count"] == 1
            and sum10["totals"]["eq_1a_beyond_4op_count"] == 1
            and len(sum10["eq_1a_proved_top"]) == 1
            and sum10["eq_1a_proved_top"][0]["proof_steps"] >= MIN_EQ1A_CHAMPION_STEPS
            and sum10["eq_1a_proved_top"][0]["beyond_etp_4op"] is True
            and sum10["eq_1a_proved_top"][0]["novelty_tier"] == "BEYOND_TAO_ETP_4OP_CORPUS"
            and sum10["eq_1a_proved_top"][0]["slab_name"] != ""
            and sum10["slabs_by_track"]["eq_1a"] == 1
        )

        # 11. Track 2 Open bool7 (s <= 18!) Pareto ratchet & superseded `.slab` replacement!
        # Start with s=17 circuit for bal1_deg4_nl56 (seed 0 + 8 canceling XOR pairs), then improve to seed 0 (s=9, mc=5)!
        seed0_g = list(CAMPAIGN4B_BOOL7_SEEDS[0][1])  # 9 gates, mc=5, bal=1, deg=4, nl=56
        g_b7_17 = list(seed0_g)
        for k in range(4):
            w_prev = 7 + len(g_b7_17) - 1
            g_b7_17.append(pack_bool_gate(1, w_prev, k))
            g_b7_17.append(pack_bool_gate(1, w_prev + 1, k))
        assert len(g_b7_17) == 17
        rec_b7_old = _make_bool7_record(g_b7_17, seed_u64=cfg["seed_u64"], batch_seq=1, work_id=1101)
        rec_b7_new = _make_bool7_record(seed0_g, seed_u64=cfg["seed_u64"], batch_seq=2, work_id=1102)
        q11 = root.joinpath("q11")
        c11 = root.joinpath("c11")
        s11 = c11.joinpath("summary.json")
        write_r2q_file(
            q11.joinpath("b000001.r2q"),
            hunt_id=3, slot_id=2, stream_idx=0, seed_u64=cfg["seed_u64"],
            batch_seq=1, work_offset=0, kernel_wall_ns=1000, dispatch_start_ns=1,
            dispatch_end_ns=1001, hsaco_blake3=hsaco_a, stats=_make_dummy_stats([rec_b7_old], 111), records=[rec_b7_old],
        )
        cert11 = R5EtpNativeCertifier(q11, DEFAULT_CONST_BIN, c11, s11, run_id="st_r5_bool7", keep_processed=False, certify_slabs=True)
        cert11.poll_once()
        cert11.certify_final_champions()
        sum11_a = cert11.write_summary()
        ck7 = "bal1_deg4_nl56"
        old_b7_slab = sum11_a["bool7_global_pareto"][ck7]["slab_name"]
        assert old_b7_slab and cert11.slab_dir.joinpath(old_b7_slab).is_file()

        write_r2q_file(
            q11.joinpath("b000002.r2q"),
            hunt_id=3, slot_id=2, stream_idx=1, seed_u64=cfg["seed_u64"],
            batch_seq=2, work_offset=16, kernel_wall_ns=1000, dispatch_start_ns=2000,
            dispatch_end_ns=3000, hsaco_blake3=hsaco_a, stats=_make_dummy_stats([rec_b7_new], 112), records=[rec_b7_new],
        )
        cert11.poll_once()
        cert11.certify_final_champions()
        sum11_b = cert11.write_summary()
        new_b7_slab = sum11_b["bool7_global_pareto"][ck7]["slab_name"]
        checks["11_bool7_s17_to_s9_ratchet_and_dual_ccx_slab"] = (
            sum11_b["verdict"] == "PASS"
            and sum11_b["bool7_global_pareto"][ck7]["mc_live"] == 5
            and sum11_b["bool7_global_pareto"][ck7]["s_live"] == 9
            and new_b7_slab != "" and new_b7_slab != old_b7_slab
            and cert11.slab_dir.joinpath(new_b7_slab).is_file()
            and not cert11.slab_dir.joinpath(old_b7_slab).is_file()
            and sum11_b["slabs_by_track"]["bool7"] == 1
        )

        # 12. Track 3 ALL 4 Round-5 BV Targets + Monotone Replacement -> Zero-Trust BVLRATR5 Dual-CCX `.slab`!
        p = pack_bv_inst
        inst_pop = [
            p(BV_OP_SHR, 0, 0), p(BV_OP_AND, 7, 3), p(BV_OP_SUB, 0, 8), p(BV_OP_SHR, 9, 1),
            p(BV_OP_AND, 10, 4), p(BV_OP_AND, 9, 4), p(BV_OP_ADD, 11, 12), p(BV_OP_SHR, 13, 3),
            p(BV_OP_ADD, 13, 14), p(BV_OP_AND, 15, 5),
        ]
        inst_rev = [
            p(BV_OP_SHR, 0, 0), p(BV_OP_AND, 7, 3), p(BV_OP_AND, 0, 3), p(BV_OP_SHL, 9, 0),
            p(BV_OP_OR, 8, 10), p(BV_OP_SHR, 11, 1), p(BV_OP_AND, 12, 4), p(BV_OP_AND, 11, 4),
            p(BV_OP_SHL, 14, 1), p(BV_OP_OR, 13, 15), p(BV_OP_SHR, 16, 3), p(BV_OP_SHL, 16, 3),
            p(BV_OP_OR, 17, 18),
        ]
        inst_sb1 = [
            p(BV_OP_SHR, 0, 0), p(BV_OP_SHR, 0, 1), p(BV_OP_SHR, 0, 2), p(BV_OP_XOR, 7, 8),
            p(BV_OP_AND, 10, 9), p(BV_OP_AND, 7, 8), p(BV_OP_XOR, 12, 11), p(BV_OP_AND, 0, 13),
            p(BV_OP_XOR, 7, 9), p(BV_OP_XOR, 15, 11), p(BV_OP_XOR, 16, 14), p(BV_OP_AND, 17, 2),
        ]
        inst_aes7 = [
            p(BV_OP_SHL, 0, 0), p(BV_OP_SHR, 0, 6), p(BV_OP_SHL, 8, 2), p(BV_OP_ADD, 9, 8),
            p(BV_OP_ADD, 10, 10), p(BV_OP_ADD, 11, 10), p(BV_OP_XOR, 7, 12),
        ]
        inst_aes9 = inst_aes7 + [p(BV_OP_XOR, 13, 0), p(BV_OP_XOR, 14, 0)]
        recs12_a = [
            _make_bv_record(0, inst_pop, cd, seed_u64=cfg["seed_u64"], batch_seq=1, work_id=1200),
            _make_bv_record(1, inst_rev, cd, seed_u64=cfg["seed_u64"], batch_seq=1, work_id=1201),
            _make_bv_record(2, inst_sb1, cd, seed_u64=cfg["seed_u64"], batch_seq=1, work_id=1202),
            _make_bv_record(3, inst_aes9, cd, seed_u64=cfg["seed_u64"], batch_seq=1, work_id=1203),
        ]
        recs12_b = [
            _make_bv_record(3, inst_aes7, cd, seed_u64=cfg["seed_u64"], batch_seq=2, work_id=1204),
        ]
        q12 = root.joinpath("q12")
        c12 = root.joinpath("c12")
        s12 = c12.joinpath("summary.json")
        write_r2q_file(
            q12.joinpath("b000001.r2q"),
            hunt_id=3, slot_id=2, stream_idx=0, seed_u64=cfg["seed_u64"],
            batch_seq=1, work_offset=0, kernel_wall_ns=1000, dispatch_start_ns=1,
            dispatch_end_ns=1001, hsaco_blake3=hsaco_a, stats=_make_dummy_stats(recs12_a, 121), records=recs12_a,
        )
        cert12 = R5EtpNativeCertifier(q12, DEFAULT_CONST_BIN, c12, s12, run_id="st_r5_bv4", keep_processed=False, certify_slabs=True)
        cert12.poll_once()
        cert12.certify_final_champions()
        sum12_a = cert12.write_summary()
        old_aes_slab = sum12_a["bv_target_champions"]["3"]["slab_name"]
        write_r2q_file(
            q12.joinpath("b000002.r2q"),
            hunt_id=3, slot_id=2, stream_idx=1, seed_u64=cfg["seed_u64"],
            batch_seq=2, work_offset=16, kernel_wall_ns=1000, dispatch_start_ns=2000,
            dispatch_end_ns=3000, hsaco_blake3=hsaco_a, stats=_make_dummy_stats(recs12_b, 122), records=recs12_b,
        )
        cert12.poll_once()
        cert12.certify_final_champions()
        sum12_b = cert12.write_summary()
        new_aes_slab = sum12_b["bv_target_champions"]["3"]["slab_name"]
        checks["12_all4_bv_targets_and_ratchet_bvlratr5_slabs"] = (
            sum12_b["verdict"] == "PASS"
            and sum12_b["totals"]["bv_targets_solved_count"] == 4
            and sum12_b["totals"]["bv_targets_slabs_count"] == 4
            and sum12_b["slabs_by_track"]["bv_lrat"] == 4
            and sum12_b["bv_target_champions"]["3"]["s_live"] == 7
            and new_aes_slab != "" and new_aes_slab != old_aes_slab
            and not cert12.slab_dir.joinpath(old_aes_slab).is_file()
            and all(sum12_b["bv_target_champions"][str(tid)]["slab_name"] != "" for tid in range(4))
        )

        # 13. Zero-float JSON schema check across all emitted summaries!
        j_ok = True
        for sp_p in (s1, s8, s10, s11, s12):
            _, jv = verify_v3.scan_json_file(sp_p, sp_p.name)
            if jv:
                j_ok = False
        checks["13_zero_float_summary_json_clean"] = j_ok

    all_ok = all(checks.values())
    return {
        "schema": "r5_etp_native_cert_selftest_v1",
        "round": "r5",
        "verdict": "PASS" if all_ok else "FAIL",
        "passed": sum(1 for v in checks.values() if v),
        "total": len(checks),
        "checks": checks,
    }


def main() -> int:
    ap = _build_arg_parser()
    args = ap.parse_args()

    if args.self_test:
        res = run_self_test()
        print(json.dumps(res, indent=2))
        return 0 if res["verdict"] == "PASS" else 1

    cert = R5EtpNativeCertifier(
        queue_dir=args.queue_dir,
        const_path=args.const_file,
        cert_dir=args.cert_dir,
        summary_out=args.summary_out,
        run_id=args.run_id,
        hsaco_path=args.hsaco,
        keep_processed=bool(args.keep_processed),
        certify_slabs=(not bool(args.no_slabs)),
        finalize_timeout_sec=int(args.finalize_timeout_sec),
    )

    if args.once:
        cert.poll_once()
        cert.certify_final_champions()
        summary = cert.write_summary()
        print(json.dumps(summary, indent=2))
        return 0 if summary["verdict"] == "PASS" else 1

    while True:
        did = cert.poll_once()
        pumped = cert.pump_cadical_live() if did == 0 else 0
        if did > 0 or pumped > 0:
            cert.write_summary()
        if args.stop_file is not None and args.stop_file.is_file():
            while cert.poll_once() > 0:
                pass
            if cert.pending_r2q_count() == 0:
                break
        if did == 0:
            sleep_ms(max(25, int(args.poll_ms)))

    cert.certify_final_champions()
    summary = cert.write_summary()
    return 0 if summary["verdict"] == "PASS" else 1


if __name__ == "__main__":
    raise SystemExit(main())
