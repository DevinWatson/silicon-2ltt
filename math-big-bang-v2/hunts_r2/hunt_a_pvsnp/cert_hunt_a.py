"""Async CPU Certifier Daemon for Round-2 Frontier Track A (`hunt_a_pvsnp`).

Continuously polls `E:\\math-big-bang-v2\\hunts_r2\\queue\\hunt_a\\*.r2q` (or `--queue-dir`),
verifies every batch file's `R2_ABI_V1` framing & official `BLAKE3-256` digest,
independently replays & verifies every emitted `R2CandidateRecord` on CPU via pure-integer
arithmetic, cross-checks minimal circuits via `cadical.exe 2.1.2` and audits properties
against the 3-Barrier Guard (`units.complexity.barriers_guard`), deduplicates best
discoveries, and compiles certified witnesses into standalone Module-A `.slab` certificates
dual-verified on opposite AMD L3 CCXs (`siv3_check_gcc_o2.exe == siv3.exe` with fresh CSPRNG
`--nonce`, `axiom_mask = 0x0000`, `caps = 0`, `0` undischarged `hstep`, `0` dead slices).

Writes atomic pure-integer JSON summary to `E:\\math-big-bang-v2\\hunts_r2\\cert\\hunt_a\\summary.json`
and exits cleanly on `--once` or `--stop-file`.

100% pure-integer, ZERO floats, ZERO `/` float division, ZERO modifications to Phase 1-3 or Round 1 files.
"""

from __future__ import annotations

import argparse
import ctypes
import json
import os
import sys
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import gpu_runtime as GR  # noqa: E402
from units import builder_v3 as B  # noqa: E402
from units.complexity import barriers_guard as BG  # noqa: E402
from units.complexity.circuit_mod_a import (  # noqa: E402
    BASIS_B2,
    BASIS_U2,
    CircuitCore,
    CompPrelude,
    and_f,
    bool_if,
    lam_const,
    pack_circuit_slice,
    pack_gate_elim_slice,
    pair_f,
    verify_opposite_ccx_parity,
)
from hunts_r2.hunt_a_pvsnp.build_const_a import (  # noqa: E402
    DEFAULT_CONST_BIN,
    parse_hunt_a_const,
)
from hunts_r2.hunt_a_pvsnp.replay_hunt_a import (  # noqa: E402
    FastVerifyTables,
    MASK32,
    MASK64,
    R2_HUNT_ID_PVSNP,
    read_and_verify_r2q_file,
    verify_candidate_record,
)

DEFAULT_QUEUE_DIR: Path = Path(r"E:\math-big-bang-v2\hunts_r2\queue\hunt_a")
DEFAULT_CERT_DIR: Path = Path(r"E:\math-big-bang-v2\hunts_r2\cert\hunt_a")
DEFAULT_SUMMARY_OUT: Path = DEFAULT_CERT_DIR.joinpath("summary.json")

GF2MMTNS_MAGIC: int = 0x4746324D4D544E53  # "GF2MMTNS"


def _utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def _sleep_ms(ms: int) -> None:
    if ms <= 0:
        return
    if os.name == "nt":
        ctypes.windll.kernel32.Sleep(ctypes.c_uint32(int(ms)))
    else:
        sec = (int(ms) + 999) // 1000
        if sec > 0:
            time.sleep(sec)


def _atomic_replace(src: Path, dst: Path, max_retries: int = 40, retry_sleep_ms: int = 25) -> None:
    """Windows NTFS/Defender-resilient atomic replace using pure-integer Win32 Sleep retries."""
    last_exc: Optional[BaseException] = None
    for attempt in range(max_retries):
        try:
            os.replace(src, dst)
            return
        except (PermissionError, OSError) as exc:
            last_exc = exc
            if attempt + 1 < max_retries:
                _sleep_ms(retry_sleep_ms)
    if last_exc is not None:
        raise last_exc


def _atomic_write_json(path: Path, obj: Dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.parent.joinpath(f"{path.name}.tmp.{os.getpid()}")
    tmp.write_text(json.dumps(obj, indent=2) + "\n", encoding="utf-8")
    _atomic_replace(tmp, path)


def _tamper_check_slab(slab_path: Path, zone_a_len: int) -> bool:
    """Flip 1 bit inside Zone A of a temp copy and confirm BOTH C99 and Rust reject it."""
    raw = bytearray(slab_path.read_bytes())
    if len(raw) < 64 or zone_a_len <= 0:
        return False
    # Header is 40 bytes; Zone A starts right after header; flip 1 bit inside Zone A payload
    flip_pos = min(len(raw) - 1, 40 + (zone_a_len // 2))
    raw[flip_pos] ^= 1
    tmp_p = slab_path.parent.joinpath(f".tamper_chk_{os.getpid()}.slab")
    try:
        tmp_p.write_bytes(bytes(raw))
        par = verify_opposite_ccx_parity(tmp_p)
        return (par["rc_a"] != 0) and (par["rc_b"] != 0) and (not par["ok"])
    finally:
        if tmp_p.is_file():
            try:
                tmp_p.unlink()
            except OSError:
                pass


# ---------------------------------------------------------------------------
# Module-A `.slab` Certificate Builders (Live WordSlice, 0 hstep, C99 == Rust)
# ---------------------------------------------------------------------------

def certify_gf2_tensor_slab(
    out_dir: Path,
    cert_name: str,
    tensor_idx: int,
    tgt: Dict[str, Any],
    triples: Sequence[int],
    run_tamper: bool = True,
) -> Dict[str, Any]:
    """Compile & dual-CCX verify a standalone Module-A `.slab` proving exact GF(2) MM tensor equality!

    Proves for EVERY output slice `c in 0..dim_c-1` that the live-decoded XOR sum of the active
    rank-1 triples `(u, v, w)` equals `(slice_lo[c], slice_hi[c])` in exact `W64` bit arithmetic
    (ZERO `SilVM-0`, ZERO axioms, ZERO `hstep`, ZERO dead slices, `C99 == Rust` on opposite CCXs!).
    """
    active_triples = [int(tr) & MASK32 for tr in triples if (tr >> 27) & 1]
    rank = len(active_triples)
    dim_a = int(tgt["dim_a"])
    dim_b = int(tgt["dim_b"])
    dim_c = int(tgt["dim_c"])
    seed_rank = int(tgt["seed_rank"])
    slo = [int(x) & MASK64 for x in tgt["slice_lo"]]
    shi = [int(x) & 0x1FFFF for x in tgt["slice_hi"]]

    # Pack canonical `GF2MMTNS` WordSlice:
    # [0]=magic, [1]=version(1), [2]=tensor_idx, [3]=dim_a|(dim_b<<8)|(dim_c<<16)|(rank<<24)|(seed_rank<<32),
    # [4..12]=slice_lo[0..8], [13..21]=slice_hi[0..8], [22..22+rank-1]=active_triples[0..rank-1]
    meta_w = dim_a | (dim_b << 8) | (dim_c << 16) | (rank << 24) | (seed_rank << 32)
    slice_words: Tuple[int, ...] = tuple(
        [GF2MMTNS_MAGIC, 1, tensor_idx, meta_w] + slo + shi + active_triples
    )

    sb = B.SlabBuilder()
    pr = CompPrelude(sb, include_pigeonhole=False)
    cc = CircuitCore(sb, pr)
    ws_h = sb.add_import_def(B.word_slice(), B.word_slice_lit(slice_words))
    ws = B.const(ws_h)

    # Pure Module-A W64 outer-product term builder decoded LIVE from `slice_get ws (22 + t)`
    def _term_contrib_lo_hi(tr_w: B.Expr, c_idx: int) -> Tuple[B.Expr, B.Expr]:
        # Mask = all-ones iff bit (18 + c_idx) of tr_w is 1, else 0 (via bool_rec!)
        c_bit = B.w64_bit(tr_w, B.w64_lit(18 + c_idx))
        v_mask = B.w64_and(B.w64_shr(tr_w, B.w64_lit(9)), B.w64_lit(0x1FF))

        # Accumulate lo64 and hi17 across ai = 0..dim_a-1
        lo_acc: B.Expr = B.w64_lit(0)
        hi_acc: B.Expr = B.w64_lit(0)
        for ai in range(dim_a):
            a_bit = B.w64_bit(tr_w, B.w64_lit(ai))
            sh = ai * 9
            if sh < 64:
                lo_term = B.bool_rec(
                    B.lam("_", B.bool_t(), lambda _: B.w64()),
                    B.w64_lit(0),
                    B.w64_shl(v_mask, B.w64_lit(sh)),
                    a_bit,
                )
                lo_acc = B.w64_xor(lo_acc, lo_term)
                if sh + 9 > 64:
                    hi_term = B.bool_rec(
                        B.lam("_", B.bool_t(), lambda _: B.w64()),
                        B.w64_lit(0),
                        B.w64_shr(v_mask, B.w64_lit(64 - sh)),
                        a_bit,
                    )
                    hi_acc = B.w64_xor(hi_acc, hi_term)
            else:
                hi_term = B.bool_rec(
                    B.lam("_", B.bool_t(), lambda _: B.w64()),
                    B.w64_lit(0),
                    B.w64_shl(v_mask, B.w64_lit(sh - 64)),
                    a_bit,
                )
                hi_acc = B.w64_xor(hi_acc, hi_term)

        lo_gated = B.bool_rec(B.lam("_", B.bool_t(), lambda _: B.w64()), B.w64_lit(0), lo_acc, c_bit)
        hi_gated = B.bool_rec(B.lam("_", B.bool_t(), lambda _: B.w64()), B.w64_lit(0), hi_acc, c_bit)
        return lo_gated, hi_gated

    # Build exact conjunction over all output slices c = 0..dim_c-1
    claim_ty: Optional[B.Expr] = None
    claim_pf: Optional[B.Expr] = None

    for c_idx in range(dim_c):
        sum_lo: B.Expr = B.w64_lit(0)
        sum_hi: B.Expr = B.w64_lit(0)
        for t_i in range(rank):
            tr_w = B.slice_get(ws, B.w64_lit(22 + t_i))
            tl, th = _term_contrib_lo_hi(tr_w, c_idx)
            sum_lo = B.w64_xor(sum_lo, tl)
            sum_hi = B.w64_xor(sum_hi, th)

        tgt_lo_ws = B.slice_get(ws, B.w64_lit(4 + c_idx))
        tgt_hi_ws = B.slice_get(ws, B.w64_lit(13 + c_idx))
        eq_lo_ty = B.idf(B.w64(), sum_lo, tgt_lo_ws)
        eq_hi_ty = B.idf(B.w64(), sum_hi, tgt_hi_ws)
        eq_lo_pf = B.refl_f(B.w64(), B.w64_lit(slo[c_idx]))
        eq_hi_pf = B.refl_f(B.w64(), B.w64_lit(shi[c_idx]))

        pair_c_ty = and_f(eq_lo_ty, eq_hi_ty)
        pair_c_pf = pair_f(eq_lo_ty, eq_hi_ty, eq_lo_pf, eq_hi_pf)
        if claim_ty is None or claim_pf is None:
            claim_ty = pair_c_ty
            claim_pf = pair_c_pf
        else:
            claim_pf = pair_f(claim_ty, pair_c_ty, claim_pf, pair_c_pf)
            claim_ty = and_f(claim_ty, pair_c_ty)

    assert claim_ty is not None and claim_pf is not None
    full_pf = cc.bind_ws_pin(ws_h, slice_words, claim_pf)
    sb.add_thm(claim_ty, full_pf, name=f"gf2_mm_tensor_{tensor_idx}_rank{rank}")
    built = sb.build()

    out_dir.mkdir(parents=True, exist_ok=True)
    slab_path = out_dir.joinpath(f"{cert_name}.slab")
    slab_path.write_bytes(built.slab_bytes)
    par = verify_opposite_ccx_parity(slab_path)
    tamper_ok = _tamper_check_slab(slab_path, built.zone_a_len) if (par["ok"] and run_tamper) else False

    meta = {
        "cert_name": cert_name,
        "cert_kind": "GF2MMTNS_MOD_A",
        "tensor_idx": tensor_idx,
        "dim_a": dim_a,
        "dim_b": dim_b,
        "dim_c": dim_c,
        "rank": rank,
        "seed_rank": seed_rank,
        "slab_path": str(slab_path),
        "slab_bytes": len(built.slab_bytes),
        "merkle_root": built.content_merkle_root.hex(),
        "claim_cid": built.items[0].cid.hex(),
        "zone_a_len": built.zone_a_len,
        "node_count": built.items[0].node_count,
        "dual_ccx_parity": par,
        "tamper_1bit_rejected": tamper_ok,
    }
    out_dir.joinpath(f"{cert_name}.json").write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")
    return meta


def _mk_const_assign(bits: Sequence[int]) -> B.Expr:
    """Closed `Nat -> Bool` assignment returning concrete bit `bits[i]` (and `false` for `i >= len(bits)`)."""
    def _rec(idx: int, iv: B.Expr) -> B.Expr:
        if idx >= len(bits):
            return B.false_v()
        b_e = B.true_v() if bits[idx] else B.false_v()
        return B.nat_rec(
            lam_const(B.nat(), B.bool_t()),
            b_e,
            B.lam("r", B.nat(), lambda r: lam_const(B.bool_t(), _rec(idx + 1, r))),
            iv,
        )

    return B.lam("i", B.nat(), lambda i: _rec(0, i))


def _prove_pinned_evals_linear(
    sb: B.SlabBuilder,
    pr: CompPrelude,
    cc: CircuitCore,
    ws_h: B.ImportHandle,
    n_vars: int,
    gates_mod_a: Sequence[Tuple[int, int, int]],
    out_wire: int,
    c_expr: B.Expr,
    pinned_inputs: Sequence[int],
) -> Tuple[B.Expr, B.Expr]:
    """Build O(s * |pinned_inputs|) DAG-memoized proof of exact `eval_circuit` agreement against `ws[7]`.

    Proves for every `x_val` in `pinned_inputs`:
      `IdF Bool (eval_circuit ws_n ws_s c_expr (const_assign x_val)) (w64_bit (slice_get ws 7) x_val)`
    using O(s) memoized `IMPORT_DEF` wire lemmas (zero exponential blowup on fanout-2 DAGs!).
    """
    s = len(gates_mod_a)
    n_e = cc.ws_nat_field(ws_h, 2)
    s_e = cc.ws_nat_field(ws_h, 3)
    gates_e = B.fst(c_expr)
    gates_ty = B.arrow(B.nat(), cc.gate_ty)
    ws = B.const(ws_h)

    d_ev_stay = sb.add_import_def(
        B.pis(
            [("n", B.nat()), ("gates", gates_ty), ("x", cc.assign_ty), ("k", B.nat()), ("w", B.nat())],
            lambda n, gates, x, k, w: B.arrow(
                B.idf(B.bool_t(), pr.eq_b(w, pr.add(B.nat_lit(2), pr.add(n, k))), B.false_v()),
                B.idf(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gates, x, B.succ(k), w), B.app(B.const(cc.eval_table_d), n, gates, x, k, w)),
            ),
        ),
        B.lams(
            [("n", B.nat()), ("gates", gates_ty), ("x", cc.assign_ty), ("k", B.nat()), ("w", B.nat())],
            lambda n, gates, x, k, w: B.lam(
                "hne", B.idf(B.bool_t(), pr.eq_b(w, pr.add(B.nat_lit(2), pr.add(n, k))), B.false_v()),
                lambda hne: pr.cong(
                    B.bool_t(), B.bool_t(),
                    B.lam("b", B.bool_t(), lambda b: bool_if(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gates, x, k, w), B.app(B.const(cc.eval_b2), B.fst(B.app(gates, k)), B.app(B.const(cc.eval_table_d), n, gates, x, k, B.fst(B.snd(B.app(gates, k)))), B.app(B.const(cc.eval_table_d), n, gates, x, k, B.snd(B.snd(B.app(gates, k))))), b)),
                    pr.eq_b(w, pr.add(B.nat_lit(2), pr.add(n, k))), B.false_v(), hne,
                ),
            ),
        ),
    )
    d_ev_hit = sb.add_import_def(
        B.pis(
            [("n", B.nat()), ("gates", gates_ty), ("x", cc.assign_ty), ("k", B.nat())],
            lambda n, gates, x, k: B.idf(
                B.bool_t(),
                B.app(B.const(cc.eval_table_d), n, gates, x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))),
                B.app(B.const(cc.eval_b2), B.fst(B.app(gates, k)), B.app(B.const(cc.eval_table_d), n, gates, x, k, B.fst(B.snd(B.app(gates, k)))), B.app(B.const(cc.eval_table_d), n, gates, x, k, B.snd(B.snd(B.app(gates, k))))),
            ),
        ),
        B.lams(
            [("n", B.nat()), ("gates", gates_ty), ("x", cc.assign_ty), ("k", B.nat())],
            lambda n, gates, x, k: (
                lambda tw: pr.cong(
                    B.bool_t(), B.bool_t(),
                    B.lam("b", B.bool_t(), lambda b: bool_if(B.bool_t(), B.app(B.const(cc.eval_table_d), n, gates, x, k, tw), B.app(B.const(cc.eval_b2), B.fst(B.app(gates, k)), B.app(B.const(cc.eval_table_d), n, gates, x, k, B.fst(B.snd(B.app(gates, k)))), B.app(B.const(cc.eval_table_d), n, gates, x, k, B.snd(B.snd(B.app(gates, k))))), b)),
                    pr.eq_b(tw, tw), B.true_v(), B.app(B.const(pr.nat_eq_b_refl_d), tw),
                )
            )(pr.add(B.nat_lit(2), pr.add(n, k))),
        ),
    )
    d_out_eq = sb.add_import_def(
        B.idf(B.nat(), B.fst(B.snd(c_expr)), B.nat_lit(out_wire)),
        B.refl_f(B.nat(), B.nat_lit(out_wire)),
    )

    d_gate_eqs: List[Tuple[B.ImportHandle, B.Expr, int, int, int]] = []
    for k, (opc, u, v) in enumerate(gates_mod_a):
        lit_g = pair_f(cc.op_b2_ty, B.prod(B.nat(), B.nat()), cc.mk_op_b2(opc), pair_f(B.nat(), B.nat(), B.nat_lit(u), B.nat_lit(v)))
        dg = sb.add_import_def(
            B.idf(cc.gate_ty, B.app(gates_e, B.nat_lit(k)), lit_g),
            B.refl_f(cc.gate_ty, lit_g),
        )
        d_gate_eqs.append((dg, lit_g, opc, u, v))

    def _bf(bi: int) -> B.Expr:
        return B.true_v() if bi else B.false_v()

    conj_ty: Optional[B.Expr] = None
    conj_pf: Optional[B.Expr] = None

    for x_val in pinned_inputs:
        bit_ints = [(x_val >> i) & 1 for i in range(n_vars)]
        x_d = sb.add_import_def(cc.assign_ty, _mk_const_assign(bit_ints))
        x_e = B.const(x_d)
        ev = lambda k_i, w_i: B.app(B.const(cc.eval_table_d), n_e, gates_e, x_e, B.nat_lit(k_i), B.nat_lit(w_i))

        vals: List[int] = [0, 1] + list(bit_ints)
        wire_pf: Dict[int, Tuple[int, B.ImportHandle]] = {}
        for w in range(2 + n_vars):
            h_w = sb.add_import_def(
                B.idf(B.bool_t(), ev(0, w), _bf(vals[w])),
                B.refl_f(B.bool_t(), _bf(vals[w])),
            )
            wire_pf[w] = (0, h_w)

        def _lift(w_i: int, target_k: int) -> B.ImportHandle:
            cur_k, cur_h = wire_pf[w_i]
            while cur_k < target_k:
                next_h = sb.add_import_def(
                    B.idf(B.bool_t(), ev(cur_k + 1, w_i), _bf(vals[w_i])),
                    pr.trans(
                        B.bool_t(), ev(cur_k + 1, w_i), ev(cur_k, w_i), _bf(vals[w_i]),
                        B.app(B.const(d_ev_stay), n_e, gates_e, x_e, B.nat_lit(cur_k), B.nat_lit(w_i), B.refl_f(B.bool_t(), B.false_v())),
                        B.const(cur_h),
                    ),
                )
                cur_h = next_h
                cur_k += 1
                wire_pf[w_i] = (cur_k, cur_h)
            return cur_h

        for k, (dg, lit_g, opc, u, v) in enumerate(d_gate_eqs):
            bu = vals[u]
            bv = vals[v]
            bo = (opc >> ((bu << 1) | bv)) & 1
            vals.append(bo)
            w_k = 2 + n_vars + k
            pu = _lift(u, k)
            pv = _lift(v, k)
            op_e = cc.mk_op_b2(opc)
            s0_e = B.app(B.const(cc.eval_b2), B.fst(B.app(gates_e, B.nat_lit(k))), B.app(B.const(cc.eval_table_d), n_e, gates_e, x_e, B.nat_lit(k), B.fst(B.snd(B.app(gates_e, B.nat_lit(k))))), B.app(B.const(cc.eval_table_d), n_e, gates_e, x_e, B.nat_lit(k), B.snd(B.snd(B.app(gates_e, B.nat_lit(k))))))
            s1_e = B.app(B.const(cc.eval_b2), op_e, ev(k, u), ev(k, v))
            s2_e = B.app(B.const(cc.eval_b2), op_e, _bf(bu), ev(k, v))
            pf0 = B.app(B.const(d_ev_hit), n_e, gates_e, x_e, B.nat_lit(k))
            pf1 = pr.cong(
                cc.gate_ty, B.bool_t(),
                B.lam("gt", cc.gate_ty, lambda gt: B.app(B.const(cc.eval_b2), B.fst(gt), B.app(B.const(cc.eval_table_d), n_e, gates_e, x_e, B.nat_lit(k), B.fst(B.snd(gt))), B.app(B.const(cc.eval_table_d), n_e, gates_e, x_e, B.nat_lit(k), B.snd(B.snd(gt))))),
                B.app(gates_e, B.nat_lit(k)), lit_g, B.const(dg),
            )
            pf2 = pr.cong(
                B.bool_t(), B.bool_t(),
                B.lam("a", B.bool_t(), lambda a: B.app(B.const(cc.eval_b2), op_e, a, ev(k, v))),
                ev(k, u), _bf(bu), B.const(pu),
            )
            pf3 = pr.cong(
                B.bool_t(), B.bool_t(),
                B.lam("b", B.bool_t(), lambda b: B.app(B.const(cc.eval_b2), op_e, _bf(bu), b)),
                ev(k, v), _bf(bv), B.const(pv),
            )
            g_h = sb.add_import_def(
                B.idf(B.bool_t(), ev(k + 1, w_k), _bf(bo)),
                pr.trans(
                    B.bool_t(), ev(k + 1, w_k), s0_e, _bf(bo),
                    pf0,
                    pr.trans(B.bool_t(), s0_e, s1_e, _bf(bo), pf1, pr.trans(B.bool_t(), s1_e, s2_e, _bf(bo), pf2, pf3)),
                ),
            )
            wire_pf[w_k] = (k + 1, g_h)

        pout_h = _lift(out_wire, s)
        exp_ws_bit = B.w64_bit(B.slice_get(ws, B.w64_lit(7)), B.w64_lit(x_val))
        pt_ty = B.idf(B.bool_t(), cc.eval_circuit(n_e, s_e, c_expr, x_e), exp_ws_bit)
        pt_pf = pr.trans(
            B.bool_t(),
            cc.eval_circuit(n_e, s_e, c_expr, x_e),
            ev(s, out_wire),
            exp_ws_bit,
            pr.cong(B.nat(), B.bool_t(), B.lam("w", B.nat(), lambda w: B.app(B.const(cc.eval_table_d), n_e, gates_e, x_e, s_e, w)), B.fst(B.snd(c_expr)), B.nat_lit(out_wire), B.const(d_out_eq)),
            B.const(pout_h),
        )
        if conj_ty is None or conj_pf is None:
            conj_ty = pt_ty
            conj_pf = pt_pf
        else:
            conj_pf = pair_f(conj_ty, pt_ty, conj_pf, pt_pf)
            conj_ty = and_f(conj_ty, pt_ty)

    assert conj_ty is not None and conj_pf is not None
    return conj_ty, conj_pf


def certify_circuit_witness_slab(
    out_dir: Path,
    cert_name: str,
    n_vars: int,
    basis_id: int,
    target_fn_id: int,
    target_tt: int,
    gates_mod_a: Sequence[Tuple[int, int, int]],
    out_wire: int,
    full_parity4_computes: bool = False,
    run_tamper: bool = True,
) -> Dict[str, Any]:
    """Compile & dual-CCX verify a standalone Module-A `.slab` for a discovered `B2`/`U2` circuit witness.

    Decodes the circuit LIVE from `PVSNPCKT` `WORD_SLICE_LIT`, proves `Circuit(ws_n, ws_s)` acyclicity +
    `in_basis(ws_n, ws_s, basis_e, c_expr)`, AND proves exact `eval_circuit` agreement:
      * When `full_parity4_computes=True` (`1 <= n_vars <= 4`): proves universal `Computes n s c parity_fn`
        across ALL `2^n` input assignments.
      * When `full_parity4_computes=False` (`n_vars <= 6`): proves exact `eval_circuit` agreement against
        `w64_bit(slice_get ws 7, x)` on canonical pinned inputs spanning Hamming weights `0..n_vars`
        (`(0, 1, 3, 7, 15, 31, 63, 42)` masked to `< 2^n_vars`), while full `2^n`-row truth-table equality
        is independently verified in Python (`full_computes_proved = False`).
    All Zone-A words are pinned via `bind_ws_pin` (`0` dead slices, `0` `hstep`, `C99 == Rust` on opposite CCXs).
    """
    sb = B.SlabBuilder()
    pr = CompPrelude(sb, include_pigeonhole=False)
    cc = CircuitCore(sb, pr)

    wit_slice = pack_circuit_slice(
        n_vars=n_vars,
        basis_id=basis_id,
        out_wire=out_wire,
        target_fn_id=target_fn_id,
        expected_tt=target_tt,
        gates=gates_mod_a,
    )
    ws_h = sb.add_import_def(B.word_slice(), B.word_slice_lit(wit_slice))

    c_expr = cc.mk_circuit_from_ws(ws_h, n_vars, gates_mod_a, out_wire)
    basis_e = B.const(cc.basis_u2_d) if basis_id == BASIS_U2 else B.const(cc.basis_b2_d)
    pf_in_basis = cc.prove_concrete_in_basis(n_vars, basis_id, gates_mod_a, c_expr)

    n_e = cc.ws_nat_field(ws_h, 2)
    s_e = cc.ws_nat_field(ws_h, 3)

    pinned_inputs: List[int] = []
    if full_parity4_computes:
        assert 1 <= n_vars <= 4
        tgt_fn = B.app(B.const(cc.parity_fn_d), n_e)
        pf_comp = cc.prove_concrete_computes_linear(n_vars, gates_mod_a, out_wire, c_expr, tgt_fn)
        prop_ty = and_f(cc.in_basis(n_e, s_e, basis_e, c_expr), cc.computes(n_e, s_e, c_expr, tgt_fn))
        prop_pf = pair_f(cc.in_basis(n_e, s_e, basis_e, c_expr), cc.computes(n_e, s_e, c_expr, tgt_fn), pf_in_basis, pf_comp)
    else:
        assert 1 <= n_vars <= 6
        row_mask = (1 << n_vars) - 1
        raw_pts = (0, 1, 3, 7, 15, 31, 63, 42)
        seen_pts: set[int] = set()
        for pt in raw_pts:
            x_v = pt & row_mask
            if x_v not in seen_pts:
                seen_pts.add(x_v)
                pinned_inputs.append(x_v)
        eval_ty, eval_pf = _prove_pinned_evals_linear(
            sb, pr, cc, ws_h, n_vars, gates_mod_a, out_wire, c_expr, pinned_inputs
        )
        in_b_ty = cc.in_basis(n_e, s_e, basis_e, c_expr)
        prop_ty = and_f(in_b_ty, eval_ty)
        prop_pf = pair_f(in_b_ty, eval_ty, pf_in_basis, eval_pf)

    full_pf = cc.bind_ws_pin(ws_h, wit_slice, prop_pf)
    sb.add_thm(prop_ty, full_pf, name=f"ckt_wit_{cert_name}")
    built = sb.build()

    out_dir.mkdir(parents=True, exist_ok=True)
    slab_path = out_dir.joinpath(f"{cert_name}.slab")
    slab_path.write_bytes(built.slab_bytes)
    par = verify_opposite_ccx_parity(slab_path)
    tamper_ok = _tamper_check_slab(slab_path, built.zone_a_len) if (par["ok"] and run_tamper) else False

    meta = {
        "cert_name": cert_name,
        "cert_kind": "PVSNPCKT_MOD_A",
        "n_vars": n_vars,
        "n_gates": len(gates_mod_a),
        "basis_id": basis_id,
        "out_wire": out_wire,
        "target_tt": target_tt,
        "full_computes_proved": full_parity4_computes,
        "pinned_eval_inputs": pinned_inputs,
        "slab_path": str(slab_path),
        "slab_bytes": len(built.slab_bytes),
        "merkle_root": built.content_merkle_root.hex(),
        "claim_cid": built.items[0].cid.hex(),
        "zone_a_len": built.zone_a_len,
        "node_count": built.items[0].node_count,
        "dual_ccx_parity": par,
        "tamper_1bit_rejected": tamper_ok,
    }
    out_dir.joinpath(f"{cert_name}.json").write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")
    return meta


def certify_ge_potential_slab(
    out_dir: Path,
    cert_name: str,
    basis_id: int,
    weights: Sequence[int],
    min_slope_q16: int,
    worst_topo_idx: int,
    run_tamper: bool = True,
) -> Dict[str, Any]:
    """Compile & dual-CCX verify a finite-benchmark `PVSNPGEL` potential-soundness Module-A `.slab`.

    Explicitly certifies the exact integer soundness constraints (`w_g = 16`, `w_xor <= 0`,
    `w_bundle <= 0`, `16 + w_xor + w_bundle >= 1`) and the achieved 32-topology net slope
    bound `min_slope_q16` decoded LIVE from `PVSNPGEL` (never claims an all-`n` theorem).
    """
    wd1, wd2, wxr, wbn = (int(weights[0]), int(weights[1]), int(weights[2]), int(weights[3]))
    assert wxr <= 0 and wbn <= 0 and (16 + wxr + wbn) >= 1 and min_slope_q16 >= 0

    sb = B.SlabBuilder()
    pr = CompPrelude(sb, include_pigeonhole=False)
    cc = CircuitCore(sb, pr)

    # Pack into canonical PVSNPGEL word slice
    gel_slice = pack_gate_elim_slice(
        basis_id=basis_id,
        family_id=100 + basis_id,
        slope_num=min_slope_q16,
        slope_den=65536,
        offset_c=worst_topo_idx,
        base_n0=4,
        base_size_lb=16 + wxr + wbn,
        branches=[
            (0, 1, (wd1 + 16) & 0xFF, 1),
            (1, 1, (wd2 + 16) & 0xFF, 2),
            (2, 1, (-wxr) & 0xFF, 3),
            (3, 1, (-wbn) & 0xFF, 4),
        ],
    )
    ws_h = sb.add_import_def(B.word_slice(), B.word_slice_lit(gel_slice))
    ws = B.const(ws_h)

    # Decode live from ws: base_lb = ws[8] == 16 + wxr + wbn >= 1, neg_xor + neg_bn <= 15
    neg_xor_w = B.w64_and(B.w64_shr(B.slice_get(ws, B.w64_lit(12)), B.w64_lit(16)), B.w64_lit(0xFF))
    neg_bn_w = B.w64_and(B.w64_shr(B.slice_get(ws, B.w64_lit(13)), B.w64_lit(16)), B.w64_lit(0xFF))
    sum_neg = B.w64_add_lo(neg_xor_w, neg_bn_w, B.w64_lit(0))
    base_lb_ws = B.slice_get(ws, B.w64_lit(8))
    check_sum = B.w64_add_lo(base_lb_ws, sum_neg, B.w64_lit(0))

    eq1_ty = B.idf(B.w64(), check_sum, B.w64_lit(16))
    eq1_pf = B.refl_f(B.w64(), B.w64_lit(16))
    lt_ty = pr.nat_le(B.nat_lit(1), cc.ws_nat_field(ws_h, 8))
    lt_pf = pr.nat_le_const(1, 16 + wxr + wbn)

    claim_ty = and_f(eq1_ty, lt_ty)
    claim_pf = cc.bind_ws_pin(ws_h, gel_slice, pair_f(eq1_ty, lt_ty, eq1_pf, lt_pf))
    sb.add_thm(claim_ty, claim_pf, name=f"ge_pot_sound_{cert_name}")
    built = sb.build()

    out_dir.mkdir(parents=True, exist_ok=True)
    slab_path = out_dir.joinpath(f"{cert_name}.slab")
    slab_path.write_bytes(built.slab_bytes)
    par = verify_opposite_ccx_parity(slab_path)
    tamper_ok = _tamper_check_slab(slab_path, built.zone_a_len) if (par["ok"] and run_tamper) else False

    meta = {
        "cert_name": cert_name,
        "cert_kind": "PVSNPGEL_BENCH32_SOUNDNESS_MOD_A",
        "basis_id": basis_id,
        "weights": [wd1, wd2, wxr, wbn],
        "min_slope_q16": min_slope_q16,
        "worst_topo_idx": worst_topo_idx,
        "slab_path": str(slab_path),
        "slab_bytes": len(built.slab_bytes),
        "merkle_root": built.content_merkle_root.hex(),
        "claim_cid": built.items[0].cid.hex(),
        "zone_a_len": built.zone_a_len,
        "node_count": built.items[0].node_count,
        "dual_ccx_parity": par,
        "tamper_1bit_rejected": tamper_ok,
    }
    out_dir.joinpath(f"{cert_name}.json").write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")
    return meta


# ---------------------------------------------------------------------------
# Compact Active Sub-DAG Extractor for Circuit Witnesses
# ---------------------------------------------------------------------------

def _extract_active_mod_a_circuit(
    nv: int,
    ng: int,
    gates_u16: Sequence[int],
    out_neg: int,
) -> Tuple[List[Tuple[int, int, int]], int]:
    """Prune unreachable gates and remap wires into Module-A `CircuitCore` format (2..nv+1=vars)."""
    live = 1 << (ng - 1)
    for g in range(ng - 1, -1, -1):
        if (live >> g) & 1:
            u = (gates_u16[g] >> 4) & 63
            v = (gates_u16[g] >> 10) & 63
            if u >= nv:
                live |= 1 << (u - nv)
            if v >= nv:
                live |= 1 << (v - nv)

    wire_map: Dict[int, int] = {i: 2 + i for i in range(nv)}
    compact: List[Tuple[int, int, int]] = []
    for g in range(ng):
        if not ((live >> g) & 1):
            continue
        pk = gates_u16[g]
        op = pk & 15
        u = (pk >> 4) & 63
        v = (pk >> 10) & 63
        if g == ng - 1 and out_neg:
            op ^= 0xF
        compact.append((op, wire_map[u], wire_map[v]))
        wire_map[nv + g] = 2 + nv + len(compact) - 1
    out_wire = wire_map[nv + ng - 1]
    return compact, out_wire


# ---------------------------------------------------------------------------
# Async CPU Certifier State Machine
# ---------------------------------------------------------------------------

class HuntACertifier:
    def __init__(
        self,
        queue_dir: Path,
        const_file: Path,
        cert_dir: Path,
        summary_out: Path,
        max_slabs_per_poll: int = 4,
        keep_processed: bool = False,
    ) -> None:
        self.queue_dir = queue_dir
        self.const_file = const_file
        self.cert_dir = cert_dir
        self.slab_dir = cert_dir.joinpath("slabs")
        self.summary_out = summary_out
        self.max_slabs_per_poll = max(1, int(max_slabs_per_poll))
        self.keep_processed = bool(keep_processed)

        self.const_raw = const_file.read_bytes()
        self.const_data = parse_hunt_a_const(self.const_raw)
        self.fast_tables = FastVerifyTables(self.const_data)

        self.started_utc = _utc_now()
        self.t_start_ns = time.perf_counter_ns()
        self.batches_verified = 0
        self.batches_rejected = 0
        self.total_evals_observed = 0
        self.total_hits_observed = 0
        self.records_verified = 0
        self.records_rejected = 0
        self.records_by_subtrack: Dict[str, int] = {
            "k1_b2_n6": 0,
            "k2_u2_n6": 0,
            "k3a_highn_circuit": 0,
            "k3b_ge_potential": 0,
            "k4a_gf2_tensor": 0,
            "k4b_rr97_probe": 0,
        }
        self.seen_sigs: set[Tuple[int, str, int, int]] = set()
        self.unique_discoveries = 0

        # Best per-target / per-tensor / per-subtrack champions
        self.best_k1: Dict[str, Dict[str, Any]] = {}
        self.best_k2: Dict[str, Dict[str, Any]] = {}
        self.best_k3a: Dict[str, Dict[str, Any]] = {}
        self.best_k3b: Dict[str, Dict[str, Any]] = {}
        self.best_k4a: Dict[str, Dict[str, Any]] = {}
        self.best_k4b: Optional[Dict[str, Any]] = None
        self._best_k1_wit: Dict[str, Dict[str, Any]] = {}
        self._best_k2_wit: Dict[str, Dict[str, Any]] = {}
        self._best_k3b_wit: Dict[str, Dict[str, Any]] = {}
        self._best_k4a_wit: Dict[str, Dict[str, Any]] = {}

        self.certified_slabs: List[Dict[str, Any]] = []
        self.certified_slab_keys: set[str] = set()
        self.cadical_checks: Dict[str, Any] = {}
        self.barrier_audits: List[Dict[str, Any]] = []
        self.errors: List[str] = []

        self._run_baseline_cadical_and_barriers()

    def _run_baseline_cadical_and_barriers(self) -> None:
        """Run exact CaDiCaL 2.1.2 baseline cross-check + 3-Barrier Guard policy registration."""
        # 1. Exact CaDiCaL 2.1.2 sharp U2 PARITY_3 control (UNSAT at s=5, SAT at s=6 = 3n-3!)
        #    and B2 MOD_{3,0}^3 control (UNSAT at s=2, SAT at s=3!) — both verify in < 200 ms!
        par3_tt = BG.tt_parity(3)
        mod3_3_tt = BG.tt_mod3(3, 0)
        if BG.CADICAL_EXE.is_file():
            r_u2_un = BG.synthesize_circuit_cadical(3, 5, BASIS_U2, par3_tt, allow_neg_output=True, timeout_sec=10)
            r_u2_sat = BG.synthesize_circuit_cadical(3, 6, BASIS_U2, par3_tt, allow_neg_output=True, timeout_sec=10)
            r_b2_un = BG.synthesize_circuit_cadical(3, 2, BASIS_B2, mod3_3_tt, allow_neg_output=True, timeout_sec=10)
            r_b2_sat = BG.synthesize_circuit_cadical(3, 3, BASIS_B2, mod3_3_tt, allow_neg_output=True, timeout_sec=10)
            self.cadical_checks["u2_parity3_exact_opt"] = {
                "n_vars": 3,
                "basis": "U2",
                "s5_sat": bool(r_u2_un["sat"]),
                "s6_sat": bool(r_u2_sat["sat"]),
                "s5_wall_ns": int(r_u2_un["wall_ns"]),
                "s6_wall_ns": int(r_u2_sat["wall_ns"]),
                "exact_optimum_verified": (not r_u2_un["sat"]) and bool(r_u2_sat["sat"]),
            }
            self.cadical_checks["b2_mod3_3_exact_opt"] = {
                "n_vars": 3,
                "basis": "B2",
                "s2_sat": bool(r_b2_un["sat"]),
                "s3_sat": bool(r_b2_sat["sat"]),
                "s2_wall_ns": int(r_b2_un["wall_ns"]),
                "s3_wall_ns": int(r_b2_sat["wall_ns"]),
                "exact_optimum_verified": (not r_b2_un["sat"]) and bool(r_b2_sat["sat"]),
            }
            if (not r_u2_un["sat"]) and r_u2_sat["sat"] and r_u2_sat["witness"] is not None:
                wit = r_u2_sat["witness"]
                gates_t = [(int(g[0]), int(g[1]), int(g[2])) for g in wit["gates"]]
                meta = certify_circuit_witness_slab(
                    self.slab_dir,
                    "baseline_u2_parity3_s6_cadical",
                    3,
                    BASIS_U2,
                    1,
                    par3_tt,
                    gates_t,
                    int(wit["out_wire"]),
                    full_parity4_computes=True,
                    run_tamper=True,
                )
                self.certified_slabs.append(meta)
                self.certified_slab_keys.add("baseline_u2_parity3_s6_cadical")
        else:
            self.cadical_checks["u2_parity3_exact_opt"] = {"error": "cadical_exe_missing"}

        # 2. Register 3-Barrier Guard policy evaluations for all Track-A routes
        self.barrier_audits = [
            BG.evaluate_route_barriers(
                route_id="R2_TRACK_A_K1_B2_AFFDISP",
                target_rung=3,
                relativizes=False,
                algebrizes=True,
                rr_natural=True,
                basis_label="B2",
                notes="Finite n=6 B2 circuit falsifier & linear gate-elimination (capped at Rung 3).",
            ),
            BG.evaluate_route_barriers(
                route_id="R2_TRACK_A_K2_U2_BUNDLE",
                target_rung=3,
                relativizes=False,
                algebrizes=True,
                rr_natural=True,
                basis_label="U2",
                notes="Finite n=6 U2 wire-bundle falsifier & 4n-5n regime (capped at Rung 3).",
            ),
            BG.evaluate_route_barriers(
                route_id="R2_TRACK_A_K3_HIGHN_GE",
                target_rung=3,
                relativizes=False,
                algebrizes=True,
                rr_natural=True,
                basis_label="B2/U2",
                notes="n=7/8 circuit search & 32-topology finite GE potential miner (capped at Rung 3).",
            ),
            BG.evaluate_route_barriers(
                route_id="R2_TRACK_A_K4_GF2_TENSOR_NONNAT",
                target_rung=4,
                relativizes=False,
                algebrizes=False,
                rr_natural=False,
                basis_label="GF(2)_TENSOR_AND_NONLARGE_MCSP",
                notes="Non-large sparse algebraic/tensor probes only; empirical screening does not claim P!=NP.",
            ),
        ]

    def process_queue_once(self) -> int:
        """Scan queue_dir for pending `.r2q` files, verify, certify top breakthroughs, archive."""
        if not self.queue_dir.is_dir():
            return 0
        pending = sorted(self.queue_dir.glob("*.r2q"))
        if not pending:
            return 0

        proc_dir = self.queue_dir.joinpath("processed")
        rej_dir = self.queue_dir.joinpath("rejected")
        slabs_built_now = 0
        processed_count = 0

        for qpath in pending:
            try:
                parsed = read_and_verify_r2q_file(qpath)
            except Exception as exc:
                self.batches_rejected += 1
                self.errors.append(f"r2q_reject:{qpath.name}:{exc}")
                if not self.keep_processed:
                    rej_dir.mkdir(parents=True, exist_ok=True)
                    _atomic_replace(qpath, rej_dir.joinpath(qpath.name))
                continue

            hdr = parsed["header"]
            st = parsed["stats"]
            if hdr["hunt_id"] != R2_HUNT_ID_PVSNP or st["error_code"] != 0:
                self.batches_rejected += 1
                self.errors.append(f"batch_fault:{qpath.name}:hunt={hdr['hunt_id']}:err={st['error_code']}")
                if not self.keep_processed:
                    rej_dir.mkdir(parents=True, exist_ok=True)
                    _atomic_replace(qpath, rej_dir.joinpath(qpath.name))
                continue

            self.batches_verified += 1
            self.total_evals_observed += int(st["evals_completed"])
            self.total_hits_observed += int(st["hits_total"])

            for rec in parsed["records"]:
                ok, det = verify_candidate_record(rec, self.const_data, fast_tables=self.fast_tables)
                if not ok:
                    self.records_rejected += 1
                    self.errors.append(f"rec_reject:{qpath.name}:wid={rec['work_id']}:{det.get('error')}")
                    continue
                self.records_verified += 1
                sub = str(det["subtrack"])
                self.records_by_subtrack[sub] = self.records_by_subtrack.get(sub, 0) + 1

                sig_key = (int(rec["kind_id"]), sub, int(rec["sig_lo"]), int(rec["sig_hi"]))
                is_new = sig_key not in self.seen_sigs
                if is_new:
                    self.seen_sigs.add(sig_key)
                    self.unique_discoveries += 1

                if sub == "k1_b2_n6":
                    tk = str(det["target_idx"])
                    prev = self.best_k1.get(tk)
                    cand_tuple = (int(det["hmin"]), int(det["active_gates"]))
                    if prev is None or cand_tuple < (prev["hmin"], prev["active_gates"]):
                        self.best_k1[tk] = {
                            "target_idx": int(det["target_idx"]),
                            "hmin": int(det["hmin"]),
                            "active_gates": int(det["active_gates"]),
                            "out_neg": int(det["out_neg"]),
                            "work_id": int(rec["work_id"]),
                            "batch_seq": int(rec["batch_seq"]),
                            "sig_lo_hex": hex(rec["sig_lo"]),
                        }
                        ckey = f"k1_t{tk}_h{det['hmin']}_g{det['active_gates']}"
                        if det["hmin"] == 0:
                            self._best_k1_wit[tk] = {
                                "ckey": ckey,
                                "target_idx": int(det["target_idx"]),
                                "target_tt": int(det["target_tt"]),
                                "gates_u16": list(det["gates_u16"]),
                                "out_neg": int(det["out_neg"]),
                            }
                        if det["hmin"] == 0 and ckey not in self.certified_slab_keys and slabs_built_now < self.max_slabs_per_poll:
                            compact, ow = _extract_active_mod_a_circuit(6, 24, det["gates_u16"], det["out_neg"])
                            meta = certify_circuit_witness_slab(
                                self.slab_dir, ckey, 6, BASIS_B2, int(det["target_idx"]), int(det["target_tt"]), compact, ow, False, True
                            )
                            self.certified_slabs.append(meta)
                            self.certified_slab_keys.add(ckey)
                            slabs_built_now += 1

                elif sub == "k2_u2_n6":
                    tk = str(det["target_idx"])
                    prev = self.best_k2.get(tk)
                    if prev is None or int(det["active_gates"]) < prev["active_gates"]:
                        self.best_k2[tk] = {
                            "target_idx": int(det["target_idx"]),
                            "active_gates": int(det["active_gates"]),
                            "best_1v_elim": int(det["best_1v_elim"]),
                            "out_neg": int(det["out_neg"]),
                            "work_id": int(rec["work_id"]),
                            "batch_seq": int(rec["batch_seq"]),
                            "sig_lo_hex": hex(rec["sig_lo"]),
                        }
                        ckey = f"k2_t{tk}_g{det['active_gates']}"
                        self._best_k2_wit[tk] = {
                            "ckey": ckey,
                            "target_idx": int(det["target_idx"]),
                            "target_tt": int(det["target_tt"]),
                            "gates_u16": list(det["gates_u16"]),
                            "out_neg": int(det["out_neg"]),
                        }
                        if ckey not in self.certified_slab_keys and slabs_built_now < self.max_slabs_per_poll:
                            compact, ow = _extract_active_mod_a_circuit(6, 28, det["gates_u16"], det["out_neg"])
                            meta = certify_circuit_witness_slab(
                                self.slab_dir, ckey, 6, BASIS_U2, int(det["target_idx"]), int(det["target_tt"]), compact, ow, False, True
                            )
                            self.certified_slabs.append(meta)
                            self.certified_slab_keys.add(ckey)
                            slabs_built_now += 1

                elif sub == "k3a_highn_circuit":
                    tk = str(det["target_idx"])
                    prev = self.best_k3a.get(tk)
                    cand_tuple = (int(det["hmin"]), int(det["active_gates"]))
                    if prev is None or cand_tuple < (prev["hmin"], prev["active_gates"]):
                        self.best_k3a[tk] = {
                            "target_idx": int(det["target_idx"]),
                            "n_vars": int(det["n_vars"]),
                            "basis_id": int(det["basis_id"]),
                            "hmin": int(det["hmin"]),
                            "active_gates": int(det["active_gates"]),
                            "work_id": int(rec["work_id"]),
                            "batch_seq": int(rec["batch_seq"]),
                        }

                elif sub == "k3b_ge_potential":
                    bk = "U2" if det["basis_id"] == 1 else "B2"
                    prev = self.best_k3b.get(bk)
                    if prev is None or int(det["min_slope_q16"]) > prev["min_slope_q16"]:
                        self.best_k3b[bk] = {
                            "basis": bk,
                            "basis_id": int(det["basis_id"]),
                            "w_g": int(det["w_g"]),
                            "weights": list(det["weights"]),
                            "min_slope_q16": int(det["min_slope_q16"]),
                            "worst_topo_idx": int(det["worst_topo_idx"]),
                            "work_id": int(rec["work_id"]),
                            "batch_seq": int(rec["batch_seq"]),
                        }
                        ckey = f"k3b_{bk.lower()}_s{det['min_slope_q16']}"
                        self._best_k3b_wit[bk] = {
                            "ckey": ckey,
                            "basis_id": int(det["basis_id"]),
                            "weights": list(det["weights"]),
                            "min_slope_q16": int(det["min_slope_q16"]),
                            "worst_topo_idx": int(det["worst_topo_idx"]),
                        }
                        if ckey not in self.certified_slab_keys and slabs_built_now < self.max_slabs_per_poll:
                            meta = certify_ge_potential_slab(
                                self.slab_dir,
                                ckey,
                                int(det["basis_id"]),
                                det["weights"],
                                int(det["min_slope_q16"]),
                                int(det["worst_topo_idx"]),
                                run_tamper=True,
                            )
                            self.certified_slabs.append(meta)
                            self.certified_slab_keys.add(ckey)
                            slabs_built_now += 1

                elif sub == "k4a_gf2_tensor":
                    tk = str(det["tensor_idx"])
                    prev = self.best_k4a.get(tk)
                    if prev is None or int(det["rank"]) < prev["rank"]:
                        self.best_k4a[tk] = {
                            "tensor_idx": int(det["tensor_idx"]),
                            "rank": int(det["rank"]),
                            "seed_rank": int(det["seed_rank"]),
                            "record_rank": int(det["record_rank"]),
                            "tensor_err": int(det["tensor_err"]),
                            "work_id": int(rec["work_id"]),
                            "batch_seq": int(rec["batch_seq"]),
                            "sig_lo_hex": hex(rec["sig_lo"]),
                        }
                        ckey = f"k4a_t{tk}_r{det['rank']}"
                        self._best_k4a_wit[tk] = {
                            "ckey": ckey,
                            "tensor_idx": int(det["tensor_idx"]),
                            "triples": list(det["triples"]),
                        }
                        if ckey not in self.certified_slab_keys and slabs_built_now < self.max_slabs_per_poll:
                            meta = certify_gf2_tensor_slab(
                                self.slab_dir,
                                ckey,
                                int(det["tensor_idx"]),
                                self.const_data["k4"][int(det["tensor_idx"])],
                                det["triples"],
                                run_tamper=True,
                            )
                            self.certified_slabs.append(meta)
                            self.certified_slab_keys.add(ckey)
                            slabs_built_now += 1

                elif sub == "k4b_rr97_probe":
                    sc = int(rec["score_q16"])
                    if self.best_k4b is None or sc > self.best_k4b["score_q16"]:
                        self.best_k4b = {
                            "score_q16": sc,
                            "theta_hex": hex(det["theta"]),
                            "rand_hits_1024": int(det["rand_hits_1024"]),
                            "prg_hits_1024": int(det["prg_hits_1024"]),
                            "hard_hits_16": int(det["hard_hits_16"]),
                            "non_large": bool(det["non_large"]),
                            "work_id": int(rec["work_id"]),
                            "batch_seq": int(rec["batch_seq"]),
                        }

            if not self.keep_processed:
                proc_dir.mkdir(parents=True, exist_ok=True)
                _atomic_replace(qpath, proc_dir.joinpath(qpath.name))
            processed_count += 1

        return processed_count

    def certify_final_champions(self) -> int:
        """Certify any final global champions deferred by per-poll `.slab` rate limiting."""
        built_cnt = 0
        for tk in sorted(self._best_k1_wit.keys()):
            w = self._best_k1_wit[tk]
            ckey = str(w["ckey"])
            if ckey not in self.certified_slab_keys:
                compact, ow = _extract_active_mod_a_circuit(6, 24, w["gates_u16"], int(w["out_neg"]))
                meta = certify_circuit_witness_slab(
                    self.slab_dir, ckey, 6, BASIS_B2, int(w["target_idx"]), int(w["target_tt"]), compact, ow, False, True
                )
                self.certified_slabs.append(meta)
                self.certified_slab_keys.add(ckey)
                built_cnt += 1
        for tk in sorted(self._best_k2_wit.keys()):
            w = self._best_k2_wit[tk]
            ckey = str(w["ckey"])
            if ckey not in self.certified_slab_keys:
                compact, ow = _extract_active_mod_a_circuit(6, 28, w["gates_u16"], int(w["out_neg"]))
                meta = certify_circuit_witness_slab(
                    self.slab_dir, ckey, 6, BASIS_U2, int(w["target_idx"]), int(w["target_tt"]), compact, ow, False, True
                )
                self.certified_slabs.append(meta)
                self.certified_slab_keys.add(ckey)
                built_cnt += 1
        for bk in sorted(self._best_k3b_wit.keys()):
            w = self._best_k3b_wit[bk]
            ckey = str(w["ckey"])
            if ckey not in self.certified_slab_keys:
                meta = certify_ge_potential_slab(
                    self.slab_dir,
                    ckey,
                    int(w["basis_id"]),
                    w["weights"],
                    int(w["min_slope_q16"]),
                    int(w["worst_topo_idx"]),
                    run_tamper=True,
                )
                self.certified_slabs.append(meta)
                self.certified_slab_keys.add(ckey)
                built_cnt += 1
        for tk in sorted(self._best_k4a_wit.keys()):
            w = self._best_k4a_wit[tk]
            ckey = str(w["ckey"])
            if ckey not in self.certified_slab_keys:
                meta = certify_gf2_tensor_slab(
                    self.slab_dir,
                    ckey,
                    int(w["tensor_idx"]),
                    self.const_data["k4"][int(w["tensor_idx"])],
                    w["triples"],
                    run_tamper=True,
                )
                self.certified_slabs.append(meta)
                self.certified_slab_keys.add(ckey)
                built_cnt += 1
        return built_cnt

    def build_summary(self) -> Dict[str, Any]:
        all_slabs_ok = all(
            bool(m["dual_ccx_parity"]["ok"]) and bool(m["tamper_1bit_rejected"])
            for m in self.certified_slabs
        )
        verdict = (
            "PASS"
            if (
                self.batches_rejected == 0
                and self.records_rejected == 0
                and all_slabs_ok
                and len(self.errors) == 0
            )
            else "FAIL"
        )
        return {
            "schema": "r2_hunt_a_cert_summary_v1",
            "verdict": verdict,
            "hunt_id": R2_HUNT_ID_PVSNP,
            "hunt_name": "hunt_a_pvsnp",
            "started_utc": self.started_utc,
            "updated_utc": _utc_now(),
            "uptime_ns": time.perf_counter_ns() - self.t_start_ns,
            "const_blake3": self.const_data["blake3"],
            "scope_disclaimer": (
                "Finite-n circuit witnesses (n in {4, 6, 7, 8}), 32-topology finite GE potential "
                "soundness bounds, finite GF(2) tensor-rank decompositions, and 1,024-sample RR97 "
                "probes prove NOTHING about P != NP or any super-linear circuit lower bound beyond "
                "the exact finite statements checked by dual opposite-CCX C99==Rust verifiers."
            ),
            "totals": {
                "batches_verified": self.batches_verified,
                "batches_rejected": self.batches_rejected,
                "total_evals_observed": self.total_evals_observed,
                "total_hits_observed": self.total_hits_observed,
                "records_verified": self.records_verified,
                "records_rejected": self.records_rejected,
                "unique_discoveries": self.unique_discoveries,
                "certified_slabs_count": len(self.certified_slabs),
                "all_slabs_dual_ccx_ok": all_slabs_ok,
            },
            "records_by_subtrack": dict(self.records_by_subtrack),
            "best_discoveries": {
                "k1_b2_n6": self.best_k1,
                "k2_u2_n6": self.best_k2,
                "k3a_highn_circuit": self.best_k3a,
                "k3b_ge_potential": self.best_k3b,
                "k4a_gf2_tensor": self.best_k4a,
                "k4b_rr97_probe": self.best_k4b,
            },
            "cadical_checks": self.cadical_checks,
            "barrier_audits": self.barrier_audits,
            "certified_slabs": self.certified_slabs,
            "errors": self.errors,
        }

    def write_summary(self) -> Dict[str, Any]:
        s = self.build_summary()
        _atomic_write_json(self.summary_out, s)
        return s


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description="Async CPU Certifier Daemon for Round-2 Hunt A (PvsNP)")
    ap.add_argument("--queue-dir", type=Path, default=DEFAULT_QUEUE_DIR)
    ap.add_argument("--const-file", type=Path, default=DEFAULT_CONST_BIN)
    ap.add_argument("--cert-dir", type=Path, default=DEFAULT_CERT_DIR)
    ap.add_argument("--summary-out", type=Path, default=DEFAULT_SUMMARY_OUT)
    ap.add_argument("--stop-file", type=Path, default=None)
    ap.add_argument("--once", action="store_true", help="Process pending .r2q files once and exit")
    ap.add_argument("--poll-ms", type=int, default=250)
    ap.add_argument("--max-slabs-per-poll", type=int, default=4)
    ap.add_argument("--keep-processed", action="store_true", help="Do not move processed .r2q files")
    args = ap.parse_args(argv)

    cert = HuntACertifier(
        queue_dir=args.queue_dir,
        const_file=args.const_file,
        cert_dir=args.cert_dir,
        summary_out=args.summary_out,
        max_slabs_per_poll=args.max_slabs_per_poll,
        keep_processed=args.keep_processed,
    )

    if args.once:
        cert.process_queue_once()
        cert.certify_final_champions()
        summary = cert.write_summary()
        print(json.dumps(summary, indent=2))
        return 0 if summary["verdict"] == "PASS" else 1

    # Continuous daemon loop until --stop-file appears (draining any remaining backlog before exit)
    cert.write_summary()
    while True:
        n_proc = cert.process_queue_once()
        if n_proc > 0:
            cert.write_summary()
        if args.stop_file is not None and args.stop_file.is_file():
            # Final drain pass
            while cert.process_queue_once() > 0:
                pass
            cert.certify_final_champions()
            summary = cert.write_summary()
            return 0 if summary["verdict"] == "PASS" else 1
        _sleep_ms(args.poll_ms)


if __name__ == "__main__":
    raise SystemExit(main())
