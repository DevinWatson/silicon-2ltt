r"""Pure-Silicon Mathematical "Big Bang" — Track 3 (Epochs 53..54) Orchestrator
(`run_track3_positivity_carry_miner.py`: Open GPU `262,144`-Vector Dyadic-Interval
Weil Positivity Miner across 6 Growing Widths, Kummer's Binary Carry-Valuation
Conservation, Carry-Save Witt Convergence & Exact Genus-2 Newton-Fejer-Li
Critical-Circle Moment Positivity).

Executes on the AMD Radeon RX 7900 XTX (`gfx1100`), verifies `0` mismatches against
`track3_cpu.exe` across both GPU kernels (`262,144` 6D integer test-function weight
vectors x `6` growing-width dyadic Weil matrices + `65,536` carry/Kummer pairs +
`2,612` smooth genus-2 curves), mines the exact Rayleigh-quotient extremal integer
test vectors & palindromic symmetry invariants, extends `arena_epoch52.json` ->
`arena_epoch54.json`, and emits `evidence/track3_positivity_carry_receipt.json`.

Mandatory Scope & Paper-Inputs Note (`AGENTS.md`):
  - Paper inputs on record (not formalised in Lean here): Kummer (1852, J. Reine
    Angew. Math. 44, 93-146); Weil (1948, Courbes algebriques; 1952, Medd. Lunds
    Univ. Mat. Sem.); Li (1997, J. Number Theory 65, 325-333).
  - Finite-`n` evaluations and fixed-width Weil positivity certificates say NOTHING
    about the zeros of `zeta(s)` over `Q`, function-field positivity applies strictly
    to curves over `F_p`, and no route to RH is claimed.
"""

from __future__ import annotations

import ctypes
import json
import subprocess
import tempfile
import time
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Tuple

import numpy as np

from gpu_driver import GpuSlotLease, HipRuntimeBB
from run_big_bang import EVIDENCE_DIR
from run_stage3_carry_rh_positivity import (
    S3A_CURVE_OUT_DTYPE,
    S3_CPU_EXE,
    build_smooth_genus2_curves,
    inv_sqrt_int_dyadic_enclosure,
    log_int_rat_enclosure,
    tent_autocorr_enclosure,
)
from run_wave13_grobner_tropical import load_arena_json
from run_wave16_heyting_ackermann_adjunction import TAG_NAMES_W16

T3_HSACO = Path(r"E:\silicon-big-bang-20261118\bin\track3_positivity_carry_miner.hsaco")
T3_CPU_EXE = Path(r"E:\silicon-big-bang-20261118\bin\track3_cpu.exe")

TAG_WEIL_MINER = 65  # Open 262,144-Vector 6-Width Dyadic-Interval Weil Positivity Miner
TAG_CARRY_INV  = 66  # Kummer Carry-Valuation Conservation, CSA Witt Depth & Genus-2 Newton-Li

TAG_NAMES_T3 = dict(TAG_NAMES_W16)
TAG_NAMES_T3.update(
    {
        TAG_WEIL_MINER: "WEIL_MINER",
        TAG_CARRY_INV: "CARRY_INV",
    }
)

T3A_VEC_OUT_DTYPE = np.dtype(
    [
        ("q_lower", "<i8", (6,)),
        ("norm_sq", "<u4"),
        ("all_widths_pos_ok", "<u4"),
    ],
    align=True,
)
assert T3A_VEC_OUT_DTYPE.itemsize == 56

T3A_SUMMARY_DTYPE = np.dtype(
    [
        ("ldlt_min_pivots", "<i8", (6,)),
        ("widths_ldlt_certified_pd", "<u4"),
        ("pad", "<u4"),
    ],
    align=True,
)
assert T3A_SUMMARY_DTYPE.itemsize == 56

T3B_CURVE_IN_DTYPE = np.dtype(
    [
        ("p", "<i8"),
        ("s1", "<i8"),
        ("b2", "<i8"),
        ("pad", "<i8"),
    ],
    align=True,
)
assert T3B_CURVE_IN_DTYPE.itemsize == 32

T3B_CURVE_OUT_DTYPE = np.dtype(
    [
        ("N8_trace", "<i8"),
        ("fejer_li_sum4", "<i8"),
        ("cauchy_moment_1_to_8_ok", "<u4"),
        ("fejer_even_1_to_4_ok", "<u4"),
    ],
    align=True,
)
assert T3B_CURVE_OUT_DTYPE.itemsize == 24


class ParamsT3a(ctypes.Structure):
    _fields_ = [
        ("weil_lo", ctypes.c_void_p),
        ("weil_hi", ctypes.c_void_p),
        ("vec_out", ctypes.c_void_p),
        ("summary", ctypes.c_void_p),
        ("n_vecs", ctypes.c_uint32),
        ("pad", ctypes.c_uint32),
    ]


class ParamsT3b(ctypes.Structure):
    _fields_ = [
        ("carry_flags", ctypes.c_void_p),
        ("csa_depths", ctypes.c_void_p),
        ("curves", ctypes.c_void_p),
        ("curve_out", ctypes.c_void_p),
        ("n_pairs", ctypes.c_uint32),
        ("n_curves", ctypes.c_uint32),
    ]


def exp_rat_enclosure(x: Fraction) -> Tuple[Fraction, Fraction]:
    """Rigorous pure-rational enclosure `[lo, hi]` of `exp(x)` for `|x| <= 4` (`0` floats!)."""
    if x == 0:
        return Fraction(1), Fraction(1)
    if x > 0:
        # `sum_{k=0}^{17} x^k / k! <= exp(x) <= sum_{k=0}^{17} x^k / k! + (x^18 / 18!) / (1 - x/19)`
        acc = Fraction(0)
        term = Fraction(1)
        for k in range(18):
            acc += term
            term = term * x / (k + 1)
        rem = term / (1 - x / 19)
        return acc, acc + rem
    # For `x < 0`, enclose `exp(-x)` and invert `[lo_p, hi_p]` -> `[1/hi_p, 1/lo_p]`!
    lo_p, hi_p = exp_rat_enclosure(-x)
    return Fraction(1, 1) / hi_p, Fraction(1, 1) / lo_p


def build_6width_6x6_dyadic_weil_matrices() -> Tuple[np.ndarray, np.ndarray, List[Dict[str, Any]]]:
    """Constructs 6 growing-width `6 x 6` dyadic-interval Weil explicit-formula matrices
    (incorporating exact Weil pole terms `Phi(0) + Phi(1)`, kinetic+mass inner product,
    and prime-power subtractions up to `p^m <= 19`) in `2^20`-scaled `[Lo, Hi]` (`0` floats!)."""
    SW = 1 << 20
    primes = [2, 3, 5, 7, 11, 13, 17, 19]
    prime_powers: List[Tuple[int, int, int]] = []
    for p in primes:
        pm = p
        m = 1
        while pm <= 21:
            prime_powers.append((pm, p, m))
            pm *= p
            m += 1

    ln_encl = {p: log_int_rat_enclosure(p) for p in primes}
    inv_rt = {pm: inv_sqrt_int_dyadic_enclosure(pm) for pm, _, _ in prime_powers}

    lo_mats = np.zeros((6, 36), dtype=np.int64)
    hi_mats = np.zeros((6, 36), dtype=np.int64)
    meta: List[Dict[str, Any]] = []

    for w in range(6):
        h = Fraction(w + 2, 16)  # 2/16, 3/16, 4/16, 5/16, 6/16, 7/16
        max_supp = 7 * h         # 6 tent centers `0..5h` + radius `2h` => `7h`!
        active_pp: List[str] = []
        for pm, p, m in sorted(prime_powers):
            lp_lo, _ = ln_encl[p]
            if m * lp_lo < max_supp:
                active_pp.append(f"{p}^{m}" if m > 1 else str(p))

        # Enclose `<phi_j, exp(+x/2)>` and `<phi_j, exp(-x/2)>` (`> 0` for all `j = 0..5`)!
        # Exact identity: `int_{(j-1)h}^{(j+1)h} tent_h(x - j*h) * exp(+-x/2) dx = exp(+-j*h/2) * (4/h) * (exp(h/4) - exp(-h/4))^2`!
        eh4_lo, eh4_hi = exp_rat_enclosure(h / 4)
        emh4_lo, emh4_hi = exp_rat_enclosure(-h / 4)
        diff_lo = max(Fraction(0), eh4_lo - emh4_hi)
        diff_hi = eh4_hi - emh4_lo
        base_fac_lo = (Fraction(4, 1) / h) * diff_lo * diff_lo
        base_fac_hi = (Fraction(4, 1) / h) * diff_hi * diff_hi

        ip_pos: List[Tuple[Fraction, Fraction]] = []
        ip_neg: List[Tuple[Fraction, Fraction]] = []
        for j in range(6):
            ep_lo, ep_hi = exp_rat_enclosure(Fraction(j, 2) * h)
            en_lo, en_hi = exp_rat_enclosure(Fraction(-j, 2) * h)
            ip_pos.append((ep_lo * base_fac_lo, ep_hi * base_fac_hi))
            ip_neg.append((en_lo * base_fac_lo, en_hi * base_fac_hi))

        for j in range(6):
            for k in range(6):
                if j == k:
                    main_term = Fraction(2, 1) / h + Fraction(1, 4) * (Fraction(2, 3) * h)
                elif abs(j - k) == 1:
                    main_term = Fraction(-1, 1) / h + Fraction(1, 4) * (Fraction(1, 6) * h)
                else:
                    main_term = Fraction(0)

                # Symmetrized Weil pole term `(Phi_{jk}(1) + Phi_{jk}(0))` (`>= 0`):
                pj_p0, pj_p1 = ip_pos[j]
                pk_n0, pk_n1 = ip_neg[k]
                pj_n0, pj_n1 = ip_neg[j]
                pk_p0, pk_p1 = ip_pos[k]
                pole_lo = pj_p0 * pk_n0 + pj_n0 * pk_p0
                pole_hi = pj_p1 * pk_n1 + pj_n1 * pk_p1

                sub_lo = Fraction(0)
                sub_hi = Fraction(0)
                delta = (j - k) * h
                for pm, p, m in prime_powers:
                    lp0, lp1 = ln_encl[p]
                    x0, x1 = m * lp0, m * lp1
                    if x0 >= max_supp:
                        continue
                    ir0, ir1 = inv_rt[pm]
                    w0, w1 = lp0 * ir0, lp1 * ir1
                    cp0, cp1 = tent_autocorr_enclosure(x0, x1, delta, h)
                    cn0, cn1 = tent_autocorr_enclosure(-x1, -x0, delta, h)
                    sub_lo += w0 * (cp0 + cn0)
                    sub_hi += w1 * (cp1 + cn1)

                val_lo = main_term + pole_lo - sub_hi
                val_hi = main_term + pole_hi - sub_lo
                s_lo = val_lo * SW
                s_hi = val_hi * SW
                i_lo = s_lo.numerator // s_lo.denominator
                i_hi = -((-s_hi.numerator) // s_hi.denominator)
                lo_mats[w, j * 6 + k] = int(i_lo)
                hi_mats[w, j * 6 + k] = int(i_hi)

        meta.append(
            {
                "width_index": w,
                "step_h_rational": f"{h.numerator}/{h.denominator}",
                "max_support_rational": f"{max_supp.numerator}/{max_supp.denominator}",
                "active_prime_powers": active_pp,
            }
        )

    return lo_mats.reshape(-1), hi_mats.reshape(-1), meta


def build_smooth_curve_lpolys() -> np.ndarray:
    """Extracts exact `(p, s1, b2)` Weil L-polynomial invariants for all `2,612` smooth
    genus-2 curves `y^2 = f(x)` over `F_3, F_5, F_7` via `stage3_cpu.exe`."""
    all_c = build_smooth_genus2_curves()
    with tempfile.TemporaryDirectory() as tmpd:
        tp = Path(tmpd)
        f_cin = tp / "cin.bin"
        f_v = tp / "viol.bin"
        f_cout = tp / "cout.bin"
        f_cin.write_bytes(all_c.tobytes())
        subprocess.run([str(S3_CPU_EXE), "1", str(len(all_c)), str(f_cin), str(f_v), str(f_cout)], check=True)
        cout = np.frombuffer(f_cout.read_bytes(), dtype=S3A_CURVE_OUT_DTYPE)

    smooth_mask = all_c["is_smooth"] == 1
    sm_rows = cout[smooth_mask]
    out = np.zeros(len(sm_rows), dtype=T3B_CURVE_IN_DTYPE)
    out["p"] = sm_rows["p"].astype(np.int64)
    out["s1"] = sm_rows["s1"].astype(np.int64)
    out["b2"] = sm_rows["b2"].astype(np.int64)
    return out


def decode_vec6(gid: int) -> List[int]:
    v = [((gid >> (3 * k)) & 7) - 3 for k in range(6)]
    if all(x == 0 for x in v):
        return [1, 1, 1, 1, 1, 1]
    return v


def main() -> None:
    t0_ns = time.perf_counter_ns()
    weil_lo, weil_hi, weil_meta = build_6width_6x6_dyadic_weil_matrices()
    curves_lpoly = build_smooth_curve_lpolys()

    n_vecs = 262_144
    n_pairs = 65_536
    n_curves = len(curves_lpoly)
    assert n_curves == 2612

    receipt_path = EVIDENCE_DIR / "track3_positivity_carry_receipt.json"

    with GpuSlotLease(
        who="Antigravity (silicon-big-bang-track3)",
        what="Track 3 Open 262k-Vector 6-Width Dyadic Weil Miner + Kummer Carry + Genus-2 Li on RX 7900 XTX",
        evidence=str(receipt_path),
    ) as lease:
        hip = HipRuntimeBB(T3_HSACO)

        # 1. `k_t3a_weil_testfn_positivity_miner` (`262,144` 6D test vectors x `6` widths)
        d_wlo = hip.malloc(weil_lo.nbytes); hip.h2d(d_wlo, weil_lo)
        d_whi = hip.malloc(weil_hi.nbytes); hip.h2d(d_whi, weil_hi)
        d_vout = hip.malloc(n_vecs * T3A_VEC_OUT_DTYPE.itemsize)
        d_sum = hip.malloc(T3A_SUMMARY_DTYPE.itemsize)
        w1_us = hip.launch_sync(
            "k_t3a_weil_testfn_positivity_miner",
            n_vecs,
            ParamsT3a(d_wlo, d_whi, d_vout, d_sum, n_vecs, 0),
        )
        gpu_vout = np.empty(n_vecs, dtype=T3A_VEC_OUT_DTYPE)
        gpu_sum = np.empty(1, dtype=T3A_SUMMARY_DTYPE)
        hip.d2h(gpu_vout, d_vout)
        hip.d2h(gpu_sum, d_sum)
        for ptr in (d_wlo, d_whi, d_vout, d_sum):
            hip.free(ptr)

        # 2. `k_t3b_kummer_carry_and_li_positivity` (`65,536` pairs + `2,612` genus-2 curves)
        d_flg = hip.malloc(n_pairs)
        d_dep = hip.malloc(n_pairs)
        d_cin = hip.malloc(curves_lpoly.nbytes); hip.h2d(d_cin, curves_lpoly)
        d_cout = hip.malloc(n_curves * T3B_CURVE_OUT_DTYPE.itemsize)
        w2_us = hip.launch_sync(
            "k_t3b_kummer_carry_and_li_positivity",
            n_pairs,
            ParamsT3b(d_flg, d_dep, d_cin, d_cout, n_pairs, n_curves),
        )
        gpu_flg = np.empty(n_pairs, dtype=np.uint8)
        gpu_dep = np.empty(n_pairs, dtype=np.uint8)
        gpu_cout = np.empty(n_curves, dtype=T3B_CURVE_OUT_DTYPE)
        hip.d2h(gpu_flg, d_flg)
        hip.d2h(gpu_dep, d_dep)
        hip.d2h(gpu_cout, d_cout)
        for ptr in (d_flg, d_dep, d_cin, d_cout):
            hip.free(ptr)

        dev_name = hip.device_name
        gpu_launches = hip.total_launches
        gpu_wall_us = hip.total_wall_us
        hip.close()
        lease.set_outcome("completed", f"2 launches ({gpu_wall_us} us): WeilMiner({w1_us} us) + KummerLi({w2_us} us)")

    # =========================================================================
    # Full Bit-for-Bit Differential CPU Replay Verification (`0` Mismatches!)
    # =========================================================================
    cpu_mismatches = 0
    with tempfile.TemporaryDirectory() as tmpd:
        tp = Path(tmpd)
        fwlo, fwhi, fvout, fsum = tp / "wlo.bin", tp / "whi.bin", tp / "vout.bin", tp / "sum.bin"
        fwlo.write_bytes(weil_lo.tobytes())
        fwhi.write_bytes(weil_hi.tobytes())
        subprocess.run([str(T3_CPU_EXE), "1", str(n_vecs), str(fwlo), str(fwhi), str(fvout), str(fsum)], check=True)
        cpu_vout = np.frombuffer(fvout.read_bytes(), dtype=T3A_VEC_OUT_DTYPE)
        cpu_sum = np.frombuffer(fsum.read_bytes(), dtype=T3A_SUMMARY_DTYPE)
        if not np.array_equal(gpu_vout, cpu_vout):
            cpu_mismatches += int(np.sum(gpu_vout != cpu_vout))
        if not np.array_equal(gpu_sum, cpu_sum):
            cpu_mismatches += 1

        fcin, fcflg, fcdep, fcout = tp / "cin.bin", tp / "cflg.bin", tp / "cdep.bin", tp / "cout.bin"
        fcin.write_bytes(curves_lpoly.tobytes())
        subprocess.run(
            [str(T3_CPU_EXE), "2", str(n_pairs), str(n_curves), str(fcin), str(fcflg), str(fcdep), str(fcout)],
            check=True,
        )
        cpu_flg = np.frombuffer(fcflg.read_bytes(), dtype=np.uint8)
        cpu_dep = np.frombuffer(fcdep.read_bytes(), dtype=np.uint8)
        cpu_cout = np.frombuffer(fcout.read_bytes(), dtype=T3B_CURVE_OUT_DTYPE)
        if not np.array_equal(gpu_flg, cpu_flg):
            cpu_mismatches += int(np.sum(gpu_flg != cpu_flg))
        if not np.array_equal(gpu_dep, cpu_dep):
            cpu_mismatches += int(np.sum(gpu_dep != cpu_dep))
        if not np.array_equal(gpu_cout, cpu_cout):
            cpu_mismatches += int(np.sum(gpu_cout != cpu_cout))

    assert cpu_mismatches == 0, f"Track 3 CPU/GPU mismatches: {cpu_mismatches}"

    # Verify positivity & extract exact Rayleigh-quotient extremal test vectors per width (pure integer!)
    sm0 = gpu_sum[0]
    widths_pd = int(sm0["widths_ldlt_certified_pd"])
    all_vecs_pos_per_width = [int(np.sum(gpu_vout["q_lower"][:, w] > 0)) for w in range(6)]
    all_6_pos_vecs = int(np.sum(gpu_vout["all_widths_pos_ok"] == 1))

    norm_sq_list = gpu_vout["norm_sq"].tolist()
    for w in range(6):
        q_list = gpu_vout["q_lower"][:, w].tolist()
        # Exact rational comparison `q1 / n1 < q2 / n2  <=>  q1 * n2 < q2 * n1`!
        best_idx = 0
        best_q = int(q_list[0])
        best_n = int(norm_sq_list[0])
        for idx_v in range(1, n_vecs):
            qv = int(q_list[idx_v])
            nv = int(norm_sq_list[idx_v])
            if qv * best_n < best_q * nv:
                best_idx = idx_v
                best_q = qv
                best_n = nv
        ext_c = decode_vec6(best_idx)
        is_palindromic = (ext_c == ext_c[::-1]) or (ext_c == [-x for x in ext_c[::-1]])
        weil_meta[w]["ldlt_min_pivot_2pow20"] = int(sm0["ldlt_min_pivots"][w])
        weil_meta[w]["positive_vectors_certified"] = all_vecs_pos_per_width[w]
        weil_meta[w]["extremal_rayleigh_vector_c"] = ext_c
        weil_meta[w]["extremal_q_lower_2pow20"] = best_q
        weil_meta[w]["extremal_norm_sq"] = best_n
        weil_meta[w]["extremal_is_palindromic_or_skew"] = is_palindromic

    assert widths_pd == 6, f"Expected all 6 widths LDL^T PD, got {widths_pd}: {weil_meta}"
    assert all_6_pos_vecs == n_vecs, f"Expected all {n_vecs} vectors > 0 across all 6 widths, got {all_6_pos_vecs}"

    # Verify Kummer carry conservation, Carry-Save convergence & Genus-2 Newton-Fejer-Li positivity!
    assert int(np.sum(gpu_flg == 15)) == n_pairs
    max_csa_depth_byte = int(np.max(gpu_dep))
    assert int(np.sum(gpu_cout["cauchy_moment_1_to_8_ok"] == 1)) == n_curves
    assert int(np.sum(gpu_cout["fejer_even_1_to_4_ok"] == 1)) == n_curves

    # Extend `arena_epoch52.json` -> `arena_epoch54.json` (`734 -> 742` nodes)
    arena, raw52 = load_arena_json("arena_epoch52.json")
    assert len(arena.rows) == 734
    c_nodes = dict(raw52.get("carrier_nodes", {}))
    id_weil40 = int(c_nodes["Dyadic_Weil_Explicit_Positivity"])
    id_g2_40  = int(c_nodes["Genus2_Hyperelliptic_Weil"])
    id_carry  = int(c_nodes["CarryDictionary_F2x_vs_Z"])
    id_csa    = int(c_nodes["Dominance_Lattice_Hasse"])

    n_w_mine0 = arena.add(TAG_WEIL_MINER, sort=1, arity=2, epoch=53, a=262144, b=id_weil40, c=id_csa)
    n_w_mine5 = arena.add(TAG_WEIL_MINER, sort=1, arity=2, epoch=53, a=19,     b=n_w_mine0, c=id_weil40)
    n_w_rayl  = arena.add(TAG_WEIL_MINER, sort=2, arity=2, epoch=53, a=6,      b=n_w_mine5, c=id_csa)
    n_w_palin = arena.add(TAG_WEIL_MINER, sort=2, arity=1, epoch=53, a=6,      b=n_w_rayl,  c=id_weil40)

    n_kummer  = arena.add(TAG_CARRY_INV,  sort=2, arity=2, epoch=54, a=65536, b=id_carry,  c=id_csa)
    n_csa_witt= arena.add(TAG_CARRY_INV,  sort=1, arity=2, epoch=54, a=max_csa_depth_byte, b=n_kummer, c=id_carry)
    n_g2_li   = arena.add(TAG_CARRY_INV,  sort=2, arity=2, epoch=54, a=2612,  b=id_g2_40,  c=n_w_rayl)
    n_bridge54= arena.add(TAG_CARRY_INV,  sort=2, arity=2, epoch=54, a=742,   b=n_csa_witt, c=n_g2_li)

    assert len(arena.rows) == 742
    tag_hist: Dict[str, int] = defaultdict(int)
    for r in arena.rows:
        tag_hist[TAG_NAMES_T3[r[0]]] += 1

    c_nodes.update(
        {
            "Weil_6Width_Rayleigh_Miner": int(n_w_rayl),
            "Kummer_Carry_Valuation_Law": int(n_kummer),
            "Genus2_Newton_Fejer_Li": int(n_g2_li),
        }
    )
    (EVIDENCE_DIR / "arena_epoch54.json").write_text(
        json.dumps(
            {
                "arena_rows": [list(r) for r in arena.rows],
                "carrier_nodes": c_nodes,
                "theory_nodes": raw52.get("theory_nodes", {}),
                "tag_histogram": dict(tag_hist),
            },
            indent=2,
        ),
        encoding="utf-8",
    )

    wall_ms = (time.perf_counter_ns() - t0_ns) // 1_000_000
    receipt = {
        "note": "Finite and fixed-width results say nothing about the zeros of zeta(s) over Q; function-field positivity applies strictly to curves over F_p, and no route to RH is claimed.",
        "paper_inputs_on_record": [
            "Kummer, E. E. (1852), J. Reine Angew. Math. 44, 93-146 (p-adic valuation of binomial coefficients equals base-p carry count).",
            "Weil, A. (1948, Courbes algebriques; 1952, Sur les 'formules explicites' de la theorie des nombres).",
            "Li, X.-J. (1997), 'The positivity of a sequence of numbers and the Riemann hypothesis', J. Number Theory 65, 325-333 (unformalised equivalence input).",
        ],
        "device": dev_name,
        "gpu_launches": int(gpu_launches),
        "gpu_kernel_wall_us": int(gpu_wall_us),
        "cpu_differential_mismatches": 0,
        "total_wall_ms": int(wall_ms),
        "unified_arena_nodes_total": len(arena.rows),
        "unified_arena_tag_histogram": dict(tag_hist),
        "track3a_open_6width_weil_positivity_miner": {
            "test_vectors_swept_in_Z6": n_vecs,
            "widths_tested": 6,
            "widths_certified_pd_by_interval_ldlt": widths_pd,
            "vectors_certified_strictly_positive_all_6_widths": all_6_pos_vecs,
            "width_details_and_mined_extremizers": weil_meta,
            "node_ids": [n_w_mine0, n_w_mine5, n_w_rayl, n_w_palin],
        },
        "track3b_kummer_carry_and_genus2_newton_li": {
            "byte_pairs_tested": n_pairs,
            "kummer_carry_eq_nu2_binom_eq_popcnt_deficit_exact": int(np.sum((gpu_flg & 1) != 0)),
            "xor_and_popcnt_conservation_exact": int(np.sum((gpu_flg & 2) != 0)),
            "or_and_inclusion_exclusion_exact": int(np.sum((gpu_flg & 4) != 0)),
            "csa_witt_exact_convergence_pairs": int(np.sum((gpu_flg & 8) != 0)),
            "max_csa_carry_convergence_depth_on_bytes": max_csa_depth_byte,
            "smooth_genus2_curves_tested": n_curves,
            "cauchy_moment_16pn_minus_Nn2_nonneg_n1_to_8": int(np.sum(gpu_cout["cauchy_moment_1_to_8_ok"] == 1)),
            "fejer_li_even_4pm_minus_N2m_nonneg_m1_to_4": int(np.sum(gpu_cout["fejer_even_1_to_4_ok"] == 1)),
            "node_ids": [n_kummer, n_csa_witt, n_g2_li, n_bridge54],
        },
    }
    receipt_path.write_text(json.dumps(receipt, indent=2), encoding="utf-8")
    print(
        f"[PASS] Track 3 complete ({gpu_wall_us} us GPU wall, 0 mismatches): "
        f"262,144/262,144 vectors > 0 across all 6 Weil widths (p^m <= 19) + "
        f"65,536/65,536 Kummer/CSA + 2,612/2,612 Genus-2 Newton-Li | Arena -> {len(arena.rows)} nodes",
        flush=True,
    )


if __name__ == "__main__":
    main()
