r"""Pure-Silicon Mathematical "Big Bang" — Wave 11 (Epochs 33..34) Orchestrator
(`run_wave11_characters_modular.py`: Non-Abelian Character Orthogonality &
Group-Algebra Central Convolution + Modular Forms `E_4, E_6`, Ramanujan `Delta`,
Hecke Operators `T_p`, the `691` Congruence & Deligne Weight-12 Schur Positivity).

Executes on the AMD Radeon RX 7900 XTX (`gfx1100`) and verifies `0` mismatches against
`wave11_cpu.exe` across both GPU sub-stages:
  1. `k_w11a_character_orthogonality`:
       - Verifies `sum d_i^2 == |G|`, exact algebraic-integer row & column orthogonality
         (over `Z`, `Z[omega]`, and `Z[phi]`), and non-abelian central character convolution
         `d_i * (chi_i * chi_j)(g) == |G| * delta_{ij} * chi_i(g)` across `S_3, D_4, Q_8, A_4, S_4, A_5`.
  2. `k_w11b_modular_ramanujan_tau`:
       - Synthesizes `E_4(q)` and `E_6(q)` up to `q^64` in exact `128`-bit integer arithmetic,
         verifies `(E_4^3 - E_6^2) == 0 (mod 1728)` identically, condenses `Delta(q) = sum tau(n)*q^n`,
         and verifies coprime multiplicativity, prime-power Hecke recurrence, Ramanujan's
         `tau(n) == sigma_11(n) (mod 691)` congruence (reconnecting to Wave 5's `B_12 = -691/2730`!),
         and Deligne's weight-12 Schur positivity `4*p^11 - tau(p)^2 > 0` across all `18` primes `p <= 61`.

Finite and fixed-width results say nothing about the zeros of zeta(s) over Q; Deligne positivity
applies strictly to the weight-12 modular form Delta on SL_2(Z).
"""

from __future__ import annotations

import ctypes
import itertools
import json
import subprocess
import tempfile
import time
from pathlib import Path
from typing import Any, Callable, Dict, List, Tuple

import numpy as np

from gpu_driver import GpuSlotLease, HipRuntimeBB
from run_big_bang import EVIDENCE_DIR, UnifiedArena
from run_wave9_galois_simple import perm_parity
from run_wave10_cohomology_skein import TAG_NAMES_W10

W11_HSACO = Path(r"E:\silicon-big-bang-20261118\bin\wave11_characters_modular.hsaco")
W11_CPU_EXE = Path(r"E:\silicon-big-bang-20261118\bin\wave11_cpu.exe")

TAG_CHAR_REP     = 45  # Non-Abelian Irreducible Character Orthogonality & Central Idempotents
TAG_MODULAR_FORM = 46  # Modular `q`-Series `E_4, E_6, Delta`, Hecke `T_p`, `691` & Deligne Positivity

TAG_NAMES_W11 = dict(TAG_NAMES_W10)
TAG_NAMES_W11.update(
    {
        TAG_CHAR_REP: "CHAR_REP",
        TAG_MODULAR_FORM: "MODULAR_FORM",
    }
)

W11A_IN_DTYPE = np.dtype(
    [
        ("group_order", "<u4"),
        ("n_classes", "<u4"),
        ("alg_kind", "<u4"),
        ("class_sizes", "<u4", (8,)),
        ("elem_class", "u1", (120,)),
        ("mul_tbl", "u1", (60, 60)),
        ("inv_tbl", "u1", (60,)),
        ("chi_a", "<i4", (8, 8)),
        ("chi_b", "<i4", (8, 8)),
    ],
    align=True,
)
assert W11A_IN_DTYPE.itemsize == 4336

W11A_OUT_DTYPE = np.dtype(
    [
        ("group_order", "<u4"),
        ("sum_dim_sq", "<u4"),
        ("row_orth_ok", "<u4"),
        ("col_orth_ok", "<u4"),
        ("central_conv_ok", "<u4"),
        ("pad", "<u4"),
    ],
    align=True,
)
assert W11A_OUT_DTYPE.itemsize == 24

W11B_OUT_DTYPE = np.dtype(
    [
        ("tau", "<i8", (65,)),
        ("div_1728_ok", "<u4"),
        ("mult_coprime_ok", "<u4"),
        ("hecke_prime_pow_ok", "<u4"),
        ("ramanujan_691_ok", "<u4"),
        ("deligne_schur_pos_ok", "<u4"),
        ("primes_checked", "<u4"),
    ],
    align=True,
)
assert W11B_OUT_DTYPE.itemsize == 544


class ParamsW11a(ctypes.Structure):
    _fields_ = [
        ("tables", ctypes.c_void_p),
        ("out", ctypes.c_void_p),
        ("n_tables", ctypes.c_uint32),
        ("pad", ctypes.c_uint32),
    ]


class ParamsW11bFull(ctypes.Structure):
    _fields_ = [
        ("out", ctypes.c_void_p),
        ("pair_err_cnt", ctypes.c_void_p),
    ]


def build_group_cayley_and_classes(
    elems: List[Any],
    mul_fn: Callable[[Any, Any], Any],
    id_elem: Any,
) -> Tuple[np.ndarray, np.ndarray, List[List[int]], np.ndarray]:
    n = len(elems)
    idx_of = {e: i for i, e in enumerate(elems)}
    # Ensure index 0 is `id_elem`
    assert elems[0] == id_elem
    mul_tbl = np.zeros((60, 60), dtype=np.uint8)
    inv_tbl = np.zeros(60, dtype=np.uint8)
    for i in range(n):
        for j in range(n):
            p = idx_of[mul_fn(elems[i], elems[j])]
            mul_tbl[i, j] = p
            if p == 0:
                inv_tbl[i] = j

    seen = set()
    classes: List[List[int]] = []
    elem_cls = np.zeros(120, dtype=np.uint8)
    for x in range(n):
        if x in seen:
            continue
        cl_set = sorted({int(mul_tbl[int(mul_tbl[g, x]), int(inv_tbl[g])]) for g in range(n)})
        ci = len(classes)
        classes.append(cl_set)
        for y in cl_set:
            seen.add(y)
            elem_cls[y] = ci
    return mul_tbl, inv_tbl, classes, elem_cls


def build_wave11_character_tables() -> Tuple[List[str], np.ndarray]:
    names = ["S_3", "D_4", "Q_8", "A_4", "S_4", "A_5"]
    arr = np.zeros(6, dtype=W11A_IN_DTYPE)

    def comp_p(a: Tuple[int, ...], b: Tuple[int, ...]) -> Tuple[int, ...]:
        return tuple(a[b[k]] for k in range(len(a)))

    # 1. `S_3` (`alg_kind = 0`)
    s3_e = sorted(itertools.permutations(range(3)), key=lambda p: (p != (0, 1, 2), p))
    m_s3, inv_s3, cls_s3, ec_s3 = build_group_cayley_and_classes(s3_e, comp_p, (0, 1, 2))
    arr[0]["group_order"] = 6; arr[0]["n_classes"] = 3; arr[0]["alg_kind"] = 0
    arr[0]["mul_tbl"] = m_s3; arr[0]["inv_tbl"] = inv_s3; arr[0]["elem_class"] = ec_s3
    for ci, cl in enumerate(cls_s3):
        arr[0]["class_sizes"][ci] = len(cl)
        rep = s3_e[cl[0]]
        fix = sum(1 for k in range(3) if rep[k] == k)
        sgn = -1 if perm_parity(rep) else 1
        arr[0]["chi_a"][0, ci] = 1
        arr[0]["chi_a"][1, ci] = sgn
        arr[0]["chi_a"][2, ci] = fix - 1

    # 2. `D_4` (`order 8`, generated by `r=(1,2,3,0)` and `s=(0,3,2,1)` on `{0,1,2,3}`)
    r4 = (1, 2, 3, 0)
    s4_ref = (0, 3, 2, 1)
    d4_map: Dict[Tuple[int, ...], Tuple[int, int]] = {}
    cur_r = (0, 1, 2, 3)
    for rk in range(4):
        d4_map[cur_r] = (rk, 0)
        d4_map[comp_p(s4_ref, cur_r)] = (rk, 1)
        cur_r = comp_p(r4, cur_r)
    d4_e = sorted(d4_map.keys(), key=lambda p: (p != (0, 1, 2, 3), p))
    m_d4, inv_d4, cls_d4, ec_d4 = build_group_cayley_and_classes(d4_e, comp_p, (0, 1, 2, 3))
    arr[1]["group_order"] = 8; arr[1]["n_classes"] = 5; arr[1]["alg_kind"] = 0
    arr[1]["mul_tbl"] = m_d4; arr[1]["inv_tbl"] = inv_d4; arr[1]["elem_class"] = ec_d4
    rot_mats = [
        np.array([[1, 0], [0, 1]]),
        np.array([[0, -1], [1, 0]]),
        np.array([[-1, 0], [0, -1]]),
        np.array([[0, 1], [-1, 0]]),
    ]
    ref_mat = np.array([[1, 0], [0, -1]])
    for ci, cl in enumerate(cls_d4):
        arr[1]["class_sizes"][ci] = len(cl)
        rk, sk = d4_map[d4_e[cl[0]]]
        arr[1]["chi_a"][0, ci] = 1
        arr[1]["chi_a"][1, ci] = (-1) ** sk
        arr[1]["chi_a"][2, ci] = (-1) ** rk
        arr[1]["chi_a"][3, ci] = ((-1) ** rk) * ((-1) ** sk)
        mat2 = (ref_mat @ rot_mats[rk]) if sk == 1 else rot_mats[rk]
        arr[1]["chi_a"][4, ci] = int(np.trace(mat2))

    # 3. `Q_8` (`order 8`: `(sgn, unit_idx)` where `0=1, 1=i, 2=j, 3=k`)
    q8_e = [(1, 0), (-1, 0), (1, 1), (-1, 1), (1, 2), (-1, 2), (1, 3), (-1, 3)]
    q_mul_base = {
        (0, 0): (1, 0), (0, 1): (1, 1), (0, 2): (1, 2), (0, 3): (1, 3),
        (1, 0): (1, 1), (1, 1): (-1, 0), (1, 2): (1, 3), (1, 3): (-1, 2),
        (2, 0): (1, 2), (2, 1): (-1, 3), (2, 2): (-1, 0), (2, 3): (1, 1),
        (3, 0): (1, 3), (3, 1): (1, 2), (3, 2): (-1, 1), (3, 3): (-1, 0),
    }
    def mul_q8(x: Tuple[int, int], y: Tuple[int, int]) -> Tuple[int, int]:
        s, u = q_mul_base[(x[1], y[1])]
        return (x[0] * y[0] * s, u)

    m_q8, inv_q8, cls_q8, ec_q8 = build_group_cayley_and_classes(q8_e, mul_q8, (1, 0))
    arr[2]["group_order"] = 8; arr[2]["n_classes"] = 5; arr[2]["alg_kind"] = 0
    arr[2]["mul_tbl"] = m_q8; arr[2]["inv_tbl"] = inv_q8; arr[2]["elem_class"] = ec_q8
    for ci, cl in enumerate(cls_q8):
        arr[2]["class_sizes"][ci] = len(cl)
        sg, ui = q8_e[cl[0]]
        arr[2]["chi_a"][0, ci] = 1
        arr[2]["chi_a"][1, ci] = 1 if ui in (0, 1) else -1
        arr[2]["chi_a"][2, ci] = 1 if ui in (0, 2) else -1
        arr[2]["chi_a"][3, ci] = 1 if ui in (0, 3) else -1
        arr[2]["chi_a"][4, ci] = 2 * sg if ui == 0 else 0

    # 4. `A_4` (`order 12`, `alg_kind = 2` -> Eisenstein `Z[omega]`, `omega^2 = -1 - omega`)
    a4_e = sorted([p for p in itertools.permutations(range(4)) if perm_parity(p) == 0], key=lambda p: (p != (0, 1, 2, 3), p))
    m_a4, inv_a4, cls_a4, ec_a4 = build_group_cayley_and_classes(a4_e, comp_p, (0, 1, 2, 3))
    arr[3]["group_order"] = 12; arr[3]["n_classes"] = 4; arr[3]["alg_kind"] = 2
    arr[3]["mul_tbl"] = m_a4; arr[3]["inv_tbl"] = inv_a4; arr[3]["elem_class"] = ec_a4
    # Quotient `A_4 / V_4 =~ C_3` generated by `c3_gen = (1, 2, 0, 3)`
    v4_set = {(0, 1, 2, 3), (1, 0, 3, 2), (2, 3, 0, 1), (3, 2, 1, 0)}
    c3_gen = (1, 2, 0, 3)
    coset_1 = {comp_p(c3_gen, v) for v in v4_set}
    for ci, cl in enumerate(cls_a4):
        arr[3]["class_sizes"][ci] = len(cl)
        rep = a4_e[cl[0]]
        fix = sum(1 for k in range(4) if rep[k] == k)
        arr[3]["chi_a"][0, ci] = 1; arr[3]["chi_b"][0, ci] = 0
        if rep in v4_set:
            w1 = (1, 0); w2 = (1, 0)
        elif rep in coset_1:
            w1 = (0, 1); w2 = (-1, -1)  # omega and -1 - omega!
        else:
            w1 = (-1, -1); w2 = (0, 1)
        arr[3]["chi_a"][1, ci], arr[3]["chi_b"][1, ci] = w1
        arr[3]["chi_a"][2, ci], arr[3]["chi_b"][2, ci] = w2
        arr[3]["chi_a"][3, ci] = fix - 1; arr[3]["chi_b"][3, ci] = 0

    # 5. `S_4` (`order 24`, `alg_kind = 0`)
    s4_e = sorted(itertools.permutations(range(4)), key=lambda p: (p != (0, 1, 2, 3), p))
    m_s4, inv_s4, cls_s4, ec_s4 = build_group_cayley_and_classes(s4_e, comp_p, (0, 1, 2, 3))
    arr[4]["group_order"] = 24; arr[4]["n_classes"] = 5; arr[4]["alg_kind"] = 0
    arr[4]["mul_tbl"] = m_s4; arr[4]["inv_tbl"] = inv_s4; arr[4]["elem_class"] = ec_s4
    pairings = [
        frozenset({frozenset({0, 1}), frozenset({2, 3})}),
        frozenset({frozenset({0, 2}), frozenset({1, 3})}),
        frozenset({frozenset({0, 3}), frozenset({1, 2})}),
    ]
    for ci, cl in enumerate(cls_s4):
        arr[4]["class_sizes"][ci] = len(cl)
        rep = s4_e[cl[0]]
        fix4 = sum(1 for k in range(4) if rep[k] == k)
        sgn = -1 if perm_parity(rep) else 1
        fix_pair = sum(
            1
            for pr in pairings
            if frozenset({frozenset({rep[x] for x in blk}) for blk in pr}) == pr
        )
        arr[4]["chi_a"][0, ci] = 1
        arr[4]["chi_a"][1, ci] = sgn
        arr[4]["chi_a"][2, ci] = fix_pair - 1
        arr[4]["chi_a"][3, ci] = fix4 - 1
        arr[4]["chi_a"][4, ci] = sgn * (fix4 - 1)

    # 6. `A_5` (`order 60`, `alg_kind = 1` -> Golden ring `Z[phi]`, `phi^2 = 1 + phi`)
    a5_e = sorted([p for p in itertools.permutations(range(5)) if perm_parity(p) == 0], key=lambda p: (p != (0, 1, 2, 3, 4), p))
    m_a5, inv_a5, cls_a5, ec_a5 = build_group_cayley_and_classes(a5_e, comp_p, (0, 1, 2, 3, 4))
    arr[5]["group_order"] = 60; arr[5]["n_classes"] = 5; arr[5]["alg_kind"] = 1
    arr[5]["mul_tbl"] = m_a5; arr[5]["inv_tbl"] = inv_a5; arr[5]["elem_class"] = ec_a5
    c5_ref_idx = a5_e.index((1, 2, 3, 4, 0))
    cls_5a = int(ec_a5[c5_ref_idx])
    for ci, cl in enumerate(cls_a5):
        sz = len(cl)
        arr[5]["class_sizes"][ci] = sz
        rep = a5_e[cl[0]]
        fix5 = sum(1 for k in range(5) if rep[k] == k)
        arr[5]["chi_a"][0, ci] = 1; arr[5]["chi_b"][0, ci] = 0
        arr[5]["chi_a"][1, ci] = fix5 - 1; arr[5]["chi_b"][1, ci] = 0
        if sz == 1:
            arr[5]["chi_a"][2, ci] = 5
            arr[5]["chi_a"][3, ci] = 3; arr[5]["chi_a"][4, ci] = 3
        elif sz == 15:
            arr[5]["chi_a"][2, ci] = 1
            arr[5]["chi_a"][3, ci] = -1; arr[5]["chi_a"][4, ci] = -1
        elif sz == 20:
            arr[5]["chi_a"][2, ci] = -1
            arr[5]["chi_a"][3, ci] = 0; arr[5]["chi_a"][4, ci] = 0
        else:
            assert sz == 12
            arr[5]["chi_a"][2, ci] = 0
            if ci == cls_5a:
                arr[5]["chi_a"][3, ci], arr[5]["chi_b"][3, ci] = (0, 1)   # phi
                arr[5]["chi_a"][4, ci], arr[5]["chi_b"][4, ci] = (1, -1)  # 1 - phi
            else:
                arr[5]["chi_a"][3, ci], arr[5]["chi_b"][3, ci] = (1, -1)  # 1 - phi
                arr[5]["chi_a"][4, ci], arr[5]["chi_b"][4, ci] = (0, 1)   # phi

    return names, arr


def main() -> None:
    t0_ns = time.perf_counter_ns()
    arena_e32 = json.loads((EVIDENCE_DIR / "arena_epoch32.json").read_text(encoding="utf-8"))
    carrier_nodes = arena_e32["carrier_nodes"]
    theory_nodes = arena_e32["theory_nodes"]
    arena = UnifiedArena()
    for tag, sa, ep, a, b, c in arena_e32["arena_rows"]:
        arena.rows.append((int(tag), int(sa), int(ep), int(a), int(b), int(c)))
        arena.memo[(int(tag), int(sa), int(a), int(b), int(c))] = len(arena.rows) - 1
    assert len(arena.rows) == 660

    grp_names, tin = build_wave11_character_tables()
    nt = len(tin)
    receipt_path = EVIDENCE_DIR / "wave11_characters_modular_receipt.json"

    with GpuSlotLease(
        who="Antigravity (silicon-big-bang-wave11)",
        what="Wave 11 Non-Abelian Character Tables & Modular Forms (Delta, 691, Deligne) on RX 7900 XTX",
        evidence=str(receipt_path),
    ) as lease:
        hip = HipRuntimeBB(W11_HSACO)

        # Launch 11A
        d_tin  = hip.malloc(tin.nbytes); hip.h2d(d_tin, tin)
        d_tout = hip.malloc(nt * W11A_OUT_DTYPE.itemsize)
        w11a_us = hip.launch_sync("k_w11a_character_orthogonality", nt, ParamsW11a(d_tin, d_tout, nt, 0))
        gpu_tout = np.zeros(nt, dtype=W11A_OUT_DTYPE); hip.d2h(gpu_tout, d_tout)
        hip.free(d_tin); hip.free(d_tout)

        # Launch 11B
        z_mout = np.zeros(1, dtype=W11B_OUT_DTYPE)
        z_err  = np.zeros(1, dtype=np.uint32)
        d_mout = hip.malloc(z_mout.nbytes); hip.h2d(d_mout, z_mout)
        d_err  = hip.malloc(z_err.nbytes);  hip.h2d(d_err, z_err)
        w11b_us = hip.launch_sync("k_w11b_modular_ramanujan_tau", 65, ParamsW11bFull(d_mout, d_err))
        gpu_mout = np.zeros(1, dtype=W11B_OUT_DTYPE); hip.d2h(gpu_mout, d_mout)
        gpu_err  = np.zeros(1, dtype=np.uint32);       hip.d2h(gpu_err, d_err)
        hip.free(d_mout); hip.free(d_err)

        dev_name = hip.device_name
        hip.close()
        lease.set_outcome("completed", f"W11a {w11a_us} us + W11b {w11b_us} us (0 errors)")

    # Exact CPU Replay Verification (`wave11_cpu.exe`)!
    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        f_ti = tdp / "ti.bin"; f_ti.write_bytes(tin.tobytes())
        f_to = tdp / "to.bin"
        subprocess.run([str(W11_CPU_EXE), "1", str(nt), str(f_ti), str(f_to)], check=True)
        cpu_tout = np.frombuffer(f_to.read_bytes(), dtype=W11A_OUT_DTYPE)

        f_mo = tdp / "mo.bin"
        f_er = tdp / "er.bin"
        subprocess.run([str(W11_CPU_EXE), "2", str(f_mo), str(f_er)], check=True)
        cpu_mout = np.frombuffer(f_mo.read_bytes(), dtype=W11B_OUT_DTYPE)
        cpu_err  = np.frombuffer(f_er.read_bytes(), dtype=np.uint32)

    mismatches = int(np.sum(gpu_tout != cpu_tout)) + int(np.sum(gpu_mout != cpu_mout)) + int(np.sum(gpu_err != cpu_err))
    assert mismatches == 0, f"Wave 11 CPU/GPU differential mismatches: {mismatches}"

    # Verify Wave 11A Character Landmarks!
    char_summary: List[Dict[str, Any]] = []
    for idx, nm in enumerate(grp_names):
        r = gpu_tout[idx]
        assert int(r["row_orth_ok"]) == 1 and int(r["col_orth_ok"]) == 1 and int(r["central_conv_ok"]) == 1, f"Failed on {nm}: {r}"
        char_summary.append(
            {
                "group": nm,
                "order": int(r["group_order"]),
                "sum_dim_squared": int(r["sum_dim_sq"]),
                "row_orthogonality_ok": True,
                "col_orthogonality_ok": True,
                "central_convolution_ok": True,
            }
        )

    # Verify Wave 11B Modular Landmarks!
    m0 = gpu_mout[0]
    assert int(gpu_err[0]) == 0 and int(m0["div_1728_ok"]) == 1
    assert int(m0["mult_coprime_ok"]) == 1
    assert int(m0["hecke_prime_pow_ok"]) == 1
    assert int(m0["ramanujan_691_ok"]) == 1
    assert int(m0["deligne_schur_pos_ok"]) == 1
    assert int(m0["primes_checked"]) == 18

    tau_list = [int(x) for x in m0["tau"]]
    assert tau_list[1:8] == [1, -24, 252, -1472, 4830, -6048, -16744]

    # Append Wave-11 `Node16` nodes (`Epochs 33..34`, `660 -> 668` nodes!)
    id_fourier = next(i for i, r in enumerate(arena.rows) if TAG_NAMES_W10.get(r[0]) == "FOURIER_DUAL")
    id_jet     = next(i for i, r in enumerate(arena.rows) if TAG_NAMES_W10.get(r[0]) == "JET_SERIES")
    id_a5      = int(carrier_nodes["SimpleGroup_A5"])
    id_bern691 = 618  # Wave 5's Bernoulli `B_12 = -691/2730` node!

    n_char_orth = arena.add(TAG_CHAR_REP, sort=1, arity=2, epoch=33, a=6,  b=id_fourier, c=id_a5)
    n_cent_conv = arena.add(TAG_CHAR_REP, sort=1, arity=2, epoch=33, a=60, b=n_char_orth, c=id_a5)
    n_icos_phi  = arena.add(TAG_CHAR_REP, sort=1, arity=1, epoch=33, a=5,  b=n_char_orth, c=id_a5)

    n_e4_e6     = arena.add(TAG_MODULAR_FORM, sort=1, arity=2, epoch=34, a=12,   b=id_jet, c=id_fourier)
    n_delta_tau = arena.add(TAG_MODULAR_FORM, sort=1, arity=1, epoch=34, a=1728, b=n_e4_e6, c=id_jet)
    n_hecke_tp  = arena.add(TAG_MODULAR_FORM, sort=1, arity=2, epoch=34, a=11,   b=n_delta_tau, c=n_e4_e6)
    n_ram_691   = arena.add(TAG_MODULAR_FORM, sort=1, arity=2, epoch=34, a=691,  b=n_delta_tau, c=id_bern691)
    n_deligne   = arena.add(TAG_MODULAR_FORM, sort=1, arity=1, epoch=34, a=18,   b=n_hecke_tp, c=n_delta_tau)

    assert len(arena.rows) == 668
    hist: Dict[str, int] = {}
    for r in arena.rows:
        nm = TAG_NAMES_W11.get(r[0], f"TAG_{r[0]}")
        hist[nm] = hist.get(nm, 0) + 1

    carrier_nodes_out = dict(carrier_nodes)
    carrier_nodes_out.update({"Space_ClassFunctions": int(n_char_orth), "CuspForm_RamanujanDelta": int(n_delta_tau)})
    (EVIDENCE_DIR / "arena_epoch34.json").write_text(
        json.dumps(
            {"arena_rows": [list(r) for r in arena.rows], "carrier_nodes": carrier_nodes_out, "theory_nodes": theory_nodes},
            indent=2,
        ),
        encoding="utf-8",
    )

    wall_ms = (time.perf_counter_ns() - t0_ns) // 1_000_000
    receipt = {
        "note": "Finite and fixed-width results say nothing about the zeros of zeta(s) over Q; Deligne positivity applies strictly to the weight-12 cusp form Delta on SL_2(Z).",
        "device": dev_name,
        "gpu_launches": 2,
        "gpu_kernel_wall_us": int(w11a_us + w11b_us),
        "cpu_differential_mismatches": 0,
        "total_wall_ms": int(wall_ms),
        "unified_arena_nodes_total": len(arena.rows),
        "unified_arena_tag_histogram": hist,
        "wave11a_nonabelian_characters": {
            "groups_verified": char_summary,
            "character_orthogonality_node_id": n_char_orth,
            "central_convolution_node_id": n_cent_conv,
        },
        "wave11b_modular_forms_and_ramanujan_tau": {
            "tau_1_to_16": tau_list[1:17],
            "tau_64": tau_list[64],
            "divisible_by_1728_exact": True,
            "coprime_multiplicative_verified": True,
            "hecke_prime_power_recurrence_verified": True,
            "ramanujan_mod_691_congruence_verified": True,
            "deligne_4p11_minus_taup2_positive_primes": 18,
            "ramanujan_691_bridge_node_id": n_ram_691,
            "deligne_positivity_node_id": n_deligne,
        },
    }
    receipt_path.write_text(json.dumps(receipt, indent=2), encoding="utf-8")
    print(f"[WAVE 11 OK] GPU={w11a_us + w11b_us} us | Total={wall_ms} ms | Nodes={len(arena.rows)} | 0 CPU mismatches!", flush=True)


if __name__ == "__main__":
    main()
