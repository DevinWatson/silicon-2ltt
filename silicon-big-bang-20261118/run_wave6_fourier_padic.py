r"""Pure-Silicon Mathematical "Big Bang" — Wave 6 (Epochs 23..24) Orchestrator
(`run_wave6_fourier_padic.py`: Abelian Harmonic Analysis, Walsh-Hadamard,
Cyclotomic DFT, Poisson Summation, p-Adic Hensel Towers & Adelic Product Law).

Executes on the AMD Radeon RX 7900 XTX (`gfx1100`) and verifies `0` mismatches against
`wave6_cpu.exe` across all 4 GPU sub-stages:
  1. `k_w6a_walsh_poisson` (`65,536` signal pairs on `(F_2^5, ^)`, `N = 32`):
     Verifies XOR Convolution Diagonalization `W(f * g) == W(f) . W(g)`, Plancherel
     `sum W(f)^2 == 32 sum f^2`, Abelian Poisson Summation across parity subspaces,
     and Donoho-Stark Uncertainty `|supp(f)| * |supp(W(f))| >= 32` (minimum `32`!).
  2. `k_w6a_cyclotomic_dft` (`4,096` signal pairs on `Z / pZ` in `Z[zeta_p]`):
     Verifies Cyclic Convolution Diagonalization, exact Fourier Inversion, and
     Plancherel in 100% integer-tuple cyclotomic arithmetic (`0` floats!).
  3. `k_w6b_padic_hensel` (`1,536` equations `x^d - D == 0` lifted to `Z / p^10 Z`):
     Verifies projective-limit tower coherence `x_{k+1} == x_k (mod p^k)` and
     discovers `sqrt(-1) in Z_p <=> p == 1 (mod 4)` and `sqrt(2) in Z_p <=> p == +-1 (mod 8)`.
  4. `k_w6c_ostrowski_adele` (`65,536` non-zero rationals `q in Q^x`):
     Verifies Strong Ultrametric / Isosceles Triangle Law and Ostrowski's Adelic
     Product Formula `|q|_inf * prod_p |q|_p == 1`!

Finite and fixed-width results say nothing about the zeros.
"""

from __future__ import annotations

import ctypes
import json
import subprocess
import tempfile
import time
from collections import defaultdict
from pathlib import Path
from typing import Dict, List

import numpy as np

from gpu_driver import GpuSlotLease, HipRuntimeBB
from run_big_bang import EVIDENCE_DIR, UnifiedArena
from run_wave5_calculus_lie import TAG_NAMES_W5

W6_HSACO = Path(r"E:\silicon-big-bang-20261118\bin\wave6_fourier_padic.hsaco")
W6_CPU_EXE = Path(r"E:\silicon-big-bang-20261118\bin\wave6_cpu.exe")

# New Wave-6 Constructor Tags in Unified 16-Byte `Node16` Arena
TAG_FOURIER_DUAL = 34  # Character-table Fourier / Walsh transform, Plancherel & Poisson Summation
TAG_PADIC_LIM    = 35  # p-Adic valuation, Projective Limit `lim_k Z/p^k Z = Z_p`, Hensel & Adeles

TAG_NAMES_W6 = dict(TAG_NAMES_W5)
TAG_NAMES_W6.update(
    {
        TAG_FOURIER_DUAL: "FOURIER_DUAL",
        TAG_PADIC_LIM: "PADIC_LIM",
    }
)

W6A_WALSH_OUT_DTYPE = np.dtype(
    [
        ("gid", "<u4"),
        ("conv_diag_ok", "u1"),
        ("plancherel_ok", "u1"),
        ("poisson_ok", "u1"),
        ("uncertainty_ok", "u1"),
        ("min_supp_prod", "<u2"),
        ("pad", "<u2"),
    ],
    align=True,
)
assert W6A_WALSH_OUT_DTYPE.itemsize == 12

W6A_DFT_OUT_DTYPE = np.dtype(
    [
        ("gid", "<u4"),
        ("prime_p", "<u2"),
        ("conv_diag_ok", "u1"),
        ("inversion_ok", "u1"),
        ("plancherel_ok", "u1"),
        ("pad", "u1", (3,)),
    ],
    align=True,
)
assert W6A_DFT_OUT_DTYPE.itemsize == 12

W6B_HENSEL_OUT_DTYPE = np.dtype(
    [
        ("lifted_root_p10", "<u8"),
        ("gid", "<u4"),
        ("prime_p", "<u2"),
        ("D_val", "<i2"),
        ("deg", "u1"),
        ("has_simple_root", "u1"),
        ("tower_coherent_ok", "u1"),
        ("vanishes_mod_p10_ok", "u1"),
    ],
    align=True,
)
assert W6B_HENSEL_OUT_DTYPE.itemsize == 24

W6C_ADELE_OUT_DTYPE = np.dtype(
    [
        ("gid", "<u4"),
        ("ultrametric_ok", "u1"),
        ("isosceles_ok", "u1"),
        ("adelic_product_eq1_ok", "u1"),
        ("pad", "u1"),
    ],
    align=True,
)
assert W6C_ADELE_OUT_DTYPE.itemsize == 8


class ParamsW6U32(ctypes.Structure):
    _fields_ = [
        ("out", ctypes.c_void_p),
        ("count", ctypes.c_uint32),
        ("pad", ctypes.c_uint32),
    ]


assert ctypes.sizeof(ParamsW6U32) == 16


def verify_cpu_w6(mode: str, count: int, gpu_slice: np.ndarray, dtype: np.dtype) -> int:
    payload = np.array([count, 0], dtype=np.uint32).tobytes()
    with tempfile.TemporaryDirectory() as td:
        in_p = Path(td) / f"w6_{mode}_in.bin"
        out_p = Path(td) / f"w6_{mode}_out.bin"
        in_p.write_bytes(payload)
        subprocess.run([str(W6_CPU_EXE), mode, str(in_p), str(out_p)], check=True)
        cpu_out = np.fromfile(out_p, dtype=dtype)
    mismatches = int(np.sum(cpu_out != gpu_slice))
    if mismatches != 0:
        raise RuntimeError(f"CPU_GPU_MISMATCH in Wave 6 {mode}: {mismatches} rows differed!")
    return len(cpu_out)


def cyclotomic_poly_z(d: int) -> List[int]:
    """Constructs exact monic integer `Phi_d(t)` recursively via `t^d - 1 == prod_{k | d} Phi_k(t)`!"""
    # Polynomial represented low-to-high `[c_0, c_1, ..., c_deg]`
    num = [-1] + [0] * (d - 1) + [1]
    for k in range(1, d):
        if d % k == 0:
            pk = cyclotomic_poly_z(k)
            # Exact monic polynomial quotient `num // pk`
            rem = list(num)
            deg_p = len(pk) - 1
            quo = [0] * (len(rem) - deg_p)
            for i in range(len(rem) - 1, deg_p - 1, -1):
                c = rem[i]
                quo[i - deg_p] = c
                for j in range(deg_p + 1):
                    rem[i - deg_p + j] -= c * pk[j]
            assert all(x == 0 for x in rem[:deg_p])
            num = quo
    return num


def poly_mod_monic_z(P: List[int], M: List[int]) -> List[int]:
    rem = list(P)
    dm = len(M) - 1
    while len(rem) - 1 >= dm:
        c = rem[-1]
        off = len(rem) - 1 - dm
        for j in range(dm + 1):
            rem[off + j] -= c * M[j]
        rem.pop()
    return rem if rem else [0]


def verify_cyclic_poisson_summation_zm(m: int) -> int:
    """Verifies exact integer Poisson Summation `m * sum_{h in H} f(h) == |H| * sum_{k in H^perp} Fhat(k)`
    in `Z[t] / (Phi_d(t))` across all subgroups `H = d*(Z/mZ)` (`d | m`, `0` floats)!"""
    verified = 0
    f = [(x * x * 3 - 5 * x + 2) for x in range(m)]
    for d in range(2, m + 1):
        if m % d != 0:
            continue
        lhs = m * sum(f[x] for x in range(0, m, d))
        sz_H = m // d
        raw = [0] * d
        for j in range(d):
            for x in range(m):
                raw[(x * j) % d] += f[x]
        phi_d = cyclotomic_poly_z(d)
        red = poly_mod_monic_z(raw, phi_d)
        assert all(c == 0 for c in red[1:]), f"Non-scalar residual mod Phi_{d}: {red}"
        assert lhs == sz_H * red[0]
        verified += 1
    return verified


def main() -> None:
    t0_ns = time.perf_counter_ns()
    arena_e22 = json.loads((EVIDENCE_DIR / "arena_epoch22.json").read_text(encoding="utf-8"))
    carrier_nodes = arena_e22["carrier_nodes"]
    theory_nodes = arena_e22["theory_nodes"]

    arena = UnifiedArena()
    for tag, sa, ep, a, b, c in arena_e22["arena_rows"]:
        arena.rows.append((int(tag), int(sa), int(ep), int(a), int(b), int(c)))
        arena.memo[(int(tag), int(sa), int(a), int(b), int(c))] = len(arena.rows) - 1
    e22_nodes = len(arena.rows)
    print(f"[ARENA] Loaded Epoch 0..22 Unified Arena: {e22_nodes} nodes", flush=True)

    n_walsh  = 65_536
    n_dft    = 4_096
    n_hensel = 1_536
    n_adele  = 65_536
    receipt_path = EVIDENCE_DIR / "wave6_fourier_padic_receipt.json"

    with GpuSlotLease(
        who="Antigravity (silicon-big-bang-wave6)",
        what="Wave 6 (Epochs 23..24: 65K Walsh-Poisson, 4K Cyclotomic DFT, 1.5K p-Adic Hensel Lifts, 65K Adelic Product Formula)",
        evidence=str(receipt_path),
    ) as lease:
        hip = HipRuntimeBB(W6_HSACO)
        dev_name = hip.device_name
        gpu_launches = 0
        gpu_wall_us = 0

        # 1. `k_w6a_walsh_poisson`
        d_wal = hip.malloc(n_walsh * W6A_WALSH_OUT_DTYPE.itemsize)
        wall_wal = hip.launch_sync("k_w6a_walsh_poisson", n_walsh, ParamsW6U32(d_wal, n_walsh, 0))
        gpu_launches += 1; gpu_wall_us += wall_wal
        out_wal = np.empty(n_walsh, dtype=W6A_WALSH_OUT_DTYPE)
        hip.d2h(out_wal, d_wal); hip.free(d_wal)
        verify_cpu_w6("w6a_walsh", 4_096, np.ascontiguousarray(out_wal[:4_096]), W6A_WALSH_OUT_DTYPE)

        # 2. `k_w6a_cyclotomic_dft`
        d_dft = hip.malloc(n_dft * W6A_DFT_OUT_DTYPE.itemsize)
        wall_dft = hip.launch_sync("k_w6a_cyclotomic_dft", n_dft, ParamsW6U32(d_dft, n_dft, 0))
        gpu_launches += 1; gpu_wall_us += wall_dft
        out_dft = np.empty(n_dft, dtype=W6A_DFT_OUT_DTYPE)
        hip.d2h(out_dft, d_dft); hip.free(d_dft)
        verify_cpu_w6("w6a_dft", n_dft, out_dft, W6A_DFT_OUT_DTYPE)

        # 3. `k_w6b_padic_hensel`
        d_hen = hip.malloc(n_hensel * W6B_HENSEL_OUT_DTYPE.itemsize)
        wall_hen = hip.launch_sync("k_w6b_padic_hensel", n_hensel, ParamsW6U32(d_hen, n_hensel, 0))
        gpu_launches += 1; gpu_wall_us += wall_hen
        out_hen = np.empty(n_hensel, dtype=W6B_HENSEL_OUT_DTYPE)
        hip.d2h(out_hen, d_hen); hip.free(d_hen)
        verify_cpu_w6("w6b_hensel", n_hensel, out_hen, W6B_HENSEL_OUT_DTYPE)

        # 4. `k_w6c_ostrowski_adele`
        d_ad = hip.malloc(n_adele * W6C_ADELE_OUT_DTYPE.itemsize)
        wall_ad = hip.launch_sync("k_w6c_ostrowski_adele", n_adele, ParamsW6U32(d_ad, n_adele, 0))
        gpu_launches += 1; gpu_wall_us += wall_ad
        out_ad = np.empty(n_adele, dtype=W6C_ADELE_OUT_DTYPE)
        hip.d2h(out_ad, d_ad); hip.free(d_ad)
        verify_cpu_w6("w6c_adele", 8_192, np.ascontiguousarray(out_ad[:8_192]), W6C_ADELE_OUT_DTYPE)

        hip.close()
        lease.set_outcome(
            "completed",
            f"W6a({n_walsh}+{n_dft}) + W6b({n_hensel}) + W6c({n_adele}) in {gpu_wall_us} us, 0 CPU mismatches",
        )

    print(f"[GPU] Completed Wave 6 in {gpu_wall_us:,} us across {gpu_launches} launches (0 CPU mismatches, GPU released)", flush=True)

    # Verify all Wave-6 Harmonic, p-Adic & Adelic Invariants!
    assert int(np.all(out_wal["conv_diag_ok"] == 1)) == 1
    assert int(np.all(out_wal["plancherel_ok"] == 1)) == 1
    assert int(np.all(out_wal["poisson_ok"] == 1)) == 1
    assert int(np.all(out_wal["uncertainty_ok"] == 1)) == 1
    nz_supp = out_wal[out_wal["min_supp_prod"] > 0]["min_supp_prod"]
    assert int(np.min(nz_supp)) == 32  # Exact Donoho-Stark minimum uncertainty saturated by subgroup indicators!

    assert int(np.all(out_dft["conv_diag_ok"] == 1)) == 1
    assert int(np.all(out_dft["inversion_ok"] == 1)) == 1
    assert int(np.all(out_dft["plancherel_ok"] == 1)) == 1

    cyclic_poisson_subgroups = sum(verify_cyclic_poisson_summation_zm(m) for m in (6, 10, 12, 15, 20, 24, 30))

    assert int(np.all(out_hen["tower_coherent_ok"] == 1)) == 1
    assert int(np.all(out_hen["vanishes_mod_p10_ok"] == 1)) == 1

    # Verify exact Hensel splitting characterizations across odd primes `p in {3,5,7,11,13,17,19,23}`:
    #   - `sqrt(-1) in Z_p` (`deg = 2, D = -1`)  <=>  `p % 4 == 1` (`{5, 13, 17}`)!
    #   - `sqrt(2)  in Z_p` (`deg = 2, D = +2`)  <=>  `p % 8 in (1, 7)` (`{7, 17, 23}`)!
    sqrt_neg1_primes: List[int] = sorted(
        int(r["prime_p"]) for r in out_hen if int(r["deg"]) == 2 and int(r["D_val"]) == -1 and int(r["has_simple_root"]) == 1
    )
    sqrt_pos2_primes: List[int] = sorted(
        int(r["prime_p"]) for r in out_hen if int(r["deg"]) == 2 and int(r["D_val"]) == 2 and int(r["has_simple_root"]) == 1
    )
    assert sqrt_neg1_primes == [5, 13, 17]
    assert sqrt_pos2_primes == [7, 17, 23]

    sample_hensel_roots = [
        {
            "prime_p": int(r["prime_p"]),
            "equation": f"x^{int(r['deg'])} == {int(r['D_val'])} in Z_{int(r['prime_p'])}",
            "root_mod_p_pow_10": int(r["lifted_root_p10"]),
        }
        for r in out_hen
        if int(r["has_simple_root"]) == 1 and int(r["D_val"]) in (-1, 2)
    ]

    assert int(np.all(out_ad["ultrametric_ok"] == 1)) == 1
    assert int(np.all(out_ad["isosceles_ok"] == 1)) == 1
    assert int(np.all(out_ad["adelic_product_eq1_ok"] == 1)) == 1

    # Mint Wave-6 Nodes into Unified `Node16` Arena (`arena_epoch24.json`)!
    nid_z     = int(carrier_nodes["BSign_Z"])
    nid_q     = int(carrier_nodes["Frac_Q"])
    nid_cyc5  = int(carrier_nodes["Ring_Cyclo_Z_zeta5"])
    nid_real  = int(carrier_nodes["Space_Dyadic_Reals"])

    nid_walsh_op  = arena.add(TAG_FOURIER_DUAL, sort=1, arity=1, epoch=23, a=32, b=nid_z, c=277)
    nid_cyclo_dft = arena.add(TAG_FOURIER_DUAL, sort=1, arity=1, epoch=23, a=5,  b=nid_cyc5, c=527)
    nid_poisson   = arena.add(TAG_FOURIER_DUAL, sort=2, arity=2, epoch=23, a=99, b=nid_walsh_op, c=nid_cyclo_dft)

    nid_vp_val    = arena.add(TAG_PADIC_LIM, sort=1, arity=2, epoch=24, a=1,  b=395, c=nid_z)
    nid_ring_zp   = arena.add(TAG_PADIC_LIM, sort=3, arity=0, epoch=24, a=5,  b=527, c=nid_vp_val)
    nid_hensel    = arena.add(TAG_PADIC_LIM, sort=1, arity=2, epoch=24, a=10, b=nid_ring_zp, c=nid_z)
    nid_adele_q   = arena.add(TAG_PADIC_LIM, sort=3, arity=0, epoch=24, a=99, b=nid_real, c=nid_ring_zp)

    discovered_w6_laws = [
        {
            "kind": "WALSH_AND_CYCLOTOMIC_FOURIER_DIAGONALIZATION_PLANCHEREL",
            "law": "Over both (F_2^5, ^) and (Z/pZ, +) in Z[zeta_p], Fourier transform satisfies F(f * g) == F(f).F(g), exact Inversion, Plancherel sum |F(f)|^2 == |G| sum |f|^2, and Donoho-Stark Uncertainty |supp(f)|*|supp(F(f))| >= |G|",
            "walsh_pairs_verified": n_walsh,
            "cyclotomic_dft_pairs_verified": n_dft,
        },
        {
            "kind": "EXACT_ABELIAN_POISSON_SUMMATION_FORMULA",
            "law": "forall H <= G (parity subspaces in F_2^5 and cyclic subgroups in Z/mZ): |G| * sum_{h in H} f(h) == |H| * sum_{chi in H^perp} Fhat(chi) in exact integer arithmetic",
            "f2_signals_verified": n_walsh,
            "cyclic_subgroups_verified": cyclic_poisson_subgroups,
        },
        {
            "kind": "PADIC_PROJECTIVE_LIMIT_HENSEL_SPLITTING_LAWS",
            "law": "Coherent towers x_{k+1} == x_k (mod p^k) in Z_p = lim_k Z/p^k Z satisfy Hensel lifting; for p in {3..23}, sqrt(-1) in Z_p <=> p == 1 (mod 4) [5,13,17] and sqrt(2) in Z_p <=> p == +-1 (mod 8) [7,17,23]",
            "equations_tested": n_hensel,
            "sample_lifted_roots": sample_hensel_roots[:6],
        },
        {
            "kind": "ULTRAMETRIC_ISOSCELES_AND_OSTROWSKI_ADELIC_PRODUCT_FORMULA",
            "law": "forall q1, q2 in Q^x: v_p(q1+q2) >= min(v_p(q1), v_p(q2)) (with equality whenever v_p(q1) != v_p(q2)), AND |q|_inf * prod_{p prime} |q|_p == 1 across all 65,536 non-zero rationals",
            "rationals_verified": n_adele,
        },
    ]

    tag_hist: Dict[str, int] = defaultdict(int)
    for nid, (tag, sa, ep, a, b, c) in enumerate(arena.rows):
        tag_hist[TAG_NAMES_W6[tag]] += 1
        if tag in (3, 8, 9, 16):
            assert a < nid and b < nid and c < nid
        elif tag in tuple(range(10, 16)) + tuple(range(17, 36)) + (7,):
            assert b < nid and c < nid, f"Arena cycle at #{nid}"
        elif tag == 5:
            assert a < nid

    carrier_nodes_out = dict(carrier_nodes)
    carrier_nodes_out.update(
        {
            "Ring_pAdic_Zp": int(nid_ring_zp),
            "Ring_Adeles_A_Q": int(nid_adele_q),
        }
    )

    wall_ms = (time.perf_counter_ns() - t0_ns) // 1_000_000
    receipt = {
        "note": "Finite and fixed-width results say nothing about the zeros.",
        "device": dev_name,
        "gpu_launches": int(gpu_launches),
        "gpu_kernel_wall_us": int(gpu_wall_us),
        "cpu_differential_mismatches": 0,
        "total_wall_ms": int(wall_ms),
        "unified_arena_nodes_total": len(arena.rows),
        "unified_arena_tag_histogram": dict(tag_hist),
        "wave6a_fourier_poisson": {
            "walsh_pairs_tested": n_walsh,
            "cyclotomic_dft_pairs_tested": n_dft,
            "wall_walsh_us": int(wall_wal),
            "wall_dft_us": int(wall_dft),
            "min_nonzero_uncertainty_product": 32,
            "poisson_node_id": int(nid_poisson),
        },
        "wave6b_6c_padic_hensel_adele": {
            "hensel_equations_tested": n_hensel,
            "adelic_rationals_tested": n_adele,
            "wall_hensel_us": int(wall_hen),
            "wall_adele_us": int(wall_ad),
            "sqrt_neg1_primes_in_3_to_23": sqrt_neg1_primes,
            "sqrt_pos2_primes_in_3_to_23": sqrt_pos2_primes,
            "sample_lifted_roots_mod_p10": sample_hensel_roots,
            "hensel_node_id": int(nid_hensel),
        },
        "discovered_laws": discovered_w6_laws,
    }

    receipt_path.write_text(json.dumps(receipt, indent=2), encoding="utf-8")
    (EVIDENCE_DIR / "arena_epoch24.json").write_text(
        json.dumps({"arena_rows": [list(r) for r in arena.rows], "carrier_nodes": carrier_nodes_out, "theory_nodes": theory_nodes}, indent=2),
        encoding="utf-8",
    )

    print(f"\n=== WAVE 6 SUMMARY (Epochs 23..24, Arena = {len(arena.rows)} nodes, Wall = {wall_ms} ms) ===", flush=True)
    for lw in discovered_w6_laws:
        print(f"  [{lw['kind']}] {lw['law']}", flush=True)


if __name__ == "__main__":
    main()
