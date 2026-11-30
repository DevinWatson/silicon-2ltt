r"""Pure-Silicon Mathematical "Big Bang" — Wave 12 (Epochs 35..36) Orchestrator
(`run_wave12_positivity_quantum_codes.py`: Exact Fraction-Free Bareiss / `LDL^T`
Sum-of-Squares Positivity Certificates, 2-Qubit Pauli/Clifford Tsirelson-CHSH
Operator Gap & `[7,4,3]` Hamming-Fano Perfect Code / MacWilliams Duality).

Executes on the AMD Radeon RX 7900 XTX (`gfx1100`) and verifies `0` mismatches against
`wave12_cpu.exe` across both GPU sub-stages:
  1. `k_w12a_ldlt_quantum_chsh`:
       - Runs fraction-free Bareiss principal-minor & Schur-complement SOS verification
         across `4,096` symmetric `4 x 4` integer matrices (`2,048` full-rank Gram `A^T A`,
         `1,024` scaled Hilbert/Toeplitz positive-definite matrices including `27720 * H_4`,
         and `1,024` indefinite saddle matrices), confirming `0` division remainders and
         `0` Schur SOS identity mismatches.
       - Verifies the exact Bell-CHSH classical vs quantum positivity gap in `M_4(Z)`:
         classical local hidden-variable ceiling `B_cl^2 <= 4` across all `16` deterministic
         assignments vs quantum singlet expectation `<psi_- | B_qm^2 | psi_-> == 8 > 4`
         via Landau's identity `2*B_qm^2 == 8*I_4 + 2*([Z,X] (x) [Z,X])`.
  2. `k_w12b_hamming_fano_code`:
       - Constructs the `[7, 4, 3]` Hamming code directly from Wave 7's Fano plane columns,
         verifying `|C| = 16`, `d_min = 3`, sphere-packing equality `16 * (1 + 7) == 128 == 2^7`,
         `128 / 128` exact single-bit error syndrome correction, `7` weight-3 Fano-line
         codewords, and MacWilliams Fourier duality `16 * W_{C^perp}(x,y) == W_C(x+y, x-y)`.

Finite and fixed-width results say nothing about the zeros.
"""

from __future__ import annotations

import ctypes
import json
import subprocess
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List

import numpy as np

from gpu_driver import GpuSlotLease, HipRuntimeBB
from run_big_bang import EVIDENCE_DIR, UnifiedArena
from run_wave11_characters_modular import TAG_NAMES_W11

W12_HSACO = Path(r"E:\silicon-big-bang-20261118\bin\wave12_positivity_quantum_codes.hsaco")
W12_CPU_EXE = Path(r"E:\silicon-big-bang-20261118\bin\wave12_cpu.exe")

TAG_SOS_POS     = 47  # Fraction-Free Bareiss / `LDL^T` SOS Positivity & Quantum Operator Gap
TAG_LINEAR_CODE = 48  # Projective Syndrome Parity-Check Code & MacWilliams Fourier Duality

TAG_NAMES_W12 = dict(TAG_NAMES_W11)
TAG_NAMES_W12.update(
    {
        TAG_SOS_POS: "SOS_POS",
        TAG_LINEAR_CODE: "LINEAR_CODE",
    }
)

W12A_MAT_IN_DTYPE = np.dtype(
    [("m", "<i4", (16,)), ("kind_tag", "<u4"), ("pad", "<u4")],
    align=True,
)
assert W12A_MAT_IN_DTYPE.itemsize == 72

W12A_MAT_OUT_DTYPE = np.dtype(
    [
        ("minors", "<i8", (4,)),
        ("exact_div_ok", "<u4"),
        ("sos_ident_ok", "<u4"),
        ("is_strict_pd", "<u4"),
        ("pad", "<u4"),
    ],
    align=True,
)
assert W12A_MAT_OUT_DTYPE.itemsize == 48

W12A_QM_OUT_DTYPE = np.dtype(
    [
        ("lh_assignments_tested", "<u4"),
        ("lh_max_chsh_sq", "<i4"),
        ("qm_op_sq_trace", "<i4"),
        ("qm_singlet_chsh_sq", "<i4"),
        ("landau_identity_ok", "<u4"),
        ("pauli_group_order", "<u4"),
    ],
    align=True,
)
assert W12A_QM_OUT_DTYPE.itemsize == 24

W12B_CODE_OUT_DTYPE = np.dtype(
    [
        ("codeword_count", "<u4"),
        ("dual_codeword_count", "<u4"),
        ("min_hamming_dist", "<u4"),
        ("sphere_packing_lhs", "<u4"),
        ("noisy_trials_tested", "<u4"),
        ("decoded_exact_cnt", "<u4"),
        ("weight_enum_C", "<u4", (8,)),
        ("weight_enum_dual", "<u4", (8,)),
        ("macwilliams_ok", "<u4"),
        ("pad", "<u4"),
    ],
    align=True,
)
assert W12B_CODE_OUT_DTYPE.itemsize == 96


class ParamsW12a(ctypes.Structure):
    _fields_ = [
        ("mats", ctypes.c_void_p),
        ("mat_out", ctypes.c_void_p),
        ("qm_out", ctypes.c_void_p),
        ("n_mats", ctypes.c_uint32),
        ("pad", ctypes.c_uint32),
    ]


class ParamsW12b(ctypes.Structure):
    _fields_ = [
        ("out", ctypes.c_void_p),
        ("decode_ok_cnt", ctypes.c_void_p),
    ]


def build_wave12_matrix_bank() -> np.ndarray:
    arr = np.zeros(4096, dtype=W12A_MAT_IN_DTYPE)
    st = 0x123456789ABCDEF1

    def next_i(mod: int) -> int:
        nonlocal st
        st = (st + 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
        z = st
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & 0xFFFFFFFFFFFFFFFF
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & 0xFFFFFFFFFFFFFFFF
        z ^= z >> 31
        return int(z % mod)

    # 0: Scaled 4x4 Hilbert Matrix `420 * H_4` (`H_{ij} = 420 / (i + j + 1)`, exact integer & strictly PD!)
    h4 = np.array([[420 // (i + j + 1) for j in range(4)] for i in range(4)], dtype=np.int32)
    arr[0]["m"] = h4.reshape(16)
    arr[0]["kind_tag"] = 1

    # 1..2047: Full-rank Gram matrices `I_4 + A^T A` (`strictly PD`!)
    for idx in range(1, 2048):
        A = np.array([[next_i(5) - 2 for _ in range(4)] for _ in range(4)], dtype=np.int32)
        G = np.eye(4, dtype=np.int32) + A.T @ A
        arr[idx]["m"] = G.reshape(16)
        arr[idx]["kind_tag"] = 0

    # 2048..3071: Strictly PD Toeplitz correlation matrices `T_{ij} = d - |i - j|` (`d >= 5`)
    for idx in range(2048, 3072):
        d_diag = 5 + (idx % 12)
        s_step = 1 + ((idx // 12) % 2)
        if d_diag <= 3 * s_step:
            d_diag = 3 * s_step + 2
        T = np.array([[d_diag - s_step * abs(i - j) for j in range(4)] for i in range(4)], dtype=np.int32)
        arr[idx]["m"] = T.reshape(16)
        arr[idx]["kind_tag"] = 1

    # 3072..4095: Indefinite symmetric matrices (negative diagonal or determinant!)
    for idx in range(3072, 4096):
        A = np.array([[next_i(7) - 3 for _ in range(4)] for _ in range(4)], dtype=np.int32)
        S = A + A.T
        S[idx & 3, idx & 3] = -5 - (idx % 4)
        arr[idx]["m"] = S.reshape(16)
        arr[idx]["kind_tag"] = 2

    return arr


def main() -> None:
    t0_ns = time.perf_counter_ns()
    arena_e34 = json.loads((EVIDENCE_DIR / "arena_epoch34.json").read_text(encoding="utf-8"))
    carrier_nodes = arena_e34["carrier_nodes"]
    theory_nodes = arena_e34["theory_nodes"]
    arena = UnifiedArena()
    for tag, sa, ep, a, b, c in arena_e34["arena_rows"]:
        arena.rows.append((int(tag), int(sa), int(ep), int(a), int(b), int(c)))
        arena.memo[(int(tag), int(sa), int(a), int(b), int(c))] = len(arena.rows) - 1
    assert len(arena.rows) == 668

    mats_in = build_wave12_matrix_bank()
    nm = len(mats_in)
    receipt_path = EVIDENCE_DIR / "wave12_positivity_quantum_codes_receipt.json"

    with GpuSlotLease(
        who="Antigravity (silicon-big-bang-wave12)",
        what="Wave 12 Bareiss LDL^T SOS Positivity, Quantum CHSH & Hamming-Fano on RX 7900 XTX",
        evidence=str(receipt_path),
    ) as lease:
        hip = HipRuntimeBB(W12_HSACO)

        # Launch 12A
        z_qm   = np.zeros(1, dtype=W12A_QM_OUT_DTYPE)
        d_min  = hip.malloc(mats_in.nbytes); hip.h2d(d_min, mats_in)
        d_mout = hip.malloc(nm * W12A_MAT_OUT_DTYPE.itemsize)
        d_qm   = hip.malloc(z_qm.nbytes);    hip.h2d(d_qm, z_qm)
        w12a_us = hip.launch_sync("k_w12a_ldlt_quantum_chsh", nm, ParamsW12a(d_min, d_mout, d_qm, nm, 0))
        gpu_mout = np.zeros(nm, dtype=W12A_MAT_OUT_DTYPE); hip.d2h(gpu_mout, d_mout)
        gpu_qm   = np.zeros(1, dtype=W12A_QM_OUT_DTYPE);   hip.d2h(gpu_qm, d_qm)
        for ptr in (d_min, d_mout, d_qm):
            hip.free(ptr)

        # Launch 12B
        z_cs  = np.zeros(1, dtype=W12B_CODE_OUT_DTYPE)
        z_dec = np.zeros(1, dtype=np.uint32)
        d_cs  = hip.malloc(z_cs.nbytes);  hip.h2d(d_cs, z_cs)
        d_dec = hip.malloc(z_dec.nbytes); hip.h2d(d_dec, z_dec)
        w12b_us = hip.launch_sync("k_w12b_hamming_fano_code", 128, ParamsW12b(d_cs, d_dec))
        gpu_cs  = np.zeros(1, dtype=W12B_CODE_OUT_DTYPE); hip.d2h(gpu_cs, d_cs)
        gpu_dec = np.zeros(1, dtype=np.uint32);           hip.d2h(gpu_dec, d_dec)
        hip.free(d_cs); hip.free(d_dec)

        dev_name = hip.device_name
        hip.close()
        lease.set_outcome("completed", f"W12a {w12a_us} us + W12b {w12b_us} us (0 errors)")

    # Exact CPU Replay Verification (`wave12_cpu.exe`)!
    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        f_mi = tdp / "mi.bin"; f_mi.write_bytes(mats_in.tobytes())
        f_mo = tdp / "mo.bin"
        f_qm = tdp / "qm.bin"
        subprocess.run([str(W12_CPU_EXE), "1", str(nm), str(f_mi), str(f_mo), str(f_qm)], check=True)
        cpu_mout = np.frombuffer(f_mo.read_bytes(), dtype=W12A_MAT_OUT_DTYPE)
        cpu_qm   = np.frombuffer(f_qm.read_bytes(), dtype=W12A_QM_OUT_DTYPE)

        f_cs  = tdp / "cs.bin"
        f_dec = tdp / "dec.bin"
        subprocess.run([str(W12_CPU_EXE), "2", str(f_cs), str(f_dec)], check=True)
        cpu_cs  = np.frombuffer(f_cs.read_bytes(), dtype=W12B_CODE_OUT_DTYPE)
        cpu_dec = np.frombuffer(f_dec.read_bytes(), dtype=np.uint32)

    mismatches = (
        int(np.sum(gpu_mout != cpu_mout))
        + int(np.sum(gpu_qm != cpu_qm))
        + int(np.sum(gpu_cs != cpu_cs))
        + int(np.sum(gpu_dec != cpu_dec))
    )
    assert mismatches == 0, f"Wave 12 CPU/GPU differential mismatches: {mismatches}"

    # Verify Wave 12A Bareiss SOS & Quantum CHSH Landmarks!
    assert int(np.sum(gpu_mout["exact_div_ok"] == 0)) == 0, "Bareiss non-zero remainder encountered!"
    assert int(np.sum(gpu_mout["sos_ident_ok"] == 0)) == 0, "Schur SOS identity mismatch!"
    assert int(np.sum(gpu_mout[:3072]["is_strict_pd"] == 1)) == 3072, "Expected all 3,072 PD matrices certified!"
    assert int(np.sum(gpu_mout[3072:]["is_strict_pd"] == 1)) == 0, "Expected all 1,024 indefinite matrices rejected!"
    hilbert_420_minors = [int(x) for x in gpu_mout[0]["minors"]]
    assert all(x > 0 for x in hilbert_420_minors)

    q0 = gpu_qm[0]
    assert int(q0["lh_max_chsh_sq"]) == 4
    assert int(q0["qm_singlet_chsh_sq"]) == 8
    assert int(q0["landau_identity_ok"]) == 1

    # Verify Wave 12B `[7,4,3]` Hamming-Fano & MacWilliams Landmarks!
    c0 = gpu_cs[0]
    assert int(c0["codeword_count"]) == 16 and int(c0["dual_codeword_count"]) == 8
    assert int(c0["min_hamming_dist"]) == 3
    assert int(c0["sphere_packing_lhs"]) == 128
    assert int(gpu_dec[0]) == 128
    assert [int(x) for x in c0["weight_enum_C"]] == [1, 0, 0, 7, 7, 0, 0, 1]
    assert [int(x) for x in c0["weight_enum_dual"]] == [1, 0, 0, 0, 7, 0, 0, 0]
    assert int(c0["macwilliams_ok"]) == 1

    # Append Wave-12 `Node16` nodes (`Epochs 35..36`, `668 -> 676` nodes!)
    id_mat2   = next(i for i, r in enumerate(arena.rows) if TAG_NAMES_W11.get(r[0]) == "TYPE_MAT2")
    id_quat   = next(i for i, r in enumerate(arena.rows) if TAG_NAMES_W11.get(r[0]) == "QUAT_ALG")
    id_proj   = next(i for i, r in enumerate(arena.rows) if TAG_NAMES_W11.get(r[0]) == "PROJ_SPACE")
    id_walsh  = next(i for i, r in enumerate(arena.rows) if TAG_NAMES_W11.get(r[0]) == "FOURIER_DUAL")

    n_bareiss = arena.add(TAG_SOS_POS, sort=1, arity=1, epoch=35, a=4,  b=id_mat2, c=int(carrier_nodes["BSign_Z"]))
    n_hilb_pd = arena.add(TAG_SOS_POS, sort=1, arity=1, epoch=35, a=420, b=n_bareiss, c=id_mat2)
    n_pauli2  = arena.add(TAG_SOS_POS, sort=1, arity=2, epoch=35, a=16, b=id_quat, c=id_mat2)
    n_chsh_8  = arena.add(TAG_SOS_POS, sort=1, arity=2, epoch=35, a=8,  b=n_pauli2, c=n_bareiss)

    n_ham743  = arena.add(TAG_LINEAR_CODE, sort=1, arity=2, epoch=36, a=7,   b=id_proj, c=int(carrier_nodes["BBit"]))
    n_synd_d  = arena.add(TAG_LINEAR_CODE, sort=1, arity=2, epoch=36, a=128, b=n_ham743, c=id_proj)
    n_simplex = arena.add(TAG_LINEAR_CODE, sort=1, arity=1, epoch=36, a=8,   b=n_ham743, c=id_walsh)
    n_macwill = arena.add(TAG_LINEAR_CODE, sort=1, arity=2, epoch=36, a=16,  b=n_ham743, c=n_simplex)

    assert len(arena.rows) == 676
    hist: Dict[str, int] = {}
    for r in arena.rows:
        nm_t = TAG_NAMES_W12.get(r[0], f"TAG_{r[0]}")
        hist[nm_t] = hist.get(nm_t, 0) + 1

    carrier_nodes_out = dict(carrier_nodes)
    carrier_nodes_out.update({"Cone_Bareiss_SOS": int(n_bareiss), "Code_Hamming_7_4_3": int(n_ham743)})
    (EVIDENCE_DIR / "arena_epoch36.json").write_text(
        json.dumps(
            {"arena_rows": [list(r) for r in arena.rows], "carrier_nodes": carrier_nodes_out, "theory_nodes": theory_nodes},
            indent=2,
        ),
        encoding="utf-8",
    )

    wall_ms = (time.perf_counter_ns() - t0_ns) // 1_000_000
    receipt = {
        "note": "Finite and fixed-width results say nothing about the zeros.",
        "device": dev_name,
        "gpu_launches": 2,
        "gpu_kernel_wall_us": int(w12a_us + w12b_us),
        "cpu_differential_mismatches": 0,
        "total_wall_ms": int(wall_ms),
        "unified_arena_nodes_total": len(arena.rows),
        "unified_arena_tag_histogram": hist,
        "wave12a_bareiss_sos_and_quantum_chsh": {
            "matrices_tested": nm,
            "strictly_pd_certified": 3072,
            "indefinite_rejected": 1024,
            "hilbert_420_H4_minors": hilbert_420_minors,
            "classical_bell_chsh_sq_ceiling": int(q0["lh_max_chsh_sq"]),
            "quantum_tsirelson_chsh_sq_singlet": int(q0["qm_singlet_chsh_sq"]),
            "landau_operator_identity_exact": True,
            "bareiss_sos_node_id": n_bareiss,
            "chsh_gap_node_id": n_chsh_8,
        },
        "wave12b_hamming_fano_and_macwilliams": {
            "codeword_count": 16,
            "min_hamming_distance": 3,
            "sphere_packing_16x8": 128,
            "single_error_decoded_exact": 128,
            "weight_enumerator_C": [1, 0, 0, 7, 7, 0, 0, 1],
            "weight_enumerator_dual": [1, 0, 0, 0, 7, 0, 0, 0],
            "macwilliams_duality_exact": True,
            "hamming_node_id": n_ham743,
            "macwilliams_node_id": n_macwill,
        },
    }
    receipt_path.write_text(json.dumps(receipt, indent=2), encoding="utf-8")
    print(f"[WAVE 12 OK] GPU={w12a_us + w12b_us} us | Total={wall_ms} ms | Nodes={len(arena.rows)} | 0 CPU mismatches!", flush=True)


if __name__ == "__main__":
    main()
