r"""Frontier Track `RH-Min`: Carry-Dictionary Laboratory (`F_2[x]` vs `Z`) & Live RX 7900 XTX Runner.

Spec: `spec/FRONTIER_RH_MIN.md` §§1, 3 & `spec/V3_MASTER_PLAN.md` Playbook Rules #1, #2, #6.
100% Zero-Float Cert-Plane Compliant (zero floats, zero `/`, lazy HIP DLL loading via `gpu_runtime`).

Scope Disclaimer: Carry-defect statistics comparing `F_2[x]` (`clmul_wide`/`xor`) and `Z`
(`mul_wide`/`add_carry`), `qN = M^k + R` path-quadric decompositions, and divisor-carry traces
are finite laboratory measurements and say NOTHING about Riemann zeta zeros.
"""

from __future__ import annotations

import ctypes
import os
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import gpu_runtime as GR  # noqa: E402
from bench import mod_a_lib as L  # noqa: E402
from units import builder_v3 as B  # noqa: E402
from units import silvm_asm as S  # noqa: E402
from units.dball import dball_core as DC  # noqa: E402

HSACO_RH_CARRY: Path = Path(r"E:\math-big-bang-v2\hsaco\bb3_rh_carry.hsaco")
C99_BIN: Path = Path(r"E:\math-big-bang-v2\bin\c99\siv3_check_gcc_o2.exe")
RUST_BIN: Path = Path(r"E:\math-big-bang-v2\cargo-target\release\siv3.exe")

MASK64: int = (1 << 64) - 1
ST_CARRY_TWIN = struct.Struct("<QQQQqQIIII")   # 64 B matching CarryTwinRec
ST_BEURLING_EVAL = struct.Struct("<qqqQ")      # 32 B matching BeurlingEvalRec
ST_DB1 = struct.Struct("<3Q")                  # 24 B matching DBall<1>

SIZE_CARRY_TWIN: int = 64
SIZE_BEURLING_EVAL: int = 32
SIZE_DB1: int = 24


# ---------------------------------------------------------------------------
# Bit-Identical Pure-Integer CPU Reference Replay for `kernels/bb3_rh_carry.hip`
# ---------------------------------------------------------------------------

def _isqrt64_ref(x: int) -> int:
    res = 0
    bit = 1 << 62
    for _ in range(32):
        trial = res + bit
        res >>= 1
        if x >= trial:
            x -= trial
            res += bit
        bit >>= 2
    return res


def _icbrt36_ref(x: int) -> int:
    lo = 0
    hi = 4096
    for _ in range(12):
        mid = (lo + hi) >> 1
        if mid * mid * mid <= x:
            lo = mid
        else:
            hi = mid
    return lo


def _is_gf2_div_u16_ref(n: int, d: int) -> int:
    if d == 0:
        return 0
    deg_d = d.bit_length() - 1
    r = n
    for bit in range(8, -1, -1):
        if bit < deg_d:
            break
        if (r >> bit) & 1:
            r ^= d << (bit - deg_d)
    return 1 if r == 0 else 0


def _small_sigma_z_f2_table() -> Tuple[Tuple[int, ...], Tuple[int, ...]]:
    sz: List[int] = [0] * 258
    sf: List[int] = [0] * 258
    for n in range(2, 258):
        az = 0
        af = 0
        for d in range(1, n + 1):
            if n % d == 0:
                az += d
            if _is_gf2_div_u16_ref(n, d):
                af += 1 << (d.bit_length() - 1)
        sz[n] = az
        sf[n] = af
    return (tuple(sz), tuple(sf))


_SIGMA_Z_TAB, _SIGMA_F2_TAB = _small_sigma_z_f2_table()


def cpu_replay_carry_twin(
    seed: int,
    epoch: int,
    kernel_id: int,
    start_work_id: int,
    count: int,
) -> bytes:
    """100% bit-exact CPU reference replay of `bb3_rh_carry_twin_eval`."""
    buf = bytearray(count * SIZE_CARRY_TWIN)
    for tid in range(count):
        wid = start_work_id + tid
        rng = GR.SplitMix64.for_work(seed, epoch, kernel_id, wid)
        a = rng.next_u64()
        b = rng.next_u64()
        raw_n = rng.next_u64()

        m_lo, m_hi = S.alu_mul_wide(a, b)
        c_lo, c_hi = S.alu_clmul_wide(a, b)
        diff_lo = m_lo ^ c_lo
        diff_hi = m_hi ^ c_hi
        c_pop = diff_lo.bit_count() + diff_hi.bit_count()

        fs_lo, fs_hi = S.alu_clmul_wide(a ^ b, a ^ b)
        fa_lo, fa_hi = S.alu_clmul_wide(a, a)
        fb_lo, fb_hi = S.alu_clmul_wide(b, b)
        frob_f2_err = (fs_lo ^ fa_lo ^ fb_lo) | (fs_hi ^ fa_hi ^ fb_hi)

        sum_ab = (a + b) & MASK64
        z_frob_def = ((sum_ab * sum_ab) & MASK64) ^ ((a * a) & MASK64) ^ ((b * b) & MASK64)
        add_carry_pop = (sum_ab ^ (a ^ b)).bit_count()
        frob_flags = (1 if frob_f2_err != 0 else 0) | (2 if z_frob_def != 0 else 0) | ((add_carry_pop & 0xFF) << 8)

        q = 1 + ((wid & 3) << 1)
        k_is_3 = (wid >> 2) & 1
        n_val = ((raw_n & 0xFFFFFFFE) | 1) + 2
        q_n = q * n_val
        if k_is_3 == 0:
            m0 = _isqrt64_ref(q_n)
            p0 = m0 * m0
            m1 = m0 + 1
            p1 = m1 * m1
            d0 = q_n - p0
            d1 = p1 - q_n
            m_near = m0 if d0 <= d1 else m1
            rem_z = d0 if d0 <= d1 else -d1
            cl_qn_lo, _ = S.alu_clmul_wide(q, n_val)
            cl_m2_lo, _ = S.alu_clmul_wide(m_near, m_near)
            rem_f2 = cl_qn_lo ^ cl_m2_lo
        else:
            m0 = _icbrt36_ref(q_n)
            p0 = m0 * m0 * m0
            m1 = m0 + 1
            p1 = m1 * m1 * m1
            d0 = q_n - p0
            d1 = p1 - q_n
            m_near = m0 if d0 <= d1 else m1
            rem_z = d0 if d0 <= d1 else -d1
            cl_qn_lo, _ = S.alu_clmul_wide(q, n_val)
            cl_m2_lo, _ = S.alu_clmul_wide(m_near, m_near)
            cl_m3_lo, _ = S.alu_clmul_wide(cl_m2_lo, m_near)
            rem_f2 = cl_qn_lo ^ cl_m3_lo

        n_sm = 2 + (wid & 255)
        sig_z = _SIGMA_Z_TAB[n_sm]
        sig_f2 = _SIGMA_F2_TAB[n_sm]

        ST_CARRY_TWIN.pack_into(
            buf,
            tid * SIZE_CARRY_TWIN,
            wid,
            m_lo,
            c_lo,
            diff_hi,
            rem_z,
            rem_f2,
            c_pop,
            frob_flags,
            sig_z,
            sig_f2,
        )
    return bytes(buf)


def cpu_replay_beurling_litmus(
    w_f2: Sequence[int],
    w_z: Sequence[int],
    w_beurling: Sequence[int],
    cands_flat: Sequence[int],
    num_cands: int,
) -> bytes:
    """100% bit-exact CPU reference replay of `bb3_rh_beurling_litmus_eval`."""
    buf = bytearray(num_cands * SIZE_BEURLING_EVAL)
    for tid in range(num_cands):
        c = cands_flat[tid * 8 : tid * 8 + 8]
        q_f2 = 0
        q_z = 0
        q_b = 0
        for i in range(8):
            ci = c[i]
            for j in range(8):
                cij = ci * c[j]
                idx = (i << 3) + j
                q_f2 += cij * w_f2[idx]
                q_z += cij * w_z[idx]
                q_b += cij * w_beurling[idx]
        neg_f2 = 1 if q_f2 < 0 else 0
        neg_z = 1 if q_z < 0 else 0
        neg_b = 1 if q_b < 0 else 0
        disc = 1 if (neg_f2 == 0 and neg_z == 0 and neg_b == 1) else 0
        flags = neg_f2 | (neg_z << 1) | (neg_b << 2) | (disc << 3)

        def _to_i64_lo(v: int) -> int:
            u = v & MASK64
            return u - (1 << 64) if (u & (1 << 63)) else u

        ST_BEURLING_EVAL.pack_into(
            buf,
            tid * SIZE_BEURLING_EVAL,
            _to_i64_lo(q_f2),
            _to_i64_lo(q_z),
            _to_i64_lo(q_b),
            flags,
        )
    return bytes(buf)


def cpu_replay_dball_batch_add(a_bytes: bytes, b_bytes: bytes, count: int) -> bytes:
    """100% bit-exact CPU reference replay of `bb3_rh_dball_batch_add` (`DBall<1>`)."""
    buf = bytearray(count * SIZE_DB1)
    for i in range(count):
        aw = ST_DB1.unpack_from(a_bytes, i * SIZE_DB1)
        bw = ST_DB1.unpack_from(b_bytes, i * SIZE_DB1)
        a_b = DC.unpack_dball(aw)
        b_b = DC.unpack_dball(bw)
        out_b = DC.dball_add(a_b, b_b)
        ow = DC.pack_dball(out_b)
        ST_DB1.pack_into(buf, i * SIZE_DB1, ow[0], ow[1], ow[2])
    return bytes(buf)


# ---------------------------------------------------------------------------
# Live RX 7900 XTX Execution Suite (Bit-Exact Replay + Chunk Invariance + Scaling)
# ---------------------------------------------------------------------------

def _summarize_carry_recs(raw: bytes, count: int) -> Dict[str, int]:
    frob_f2_nonzero = 0
    z_frob_nonzero = 0
    total_carry_pop = 0
    total_sigma_z = 0
    total_sigma_f2 = 0
    quadric_exact_zero_z = 0
    quadric_exact_zero_f2 = 0
    for i in range(count):
        _wid, _ml, _cl, _dh, rem_z, rem_f2, c_pop, ffl, sz, sf = ST_CARRY_TWIN.unpack_from(raw, i * SIZE_CARRY_TWIN)
        if ffl & 1:
            frob_f2_nonzero += 1
        if ffl & 2:
            z_frob_nonzero += 1
        total_carry_pop += c_pop
        total_sigma_z += sz
        total_sigma_f2 += sf
        if rem_z == 0:
            quadric_exact_zero_z += 1
        if rem_f2 == 0:
            quadric_exact_zero_f2 += 1
    return {
        "count": count,
        "frob_f2_nonzero_count": frob_f2_nonzero,
        "z_frob_nonzero_count": z_frob_nonzero,
        "mean_carry_pop_x100": (total_carry_pop * 100) // max(1, count),
        "total_sigma_z": total_sigma_z,
        "total_sigma_f2": total_sigma_f2,
        "quadric_exact_zero_z": quadric_exact_zero_z,
        "quadric_exact_zero_f2": quadric_exact_zero_f2,
    }


def _generate_dball1_cliff_batch(count: int, seed: int) -> Tuple[bytes, bytes]:
    """Build deterministic `count` pairs of `DBall<1>` cliff inputs (incl. `1 + 2^{-600}`, `r_m=MASK64`, traps)."""
    a_buf = bytearray(count * SIZE_DB1)
    b_buf = bytearray(count * SIZE_DB1)
    one_w = DC.pack_dball(DC.dball_from_int(1, 1))
    eps600_w = DC.pack_dball(DC.dball_from_dyadic(1, 1, -600))
    rmax_w = DC.pack_dball(DC.DBall(L=1, sign=0, trap=0, e_m=0, m=1, e_r=0, r_m=MASK64))
    rinc_w = DC.pack_dball(DC.DBall(L=1, sign=0, trap=0, e_m=0, m=0, e_r=-64, r_m=1))
    trap_w = DC.pack_dball(DC.dball_trapped(1))

    rng = GR.SplitMix64(seed)
    for i in range(count):
        if i == 0:
            aw, bw = one_w, eps600_w
        elif i == 1:
            aw, bw = rmax_w, rinc_w
        elif i == 2:
            aw, bw = trap_w, one_w
        elif i == 3:
            aw, bw = one_w, trap_w
        else:
            r1 = rng.next_u64()
            r2 = rng.next_u64()
            r3 = rng.next_u64()
            r4 = rng.next_u64()
            s1 = (r1 >> 63) & 1
            s2 = (r2 >> 63) & 1
            e1 = int((r1 & 0x3FF)) - 512
            # Hit cliff shift distances d in {0, 1, 63, 64, 65, 600} frequently!
            cliff_ds = (0, 1, 63, 64, 65, 600, 17, 128)
            d_sel = cliff_ds[i & 7]
            e2 = e1 - d_sel
            er1 = e1 - (int((r1 >> 12) & 63))
            er2 = e2 - (int((r2 >> 12) & 63))
            m1 = r3 if (i % 19) != 0 else 0
            m2 = r4 if (i % 23) != 0 else 0
            rm1 = (r1 >> 20) & 0xFFFF if (i % 17) != 0 else MASK64
            rm2 = (r2 >> 20) & 0xFFFF if (i % 13) != 0 else 1
            aw = DC.pack_dball(DC.DBall(L=1, sign=s1, trap=0, e_m=e1, m=m1, e_r=er1, r_m=rm1))
            bw = DC.pack_dball(DC.DBall(L=1, sign=s2, trap=0, e_m=e2, m=m2, e_r=er2, r_m=rm2))
        ST_DB1.pack_into(a_buf, i * SIZE_DB1, aw[0], aw[1], aw[2])
        ST_DB1.pack_into(b_buf, i * SIZE_DB1, bw[0], bw[1], bw[2])
    return (bytes(a_buf), bytes(b_buf))


def run_carry_dictionary_gpu_suite(
    *,
    n_small: int = 16384,
    n_large: int = 262144,
    seed: int = 0xACFF8462B46A4094,
    board_path: Path = GR.BOARD_PATH,
) -> Dict[str, Any]:
    """Run live RX 7900 XTX carry-dictionary + DBall<1> batch suite with bit-exact replay & scaling."""
    assert HSACO_RH_CARRY.is_file(), f"Missing compiled HSACO: {HSACO_RH_CARRY}"
    epoch = 1
    kernel_id = 301

    with GR.GpuSlotLease(
        who="v3-3c-rhmin",
        what="RH-Min carry-dictionary & DBall<1> replay/scaling",
        evidence="evidence/frontier_rhmin_dball.json",
        board_path=board_path,
    ) as lease:
        runner = GR.HipModuleRunner(hsaco_path=HSACO_RH_CARRY)
        try:
            # 1. `bb3_rh_carry_twin_eval` at N_small = 16,384 (full GPU vs CPU bit-exact replay)
            d_out_sm = runner.alloc(n_small * SIZE_CARRY_TWIN)
            t0 = time.perf_counter_ns()
            dec_sm = runner.launch(
                "bb3_rh_carry_twin_eval",
                n_small,
                [GR.u64(seed), GR.u64(epoch), GR.u64(kernel_id), GR.u64(0), GR.u32(n_small), d_out_sm],
            )
            elapsed_sm_ns = time.perf_counter_ns() - t0
            gpu_sm_bytes = runner.download_bytes(d_out_sm, n_small * SIZE_CARRY_TWIN)
            runner.free(d_out_sm)

            cpu_sm_bytes = cpu_replay_carry_twin(seed, epoch, kernel_id, 0, n_small)
            gpu_sm_b3 = GR.blake3_hash(gpu_sm_bytes).hex()
            cpu_sm_b3 = GR.blake3_hash(cpu_sm_bytes).hex()
            assert gpu_sm_bytes == cpu_sm_bytes and gpu_sm_b3 == cpu_sm_b3, (
                f"Carry-twin GPU!=CPU mismatch: gpu={gpu_sm_b3} cpu={cpu_sm_b3}"
            )

            # 2. Chunk-invariance check (`B = n_small` vs `B // 4` = 4 launches)
            chunk = n_small // 4
            d_chunk = runner.alloc(chunk * SIZE_CARRY_TWIN)
            chunk_parts: List[bytes] = []
            for start_wid, cnt in GR.split_logical_range(0, n_small, chunk):
                runner.launch(
                    "bb3_rh_carry_twin_eval",
                    cnt,
                    [GR.u64(seed), GR.u64(epoch), GR.u64(kernel_id), GR.u64(start_wid), GR.u32(cnt), d_chunk],
                )
                chunk_parts.append(runner.download_bytes(d_chunk, cnt * SIZE_CARRY_TWIN))
            runner.free(d_chunk)
            chunked_bytes = b"".join(chunk_parts)
            chunked_b3 = GR.blake3_hash(chunked_bytes).hex()
            assert chunked_bytes == gpu_sm_bytes and chunked_b3 == gpu_sm_b3, "Chunk invariance B == B//4 failed!"

            # 3. Local RX 7900 XTX Scaling Check (Playbook Rule #6): N_large = 262,144 (> 2.6 * 10^5 evals)
            d_out_lg = runner.alloc(n_large * SIZE_CARRY_TWIN)
            t1 = time.perf_counter_ns()
            dec_lg = runner.launch(
                "bb3_rh_carry_twin_eval",
                n_large,
                [GR.u64(seed), GR.u64(epoch), GR.u64(kernel_id), GR.u64(0), GR.u32(n_large), d_out_lg],
            )
            elapsed_lg_ns = time.perf_counter_ns() - t1
            gpu_lg_bytes = runner.download_bytes(d_out_lg, n_large * SIZE_CARRY_TWIN)
            runner.free(d_out_lg)
            gpu_lg_b3 = GR.blake3_hash(gpu_lg_bytes).hex()

            # Verify prefix + tail of large batch bit-identically on CPU
            assert gpu_lg_bytes[: n_small * SIZE_CARRY_TWIN] == cpu_sm_bytes
            tail_start = n_large - 1024
            cpu_tail = cpu_replay_carry_twin(seed, epoch, kernel_id, tail_start, 1024)
            assert gpu_lg_bytes[tail_start * SIZE_CARRY_TWIN :] == cpu_tail

            summary_lg = _summarize_carry_recs(gpu_lg_bytes, n_large)
            assert summary_lg["frob_f2_nonzero_count"] == 0, "F_2[x] Frobenius identity MUST have 0 defects!"

            # 4. `bb3_rh_dball_batch_add` GPU == CPU bit-exact replay on 16,384 `DBall<1>` cliff pairs
            db_count = 16384
            a_b, b_b = _generate_dball1_cliff_batch(db_count, seed ^ 0x5555AAAA)
            d_a = runner.upload_bytes(a_b)
            d_b = runner.upload_bytes(b_b)
            d_o = runner.alloc(db_count * SIZE_DB1)
            runner.launch("bb3_rh_dball_batch_add", db_count, [d_a, d_b, GR.u32(db_count), d_o])
            gpu_db_bytes = runner.download_bytes(d_o, db_count * SIZE_DB1)
            runner.free(d_a)
            runner.free(d_b)
            runner.free(d_o)

            cpu_db_bytes = cpu_replay_dball_batch_add(a_b, b_b, db_count)
            gpu_db_b3 = GR.blake3_hash(gpu_db_bytes).hex()
            cpu_db_b3 = GR.blake3_hash(cpu_db_bytes).hex()
            assert gpu_db_bytes == cpu_db_bytes and gpu_db_b3 == cpu_db_b3, (
                f"DBall<1> GPU!=CPU mismatch: gpu={gpu_db_b3} cpu={cpu_db_b3}"
            )

            evals_sec_sm = (n_small * 1_000_000_000) // max(1, elapsed_sm_ns)
            evals_sec_lg = (n_large * 1_000_000_000) // max(1, elapsed_lg_ns)
            throughput_scale_x100 = (evals_sec_lg * 100) // max(1, evals_sec_sm)
            lease.set_outcome("completed", f"carry_twin+dball1 bit-exact PASS (N={n_small}->{n_large})")
            return {
                "device_name": runner.device_name,
                "runtime_ver": runner.runtime_ver,
                "hsaco_path": str(HSACO_RH_CARRY),
                "hsaco_blake3": GR.blake3_hash(HSACO_RH_CARRY.read_bytes()).hex(),
                "n_small": n_small,
                "n_large": n_large,
                "carry_gpu_small_blake3": gpu_sm_b3,
                "carry_cpu_small_blake3": cpu_sm_b3,
                "carry_chunked_b_div_4_blake3": chunked_b3,
                "carry_gpu_large_blake3": gpu_lg_b3,
                "carry_replay_exact": True,
                "chunk_invariance_exact": True,
                "elapsed_small_ns": elapsed_sm_ns,
                "elapsed_large_ns": elapsed_lg_ns,
                "evals_per_sec_small": evals_sec_sm,
                "evals_per_sec_large": evals_sec_lg,
                "throughput_scale_x100": throughput_scale_x100,
                "sync_small_ns": dec_sm.elapsed_ns,
                "sync_large_ns": dec_lg.elapsed_ns,
                "carry_summary_large": summary_lg,
                "dball1_batch_count": db_count,
                "dball1_gpu_blake3": gpu_db_b3,
                "dball1_cpu_blake3": cpu_db_b3,
                "dball1_replay_exact": True,
            }
        finally:
            runner.close()


# ---------------------------------------------------------------------------
# Ring-2 Module-A Theorem: `F_2[x]` Frobenius Zero-Defect vs `Z` Carry-Defect
# ---------------------------------------------------------------------------

def build_carry_f2_vs_z_slab(out_dir: Path) -> Dict[str, Any]:
    """Emit Ring-2 Module-A `.slab` verifying `F_2[x]` Frobenius linearity vs `Z` carry defect in `SilVM-0`."""
    out_dir.mkdir(parents=True, exist_ok=True)
    a = S.SilVMAssembler()
    # Test 8 concrete pairs (a, b) from inp[0..15]:
    # Assert clmul(a^b, a^b) == clmul(a,a) ^ clmul(b,b) (BOTH lo and hi!) AND (a+b)^2 != a^2 ^ b^2 on non-trivial pairs!
    a.movi("r10", 0)  # pair index
    a.movi("r11", 8)  # count
    a.movi("r15", 0)
    a.label("loop")
    a.eq("r12", "r10", "r11")
    a.br_if("r12", "done")
    a.movi("r13", 1)
    a.shl("r14", "r10", "r13")
    a.load_in("r1", "r14")
    a.add_carry("r14", "r12", "r14", "r13", "r15")
    a.load_in("r2", "r14")
    # F_2[x]: clmul(a^b, a^b) vs clmul(a,a) ^ clmul(b,b)
    a.bit_xor("r3", "r1", "r2")
    a.clmul_wide("r4", "r5", "r3", "r3")
    a.clmul_wide("r6", "r7", "r1", "r1")
    a.clmul_wide("r8", "r9", "r2", "r2")
    a.bit_xor("r6", "r6", "r8")
    a.bit_xor("r7", "r7", "r9")
    a.bit_xor("r4", "r4", "r6")
    a.bit_xor("r5", "r5", "r7")
    a.bit_or("r4", "r4", "r5")
    a.br_if("r4", "reject")
    # Z: verify carry-defect (mul_lo ^ clmul_lo) | (mul_hi ^ clmul_hi) != 0 on every test pair!
    a.mul_wide("r4", "r5", "r1", "r2")
    a.clmul_wide("r6", "r7", "r1", "r2")
    a.bit_xor("r4", "r4", "r6")
    a.bit_xor("r5", "r5", "r7")
    a.bit_or("r4", "r4", "r5")
    a.eq("r6", "r4", "r15")
    a.br_if("r6", "reject")
    a.add_carry("r10", "r12", "r10", "r13", "r15")
    a.br_if("r13", "loop")
    a.label("done")
    a.movi("r0", 1)
    a.halt()
    a.label("reject")
    a.movi("r0", 0)
    a.halt()

    prog_w = a.assemble()
    # 8 non-trivial prime pairs with strictly non-zero binary carry defect in Z (mul != clmul)
    inp_w = (3, 3, 5, 7, 7, 11, 11, 13, 13, 19, 19, 23, 29, 31, 0x123456789ABCDEF1, 0xFEDCBA9876543211)
    st_chk, _ = S.silvm_exec(prog_w, inp_w, S.make_initial_state(), 4096)
    assert st_chk.status == S.STATUS_HALT_OK and st_chk.regs[0] == 1, f"carry_f2_vs_z SilVM failed: {st_chk}"
    sb = B.SlabBuilder()
    prog_e = B.word_slice_lit(prog_w)
    inp_e = B.word_slice_lit(inp_w)
    st0 = B.mk_ground_vm_state()
    sf = B.silvm_exec(prog_e, inp_e, st0, B.w64_lit(4096))
    sb.add_thm(
        L.and_f(B.idf(B.w64(), B.vm_status(sf), B.w64_lit(1)), B.idf(B.w64(), B.vm_reg(0, sf), B.w64_lit(1))),
        L.pair_f(
            B.idf(B.w64(), B.vm_status(sf), B.w64_lit(1)),
            B.idf(B.w64(), B.vm_reg(0, sf), B.w64_lit(1)),
            B.refl_f(B.w64(), B.w64_lit(1)),
            B.refl_f(B.w64(), B.w64_lit(1)),
        ),
        name="carry_f2_frobenius_vs_z_defect",
    )
    built = sb.build()
    sp = out_dir.joinpath("carry_f2_frobenius_vs_z.slab")
    sp.write_bytes(built.slab_bytes)
    return {"slab_path": str(sp), "merkle_root": built.content_merkle_root.hex()}


def _self_test() -> int:
    with tempfile.TemporaryDirectory(prefix="carry_dict_test_") as td:
        tboard = Path(td).joinpath("TEMP_BOARD.md")
        tboard.write_text("# temp\n", encoding="utf-8")
        gpu_res = run_carry_dictionary_gpu_suite(board_path=tboard)
        slab_info = build_carry_f2_vs_z_slab(Path(td))
        nonce = os.urandom(16).hex()
        ra = subprocess.run([str(C99_BIN), "verify", slab_info["slab_path"], "--nonce", nonce], capture_output=True, text=True, check=False)
        rb = subprocess.run([str(RUST_BIN), "verify", slab_info["slab_path"], "--nonce", nonce], capture_output=True, text=True, check=False)
        assert ra.returncode == 0 and rb.returncode == 0 and ra.stdout.strip() == rb.stdout.strip(), (
            f"C99={ra.returncode}:{ra.stdout.strip()} Rust={rb.returncode}:{rb.stdout.strip()}"
        )
        print(
            f"carry_dictionary self-test PASS: device={gpu_res['device_name']}, "
            f"small={gpu_res['evals_per_sec_small']}/s, large={gpu_res['evals_per_sec_large']}/s, "
            f"scale_x100={gpu_res['throughput_scale_x100']}, frob_f2_err={gpu_res['carry_summary_large']['frob_f2_nonzero_count']}, "
            f"ring2={ra.stdout.strip()}"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(_self_test())
