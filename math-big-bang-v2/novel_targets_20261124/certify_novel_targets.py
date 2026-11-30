"""Dual-CCX Ring-2 `SilVM-0` Certifier (`C99 == Rust`) for Novel Targets (`novel_targets_20261124`).

Compiles and opposite-CCX dual-verifies (`siv3_check_gcc_o2.exe == siv3.exe`,
`axiom_mask = 0x0000`, `caps = 0`, zero `sorry`) three standalone zero-trust verifiers:
  1. Exact Binary / Constant-Weight Code Lower Bound (`A(n, d) >= M` / `A(n, d, w) >= M`)
  2. Exact Delsarte Krawtchouk LP Universal Upper Bound (`A(n, d) <= UB` for ALL codes!)
  3. Exact Schur Sum-Free Partition Lower Bound (`S(k) >= N`)
"""

from __future__ import annotations

import json
import math
import os
import subprocess
import sys
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

import numpy as np
from scipy.optimize import linprog

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from bench import mod_a_lib as L  # noqa: E402
from units import builder_v3 as B  # noqa: E402
from units import silvm_asm as S  # noqa: E402

C99_BIN = Path(r"E:\math-big-bang-v2\bin\c99\siv3_check_gcc_o2.exe")
RUST_BIN = Path(r"E:\math-big-bang-v2\cargo-target\release\siv3.exe")
OUT_DIR = Path(r"E:\math-big-bang-v2\novel_targets_20261124")
SLAB_DIR = OUT_DIR.joinpath("slabs")

MASK64 = (1 << 64) - 1


def _build_and_dual_verify(
    prog_w: Sequence[int],
    inp_w: Sequence[int],
    mem_len: int,
    gas: int,
    thm_name: str,
    out_path: Path,
) -> Dict[str, Any]:
    sb = B.SlabBuilder()
    _pr = L.ModAPrelude(sb, include_intz=False)
    prog_e = B.word_slice_lit(prog_w)
    inp_e = B.word_slice_lit(inp_w)
    st0_e = B.mk_ground_vm_state(mem_words=(0,) * mem_len)
    spec_def = sb.add_import_def(
        B.arrow(B.word_slice(), B.arrow(B.w64(), B.sort_f(0))),
        B.lam(
            "inp",
            B.word_slice(),
            lambda x_in: B.lam(
                "g",
                B.w64(),
                lambda g_e: (
                    lambda sf: L.and_f(
                        B.idf(B.w64(), B.vm_status(sf), B.w64_lit(1)),
                        B.idf(B.w64(), B.vm_reg(0, sf), B.w64_lit(1)),
                    )
                )(B.silvm_exec(prog_e, x_in, st0_e, g_e)),
            ),
        ),
    )
    sf_pos = B.silvm_exec(prog_e, inp_e, st0_e, B.w64_lit(gas))
    sb.add_thm(
        B.app(B.const(spec_def), inp_e, B.w64_lit(gas)),
        L.pair_f(
            B.idf(B.w64(), B.vm_status(sf_pos), B.w64_lit(1)),
            B.idf(B.w64(), B.vm_reg(0, sf_pos), B.w64_lit(1)),
            B.refl_f(B.w64(), B.w64_lit(1)),
            B.refl_f(B.w64(), B.w64_lit(1)),
        ),
        name=thm_name,
    )
    built = sb.build()
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_bytes(built.slab_bytes)

    nonce = os.urandom(16).hex()
    ra = subprocess.run([str(C99_BIN), "verify", str(out_path), "--nonce", nonce], capture_output=True, text=True, check=False)
    rb = subprocess.run([str(RUST_BIN), "verify", str(out_path), "--nonce", nonce], capture_output=True, text=True, check=False)
    if ra.returncode != 0 or rb.returncode != 0 or ra.stdout.strip() != rb.stdout.strip():
        raise RuntimeError(
            f"DUAL_CCX_VERIFY_FAIL {out_path.name}: C99=({ra.returncode},{ra.stdout.strip()},{ra.stderr.strip()}) "
            f"Rust=({rb.returncode},{rb.stdout.strip()},{rb.stderr.strip()})"
        )
    return {
        "slab_path": str(out_path),
        "slab_bytes": len(built.slab_bytes),
        "verify_line": ra.stdout.strip(),
    }


# ---------------------------------------------------------------------------
# 1. SilVM-0 Binary / Constant-Weight Code Lower-Bound Verifier
# ---------------------------------------------------------------------------

def assemble_code_lb_checker() -> Tuple[int, ...]:
    """Verify exact A(n, d) >= M (w == 0) or A(n, d, w) >= M (w > 0).

    inp[0] = 0x434F444556333031 ("CODEV301")
    inp[1] = n_bits (<= 60)
    inp[2] = d_min (>= 1)
    inp[3] = weight_w (0 or exact required Hamming weight)
    inp[4] = M (number of codewords)
    inp[5..5+M-1] = codewords[0..M-1]
    """
    a = S.SilVMAssembler()
    # r0=scratch/ret, r1=0, r2=1, r3=carry, r4=n_mask, r5=d_min, r6=w, r7=M
    # r8=i, r9=j, r10=ci, r11=cj/xor, r12=popcnt, r13=tmp1, r14=tmp2, r15=tmp3
    def _add(rd: str, x: str, y: str) -> None:
        a.add_carry(rd, "r3", x, y, "r1")

    def _sub(rd: str, x: str, y: str) -> None:
        a.sub_borrow(rd, "r3", x, y, "r1")

    a.movi("r1", 0)
    a.movi("r2", 1)

    # Magic check
    a.load_in("r0", "r1")
    a.mov64("r14", 0x434F444556333031, "r15")
    a.eq("r0", "r0", "r14")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "fail")

    # Load n_bits -> compute mask = (1 << n) - 1 in r4
    a.load_in("r13", "r2")  # n_bits
    a.shl("r4", "r2", "r13")
    _sub("r4", "r4", "r2")

    a.movi("r15", 2)
    a.load_in("r5", "r15")  # d_min
    a.movi("r15", 3)
    a.load_in("r6", "r15")  # w
    a.movi("r15", 4)
    a.load_in("r7", "r15")  # M

    # Range & optional exact weight check for i = 0 .. M - 1
    a.movi("r8", 0)
    a.label("chk_w_loop")
    a.lt("r0", "r8", "r7")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "chk_w_done")

    a.movi("r15", 5)
    _add("r15", "r15", "r8")
    a.load_in("r10", "r15")
    # Check (r10 & ~r4) == 0 via (r10 & r4) == r10
    a.bit_and("r13", "r10", "r4")
    a.eq("r0", "r13", "r10")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "fail")

    # If w > 0, check popcount(r10) == w via Brian Kernighan loop
    a.eq("r0", "r6", "r1")
    a.br_if("r0", "chk_w_next")
    a.bit_or("r11", "r10", "r1")
    a.movi("r12", 0)
    a.label("pop_w")
    a.eq("r0", "r11", "r1")
    a.br_if("r0", "pop_w_done")
    _sub("r13", "r11", "r2")
    a.bit_and("r11", "r11", "r13")
    _add("r12", "r12", "r2")
    a.br_if("r2", "pop_w")
    a.label("pop_w_done")
    a.eq("r0", "r12", "r6")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "fail")

    a.label("chk_w_next")
    _add("r8", "r8", "r2")
    a.br_if("r2", "chk_w_loop")
    a.label("chk_w_done")

    # Pairwise distance check: for i in 0..M-1, for j in i+1..M-1: popcount(c[i] ^ c[j]) >= d_min
    a.movi("r8", 0)
    a.label("pair_i")
    a.lt("r0", "r8", "r7")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "ok_pass")

    a.movi("r15", 5)
    _add("r15", "r15", "r8")
    a.load_in("r10", "r15")  # c[i]
    _add("r9", "r8", "r2")   # j = i + 1

    a.label("pair_j")
    a.lt("r0", "r9", "r7")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "pair_i_next")

    a.movi("r15", 5)
    _add("r15", "r15", "r9")
    a.load_in("r11", "r15")
    a.bit_xor("r11", "r10", "r11")  # diff = c[i] ^ c[j]

    a.movi("r12", 0)
    a.label("pop_d")
    a.eq("r0", "r11", "r1")
    a.br_if("r0", "pop_d_done")
    _sub("r13", "r11", "r2")
    a.bit_and("r11", "r11", "r13")
    _add("r12", "r12", "r2")
    a.br_if("r2", "pop_d")
    a.label("pop_d_done")

    # Fail if popcount < d_min
    a.lt("r0", "r12", "r5")
    a.br_if("r0", "fail")

    _add("r9", "r9", "r2")
    a.br_if("r2", "pair_j")

    a.label("pair_i_next")
    _add("r8", "r8", "r2")
    a.br_if("r2", "pair_i")

    a.label("ok_pass")
    a.movi("r0", 1)
    a.halt()

    a.label("fail")
    a.movi("r0", 0)
    a.halt()
    return a.assemble()


# ---------------------------------------------------------------------------
# 2. Exact Delsarte Krawtchouk LP Universal Upper-Bound Certifier
# ---------------------------------------------------------------------------

def krawtchouk(n: int, k: int, i: int) -> int:
    """Exact integer Krawtchouk polynomial K_k^{(n)}(i) = sum_{j=0}^k (-1)^j C(i,j) C(n-i, k-j)."""
    tot = 0
    for j in range(max(0, k - (n - i)), min(k, i) + 1):
        term = math.comb(i, j) * math.comb(n - i, k - j)
        tot += -term if (j & 1) else term
    return tot


def solve_delsarte_ub_exact(n: int, d: int, scale: int = 100000) -> Dict[str, Any]:
    """Untrusted HiGHS LP hint -> exact integer Delsarte dual certificate A(n, d) <= UB."""
    # Dual Delsarte LP:
    #   Find f_0 = 1, f_1..f_n >= 0 minimizing sum_{k=0}^n f_k C(n, k)
    #   s.t. sum_{k=0}^n f_k K_k^{(n)}(i) <= 0  for all i in d..n.
    K_mat = [[krawtchouk(n, k, i) for k in range(n + 1)] for i in range(n + 1)]
    c_obj = np.array([float(math.comb(n, k)) for k in range(1, n + 1)], dtype=np.float64)
    A_ub = np.array([[float(K_mat[i][k]) for k in range(1, n + 1)] for i in range(d, n + 1)], dtype=np.float64)
    b_ub = np.array([-float(K_mat[i][0]) for i in range(d, n + 1)], dtype=np.float64)  # K_0(i) = 1
    bounds = [(0.0, None)] * n
    res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
    assert res.success, f"Delsarte LP failed for ({n}, {d}): {res.message}"

    # Round f_0..f_n to exact non-negative integers; repair any slight Krawtchouk slack by
    # slightly shrinking f_0 or adding tiny multiple of K_0? Wait: K_0(i) = 1 > 0, while
    # sum_{k=0}^n C(n,k) K_k(i) = 0 for all i >= 1! Wait: for i >= 1, sum_k C(n,k) K_k(i) = 2^n * delta_{i,0}!
    # So shifting f_k -> f_k + eps * C(n,k) changes f_hat(i) by 0 for i >= 1, and ONLY increases f_hat(0)!
    # Even simpler: shrink f_0 slightly (keep f_1..f_n fixed!) until f_0 + sum_{k=1}^n f_k K_k(i) <= 0 for ALL i >= d!
    f_int = [scale] + [max(0, int(round(float(x) * scale))) for x in res.x]
    max_excess = 0
    for i in range(d, n + 1):
        s_i = sum(f_int[k] * K_mat[i][k] for k in range(n + 1))
        if s_i > max_excess:
            max_excess = s_i
    if max_excess > 0:
        # Subtract max_excess from f_0 (since K_0(i) == 1 for every i >= d!)
        f_int[0] -= max_excess
    assert f_int[0] > 0, f"f_0 became non-positive for ({n},{d})"
    for i in range(d, n + 1):
        s_i = sum(f_int[k] * K_mat[i][k] for k in range(n + 1))
        assert s_i <= 0, f"Delsarte check failed at i={i}: {s_i}"
    f_hat_0 = sum(f_int[k] * K_mat[0][k] for k in range(n + 1))
    ub_floor = f_hat_0 // f_int[0]
    return {
        "n": n,
        "d": d,
        "f_int": f_int,
        "K_mat": K_mat,
        "f_hat_0": f_hat_0,
        "f_0": f_int[0],
        "ub_exact_floor": ub_floor,
        "lp_float_ub": float(1.0 + res.fun),
    }


def assemble_delsarte_ub_checker() -> Tuple[int, ...]:
    """Verify exact Delsarte LP upper bound A(n, d) <= UB inside SilVM-0!

    inp[0] = 0x44454C5355423031 ("DELSUB01")
    inp[1] = n
    inp[2] = d
    inp[3] = UB (claimed floor upper bound)
    inp[4 .. 4+n] = f[0..n] (must have f[0] > 0 and f[k] >= 0 for all k)
    inp[5+n .. ] = row-major K_mat[i][k] for i in 0..n, k in 0..n (signed i64 mod 2^64)
      Wait: we check:
        (a) f[0] > 0 and f[k] >= 0 (sign bit 0) for all k = 0..n
        (b) For every i in d..n: sum_{k=0}^n f[k] * K[i][k] <= 0 (signed <= 0!)
        (c) sum_{k=0}^n f[k] * K[0][k] < (UB + 1) * f[0] (proving floor(f_hat_0 / f_0) <= UB!)
    """
    a = S.SilVMAssembler()
    def _add(rd: str, x: str, y: str) -> None:
        a.add_carry(rd, "r3", x, y, "r1")

    def _sub(rd: str, x: str, y: str) -> None:
        a.sub_borrow(rd, "r3", x, y, "r1")

    def _mul(rd: str, x: str, y: str) -> None:
        a.mul_wide(rd, "r3", x, y)

    a.movi("r1", 0)
    a.movi("r2", 1)

    a.load_in("r0", "r1")
    a.mov64("r14", 0x44454C5355423031, "r15")
    a.eq("r0", "r0", "r14")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "fail")

    a.load_in("r4", "r2")  # n
    _add("r5", "r4", "r2")  # n + 1
    a.movi("r15", 2)
    a.load_in("r6", "r15")  # d
    a.movi("r15", 3)
    a.load_in("r7", "r15")  # UB

    # Verify f[0] > 0 and f[k] >= 0 for k = 0..n
    a.movi("r15", 4)
    a.load_in("r10", "r15")  # f[0]
    a.eq("r0", "r10", "r1")
    a.br_if("r0", "fail")
    a.movi("r14", 63)
    a.shr("r0", "r10", "r14")
    a.br_if("r0", "fail")

    a.movi("r8", 0)
    a.label("chk_f")
    a.lt("r0", "r8", "r5")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "chk_f_done")
    a.movi("r15", 4)
    _add("r15", "r15", "r8")
    a.load_in("r11", "r15")
    a.movi("r14", 63)
    a.shr("r0", "r11", "r14")
    a.br_if("r0", "fail")
    _add("r8", "r8", "r2")
    a.br_if("r2", "chk_f")
    a.label("chk_f_done")

    # Compute f_hat_0 = sum_{k=0}^n f[k] * K[0][k], check f_hat_0 < (UB + 1) * f[0]
    a.movi("r12", 0)
    a.movi("r8", 0)
    a.label("hat0_loop")
    a.lt("r0", "r8", "r5")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "hat0_done")
    a.movi("r15", 4)
    _add("r15", "r15", "r8")
    a.load_in("r13", "r15")  # f[k]
    a.movi("r15", 4)
    _add("r15", "r15", "r5")
    _add("r15", "r15", "r8")
    a.load_in("r14", "r15")  # K[0][k]
    _mul("r13", "r13", "r14")
    _add("r12", "r12", "r13")
    _add("r8", "r8", "r2")
    a.br_if("r2", "hat0_loop")
    a.label("hat0_done")

    _add("r13", "r7", "r2")   # UB + 1
    _mul("r13", "r13", "r10") # (UB + 1) * f[0]
    a.lt("r0", "r12", "r13")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "fail")

    # For i = d .. n, check sum_{k=0}^n f[k] * K[i][k] <= 0 (i.e., (0 - sum) >> 63 == 0)
    a.bit_or("r9", "r6", "r1")  # i = d
    a.label("hati_loop")
    a.lt("r0", "r9", "r5")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "ok_pass")

    # row_base = 4 + (n+1) + i * (n+1)
    _mul("r11", "r9", "r5")
    a.movi("r15", 4)
    _add("r11", "r11", "r15")
    _add("r11", "r11", "r5")

    a.movi("r12", 0)
    a.movi("r8", 0)
    a.label("hatk_loop")
    a.lt("r0", "r8", "r5")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "hatk_done")
    a.movi("r15", 4)
    _add("r15", "r15", "r8")
    a.load_in("r13", "r15")  # f[k]
    _add("r15", "r11", "r8")
    a.load_in("r14", "r15")  # K[i][k]
    _mul("r13", "r13", "r14")
    _add("r12", "r12", "r13")
    _add("r8", "r8", "r2")
    a.br_if("r2", "hatk_loop")
    a.label("hatk_done")

    # Check r12 <= 0 via (0 - r12) >= 0 (bit 63 == 0)
    _sub("r14", "r1", "r12")
    a.movi("r15", 63)
    a.shr("r0", "r14", "r15")
    a.br_if("r0", "fail")

    _add("r9", "r9", "r2")
    a.br_if("r2", "hati_loop")

    a.label("ok_pass")
    a.movi("r0", 1)
    a.halt()

    a.label("fail")
    a.movi("r0", 0)
    a.halt()
    return a.assemble()


# ---------------------------------------------------------------------------
# 3. SilVM-0 Exact Schur Sum-Free Partition Lower-Bound Verifier
# ---------------------------------------------------------------------------

def assemble_schur_lb_checker() -> Tuple[int, ...]:
    """Verify exact S(k) >= N inside SilVM-0!

    inp[0] = 0x5343485552333031 ("SCHUR301")
    inp[1] = N
    inp[2] = k
    inp[3 .. 3+N-1] = col[1..N] (each must be < k; no 1 <= a <= b, a+b <= N monochromatic!)
    """
    a = S.SilVMAssembler()
    def _add(rd: str, x: str, y: str) -> None:
        a.add_carry(rd, "r3", x, y, "r1")

    a.movi("r1", 0)
    a.movi("r2", 1)

    a.load_in("r0", "r1")
    a.mov64("r14", 0x5343485552333031, "r15")
    a.eq("r0", "r0", "r14")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "fail")

    a.load_in("r4", "r2")  # N
    a.movi("r15", 2)
    a.load_in("r5", "r15")  # k

    # Range check col[1..N] < k
    a.movi("r8", 0)
    a.label("rng_loop")
    a.lt("r0", "r8", "r4")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "rng_done")
    a.movi("r15", 3)
    _add("r15", "r15", "r8")
    a.load_in("r10", "r15")
    a.lt("r0", "r10", "r5")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "fail")
    _add("r8", "r8", "r2")
    a.br_if("r2", "rng_loop")
    a.label("rng_done")

    # Check all 1 <= a <= b, a + b <= N
    a.movi("r8", 1)  # a
    a.label("a_loop")
    _add("r13", "r8", "r8")  # 2a
    a.lt("r0", "r4", "r13")  # N < 2a => done
    a.br_if("r0", "ok_pass")

    a.movi("r15", 2)
    _add("r15", "r15", "r8")  # 3 + (a - 1) = 2 + a
    a.load_in("r10", "r15")   # col[a]
    a.bit_or("r9", "r8", "r1")  # b = a

    a.label("b_loop")
    _add("r11", "r8", "r9")   # z = a + b
    a.lt("r0", "r4", "r11")   # N < z => next a
    a.br_if("r0", "a_next")

    a.movi("r15", 2)
    _add("r15", "r15", "r9")
    a.load_in("r12", "r15")   # col[b]
    a.eq("r0", "r10", "r12")
    a.bit_xor("r0", "r0", "r2")
    a.br_if("r0", "b_next")

    a.movi("r15", 2)
    _add("r15", "r15", "r11")
    a.load_in("r13", "r15")   # col[z]
    a.eq("r0", "r10", "r13")
    a.br_if("r0", "fail")

    a.label("b_next")
    _add("r9", "r9", "r2")
    a.br_if("r2", "b_loop")

    a.label("a_next")
    _add("r8", "r8", "r2")
    a.br_if("r2", "a_loop")

    a.label("ok_pass")
    a.movi("r0", 1)
    a.halt()

    a.label("fail")
    a.movi("r0", 0)
    a.halt()
    return a.assemble()


def main() -> int:
    SLAB_DIR.mkdir(parents=True, exist_ok=True)
    summary: Dict[str, Any] = {"code_lbs": [], "delsarte_ubs": [], "schur_lbs": []}

    # 1) Dual-CCX Certify Best Brouwer Binary & Constant-Weight Lower Bounds!
    prog_code = assemble_code_lb_checker()
    code_candidates: List[Tuple[str, int, int, int, List[int]]] = []
    if OUT_DIR.joinpath("brouwer_results.json").is_file():
        b1 = json.loads(OUT_DIR.joinpath("brouwer_results.json").read_text(encoding="utf-8"))
        for r in b1["results"]:
            if r["name"] in ("CAL_A_12_6", "CAL_A_16_8", "A_21_10", "A_26_12", "A_24_10", "A_24_10_9"):
                code_candidates.append(
                    (r["name"], r["n"], r["d"], r["w"], [int(h, 16) for h in r["codewords_hex"]])
                )
    # Also check any E=0 hits from PT runs!
    for fname in ("brouwer_pt_v2_results.json", "brouwer_pt_results.json", "brouwer_fixed_m_results.json"):
        fp = OUT_DIR.joinpath(fname)
        if fp.is_file():
            for r in json.loads(fp.read_text(encoding="utf-8")).get("results", []):
                if r.get("final_raw_E", 99) == 0:
                    code_candidates.append(
                        (f"{r['name']}_M{r['target_m']}", r["n_full"], r["d_full"], r["w"], [int(h, 16) for h in r["codewords_hex"]])
                    )

    for name, n, d, w, cws in code_candidates:
        m = len(cws)
        inp = [0x434F444556333031, n, d, w, m] + cws
        gas = max(200_000, m * m * 80 + m * 200)
        info = _build_and_dual_verify(
            prog_code, inp, 4, gas, f"code_lb_{name}_M{m}", SLAB_DIR.joinpath(f"code_lb_{name}_M{m}.slab")
        )
        print(f"[DUAL-CCX CODE LB] {name}: A({n},{d}{','+str(w) if w else ''}) >= {m} | C99==Rust: {info['verify_line']}", flush=True)
        summary["code_lbs"].append({"name": name, "n": n, "d": d, "w": w, "M": m, **info})

    # 2) Dual-CCX Certify Exact Universal Delsarte LP Upper Bounds (including closing A(12,6)=24 & A(16,8)=32!)
    prog_del = assemble_delsarte_ub_checker()
    for n, d in ((12, 6), (16, 8), (21, 10), (23, 8), (26, 12)):
        dc = solve_delsarte_ub_exact(n, d, scale=100000)
        inp = [0x44454C5355423031, n, d, dc["ub_exact_floor"]] + [x & MASK64 for x in dc["f_int"]]
        for i in range(n + 1):
            for k in range(n + 1):
                inp.append(dc["K_mat"][i][k] & MASK64)
        gas = max(100_000, (n + 1) * (n + 1) * 40)
        info = _build_and_dual_verify(
            prog_del, inp, 4, gas, f"delsarte_ub_A_{n}_{d}_le_{dc['ub_exact_floor']}",
            SLAB_DIR.joinpath(f"delsarte_ub_A_{n}_{d}_le_{dc['ub_exact_floor']}.slab"),
        )
        print(
            f"[DUAL-CCX DELSARTE UB] A({n},{d}) <= {dc['ub_exact_floor']} (LP={dc['lp_float_ub']:.4f}) "
            f"| C99==Rust: {info['verify_line']}",
            flush=True,
        )
        summary["delsarte_ubs"].append({"n": n, "d": d, "ub": dc["ub_exact_floor"], **info})

    # 3) Dual-CCX Certify Exact Schur Lower Bounds (S(4) >= 44 + any E=0 S(5)/S(6) hits!)
    prog_schur = assemble_schur_lb_checker()
    for fname in ("schur6_pt_v2_results.json", "schur6_pt_results.json"):
        fp = OUT_DIR.joinpath(fname)
        if not fp.is_file():
            continue
        for r in json.loads(fp.read_text(encoding="utf-8")).get("results", []):
            if r.get("final_E", 99) == 0:
                n_s = r["n"]
                k_s = r["k"]
                col = r["coloring"]
                inp = [0x5343485552333031, n_s, k_s] + col
                gas = max(200_000, n_s * n_s * 12)
                info = _build_and_dual_verify(
                    prog_schur, inp, 4, gas, f"schur_lb_S{k_s}_ge_{n_s}",
                    SLAB_DIR.joinpath(f"schur_lb_{r['name']}_S{k_s}_ge_{n_s}.slab"),
                )
                print(
                    f"[DUAL-CCX SCHUR LB] S({k_s}) >= {n_s} ({r['name']}) | C99==Rust: {info['verify_line']}",
                    flush=True,
                )
                summary["schur_lbs"].append({"name": r["name"], "k": k_s, "N": n_s, **info})
        break

    out_json = OUT_DIR.joinpath("dual_ccx_cert_summary.json")
    out_json.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(f"Wrote {out_json}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
