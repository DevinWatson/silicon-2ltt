r"""Phase 3C Exact Overflow-Safe 128-Bit Smith Normal Form (SNF) & Groebner / Nullstellensatz Engine.

Spec: `spec/INFINITE_ENGINES_3C.md` §3 & `spec/SEMANTIC_ORACLE_GATE.md` §3.3.
100% Zero-Float Cert-Plane Compliant (`axiom_mask = 0x0000`, `caps = 0`, ZERO `flint`/`sympy` imports,
ZERO `mod 2^64` wraparound holes!).

Provides:
  1. Pure-integer exact unimodular Smith Normal Form solver (`compute_snf_exact_int`) producing
     `(U, U_inv, V, V_inv, S, quotients)` with `U * U_inv == I_m`, `V * V_inv == I_n`, `U * A * V == S`,
     and `s_i * q_i == s_{i+1}`.
  2. Overflow-safe 128-bit signed `SilVM-0` SNF certificate checker (`SNFV3010`) verifying
     `det(U) in {-1, 1}` (via `U * U_inv == I_m`), `det(V) in {-1, 1}` (via `V * V_inv == I_n`),
     `U * A * V == S`, and `s_i | s_{i+1}` with explicit `mul_wide` hi-word checks and magnitude bounds.
  3. Pure-integer multivariate polynomial algebra + exact rational cofactor Buchberger engine
     producing exact integer-cleared Hilbert Nullstellensatz (`sum q_k f_k == c != 0`) and ideal
     membership (`sum q_k f_k == D * g`, `D >= 1`) certificates.
  4. Overflow-safe 128-bit signed `SilVM-0` Groebner / Nullstellensatz checker (`GROEBV31`) checking
     exact coefficient-by-coefficient polynomial identity in a sparse 128-bit accumulator table.
  5. Live negative exploit tests (forged `det`, forged `U*A*V`, non-divisible `s_i`, `2^32` wraparound,
     forged Nullstellensatz constant `c=0` & `2^32` poly wraparound) + Ring-2 opposite-CCX `.slab` slabs!
"""

from __future__ import annotations

import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from units import silvm_asm as S  # noqa: E402
from units.infinite import (  # noqa: E402
    MAGIC_GROEB,
    MAGIC_SNF,
    MASK64,
    build_and_verify_silvm_slab,
    emit_check_signed_bound,
    emit_load_mem_const,
    emit_smul64_to_128,
    emit_store_mem_const,
    i64_to_u64,
)

SNF_MAX_DIM: int = 16
SNF_ENTRY_BOUND: int = 1 << 40    # |U|,|U_inv|,|A|,|V|,|V_inv|,|S|,|Q| <= 2^40 (admits 2^32 exploit test!)
SNF_T_BOUND: int = 1 << 60        # |T[i,j]| = |(U*A)[i,j]| <= 2^60 => |T*V| <= 16 * 2^100 << 2^126
SNF_MEM_WORDS: int = 320

GROEB_MODE_NULLSTELLENSATZ: int = 1
GROEB_MODE_IDEAL_MEMBER: int = 2
GROEB_MAX_VARS: int = 8
GROEB_MAX_POLYS: int = 16
GROEB_MAX_TABLE: int = 256
GROEB_COEFF_BOUND: int = 1 << 40
GROEB_MONOM_INVALID_MASK: int = 0xE0E0E0E0E0E0E0E0  # each var exponent byte MUST be in 0..31!
GROEB_MEM_WORDS: int = 832


# ---------------------------------------------------------------------------
# Pure-Integer Exact Smith Normal Form Solver (`U * A * V == S`)
# ---------------------------------------------------------------------------

def _mat_eye(n: int) -> List[List[int]]:
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def _mat_mul(a: Sequence[Sequence[int]], b: Sequence[Sequence[int]]) -> List[List[int]]:
    m = len(a)
    k_dim = len(b)
    n = len(b[0])
    out = [[0] * n for _ in range(m)]
    for i in range(m):
        for k in range(k_dim):
            aik = a[i][k]
            if aik == 0:
                continue
            for j in range(n):
                out[i][j] += aik * b[k][j]
    return out


def compute_snf_exact_int(mat_a: Sequence[Sequence[int]]) -> Dict[str, Any]:
    """Compute exact unimodular Smith Normal Form `(U, U_inv, V, V_inv, S, quotients)` over `Z`."""
    m = len(mat_a)
    n = len(mat_a[0])
    assert 1 <= m <= SNF_MAX_DIM and 1 <= n <= SNF_MAX_DIM

    S_mat = [list(row) for row in mat_a]
    U = _mat_eye(m)
    U_inv = _mat_eye(m)
    V = _mat_eye(n)
    V_inv = _mat_eye(n)

    def swap_rows(r1: int, r2: int) -> None:
        if r1 == r2:
            return
        S_mat[r1], S_mat[r2] = S_mat[r2], S_mat[r1]
        U[r1], U[r2] = U[r2], U[r1]
        for i in range(m):
            U_inv[i][r1], U_inv[i][r2] = U_inv[i][r2], U_inv[i][r1]

    def swap_cols(c1: int, c2: int) -> None:
        if c1 == c2:
            return
        for i in range(m):
            S_mat[i][c1], S_mat[i][c2] = S_mat[i][c2], S_mat[i][c1]
        for i in range(n):
            V[i][c1], V[i][c2] = V[i][c2], V[i][c1]
        V_inv[c1], V_inv[c2] = V_inv[c2], V_inv[c1]

    def neg_row(r: int) -> None:
        for j in range(n):
            S_mat[r][j] = -S_mat[r][j]
        for j in range(m):
            U[r][j] = -U[r][j]
        for i in range(m):
            U_inv[i][r] = -U_inv[i][r]

    def add_row(dst: int, src: int, q: int) -> None:
        # Row_dst += q * Row_src  =>  U_dst += q * U_src;  U_inv[:, src] -= q * U_inv[:, dst]
        if q == 0:
            return
        for j in range(n):
            S_mat[dst][j] += q * S_mat[src][j]
        for j in range(m):
            U[dst][j] += q * U[src][j]
        for i in range(m):
            U_inv[i][src] -= q * U_inv[i][dst]

    def add_col(dst: int, src: int, q: int) -> None:
        # Col_dst += q * Col_src  =>  V[:, dst] += q * V[:, src];  V_inv[src, :] -= q * V_inv[dst, :]
        if q == 0:
            return
        for i in range(m):
            S_mat[i][dst] += q * S_mat[i][src]
        for i in range(n):
            V[i][dst] += q * V[i][src]
        for j in range(n):
            V_inv[src][j] -= q * V_inv[dst][j]

    r_dim = min(m, n)
    for k in range(r_dim):
        while True:
            # Find smallest nonzero |S_mat[i][j]| in submatrix i>=k, j>=k
            best_pos: Optional[Tuple[int, int]] = None
            best_abs = -1
            for i in range(k, m):
                for j in range(k, n):
                    val = S_mat[i][j]
                    if val != 0:
                        av = -val if val < 0 else val
                        if best_abs == -1 or av < best_abs:
                            best_abs = av
                            best_pos = (i, j)
            if best_pos is None:
                break
            swap_rows(k, best_pos[0])
            swap_cols(k, best_pos[1])
            if S_mat[k][k] < 0:
                neg_row(k)

            piv = S_mat[k][k]
            reduced = False
            for i in range(k + 1, m):
                if S_mat[i][k] != 0:
                    q = S_mat[i][k] // piv
                    add_row(i, k, -q)
                    if S_mat[i][k] != 0:
                        reduced = True
            if reduced:
                continue

            for j in range(k + 1, n):
                if S_mat[k][j] != 0:
                    q = S_mat[k][j] // piv
                    add_col(j, k, -q)
                    if S_mat[k][j] != 0:
                        reduced = True
            if reduced:
                continue

            # Check divisibility of all remaining submatrix entries by S_mat[k][k]
            bad_ij: Optional[Tuple[int, int]] = None
            for i in range(k + 1, m):
                for j in range(k + 1, n):
                    if S_mat[i][j] % piv != 0:
                        bad_ij = (i, j)
                        break
                if bad_ij is not None:
                    break
            if bad_ij is not None:
                add_row(k, bad_ij[0], 1)
                continue
            break

    diag = [S_mat[i][i] for i in range(r_dim)]
    quots: List[int] = []
    for i in range(r_dim - 1):
        if diag[i] == 0:
            assert diag[i + 1] == 0
            quots.append(0)
        else:
            assert diag[i + 1] % diag[i] == 0
            quots.append(diag[i + 1] // diag[i])

    # Self-verify all identities in Python big-int
    assert _mat_mul(U, U_inv) == _mat_eye(m)
    assert _mat_mul(V, V_inv) == _mat_eye(n)
    assert _mat_mul(_mat_mul(U, mat_a), V) == S_mat

    return {
        "m": m,
        "n": n,
        "A": [list(row) for row in mat_a],
        "U": U,
        "U_inv": U_inv,
        "V": V,
        "V_inv": V_inv,
        "S": S_mat,
        "diag": diag,
        "quotients": quots,
    }


def encode_snf_slice(
    m: int,
    n: int,
    U: Sequence[Sequence[int]],
    U_inv: Sequence[Sequence[int]],
    A: Sequence[Sequence[int]],
    V: Sequence[Sequence[int]],
    V_inv: Sequence[Sequence[int]],
    S_mat: Sequence[Sequence[int]],
    quotients: Sequence[int],
) -> Tuple[int, ...]:
    """Encode `SNFV3010` WordSlice: `[MAGIC_SNF, m, n, U, U_inv, A, V, V_inv, S, quotients]`."""
    words: List[int] = [MAGIC_SNF, m, n]
    for mat in (U, U_inv, A, V, V_inv, S_mat):
        for row in mat:
            for val in row:
                words.append(i64_to_u64(val))
    for q in quotients:
        words.append(i64_to_u64(q))
    return tuple(words)


def assemble_snf_checker() -> Tuple[int, ...]:
    """Assemble overflow-safe 128-bit signed `SilVM-0` SNF certificate checker (`SNFV3010`).

    Verifies:
      1. `1 <= m, n <= 16` and exact `len_in == 3 + 2*m*m + 2*m*n + 2*n*n + (min(m,n) - 1)`.
      2. Explicit signed magnitude bound `|x| <= 2^40` on every entry of `U, U_inv, A, V, V_inv, S, Q`.
      3. `U * U_inv == I_m` in exact signed 128-bit (`det(U) in {-1, +1}`!).
      4. `V * V_inv == I_n` in exact signed 128-bit (`det(V) in {-1, +1}`!).
      5. `T = U * A` in exact signed 128-bit (asserting exact fit `|T[i,j]| <= 2^60`).
      6. `T * V == S` in exact signed 128-bit, with `S[i, j] == 0` for `i != j` and `S[i, i] >= 0`.
      7. Divisibility chain `s_i * q_i == s_{i+1}` (with `mul_wide` `hi == 0`, and `s_i == 0 => s_{i+1} == 0`).
    """
    a = S.SilVMAssembler()
    # Memory map:
    #   0: m, 1: n, 2: r = min(m, n)
    #   3: off_U, 4: off_Ui, 5: off_A, 6: off_V, 7: off_Vi, 8: off_S, 9: off_Q
    #   10: i, 11: j, 12: k, 13: acc_lo, 14: acc_hi
    #   16..271: T[0..m*n-1] (up to 256 words)
    M_M, M_N, M_R = 0, 1, 2
    M_OU, M_OUI, M_OA, M_OV, M_OVI, M_OS, M_OQ = 3, 4, 5, 6, 7, 8, 9
    M_I, M_J, M_K, M_ALO, M_AHI = 10, 11, 12, 13, 14
    M_T = 16

    a.movi("r15", 0)

    # Validate len_in >= 3 and magic
    a.len_in("r1")
    a.movi("r2", 3)
    a.lt("r3", "r1", "r2")
    a.br_if("r3", "reject")

    a.movi("r14", 0)
    a.load_in("r1", "r14")
    a.mov64("r2", MAGIC_SNF, "r3")
    a.eq("r1", "r1", "r2")
    a.movi("r2", 1)
    a.bit_xor("r1", "r1", "r2")
    a.br_if("r1", "reject")

    # Load m, n in [1..16]
    a.movi("r14", 1)
    a.load_in("r1", "r14")  # m
    a.movi("r14", 2)
    a.load_in("r2", "r14")  # n
    for dr in ("r1", "r2"):
        a.eq("r3", dr, "r15")
        a.br_if("r3", "reject")
        a.movi("r4", SNF_MAX_DIM + 1)
        a.lt("r3", dr, "r4")
        a.movi("r4", 1)
        a.bit_xor("r3", "r3", "r4")
        a.br_if("r3", "reject")
    emit_store_mem_const(a, M_M, "r1", "r14")
    emit_store_mem_const(a, M_N, "r2", "r14")
    a.lt("r3", "r1", "r2")
    a.cmov("r4", "r3", "r1", "r2")  # r = min(m, n)
    emit_store_mem_const(a, M_R, "r4", "r14")

    # Compute exact offsets and check exact len_in
    a.mul_wide("r5", "r9", "r1", "r1")  # m*m
    a.mul_wide("r6", "r9", "r1", "r2")  # m*n
    a.mul_wide("r7", "r9", "r2", "r2")  # n*n
    a.movi("r8", 3)
    emit_store_mem_const(a, M_OU, "r8", "r14")
    a.add_carry("r8", "r9", "r8", "r5", "r15")
    emit_store_mem_const(a, M_OUI, "r8", "r14")
    a.add_carry("r8", "r9", "r8", "r5", "r15")
    emit_store_mem_const(a, M_OA, "r8", "r14")
    a.add_carry("r8", "r9", "r8", "r6", "r15")
    emit_store_mem_const(a, M_OV, "r8", "r14")
    a.add_carry("r8", "r9", "r8", "r7", "r15")
    emit_store_mem_const(a, M_OVI, "r8", "r14")
    a.add_carry("r8", "r9", "r8", "r7", "r15")
    emit_store_mem_const(a, M_OS, "r8", "r14")
    a.add_carry("r8", "r9", "r8", "r6", "r15")
    emit_store_mem_const(a, M_OQ, "r8", "r14")
    a.movi("r9", 1)
    a.sub_borrow("r10", "r11", "r4", "r9", "r15")  # r - 1
    a.add_carry("r8", "r11", "r8", "r10", "r15")
    a.len_in("r11")
    a.eq("r8", "r8", "r11")
    a.bit_xor("r8", "r8", "r9")
    a.br_if("r8", "reject")

    # Validate |inp[idx]| <= 2^40 for EVERY matrix & quotient word idx in [3..len_in-1]
    a.movi("r8", 3)
    a.len_in("r9")
    a.label("bnd_loop")
    a.eq("r10", "r8", "r9")
    a.br_if("r10", "after_bnd")
    a.load_in("r1", "r8")
    emit_check_signed_bound(a, "r1", SNF_ENTRY_BOUND, "r2", "r3", "r4", "r15", "reject")
    a.movi("r2", 1)
    a.add_carry("r8", "r10", "r8", "r2", "r15")
    a.br_if("r2", "bnd_loop")

    # Reusable helper to emit exact 128-bit matmul checks (U*U_inv == I_m, V*V_inv == I_n)
    def emit_check_unimodular(tag: str, dim_mem: int, off_left: int, off_right: int) -> None:
        emit_store_mem_const(a, M_I, "r15", "r14")
        a.label(f"{tag}_i")
        emit_load_mem_const(a, "r1", M_I, "r14")
        emit_load_mem_const(a, "r2", dim_mem, "r14")
        a.eq("r3", "r1", "r2")
        a.br_if("r3", f"{tag}_done")
        emit_store_mem_const(a, M_J, "r15", "r14")
        a.label(f"{tag}_j")
        emit_load_mem_const(a, "r1", M_J, "r14")
        emit_load_mem_const(a, "r2", dim_mem, "r14")
        a.eq("r3", "r1", "r2")
        a.br_if("r3", f"{tag}_next_i")
        emit_store_mem_const(a, M_ALO, "r15", "r14")
        emit_store_mem_const(a, M_AHI, "r15", "r14")
        emit_store_mem_const(a, M_K, "r15", "r14")
        a.label(f"{tag}_k")
        emit_load_mem_const(a, "r3", M_K, "r14")
        emit_load_mem_const(a, "r2", dim_mem, "r14")
        a.eq("r4", "r3", "r2")
        a.br_if("r4", f"{tag}_chk_ij")
        emit_load_mem_const(a, "r1", M_I, "r14")
        emit_load_mem_const(a, "r4", off_left, "r14")
        a.mul_wide("r5", "r6", "r1", "r2")
        a.add_carry("r5", "r6", "r5", "r3", "r15")
        a.add_carry("r5", "r6", "r5", "r4", "r15")
        a.load_in("r6", "r5")  # L[i, k]
        emit_load_mem_const(a, "r1", M_J, "r14")
        emit_load_mem_const(a, "r4", off_right, "r14")
        a.mul_wide("r5", "r7", "r3", "r2")
        a.add_carry("r5", "r7", "r5", "r1", "r15")
        a.add_carry("r5", "r7", "r5", "r4", "r15")
        a.load_in("r7", "r5")  # R[k, j]
        emit_smul64_to_128(a, "r6", "r7", "r8", "r9", "r1", "r2", "r4", "r5", "r15")
        emit_load_mem_const(a, "r1", M_ALO, "r14")
        emit_load_mem_const(a, "r2", M_AHI, "r14")
        a.add_carry("r1", "r4", "r1", "r8", "r15")
        a.add_carry("r2", "r5", "r2", "r9", "r4")
        emit_store_mem_const(a, M_ALO, "r1", "r14")
        emit_store_mem_const(a, M_AHI, "r2", "r14")
        a.movi("r4", 1)
        a.add_carry("r3", "r5", "r3", "r4", "r15")
        emit_store_mem_const(a, M_K, "r3", "r14")
        a.br_if("r4", f"{tag}_k")

        a.label(f"{tag}_chk_ij")
        emit_load_mem_const(a, "r1", M_I, "r14")
        emit_load_mem_const(a, "r2", M_J, "r14")
        a.eq("r3", "r1", "r2")  # expected_lo = (i == j) ? 1 : 0
        emit_load_mem_const(a, "r4", M_ALO, "r14")
        emit_load_mem_const(a, "r5", M_AHI, "r14")
        a.br_if("r5", "reject")  # acc_hi MUST be 0 (blocks 2^32 wraparound!)
        a.eq("r4", "r4", "r3")
        a.movi("r6", 1)
        a.bit_xor("r4", "r4", "r6")
        a.br_if("r4", "reject")

        a.add_carry("r2", "r7", "r2", "r6", "r15")
        emit_store_mem_const(a, M_J, "r2", "r14")
        a.br_if("r6", f"{tag}_j")

        a.label(f"{tag}_next_i")
        emit_load_mem_const(a, "r1", M_I, "r14")
        a.movi("r6", 1)
        a.add_carry("r1", "r7", "r1", "r6", "r15")
        emit_store_mem_const(a, M_I, "r1", "r14")
        a.br_if("r6", f"{tag}_i")
        a.label(f"{tag}_done")

    a.label("after_bnd")
    emit_check_unimodular("uni_u", M_M, M_OU, M_OUI)
    emit_check_unimodular("uni_v", M_N, M_OV, M_OVI)

    # 3. Compute T = U * A in exact signed 128-bit -> store in mem[M_T + i*n + j] after exact i64 fit check!
    emit_store_mem_const(a, M_I, "r15", "r14")
    a.label("ua_i")
    emit_load_mem_const(a, "r1", M_I, "r14")
    emit_load_mem_const(a, "r2", M_M, "r14")
    a.eq("r3", "r1", "r2")
    a.br_if("r3", "ua_done")
    emit_store_mem_const(a, M_J, "r15", "r14")
    a.label("ua_j")
    emit_load_mem_const(a, "r1", M_J, "r14")
    emit_load_mem_const(a, "r2", M_N, "r14")
    a.eq("r3", "r1", "r2")
    a.br_if("r3", "ua_next_i")
    emit_store_mem_const(a, M_ALO, "r15", "r14")
    emit_store_mem_const(a, M_AHI, "r15", "r14")
    emit_store_mem_const(a, M_K, "r15", "r14")
    a.label("ua_k")
    emit_load_mem_const(a, "r3", M_K, "r14")
    emit_load_mem_const(a, "r2", M_M, "r14")
    a.eq("r4", "r3", "r2")
    a.br_if("r4", "ua_store")
    emit_load_mem_const(a, "r1", M_I, "r14")
    emit_load_mem_const(a, "r4", M_OU, "r14")
    a.mul_wide("r5", "r6", "r1", "r2")
    a.add_carry("r5", "r6", "r5", "r3", "r15")
    a.add_carry("r5", "r6", "r5", "r4", "r15")
    a.load_in("r6", "r5")  # U[i, k]
    emit_load_mem_const(a, "r1", M_J, "r14")
    emit_load_mem_const(a, "r2", M_N, "r14")
    emit_load_mem_const(a, "r4", M_OA, "r14")
    a.mul_wide("r5", "r7", "r3", "r2")
    a.add_carry("r5", "r7", "r5", "r1", "r15")
    a.add_carry("r5", "r7", "r5", "r4", "r15")
    a.load_in("r7", "r5")  # A[k, j]
    emit_smul64_to_128(a, "r6", "r7", "r8", "r9", "r1", "r2", "r4", "r5", "r15")
    emit_load_mem_const(a, "r1", M_ALO, "r14")
    emit_load_mem_const(a, "r2", M_AHI, "r14")
    a.add_carry("r1", "r4", "r1", "r8", "r15")
    a.add_carry("r2", "r5", "r2", "r9", "r4")
    emit_store_mem_const(a, M_ALO, "r1", "r14")
    emit_store_mem_const(a, M_AHI, "r2", "r14")
    a.movi("r4", 1)
    a.add_carry("r3", "r5", "r3", "r4", "r15")
    emit_store_mem_const(a, M_K, "r3", "r14")
    a.br_if("r4", "ua_k")

    a.label("ua_store")
    # Assert exact i64 sign-extension: acc_hi == (acc_lo >> 63 ? 0xFFFF...FFFF : 0) AND |acc_lo| <= 2^60
    emit_load_mem_const(a, "r1", M_ALO, "r14")
    emit_load_mem_const(a, "r2", M_AHI, "r14")
    a.movi("r3", 63)
    a.shr("r4", "r1", "r3")
    a.sub_borrow("r4", "r5", "r15", "r4", "r15")  # expected_hi
    a.eq("r4", "r4", "r2")
    a.movi("r5", 1)
    a.bit_xor("r4", "r4", "r5")
    a.br_if("r4", "reject")
    emit_check_signed_bound(a, "r1", SNF_T_BOUND, "r2", "r3", "r4", "r15", "reject")
    emit_load_mem_const(a, "r2", M_I, "r14")
    emit_load_mem_const(a, "r3", M_N, "r14")
    emit_load_mem_const(a, "r4", M_J, "r14")
    a.mul_wide("r5", "r6", "r2", "r3")
    a.add_carry("r5", "r6", "r5", "r4", "r15")
    a.movi("r6", M_T)
    a.add_carry("r14", "r7", "r5", "r6", "r15")
    a.store_mem("r14", "r1")
    a.movi("r6", 1)
    a.add_carry("r4", "r7", "r4", "r6", "r15")
    emit_store_mem_const(a, M_J, "r4", "r14")
    a.br_if("r6", "ua_j")

    a.label("ua_next_i")
    emit_load_mem_const(a, "r1", M_I, "r14")
    a.movi("r6", 1)
    a.add_carry("r1", "r7", "r1", "r6", "r15")
    emit_store_mem_const(a, M_I, "r1", "r14")
    a.br_if("r6", "ua_i")

    # 4. Check T * V == S in exact signed 128-bit AND S is non-negative diagonal!
    a.label("ua_done")
    emit_store_mem_const(a, M_I, "r15", "r14")
    a.label("tv_i")
    emit_load_mem_const(a, "r1", M_I, "r14")
    emit_load_mem_const(a, "r2", M_M, "r14")
    a.eq("r3", "r1", "r2")
    a.br_if("r3", "tv_done")
    emit_store_mem_const(a, M_J, "r15", "r14")
    a.label("tv_j")
    emit_load_mem_const(a, "r1", M_J, "r14")
    emit_load_mem_const(a, "r2", M_N, "r14")
    a.eq("r3", "r1", "r2")
    a.br_if("r3", "tv_next_i")
    emit_store_mem_const(a, M_ALO, "r15", "r14")
    emit_store_mem_const(a, M_AHI, "r15", "r14")
    emit_store_mem_const(a, M_K, "r15", "r14")
    a.label("tv_k")
    emit_load_mem_const(a, "r3", M_K, "r14")
    emit_load_mem_const(a, "r2", M_N, "r14")
    a.eq("r4", "r3", "r2")
    a.br_if("r4", "tv_chk")
    emit_load_mem_const(a, "r1", M_I, "r14")
    a.mul_wide("r5", "r6", "r1", "r2")
    a.add_carry("r5", "r6", "r5", "r3", "r15")
    a.movi("r6", M_T)
    a.add_carry("r14", "r7", "r5", "r6", "r15")
    a.load_mem("r6", "r14")  # T[i, k]
    emit_load_mem_const(a, "r1", M_J, "r14")
    emit_load_mem_const(a, "r4", M_OV, "r14")
    a.mul_wide("r5", "r7", "r3", "r2")
    a.add_carry("r5", "r7", "r5", "r1", "r15")
    a.add_carry("r5", "r7", "r5", "r4", "r15")
    a.load_in("r7", "r5")   # V[k, j]
    emit_smul64_to_128(a, "r6", "r7", "r8", "r9", "r1", "r2", "r4", "r5", "r15")
    emit_load_mem_const(a, "r1", M_ALO, "r14")
    emit_load_mem_const(a, "r2", M_AHI, "r14")
    a.add_carry("r1", "r4", "r1", "r8", "r15")
    a.add_carry("r2", "r5", "r2", "r9", "r4")
    emit_store_mem_const(a, M_ALO, "r1", "r14")
    emit_store_mem_const(a, M_AHI, "r2", "r14")
    a.movi("r4", 1)
    a.add_carry("r3", "r5", "r3", "r4", "r15")
    emit_store_mem_const(a, M_K, "r3", "r14")
    a.br_if("r4", "tv_k")

    a.label("tv_chk")
    emit_load_mem_const(a, "r1", M_I, "r14")
    emit_load_mem_const(a, "r2", M_J, "r14")
    emit_load_mem_const(a, "r3", M_N, "r14")
    emit_load_mem_const(a, "r4", M_OS, "r14")
    a.mul_wide("r5", "r6", "r1", "r3")
    a.add_carry("r5", "r6", "r5", "r2", "r15")
    a.add_carry("r5", "r6", "r5", "r4", "r15")
    a.load_in("r6", "r5")  # S[i, j]
    # S[i, j] MUST be non-negative (bit 63 == 0), and 0 if i != j!
    a.movi("r7", 63)
    a.shr("r8", "r6", "r7")
    a.br_if("r8", "reject")
    a.eq("r8", "r1", "r2")  # 1 if diag
    a.cmov("r9", "r8", "r6", "r15")  # expected value = diag ? S[i,i] : 0
    a.eq("r8", "r6", "r9")
    a.movi("r7", 1)
    a.bit_xor("r8", "r8", "r7")
    a.br_if("r8", "reject")
    emit_load_mem_const(a, "r4", M_ALO, "r14")
    emit_load_mem_const(a, "r5", M_AHI, "r14")
    a.br_if("r5", "reject")  # acc_hi MUST be 0 (since S[i, j] >= 0!)
    a.eq("r4", "r4", "r6")
    a.bit_xor("r4", "r4", "r7")
    a.br_if("r4", "reject")

    a.add_carry("r2", "r8", "r2", "r7", "r15")
    emit_store_mem_const(a, M_J, "r2", "r14")
    a.br_if("r7", "tv_j")

    a.label("tv_next_i")
    emit_load_mem_const(a, "r1", M_I, "r14")
    a.movi("r7", 1)
    a.add_carry("r1", "r8", "r1", "r7", "r15")
    emit_store_mem_const(a, M_I, "r1", "r14")
    a.br_if("r7", "tv_i")

    # 5. Divisibility chain s_i | s_{i+1} for i = 0 .. r - 2 (with mul_wide hi == 0!)
    a.label("tv_done")
    emit_load_mem_const(a, "r1", M_R, "r14")
    a.movi("r2", 1)
    a.sub_borrow("r1", "r3", "r1", "r2", "r15")  # r - 1
    a.movi("r4", 0)  # i = 0
    a.label("div_loop")
    a.eq("r3", "r4", "r1")
    a.br_if("r3", "accept")
    emit_load_mem_const(a, "r5", M_N, "r14")
    emit_load_mem_const(a, "r6", M_OS, "r14")
    # s_i = S[i, i] at off_S + i*(n+1)
    a.movi("r2", 1)
    a.add_carry("r7", "r8", "r5", "r2", "r15")  # n + 1
    a.mul_wide("r8", "r9", "r4", "r7")
    a.add_carry("r8", "r9", "r8", "r6", "r15")
    a.load_in("r9", "r8")   # s_i
    a.add_carry("r8", "r10", "r8", "r7", "r15")
    a.load_in("r10", "r8")  # s_{i+1}
    emit_load_mem_const(a, "r6", M_OQ, "r14")
    a.add_carry("r8", "r11", "r6", "r4", "r15")
    a.load_in("r11", "r8")  # q_i
    # q_i MUST be non-negative
    a.movi("r6", 63)
    a.shr("r12", "r11", "r6")
    a.br_if("r12", "reject")
    # If s_i == 0: MUST have s_{i+1} == 0 AND q_i == 0!
    a.eq("r12", "r9", "r15")
    a.br_if("r12", "div_zero_case")
    # s_i > 0: mul_wide(s_i, q_i) == (s_{i+1}, 0)
    a.mul_wide("r12", "r13", "r9", "r11")
    a.br_if("r13", "reject")
    a.eq("r12", "r12", "r10")
    a.bit_xor("r12", "r12", "r2")
    a.br_if("r12", "reject")
    a.br_if("r2", "div_next")

    a.label("div_zero_case")
    a.bit_or("r12", "r10", "r11")
    a.br_if("r12", "reject")

    a.label("div_next")
    a.add_carry("r4", "r12", "r4", "r2", "r15")
    a.br_if("r2", "div_loop")

    a.label("accept")
    a.movi("r0", 1)
    a.halt()

    a.label("reject")
    a.movi("r0", 0)
    a.halt()
    return a.assemble()


# ---------------------------------------------------------------------------
# Pure-Integer Multivariate Polynomial & Groebner / Nullstellensatz Certificates
# ---------------------------------------------------------------------------

PolyZ = Dict[int, int]  # packed_monomial_u64 -> nonzero integer coeff


def pack_monomial(exps: Sequence[int]) -> int:
    """Pack up to 8 variable exponents (`0 <= e_v <= 31`) into 1 byte/variable of a u64."""
    assert len(exps) <= GROEB_MAX_VARS
    w = 0
    for idx, e in enumerate(exps):
        if not (0 <= e <= 31):
            raise ValueError(f"Monomial exponent {e} out of 0..31 range at var {idx}")
        w |= int(e) << (idx << 3)
    return w


def unpack_monomial(w: int, num_vars: int) -> Tuple[int, ...]:
    return tuple((w >> (idx << 3)) & 0xFF for idx in range(num_vars))


def poly_add(p: PolyZ, q: PolyZ) -> PolyZ:
    out = dict(p)
    for m, c in q.items():
        nv = out.get(m, 0) + c
        if nv == 0:
            out.pop(m, None)
        else:
            out[m] = nv
    return out


def poly_mul(p: PolyZ, q: PolyZ) -> PolyZ:
    out: PolyZ = {}
    for mp, cp in p.items():
        for mq, cq in q.items():
            m = mp + mq
            nv = out.get(m, 0) + cp * cq
            if nv == 0:
                out.pop(m, None)
            else:
                out[m] = nv
    return out


def poly_scale(p: PolyZ, s: int) -> PolyZ:
    if s == 0:
        return {}
    return {m: c * s for m, c in p.items()}


def _gcd_int(a: int, b: int) -> int:
    a = -a if a < 0 else a
    b = -b if b < 0 else b
    while b:
        a, b = b, a % b
    return a


def _lcm_int(a: int, b: int) -> int:
    if a == 0 or b == 0:
        return 0
    return (a // _gcd_int(a, b)) * b


def _poly_terms_sorted(p: PolyZ) -> List[Tuple[int, int]]:
    return sorted(((m, c) for m, c in p.items() if c != 0), key=lambda kv: kv[0])


def verify_groebner_identity_py(
    polys_f: Sequence[PolyZ],
    polys_q: Sequence[PolyZ],
    target_g: PolyZ,
    denom_d: int,
) -> bool:
    """Exact pure-integer check of `sum_k Q_k * F_k == denom_d * target_g`."""
    assert len(polys_f) == len(polys_q) and denom_d >= 1
    acc: PolyZ = {}
    for fk, qk in zip(polys_f, polys_q):
        acc = poly_add(acc, poly_mul(qk, fk))
    return acc == poly_scale(target_g, denom_d)


def compute_buchberger_cofactor_cert(
    polys_f: Sequence[PolyZ],
    target_g: PolyZ,
    num_vars: int,
    *,
    max_s_steps: int = 128,
) -> Optional[Tuple[List[PolyZ], int]]:
    """Pure-integer exact-rational Buchberger Groebner basis with cofactor tracking (ZERO floats!).

    Computes integer cofactors `Q_0..Q_{M-1}` and integer `D >= 1` such that
    `sum_k Q_k * F_k == D * target_g` whenever `target_g` lies in `<F_0..F_{M-1}>` over `Q[x]`.
    """
    m_orig = len(polys_f)

    def _lm_deglex(p: PolyZ) -> Tuple[int, Tuple[int, ...]]:
        best_m = -1
        best_key: Tuple[int, ...] = ()
        for m in p:
            ev = unpack_monomial(m, num_vars)
            key = (sum(ev),) + ev
            if best_m == -1 or key > best_key:
                best_m = m
                best_key = key
        return (best_m, best_key)

    def _can_div(a_ev: Tuple[int, ...], b_ev: Tuple[int, ...]) -> bool:
        return all(a_ev[i] >= b_ev[i] for i in range(num_vars))

    def _sub_ev(a_ev: Tuple[int, ...], b_ev: Tuple[int, ...]) -> int:
        return pack_monomial([a_ev[i] - b_ev[i] for i in range(num_vars)])

    def _lcm_ev(a_ev: Tuple[int, ...], b_ev: Tuple[int, ...]) -> Tuple[int, ...]:
        return tuple(a_ev[i] if a_ev[i] >= b_ev[i] else b_ev[i] for i in range(num_vars))

    def _normalize_primitive(p: PolyZ, cofs: List[PolyZ], scale_d: int) -> Tuple[PolyZ, List[PolyZ], int]:
        g = scale_d
        for c in p.values():
            g = _gcd_int(g, c)
        for cf in cofs:
            for c in cf.values():
                g = _gcd_int(g, c)
        if g > 1:
            p = {m: c // g for m, c in p.items()}
            cofs = [{m: c // g for m, c in cf.items()} for cf in cofs]
            scale_d //= g
        return (p, cofs, scale_d)

    # Basis entries: (poly_p, cofs[0..m_orig-1]) satisfying sum_i cofs[i]*F[i] == poly_p
    basis: List[Tuple[PolyZ, List[PolyZ]]] = []
    for idx, fk in enumerate(polys_f):
        if fk:
            cofs: List[PolyZ] = [{} for _ in range(m_orig)]
            cofs[idx] = {0: 1}
            basis.append((dict(fk), cofs))

    def _reduce_with_cofs(
        p: PolyZ,
        p_cofs: List[PolyZ],
        cur_scale: int,
    ) -> Tuple[PolyZ, List[PolyZ], int]:
        rem: PolyZ = {}
        cur = dict(p)
        cofs = [dict(cf) for cf in p_cofs]
        scale = cur_scale
        while cur:
            lm, _ = _lm_deglex(cur)
            lm_ev = unpack_monomial(lm, num_vars)
            lc = cur[lm]
            reduced = False
            for bp, bcofs in basis:
                blm, _ = _lm_deglex(bp)
                blm_ev = unpack_monomial(blm, num_vars)
                if _can_div(lm_ev, blm_ev):
                    blc = bp[blm]
                    g = _gcd_int(lc, blc)
                    mul_cur = abs(blc) // g
                    mul_b = (lc // g) * (1 if blc > 0 else -1)
                    q_mon = _sub_ev(lm_ev, blm_ev)
                    # cur = mul_cur * cur - mul_b * x^{q_mon} * bp
                    cur = poly_add(poly_scale(cur, mul_cur), poly_mul({q_mon: -mul_b}, bp))
                    rem = poly_scale(rem, mul_cur)
                    scale *= mul_cur
                    for i in range(m_orig):
                        cofs[i] = poly_add(poly_scale(cofs[i], mul_cur), poly_mul({q_mon: -mul_b}, bcofs[i]))
                    reduced = True
                    break
            if not reduced:
                rem[lm] = rem.get(lm, 0) + lc
                del cur[lm]
        return _normalize_primitive(rem, cofs, scale)

    pairs: List[Tuple[int, int]] = [(i, j) for i in range(len(basis)) for j in range(i + 1, len(basis))]
    steps = 0
    while pairs and steps < max_s_steps:
        steps += 1
        i, j = pairs.pop(0)
        pi, ci = basis[i]
        pj, cj = basis[j]
        lmi, _ = _lm_deglex(pi)
        lmj, _ = _lm_deglex(pj)
        evi = unpack_monomial(lmi, num_vars)
        evj = unpack_monomial(lmj, num_vars)
        l_ev = _lcm_ev(evi, evj)
        if any(e > 15 for e in l_ev):
            continue
        mi = _sub_ev(l_ev, evi)
        mj = _sub_ev(l_ev, evj)
        lci, lcj = pi[lmi], pj[lmj]
        g = _gcd_int(lci, lcj)
        si = lcj // g
        sj = lci // g
        spoly = poly_add(poly_mul({mi: si}, pi), poly_mul({mj: -sj}, pj))
        scofs = [poly_add(poly_mul({mi: si}, ci[k]), poly_mul({mj: -sj}, cj[k])) for k in range(m_orig)]
        rem, rcofs, _ = _reduce_with_cofs(spoly, scofs, 1)
        if rem:
            # Keep basis degrees small
            if any(any(e > 15 for e in unpack_monomial(m, num_vars)) for m in rem):
                continue
            new_idx = len(basis)
            basis.append((rem, rcofs))
            for k in range(new_idx):
                pairs.append((k, new_idx))
            if 0 in rem and len(rem) == 1:
                break

    # Reduce target_g modulo basis: we track `scale * target_g - sum_k neg_cofs[k] * F[k] == rem`
    rem_g, neg_cofs, scale_d = _reduce_with_cofs(target_g, [{} for _ in range(m_orig)], 1)
    if rem_g:
        return None
    # Since `0 == scale_d * target_g + sum_k neg_cofs[k] * F[k]`, negate cofs to get `sum Q_k F_k == D * target_g`!
    final_q = [poly_scale(cf, -1) for cf in neg_cofs]
    if scale_d < 0:
        scale_d = -scale_d
        final_q = [poly_scale(cf, -1) for cf in final_q]
    assert verify_groebner_identity_py(polys_f, final_q, target_g, scale_d)
    return (final_q, scale_d)


def encode_groebner_slice(
    mode: int,
    num_vars: int,
    denom_d: int,
    target_g: PolyZ,
    polys_f: Sequence[PolyZ],
    polys_q: Sequence[PolyZ],
) -> Tuple[int, ...]:
    """Encode `GROEBV31` WordSlice for overflow-safe 128-bit `SilVM-0` verification."""
    assert len(polys_f) == len(polys_q)
    t_terms = _poly_terms_sorted(target_g)
    words: List[int] = [MAGIC_GROEB, mode, num_vars, len(polys_f), denom_d, len(t_terms)]
    for m, c in t_terms:
        words.extend([m & MASK64, i64_to_u64(c)])
    for fk, qk in zip(polys_f, polys_q):
        ft = _poly_terms_sorted(fk)
        qt = _poly_terms_sorted(qk)
        words.append(len(ft))
        for m, c in ft:
            words.extend([m & MASK64, i64_to_u64(c)])
        words.append(len(qt))
        for m, c in qt:
            words.extend([m & MASK64, i64_to_u64(c)])
    return tuple(words)


def assemble_groebner_checker() -> Tuple[int, ...]:
    """Assemble overflow-safe 128-bit signed `SilVM-0` Groebner / Nullstellensatz verifier (`GROEBV31`).

    Checks coefficient-by-coefficient in a sparse 128-bit accumulator table (`mem`):
      `sum_{k=0}^{M-1} Q_k(x) * F_k(x) - D * G(x) == 0` identically for EVERY monomial!
    Enforces:
      - `mode == 1 (Nullstellensatz)`: `target_len == 1`, `target_monomial == 0`, `target_coeff != 0`, `D == 1`.
      - `mode == 2 (Ideal membership)`: `1 <= D <= 2^40`, `target_len >= 1`.
      - Every monomial `(m & 0xE0E0E0E0E0E0E0E0) == 0` (exponents in `0..31`, zero cross-byte carry!).
      - Every coefficient `|c| <= 2^40` (admits `2^32 * 2^32` exploit, caught by exact 128-bit `acc_hi != 0`!).
    """
    a = S.SilVMAssembler()
    # Memory map:
    #   0: mode, 1: num_vars, 2: num_polys, 3: denom_D, 4: table_len
    #   5: cur_in_pos, 6: poly_k, 7: off_f, 8: len_f, 9: off_q, 10: len_q
    #   11: fi, 12: qi, 13: add_mon, 14: add_lo, 15: add_hi
    #   16..783: sparse table `256 * 3` words: `(monomial, acc_lo, acc_hi)` at `16 + 3*idx`
    M_MODE, M_NVAR, M_NPOLY, M_DEN, M_TLEN = 0, 1, 2, 3, 4
    M_POS, M_PK, M_OFFF, M_LENF, M_OFFQ, M_LENQ = 5, 6, 7, 8, 9, 10
    M_FI, M_QI, M_AMON, M_ALO, M_AHI = 11, 12, 13, 14, 15
    M_TAB = 16

    a.movi("r15", 0)

    # Validate header
    a.len_in("r1")
    a.movi("r2", 6)
    a.lt("r3", "r1", "r2")
    a.br_if("r3", "reject")

    a.movi("r14", 0)
    a.load_in("r1", "r14")
    a.mov64("r2", MAGIC_GROEB, "r3")
    a.eq("r1", "r1", "r2")
    a.movi("r2", 1)
    a.bit_xor("r1", "r1", "r2")
    a.br_if("r1", "reject")

    a.movi("r14", 1)
    a.load_in("r1", "r14")  # mode in {1, 2}
    a.movi("r2", 1)
    a.eq("r3", "r1", "r2")
    a.movi("r4", 2)
    a.eq("r5", "r1", "r4")
    a.bit_or("r3", "r3", "r5")
    a.bit_xor("r3", "r3", "r2")
    a.br_if("r3", "reject")
    emit_store_mem_const(a, M_MODE, "r1", "r14")

    a.movi("r14", 2)
    a.load_in("r1", "r14")  # num_vars in [1..8]
    a.eq("r3", "r1", "r15")
    a.br_if("r3", "reject")
    a.movi("r4", GROEB_MAX_VARS + 1)
    a.lt("r3", "r1", "r4")
    a.bit_xor("r3", "r3", "r2")
    a.br_if("r3", "reject")
    emit_store_mem_const(a, M_NVAR, "r1", "r14")

    a.movi("r14", 3)
    a.load_in("r1", "r14")  # num_polys in [1..16]
    a.eq("r3", "r1", "r15")
    a.br_if("r3", "reject")
    a.movi("r4", GROEB_MAX_POLYS + 1)
    a.lt("r3", "r1", "r4")
    a.bit_xor("r3", "r3", "r2")
    a.br_if("r3", "reject")
    emit_store_mem_const(a, M_NPOLY, "r1", "r14")

    a.movi("r14", 4)
    a.load_in("r1", "r14")  # denom_D in [1..2^40]
    a.eq("r3", "r1", "r15")
    a.br_if("r3", "reject")
    a.mov64("r4", GROEB_COEFF_BOUND + 1, "r5")
    a.lt("r3", "r1", "r4")
    a.bit_xor("r3", "r3", "r2")
    a.br_if("r3", "reject")
    emit_store_mem_const(a, M_DEN, "r1", "r14")

    # Initialize sparse table empty
    emit_store_mem_const(a, M_TLEN, "r15", "r14")

    # Parse target_g terms starting at inp[5]: target_len, (m, c)...
    a.movi("r14", 5)
    a.load_in("r4", "r14")  # target_len
    a.eq("r3", "r4", "r15")
    a.br_if("r3", "reject")

    # If mode == 1 (Nullstellensatz): target_len == 1, denom_D == 1, target_monomial == 0, target_coeff != 0!
    emit_load_mem_const(a, "r5", M_MODE, "r14")
    a.eq("r6", "r5", "r2")
    a.bit_xor("r6", "r6", "r2")
    a.br_if("r6", "tgt_load_start")
    a.eq("r6", "r4", "r2")
    a.bit_xor("r6", "r6", "r2")
    a.br_if("r6", "reject")
    emit_load_mem_const(a, "r6", M_DEN, "r14")
    a.eq("r6", "r6", "r2")
    a.bit_xor("r6", "r6", "r2")
    a.br_if("r6", "reject")
    a.len_in("r6")
    a.movi("r7", 8)
    a.lt("r8", "r6", "r7")
    a.br_if("r8", "reject")
    a.movi("r14", 6)
    a.load_in("r7", "r14")  # target_monomial MUST be 0 (constant)!
    a.br_if("r7", "reject")
    a.movi("r14", 7)
    a.load_in("r7", "r14")  # target_coeff MUST be != 0!
    a.eq("r8", "r7", "r15")
    a.br_if("r8", "reject")

    # Insert `-D * target_g` into sparse table
    a.label("tgt_load_start")
    a.movi("r5", 6)
    a.shl("r6", "r4", "r2")  # 2 * target_len
    a.add_carry("r6", "r7", "r5", "r6", "r15")  # end of target terms
    a.len_in("r7")
    a.lt("r8", "r7", "r6")
    a.br_if("r8", "reject")
    emit_store_mem_const(a, M_POS, "r6", "r14")  # save start of poly_0!

    a.movi("r10", 0)  # ti = 0
    a.label("tgt_loop")
    a.eq("r3", "r10", "r4")
    a.br_if("r3", "polys_start")
    a.movi("r2", 1)
    a.shl("r5", "r10", "r2")
    a.movi("r6", 6)
    a.add_carry("r14", "r7", "r5", "r6", "r15")
    a.load_in("r8", "r14")   # mon
    a.add_carry("r14", "r7", "r14", "r2", "r15")
    a.load_in("r9", "r14")   # coeff
    # Validate mon and |coeff| <= 2^40
    a.mov64("r6", GROEB_MONOM_INVALID_MASK, "r7")
    a.bit_and("r6", "r8", "r6")
    a.br_if("r6", "reject")
    emit_check_signed_bound(a, "r9", GROEB_COEFF_BOUND, "r6", "r7", "r11", "r15", "reject")
    # Compute -D * coeff in exact signed 128-bit
    emit_load_mem_const(a, "r6", M_DEN, "r14")
    a.sub_borrow("r6", "r7", "r15", "r6", "r15")  # -D
    emit_store_mem_const(a, M_FI, "r10", "r14")   # save ti, target_len
    emit_store_mem_const(a, M_QI, "r4", "r14")
    emit_store_mem_const(a, M_AMON, "r8", "r14")
    emit_smul64_to_128(a, "r6", "r9", "r1", "r2", "r3", "r4", "r5", "r7", "r15")
    emit_store_mem_const(a, M_ALO, "r1", "r14")
    emit_store_mem_const(a, M_AHI, "r2", "r14")
    # Inline add into sparse table (ret label = tgt_after_add)
    a.movi("r1", 1)
    emit_store_mem_const(a, M_PK, "r1", "r14")  # ret selector 1
    a.br_if("r1", "sub_tab_add")
    a.label("tgt_after_add")
    emit_load_mem_const(a, "r10", M_FI, "r14")
    emit_load_mem_const(a, "r4", M_QI, "r14")
    a.movi("r2", 1)
    a.add_carry("r10", "r3", "r10", "r2", "r15")
    a.br_if("r2", "tgt_loop")

    # Loop over k = 0 .. num_polys - 1: accumulate Q_k * F_k into sparse table!
    a.label("polys_start")
    emit_store_mem_const(a, M_PK, "r15", "r14")  # poly_k = 0 (also reset ret selector)
    a.label("poly_loop")
    emit_load_mem_const(a, "r1", M_PK, "r14")
    emit_load_mem_const(a, "r2", M_NPOLY, "r14")
    a.eq("r3", "r1", "r2")
    a.br_if("r3", "polys_done")

    # Parse F_k at M_POS: len_f, terms[2*len_f], then Q_k: len_q, terms[2*len_q]
    emit_load_mem_const(a, "r4", M_POS, "r14")
    a.len_in("r5")
    a.lt("r6", "r4", "r5")
    a.movi("r7", 1)
    a.bit_xor("r6", "r6", "r7")
    a.br_if("r6", "reject")
    a.load_in("r8", "r4")  # len_f
    a.add_carry("r9", "r10", "r4", "r7", "r15")  # off_f
    emit_store_mem_const(a, M_OFFF, "r9", "r14")
    emit_store_mem_const(a, M_LENF, "r8", "r14")
    a.shl("r10", "r8", "r7")
    a.add_carry("r4", "r11", "r9", "r10", "r15")  # pos of len_q
    a.lt("r6", "r4", "r5")
    a.bit_xor("r6", "r6", "r7")
    a.br_if("r6", "reject")
    a.load_in("r8", "r4")  # len_q
    a.add_carry("r9", "r10", "r4", "r7", "r15")  # off_q
    emit_store_mem_const(a, M_OFFQ, "r9", "r14")
    emit_store_mem_const(a, M_LENQ, "r8", "r14")
    a.shl("r10", "r8", "r7")
    a.add_carry("r4", "r11", "r9", "r10", "r15")  # next M_POS
    a.lt("r6", "r5", "r4")
    a.br_if("r6", "reject")
    emit_store_mem_const(a, M_POS, "r4", "r14")

    # Nested loops fi = 0..len_f-1, qi = 0..len_q-1
    emit_store_mem_const(a, M_FI, "r15", "r14")
    a.label("fi_loop")
    emit_load_mem_const(a, "r1", M_FI, "r14")
    emit_load_mem_const(a, "r2", M_LENF, "r14")
    a.eq("r3", "r1", "r2")
    a.br_if("r3", "next_poly")

    # Load F_k[fi]: (mf, cf), validate
    a.movi("r3", 1)
    a.shl("r4", "r1", "r3")
    emit_load_mem_const(a, "r5", M_OFFF, "r14")
    a.add_carry("r14", "r6", "r4", "r5", "r15")
    a.load_in("r8", "r14")   # mf
    a.add_carry("r14", "r6", "r14", "r3", "r15")
    a.load_in("r9", "r14")   # cf
    a.mov64("r6", GROEB_MONOM_INVALID_MASK, "r7")
    a.bit_and("r6", "r8", "r6")
    a.br_if("r6", "reject")
    emit_check_signed_bound(a, "r9", GROEB_COEFF_BOUND, "r6", "r7", "r10", "r15", "reject")

    emit_store_mem_const(a, M_QI, "r15", "r14")
    a.label("qi_loop")
    emit_load_mem_const(a, "r1", M_QI, "r14")
    emit_load_mem_const(a, "r2", M_LENQ, "r14")
    a.eq("r3", "r1", "r2")
    a.br_if("r3", "next_fi")

    # Reload mf, cf (in case sub_tab_add clobbered regs)
    emit_load_mem_const(a, "r4", M_FI, "r14")
    a.movi("r3", 1)
    a.shl("r4", "r4", "r3")
    emit_load_mem_const(a, "r5", M_OFFF, "r14")
    a.add_carry("r14", "r6", "r4", "r5", "r15")
    a.load_in("r8", "r14")   # mf
    a.add_carry("r14", "r6", "r14", "r3", "r15")
    a.load_in("r9", "r14")   # cf

    # Load Q_k[qi]: (mq, cq), validate
    a.shl("r4", "r1", "r3")
    emit_load_mem_const(a, "r5", M_OFFQ, "r14")
    a.add_carry("r14", "r6", "r4", "r5", "r15")
    a.load_in("r10", "r14")  # mq
    a.add_carry("r14", "r6", "r14", "r3", "r15")
    a.load_in("r11", "r14")  # cq
    a.mov64("r6", GROEB_MONOM_INVALID_MASK, "r7")
    a.bit_and("r6", "r10", "r6")
    a.br_if("r6", "reject")
    emit_check_signed_bound(a, "r11", GROEB_COEFF_BOUND, "r6", "r7", "r12", "r15", "reject")

    # mp = mf + mq (exact bytewise sum, max 31 + 31 = 62 < 256!)
    a.add_carry("r12", "r6", "r8", "r10", "r15")
    emit_store_mem_const(a, M_AMON, "r12", "r14")
    emit_smul64_to_128(a, "r9", "r11", "r1", "r2", "r3", "r4", "r5", "r6", "r15")
    emit_store_mem_const(a, M_ALO, "r1", "r14")
    emit_store_mem_const(a, M_AHI, "r2", "r14")
    # Call sub_tab_add with return selector = 0 (distinguish via M_PK? No, use a flag in r13!)
    a.movi("r13", 2)
    a.br_if("r13", "sub_tab_add_from_poly")

    a.label("qi_after_add")
    emit_load_mem_const(a, "r1", M_QI, "r14")
    a.movi("r3", 1)
    a.add_carry("r1", "r4", "r1", "r3", "r15")
    emit_store_mem_const(a, M_QI, "r1", "r14")
    a.br_if("r3", "qi_loop")

    a.label("next_fi")
    emit_load_mem_const(a, "r1", M_FI, "r14")
    a.movi("r3", 1)
    a.add_carry("r1", "r4", "r1", "r3", "r15")
    emit_store_mem_const(a, M_FI, "r1", "r14")
    a.br_if("r3", "fi_loop")

    a.label("next_poly")
    emit_load_mem_const(a, "r1", M_PK, "r14")
    a.movi("r3", 1)
    a.add_carry("r1", "r4", "r1", "r3", "r15")
    emit_store_mem_const(a, M_PK, "r1", "r14")
    a.br_if("r3", "poly_loop")

    # After all polynomials: verify exact len_in == M_POS AND every table slot has acc_lo == 0 && acc_hi == 0!
    a.label("polys_done")
    emit_load_mem_const(a, "r1", M_POS, "r14")
    a.len_in("r2")
    a.eq("r3", "r1", "r2")
    a.movi("r4", 1)
    a.bit_xor("r3", "r3", "r4")
    a.br_if("r3", "reject")

    emit_load_mem_const(a, "r1", M_TLEN, "r14")
    a.movi("r2", 0)
    a.label("chk_zero_loop")
    a.eq("r3", "r2", "r1")
    a.br_if("r3", "accept")
    a.movi("r3", 3)
    a.mul_wide("r4", "r5", "r2", "r3")
    a.movi("r5", M_TAB + 1)
    a.add_carry("r14", "r6", "r4", "r5", "r15")
    a.load_mem("r6", "r14")  # acc_lo
    a.br_if("r6", "reject")
    a.movi("r5", 1)
    a.add_carry("r14", "r6", "r14", "r5", "r15")
    a.load_mem("r6", "r14")  # acc_hi
    a.br_if("r6", "reject")
    a.add_carry("r2", "r6", "r2", "r5", "r15")
    a.br_if("r5", "chk_zero_loop")

    a.label("accept")
    a.movi("r0", 1)
    a.halt()

    # Subroutine `sub_tab_add`: add `(M_AMON, M_ALO, M_AHI)` into sparse table; return via r13 (1->tgt, 2->poly)
    a.label("sub_tab_add")
    a.movi("r13", 1)
    a.label("sub_tab_add_from_poly")
    emit_load_mem_const(a, "r1", M_TLEN, "r14")
    emit_load_mem_const(a, "r2", M_AMON, "r14")
    emit_load_mem_const(a, "r3", M_ALO, "r14")
    emit_load_mem_const(a, "r4", M_AHI, "r14")
    a.movi("r5", 0)  # idx
    a.label("tab_scan")
    a.eq("r6", "r5", "r1")
    a.br_if("r6", "tab_append")
    a.movi("r6", 3)
    a.mul_wide("r7", "r8", "r5", "r6")
    a.movi("r8", M_TAB)
    a.add_carry("r7", "r9", "r7", "r8", "r15")
    a.load_mem("r8", "r7")
    a.eq("r9", "r8", "r2")
    a.br_if("r9", "tab_found")
    a.movi("r6", 1)
    a.add_carry("r5", "r9", "r5", "r6", "r15")
    a.br_if("r6", "tab_scan")

    a.label("tab_found")
    a.movi("r6", 1)
    a.add_carry("r7", "r9", "r7", "r6", "r15")
    a.load_mem("r8", "r7")  # old lo
    a.add_carry("r10", "r9", "r7", "r6", "r15")
    a.load_mem("r11", "r10")  # old hi
    a.add_carry("r8", "r12", "r8", "r3", "r15")
    a.add_carry("r11", "r9", "r11", "r4", "r12")
    a.store_mem("r7", "r8")
    a.store_mem("r10", "r11")
    a.br_if("r6", "tab_ret")

    a.label("tab_append")
    a.movi("r6", GROEB_MAX_TABLE)
    a.lt("r7", "r1", "r6")
    a.movi("r6", 1)
    a.bit_xor("r7", "r7", "r6")
    a.br_if("r7", "reject")
    a.movi("r7", 3)
    a.mul_wide("r8", "r9", "r1", "r7")
    a.movi("r9", M_TAB)
    a.add_carry("r8", "r10", "r8", "r9", "r15")
    a.store_mem("r8", "r2")
    a.add_carry("r8", "r10", "r8", "r6", "r15")
    a.store_mem("r8", "r3")
    a.add_carry("r8", "r10", "r8", "r6", "r15")
    a.store_mem("r8", "r4")
    a.add_carry("r1", "r10", "r1", "r6", "r15")
    emit_store_mem_const(a, M_TLEN, "r1", "r14")

    a.label("tab_ret")
    a.movi("r6", 1)
    a.eq("r7", "r13", "r6")
    a.br_if("r7", "tgt_after_add")
    a.br_if("r6", "qi_after_add")

    a.label("reject")
    a.movi("r0", 0)
    a.halt()
    return a.assemble()


# ---------------------------------------------------------------------------
# Ring-2 Opposite-CCX Slabs + Live Exploit Regressions (SNF & Groebner!)
# ---------------------------------------------------------------------------

def build_snf_groebner_ring2_slabs(out_dir: Path) -> Dict[str, Any]:
    """Build Ring-2 opposite-CCX `.slab` slabs & live negative exploit probes for SNF & Groebner."""
    out_dir.mkdir(parents=True, exist_ok=True)
    snf_prog = assemble_snf_checker()
    gr_prog = assemble_groebner_checker()
    slabs: List[Dict[str, Any]] = []

    # 1. Positive SNF #1: 3x3 non-trivial matrix with invariant factors (2, 6, 12)
    mat_a3 = [
        [2, 4, 4],
        [-6, 6, 12],
        [10, -4, -16],
    ]
    snf3 = compute_snf_exact_int(mat_a3)
    assert snf3["diag"] == [2, 6, 12]
    slabs.append(
        build_and_verify_silvm_slab(
            out_dir.joinpath("pos_snf_3x3.slab"),
            snf_prog,
            encode_snf_slice(
                3, 3, snf3["U"], snf3["U_inv"], snf3["A"], snf3["V"], snf3["V_inv"], snf3["S"], snf3["quotients"]
            ),
            SNF_MEM_WORDS,
            200_000,
            expect_accept=True,
            thm_name="pos_snf_3x3",
        )
    )

    # 2. Positive SNF #2: 3x4 rectangular rank-deficient matrix (trailing zero diagonal!)
    mat_a34 = [
        [2, 4, 6, 8],
        [4, 8, 12, 16],
        [6, 18, 24, 30],
    ]
    snf34 = compute_snf_exact_int(mat_a34)
    assert snf34["diag"][-1] == 0 and snf34["diag"][0] > 0
    slabs.append(
        build_and_verify_silvm_slab(
            out_dir.joinpath("pos_snf_3x4_rankdef.slab"),
            snf_prog,
            encode_snf_slice(
                3, 4, snf34["U"], snf34["U_inv"], snf34["A"], snf34["V"], snf34["V_inv"], snf34["S"], snf34["quotients"]
            ),
            SNF_MEM_WORDS,
            200_000,
            expect_accept=True,
            thm_name="pos_snf_3x4_rankdef",
        )
    )

    # 3. Positive SNF #3: 4x4 matrix with invariant factors (1, 2, 6, 30)
    mat_a4 = [
        [1, 3, 5, 7],
        [2, 8, 10, 14],
        [3, 9, 21, 21],
        [5, 15, 25, 65],
    ]
    snf4 = compute_snf_exact_int(mat_a4)
    slabs.append(
        build_and_verify_silvm_slab(
            out_dir.joinpath("pos_snf_4x4.slab"),
            snf_prog,
            encode_snf_slice(
                4, 4, snf4["U"], snf4["U_inv"], snf4["A"], snf4["V"], snf4["V_inv"], snf4["S"], snf4["quotients"]
            ),
            SNF_MEM_WORDS,
            400_000,
            expect_accept=True,
            thm_name="pos_snf_4x4",
        )
    )

    # 4. Anti-Vacuity SNF: Live `2^32` wraparound forged unimodular matrix (`U * U_inv == I mod 2^64`!) -> Empty!
    c32 = 1 << 32
    bad_u_wrap = [[1, c32], [c32, 1]]
    bad_ui_wrap = [[1, -c32], [-c32, 1]]
    id2 = [[1, 0], [0, 1]]
    slabs.append(
        build_and_verify_silvm_slab(
            out_dir.joinpath("anti_vac_snf_2p32_wrap.slab"),
            snf_prog,
            encode_snf_slice(2, 2, bad_u_wrap, bad_ui_wrap, id2, id2, id2, id2, [1]),
            SNF_MEM_WORDS,
            200_000,
            expect_accept=False,
            thm_name="anti_vac_snf_2p32_wrap",
        )
    )

    # 5. Anti-Vacuity SNF: Non-divisible diagonal `diag(2, 3)` (`2` does NOT divide `3`) -> Empty!
    slabs.append(
        build_and_verify_silvm_slab(
            out_dir.joinpath("anti_vac_snf_nondiv.slab"),
            snf_prog,
            encode_snf_slice(2, 2, id2, id2, [[2, 0], [0, 3]], id2, id2, [[2, 0], [0, 3]], [1]),
            SNF_MEM_WORDS,
            200_000,
            expect_accept=False,
            thm_name="anti_vac_snf_nondiv",
        )
    )

    # 6. Positive Hilbert Nullstellensatz UNSAT (3 variables x, y, z):
    #    f0 = x*y - 1, f1 = y*z - 1, f2 = x - z + 1
    #    (1 + x)*(x*y - 1) + (-x)*(y*z - 1) + (-x*y)*(x - z + 1) == -1 != 0!
    m_1 = pack_monomial([0, 0, 0])
    m_x = pack_monomial([1, 0, 0])
    m_z = pack_monomial([0, 0, 1])
    m_xy = pack_monomial([1, 1, 0])
    m_yz = pack_monomial([0, 1, 1])
    f_null = [
        {m_xy: 1, m_1: -1},
        {m_yz: 1, m_1: -1},
        {m_x: 1, m_z: -1, m_1: 1},
    ]
    null_cert = compute_buchberger_cofactor_cert(f_null, {m_1: 1}, 3)
    assert null_cert is not None
    q_null, d_null = null_cert
    assert d_null >= 1 and verify_groebner_identity_py(f_null, q_null, {m_1: d_null}, 1)
    slabs.append(
        build_and_verify_silvm_slab(
            out_dir.joinpath("pos_groeb_nullstellensatz_3var.slab"),
            gr_prog,
            encode_groebner_slice(GROEB_MODE_NULLSTELLENSATZ, 3, 1, {m_1: d_null}, f_null, q_null),
            GROEB_MEM_WORDS,
            300_000,
            expect_accept=True,
            thm_name="pos_groeb_nullstellensatz_3var",
        )
    )

    # 7. Positive Ideal Membership over Q[x, y, z] (Twisted Cubic with non-trivial rational denominator D > 1!):
    #    I = <2*y - 2*x^2, 3*z - 3*x^3>, target G = y^3 - z^2 in I (D = 6 over Z!).
    m_y = pack_monomial([0, 1, 0])
    m_x2 = pack_monomial([2, 0, 0])
    m_x3 = pack_monomial([3, 0, 0])
    m_y3 = pack_monomial([0, 3, 0])
    m_z2 = pack_monomial([0, 0, 2])
    f_tc = [
        {m_y: 2, m_x2: -2},
        {m_z: 3, m_x3: -3},
    ]
    g_tc = {m_y3: 1, m_z2: -1}
    tc_cert = compute_buchberger_cofactor_cert(f_tc, g_tc, 3)
    assert tc_cert is not None
    q_tc, d_tc = tc_cert
    assert d_tc >= 2 and verify_groebner_identity_py(f_tc, q_tc, g_tc, d_tc)
    slabs.append(
        build_and_verify_silvm_slab(
            out_dir.joinpath("pos_groeb_ideal_twisted_cubic.slab"),
            gr_prog,
            encode_groebner_slice(GROEB_MODE_IDEAL_MEMBER, 3, d_tc, g_tc, f_tc, q_tc),
            GROEB_MEM_WORDS,
            300_000,
            expect_accept=True,
            thm_name="pos_groeb_ideal_twisted_cubic",
        )
    )

    # 8. Anti-Vacuity Groebner: `2^32 * 2^32` wraparound forged Nullstellensatz (`(2^32 x)*(2^32 x) + 1 != 1`) -> Empty!
    bad_f_wrap = [{m_x: c32}, {m_1: 1}]
    bad_q_wrap = [{m_x: c32}, {m_1: 1}]
    slabs.append(
        build_and_verify_silvm_slab(
            out_dir.joinpath("anti_vac_groeb_2p32_wrap.slab"),
            gr_prog,
            encode_groebner_slice(GROEB_MODE_NULLSTELLENSATZ, 3, 1, {m_1: 1}, bad_f_wrap, bad_q_wrap),
            GROEB_MEM_WORDS,
            200_000,
            expect_accept=False,
            thm_name="anti_vac_groeb_2p32_wrap",
        )
    )

    # 9. Run ALL 6 live negative SilVM-0 exploit probes (forged det, forged UAV, non-div, 2^32 wrap, forged groeb)
    exploits_tested: List[Dict[str, Any]] = []
    exploit_cases = [
        (
            "SNF-EXPLOIT-FORGED-DET",
            snf_prog,
            encode_snf_slice(2, 2, [[2, 0], [0, 1]], [[1, 0], [0, 1]], [[1, 0], [0, 1]], id2, id2, [[2, 0], [0, 1]], [0]),
            SNF_MEM_WORDS,
        ),
        (
            "SNF-EXPLOIT-FORGED-UAV",
            snf_prog,
            encode_snf_slice(2, 2, id2, id2, [[2, 0], [0, 4]], id2, id2, [[2, 0], [0, 6]], [3]),
            SNF_MEM_WORDS,
        ),
        (
            "SNF-EXPLOIT-NONDIV",
            snf_prog,
            encode_snf_slice(2, 2, id2, id2, [[2, 0], [0, 3]], id2, id2, [[2, 0], [0, 3]], [1]),
            SNF_MEM_WORDS,
        ),
        (
            "SNF-EXPLOIT-2P32-WRAP",
            snf_prog,
            encode_snf_slice(2, 2, bad_u_wrap, bad_ui_wrap, id2, id2, id2, id2, [1]),
            SNF_MEM_WORDS,
        ),
        (
            "GROEB-EXPLOIT-ZERO-CONST",
            gr_prog,
            encode_groebner_slice(GROEB_MODE_NULLSTELLENSATZ, 3, 1, {m_1: 0}, [{m_x: 1}], [{m_1: 0}]),
            GROEB_MEM_WORDS,
        ),
        (
            "GROEB-EXPLOIT-2P32-WRAP",
            gr_prog,
            encode_groebner_slice(GROEB_MODE_NULLSTELLENSATZ, 3, 1, {m_1: 1}, bad_f_wrap, bad_q_wrap),
            GROEB_MEM_WORDS,
        ),
    ]
    for eid, prg, inp, msz in exploit_cases:
        st, steps = S.silvm_exec(prg, inp, S.make_initial_state(mem_words=(0,) * msz), 200_000)
        blocked = st.status == S.STATUS_HALT_OK and st.regs[0] == 0
        assert blocked, f"Exploit {eid} was NOT blocked! st={st}"
        exploits_tested.append({"id": eid, "r0": st.regs[0], "steps": steps, "blocked": blocked})

    return {
        "slabs": slabs,
        "snf_diags": {"3x3": snf3["diag"], "3x4": snf34["diag"], "4x4": snf4["diag"]},
        "groebner_denoms": {"nullstellensatz_c": d_null, "twisted_cubic_D": d_tc},
        "exploits": exploits_tested,
    }


if __name__ == "__main__":
    t0 = time.perf_counter_ns()
    with tempfile.TemporaryDirectory(prefix="snf_gr_self_") as td:
        res = build_snf_groebner_ring2_slabs(Path(td))
    ms = (time.perf_counter_ns() - t0) // 1_000_000
    print(
        f"[snf_groebner] PASS: slabs={len(res['slabs'])}, snf_diags={res['snf_diags']}, "
        f"groeb={res['groebner_denoms']}, exploits_blocked={len(res['exploits'])}/{len(res['exploits'])}, ms={ms}"
    )
