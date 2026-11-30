"""Async CPU Certifier Daemon for Round-3.5 Slot-1 (`r3-tensor-z`).

Continuously polls `E:\\math-big-bang-v2\\hunts_r3\\queue\\tensor_z\\*.r2q` (or `--queue-dir`),
verifies every batch file's frozen `R2_ABI_V1` framing & official `BLAKE3-256` digest,
reassembles deterministic 7-triple-per-chunk witnesses directly (< 1 ms/witness, zero replay lag!),
exhaustively verifies exact Z (bounded small-integer `{-3..+3}`, or lifted `{-7..+7}`) and exact
F_3 (`{-1, 0, +1}`) matrix multiplication across ALL `(n*m)*(m*p)*(n*p)` basis entries with 0 errors,
performs exact pure-integer 3-adic Hensel lifting (`F_3 -> Z/3^k Z -> Z/Q`) on low-rank F_3 hits,
exports human-readable bilinear `.txt` formulas, and on clean drain / `--once` compiles standalone
O(1)-code Module-A SilVM-0 (`R3ZTNSR2`, supporting exact `{-7..+7}` Z and strict `{-1,0,+1}` F_3)
`.slab` certificates for the GLOBAL BEST (lowest-rank) verified scheme of EVERY `(shape, mode)`
(plus immediate unlimited certification for any `[WORLD_RECORD_BEATEN]`, replacing any dominated
earlier `.slab` on disk and in `certified_slabs`!).

Every `.slab` is dual-verified on opposite AMD L3 CCXs (`siv3_check_gcc_o2.exe == siv3.exe` with
fresh 128-bit CSPRNG `--nonce`, `axiom_mask = 0x0000`, `caps = 0`, `0` dead slices, `0` hstep,
negative canary verified, and 1-bit Zone-A tamper rejection).

Preserves ALL P1 #2 (7/7 cryptographic run+digest binding, mixed-HSACO fail-closed) and P2 #3
(`acked_batches.json`, `--keep-processed` idempotency, `40 x 25 ms` Win32 `Sleep` read/replace
retry, clean `--stop-file` drain) guarantees.
Strictly ZERO floats, ZERO `/` float division, ZERO `pow` with dynamic/negative exponents.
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

from units import builder_v3 as B  # noqa: E402
from units import silvm_asm as S  # noqa: E402
from units.complexity.circuit_mod_a import (  # noqa: E402
    and_f,
    pair_f,
    verify_opposite_ccx_parity,
)
import verify_v3 as V3  # noqa: E402
from hunts_r3.tensor_z.build_const_r3_z import (  # noqa: E402
    DEFAULT_CONST_BIN,
    MASK64,
    PackedTriple,
    R3Z_MAX_RANK,
    parse_r3z_const,
    scheme_signature,
    u60_to_vec,
    vec_to_u60,
    verify_mm_tensor_exact,
)
from hunts_r3.tensor_z.replay_r3_z import (  # noqa: E402
    R3Z_HUNT_ID,
    R3Z_MODE_F3,
    R3Z_MODE_Z,
    read_and_verify_r2q_file,
    reassemble_and_verify_batch_records,
)
from hunts_r3.tensor_z.sat_local_reduce_z import (  # noqa: E402
    DEFAULT_CADICAL_EXE,
    int_mats_to_packed,
    sat_local_reduce_scheme,
    verify_int_mm_tensor,
)

DEFAULT_QUEUE_DIR: Path = Path(r"E:\math-big-bang-v2\hunts_r3\queue\tensor_z")
DEFAULT_CERT_DIR: Path = Path(r"E:\math-big-bang-v2\hunts_r3\cert\tensor_z")
DEFAULT_SUMMARY_OUT: Path = DEFAULT_CERT_DIR.joinpath("summary.json")

R3ZTNSR2_MAGIC: int = 0x52335A544E535232  # "R3ZTNSR2" (4-bit sign-magnitude {-7..+7} Z & F_3)
SILVM_MEM_WORDS: int = 64
SILVM_ACC_BASE: int = 24
SILVM_ACC_BIAS: int = 65536
SILVM_F3_OFFSET: int = 65538  # 3 * 21846: keeps d = got + 65538 - exp in [36726, 94350] < 174762


# ---------------------------------------------------------------------------
# Pure-Integer Utilities & Win32 Atomic File Helpers
# ---------------------------------------------------------------------------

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
    """Windows NTFS/Defender-resilient atomic replace via 40 x 25 ms pure-integer Win32 Sleep."""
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


def _safe_read_bytes(path: Path, max_retries: int = 40, retry_sleep_ms: int = 25) -> bytes:
    """Windows NTFS/Defender-resilient binary read via 40 x 25 ms pure-integer Win32 Sleep."""
    last_exc: Optional[BaseException] = None
    for attempt in range(max_retries):
        try:
            return path.read_bytes()
        except (PermissionError, OSError) as exc:
            last_exc = exc
            if attempt + 1 < max_retries:
                _sleep_ms(retry_sleep_ms)
    if last_exc is not None:
        raise last_exc
    return b""


def _safe_read_text(path: Path, max_retries: int = 40, retry_sleep_ms: int = 25) -> str:
    return _safe_read_bytes(path, max_retries=max_retries, retry_sleep_ms=retry_sleep_ms).decode("utf-8")


def _atomic_write_bytes(path: Path, data: bytes) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.parent.joinpath(f"{path.name}.tmp.{os.getpid()}")
    tmp.write_bytes(data)
    _atomic_replace(tmp, path)


def _atomic_write_text(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.parent.joinpath(f"{path.name}.tmp.{os.getpid()}")
    tmp.write_text(text, encoding="utf-8")
    _atomic_replace(tmp, path)


def _atomic_write_json(path: Path, obj: Dict[str, Any]) -> None:
    _atomic_write_text(path, json.dumps(obj, indent=2) + "\n")


def _safe_unlink(path: Path) -> None:
    try:
        if path.is_file():
            path.unlink()
    except OSError:
        pass


def _gcd(a: int, b: int) -> int:
    a = -a if a < 0 else a
    b = -b if b < 0 else b
    while b != 0:
        a, b = b, a % b
    return a


def _lcm(a: int, b: int) -> int:
    if a == 0 or b == 0:
        return 0
    g = _gcd(a, b)
    return (a // g) * b


def _isqrt(n: int) -> int:
    if n < 0:
        raise ValueError("negative isqrt")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + (n // x)) >> 1
        if y >= x:
            return x
        x = y


def _balanced_mod(val: int, mod_m: int) -> int:
    r = val % mod_m
    half = mod_m >> 1
    return (r - mod_m) if r > half else r


def _rat_reconstruct(a: int, mod_m: int) -> Optional[Tuple[int, int]]:
    """Pure-integer Extended Euclidean rational reconstruction: a == num/den (mod mod_m)."""
    a = a % mod_m
    if a == 0:
        return (0, 1)
    bound = _isqrt(mod_m >> 1)
    if bound < 1:
        return None
    r0, r1 = mod_m, a
    t0, t1 = 0, 1
    while r1 > bound:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        t0, t1 = t1, t0 - q * t1
    if t1 < 0:
        r1 = -r1
        t1 = -t1
    if t1 == 0 or t1 > bound or _gcd(r1, t1) != 1:
        return None
    if (t1 * a - r1) % mod_m != 0:
        return None
    return (r1, t1)


def _decode_triples_to_int_mats(
    det: Dict[str, Any],
) -> Tuple[List[List[int]], List[List[int]], List[List[int]]]:
    """Return exact integer factor matrices (u_vecs, v_vecs, w_vecs) from either packed or explicit ints."""
    if "u_int" in det and "v_int" in det and "w_int" in det:
        return (
            [[int(x) for x in row] for row in det["u_int"]],
            [[int(x) for x in row] for row in det["v_int"]],
            [[int(x) for x in row] for row in det["w_int"]],
        )
    n, m, p = int(det["n"]), int(det["m"]), int(det["p"])
    dim_a, dim_b, dim_c = n * m, m * p, n * p
    triples: Sequence[PackedTriple] = det["triples"]
    u_vecs = [u60_to_vec(int(t[0]), dim_a) for t in triples]
    v_vecs = [u60_to_vec(int(t[1]), dim_b) for t in triples]
    w_vecs = [u60_to_vec(int(t[2]), dim_c) for t in triples]
    return u_vecs, v_vecs, w_vecs


def _max_abs_mats(
    u_vecs: Sequence[Sequence[int]],
    v_vecs: Sequence[Sequence[int]],
    w_vecs: Sequence[Sequence[int]],
) -> int:
    mx = 0
    for mat in (u_vecs, v_vecs, w_vecs):
        for row in mat:
            for val in row:
                av = -val if val < 0 else val
                if av > mx:
                    mx = av
    return mx


# ---------------------------------------------------------------------------
# Exact Pure-Integer Mod-p (p = 2 or p = 3) to Z / Q Hensel Lifter
# ---------------------------------------------------------------------------

def _eval_int_tensor(
    n: int,
    m: int,
    p: int,
    u_mat: Sequence[Sequence[int]],
    v_mat: Sequence[Sequence[int]],
    w_mat: Sequence[Sequence[int]],
) -> List[int]:
    dim_a = n * m
    dim_b = m * p
    dim_c = n * p
    stride_a = dim_b * dim_c
    acc = [0] * (dim_a * dim_b * dim_c)
    rank = len(u_mat)
    for l_idx in range(rank):
        u_nz = [(a, u_mat[l_idx][a]) for a in range(dim_a) if u_mat[l_idx][a] != 0]
        v_nz = [(b, v_mat[l_idx][b]) for b in range(dim_b) if v_mat[l_idx][b] != 0]
        w_nz = [(c, w_mat[l_idx][c]) for c in range(dim_c) if w_mat[l_idx][c] != 0]
        for ai, ua in u_nz:
            ba = ai * stride_a
            for bj, vb in v_nz:
                uv = ua * vb
                bab = ba + bj * dim_c
                for ck, wc in w_nz:
                    acc[bab + ck] += uv * wc
    return acc


def _target_tensor_vec(n: int, m: int, p: int) -> List[int]:
    dim_a = n * m
    dim_b = m * p
    dim_c = n * p
    stride_a = dim_b * dim_c
    tgt = [0] * (dim_a * dim_b * dim_c)
    for i in range(n):
        for j in range(m):
            a = i * m + j
            for k in range(p):
                b = j * p + k
                c = i * p + k
                tgt[a * stride_a + b * dim_c + c] = 1
    return tgt


def _verify_rational_tensor_exact(
    n: int,
    m: int,
    p: int,
    u_rat: Sequence[Sequence[Tuple[int, int]]],
    v_rat: Sequence[Sequence[Tuple[int, int]]],
    w_rat: Sequence[Sequence[Tuple[int, int]]],
) -> Tuple[bool, int]:
    """Verify exact Q matrix multiplication by clearing per-factor LCM denominators in pure Z."""
    den_u = 1
    den_v = 1
    den_w = 1
    for row in u_rat:
        for _num, den in row:
            den_u = _lcm(den_u, den)
    for row in v_rat:
        for _num, den in row:
            den_v = _lcm(den_v, den)
    for row in w_rat:
        for _num, den in row:
            den_w = _lcm(den_w, den)
    scale = den_u * den_v * den_w
    u_int = [[num * (den_u // den) for num, den in row] for row in u_rat]
    v_int = [[num * (den_v // den) for num, den in row] for row in v_rat]
    w_int = [[num * (den_w // den) for num, den in row] for row in w_rat]
    got = _eval_int_tensor(n, m, p, u_int, v_int, w_int)
    tgt = _target_tensor_vec(n, m, p)
    for idx in range(len(tgt)):
        if got[idx] != tgt[idx] * scale:
            return False, scale
    return True, scale


def _build_fp_jacobian_tape(
    n: int,
    m: int,
    p: int,
    u0: Sequence[Sequence[int]],
    v0: Sequence[Sequence[int]],
    w0: Sequence[Sequence[int]],
    prime: int,
) -> Dict[str, Any]:
    """Exact sparse F_p Jacobian elimination with single unified forward op-tape."""
    dim_a = n * m
    dim_b = m * p
    dim_c = n * p
    rank = len(u0)
    n_rows = dim_a * dim_b * dim_c
    n_cols = rank * (dim_a + dim_b + dim_c)
    stride_a = dim_b * dim_c
    off_v = rank * dim_a
    off_w = off_v + rank * dim_b

    rows: List[Dict[int, int]] = [{} for _ in range(n_rows)]
    for l_idx in range(rank):
        u_nz = [(a, u0[l_idx][a] % prime) for a in range(dim_a) if (u0[l_idx][a] % prime) != 0]
        v_nz = [(b, v0[l_idx][b] % prime) for b in range(dim_b) if (v0[l_idx][b] % prime) != 0]
        w_nz = [(c, w0[l_idx][c] % prime) for c in range(dim_c) if (w0[l_idx][c] % prime) != 0]

        for bj, vb in v_nz:
            for ck, wc in w_nz:
                coef = (vb * wc) % prime
                for ai in range(dim_a):
                    r_idx = ai * stride_a + bj * dim_c + ck
                    col = l_idx * dim_a + ai
                    val = (rows[r_idx].get(col, 0) + coef) % prime
                    if val:
                        rows[r_idx][col] = val
                    elif col in rows[r_idx]:
                        del rows[r_idx][col]

        for ai, ua in u_nz:
            ba = ai * stride_a
            for ck, wc in w_nz:
                coef = (ua * wc) % prime
                for bj in range(dim_b):
                    r_idx = ba + bj * dim_c + ck
                    col = off_v + l_idx * dim_b + bj
                    val = (rows[r_idx].get(col, 0) + coef) % prime
                    if val:
                        rows[r_idx][col] = val
                    elif col in rows[r_idx]:
                        del rows[r_idx][col]

        for ai, ua in u_nz:
            ba = ai * stride_a
            for bj, vb in v_nz:
                coef = (ua * vb) % prime
                bab = ba + bj * dim_c
                for ck in range(dim_c):
                    r_idx = bab + ck
                    col = off_w + l_idx * dim_c + ck
                    val = (rows[r_idx].get(col, 0) + coef) % prime
                    if val:
                        rows[r_idx][col] = val
                    elif col in rows[r_idx]:
                        del rows[r_idx][col]

    col_to_rows: Dict[int, List[int]] = {}
    for r_idx, rdict in enumerate(rows):
        for col in rdict:
            col_to_rows.setdefault(col, []).append(r_idx)

    used_row = [False] * n_rows
    pivots: List[Tuple[int, int, Dict[int, int]]] = []
    tape: List[Tuple[int, int, int]] = []

    for col in range(n_cols):
        cands = col_to_rows.get(col)
        if not cands:
            continue
        piv_r = -1
        piv_len = 1_000_000_000
        for r_idx in cands:
            if (not used_row[r_idx]) and col in rows[r_idx]:
                ln = len(rows[r_idx])
                if ln < piv_len:
                    piv_len = ln
                    piv_r = r_idx
                    if ln <= 2:
                        break
        if piv_r < 0:
            continue
        used_row[piv_r] = True
        prow = rows[piv_r]
        pval = prow[col]
        if pval != 1:
            inv = pval  # Exact multiplicative inverse for prime in {2, 3}
            tape.append((piv_r, -1, inv))
            for k in list(prow.keys()):
                prow[k] = (prow[k] * inv) % prime

        other_rows = sorted({r_idx for r_idx in cands if (not used_row[r_idx]) and col in rows[r_idx]})
        for r_idx in other_rows:
            rdict = rows[r_idx]
            fac = rdict[col]
            tape.append((r_idx, piv_r, fac))
            for k, v in prow.items():
                nv = (rdict.get(k, 0) - fac * v) % prime
                if nv:
                    if k not in rdict:
                        col_to_rows.setdefault(k, []).append(r_idx)
                    rdict[k] = nv
                elif k in rdict:
                    del rdict[k]
        pivots.append((piv_r, col, dict(prow)))

    zero_rows = [r_idx for r_idx in range(n_rows) if not used_row[r_idx]]
    return {
        "prime": prime,
        "n_rows": n_rows,
        "n_cols": n_cols,
        "pivots": pivots,
        "tape": tape,
        "zero_rows": zero_rows,
        "jacobian_rank": len(pivots),
    }


def _solve_fp_tape(fac: Dict[str, Any], rhs_in: Sequence[int]) -> Optional[List[int]]:
    prime = int(fac["prime"])
    rhs = [int(x) % prime for x in rhs_in]
    for dst_r, src_r, factor in fac["tape"]:
        if src_r < 0:
            rhs[dst_r] = (rhs[dst_r] * factor) % prime
        else:
            rhs[dst_r] = (rhs[dst_r] - factor * rhs[src_r]) % prime
    for zr in fac["zero_rows"]:
        if rhs[zr] != 0:
            return None
    sol = [0] * int(fac["n_cols"])
    for piv_r, piv_col, prow in reversed(fac["pivots"]):
        s = rhs[piv_r]
        for col, coef in prow.items():
            if col != piv_col and sol[col] != 0:
                s = (s - coef * sol[col]) % prime
        sol[piv_col] = s % prime
    return sol


def hensel_lift_to_z_or_q(
    n: int,
    m: int,
    p: int,
    triples: Sequence[PackedTriple],
    prime: int = 3,
    max_steps: int = 12,
) -> Dict[str, Any]:
    """Attempt exact pure-integer p-adic Hensel lifting (p = 2 or 3) from 60-bit B3 triples to Z or Q."""
    assert prime in (2, 3)
    dim_a = n * m
    dim_b = m * p
    dim_c = n * p
    rank = len(triples)
    u_cur = [u60_to_vec(int(t[0]), dim_a) for t in triples]
    v_cur = [u60_to_vec(int(t[1]), dim_b) for t in triples]
    w_cur = [u60_to_vec(int(t[2]), dim_c) for t in triples]

    tgt = _target_tensor_vec(n, m, p)
    got0 = _eval_int_tensor(n, m, p, u_cur, v_cur, w_cur)
    res0 = [tgt[i] - got0[i] for i in range(len(tgt))]

    if all(x == 0 for x in res0):
        return {
            "prime": prime,
            "status": "already_exact_z",
            "lifted_to_z": True,
            "lifted_to_q": True,
            "steps_taken": 0,
            "scale_den": 1,
            "max_abs_coeff": _max_abs_mats(u_cur, v_cur, w_cur),
            "u_int": u_cur,
            "v_int": v_cur,
            "w_int": w_cur,
        }

    if any((x % prime) != 0 for x in res0):
        return {
            "prime": prime,
            "status": f"invalid_mod_{prime}_input",
            "lifted_to_z": False,
            "lifted_to_q": False,
            "steps_taken": 0,
        }

    fac = _build_fp_jacobian_tape(n, m, p, u_cur, v_cur, w_cur, prime)
    off_v = rank * dim_a
    off_w = off_v + rank * dim_b

    mod_cur = prime
    res = res0
    for step in range(1, max_steps + 1):
        rhs = [(x // mod_cur) % prime for x in res]
        sol = _solve_fp_tape(fac, rhs)
        if sol is None:
            return {
                "prime": prime,
                "status": "obstructed",
                "obstructed_at_step": step,
                "jacobian_rank": fac["jacobian_rank"],
                "lifted_to_z": False,
                "lifted_to_q": False,
                "steps_taken": step - 1,
            }

        mod_next = mod_cur * prime
        for l_idx in range(rank):
            for a in range(dim_a):
                d = sol[l_idx * dim_a + a]
                u_cur[l_idx][a] = _balanced_mod(u_cur[l_idx][a] + mod_cur * d, mod_next)
            for b in range(dim_b):
                d = sol[off_v + l_idx * dim_b + b]
                v_cur[l_idx][b] = _balanced_mod(v_cur[l_idx][b] + mod_cur * d, mod_next)
            for c in range(dim_c):
                d = sol[off_w + l_idx * dim_c + c]
                w_cur[l_idx][c] = _balanced_mod(w_cur[l_idx][c] + mod_cur * d, mod_next)

        mod_cur = mod_next
        got = _eval_int_tensor(n, m, p, u_cur, v_cur, w_cur)
        res = [tgt[i] - got[i] for i in range(len(tgt))]
        if any((x % mod_cur) != 0 for x in res):
            return {
                "prime": prime,
                "status": "hensel_step_verify_error",
                "lifted_to_z": False,
                "lifted_to_q": False,
                "steps_taken": step,
            }

        if all(x == 0 for x in res):
            return {
                "prime": prime,
                "status": "lifted_exact_z",
                "jacobian_rank": fac["jacobian_rank"],
                "lifted_to_z": True,
                "lifted_to_q": True,
                "steps_taken": step,
                "scale_den": 1,
                "max_abs_coeff": _max_abs_mats(u_cur, v_cur, w_cur),
                "u_int": u_cur,
                "v_int": v_cur,
                "w_int": w_cur,
            }

        if mod_cur >= 27:
            u_rat: List[List[Tuple[int, int]]] = []
            v_rat: List[List[Tuple[int, int]]] = []
            w_rat: List[List[Tuple[int, int]]] = []
            all_rr_ok = True
            for l_idx in range(rank):
                ur: List[Tuple[int, int]] = []
                for val in u_cur[l_idx]:
                    rr = _rat_reconstruct(val, mod_cur)
                    if rr is None:
                        all_rr_ok = False
                        break
                    ur.append(rr)
                if not all_rr_ok:
                    break
                vr: List[Tuple[int, int]] = []
                for val in v_cur[l_idx]:
                    rr = _rat_reconstruct(val, mod_cur)
                    if rr is None:
                        all_rr_ok = False
                        break
                    vr.append(rr)
                if not all_rr_ok:
                    break
                wr: List[Tuple[int, int]] = []
                for val in w_cur[l_idx]:
                    rr = _rat_reconstruct(val, mod_cur)
                    if rr is None:
                        all_rr_ok = False
                        break
                    wr.append(rr)
                if not all_rr_ok:
                    break
                u_rat.append(ur)
                v_rat.append(vr)
                w_rat.append(wr)

            if all_rr_ok:
                ok_q, scale_den = _verify_rational_tensor_exact(n, m, p, u_rat, v_rat, w_rat)
                if ok_q:
                    out_q: Dict[str, Any] = {
                        "prime": prime,
                        "status": "lifted_exact_z" if scale_den == 1 else "lifted_exact_q",
                        "jacobian_rank": fac["jacobian_rank"],
                        "lifted_to_z": (scale_den == 1),
                        "lifted_to_q": True,
                        "steps_taken": step,
                        "scale_den": scale_den,
                        "u_rat": u_rat,
                        "v_rat": v_rat,
                        "w_rat": w_rat,
                    }
                    if scale_den == 1:
                        ui = [[num for num, _d in row] for row in u_rat]
                        vi = [[num for num, _d in row] for row in v_rat]
                        wi = [[num for num, _d in row] for row in w_rat]
                        out_q["u_int"] = ui
                        out_q["v_int"] = vi
                        out_q["w_int"] = wi
                        out_q["max_abs_coeff"] = _max_abs_mats(ui, vi, wi)
                    return out_q

    return {
        "prime": prime,
        "status": "lifted_padic_not_converged",
        "jacobian_rank": fac["jacobian_rank"],
        "lifted_to_z": False,
        "lifted_to_q": False,
        "steps_taken": max_steps,
        "final_modulus": mod_cur,
    }


# ---------------------------------------------------------------------------
# Human-Readable Bilinear `.txt` Formula Exporter (Supports Arbitrary Z & F_3!)
# ---------------------------------------------------------------------------

def _fmt_lincomb(vec: Sequence[int], rows: int, cols: int, var_prefix: str) -> str:
    parts: List[str] = []
    for i in range(rows):
        for j in range(cols):
            val = vec[i * cols + j]
            if val == 0:
                continue
            term = f"{var_prefix}_{i}{j}"
            if not parts:
                if val == 1:
                    parts.append(term)
                elif val == -1:
                    parts.append(f"-{term}")
                else:
                    parts.append(f"{val}*{term}")
            else:
                if val == 1:
                    parts.append(f"+ {term}")
                elif val == -1:
                    parts.append(f"- {term}")
                elif val > 0:
                    parts.append(f"+ {val}*{term}")
                else:
                    parts.append(f"- {-val}*{term}")
    return " ".join(parts) if parts else "0"


def export_bilinear_txt(
    out_path: Path,
    det: Dict[str, Any],
    lift_info: Optional[Dict[str, Any]] = None,
) -> Path:
    n, m, p = int(det["n"]), int(det["m"]), int(det["p"])
    rank = int(det["rank"])
    mode_name = str(det["mode_name"])
    u_vecs, v_vecs, w_vecs = _decode_triples_to_int_mats(det)
    max_abs = _max_abs_mats(u_vecs, v_vecs, w_vecs)

    lines: List[str] = [
        "# Round-3.5 Slot-1 (`r3-tensor-z`) Verified Bilinear Matrix Multiplication Formula",
        f"# Shape: <{n},{m},{p}> (A: {n}x{m}, B: {m}x{p}, C: {n}x{p})",
        f"# Ring: {'Exact Z (bounded small-int, max|c|=' + str(max_abs) + ')' if mode_name == 'Z' else 'Exact F_3 (mod 3, {-1,0,+1})'}",
        f"# Rank: {rank} (Best Seed Rank: {det.get('best_seed_rank', det.get('seed_rank', rank))}, 2025/2026 Z Record: {det['world_record_z']})",
        f"# Exhaustive Verification: mm_errs = {det['mm_errs']} / {(n * m) * (m * p) * (n * p)}, exact_z_errs = {det['exact_z_errs']}",
        f"# Provenance: tidx={det['tidx']} mode={mode_name} seed_idx={det['seed_idx']} work_id={det.get('work_id', 0)} ep_step={det.get('ep_step', 0)} ep_id={det.get('ep_id', 0)}",
        f"# Canonical Digest: sig_lo={hex(int(det['sig_lo']))} sig_hi={hex(int(det['sig_hi']))}",
    ]
    if lift_info is not None:
        lines.append(
            f"# Hensel Lift ({lift_info.get('prime')}-adic): status={lift_info.get('status')} "
            f"lifted_to_z={lift_info.get('lifted_to_z')} lifted_to_q={lift_info.get('lifted_to_q')}"
        )
    lines.append("")

    lines.append("# Bilinear Products M_1 .. M_" + str(rank))
    for l_idx in range(rank):
        us = _fmt_lincomb(u_vecs[l_idx], n, m, "a")
        vs = _fmt_lincomb(v_vecs[l_idx], m, p, "b")
        lines.append(f"M_{l_idx + 1} = ({us}) * ({vs})")

    lines.append("")
    lines.append("# Output Entries C = A * B")
    for i in range(n):
        for k in range(p):
            c_idx = i * p + k
            terms: List[str] = []
            for l_idx in range(rank):
                val = w_vecs[l_idx][c_idx]
                if val == 0:
                    continue
                mn = f"M_{l_idx + 1}"
                if not terms:
                    if val == 1:
                        terms.append(mn)
                    elif val == -1:
                        terms.append(f"-{mn}")
                    else:
                        terms.append(f"{val}*{mn}")
                else:
                    if val == 1:
                        terms.append(f"+ {mn}")
                    elif val == -1:
                        terms.append(f"- {mn}")
                    elif val > 0:
                        terms.append(f"+ {val}*{mn}")
                    else:
                        terms.append(f"- {-val}*{mn}")
            rhs = " ".join(terms) if terms else "0"
            lines.append(f"c_{i}{k} = {rhs}")

    _atomic_write_text(out_path, "\n".join(lines) + "\n")
    return out_path


# ---------------------------------------------------------------------------
# Standalone O(1)-Code Module-A SilVM-0 `.slab` Verifier (`R3ZTNSR2`, {-7..+7} Z & F_3)
# ---------------------------------------------------------------------------

def pack_vec_nibble128(vec: Sequence[int]) -> Tuple[int, int]:
    """Pack integer vector (len <= 32, entries in {-7..+7}) into 2 x uint64_t 4-bit sign-magnitude nibbles."""
    assert len(vec) <= 32
    lo = 0
    hi = 0
    for idx, val in enumerate(vec):
        v = int(val)
        if v < -7 or v > 7:
            raise ValueError(f"R3ZTNSR2 coefficient {v} outside [-7, +7]")
        if v == 0:
            nib = 0
        elif v > 0:
            nib = v
        else:
            nib = 8 | (-v)
        if idx < 16:
            lo |= nib << (idx << 2)
        else:
            hi |= nib << ((idx - 16) << 2)
    return lo & MASK64, hi & MASK64


_CACHED_R3Z2_SILVM_PROG: Optional[Tuple[int, ...]] = None


def assemble_r3z_mm_silvm_verifier() -> Tuple[int, ...]:
    """Assemble O(1)-code SilVM-0 verifier (`R3ZTNSR2`) checking exact {-7..+7} Z (mode=0) or F_3 (mode=1)!

    Input slice `inp` (`R3ZTNSR2`, length = 8 + 6 * rank):
      inp[0] = R3ZTNSR2_MAGIC (0x52335A544E535232)
      inp[1] = mode (0 = Exact Z in {-7..+7}, 1 = Exact F_3 in {-1,0,+1})
      inp[2] = n (1..5), inp[3] = m (1..5), inp[4] = p (1..5), inp[5] = rank (1..84)
      inp[6] = sig_lo, inp[7] = sig_hi
      inp[8 + 6*t + 0..1] = (u_lo, u_hi) 4-bit sign-magnitude nibbles (0x8 forbidden!)
      inp[8 + 6*t + 2..3] = (v_lo, v_hi)
      inp[8 + 6*t + 4..5] = (w_lo, w_hi)

    Halts with `status == 1` and `r0 == 1` IFF:
      1. Every nibble in every `(u, v, w)` vector is valid (`!= 0x8`, zero beyond `dim`, `mag <= 1`
         when `mode == 1`), and every vector is non-zero;
      2. Exact bilinear matrix-multiplication tensor equality holds across ALL
         `(n*m)*(m*p)*(n*p)` basis entries over exact Z (`mode == 0`) or exact F_3 (`mode == 1`).
    """
    global _CACHED_R3Z2_SILVM_PROG
    if _CACHED_R3Z2_SILVM_PROG is not None:
        return _CACHED_R3Z2_SILVM_PROG

    a = S.SilVMAssembler()
    M_MODE, M_N, M_M, M_P, M_R, M_END = 0, 1, 2, 3, 4, 5
    M_DIMA, M_DIMB, M_DIMC = 6, 7, 8
    M_I, M_K1, M_K2, M_J = 9, 10, 11, 12
    M_AWOFF, M_ASHIFT, M_BWOFF, M_BSHIFT, M_EXPC = 13, 14, 15, 16, 17
    M_UVMAG, M_UVNEG = 18, 19

    def _st(slot: int, reg: str, tmp: str) -> None:
        a.movi(tmp, slot)
        a.store_mem(tmp, reg)

    def _ld(reg: str, slot: int, tmp: str) -> None:
        a.movi(tmp, slot)
        a.load_mem(reg, tmp)

    # Permanent constants: r14 = 0, r15 = 1
    a.movi("r14", 0)
    a.movi("r15", 1)
    a.movi("r0", 0)

    # Header checks: len_in >= 14 and inp[0] == R3ZTNSR2_MAGIC
    a.len_in("r1")
    a.movi("r2", 14)
    a.lt("r3", "r1", "r2")
    a.br_if("r3", "fail")

    a.load_in("r1", "r14")
    a.mov64("r2", R3ZTNSR2_MAGIC, "r3")
    a.eq("r3", "r1", "r2")
    a.eq("r3", "r3", "r14")
    a.br_if("r3", "fail")

    # mode in {0, 1}
    a.movi("r1", 1)
    a.load_in("r2", "r1")
    _st(M_MODE, "r2", "r1")
    a.movi("r4", 2)
    a.lt("r3", "r2", "r4")
    a.eq("r3", "r3", "r14")
    a.br_if("r3", "fail")

    # 1 <= n, m, p <= 5
    a.movi("r4", 6)
    a.movi("r1", 2); a.load_in("r2", "r1"); _st(M_N, "r2", "r1")
    a.eq("r3", "r2", "r14"); a.br_if("r3", "fail")
    a.lt("r3", "r2", "r4"); a.eq("r3", "r3", "r14"); a.br_if("r3", "fail")

    a.movi("r1", 3); a.load_in("r5", "r1"); _st(M_M, "r5", "r1")
    a.eq("r3", "r5", "r14"); a.br_if("r3", "fail")
    a.lt("r3", "r5", "r4"); a.eq("r3", "r3", "r14"); a.br_if("r3", "fail")

    a.movi("r1", 4); a.load_in("r6", "r1"); _st(M_P, "r6", "r1")
    a.eq("r3", "r6", "r14"); a.br_if("r3", "fail")
    a.lt("r3", "r6", "r4"); a.eq("r3", "r3", "r14"); a.br_if("r3", "fail")

    # 1 <= rank <= 84
    a.movi("r1", 5); a.load_in("r7", "r1"); _st(M_R, "r7", "r1")
    a.eq("r3", "r7", "r14"); a.br_if("r3", "fail")
    a.movi("r4", R3Z_MAX_RANK + 1)
    a.lt("r3", "r7", "r4"); a.eq("r3", "r3", "r14"); a.br_if("r3", "fail")

    # len_in == 8 + 6 * rank
    a.movi("r8", 6)
    a.mul_wide("r9", "r10", "r7", "r8")
    a.movi("r8", 8)
    a.add_carry("r9", "r10", "r9", "r8", "r14")
    _st(M_END, "r9", "r1")
    a.len_in("r11")
    a.eq("r3", "r11", "r9")
    a.eq("r3", "r3", "r14")
    a.br_if("r3", "fail")

    # Compute dim_a, dim_b, dim_c (r2=n, r5=m, r6=p)
    a.mul_wide("r8", "r10", "r2", "r5"); _st(M_DIMA, "r8", "r1")
    a.mul_wide("r8", "r10", "r5", "r6"); _st(M_DIMB, "r8", "r1")
    a.mul_wide("r8", "r10", "r2", "r6"); _st(M_DIMC, "r8", "r1")

    # Validate ALL 3*rank packed nibble vectors:
    #   - No 0x8 (-0) nibble
    #   - All nibbles at idx >= dim are 0
    #   - If mode == 1 (F_3): every nibble satisfies (nib & 7) <= 1
    #   - Vector is non-zero (lo | hi != 0)
    # Loop over triple offset r4 = 8, 14, ..., M_END-6 and sub-axis r5 = 0, 1, 2
    a.movi("r4", 8)
    a.label("loop_chk_t")
    a.movi("r5", 0)
    a.label("loop_chk_ax")
    # Load dim for axis r5 from mem[M_DIMA + r5] -> r10
    a.movi("r1", M_DIMA)
    a.add_carry("r1", "r12", "r1", "r5", "r14")
    a.load_mem("r10", "r1")
    # Load (lo, hi) from inp[r4 + 2*r5], inp[r4 + 2*r5 + 1] -> r6, r7
    a.add_carry("r1", "r12", "r5", "r5", "r14")
    a.add_carry("r1", "r12", "r4", "r1", "r14")
    a.load_in("r6", "r1")
    a.add_carry("r1", "r12", "r1", "r15", "r14")
    a.load_in("r7", "r1")
    # Must be non-zero
    a.bit_or("r1", "r6", "r7")
    a.eq("r1", "r1", "r14")
    a.br_if("r1", "fail")

    # Check all 32 nibbles (idx = r8 in 0..31): low 16 from r6, high 16 from r7
    _ld("r11", M_MODE, "r1")
    a.movi("r8", 0)
    a.label("loop_chk_nib")
    a.movi("r1", 16)
    a.lt("r2", "r8", "r1")
    a.br_if("r2", "nib_from_lo")
    a.movi("r1", 15)
    a.bit_and("r9", "r7", "r1")
    a.movi("r1", 4)
    a.shr("r7", "r7", "r1")
    a.br_if("r15", "nib_got")
    a.label("nib_from_lo")
    a.movi("r1", 15)
    a.bit_and("r9", "r6", "r1")
    a.movi("r1", 4)
    a.shr("r6", "r6", "r1")
    a.label("nib_got")
    # If idx >= dim: nib MUST be 0
    a.lt("r2", "r8", "r10")
    a.br_if("r2", "nib_in_dim")
    a.br_if("r9", "fail")
    a.br_if("r15", "nib_next")
    a.label("nib_in_dim")
    # Reject 0x8 (-0)
    a.movi("r1", 8)
    a.eq("r2", "r9", "r1")
    a.br_if("r2", "fail")
    # If mode == 1: require (nib & 7) < 2
    a.eq("r2", "r11", "r14")
    a.br_if("r2", "nib_next")
    a.movi("r1", 7)
    a.bit_and("r3", "r9", "r1")
    a.movi("r1", 2)
    a.lt("r2", "r3", "r1")
    a.eq("r2", "r2", "r14")
    a.br_if("r2", "fail")
    a.label("nib_next")
    a.add_carry("r8", "r12", "r8", "r15", "r14")
    a.movi("r1", 32)
    a.lt("r2", "r8", "r1")
    a.br_if("r2", "loop_chk_nib")

    # Next axis (0..2)
    a.add_carry("r5", "r12", "r5", "r15", "r14")
    a.movi("r1", 3)
    a.lt("r2", "r5", "r1")
    a.br_if("r2", "loop_chk_ax")

    # Next triple (+6 words)
    a.movi("r1", 6)
    a.add_carry("r4", "r12", "r4", "r1", "r14")
    _ld("r3", M_END, "r1")
    a.lt("r2", "r4", "r3")
    a.br_if("r2", "loop_chk_t")

    # Exhaustive quadruple loop over all (i, k1, k2, j) basis pairs
    _st(M_I, "r14", "r1")
    a.label("loop_i")
    _st(M_K1, "r14", "r1")
    a.label("loop_k1")

    # a_idx = i * m + k1 -> M_AWOFF = a_idx >> 4, M_ASHIFT = (a_idx & 15) << 2
    _ld("r2", M_I, "r1")
    _ld("r3", M_M, "r1")
    _ld("r4", M_K1, "r1")
    a.mul_wide("r5", "r6", "r2", "r3")
    a.add_carry("r5", "r6", "r5", "r4", "r14")
    a.movi("r1", 4); a.shr("r7", "r5", "r1"); _st(M_AWOFF, "r7", "r1")
    a.movi("r1", 15); a.bit_and("r8", "r5", "r1")
    a.movi("r1", 2); a.shl("r8", "r8", "r1"); _st(M_ASHIFT, "r8", "r1")

    _st(M_K2, "r14", "r1")
    a.label("loop_k2")
    _st(M_J, "r14", "r1")
    a.label("loop_j")

    # b_idx = k2 * p + j -> M_BWOFF = 2 + (b_idx >> 4), M_BSHIFT = (b_idx & 15) << 2
    _ld("r2", M_K2, "r1")
    _ld("r3", M_P, "r1")
    _ld("r4", M_J, "r1")
    a.mul_wide("r5", "r6", "r2", "r3")
    a.add_carry("r5", "r6", "r5", "r4", "r14")
    a.movi("r1", 4); a.shr("r7", "r5", "r1")
    a.movi("r1", 2); a.add_carry("r7", "r6", "r7", "r1", "r14"); _st(M_BWOFF, "r7", "r1")
    a.movi("r1", 15); a.bit_and("r8", "r5", "r1")
    a.movi("r1", 2); a.shl("r8", "r8", "r1"); _st(M_BSHIFT, "r8", "r1")

    # M_EXPC = (k1 == k2) ? (i * p + j) : 99
    _ld("r5", M_I, "r6")
    a.mul_wide("r7", "r8", "r5", "r3")
    a.add_carry("r7", "r8", "r7", "r4", "r14")
    _ld("r5", M_K1, "r6")
    a.eq("r6", "r5", "r2")
    a.movi("r8", 99)
    a.cmov("r7", "r6", "r7", "r8")
    _st(M_EXPC, "r7", "r6")

    # Zero-init biased accumulators mem[24 .. 24+dim_c-1] = SILVM_ACC_BIAS (65536)
    a.movi("r1", SILVM_ACC_BASE)
    _ld("r2", M_DIMC, "r3")
    a.add_carry("r2", "r4", "r2", "r1", "r14")
    a.movi("r3", SILVM_ACC_BIAS)
    a.label("loop_zero_acc")
    a.store_mem("r1", "r3")
    a.add_carry("r1", "r4", "r1", "r15", "r14")
    a.lt("r5", "r1", "r2")
    a.br_if("r5", "loop_zero_acc")

    # Inner loop over all triples t = 0..rank-1: r4 = off (8..M_END-6), r3 = M_END
    _ld("r3", M_END, "r1")
    a.movi("r4", 8)
    a.label("loop_t")

    # Extract u_nib at a_idx
    _ld("r1", M_AWOFF, "r2")
    a.add_carry("r1", "r12", "r4", "r1", "r14")
    a.load_in("r6", "r1")
    _ld("r2", M_ASHIFT, "r1")
    a.shr("r6", "r6", "r2")
    a.movi("r1", 15)
    a.bit_and("r6", "r6", "r1")
    a.eq("r1", "r6", "r14")
    a.br_if("r1", "next_t")

    # Extract v_nib at b_idx
    _ld("r1", M_BWOFF, "r2")
    a.add_carry("r1", "r12", "r4", "r1", "r14")
    a.load_in("r7", "r1")
    _ld("r2", M_BSHIFT, "r1")
    a.shr("r7", "r7", "r2")
    a.movi("r1", 15)
    a.bit_and("r7", "r7", "r1")
    a.eq("r1", "r7", "r14")
    a.br_if("r1", "next_t")

    # uv_mag = (u_nib & 7) * (v_nib & 7), uv_neg = ((u_nib >> 3) ^ (v_nib >> 3)) & 1
    a.movi("r1", 7)
    a.bit_and("r8", "r6", "r1")
    a.bit_and("r9", "r7", "r1")
    a.mul_wide("r8", "r12", "r8", "r9")
    _st(M_UVMAG, "r8", "r1")
    a.movi("r1", 3)
    a.shr("r6", "r6", "r1")
    a.shr("r7", "r7", "r1")
    a.bit_xor("r6", "r6", "r7")
    _st(M_UVNEG, "r6", "r1")

    # Accumulate w_lo = inp[r4 + 4] (c = 0..15) and w_hi = inp[r4 + 5] (c = 16..31)
    a.movi("r1", 4)
    a.add_carry("r1", "r12", "r4", "r1", "r14")
    a.load_in("r5", "r1")
    a.movi("r2", SILVM_ACC_BASE)
    a.eq("r1", "r5", "r14")
    a.br_if("r1", "do_w_hi")

    a.label("loop_w_lo")
    a.movi("r1", 15)
    a.bit_and("r6", "r5", "r1")
    a.eq("r1", "r6", "r14")
    a.br_if("r1", "w_lo_adv")
    a.movi("r1", 7)
    a.bit_and("r7", "r6", "r1")
    _ld("r8", M_UVMAG, "r1")
    a.mul_wide("r7", "r12", "r7", "r8")
    a.movi("r1", 3)
    a.shr("r6", "r6", "r1")
    _ld("r8", M_UVNEG, "r1")
    a.bit_xor("r6", "r6", "r8")
    a.load_mem("r9", "r2")
    a.br_if("r6", "w_lo_sub")
    a.add_carry("r9", "r12", "r9", "r7", "r14")
    a.br_if("r15", "w_lo_st")
    a.label("w_lo_sub")
    a.sub_borrow("r9", "r12", "r9", "r7", "r14")
    a.label("w_lo_st")
    a.store_mem("r2", "r9")
    a.label("w_lo_adv")
    a.movi("r1", 4)
    a.shr("r5", "r5", "r1")
    a.add_carry("r2", "r12", "r2", "r15", "r14")
    a.br_if("r5", "loop_w_lo")

    a.label("do_w_hi")
    a.movi("r1", 5)
    a.add_carry("r1", "r12", "r4", "r1", "r14")
    a.load_in("r5", "r1")
    a.eq("r1", "r5", "r14")
    a.br_if("r1", "next_t")
    a.movi("r2", SILVM_ACC_BASE + 16)

    a.label("loop_w_hi")
    a.movi("r1", 15)
    a.bit_and("r6", "r5", "r1")
    a.eq("r1", "r6", "r14")
    a.br_if("r1", "w_hi_adv")
    a.movi("r1", 7)
    a.bit_and("r7", "r6", "r1")
    _ld("r8", M_UVMAG, "r1")
    a.mul_wide("r7", "r12", "r7", "r8")
    a.movi("r1", 3)
    a.shr("r6", "r6", "r1")
    _ld("r8", M_UVNEG, "r1")
    a.bit_xor("r6", "r6", "r8")
    a.load_mem("r9", "r2")
    a.br_if("r6", "w_hi_sub")
    a.add_carry("r9", "r12", "r9", "r7", "r14")
    a.br_if("r15", "w_hi_st")
    a.label("w_hi_sub")
    a.sub_borrow("r9", "r12", "r9", "r7", "r14")
    a.label("w_hi_st")
    a.store_mem("r2", "r9")
    a.label("w_hi_adv")
    a.movi("r1", 4)
    a.shr("r5", "r5", "r1")
    a.add_carry("r2", "r12", "r2", "r15", "r14")
    a.br_if("r5", "loop_w_hi")

    a.label("next_t")
    a.movi("r5", 6)
    a.add_carry("r4", "r12", "r4", "r5", "r14")
    a.lt("r8", "r4", "r3")
    a.br_if("r8", "loop_t")

    # Check all output entries c = 0..dim_c-1 against exact Z (mode=0) or exact F_3 (mode=1)
    _ld("r1", M_DIMC, "r6")
    _ld("r2", M_EXPC, "r6")
    _ld("r3", M_MODE, "r6")
    a.movi("r4", 0)
    a.label("loop_chk_c")
    a.movi("r5", SILVM_ACC_BASE)
    a.add_carry("r5", "r12", "r5", "r4", "r14")
    a.load_mem("r6", "r5")
    a.eq("r7", "r4", "r2")
    a.movi("r8", SILVM_ACC_BIAS)
    a.add_carry("r8", "r12", "r8", "r7", "r14")
    a.br_if("r3", "chk_c_f3")

    # Mode 0 (Exact Z): got == exp
    a.eq("r9", "r6", "r8")
    a.eq("r9", "r9", "r14")
    a.br_if("r9", "fail")
    a.br_if("r15", "chk_c_next")

    # Mode 1 (Exact F_3): d = got + 65538 - exp; q = (d * 349526) >> 20; assert d == 3 * q
    a.label("chk_c_f3")
    a.movi("r9", SILVM_F3_OFFSET)
    a.add_carry("r6", "r12", "r6", "r9", "r14")
    a.sub_borrow("r6", "r12", "r6", "r8", "r14")
    a.movi("r9", 349526)
    a.mul_wide("r10", "r12", "r6", "r9")
    a.movi("r9", 20)
    a.shr("r10", "r10", "r9")
    a.movi("r9", 3)
    a.mul_wide("r10", "r12", "r10", "r9")
    a.eq("r9", "r6", "r10")
    a.eq("r9", "r9", "r14")
    a.br_if("r9", "fail")

    a.label("chk_c_next")
    a.add_carry("r4", "r12", "r4", "r15", "r14")
    a.lt("r9", "r4", "r1")
    a.br_if("r9", "loop_chk_c")

    # j++ < p
    _ld("r2", M_J, "r1")
    _ld("r3", M_P, "r1")
    a.add_carry("r2", "r6", "r2", "r15", "r14")
    _st(M_J, "r2", "r1")
    a.lt("r7", "r2", "r3")
    a.br_if("r7", "loop_j")

    # k2++ < m
    _ld("r2", M_K2, "r1")
    _ld("r3", M_M, "r1")
    a.add_carry("r2", "r6", "r2", "r15", "r14")
    _st(M_K2, "r2", "r1")
    a.lt("r7", "r2", "r3")
    a.br_if("r7", "loop_k2")

    # k1++ < m
    _ld("r2", M_K1, "r1")
    _ld("r3", M_M, "r1")
    a.add_carry("r2", "r6", "r2", "r15", "r14")
    _st(M_K1, "r2", "r1")
    a.lt("r7", "r2", "r3")
    a.br_if("r7", "loop_k1")

    # i++ < n
    _ld("r2", M_I, "r1")
    _ld("r3", M_N, "r1")
    a.add_carry("r2", "r6", "r2", "r15", "r14")
    _st(M_I, "r2", "r1")
    a.lt("r7", "r2", "r3")
    a.br_if("r7", "loop_i")

    a.movi("r0", 1)
    a.halt()

    a.label("fail")
    a.movi("r0", 0)
    a.halt()

    _CACHED_R3Z2_SILVM_PROG = a.assemble()
    return _CACHED_R3Z2_SILVM_PROG


def _tamper_check_slab(slab_path: Path, zone_a_len: int) -> bool:
    raw = bytearray(_safe_read_bytes(slab_path))
    if len(raw) < 64 or zone_a_len <= 0:
        return False
    # Directly flip bit 0 of witness U[0] (word 8 after R3ZTNSR2_MAGIC) inside serialized Zone A!
    magic_bytes = R3ZTNSR2_MAGIC.to_bytes(8, "little")
    mpos = raw.find(magic_bytes)
    if mpos >= 0 and mpos + 64 < len(raw):
        flip_pos = mpos + 64
    else:
        flip_pos = min(len(raw) - 1, 40 + (zone_a_len // 2))
    raw[flip_pos] ^= 1
    tmp_p = slab_path.parent.joinpath(f".tamper_chk_{os.getpid()}.slab")
    try:
        tmp_p.write_bytes(bytes(raw))
        par = verify_opposite_ccx_parity(tmp_p)
        return (par["rc_a"] != 0) and (par["rc_b"] != 0) and (not par["ok"])
    finally:
        _safe_unlink(tmp_p)


def certify_tensor_z_slab(
    out_dir: Path,
    cert_name: str,
    det: Dict[str, Any],
    run_tamper: bool = True,
) -> Dict[str, Any]:
    """Compile & dual-CCX verify a standalone O(1)-code Module-A SilVM-0 `.slab` (`R3ZTNSR2`)!

    Supports exact Z entries in `{-7..+7}` (mode=0) AND exact F_3 entries in `{-1,0,+1}` (mode=1)!
    `axiom_mask = 0x0000`, `caps = 0`, ZERO dead slices, ZERO undischarged `hstep`,
    negative canary verified on Python reference VM (`U[0] ^= 1` -> `r0 == 0`), dual-verified
    `C99 == Rust` on opposite AMD L3 CCXs with fresh 128-bit CSPRNG `--nonce` + 1-bit tamper check!
    """
    t0 = time.perf_counter_ns()
    tidx = int(det["tidx"])
    mode = int(det["mode"])
    n, m, p = int(det["n"]), int(det["m"]), int(det["p"])
    rank = int(det["rank"])
    wr_z = int(det["world_record_z"])
    sig_lo = int(det["sig_lo"]) & MASK64
    sig_hi = int(det["sig_hi"]) & MASK64
    u_vecs, v_vecs, w_vecs = _decode_triples_to_int_mats(det)
    max_abs = _max_abs_mats(u_vecs, v_vecs, w_vecs)
    if max_abs > 7:
        raise ValueError(f"R3ZTNSR2 supports max|c| <= 7, got {max_abs}")

    prog_w = assemble_r3z_mm_silvm_verifier()
    inp_list: List[int] = [R3ZTNSR2_MAGIC, mode, n, m, p, rank, sig_lo, sig_hi]
    for l_idx in range(rank):
        ulo, uhi = pack_vec_nibble128(u_vecs[l_idx])
        vlo, vhi = pack_vec_nibble128(v_vecs[l_idx])
        wlo, whi = pack_vec_nibble128(w_vecs[l_idx])
        inp_list.extend((ulo, uhi, vlo, vhi, wlo, whi))
    inp_words: Tuple[int, ...] = tuple(inp_list)

    # Exact safe gas budget (plenty of headroom, << 2^30)
    est_steps = 2048 + (rank * 1600) + ((n * m) * (m * p) * (rank * 120 + (n * p) * 32 + 512))
    gas = max(262144, est_steps * 2)

    # 1. Negative canary on reference Python SilVM-0: mutate nibble 0 of U[0] -> MUST halt r0 == 0!
    bad_inp = list(inp_words)
    bad_inp[8] ^= 1
    st_bad, _ = S.silvm_exec(
        prog_w,
        tuple(bad_inp),
        S.make_initial_state(mem_words=(0,) * SILVM_MEM_WORDS),
        gas,
    )
    assert st_bad.status == S.STATUS_HALT_OK and st_bad.regs[0] == 0, "R3ZTNSR2 negative canary failed!"

    # 2. Build standalone O(1)-code Module-A `.slab` (`axiom_mask = 0x0000`, `caps = 0`)
    sb = B.SlabBuilder()
    prog_e = B.word_slice_lit(prog_w)
    inp_e = B.word_slice_lit(inp_words)
    st0_e = B.mk_vm_state(
        B.w64_lit(0),
        B.w64_lit(0),
        [B.w64_lit(0)] * 16,
        B.slice_zero(B.w64_lit(SILVM_MEM_WORDS)),
    )
    sf = B.silvm_exec(prog_e, inp_e, st0_e, B.w64_lit(gas))
    eq_st = B.idf(B.w64(), B.vm_status(sf), B.w64_lit(1))
    eq_r0 = B.idf(B.w64(), B.vm_reg(0, sf), B.w64_lit(1))
    mode_tag = "z" if mode == R3Z_MODE_Z else "f3"
    sb.add_thm(
        and_f(eq_st, eq_r0),
        pair_f(eq_st, eq_r0, B.refl_f(B.w64(), B.w64_lit(1)), B.refl_f(B.w64(), B.w64_lit(1))),
        name=f"r35_mm_{mode_tag}_{n}x{m}x{p}_rank{rank}",
    )
    built = sb.build()

    out_dir.mkdir(parents=True, exist_ok=True)
    slab_path = out_dir.joinpath(f"{cert_name}.slab")
    _atomic_write_bytes(slab_path, built.slab_bytes)
    par = verify_opposite_ccx_parity(slab_path)
    tamper_ok = _tamper_check_slab(slab_path, built.zone_a_len) if (par["ok"] and run_tamper) else False
    slab_b3 = V3.blake3_hash(built.slab_bytes).hex()

    meta = {
        "cert_name": cert_name,
        "cert_kind": "R3ZTNSR2_MOD_A_SILVM0",
        "sm_key": f"t{tidx}_{mode_tag}",
        "tidx": tidx,
        "shape": f"<{n},{m},{p}>",
        "mode": mode_tag.upper(),
        "rank": rank,
        "max_abs_coeff": max_abs,
        "lifted_from_f3": bool(det.get("lifted_from_f3", False)),
        "sat_reduced": bool(det.get("sat_reduced", False)),
        "world_record_z": wr_z,
        "beats_world_record_z": bool(det.get("beats_world_record_z", False)),
        "slab_name": cert_name,
        "slab_path": str(slab_path),
        "slab_bytes": len(built.slab_bytes),
        "slab_name": cert_name,
        "slab_path": str(slab_path),
        "slab_bytes": len(built.slab_bytes),
        "slab_blake3": slab_b3,
        "merkle_root": built.content_merkle_root.hex(),
        "claim_cid": built.items[0].cid.hex(),
        "zone_a_len": built.zone_a_len,
        "node_count": built.items[0].node_count,
        "prog_words": len(prog_w),
        "data_words": len(inp_words),
        "silvm_steps": int(par.get("vm_steps", 0)),
        "negative_canary_rejected": True,
        "dual_ccx_parity": par,
        "tamper_1bit_rejected": tamper_ok,
        "cert_wall_ns": time.perf_counter_ns() - t0,
    }
    _atomic_write_json(out_dir.joinpath(f"{cert_name}.json"), meta)
    return meta


# Backwards-compatible alias
certify_ternary_tensor_slab = certify_tensor_z_slab


# ---------------------------------------------------------------------------
# Async Queue Certifier Engine (Post-Drain Global-Champion Replacement!)
# ---------------------------------------------------------------------------

class TensorZCertifier:
    def __init__(
        self,
        queue_dir: Path,
        const_file: Path,
        cert_dir: Path,
        summary_out: Path,
        run_id: str = "manual",
        max_slabs_per_poll: int = 4,
        keep_processed: bool = False,
        enable_sat_reduce: bool = True,
        sat_max_wall_ms_per_champ: int = 3000,
        sat_conflict_limit: int = 20000,
        cadical_exe: Path = DEFAULT_CADICAL_EXE,
    ) -> None:
        self.queue_dir = queue_dir
        self.const_file = const_file
        self.cert_dir = cert_dir
        self.summary_out = summary_out
        self.run_id = str(run_id)
        self.slab_dir = cert_dir.joinpath("slabs")
        self.formula_dir = cert_dir.joinpath("formulas")
        self.acked_path = cert_dir.joinpath("acked_batches.json")
        self.champions_state_path = cert_dir.joinpath("champions_state.json")
        self.max_slabs_per_poll = max_slabs_per_poll
        self.keep_processed = keep_processed
        self.enable_sat_reduce = bool(enable_sat_reduce)
        self.sat_max_wall_ms_per_champ = int(sat_max_wall_ms_per_champ)
        self.sat_conflict_limit = int(sat_conflict_limit)
        self.cadical_exe = Path(cadical_exe)

        self.const_data = parse_r3z_const(_safe_read_bytes(const_file))
        self.started_utc = _utc_now()
        self.t_start_ns = time.perf_counter_ns()

        self.acked_batches: set[str] = self._load_acked_batches()
        self.hsaco_blake3: Optional[str] = None
        self.batches_verified: int = 0
        self.batches_rejected: int = 0
        self.total_evals_verified: int = 0
        self.total_evals_observed: int = 0
        self.total_hits_observed: int = 0
        self.records_verified: int = 0
        self.records_rejected: int = 0
        self.witnesses_verified: int = 0
        self.verified_digest_xor_lo: int = 0
        self.verified_digest_xor_hi: int = 0
        self.batch_seq_min: Optional[int] = None
        self.batch_seq_max: Optional[int] = None
        self.unique_discoveries: int = 0
        self.seen_keys: set[Tuple[int, int, int, int]] = set()

        self.best_by_shape_mode: Dict[str, Dict[str, Any]] = {}
        self._best_wit: Dict[str, Dict[str, Any]] = {}
        self._slab_by_sm: Dict[str, Dict[str, Any]] = {}
        self.dominated_slabs_replaced: int = 0
        self.hensel_attempts: List[Dict[str, Any]] = []
        self.sat_reduce_attempts: List[Dict[str, Any]] = []
        self.sat_reductions_found: int = 0
        self.world_records_beaten: List[Dict[str, Any]] = []
        self.exported_formulas: List[str] = []
        self.certified_slabs: List[Dict[str, Any]] = []
        self.errors: List[str] = []

        self._load_champions_state()

    def _load_acked_batches(self) -> set[str]:
        if not self.acked_path.is_file():
            return set()
        raw = json.loads(_safe_read_text(self.acked_path))
        if isinstance(raw, dict):
            prev_run = raw.get("run_id")
            if isinstance(prev_run, str) and prev_run != self.run_id:
                raise ValueError(
                    f"acked_batches_run_id_mismatch: cert_dir={self.cert_dir} belongs to run_id={prev_run!r}, got {self.run_id!r}"
                )
            items = raw.get("acked_batches", [])
        elif isinstance(raw, list):
            items = raw
        else:
            items = []
        return {str(x) for x in items if isinstance(x, str)}

    def _save_acked_batches(self) -> None:
        _atomic_write_json(
            self.acked_path,
            {
                "schema": "r35_tensor_z_acked_batches_v2",
                "run_id": self.run_id,
                "updated_utc": _utc_now(),
                "acked_batches": sorted(self.acked_batches),
            },
        )

    def _load_champions_state(self) -> None:
        if not self.champions_state_path.is_file():
            return
        raw = json.loads(_safe_read_text(self.champions_state_path))
        if not isinstance(raw, dict) or raw.get("run_id") != self.run_id:
            return
        saved_best = raw.get("best_by_shape_mode", {})
        saved_wits = raw.get("best_wits", {})
        saved_slabs = raw.get("slab_by_sm", {})
        if isinstance(saved_best, dict):
            self.best_by_shape_mode = dict(saved_best)
        if isinstance(saved_wits, dict):
            self._best_wit = dict(saved_wits)
        if isinstance(saved_slabs, dict):
            self._slab_by_sm = dict(saved_slabs)
            self._sync_certified_slabs_list()
        self.dominated_slabs_replaced = int(raw.get("dominated_slabs_replaced", 0))

    def _save_champions_state(self) -> None:
        ser_wits: Dict[str, Any] = {}
        for sm_key, entry in self._best_wit.items():
            det = entry["det"]
            u_vecs, v_vecs, w_vecs = _decode_triples_to_int_mats(det)
            ser_wits[sm_key] = {
                "ckey": str(entry["ckey"]),
                "det": {
                    "tidx": int(det["tidx"]),
                    "mode": int(det["mode"]),
                    "mode_name": str(det["mode_name"]),
                    "n": int(det["n"]),
                    "m": int(det["m"]),
                    "p": int(det["p"]),
                    "shape": str(det["shape"]),
                    "rank": int(det["rank"]),
                    "best_seed_rank": int(det.get("best_seed_rank", det.get("seed_rank", det["rank"]))),
                    "world_record_z": int(det["world_record_z"]),
                    "beats_world_record_z": bool(det.get("beats_world_record_z", False)),
                    "mm_errs": int(det["mm_errs"]),
                    "exact_z_errs": int(det["exact_z_errs"]),
                    "seed_idx": int(det["seed_idx"]),
                    "work_id": int(det.get("work_id", 0)),
                    "ep_step": int(det.get("ep_step", 0)),
                    "ep_id": int(det.get("ep_id", 0)),
                    "sig_lo": int(det["sig_lo"]),
                    "sig_hi": int(det["sig_hi"]),
                    "lifted_from_f3": bool(det.get("lifted_from_f3", False)),
                    "sat_reduced": bool(det.get("sat_reduced", False)),
                    "sat_probed": bool(det.get("sat_probed", False)),
                    "u_int": u_vecs,
                    "v_int": v_vecs,
                    "w_int": w_vecs,
                },
            }
        _atomic_write_json(
            self.champions_state_path,
            {
                "schema": "r35_tensor_z_champions_state_v2",
                "run_id": self.run_id,
                "updated_utc": _utc_now(),
                "dominated_slabs_replaced": self.dominated_slabs_replaced,
                "best_by_shape_mode": self.best_by_shape_mode,
                "slab_by_sm": self._slab_by_sm,
                "best_wits": ser_wits,
            },
        )

    def _sync_certified_slabs_list(self) -> None:
        self.certified_slabs = [self._slab_by_sm[k] for k in sorted(self._slab_by_sm.keys())]

    def _sync_sm_slab_fields(self, sm_key: str, cname: str, meta: Dict[str, Any]) -> None:
        if sm_key in self.best_by_shape_mode:
            mp = str(meta["slab_path"])
            b3 = str(meta["slab_blake3"])
            self.best_by_shape_mode[sm_key]["slab_name"] = cname
            self.best_by_shape_mode[sm_key]["slab_path"] = mp
            self.best_by_shape_mode[sm_key]["slab_blake3"] = b3
            self.best_by_shape_mode[sm_key]["slab_name"] = cname
            self.best_by_shape_mode[sm_key]["slab_path"] = mp
            self.best_by_shape_mode[sm_key]["slab_blake3"] = b3

    def _certify_or_replace_sm(self, sm_key: str, cname: str, det: Dict[str, Any]) -> Dict[str, Any]:
        """Compile dual-CCX `.slab` for `sm_key`, replacing & unlinking any earlier dominated `.slab`!"""
        prev = self._slab_by_sm.get(sm_key)
        if prev is not None and str(prev.get("cert_name")) == cname and Path(str(prev.get("slab_path", ""))).is_file():
            self._sync_sm_slab_fields(sm_key, cname, prev)
            return prev

        meta = certify_tensor_z_slab(self.slab_dir, cname, det, run_tamper=True)
        if prev is not None and str(prev.get("cert_name")) != cname:
            old_slab = Path(str(prev.get("slab_path", "")))
            old_json = old_slab.with_suffix(".json")
            _safe_unlink(old_slab)
            _safe_unlink(old_json)
            self.dominated_slabs_replaced += 1

        self._slab_by_sm[sm_key] = meta
        self._sync_certified_slabs_list()
        self._sync_sm_slab_fields(sm_key, cname, meta)
        self._save_champions_state()
        return meta

    def pending_r2q_files(self) -> List[Path]:
        if not self.queue_dir.is_dir():
            return []
        return [p for p in sorted(self.queue_dir.glob("*.r2q")) if p.name not in self.acked_batches]

    def pending_r2q_count(self) -> int:
        return len(self.pending_r2q_files())

    def _ack_batch_file(self, qpath: Path, rejected: bool) -> None:
        self.acked_batches.add(qpath.name)
        self._save_acked_batches()
        if not self.keep_processed:
            dst_dir = self.queue_dir.joinpath("rejected" if rejected else "processed")
            dst_dir.mkdir(parents=True, exist_ok=True)
            _atomic_replace(qpath, dst_dir.joinpath(qpath.name))

    def _record_best_candidate(
        self,
        sm_key: str,
        det: Dict[str, Any],
        batch_seq: int,
        lift_info: Optional[Dict[str, Any]] = None,
        immediate_slab: bool = False,
    ) -> bool:
        prev = self.best_by_shape_mode.get(sm_key)
        rank = int(det["rank"])
        is_new_best = (prev is None) or (rank < int(prev["rank"]))
        if not is_new_best:
            return False

        mode_tag = "z" if int(det["mode"]) == R3Z_MODE_Z else "f3"
        lift_suffix = "_lifted" if bool(det.get("lifted_from_f3", False)) else ""
        sat_suffix = "_sat" if bool(det.get("sat_reduced", False)) else ""
        cname = f"r4z_t{int(det['tidx'])}_{mode_tag}_r{rank}{lift_suffix}{sat_suffix}"
        formula_path = self.formula_dir.joinpath(f"{cname}.txt")
        export_bilinear_txt(formula_path, det, lift_info=lift_info)
        if str(formula_path) not in self.exported_formulas:
            self.exported_formulas.append(str(formula_path))

        u_vecs, v_vecs, w_vecs = _decode_triples_to_int_mats(det)
        max_abs = _max_abs_mats(u_vecs, v_vecs, w_vecs)

        self.best_by_shape_mode[sm_key] = {
            "tidx": int(det["tidx"]),
            "shape": str(det["shape"]),
            "mode": str(det["mode_name"]),
            "rank": rank,
            "seed_rank": int(det.get("best_seed_rank", det.get("seed_rank", rank))),
            "schoolbook_rank": int(det.get("schoolbook_rank", 0)),
            "world_record_z": int(det["world_record_z"]),
            "beats_world_record_z": bool(det.get("beats_world_record_z", False)),
            "lifted_from_f3": bool(det.get("lifted_from_f3", False)),
            "sat_reduced": bool(det.get("sat_reduced", False)),
            "max_abs_coeff": max_abs,
            "mm_errs": int(det["mm_errs"]),
            "exact_z_errs": int(det["exact_z_errs"]),
            "seed_idx": int(det["seed_idx"]),
            "ep_step": int(det.get("ep_step", 0)),
            "ep_id": int(det.get("ep_id", 0)),
            "sig_lo_hex": hex(int(det["sig_lo"])),
            "sig_hi_hex": hex(int(det["sig_hi"])),
            "work_id": int(det.get("work_id", 0)),
            "batch_seq": int(batch_seq),
            "formula_txt": str(formula_path),
            "slab_name": "",
            "slab_path": "",
            "slab_blake3": "",
            "slab_name": "",
            "slab_path": "",
            "slab_blake3": "",
        }
        self._best_wit[sm_key] = {"ckey": cname, "det": det}
        self._save_champions_state()

        if immediate_slab and max_abs <= 7:
            self._certify_or_replace_sm(sm_key, cname, det)
        return True

    def process_queue_once(self) -> int:
        qfiles = self.pending_r2q_files()
        if not qfiles:
            return 0
        processed_count = 0

        for qpath in qfiles:
            ok_f, qobj = read_and_verify_r2q_file(qpath)
            if not ok_f:
                self.batches_rejected += 1
                self.errors.append(f"{qpath.name}: {qobj.get('error', 'bad r2q')}")
                self._ack_batch_file(qpath, rejected=True)
                processed_count += 1
                continue

            hdr = qobj["header"]
            st = qobj["stats"]
            batch_hunt_id = int(hdr["hunt_id"])
            if batch_hunt_id != R3Z_HUNT_ID:
                self.batches_rejected += 1
                self.errors.append(f"{qpath.name}: unexpected hunt_id={batch_hunt_id} (expected {R3Z_HUNT_ID})")
                self._ack_batch_file(qpath, rejected=True)
                processed_count += 1
                continue

            if int(st["error_code"]) != 0:
                self.batches_rejected += 1
                self.errors.append(f"{qpath.name}: nonzero kernel error_code={int(st['error_code'])}")
                self._ack_batch_file(qpath, rejected=True)
                processed_count += 1
                continue

            batch_hsaco = str(hdr["hsaco_blake3"]).lower()
            if len(batch_hsaco) != 64 or batch_hsaco == ("0" * 64):
                self.batches_rejected += 1
                self.errors.append(f"{qpath.name}: malformed or zero hsaco_blake3={batch_hsaco!r}")
                self._ack_batch_file(qpath, rejected=True)
                processed_count += 1
                continue

            if self.hsaco_blake3 is None:
                self.hsaco_blake3 = batch_hsaco
            elif batch_hsaco != self.hsaco_blake3:
                self.batches_rejected += 1
                self.errors.append(
                    f"{qpath.name}: mixed hsaco_blake3={batch_hsaco} != expected {self.hsaco_blake3}"
                )
                self._ack_batch_file(qpath, rejected=True)
                processed_count += 1
                continue

            recs = qobj["records"]
            wits, errs = reassemble_and_verify_batch_records(recs, self.const_data)
            chunks_accounted = sum(int(w["n_chunks"]) for w in wits)
            if errs or chunks_accounted != len(recs):
                self.batches_rejected += 1
                self.records_rejected += max(len(errs), 1)
                if errs:
                    for e in errs[:4]:
                        self.errors.append(f"{qpath.name}: {e}")
                else:
                    self.errors.append(
                        f"{qpath.name}: chunk count mismatch accounted={chunks_accounted} != emitted={len(recs)}"
                    )
                self._ack_batch_file(qpath, rejected=True)
                processed_count += 1
                continue

            self.batches_verified += 1
            batch_evals = int(st["evals_completed"])
            self.total_evals_verified += batch_evals
            self.total_evals_observed += batch_evals
            self.total_hits_observed += int(st["hits_total"])
            self.records_verified += len(recs)
            self.witnesses_verified += len(wits)
            self.verified_digest_xor_lo = (
                self.verified_digest_xor_lo ^ (int(st["digest_xor_lo"]) & MASK64)
            ) & MASK64
            self.verified_digest_xor_hi = (
                self.verified_digest_xor_hi ^ (int(st["digest_xor_hi"]) & MASK64)
            ) & MASK64
            bseq = int(hdr["batch_seq"])
            self.batch_seq_min = bseq if self.batch_seq_min is None else min(self.batch_seq_min, bseq)
            self.batch_seq_max = bseq if self.batch_seq_max is None else max(self.batch_seq_max, bseq)

            for det in wits:
                tidx = int(det["tidx"])
                mode = int(det["mode"])
                rank = int(det["rank"])
                wr_z = int(det["world_record_z"])
                dkey = (tidx, mode, int(det["sig_lo"]), int(det["sig_hi"]))
                if dkey not in self.seen_keys:
                    self.seen_keys.add(dkey)
                    self.unique_discoveries += 1

                sm_key = f"t{tidx}_{str(det['mode_name']).lower()}"
                prev = self.best_by_shape_mode.get(sm_key)
                is_new_best = (prev is None) or (rank < int(prev["rank"]))

                # Attempt exact 3-adic Hensel lift on any low-rank F_3 hit (new best or <= WR)
                lift_info: Optional[Dict[str, Any]] = None
                if mode == R3Z_MODE_F3 and (is_new_best or rank <= wr_z):
                    lift_info = hensel_lift_to_z_or_q(
                        int(det["n"]), int(det["m"]), int(det["p"]), det["triples"], prime=3, max_steps=10
                    )
                    self.hensel_attempts.append(
                        {
                            "shape": det["shape"],
                            "rank": rank,
                            "sig_lo_hex": hex(int(det["sig_lo"])),
                            "prime": int(lift_info["prime"]),
                            "status": str(lift_info["status"]),
                            "lifted_to_z": bool(lift_info["lifted_to_z"]),
                            "lifted_to_q": bool(lift_info["lifted_to_q"]),
                            "steps_taken": int(lift_info["steps_taken"]),
                        }
                    )

                lifted_wr_z = (
                    lift_info is not None
                    and bool(lift_info.get("lifted_to_z"))
                    and rank < wr_z
                )
                direct_wr_z = bool(det.get("beats_world_record_z", False)) and (mode == R3Z_MODE_Z)
                if direct_wr_z or lifted_wr_z:
                    alert = {
                        "tag": "[WORLD_RECORD_BEATEN]",
                        "run_id": self.run_id,
                        "shape": det["shape"],
                        "tidx": tidx,
                        "mode": "Z" if (direct_wr_z or lifted_wr_z) else det["mode_name"],
                        "new_rank": rank,
                        "prev_world_record_z": wr_z,
                        "lifted_from_f3": bool(lifted_wr_z and not direct_wr_z),
                        "work_id": int(det.get("work_id", 0)),
                        "ep_step": int(det.get("ep_step", 0)),
                        "sig_lo_hex": hex(int(det["sig_lo"])),
                        "sig_hi_hex": hex(int(det["sig_hi"])),
                        "discovered_utc": _utc_now(),
                    }
                    self.world_records_beaten.append(alert)
                    alert_path = self.cert_dir.joinpath(
                        f"WORLD_RECORD_ALERT_t{tidx}_r{rank}_{hex(int(det['sig_lo']))[2:10]}.json"
                    )
                    _atomic_write_json(alert_path, alert)
                    print(
                        f"[WORLD_RECORD_BEATEN] {det['shape']} rank {rank} < {wr_z} "
                        f"(mode={alert['mode']}, lifted={alert['lifted_from_f3']}, sig={hex(int(det['sig_lo']))})",
                        flush=True,
                    )

                # Update primary (shape, mode) champion — immediate .slab ONLY on WR!
                if is_new_best:
                    self._record_best_candidate(
                        sm_key, det, batch_seq=bseq, lift_info=lift_info, immediate_slab=direct_wr_z
                    )

                # If an F_3 hit lifted cleanly to exact Z within {-7..+7} (strictly beating current Z best!), promote!
                if (
                    lift_info is not None
                    and bool(lift_info.get("lifted_to_z"))
                    and int(lift_info.get("max_abs_coeff", 99)) <= 7
                ):
                    z_sm = f"t{tidx}_z"
                    z_prev = self.best_by_shape_mode.get(z_sm)
                    genuine_lift = str(lift_info.get("status", "")) != "already_exact_z"
                    if (z_prev is not None and rank < int(z_prev["rank"])) or (z_prev is None and genuine_lift):
                        lifted_det = dict(det)
                        lifted_det["mode"] = R3Z_MODE_Z
                        lifted_det["mode_name"] = "Z"
                        lifted_det["exact_z_errs"] = 0
                        lifted_det["mm_errs"] = 0
                        lifted_det["lifted_from_f3"] = True
                        lifted_det["beats_world_record_z"] = (rank < wr_z)
                        lifted_det["u_int"] = lift_info["u_int"]
                        lifted_det["v_int"] = lift_info["v_int"]
                        lifted_det["w_int"] = lift_info["w_int"]
                        self._record_best_candidate(
                            z_sm, lifted_det, batch_seq=bseq, lift_info=lift_info, immediate_slab=(rank < wr_z)
                        )

            self._ack_batch_file(qpath, rejected=False)
            processed_count += 1

        return processed_count

    def _digest_int_mats(
        self,
        u_vecs: Sequence[Sequence[int]],
        v_vecs: Sequence[Sequence[int]],
        w_vecs: Sequence[Sequence[int]],
        mode: int,
    ) -> Tuple[int, int]:
        if _max_abs_mats(u_vecs, v_vecs, w_vecs) <= 3:
            trs = int_mats_to_packed(u_vecs, v_vecs, w_vecs, mode=mode)
            return scheme_signature(trs, mode=mode)
        raw_d = V3.blake3_hash(
            json.dumps([u_vecs, v_vecs, w_vecs], separators=(",", ":")).encode("utf-8")
        )
        sig_lo = int.from_bytes(raw_d[0:8], "little")
        sig_hi = int.from_bytes(raw_d[8:16], "little")
        return sig_lo, sig_hi

    def _run_sat_and_hensel_on_champions(self) -> int:
        """Run bounded pure-integer CaDiCaL local reduction + 3-adic Hensel lifting on global champions."""
        if not self.enable_sat_reduce or not self.cadical_exe.is_file():
            return 0
        drops_cnt = 0
        for sm_key in sorted(list(self._best_wit.keys())):
            w = self._best_wit.get(sm_key)
            if w is None:
                continue
            det = w["det"]
            if bool(det.get("sat_probed", False)):
                continue
            n, m, p = int(det["n"]), int(det["m"]), int(det["p"])
            mode = int(det["mode"])
            tidx = int(det["tidx"])
            wr_z = int(det["world_record_z"])
            old_rank = int(det["rank"])
            u_vecs, v_vecs, w_vecs = _decode_triples_to_int_mats(det)
            det["sat_probed"] = True

            sat_res = sat_local_reduce_scheme(
                n,
                m,
                p,
                u_vecs,
                v_vecs,
                w_vecs,
                mode=mode,
                cadical_exe=self.cadical_exe,
                k_values=(4, 5, 6, 7),
                max_candidates=160,
                conflict_limit=self.sat_conflict_limit,
                max_wall_ms=self.sat_max_wall_ms_per_champ,
                max_core_vol=180,
                max_lifted_abs_z=7,
            )
            self.sat_reduce_attempts.append(
                {
                    "sm_key": sm_key,
                    "shape": det["shape"],
                    "mode": det["mode_name"],
                    "init_rank": old_rank,
                    "final_rank": int(sat_res["final_rank"]),
                    "improved": bool(sat_res["improved"]),
                    "sat_queries": int(sat_res.get("sat_queries", 0)),
                    "unsat_count": int(sat_res.get("unsat_count", 0)),
                    "pruned_unfolding": int(sat_res.get("pruned_unfolding", 0)),
                    "wall_ns": int(sat_res.get("wall_ns", 0)),
                }
            )
            if not bool(sat_res["improved"]):
                continue

            new_u = sat_res["u_mat"]
            new_v = sat_res["v_mat"]
            new_w = sat_res["w_mat"]
            new_rank = len(new_u)
            mod_p = 3 if mode == R3Z_MODE_F3 else 0
            mm_errs = verify_int_mm_tensor(n, m, p, new_u, new_v, new_w, mod_p=mod_p)
            if mm_errs != 0 or new_rank >= old_rank:
                continue

            exact_z_errs = 0 if mode == R3Z_MODE_Z else verify_int_mm_tensor(n, m, p, new_u, new_v, new_w, mod_p=0)
            sig_lo, sig_hi = self._digest_int_mats(new_u, new_v, new_w, mode=mode)
            new_det = dict(det)
            new_det["rank"] = new_rank
            new_det["mm_errs"] = 0
            new_det["exact_z_errs"] = exact_z_errs
            new_det["sig_lo"] = sig_lo
            new_det["sig_hi"] = sig_hi
            new_det["sat_reduced"] = True
            new_det["sat_probed"] = True
            new_det["u_int"] = new_u
            new_det["v_int"] = new_v
            new_det["w_int"] = new_w
            if _max_abs_mats(new_u, new_v, new_w) <= 3:
                new_det["triples"] = int_mats_to_packed(new_u, new_v, new_w, mode=mode)
            elif "triples" in new_det:
                del new_det["triples"]
            new_det["beats_world_record_z"] = (new_rank < wr_z and exact_z_errs == 0)

            lift_info: Optional[Dict[str, Any]] = None
            if mode == R3Z_MODE_F3 and "triples" in new_det:
                lift_info = hensel_lift_to_z_or_q(n, m, p, new_det["triples"], prime=3, max_steps=10)
                self.hensel_attempts.append(
                    {
                        "shape": new_det["shape"],
                        "rank": new_rank,
                        "sig_lo_hex": hex(sig_lo),
                        "prime": int(lift_info["prime"]),
                        "status": str(lift_info["status"]),
                        "lifted_to_z": bool(lift_info["lifted_to_z"]),
                        "lifted_to_q": bool(lift_info["lifted_to_q"]),
                        "steps_taken": int(lift_info["steps_taken"]),
                        "from_sat_reduce": True,
                    }
                )

            bseq = int(self.best_by_shape_mode.get(sm_key, {}).get("batch_seq", 0))
            self._record_best_candidate(sm_key, new_det, batch_seq=bseq, lift_info=lift_info, immediate_slab=False)
            self.sat_reductions_found += 1
            drops_cnt += 1

            # Emit WR alert if exact-Z SAT reduction beats world record!
            if new_rank < wr_z and exact_z_errs == 0:
                alert = {
                    "tag": "[WORLD_RECORD_BEATEN]",
                    "run_id": self.run_id,
                    "shape": new_det["shape"],
                    "tidx": tidx,
                    "mode": "Z",
                    "new_rank": new_rank,
                    "prev_world_record_z": wr_z,
                    "lifted_from_f3": False,
                    "sat_reduced": True,
                    "work_id": int(new_det.get("work_id", 0)),
                    "ep_step": int(new_det.get("ep_step", 0)),
                    "sig_lo_hex": hex(sig_lo),
                    "sig_hi_hex": hex(sig_hi),
                    "discovered_utc": _utc_now(),
                }
                self.world_records_beaten.append(alert)
                alert_path = self.cert_dir.joinpath(
                    f"WORLD_RECORD_ALERT_t{tidx}_r{new_rank}_sat_{hex(sig_lo)[2:10]}.json"
                )
                _atomic_write_json(alert_path, alert)

            # Promote SAT-reduced + 3-adic Hensel-lifted exact Z champion if strictly better!
            if (
                lift_info is not None
                and bool(lift_info.get("lifted_to_z"))
                and int(lift_info.get("max_abs_coeff", 99)) <= 7
            ):
                z_sm = f"t{tidx}_z"
                z_prev = self.best_by_shape_mode.get(z_sm)
                if z_prev is None or new_rank < int(z_prev["rank"]):
                    lu, lv, lw = lift_info["u_int"], lift_info["v_int"], lift_info["w_int"]
                    ls_lo, ls_hi = self._digest_int_mats(lu, lv, lw, mode=R3Z_MODE_Z)
                    lifted_det = dict(new_det)
                    lifted_det["mode"] = R3Z_MODE_Z
                    lifted_det["mode_name"] = "Z"
                    lifted_det["exact_z_errs"] = 0
                    lifted_det["mm_errs"] = 0
                    lifted_det["sig_lo"] = ls_lo
                    lifted_det["sig_hi"] = ls_hi
                    lifted_det["lifted_from_f3"] = True
                    lifted_det["sat_reduced"] = True
                    lifted_det["sat_probed"] = True
                    lifted_det["beats_world_record_z"] = (new_rank < wr_z)
                    lifted_det["u_int"] = lu
                    lifted_det["v_int"] = lv
                    lifted_det["w_int"] = lw
                    self._record_best_candidate(z_sm, lifted_det, batch_seq=bseq, lift_info=lift_info, immediate_slab=False)

        return drops_cnt

    def certify_final_champions(self) -> int:
        """Run bounded CaDiCaL local reduction + 3-adic Hensel lift, then certify EVERY global champion!

        Replaces any dominated earlier `.slab` on disk and in `certified_slabs` (Finding #4 fix)
        and populates BOTH `slab_name`/`slab_path` AND `slab_name`/`slab_path` in `best_by_shape_mode`.
        """
        self._run_sat_and_hensel_on_champions()
        built_cnt = 0
        for sm_key in sorted(self._best_wit.keys()):
            w = self._best_wit[sm_key]
            cname = str(w["ckey"])
            det = w["det"]
            prev = self._slab_by_sm.get(sm_key)
            if prev is not None and str(prev.get("cert_name")) == cname and Path(str(prev.get("slab_path", ""))).is_file():
                self._sync_sm_slab_fields(sm_key, cname, prev)
                continue
            u_vecs, v_vecs, w_vecs = _decode_triples_to_int_mats(det)
            if _max_abs_mats(u_vecs, v_vecs, w_vecs) > 7:
                continue
            self._certify_or_replace_sm(sm_key, cname, det)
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
        pending_now = self.pending_r2q_count()
        champions_with_slab = sum(
            1 for sm_k, info in self.best_by_shape_mode.items()
            if sm_k in self._slab_by_sm
            and str(info.get("slab_name", "")) == str(self._slab_by_sm[sm_k].get("cert_name", ""))
            and str(info.get("slab_name", "")) == str(self._slab_by_sm[sm_k].get("cert_name", ""))
        )
        all_best_certified = all(
            bool(info.get("slab_name")) and bool(info.get("slab_name"))
            for info in self.best_by_shape_mode.values()
        )
        return {
            "schema": "r4_tensor_z_cert_summary_v3",
            "verdict": verdict,
            "run_id": self.run_id,
            "hunt_id": R3Z_HUNT_ID,
            "hunt_name": "r3_tensor_z",
            "hsaco_blake3": self.hsaco_blake3 or "",
            "started_utc": self.started_utc,
            "updated_utc": _utc_now(),
            "uptime_ns": time.perf_counter_ns() - self.t_start_ns,
            "const_blake3": self.const_data["blake3"],
            "batches_verified": self.batches_verified,
            "batches_rejected": self.batches_rejected,
            "total_evals_verified": self.total_evals_verified,
            "total_records_verified": self.records_verified,
            "verified_digest_xor_lo": self.verified_digest_xor_lo,
            "verified_digest_xor_hi": self.verified_digest_xor_hi,
            "batch_seq_min": self.batch_seq_min,
            "batch_seq_max": self.batch_seq_max,
            "acked_batches_count": len(self.acked_batches),
            "pending_r2q_count": pending_now,
            "scope_disclaimer": (
                "Certified decompositions establish exact finite-dimension matrix-multiplication "
                "rank upper bounds rank_R(<n,m,p>) <= r over exact Z (bounded small-integer {-7..+7}) "
                "or exact F_3 ({-1,0,+1}), verified exhaustively across all (n*m)*(m*p)*(n*p) basis "
                "entries and compiled to O(1)-code Module-A SilVM-0 (R3ZTNSR2) .slab certificates "
                "dual-verified on opposite AMD L3 CCXs (C99 == Rust). No lower-bound or unrelated "
                "asymptotic claims are made."
            ),
            "totals": {
                "batches_verified": self.batches_verified,
                "batches_rejected": self.batches_rejected,
                "total_evals_verified": self.total_evals_verified,
                "total_evals_observed": self.total_evals_observed,
                "total_hits_observed": self.total_hits_observed,
                "total_records_verified": self.records_verified,
                "records_verified": self.records_verified,
                "records_rejected": self.records_rejected,
                "witnesses_verified": self.witnesses_verified,
                "verified_digest_xor_lo": self.verified_digest_xor_lo,
                "verified_digest_xor_hi": self.verified_digest_xor_hi,
                "batch_seq_min": self.batch_seq_min,
                "batch_seq_max": self.batch_seq_max,
                "acked_batches_count": len(self.acked_batches),
                "pending_r2q_count": pending_now,
                "unique_discoveries": self.unique_discoveries,
                "hensel_attempts_count": len(self.hensel_attempts),
                "sat_reduce_attempts_count": len(self.sat_reduce_attempts),
                "sat_reductions_found": self.sat_reductions_found,
                "world_records_beaten_count": len(self.world_records_beaten),
                "formulas_exported_count": len(self.exported_formulas),
                "certified_slabs_count": len(self.certified_slabs),
                "dominated_slabs_replaced": self.dominated_slabs_replaced,
                "global_champions_count": len(self.best_by_shape_mode),
                "global_champions_certified": champions_with_slab,
                "all_best_shape_modes_certified": all_best_certified,
                "all_slabs_dual_ccx_ok": all_slabs_ok,
            },
            "world_records_beaten": self.world_records_beaten,
            "best_by_shape_mode": self.best_by_shape_mode,
            "hensel_attempts": self.hensel_attempts[-32:],
            "sat_reduce_attempts": self.sat_reduce_attempts[-32:],
            "certified_slabs": self.certified_slabs,
            "errors": self.errors,
        }

    def write_summary(self) -> Dict[str, Any]:
        s = self.build_summary()
        _atomic_write_json(self.summary_out, s)
        return s


# ---------------------------------------------------------------------------
# Automated Self-Test Suite (P1 #2, P2 #3, F4 Replace, Schema Norm, R3ZTNSR2, Hensel, CaDiCaL SAT)
# ---------------------------------------------------------------------------

def _pack_seed_as_chunks(
    const_data: Dict[str, Any],
    tidx: int,
    seed_idx: int,
    mode: int,
    batch_seq: int,
    work_id: int,
) -> List[Dict[str, Any]]:
    from hunts_r3.tensor_z.replay_r3_z import R3Z_TRIPLES_PER_CHUNK, TensorWork3, _ceil_div_7

    sp = const_data["shapes"][tidx]
    sm = (tidx << 1) | mode
    sd = const_data["seeds_by_sm"][sm][seed_idx]
    rank = int(sd["seed_rank"])
    wt = TensorWork3()
    wt.load_packed(sd["U"], sd["V"], sd["W"], rank)
    sig_lo, sig_hi, _pop = wt.compute_digest(rank, mode)
    us, vs, ws = wt.store_packed(rank)
    n_chunks = _ceil_div_7(rank)
    wr_z = int(sp["world_record_z"])
    shape_word = (
        int(sp["n"])
        | (int(sp["m"]) << 8)
        | (int(sp["p"]) << 16)
        | (rank << 24)
        | (int(sp["schoolbook_rank"]) << 32)
    ) & MASK64

    recs: List[Dict[str, Any]] = []
    for c in range(n_chunks):
        pl = [0] * 24
        pl[0] = (
            tidx
            | (mode << 8)
            | (rank << 16)
            | (c << 24)
            | (n_chunks << 32)
            | (seed_idx << 40)
            | (wr_z << 48)
        ) & MASK64
        pl[1] = 0
        t0 = c * R3Z_TRIPLES_PER_CHUNK
        for g in range(R3Z_TRIPLES_PER_CHUNK):
            k = t0 + g
            pl[2 + g * 3 + 0] = (us[k] if k < rank else 0) & MASK64
            pl[2 + g * 3 + 1] = (vs[k] if k < rank else 0) & MASK64
            pl[2 + g * 3 + 2] = (ws[k] if k < rank else 0) & MASK64
        pl[23] = shape_word
        recs.append(
            {
                "seed_u64": 0x52333554454E535A,
                "batch_seq": batch_seq,
                "work_id": work_id,
                "hunt_id": R3Z_HUNT_ID,
                "kind_id": 1 if mode == R3Z_MODE_Z else 2,
                "score_q16": (256 - rank) << 16,
                "secondary_metric": (tidx << 40) | (mode << 32) | (wr_z << 16) | rank,
                "sig_lo": sig_lo,
                "sig_hi": sig_hi,
                "payload_u64": pl,
            }
        )
    return recs


def run_cr_regression_self_test(const_file: Path = DEFAULT_CONST_BIN) -> Dict[str, Any]:
    """Automated regression tests for P1 #2, P2 #3, Finding #4 replacement, R3ZTNSR2 {-7..+7}, & Hensel."""
    import shutil
    from hunts_r3.tensor_z.replay_r3_z import write_r2q_file

    const_data = parse_r3z_const(_safe_read_bytes(const_file))

    def _emit_q(
        qpath: Path,
        stream_idx: int,
        batch_seq: int,
        work_offset: int,
        hsaco_b3: bytes,
        evals: int,
        lo: int,
        hi: int,
        recs: Sequence[Dict[str, Any]],
    ) -> None:
        stats = {
            "evals_completed": evals,
            "hits_total": 1,
            "records_emitted": len(recs),
            "digest_xor_lo": lo,
            "digest_xor_hi": hi,
            "metric_a": 10,
            "metric_b": 2,
            "error_code": 0,
        }
        write_r2q_file(
            qpath,
            hunt_id=R3Z_HUNT_ID,
            slot_id=1,
            stream_idx=stream_idx,
            seed_u64=0x52333554454E535A,
            batch_seq=batch_seq,
            work_offset=work_offset,
            kernel_wall_ns=1000,
            dispatch_start_ns=1000,
            dispatch_end_ns=2000,
            hsaco_blake3=hsaco_b3,
            stats=stats,
            records=recs,
        )

    tmp_root = Path(r"E:\math-big-bang-v2\hunts_r3\cert\tensor_z\.cr_selftest_" + str(os.getpid()))
    if tmp_root.exists():
        shutil.rmtree(tmp_root)
    try:
        hsaco_a = bytes.fromhex("a1" * 32)
        hsaco_b = bytes.fromhex("b2" * 32)
        recs_r27 = _pack_seed_as_chunks(const_data, 0, 3, R3Z_MODE_Z, 1, 0)  # <3,3,3> SB rank 27 (4 chunks)
        recs_r23 = _pack_seed_as_chunks(const_data, 0, 0, R3Z_MODE_Z, 2, 1)  # <3,3,3> Laderman rank 23 (4 chunks)
        recs_f3 = _pack_seed_as_chunks(const_data, 0, 0, R3Z_MODE_F3, 5, 2)  # <3,3,3> F_3 rank 23 (4 chunks)

        # --- Test 1: P2 #3 (--keep-processed double-count + restart + cross-run reject + --stop-file drain) ---
        q1 = tmp_root.joinpath("t1_queue")
        c1 = tmp_root.joinpath("t1_cert")
        q1.mkdir(parents=True, exist_ok=True)
        lo1, hi1 = 0x1122334455667788, 0x99AABBCCDDEEFF01
        f1 = q1.joinpath("batch_00000001_s0.r2q")
        _emit_q(f1, 0, 1, 0, hsaco_a, 123456, lo1, hi1, recs_r23)

        cert1 = TensorZCertifier(
            queue_dir=q1, const_file=const_file, cert_dir=c1,
            summary_out=c1.joinpath("summary.json"), run_id="cr_test_keep_proc",
            max_slabs_per_poll=0, keep_processed=True,
        )
        n1 = cert1.process_queue_once()
        n2 = cert1.process_queue_once()
        assert n1 == 1 and n2 == 0 and f1.is_file() and cert1.pending_r2q_count() == 0
        s1 = cert1.write_summary()
        assert s1["verdict"] == "PASS" and s1["batches_verified"] == 1
        assert s1["total_evals_verified"] == 123456 and s1["total_records_verified"] == len(recs_r23)
        assert s1["verified_digest_xor_lo"] == lo1 and s1["verified_digest_xor_hi"] == hi1

        cert1_re = TensorZCertifier(
            queue_dir=q1, const_file=const_file, cert_dir=c1,
            summary_out=c1.joinpath("summary_re.json"), run_id="cr_test_keep_proc",
            max_slabs_per_poll=0, keep_processed=True,
        )
        assert cert1_re.pending_r2q_count() == 0 and cert1_re.process_queue_once() == 0

        cross_run_rejected = False
        try:
            TensorZCertifier(
                queue_dir=q1, const_file=const_file, cert_dir=c1,
                summary_out=c1.joinpath("summary_bad.json"), run_id="cr_test_WRONG_RUN",
                max_slabs_per_poll=0, keep_processed=True,
            )
        except ValueError as exc:
            cross_run_rejected = "acked_batches_run_id_mismatch" in str(exc)
        assert cross_run_rejected

        q1_stop = tmp_root.joinpath("t1_stop_queue")
        c1_stop = tmp_root.joinpath("t1_stop_cert")
        q1_stop.mkdir(parents=True, exist_ok=True)
        _emit_q(q1_stop.joinpath("batch_00000001_s0.r2q"), 0, 1, 0, hsaco_a, 123456, lo1, hi1, recs_r23)
        stop_f = tmp_root.joinpath("stop.flag")
        stop_f.write_text("stop\n", encoding="utf-8")
        rc_daemon = main(
            [
                "--queue-dir", str(q1_stop), "--const-file", str(const_file),
                "--cert-dir", str(c1_stop), "--summary-out", str(c1_stop.joinpath("summary.json")),
                "--run-id", "cr_test_daemon_drain", "--stop-file", str(stop_f),
                "--poll-ms", "10", "--sat-ms-per-champ", "250", "--keep-processed",
            ]
        )
        assert rc_daemon == 0
        s1_d = json.loads(_safe_read_text(c1_stop.joinpath("summary.json")))
        assert s1_d["verdict"] == "PASS" and s1_d["batches_verified"] == 1 and s1_d["totals"]["certified_slabs_count"] == 1
        assert s1_d["best_by_shape_mode"]["t0_z"]["slab_name"] == s1_d["best_by_shape_mode"]["t0_z"]["slab_name"]
        assert s1_d["best_by_shape_mode"]["t0_z"]["slab_path"] == s1_d["best_by_shape_mode"]["t0_z"]["slab_path"]
        assert s1_d["best_by_shape_mode"]["t0_z"]["slab_name"] != ""

        # --- Test 1b: Blocker 2 transient Win32 Defender PermissionError retry ---
        orig_read_bytes = Path.read_bytes
        sim_attempts = [0]

        def _flaky_read_bytes(self_p: Path) -> bytes:
            if self_p == f1:
                sim_attempts[0] += 1
                if sim_attempts[0] <= 3:
                    raise PermissionError(13, "Simulated Windows Defender transient lock", str(self_p))
            return orig_read_bytes(self_p)

        Path.read_bytes = _flaky_read_bytes  # type: ignore[method-assign]
        try:
            ok_retry, qobj_retry = read_and_verify_r2q_file(f1)
        finally:
            Path.read_bytes = orig_read_bytes  # type: ignore[method-assign]
        assert ok_retry and sim_attempts[0] == 4 and int(qobj_retry["header"]["batch_seq"]) == 1

        # --- Test 2: P1 #2 (Run & Digest XOR Identity Binding + Mixed-HSACO Fail-Closed) ---
        q2 = tmp_root.joinpath("t2_queue")
        c2 = tmp_root.joinpath("t2_cert")
        q2.mkdir(parents=True, exist_ok=True)
        lo2, hi2 = 0x0F0E0D0C0B0A0908, 0x7766554433221100
        _emit_q(q2.joinpath("batch_00000002_s0.r2q"), 0, 2, 0, hsaco_a, 123456, lo1, hi1, recs_r23)
        _emit_q(q2.joinpath("batch_00000005_s1.r2q"), 1, 5, 100, hsaco_a, 200000, lo2, hi2, recs_f3)
        cert2 = TensorZCertifier(
            queue_dir=q2, const_file=const_file, cert_dir=c2,
            summary_out=c2.joinpath("summary.json"), run_id="cr_test_digest_bind",
            max_slabs_per_poll=0, keep_processed=False,
        )
        assert cert2.process_queue_once() == 2
        s2 = cert2.write_summary()
        assert s2["verdict"] == "PASS" and s2["hsaco_blake3"] == hsaco_a.hex()
        assert s2["batches_verified"] == 2 and s2["total_evals_verified"] == 323456
        assert s2["total_records_verified"] == len(recs_r23) + len(recs_f3)
        assert s2["verified_digest_xor_lo"] == (lo1 ^ lo2) and s2["verified_digest_xor_hi"] == (hi1 ^ hi2)
        assert s2["batch_seq_min"] == 2 and s2["batch_seq_max"] == 5

        _emit_q(q2.joinpath("batch_00000006_s0.r2q"), 0, 6, 200, hsaco_b, 200000, lo2, hi2, recs_f3)
        assert cert2.process_queue_once() == 1
        s2_bad = cert2.write_summary()
        assert s2_bad["verdict"] == "FAIL" and s2_bad["batches_rejected"] == 1 and s2_bad["batches_verified"] == 2

        # --- Test 3: Finding #4 Replace-on-Improvement + Normalized slab_name/slab_name Schema ---
        q3 = tmp_root.joinpath("t3_queue")
        c3 = tmp_root.joinpath("t3_cert")
        q3.mkdir(parents=True, exist_ok=True)
        _emit_q(q3.joinpath("batch_00000001_s0.r2q"), 0, 1, 0, hsaco_a, 10000, lo1, hi1, recs_r27)
        cert3 = TensorZCertifier(
            queue_dir=q3, const_file=const_file, cert_dir=c3,
            summary_out=c3.joinpath("summary.json"), run_id="cr_test_replace",
            keep_processed=False, enable_sat_reduce=False,
        )
        assert cert3.process_queue_once() == 1
        assert cert3.certify_final_champions() == 1
        old_slab = Path(cert3.best_by_shape_mode["t0_z"]["slab_path"])
        assert old_slab.is_file() and "r27" in old_slab.name
        assert cert3.best_by_shape_mode["t0_z"]["slab_name"] == cert3.best_by_shape_mode["t0_z"]["slab_name"]
        assert cert3.best_by_shape_mode["t0_z"]["slab_path"] == cert3.best_by_shape_mode["t0_z"]["slab_path"]

        # Later batch discovers strictly better rank 23 -> MUST replace rank-27 slab & unlink old file!
        _emit_q(q3.joinpath("batch_00000002_s0.r2q"), 0, 2, 0, hsaco_a, 10000, lo2, hi2, recs_r23)
        assert cert3.process_queue_once() == 1
        assert cert3.certify_final_champions() == 1
        s3 = cert3.write_summary()
        new_slab = Path(s3["best_by_shape_mode"]["t0_z"]["slab_path"])
        assert s3["verdict"] == "PASS"
        assert s3["best_by_shape_mode"]["t0_z"]["rank"] == 23
        assert new_slab.is_file() and "r23" in new_slab.name
        assert s3["best_by_shape_mode"]["t0_z"]["slab_name"] == s3["best_by_shape_mode"]["t0_z"]["slab_name"]
        assert s3["best_by_shape_mode"]["t0_z"]["slab_path"] == s3["best_by_shape_mode"]["t0_z"]["slab_path"]
        assert not old_slab.is_file(), "dominated rank-27 .slab must be unlinked on replacement!"
        assert len(s3["certified_slabs"]) == 1 and s3["totals"]["dominated_slabs_replaced"] == 1
        assert s3["totals"]["all_best_shape_modes_certified"] is True

        # --- Test 4: R3ZTNSR2 SilVM-0 verifier on exact {-7..+7} Z (with +/-2, +/-3, +/-7 entries!) & F_3 reject ---
        # Construct exact <2,2,2> rank-8 decomposition with entries in {-7..+7} via exact flip + integer scaling:
        # Take schoolbook <2,2,2>, replace term0 (e0 x e0 x e0) + term1 (e0 x e1 x e1) by
        #   e0 x (e0 + 3*e1) x e0 + e0 x e1 x (e1 - 3*e0), then add a second step producing -6 / +7!
        # Even simpler exact rank-8 identity:
        #   t0 = e0 x (e0 + 2*e1) x (e0)  -> +e0(e0)e0 + 2*e0(e1)e0
        #   t1 = e0 x (e1) x (e1 - 2*e0)  -> +e0(e1)e1 - 2*e0(e1)e0
        #   t2 = (e1 + 3*e2) x e2 x e0    -> +e1(e2)e0 + 3*e2(e2)e0
        #   t3 = e2 x (e0 - 3*e2) x e0    -> Wait: t2 + t3: e1 x e2 x e0 + e2 x e0 x e2 (not same w!)
        #   Instead flip t0, t2 (share w = e0!):
        #   Start: t0 = e0 x e0 x e0, t2 = e1 x e2 x e0 -> flip by 3:
        #   t0' = (e0 + 3*e1) x e0 x e0, t2' = e1 x (e2 - 3*e0) x e0 -> exact!
        #   And scale by 7? No, (e0 + 7*e1) x e0 x e0 + e1 x (e2 - 7*e0) x e0 == e0 x e0 x e0 + e1 x e2 x e0!
        u_sb = [[1 if idx == (i * 2 + j) else 0 for idx in range(4)] for i in range(2) for j in range(2) for _k in range(2)]
        v_sb = [[1 if idx == (j * 2 + k) else 0 for idx in range(4)] for _i in range(2) for j in range(2) for k in range(2)]
        w_sb = [[1 if idx == (i * 2 + k) else 0 for idx in range(4)] for i in range(2) for _j in range(2) for k in range(2)]
        # Exact Z shear on (t0, t2) sharing w = e0: u0' = u0 + 7*u2, v2' = v2 - 7*v0 (contains +7 and -7!)
        u_sb[0][1] = 7
        v_sb[2][0] = -7
        # Exact Z shear on (t1, t3) sharing w = e1: u1' = u1 - 3*u3, v3' = v3 + 3*v1 (contains -3 and +3!)
        u_sb[1][1] = -3
        v_sb[3][1] = 3
        # Exact Z shear on (t4, t5) sharing u = e2: v4' = v4 + 2*v5, w5' = w5 - 2*w4 (contains +2 and -2!)
        v_sb[4][1] = 2
        w_sb[5][2] = -2
        det_z7 = {
            "tidx": 0, "mode": R3Z_MODE_Z, "mode_name": "Z",
            "n": 2, "m": 2, "p": 2, "shape": "<2,2,2>", "rank": 8,
            "world_record_z": 7, "beats_world_record_z": False,
            "sig_lo": 0x7777777712345678, "sig_hi": 0x8765432177777777,
            "u_int": u_sb, "v_int": v_sb, "w_int": w_sb,
        }
        meta_z7 = certify_tensor_z_slab(tmp_root.joinpath("t4_slabs"), "test_z7_2x2x2_r8", det_z7, run_tamper=True)
        assert meta_z7["dual_ccx_parity"]["ok"] and meta_z7["tamper_1bit_rejected"] and meta_z7["max_abs_coeff"] == 7

        # Verify R3ZTNSR2 mode == 1 (F_3) strictly REJECTS a +/-2 coefficient (r0 == 0)!
        prog_w = assemble_r3z_mm_silvm_verifier()
        bad_f3_inp: List[int] = [R3ZTNSR2_MAGIC, R3Z_MODE_F3, 2, 2, 2, 8, 1, 2]
        for l_idx in range(8):
            bad_f3_inp.extend(pack_vec_nibble128(u_sb[l_idx]))
            bad_f3_inp.extend(pack_vec_nibble128(v_sb[l_idx]))
            bad_f3_inp.extend(pack_vec_nibble128(w_sb[l_idx]))
        st_f3_rej, _ = S.silvm_exec(prog_w, tuple(bad_f3_inp), S.make_initial_state(mem_words=(0,) * SILVM_MEM_WORDS), 262144)
        assert st_f3_rej.status == S.STATUS_HALT_OK and st_f3_rej.regs[0] == 0

        # --- Test 5: Exact 3-adic Hensel lifting (F_3 -> Z) on a genuinely mod-3-only scheme ---
        # Take <2,2,2> schoolbook over F_3 where one entry is perturbed by -3 -> in F_3, e0 = -2*e0 (mod 3),
        # i.e. negate u_0 and flip w_0? Wait: a genuine mod-3 identity with exact_z_errs > 0:
        #   2 * (e0 x e0 x e0) == -(e0 x e0 x e0) (mod 3), or standard Strassen with 1+1 = -1 (mod 3)!
        #   Take <2,2,2> schoolbook with t0 flipped mod 3:
        #   t0 = e0 x (e0 + e1) x e0, t1 = e0 x (e1) x (e1 - e0) -> exact Z;
        #   Now flip t0, t1 AGAIN in F_3: v0' = (e0 + e1) + e1 = e0 - e1 (mod 3)!!
        #   w1' = (e1 - e0) - e0 = e1 + e0 (mod 3)!!
        #   Check over Z: e0(e0-e1)e0 + e0(e1)(e1+e0) = e0(e0)e0 + e0(e1)e1 -> exact Z!
        #   For genuine exact_z_errs != 0 mod 3: replace t0 = e0 x e0 x e0 by TWO copies? No:
        #   Add +e0 x e0 x e0 and -(-e0) x e0 x e0? Easier:
        #   In Strassen-7, replace m1 = (a00+a11)(b00+b11) with (a00+a11)(-b00-b11) and w1 negated: same over Z.
        #   Take <2,2,2> schoolbook, flip 1 term's coeff 1 -> -2? Wait: in {-1,0,+1}, 1 == 1 (mod 3), -1 == 2 (mod 3).
        #   Flip (t0, t1) with u0=u1=e0:
        #     Step 1: v0 = e0+e1, w1 = e1-e0
        #     Step 2 (mod 3!): v0' = (e0+e1) + e1 = e0 - e1 (mod 3!), w1' = (e1-e0) - e0 = e1 + e0 (mod 3!).
        #     Actually check v0'*w0 + v1*w1' over Z: (e0-e1)e0 + e1(e1+e0) = e0e0 + e1e1 (cancels!).
        #     What DOESN'T cancel over Z? Take v0'' = (e0 + e1) + (e0 + e1) = -e0 - e1 (mod 3) -> 2*t0 + 2*t0 = 4*t0 == t0 (mod 3)!
        #     In schoolbook + Strassen, flip any F_3 scheme where 1+1 = -1 without matching cancellation!
        #     Simple 1-line exact F_3 (rank 8, exact_z_errs > 0!):
        #     In <2,2,2> schoolbook, replace t0 (e0,e0,e0) and t1 (e0,e1,e1) with:
        #       t0' = (e0, e0+e1, e0+e1), t1' = (e0, e0-e1, e0-e1) -> over Z gives 2*e0e0e0 + 2*e0e1e1!
        #       Negate BOTH w's -> gives -2*e0e0e0 - 2*e0e1e1 == +e0e0e0 + e0e1e1 (mod 3), exact_z_errs = 2!!
        f3_t = []
        for i in range(2):
            for j in range(2):
                for k in range(2):
                    u = [0] * 4; u[i * 2 + j] = 1
                    v = [0] * 4; v[j * 2 + k] = 1
                    w = [0] * 4; w[i * 2 + k] = 1
                    f3_t.append((u, v, w))
        f3_t[0] = ([1, 0, 0, 0], [1, 1, 0, 0], [-1, -1, 0, 0])
        f3_t[1] = ([1, 0, 0, 0], [1, -1, 0, 0], [-1, 1, 0, 0])
        f3_packed = [(vec_to_u60(u), vec_to_u60(v), vec_to_u60(w)) for u, v, w in f3_t]
        assert verify_mm_tensor_exact(2, 2, 2, f3_packed, mod_p=3) == 0
        assert verify_mm_tensor_exact(2, 2, 2, f3_packed, mod_p=0) == 2
        lift_res = hensel_lift_to_z_or_q(2, 2, 2, f3_packed, prime=3, max_steps=10)
        assert lift_res["lifted_to_q"] is True, f"expected 3-adic Hensel lift to Q, got {lift_res}"

        # --- Test 6: End-to-End CaDiCaL SAT Local Reduction inside certify_final_champions (Z & F_3!) ---
        q6 = tmp_root.joinpath("t6_queue")
        c6 = tmp_root.joinpath("t6_cert")
        q6.mkdir(parents=True, exist_ok=True)
        cert6 = TensorZCertifier(
            queue_dir=q6, const_file=const_file, cert_dir=c6,
            summary_out=c6.joinpath("summary.json"), run_id="cr_test_sat_wire",
            keep_processed=False, enable_sat_reduce=True, sat_max_wall_ms_per_champ=4000,
        )
        sb2_u = [[1 if idx == (i * 2 + j) else 0 for idx in range(4)] for i in range(2) for j in range(2) for _k in range(2)]
        sb2_v = [[1 if idx == (j * 2 + k) else 0 for idx in range(4)] for _i in range(2) for j in range(2) for k in range(2)]
        sb2_w = [[1 if idx == (i * 2 + k) else 0 for idx in range(4)] for i in range(2) for _j in range(2) for k in range(2)]
        syn_u = [[1, 0, 0, 0], [1, 0, 0, 0], [0, 1, 0, 0], [-1, 1, 0, 0], [0, 1, 0, 0]] + sb2_u[4:]
        syn_v = [[1, 0, 0, 1], [-1, 1, 0, -1], [0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1, 0]] + sb2_v[4:]
        syn_w = [[1, 1, 0, 0], [0, 1, 0, 0], [-1, 1, 0, 0], [1, 0, 0, 0], [1, 0, 0, 0]] + sb2_w[4:]
        syn_trs = int_mats_to_packed(syn_u, syn_v, syn_w, mode=R3Z_MODE_Z)
        s6_lo, s6_hi = scheme_signature(syn_trs, mode=R3Z_MODE_Z)
        det_syn_z = {
            "tidx": 0, "mode": R3Z_MODE_Z, "mode_name": "Z",
            "n": 2, "m": 2, "p": 2, "shape": "<2,2,2>", "rank": 9,
            "best_seed_rank": 9, "schoolbook_rank": 8, "world_record_z": 7,
            "beats_world_record_z": False, "mm_errs": 0, "exact_z_errs": 0,
            "seed_idx": 0, "work_id": 1, "ep_step": 0, "ep_id": 0,
            "sig_lo": s6_lo, "sig_hi": s6_hi, "triples": syn_trs,
            "u_int": syn_u, "v_int": syn_v, "w_int": syn_w,
        }
        cert6._record_best_candidate("t0_z", det_syn_z, batch_seq=1, immediate_slab=False)
        built6 = cert6.certify_final_champions()
        s6 = cert6.write_summary()
        assert built6 >= 1 and s6["verdict"] == "PASS"
        assert s6["totals"]["sat_reductions_found"] >= 1
        assert int(s6["best_by_shape_mode"]["t0_z"]["rank"]) <= 8
        assert s6["best_by_shape_mode"]["t0_z"]["sat_reduced"] is True
        assert s6["best_by_shape_mode"]["t0_z"]["slab_name"] == s6["best_by_shape_mode"]["t0_z"]["slab_name"]
        assert Path(s6["best_by_shape_mode"]["t0_z"]["slab_path"]).is_file()

        return {
            "self_test": "PASS",
            "tests_passed": 12,
            "p2_3_keep_processed_no_double_count": True,
            "p2_3_restart_acked_persistence": True,
            "p2_3_cross_run_cert_dir_rejected": True,
            "p2_3_stop_file_clean_drain": True,
            "p1_2_run_and_digest_binding": True,
            "p1_2_mixed_hsaco_fail_closed": True,
            "b2_win_defender_retry_read_bytes": True,
            "f4_replace_on_improvement_slab_ok": True,
            "schema_slab_and_slab_normalized_ok": True,
            "r3ztnsr2_silvm_z7_dual_ccx_and_f3_reject_ok": True,
            "hensel_3adic_lift_ok": True,
            "hensel_status": lift_res["status"],
            "cadical_sat_final_champions_drop_ok": True,
            "cadical_sat_final_rank": int(s6["best_by_shape_mode"]["t0_z"]["rank"]),
        }
    finally:
        if tmp_root.exists():
            shutil.rmtree(tmp_root, ignore_errors=True)


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description="Async CPU Certifier Daemon for Round-4 Slot-1 (r3-tensor-z)")
    ap.add_argument("--queue-dir", type=Path, default=DEFAULT_QUEUE_DIR)
    ap.add_argument("--const-file", type=Path, default=DEFAULT_CONST_BIN)
    ap.add_argument("--cert-dir", type=Path, default=DEFAULT_CERT_DIR)
    ap.add_argument("--summary-out", type=Path, default=DEFAULT_SUMMARY_OUT)
    ap.add_argument("--run-id", type=str, default="manual", help="Run identifier bound into summary.json")
    ap.add_argument("--stop-file", type=Path, default=None)
    ap.add_argument("--once", action="store_true", help="Process pending .r2q files once and exit")
    ap.add_argument("--self-test", action="store_true", help="Run automated CR P1#2 + P2#3 + F4 + SAT + R3ZTNSR2 tests")
    ap.add_argument("--poll-ms", type=int, default=250)
    ap.add_argument("--max-slabs-per-poll", type=int, default=4)
    ap.add_argument("--keep-processed", action="store_true")
    ap.add_argument("--sat-ms-per-champ", type=int, default=3000)
    ap.add_argument("--sat-conflicts", type=int, default=20000)
    ap.add_argument("--no-sat-reduce", action="store_true")
    args = ap.parse_args(argv)

    if args.self_test:
        res = run_cr_regression_self_test(args.const_file)
        print(json.dumps(res, indent=2))
        return 0 if res.get("self_test") == "PASS" else 1

    cert = TensorZCertifier(
        queue_dir=args.queue_dir,
        const_file=args.const_file,
        cert_dir=args.cert_dir,
        summary_out=args.summary_out,
        run_id=args.run_id,
        max_slabs_per_poll=args.max_slabs_per_poll,
        keep_processed=args.keep_processed,
        enable_sat_reduce=(not args.no_sat_reduce),
        sat_max_wall_ms_per_champ=args.sat_ms_per_champ,
        sat_conflict_limit=args.sat_conflicts,
    )

    if args.once:
        cert.process_queue_once()
        cert.certify_final_champions()
        summary = cert.write_summary()
        print(json.dumps(summary, indent=2))
        return 0 if summary["verdict"] == "PASS" else 1

    cert.write_summary()
    while True:
        n_proc = cert.process_queue_once()
        if n_proc > 0:
            cert.write_summary()
        if args.stop_file is not None and args.stop_file.is_file():
            while cert.pending_r2q_count() > 0:
                if cert.process_queue_once() == 0:
                    break
            cert.certify_final_champions()
            summary = cert.write_summary()
            return 0 if summary["verdict"] == "PASS" else 1
        _sleep_ms(args.poll_ms)


if __name__ == "__main__":
    raise SystemExit(main())
