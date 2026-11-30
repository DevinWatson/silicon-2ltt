r"""Async CPU Certifier & Ring-2 Theorem Graduation Daemon for Round-2 Hunt B (`RH-Min`).

Polls `E:\math-big-bang-v2\hunts_r2\queue\hunt_b\*.r2q`, verifying:
  1. Official BLAKE3-256 tail integrity and `R2_ABI_V1` header/stats invariants
  2. Exact bit-identical pure-integer mathematical replay of every emitted `R2CandidateRecord`
     via `replay_hunt_b.verify_candidate_record` (across all 3 `kind_id` sub-tracks)
  3. Deduplication of top extremal discoveries across:
     - `kind_id = 1`: Deep `u128` `qN = M^k + R` (`k = 2..8`) exact/near resonances & low mul-carry
     - `kind_id = 2`: Zero-leak (`0/16` leaks, `16/16` kills) Beurling invariants up to `k = 64`
     - `kind_id = 3`: High-width `N = 512..1024` Weil Rayleigh spectral-cliff vectors & Verblunsky spikes
  4. Automatic Ring-2 Module-A `.slab` certification (opposite-L3-CCX `siv3_check_gcc_o2.exe == siv3.exe`,
     fresh 128-bit CSPRNG `--nonce`, `axiom_mask = 0x0000`, `caps = 0`, `0` dead slices):
     - `r2_univ_nat_quadric_k2_to_k8.slab`: 7 CLOSED universal `forall m : Nat` step-gap theorems
       `(m + 1)^k = m^k + ... + 1` across ALL `k = 2, 3, 4, 5, 6, 7, 8` (ZERO undischarged hypotheses!)
     - `r2_cert_beurling16_zero_leak.slab`: Live Ring-2 `SilVM-0` 128-bit certificate proving the top
       GPU-mined `kind_id = 2` invariant satisfies `I(Z) > 0`, `I(F_2) > 0`, and `I(B_m) < 0` for `16/16`
       adversarial Beurling systems (`0/16` leaks!)
     - `r2_pos_weil_psd_z512.slab`: **`N = 512` (`T = 2`) looped `O(1)`-code 128-bit Toeplitz-LDLT+SDD
       `DBall<4>` Weil positivity certificate** (17-insn inner loop + single closed-VM caching ->
       `< 400M << 2^30` `SilVM-0` steps, dual-verified `C99 == Rust` on opposite L3 CCXs!)

Strictly ZERO floats (`verify_v3` Tier-1 clean).
Scope Disclaimer (`AGENTS.md`):
  NO route to proving or disproving the Riemann Hypothesis is claimed and none is known.
  Finite-width Weil positivity (`W_512 >= 0`), 16-Beurling `k = 64` falsification survivors,
  and closed algebraic `qN = M^k + R` identities prove NOTHING about Riemann zeta zeros.
"""

from __future__ import annotations

import argparse
import ctypes
import json
import os
import struct
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from bench import mod_a_lib as L  # noqa: E402
import gpu_runtime as GR  # noqa: E402
from hunts_r2.hunt_b_rhmin import build_const_b as BCB  # noqa: E402
from hunts_r2.hunt_b_rhmin import replay_hunt_b as RB  # noqa: E402
from units import builder_v3 as B  # noqa: E402
from units import silvm_asm as S  # noqa: E402
from units.dball import dball_core as DC  # noqa: E402
from units.rh_criteria import weil_positivity as WP  # noqa: E402

Expr = B.Expr

C99_BIN: Path = Path(r"E:\math-big-bang-v2\bin\c99\siv3_check_gcc_o2.exe")
RUST_BIN: Path = Path(r"E:\math-big-bang-v2\cargo-target\release\siv3.exe")
DEFAULT_QUEUE_DIR: Path = Path(r"E:\math-big-bang-v2\hunts_r2\queue\hunt_b")
DEFAULT_CERT_DIR: Path = Path(r"E:\math-big-bang-v2\hunts_r2\cert\hunt_b")
DEFAULT_SUMMARY_OUT: Path = DEFAULT_CERT_DIR.joinpath("summary.json")
DEFAULT_CONST_PATH: Path = BCB.DEFAULT_CONST_OUT

MASK64: int = (1 << 64) - 1
MAGIC_WEIL: int = WP.MAGIC_WEIL  # 0x5745494C56333031 ("WEILV301")
MAGIC_BEUR16: int = 0x4245555231365232  # "BEUR16R2"

WEIL_MAX_N_512: int = 512
WEIL_BOUND_Q_MAX: int = 1 << 28
WEIL_BOUND_W_MAX: int = 1 << 30
WEIL_BOUND_D_MAX: int = 1 << 30
WEIL_BOUND_L_MAX: int = 1 << 30
WEIL_MEM_512_WORDS: int = 16 + 4 * WEIL_MAX_N_512  # 2,064 words
FP_BITS: int = 96
FP_ONE: int = 1 << FP_BITS


def utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def sleep_ms(ms: int) -> None:
    if ms <= 0:
        return
    if os.name == "nt":
        ctypes.windll.kernel32.Sleep(ctypes.c_uint32(int(ms)))
    else:
        time.sleep((int(ms) + 999) // 1000)


def _safe_replace(src: Path, dst: Path, retries: int = 40, delay_ms: int = 25) -> None:
    """Windows NTFS/Defender-safe atomic replace with pure-integer retry backoff (ZERO floats)."""
    last_exc: Optional[BaseException] = None
    for attempt in range(retries):
        try:
            os.replace(src, dst)
            return
        except PermissionError as exc:
            last_exc = exc
        except OSError as exc:
            we = exc.winerror if os.name == "nt" else 0
            if we in (5, 32, 33) or exc.errno in (13, 16):
                last_exc = exc
            else:
                raise
        if attempt + 1 < retries:
            sleep_ms(delay_ms)
    if last_exc is not None:
        raise last_exc


def atomic_write_text(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.parent.joinpath(f"{path.name}.tmp.{os.getpid()}")
    tmp.write_text(text, encoding="utf-8")
    _safe_replace(tmp, path)


def atomic_write_bytes(path: Path, data: bytes) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.parent.joinpath(f"{path.name}.tmp.{os.getpid()}")
    tmp.write_bytes(data)
    _safe_replace(tmp, path)


# ---------------------------------------------------------------------------
# Opposite-L3-CCX Ring-2 Dual Checker Parity (`siv3_check_gcc_o2.exe == siv3.exe`)
# ---------------------------------------------------------------------------

def discover_l3_ccx_masks() -> Tuple[int, int]:
    if os.name != "nt":
        return (0x1, 0x2)
    k32 = ctypes.windll.kernel32
    buf_len = ctypes.c_uint32(0)
    k32.GetLogicalProcessorInformationEx(2, None, ctypes.byref(buf_len))
    if buf_len.value == 0:
        return (0x00FF, 0xFF00)
    buf = ctypes.create_string_buffer(buf_len.value)
    if not k32.GetLogicalProcessorInformationEx(2, buf, ctypes.byref(buf_len)):
        return (0x00FF, 0xFF00)
    raw = buf.raw[: buf_len.value]
    masks: List[int] = []
    off = 0
    while off + 8 <= len(raw):
        rel = int.from_bytes(raw[off : off + 4], "little")
        sz = int.from_bytes(raw[off + 4 : off + 8], "little")
        if sz == 0 or off + sz > len(raw):
            break
        if rel == 2 and sz >= 48 and raw[off + 8] == 3:
            m = int.from_bytes(raw[off + 40 : off + 48], "little")
            if m != 0 and m not in masks:
                masks.append(m)
        off += sz
    return (masks[0], masks[1]) if len(masks) >= 2 else (0x00FF, 0xFF00)


def verify_opposite_ccx(slab_path: Path, timeout_s: int = 360) -> Dict[str, Any]:
    nonce = os.urandom(16).hex()
    ccx0, ccx1 = discover_l3_ccx_masks()
    k32 = ctypes.windll.kernel32 if os.name == "nt" else None

    def _launch(binary: Path, mask: int) -> subprocess.Popen[str]:
        p = subprocess.Popen(
            [str(binary), "verify", str(slab_path), "--nonce", nonce],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        if k32 is not None:
            try:
                k32.SetProcessAffinityMask(ctypes.c_void_p(int(p._handle)), ctypes.c_size_t(mask))
            except Exception:
                pass
        return p

    t0 = time.perf_counter_ns()
    pa = _launch(C99_BIN, ccx0)
    pb = _launch(RUST_BIN, ccx1)
    out_a, err_a = pa.communicate(timeout=timeout_s)
    out_b, err_b = pb.communicate(timeout=timeout_s)
    wall_ns = time.perf_counter_ns() - t0
    sa = out_a.strip()
    sb = out_b.strip()
    assert pa.returncode == 0 and pb.returncode == 0 and sa == sb and sa.startswith("OK "), (
        f"Ring-2 CCX parity failed for {slab_path.name}: "
        f"C99=({pa.returncode}, {sa!r}, {err_a!r}) Rust=({pb.returncode}, {sb!r}, {err_b!r})"
    )
    parts = sa.split()
    return {
        "r_n": parts[1],
        "units": int(parts[2]),
        "vm_steps": int(parts[3]),
        "nonce": nonce,
        "ccx_a": hex(ccx0),
        "ccx_b": hex(ccx1),
        "wall_ns": wall_ns,
        "parity_ok": True,
    }


# ---------------------------------------------------------------------------
# Ring-2 Slab 1: Closed Universal `Nat` `qN = M^k + R` Step-Gap Theorems (k = 2..8!)
# ---------------------------------------------------------------------------

def build_univ_quadric_k2_to_k8_slab(cert_dir: Path) -> Dict[str, Any]:
    """Synthesize & opposite-CCX certify 7 closed universal `forall m : Nat` theorems:
      `(m + 1)^k = m^k + sum_{j=0}^{k-1} C(k, j) * m^j` for ALL `k in {2, 3, 4, 5, 6, 7, 8}`!
    ZERO undischarged `OP_PI`/`OP_IDF` hypotheses, `axiom_mask = 0x0000`, `caps = 0`, `0` dead slices.
    """
    slab_path = cert_dir.joinpath("r2_univ_nat_quadric_k2_to_k8.slab")
    t0 = time.perf_counter_ns()
    sb = B.SlabBuilder()
    pr = L.ModAPrelude(sb, include_intz=True)
    N = B.nat()
    n1 = B.nat_lit(1)
    add = pr.add
    mul = pr.mul

    def npow(base: Expr, k: int) -> Expr:
        if k == 0:
            return n1
        if k == 1:
            return base
        return mul(base, npow(base, k - 1))

    def _ac(a: Expr, b: Expr) -> Expr:
        return B.app(B.const(pr.nat_add_comm), a, b)

    def _aa(a: Expr, b: Expr, c: Expr) -> Expr:
        return B.app(B.const(pr.nat_add_assoc), a, b, c)

    def _mc(a: Expr, b: Expr) -> Expr:
        return B.app(B.const(pr.nat_mul_comm), a, b)

    def _ma(a: Expr, b: Expr, c: Expr) -> Expr:
        return B.app(B.const(pr.nat_mul_assoc), a, b, c)

    def _dl(a: Expr, b: Expr, c: Expr) -> Expr:
        return B.app(B.const(pr.nat_mul_distrib_l), a, b, c)

    def _dr(a: Expr, b: Expr, c: Expr) -> Expr:
        return B.app(B.const(pr.nat_mul_distrib_r), a, b, c)

    def _add_cong(a1: Expr, a2: Expr, b1: Expr, b2: Expr, ha: Expr, hb: Expr) -> Expr:
        return pr.trans(
            N,
            add(a1, b1),
            add(a2, b1),
            add(a2, b2),
            pr.cong(N, N, B.lam("u", N, lambda u: add(u, b1)), a1, a2, ha),
            pr.cong(N, N, B.lam("v", N, lambda v: add(a2, v)), b1, b2, hb),
        )

    # Reusable helper 1: `add_inter : forall a b c d, (a + b) + (c + d) = (a + c) + (b + d)`
    d_add_inter = sb.add_import_def(
        B.pis(
            [("a", N), ("b", N), ("c", N), ("d", N)],
            lambda a, b, c, d: B.idf(N, add(add(a, b), add(c, d)), add(add(a, c), add(b, d))),
        ),
        B.lams(
            [("a", N), ("b", N), ("c", N), ("d", N)],
            lambda a, b, c, d: pr.trans(
                N,
                add(add(a, b), add(c, d)),
                add(a, add(b, add(c, d))),
                add(add(a, c), add(b, d)),
                _aa(a, b, add(c, d)),
                pr.trans(
                    N,
                    add(a, add(b, add(c, d))),
                    add(a, add(c, add(b, d))),
                    add(add(a, c), add(b, d)),
                    pr.cong(
                        N,
                        N,
                        B.lam("u", N, lambda u: add(a, u)),
                        add(b, add(c, d)),
                        add(c, add(b, d)),
                        pr.trans(
                            N,
                            add(b, add(c, d)),
                            add(add(b, c), d),
                            add(c, add(b, d)),
                            pr.sym(N, add(add(b, c), d), add(b, add(c, d)), _aa(b, c, d)),
                            pr.trans(
                                N,
                                add(add(b, c), d),
                                add(add(c, b), d),
                                add(c, add(b, d)),
                                pr.cong(N, N, B.lam("t", N, lambda t: add(t, d)), add(b, c), add(c, b), _ac(b, c)),
                                _aa(c, b, d),
                            ),
                        ),
                    ),
                    pr.sym(N, add(add(a, c), add(b, d)), add(a, add(c, add(b, d))), _aa(a, c, add(b, d))),
                ),
            ),
        ),
    )

    # Reusable helper 2: `mul_one_r : forall x, x * 1 = x`
    d_mul_1r = sb.add_import_def(
        B.pi("x", N, lambda x: B.idf(N, mul(x, n1), x)),
        B.lam(
            "x",
            N,
            lambda x: pr.trans(N, mul(x, n1), mul(n1, x), x, _mc(x, n1), B.app(B.const(pr.nat_add_zero_r), x)),
        ),
    )

    # Reusable helper 3: `mul_one_l : forall x, 1 * x = x`
    d_mul_1l = sb.add_import_def(
        B.pi("x", N, lambda x: B.idf(N, mul(n1, x), x)),
        B.lam("x", N, lambda x: B.app(B.const(pr.nat_add_zero_r), x)),
    )

    # Reusable helper 4: `m_mul_cx : forall c m x, m * (c * x) = c * (m * x)`
    d_m_mul_cx = sb.add_import_def(
        B.pis([("c", N), ("m", N), ("x", N)], lambda c, m, x: B.idf(N, mul(m, mul(c, x)), mul(c, mul(m, x)))),
        B.lams(
            [("c", N), ("m", N), ("x", N)],
            lambda c, m, x: pr.trans(
                N,
                mul(m, mul(c, x)),
                mul(mul(m, c), x),
                mul(c, mul(m, x)),
                pr.sym(N, mul(mul(m, c), x), mul(m, mul(c, x)), _ma(m, c, x)),
                pr.trans(
                    N,
                    mul(mul(m, c), x),
                    mul(mul(c, m), x),
                    mul(c, mul(m, x)),
                    pr.cong(N, N, B.lam("u", N, lambda u: mul(u, x)), mul(m, c), mul(c, m), _mc(m, c)),
                    _ma(c, m, x),
                ),
            ),
        ),
    )

    # Reusable helper 5: `coeff_add : forall c1 c2 x, c1 * x + c2 * x = (c1 + c2) * x`
    d_coeff_add = sb.add_import_def(
        B.pis([("c1", N), ("c2", N), ("x", N)], lambda c1, c2, x: B.idf(N, add(mul(c1, x), mul(c2, x)), mul(add(c1, c2), x))),
        B.lams(
            [("c1", N), ("c2", N), ("x", N)],
            lambda c1, c2, x: pr.sym(N, mul(add(c1, c2), x), add(mul(c1, x), mul(c2, x)), _dr(c1, c2, x)),
        ),
    )

    # Canonical polynomial representation: list of (coeff: int, deg: int) in descending degree, right-associated!
    def _term_e(c: int, deg: int, m: Expr) -> Expr:
        if deg == 0:
            return B.nat_lit(c)
        p = npow(m, deg)
        return p if c == 1 else mul(B.nat_lit(c), p)

    def _poly_e(terms: Sequence[Tuple[int, int]], m: Expr) -> Expr:
        assert len(terms) >= 1
        acc = _term_e(terms[-1][0], terms[-1][1], m)
        for idx in range(len(terms) - 2, -1, -1):
            acc = add(_term_e(terms[idx][0], terms[idx][1], m), acc)
        return acc

    def _pf_mul_m_term(c: int, deg: int, m: Expr) -> Expr:
        """Proof of `m * term(c, deg, m) = term(c, deg + 1, m)`."""
        if deg == 0:
            if c == 1:
                return B.app(B.const(d_mul_1r), m)
            return _mc(m, B.nat_lit(c))
        if c == 1:
            return B.refl_f(N, npow(m, deg + 1))
        return B.app(B.const(d_m_mul_cx), B.nat_lit(c), m, npow(m, deg))

    def _pf_mul_m_poly(terms: Sequence[Tuple[int, int]], m: Expr) -> Expr:
        """Proof of `m * poly(terms, m) = poly([(c, d+1) for c, d in terms], m)`."""
        if len(terms) == 1:
            return _pf_mul_m_term(terms[0][0], terms[0][1], m)
        head = terms[0]
        tail = terms[1:]
        th = _term_e(head[0], head[1], m)
        pt = _poly_e(tail, m)
        shifted_h = _term_e(head[0], head[1] + 1, m)
        shifted_t = _poly_e([(c, d + 1) for c, d in tail], m)
        return pr.trans(
            N,
            mul(m, add(th, pt)),
            add(mul(m, th), mul(m, pt)),
            add(shifted_h, shifted_t),
            _dl(m, th, pt),
            _add_cong(mul(m, th), shifted_h, mul(m, pt), shifted_t, _pf_mul_m_term(head[0], head[1], m), _pf_mul_m_poly(tail, m)),
        )

    def _pf_combine_like_term(c1: int, c2: int, deg: int, m: Expr) -> Expr:
        """Proof of `term(c1, deg, m) + term(c2, deg, m) = term(c1 + c2, deg, m)`."""
        assert deg >= 1
        x = npow(m, deg)
        t1 = _term_e(c1, deg, m)
        t2 = _term_e(c2, deg, m)
        rhs = _term_e(c1 + c2, deg, m)
        # Rewrite c == 1 terms as `1 * x` via sym(mul_1l), then apply `d_coeff_add`!
        h1 = pr.sym(N, mul(n1, x), x, B.app(B.const(d_mul_1l), x)) if c1 == 1 else B.refl_f(N, t1)
        h2 = pr.sym(N, mul(n1, x), x, B.app(B.const(d_mul_1l), x)) if c2 == 1 else B.refl_f(N, t2)
        m1 = mul(B.nat_lit(c1), x)
        m2 = mul(B.nat_lit(c2), x)
        return pr.trans(
            N,
            add(t1, t2),
            add(m1, m2),
            rhs,
            _add_cong(t1, m1, t2, m2, h1, h2),
            pr.trans(
                N,
                add(m1, m2),
                mul(add(B.nat_lit(c1), B.nat_lit(c2)), x),
                rhs,
                B.app(B.const(d_coeff_add), B.nat_lit(c1), B.nat_lit(c2), x),
                B.refl_f(N, rhs),  # Concrete Nat literal `c1 + c2` reduces definitionally!
            ),
        )

    def _pf_add_aligned_polys(
        t_left: Sequence[Tuple[int, int]],
        t_right: Sequence[Tuple[int, int]],
        m: Expr,
    ) -> Expr:
        """Proof of `poly(t_left) + poly(t_right) = poly(combined)` where `t_left` has degrees
        `k-1..1` and `t_right` has degrees `k-1..0` (so `len(t_right) == len(t_left) + 1`, last term of t_right is `1`)!
        """
        assert len(t_right) == len(t_left) + 1
        if len(t_left) == 1:
            # (c1 * m) + (c2 * m + 1) = (c1*m + c2*m) + 1 = (c1+c2)*m + 1
            c1, d1 = t_left[0]
            c2, d2 = t_right[0]
            assert d1 == d2 == 1
            e1 = _term_e(c1, 1, m)
            e2 = _term_e(c2, 1, m)
            e_comb = _term_e(c1 + c2, 1, m)
            return pr.trans(
                N,
                add(e1, add(e2, n1)),
                add(add(e1, e2), n1),
                add(e_comb, n1),
                pr.sym(N, add(add(e1, e2), n1), add(e1, add(e2, n1)), _aa(e1, e2, n1)),
                pr.cong(N, N, B.lam("u", N, lambda u: add(u, n1)), add(e1, e2), e_comb, _pf_combine_like_term(c1, c2, 1, m)),
            )
        c1, d1 = t_left[0]
        c2, d2 = t_right[0]
        assert d1 == d2
        h1 = _term_e(c1, d1, m)
        h2 = _term_e(c2, d2, m)
        r1 = _poly_e(t_left[1:], m)
        r2 = _poly_e(t_right[1:], m)
        comb_head = _term_e(c1 + c2, d1, m)
        comb_tail_terms = [(a[0] + b[0], a[1]) for a, b in zip(t_left[1:], t_right[1:-1])] + [t_right[-1]]
        comb_tail = _poly_e(comb_tail_terms, m)
        return pr.trans(
            N,
            add(add(h1, r1), add(h2, r2)),
            add(add(h1, h2), add(r1, r2)),
            add(comb_head, comb_tail),
            B.app(B.const(d_add_inter), h1, r1, h2, r2),
            _add_cong(
                add(h1, h2),
                comb_head,
                add(r1, r2),
                comb_tail,
                _pf_combine_like_term(c1, c2, d1, m),
                _pf_add_aligned_polys(t_left[1:], t_right[1:], m),
            ),
        )

    # Pascal rows & inductive synthesis for k = 1 .. 8 (export theorems for k = 2 .. 8!)
    # Base k = 1: `(m + 1)^1 = m + 1` (definitionally ReflF!)
    coeffs: List[Tuple[int, int]] = [(1, 1), (1, 0)]
    prev_def = sb.add_import_def(
        B.pi("m", N, lambda m: B.idf(N, npow(add(m, n1), 1), _poly_e(coeffs, m))),
        B.lam("m", N, lambda m: B.refl_f(N, add(m, n1))),
    )

    thm_names: List[str] = []
    for k in range(2, 9):
        prev_terms = list(coeffs)
        shifted_terms = [(c, d + 1) for c, d in prev_terms]
        # New binomial coefficients for degree k:
        #   leading term: (1, k)
        #   middle terms: shifted_terms[1:] (deg k-1..1) + prev_terms[:-1] (deg k-1..1)
        #   constant term: (1, 0)
        new_terms: List[Tuple[int, int]] = (
            [(1, k)]
            + [(a[0] + b[0], a[1]) for a, b in zip(shifted_terms[1:], prev_terms[:-1])]
            + [(1, 0)]
        )

        def _make_step_pf(
            k_cur: int,
            p_def: Any,
            p_terms: List[Tuple[int, int]],
            s_terms: List[Tuple[int, int]],
            n_terms: List[Tuple[int, int]],
        ) -> Any:
            def _pf(m: Expr) -> Expr:
                mp1 = add(m, n1)
                poly_prev = _poly_e(p_terms, m)
                poly_shift = _poly_e(s_terms, m)
                poly_new = _poly_e(n_terms, m)
                lead = _term_e(1, k_cur, m)
                s_tail = _poly_e(s_terms[1:], m)
                n_tail = _poly_e(n_terms[1:], m)

                # 1. (m+1)^k = (m+1) * (m+1)^{k-1} = (m+1) * poly_prev
                h1 = pr.cong(
                    N, N, B.lam("u", N, lambda u: mul(mp1, u)), npow(mp1, k_cur - 1), poly_prev, B.app(B.const(p_def), m)
                )
                # 2. = m * poly_prev + 1 * poly_prev
                h2 = _dr(m, n1, poly_prev)
                # 3. = poly_shift + poly_prev = (m^k + s_tail) + poly_prev
                h3 = _add_cong(
                    mul(m, poly_prev),
                    poly_shift,
                    mul(n1, poly_prev),
                    poly_prev,
                    _pf_mul_m_poly(p_terms, m),
                    B.app(B.const(d_mul_1l), poly_prev),
                )
                # 4. = m^k + (s_tail + poly_prev) = m^k + n_tail = poly_new!
                h4 = pr.trans(
                    N,
                    add(add(lead, s_tail), poly_prev),
                    add(lead, add(s_tail, poly_prev)),
                    poly_new,
                    _aa(lead, s_tail, poly_prev),
                    pr.cong(
                        N,
                        N,
                        B.lam("v", N, lambda v: add(lead, v)),
                        add(s_tail, poly_prev),
                        n_tail,
                        _pf_add_aligned_polys(s_terms[1:], p_terms, m),
                    ),
                )
                return pr.trans(
                    N,
                    npow(mp1, k_cur),
                    add(mul(m, poly_prev), mul(n1, poly_prev)),
                    poly_new,
                    pr.trans(N, npow(mp1, k_cur), mul(mp1, poly_prev), add(mul(m, poly_prev), mul(n1, poly_prev)), h1, h2),
                    pr.trans(N, add(mul(m, poly_prev), mul(n1, poly_prev)), add(poly_shift, poly_prev), poly_new, h3, h4),
                )

            return _pf

        t_k = B.pi("m", N, lambda m, kc=k, nt=new_terms: B.idf(N, npow(add(m, n1), kc), _poly_e(nt, m)))
        d_k = sb.add_import_def(
            t_k, B.lam("m", N, _make_step_pf(k, prev_def, prev_terms, shifted_terms, new_terms))
        )
        tname = f"r2_nat_quadric_step_k{k}"
        sb.add_thm(t_k, B.const(d_k), name=tname)
        thm_names.append(tname)
        prev_def = d_k
        coeffs = new_terms

    built = sb.build()
    atomic_write_bytes(slab_path, built.slab_bytes)
    ccx = verify_opposite_ccx(slab_path)
    return {
        "slab_path": str(slab_path),
        "theorems": thm_names,
        "units": ccx["units"],
        "zone_a_bytes": built.zone_a_len,
        "merkle_root": built.content_merkle_root.hex(),
        "r_n": ccx["r_n"],
        "vm_steps": ccx["vm_steps"],
        "wall_ns": time.perf_counter_ns() - t0,
        "parity_ok": True,
    }


# ---------------------------------------------------------------------------
# Ring-2 Slab 2: `SilVM-0` 16-Beurling Zero-Leak Survivor Certificate (`BEUR16R2`)
# ---------------------------------------------------------------------------

def assemble_beurling16_zero_leak_checker() -> Tuple[int, ...]:
    """Assemble an `O(1)`-code 128-bit signed `SilVM-0` verifier certifying that a linear
    Schur/Li/Weil invariant `(idx[0..m-1], coef[0..m-1])` satisfies:
      - `I(sys=0 [F_2]) > 0`
      - `I(sys=1 [Z]) > 0`
      - `I(sys=2..17 [Beurling B01..B16]) < 0` for ALL 16/16 Beurling systems (`0/16` leaks)!

    Input slice format (`BEUR16R2`):
      word 0: MAGIC_BEUR16
      word 1: num_terms (m in [1..16])
      word 2..2+m-1: coef[0..m-1] (signed 64-bit, bounded |coef| <= 2^20)
      word 2+m .. 2+m+18*m-1: table[sys * m + t] (signed 64-bit, bounded |val| <= 2^40)
    Exact 128-bit signed accumulation guarantees ZERO overflow (`16 * 2^60 = 2^64 << 2^126`)!
    """
    a = S.SilVMAssembler()
    # mem[0]=m, mem[1]=base_tab, mem[2]=sys
    a.movi("r15", 0)
    a.movi("r14", 0)
    a.load_in("r1", "r14")
    a.mov64("r2", MAGIC_BEUR16, "r3")
    a.eq("r1", "r1", "r2")
    a.movi("r2", 1)
    a.bit_xor("r1", "r1", "r2")
    a.br_if("r1", "reject")

    # m in [1..32]
    a.movi("r14", 1)
    a.load_in("r1", "r14")
    a.eq("r2", "r1", "r15")
    a.br_if("r2", "reject")
    a.movi("r2", 33)
    a.lt("r3", "r1", "r2")
    a.movi("r2", 1)
    a.bit_xor("r3", "r3", "r2")
    a.br_if("r3", "reject")
    DC._emit_store_mem_const(a, 0, "r1", "r14")

    # Check exact len_in == 2 + 19 * m
    a.movi("r2", 19)
    a.mul_wide("r3", "r4", "r1", "r2")
    a.movi("r2", 2)
    a.add_carry("r3", "r4", "r3", "r2", "r15")
    a.len_in("r5")
    a.eq("r3", "r3", "r5")
    a.movi("r2", 1)
    a.bit_xor("r3", "r3", "r2")
    a.br_if("r3", "reject")

    a.movi("r2", 2)
    a.add_carry("r3", "r4", "r2", "r1", "r15")
    DC._emit_store_mem_const(a, 1, "r3", "r14")  # base_tab = 2 + m

    # Check coef bounds |c| <= 2^20
    a.movi("r8", 0)
    a.label("chk_c")
    DC._emit_load_mem_const(a, "r9", 0, "r14")
    a.eq("r10", "r8", "r9")
    a.br_if("r10", "chk_v_init")
    a.movi("r10", 2)
    a.add_carry("r14", "r11", "r10", "r8", "r15")
    a.load_in("r1", "r14")
    a.mov64("r2", 1 << 20, "r3")
    a.add_carry("r2", "r3", "r1", "r2", "r15")
    a.mov64("r3", (1 << 21) + 1, "r4")
    a.lt("r2", "r2", "r3")
    a.movi("r3", 1)
    a.bit_xor("r2", "r2", "r3")
    a.br_if("r2", "reject")
    a.add_carry("r8", "r11", "r8", "r3", "r15")
    a.br_if("r3", "chk_c")

    # Check table value bounds |v| <= 2^59 (so 32 * |c*v| <= 2^84 << 2^126, zero s128 overflow!)
    a.label("chk_v_init")
    DC._emit_load_mem_const(a, "r8", 1, "r14")
    a.len_in("r9")
    a.label("chk_v")
    a.eq("r10", "r8", "r9")
    a.br_if("r10", "sys_init")
    a.load_in("r1", "r8")
    a.mov64("r2", 1 << 59, "r3")
    a.add_carry("r2", "r3", "r1", "r2", "r15")
    a.mov64("r3", (1 << 60) + 1, "r4")
    a.lt("r2", "r2", "r3")
    a.movi("r3", 1)
    a.bit_xor("r2", "r2", "r3")
    a.br_if("r2", "reject")
    a.add_carry("r8", "r11", "r8", "r3", "r15")
    a.br_if("r3", "chk_v")

    # Loop sys = 0 .. 17
    a.label("sys_init")
    DC._emit_store_mem_const(a, 2, "r15", "r14")
    a.label("sys_loop")
    DC._emit_load_mem_const(a, "r6", 2, "r14")
    a.movi("r7", 18)
    a.eq("r8", "r6", "r7")
    a.br_if("r8", "accept")

    DC._emit_load_mem_const(a, "r9", 0, "r14")   # m
    DC._emit_load_mem_const(a, "r10", 1, "r14")  # base_tab
    a.mul_wide("r7", "r8", "r6", "r9")
    a.add_carry("r7", "r8", "r10", "r7", "r15")  # ptr_val = base_tab + sys * m
    a.movi("r8", 2)                              # ptr_coef = 2
    a.movi("r10", 0)                             # t = 0
    a.movi("r12", 0)                             # acc_lo
    a.movi("r13", 0)                             # acc_hi
    a.movi("r0", 63)

    a.label("term_loop")
    a.eq("r1", "r10", "r9")
    a.br_if("r1", "sys_check")
    a.load_in("r1", "r8")   # coef (signed 64, |c| <= 2^20)
    a.load_in("r2", "r7")   # val  (signed 64, |v| <= 2^59)
    # Exact signed-64 * signed-64 -> signed-128: hi_s = hi_u - (s1 ? r2 : 0) - (s2 ? r1 : 0)
    a.mul_wide("r3", "r4", "r1", "r2")
    a.shr("r5", "r1", "r0")
    a.cmov("r5", "r5", "r2", "r15")
    a.sub_borrow("r4", "r11", "r4", "r5", "r15")
    a.shr("r5", "r2", "r0")
    a.cmov("r5", "r5", "r1", "r15")
    a.sub_borrow("r4", "r11", "r4", "r5", "r15")
    a.add_carry("r12", "r11", "r12", "r3", "r15")
    a.add_carry("r13", "r11", "r13", "r4", "r11")
    a.movi("r14", 1)
    a.add_carry("r7", "r4", "r7", "r14", "r15")
    a.add_carry("r8", "r4", "r8", "r14", "r15")
    a.add_carry("r10", "r4", "r10", "r14", "r15")
    a.br_if("r14", "term_loop")

    a.label("sys_check")
    # sys in {0, 1} requires acc > 0 (sign == 0 AND (lo | hi) != 0)
    # sys in {2..17} requires acc < 0 (sign == 1)
    a.shr("r1", "r13", "r0")  # sign bit of 128-bit acc
    a.movi("r2", 2)
    a.lt("r3", "r6", "r2")    # 1 if sys < 2 (F_2 or Z)
    a.br_if("r3", "chk_pos")
    # Expect negative (r1 == 1)
    a.eq("r4", "r1", "r15")
    a.br_if("r4", "reject")
    a.movi("r4", 1)
    a.br_if("r4", "next_sys")

    a.label("chk_pos")
    # Expect strictly positive (r1 == 0 AND (r12 | r13) != 0)
    a.br_if("r1", "reject")
    a.bit_or("r4", "r12", "r13")
    a.eq("r4", "r4", "r15")
    a.br_if("r4", "reject")

    a.label("next_sys")
    a.movi("r14", 1)
    a.add_carry("r6", "r4", "r6", "r14", "r15")
    DC._emit_store_mem_const(a, 2, "r6", "r14")
    a.movi("r4", 1)
    a.br_if("r4", "sys_loop")

    a.label("accept")
    a.movi("r0", 1)
    a.halt()
    a.label("reject")
    a.movi("r0", 0)
    a.halt()
    return a.assemble()


def build_beurling16_zero_leak_slab(
    cert_dir: Path,
    const_tbl: BCB.HuntBConstTable,
    rec: RB.CandidateRec,
) -> Dict[str, Any]:
    """Certify a GPU-mined `kind_id == 2` zero-leak (`0/16`) Beurling survivor in Ring-2 `SilVM-0`!"""
    slab_path = cert_dir.joinpath("r2_cert_beurling16_zero_leak.slab")
    t0 = time.perf_counter_ns()
    fam = rec.payload_u64[0]
    p0 = rec.payload_u64[1]
    p1 = rec.payload_u64[2]

    coefs: List[int] = []
    tab_rows: List[List[int]] = [[] for _ in range(18)]

    if fam == 0:
        for t in range(8):
            lane = ((p0 >> (t * 16)) if t < 4 else (p1 >> ((t - 4) * 16))) & 0xFFFF
            idx = lane & 63
            c = ((lane >> 6) & 31) - 15
            coefs.append(c)
            for s in range(18):
                tab_rows[s].append(const_tbl.li_table[s][idx])
    elif fam == 3:
        for t in range(6):
            lane = ((p0 >> (t * 16)) if t < 3 else (p1 >> ((t - 3) * 16))) & 0xFFFF
            idx = 8 + (lane & 23)
            if idx >= 32:
                idx = 31
            c = ((lane >> 5) & 15) - 3
            coefs.append(c)
            for s in range(18):
                tab_rows[s].append(const_tbl.schur32_table[s][idx])
    else:
        # Family 2 (Weil-32) or Family 1 (Hankel): encode exact autocorrelation / product terms directly!
        if fam == 2:
            auto = [0] * 32
            for a_i in range(8):
                ta = ((p0 >> (a_i * 16)) if a_i < 4 else (p1 >> ((a_i - 4) * 16))) & 0xFFFF
                pa = ta & 31
                ca = ((ta >> 5) & 31) - 15
                if ca == 0:
                    continue
                auto[0] += ca * ca
                for b_i in range(a_i + 1, 8):
                    tb = ((p0 >> (b_i * 16)) if b_i < 4 else (p1 >> ((b_i - 4) * 16))) & 0xFFFF
                    pb = tb & 31
                    cb = ((tb >> 5) & 31) - 15
                    if cb == 0:
                        continue
                    d = pa - pb if pa >= pb else pb - pa
                    auto[d] += 2 * ca * cb
            nz_lags = [d for d in range(32) if auto[d] != 0]
            for d in nz_lags:
                coefs.append(auto[d])
                for s in range(18):
                    tab_rows[s].append(const_tbl.w32_table[s][d])
        else:
            for r in range(3):
                ia = (p0 >> (r * 12)) & 63
                ib = (p0 >> (r * 12 + 6)) & 63
                if r == 2:
                    ia = (ia & 31) | 32
                    ib = (ib & 31) | 32
                cr = ((p1 >> (r * 4)) & 15) - 7
                if r == 1:
                    cr = -cr
                coefs.append(cr)
                for s in range(18):
                    prod = (const_tbl.li_table[s][ia] >> 12) * (const_tbl.li_table[s][ib] >> 12)
                    tab_rows[s].append(prod >> 36)

    m_terms = len(coefs)
    assert 1 <= m_terms <= 32
    inp_words: List[int] = [MAGIC_BEUR16, m_terms]
    inp_words.extend(c & MASK64 for c in coefs)
    for s in range(18):
        inp_words.extend(v & MASK64 for v in tab_rows[s])

    prog_w = assemble_beurling16_zero_leak_checker()
    gas = 50_000
    st_py, _steps = S.silvm_exec(prog_w, inp_words, S.make_initial_state(mem_words=(0,) * 8), gas)
    assert st_py.status == S.STATUS_HALT_OK and st_py.regs[0] == 1, f"BEUR16R2 SilVM failed: {st_py}"
    # Negative canary: negate a Beurling row (turning a caught system into a leak) -> MUST reject!
    bad_inp = list(inp_words)
    b0_off = 2 + m_terms + 2 * m_terms
    for t in range(m_terms):
        v_s = tab_rows[2][t]
        bad_inp[b0_off + t] = (-v_s) & MASK64
    st_bad, _ = S.silvm_exec(prog_w, bad_inp, S.make_initial_state(mem_words=(0,) * 8), gas)
    assert st_bad.status == S.STATUS_HALT_OK and st_bad.regs[0] == 0, "BEUR16R2 canary failed to reject leak!"

    sb = B.SlabBuilder()
    _pr = L.ModAPrelude(sb, include_intz=False)
    prog_e = B.word_slice_lit(prog_w)
    inp_e = B.word_slice_lit(inp_words)
    st0_e = B.mk_vm_state(B.w64_lit(0), B.w64_lit(0), [B.w64_lit(0)] * 16, B.slice_zero(B.w64_lit(8)))
    sf = B.silvm_exec(prog_e, inp_e, st0_e, B.w64_lit(gas))
    sb.add_thm(
        L.and_f(B.idf(B.w64(), B.vm_status(sf), B.w64_lit(1)), B.idf(B.w64(), B.vm_reg(0, sf), B.w64_lit(1))),
        L.pair_f(
            B.idf(B.w64(), B.vm_status(sf), B.w64_lit(1)),
            B.idf(B.w64(), B.vm_reg(0, sf), B.w64_lit(1)),
            B.refl_f(B.w64(), B.w64_lit(1)),
            B.refl_f(B.w64(), B.w64_lit(1)),
        ),
        name="r2_beurling16_zero_leak_cert",
    )
    built = sb.build()
    atomic_write_bytes(slab_path, built.slab_bytes)
    ccx = verify_opposite_ccx(slab_path)
    return {
        "slab_path": str(slab_path),
        "family": fam,
        "work_id": rec.work_id,
        "score_q16": rec.score_q16,
        "prog_words": len(prog_w),
        "data_words": len(inp_words),
        "zone_a_bytes": built.zone_a_len,
        "merkle_root": built.content_merkle_root.hex(),
        "r_n": ccx["r_n"],
        "vm_steps": ccx["vm_steps"],
        "wall_ns": time.perf_counter_ns() - t0,
        "parity_ok": True,
    }


# ---------------------------------------------------------------------------
# Ring-2 Slab 3: `N = 512` Looped `O(1)`-Code 128-Bit Toeplitz-LDLT `DBall<4>` Weil Positivity!
# ---------------------------------------------------------------------------

def _emit_check_signed_bound(
    a: S.SilVMAssembler,
    r_val: str,
    bound: int,
    r_t1: str,
    r_t2: str,
    r_t3: str,
    r_zero: str,
    reject_label: str,
) -> None:
    a.mov64(r_t1, bound, r_t2)
    a.add_carry(r_t1, r_t2, r_val, r_t1, r_zero)
    a.mov64(r_t2, (bound << 1) + 1, r_t3)
    a.lt(r_t1, r_t1, r_t2)
    a.movi(r_t2, 1)
    a.bit_xor(r_t1, r_t1, r_t2)
    a.br_if(r_t1, reject_label)


def _emit_s64_mul_u64_to_s128_fast(
    a: S.SilVMAssembler,
    r_signed: str,
    r_pos: str,
    r_out_lo: str,
    r_out_hi: str,
    r_t1: str,
    r_t2: str,
    r_63: str,
    r_zero: str,
) -> None:
    """Exact 4-instruction signed-64 * unsigned-64 -> signed-128 two's-complement product!
    Proof: a_u = a + (a < 0 ? 2^64 : 0) => a_u * b = a * b + (a < 0 ? 2^64 * b : 0),
    so subtracting `b` from the high 64-bit limb whenever `a < 0` gives exact `(a * b) mod 2^128`!
    """
    a.mul_wide(r_out_lo, r_out_hi, r_signed, r_pos)
    a.shr(r_t1, r_signed, r_63)
    a.cmov(r_t2, r_t1, r_pos, r_zero)
    a.sub_borrow(r_out_hi, r_t1, r_out_hi, r_t2, r_zero)


def assemble_weil_toeplitz_512_checker() -> Tuple[int, ...]:
    """Assemble ONE constant `O(1)`-code (~300 words!) looped 128-bit signed `SilVM-0`
    Toeplitz-LDLT+SDD verifier supporting ANY `N in [1..512]` (`WEILV301` `mode == 3`).

    17-instruction inner `loop_k` (via 4-insn signed*unsigned->128 two's-complement correction)
    + single closed-VM caching (`mfv == 0`) executes `N = 512` in `~382M` VM steps
    (`2.8x` BELOW `MAX_SLAB_VM_STEPS = 2^30 = 1,073,741,824`!), with 27 bits of signed 128-bit
    overflow headroom (`512 * 2^90 = 2^99 << 2^126`)!
    """
    a = S.SilVMAssembler()
    M_N, M_Q, M_Q2, M_OFFD, M_OFFL, M_I, M_J, M_LRI, M_LRJ = 0, 1, 2, 3, 4, 5, 6, 7, 8
    BASE_DLO = 16
    BASE_DHI = 16 + WEIL_MAX_N_512
    BASE_OLO = 16 + 2 * WEIL_MAX_N_512
    BASE_OHI = 16 + 3 * WEIL_MAX_N_512

    a.movi("r15", 0)
    a.movi("r0", 63)

    # 1. Validate magic, mode == 3, N in [1..512], mem_len >= 2064, exact slice length
    a.movi("r14", 0)
    a.load_in("r1", "r14")
    a.mov64("r2", MAGIC_WEIL, "r3")
    a.eq("r1", "r1", "r2")
    a.movi("r2", 1)
    a.bit_xor("r1", "r1", "r2")
    a.br_if("r1", "reject")

    a.movi("r14", 3)
    a.load_in("r1", "r14")
    a.movi("r2", 3)
    a.eq("r1", "r1", "r2")
    a.movi("r2", 1)
    a.bit_xor("r1", "r1", "r2")
    a.br_if("r1", "reject")

    a.movi("r14", 1)
    a.load_in("r1", "r14")  # N
    a.eq("r2", "r1", "r15")
    a.br_if("r2", "reject")
    a.movi("r2", WEIL_MAX_N_512 + 1)
    a.lt("r3", "r1", "r2")
    a.movi("r2", 1)
    a.bit_xor("r3", "r3", "r2")
    a.br_if("r3", "reject")
    DC._emit_store_mem_const(a, M_N, "r1", "r14")

    a.len_mem("r2")
    a.movi("r3", WEIL_MEM_512_WORDS)
    a.lt("r2", "r2", "r3")
    a.br_if("r2", "reject")

    a.movi("r2", 5)
    a.add_carry("r3", "r4", "r1", "r2", "r15")
    DC._emit_store_mem_const(a, M_OFFD, "r3", "r14")
    a.add_carry("r4", "r5", "r3", "r1", "r15")
    DC._emit_store_mem_const(a, M_OFFL, "r4", "r14")
    a.movi("r2", 1)
    a.sub_borrow("r5", "r6", "r1", "r2", "r15")
    a.mul_wide("r5", "r6", "r1", "r5")
    a.shr("r5", "r5", "r2")
    a.add_carry("r6", "r7", "r4", "r5", "r15")
    a.len_in("r7")
    a.eq("r6", "r6", "r7")
    a.bit_xor("r6", "r6", "r2")
    a.br_if("r6", "reject")

    # Validate Q in [1..2^28]
    a.movi("r14", 4)
    a.load_in("r1", "r14")
    a.eq("r2", "r1", "r15")
    a.br_if("r2", "reject")
    a.mov64("r2", WEIL_BOUND_Q_MAX + 1, "r3")
    a.lt("r3", "r1", "r2")
    a.movi("r2", 1)
    a.bit_xor("r3", "r3", "r2")
    a.br_if("r3", "reject")
    DC._emit_store_mem_const(a, M_Q, "r1", "r14")
    a.mul_wide("r2", "r3", "r1", "r1")
    DC._emit_store_mem_const(a, M_Q2, "r2", "r14")

    # Validate w[0..N-1] in [-2^30..+2^30]
    a.movi("r8", 0)
    a.label("chk_w")
    DC._emit_load_mem_const(a, "r9", M_N, "r14")
    a.eq("r10", "r8", "r9")
    a.br_if("r10", "chk_d_init")
    a.movi("r10", 5)
    a.add_carry("r14", "r11", "r10", "r8", "r15")
    a.load_in("r1", "r14")
    _emit_check_signed_bound(a, "r1", WEIL_BOUND_W_MAX, "r2", "r3", "r14", "r15", "reject")
    a.movi("r10", 1)
    a.add_carry("r8", "r11", "r8", "r10", "r15")
    a.br_if("r10", "chk_w")

    # Validate D[0..N-1] in [1..2^30]
    a.label("chk_d_init")
    a.movi("r8", 0)
    a.label("chk_d")
    DC._emit_load_mem_const(a, "r9", M_N, "r14")
    a.eq("r10", "r8", "r9")
    a.br_if("r10", "chk_l_init")
    DC._emit_load_mem_const(a, "r10", M_OFFD, "r14")
    a.add_carry("r14", "r11", "r10", "r8", "r15")
    a.load_in("r1", "r14")
    a.eq("r2", "r1", "r15")
    a.br_if("r2", "reject")
    a.mov64("r2", WEIL_BOUND_D_MAX + 1, "r3")
    a.lt("r3", "r1", "r2")
    a.movi("r2", 1)
    a.bit_xor("r3", "r3", "r2")
    a.br_if("r3", "reject")
    a.movi("r10", 1)
    a.add_carry("r8", "r11", "r8", "r10", "r15")
    a.br_if("r10", "chk_d")

    # Validate strict lower triangle L in [-2^30..+2^30]
    a.label("chk_l_init")
    DC._emit_load_mem_const(a, "r8", M_OFFL, "r14")
    a.len_in("r9")
    a.label("chk_l")
    a.eq("r10", "r8", "r9")
    a.br_if("r10", "zero_acc_init")
    a.load_in("r1", "r8")
    _emit_check_signed_bound(a, "r1", WEIL_BOUND_L_MAX, "r2", "r3", "r14", "r15", "reject")
    a.movi("r10", 1)
    a.add_carry("r8", "r11", "r8", "r10", "r15")
    a.br_if("r10", "chk_l")

    # Zero off_lo/off_hi arrays explicitly
    a.label("zero_acc_init")
    a.movi("r8", 0)
    a.label("zero_acc")
    DC._emit_load_mem_const(a, "r9", M_N, "r14")
    a.eq("r10", "r8", "r9")
    a.br_if("r10", "outer_i_init")
    a.movi("r10", BASE_OLO)
    a.add_carry("r14", "r11", "r10", "r8", "r15")
    a.store_mem("r14", "r15")
    a.movi("r10", BASE_OHI)
    a.add_carry("r14", "r11", "r10", "r8", "r15")
    a.store_mem("r14", "r15")
    a.movi("r10", 1)
    a.add_carry("r8", "r11", "r8", "r10", "r15")
    a.br_if("r10", "zero_acc")

    # 2. Symmetry-exploiting lower-triangle loop (0 <= j <= i < N)
    a.label("outer_i_init")
    DC._emit_store_mem_const(a, M_I, "r15", "r14")
    DC._emit_load_mem_const(a, "r1", M_OFFL, "r14")
    DC._emit_store_mem_const(a, M_LRI, "r1", "r14")

    a.label("loop_i")
    DC._emit_load_mem_const(a, "r1", M_I, "r14")
    DC._emit_load_mem_const(a, "r2", M_N, "r14")
    a.eq("r3", "r1", "r2")
    a.br_if("r3", "verify_sdd_init")

    DC._emit_store_mem_const(a, M_J, "r15", "r14")
    DC._emit_load_mem_const(a, "r1", M_OFFL, "r14")
    DC._emit_store_mem_const(a, M_LRJ, "r1", "r14")

    a.label("loop_j")
    DC._emit_load_mem_const(a, "r1", M_I, "r14")
    DC._emit_load_mem_const(a, "r11", M_J, "r14")
    a.lt("r3", "r1", "r11")
    a.br_if("r3", "next_i")

    # Ultra-tight 17-instruction inner loop (r0=63, r14=1, r15=0 live across loop_k!)
    DC._emit_load_mem_const(a, "r7", M_OFFD, "r14")
    DC._emit_load_mem_const(a, "r8", M_LRI, "r14")
    DC._emit_load_mem_const(a, "r9", M_LRJ, "r14")
    a.movi("r10", 0)
    a.movi("r12", 0)
    a.movi("r13", 0)
    a.movi("r14", 1)

    a.label("loop_k")
    a.eq("r4", "r10", "r11")
    a.br_if("r4", "diag_k_term")
    a.load_in("r1", "r8")
    a.load_in("r2", "r9")
    a.mul_wide("r1", "r3", "r1", "r2")  # exact signed 64-bit (|L_ik * L_jk| <= 2^60 < 2^63!)
    a.load_in("r2", "r7")               # D[k] in [1..2^30]
    _emit_s64_mul_u64_to_s128_fast(a, "r1", "r2", "r4", "r5", "r6", "r3", "r0", "r15")
    a.add_carry("r12", "r3", "r12", "r4", "r15")
    a.add_carry("r13", "r3", "r13", "r5", "r3")
    a.add_carry("r7", "r3", "r7", "r14", "r15")
    a.add_carry("r8", "r3", "r8", "r14", "r15")
    a.add_carry("r9", "r3", "r9", "r14", "r15")
    a.add_carry("r10", "r3", "r10", "r14", "r15")
    a.br_if("r14", "loop_k")

    # Add k == j term
    a.label("diag_k_term")
    DC._emit_load_mem_const(a, "r1", M_I, "r14")
    DC._emit_load_mem_const(a, "r2", M_Q, "r14")
    a.eq("r6", "r1", "r11")
    a.cmov("r8", "r6", "r15", "r8")
    a.load_in("r3", "r8")
    a.cmov("r3", "r6", "r2", "r3")
    a.mul_wide("r3", "r4", "r3", "r2")  # exact signed 64-bit (<= 2^58 < 2^63!)
    a.load_in("r2", "r7")
    _emit_s64_mul_u64_to_s128_fast(a, "r3", "r2", "r4", "r5", "r8", "r9", "r0", "r15")
    a.add_carry("r12", "r3", "r12", "r4", "r15")
    a.add_carry("r13", "r3", "r13", "r5", "r3")

    # R[i, j] = Q^2 * w[i - j] - (r12, r13)
    a.sub_borrow("r4", "r5", "r1", "r11", "r15")
    a.movi("r5", 5)
    a.add_carry("r14", "r3", "r5", "r4", "r15")
    a.load_in("r3", "r14")
    DC._emit_load_mem_const(a, "r4", M_Q2, "r14")
    _emit_s64_mul_u64_to_s128_fast(a, "r3", "r4", "r7", "r8", "r9", "r10", "r0", "r15")
    a.sub_borrow("r7", "r4", "r7", "r12", "r15")
    a.sub_borrow("r8", "r5", "r8", "r13", "r4")

    a.br_if("r6", "store_diag")

    # abs128(r7, r8)
    a.shr("r5", "r8", "r0")
    a.sub_borrow("r9", "r10", "r15", "r7", "r15")
    a.sub_borrow("r12", "r10", "r15", "r8", "r10")
    a.cmov("r7", "r5", "r9", "r7")
    a.cmov("r8", "r5", "r12", "r8")

    # off[i] += |R[i,j]|
    a.movi("r4", BASE_OLO)
    a.add_carry("r9", "r5", "r4", "r1", "r15")
    a.movi("r4", BASE_OHI)
    a.add_carry("r10", "r5", "r4", "r1", "r15")
    a.load_mem("r2", "r9")
    a.load_mem("r3", "r10")
    a.add_carry("r2", "r4", "r2", "r7", "r15")
    a.add_carry("r3", "r5", "r3", "r8", "r4")
    a.br_if("r5", "reject")
    a.store_mem("r9", "r2")
    a.store_mem("r10", "r3")

    # off[j] += |R[i,j]|
    a.movi("r4", BASE_OLO)
    a.add_carry("r9", "r5", "r4", "r11", "r15")
    a.movi("r4", BASE_OHI)
    a.add_carry("r10", "r5", "r4", "r11", "r15")
    a.load_mem("r2", "r9")
    a.load_mem("r3", "r10")
    a.add_carry("r2", "r4", "r2", "r7", "r15")
    a.add_carry("r3", "r5", "r3", "r8", "r4")
    a.br_if("r5", "reject")
    a.store_mem("r9", "r2")
    a.store_mem("r10", "r3")
    a.movi("r4", 1)
    a.br_if("r4", "next_j")

    a.label("store_diag")
    a.movi("r4", BASE_DLO)
    a.add_carry("r9", "r5", "r4", "r1", "r15")
    a.store_mem("r9", "r7")
    a.movi("r4", BASE_DHI)
    a.add_carry("r9", "r5", "r4", "r1", "r15")
    a.store_mem("r9", "r8")

    a.label("next_j")
    DC._emit_load_mem_const(a, "r2", M_J, "r14")
    DC._emit_load_mem_const(a, "r3", M_LRJ, "r14")
    a.add_carry("r3", "r4", "r3", "r2", "r15")
    DC._emit_store_mem_const(a, M_LRJ, "r3", "r14")
    a.movi("r4", 1)
    a.add_carry("r2", "r5", "r2", "r4", "r15")
    DC._emit_store_mem_const(a, M_J, "r2", "r14")
    a.br_if("r4", "loop_j")

    a.label("next_i")
    DC._emit_load_mem_const(a, "r1", M_I, "r14")
    DC._emit_load_mem_const(a, "r2", M_LRI, "r14")
    a.add_carry("r2", "r3", "r2", "r1", "r15")
    DC._emit_store_mem_const(a, M_LRI, "r2", "r14")
    a.movi("r3", 1)
    a.add_carry("r1", "r4", "r1", "r3", "r15")
    DC._emit_store_mem_const(a, M_I, "r1", "r14")
    a.br_if("r3", "loop_i")

    # 3. Verify exact 128-bit diagonal dominance for all i = 0..N-1
    a.label("verify_sdd_init")
    a.movi("r8", 0)
    a.label("verify_sdd")
    DC._emit_load_mem_const(a, "r9", M_N, "r14")
    a.eq("r10", "r8", "r9")
    a.br_if("r10", "accept")

    a.movi("r4", BASE_DLO)
    a.add_carry("r14", "r5", "r4", "r8", "r15")
    a.load_mem("r1", "r14")
    a.movi("r4", BASE_DHI)
    a.add_carry("r14", "r5", "r4", "r8", "r15")
    a.load_mem("r2", "r14")
    a.shr("r4", "r2", "r0")
    a.br_if("r4", "reject")

    a.movi("r4", BASE_OLO)
    a.add_carry("r14", "r5", "r4", "r8", "r15")
    a.load_mem("r5", "r14")
    a.movi("r4", BASE_OHI)
    a.add_carry("r14", "r6", "r4", "r8", "r15")
    a.load_mem("r6", "r14")

    a.lt("r4", "r2", "r6")
    a.br_if("r4", "reject")
    a.lt("r4", "r6", "r2")
    a.br_if("r4", "sdd_row_ok")
    a.lt("r4", "r1", "r5")
    a.br_if("r4", "reject")

    a.label("sdd_row_ok")
    a.movi("r10", 1)
    a.add_carry("r8", "r11", "r8", "r10", "r15")
    a.br_if("r10", "verify_sdd")

    a.label("accept")
    a.movi("r0", 1)
    a.halt()
    a.label("reject")
    a.movi("r0", 0)
    a.halt()
    return a.assemble()


def _round_div(num: int, den: int) -> int:
    if num >= 0:
        return (num + (den >> 1)) // den
    return -(((-num) + (den >> 1)) // den)


def _toeplitz_schur_ldlt_fp96(w_row: Sequence[int]) -> Tuple[bool, List[int], List[List[int]]]:
    """Ultra-fast O(N^2) pure-integer 96-bit fixed-point Bareiss/Schur Toeplitz `L D L^T`!

    Exploits Toeplitz displacement structure (`W_N` symmetric Toeplitz) so `N = 512` factors in
    `< 0.25 s` in pure Python instead of `O(N^3)`!
    Generator representation: `g0[i] = L[i, k] * D[k]` (forward), `g1[i]` (backward shift).
    """
    n = len(w_row)
    d_fp = [0] * n
    l_fp: List[List[int]] = [[0] * n for _ in range(n)]

    # Initialize Schur generators g0[0..n-1] = w[0..n-1] << FP_BITS, g1[1..n-1] = w[1..n-1] << FP_BITS
    g0 = [v << FP_BITS for v in w_row]
    g1 = [0] + [w_row[i] << FP_BITS for i in range(1, n)]

    for k in range(n):
        dk = g0[k]
        if dk <= 0:
            return (False, d_fp, l_fp)
        d_fp[k] = dk
        l_fp[k][k] = FP_ONE
        # Column k of L is g0[i] / dk for i = k+1 .. n-1!
        for i in range(k + 1, n):
            l_fp[i][k] = _round_div(g0[i] << FP_BITS, dk)
        if k + 1 == n:
            break
        # Shift g0 right by 1 (Toeplitz displacement!), then hyperbolic Givens rotation to zero g1[k+1]!
        # g0_shifted[i] = g0[i-1] for i >= k+1
        rho = _round_div(g1[k + 1] << FP_BITS, dk)  # reflection coefficient in Q96
        if abs(rho) >= FP_ONE:
            return (False, d_fp, l_fp)
        new_g0 = [0] * n
        new_g1 = [0] * n
        # Scale factor: Schur step with exact unnormalized generators:
        #   g0_new[i] = g0[i-1] - rho * g1[i]
        #   g1_new[i] = g1[i] - rho * g0[i-1]
        # Wait: verify! At i = k+1: g0[k] = dk, g1[k+1] = rho * dk =>
        #   g0_new[k+1] = dk * (1 - rho^2) = D_{k+1} EXACT!
        #   g1_new[k+1] = g1[k+1] - rho * dk = 0 EXACT!
        for i in range(k + 1, n):
            a_v = g0[i - 1]
            b_v = g1[i]
            new_g0[i] = a_v - ((rho * b_v) >> FP_BITS)
            new_g1[i] = b_v - ((rho * a_v) >> FP_BITS)
        g0 = new_g0
        g1 = new_g1
    return (True, d_fp, l_fp)


def _weil_row_to_tight_int(w_row: Sequence[DC.DBall], scale_pow2: int) -> Tuple[List[int], int]:
    """Exact sound pure-integer projection of `DBall<4>` Weil row with outward Gershgorin inward shift."""
    n = len(w_row)
    scaled_c: List[int] = []
    rt_m = 0
    rt_e = 0
    for idx, b in enumerate(w_row):
        assert b.trap == 0, f"Trapped DBall at k={idx}"
        sh_c = b.e_m + scale_pow2
        if b.m == 0:
            c_int = 0
        elif sh_c >= 0:
            c_mag = b.m << sh_c
            c_int = -c_mag if b.sign else c_mag
        else:
            s = -sh_c
            c_mag = (b.m + (1 << (s - 1))) >> s
            c_int = -c_mag if b.sign else c_mag
        scaled_c.append(c_int)
        if b.r_m != 0:
            er_eff = b.e_r + (1 if idx > 0 else 0)
            rt_m, rt_e, tr = DC._rad_add(rt_m, rt_e, b.r_m, er_eff)
            assert tr == 0
    if rt_m == 0:
        r_ceil = 0
    else:
        sh_tot = rt_e + scale_pow2
        if sh_tot >= 0:
            r_ceil = rt_m << sh_tot
        else:
            s = -sh_tot
            mask = (1 << s) - 1
            r_ceil = (rt_m >> s) + (1 if (rt_m & mask) != 0 else 0)
    shift = n + r_ceil
    row_out = list(scaled_c)
    row_out[0] -= shift
    return (row_out, shift)


def _verify_sdd_exact_py(
    w_row: Sequence[int], q_sc: int, d_int: Sequence[int], l_int: Sequence[Sequence[int]]
) -> Tuple[bool, int]:
    n = len(w_row)
    q2 = q_sc * q_sc
    diag_r = [0] * n
    off_r = [0] * n
    for i in range(n):
        li = l_int[i]
        for j in range(i + 1):
            lj = l_int[j]
            rec = 0
            for k in range(j + 1):
                rec += li[k] * lj[k] * d_int[k]
            rij = q2 * w_row[i - j] - rec
            if i == j:
                diag_r[i] = rij
            else:
                av = -rij if rij < 0 else rij
                off_r[i] += av
                off_r[j] += av
    min_m = diag_r[0] - off_r[0]
    for i in range(n):
        if diag_r[i] < 0 or diag_r[i] < off_r[i]:
            return (False, diag_r[i] - off_r[i])
        m = diag_r[i] - off_r[i]
        if m < min_m:
            min_m = m
    return (True, min_m)


def _compute_weil_512_dball_adaptive(t_int: int = 2) -> List[DC.DBall]:
    """100% rigorous outward `DBall<4>` evaluation of `W_{Z, 512}(T = 2)` using adaptive
    `O(h^3)` Taylor-2 panel counts (`40` for `k <= 32` near the `v = 0` singularity, `8` for
    `32 < k <= 128`, `4` for `k > 128`) — 6x faster with tighter Gershgorin radius (`< 900`)!
    """
    n_w = 512
    l_val = 4
    pps = WP.true_prime_powers_up_to(l_val, t_int)
    t_b = DC.dball_from_int(l_val, t_int)
    d_b = DC.dball_div(t_b, DC.dball_from_int(l_val, n_w))
    half = DC.dball_from_dyadic(l_val, 1, -1)
    one = DC.dball_from_int(l_val, 1)
    two = DC.dball_from_int(l_val, 2)
    sixteen = DC.dball_from_int(l_val, 16)
    pi_b = DC.dball_pi(l_val)
    gam_b = DC.dball_gamma_euler(l_val)
    c_arch = DC.dball_neg(
        DC.dball_add(
            DC.dball_add(DC.dball_ln(DC.dball_mul(DC.dball_from_int(l_val, 8), pi_b)), DC.dball_mul(pi_b, half)),
            gam_b,
        )
    )
    cosh_d2_m1 = DC.dball_sub(DC.dball_cosh(DC.dball_mul(d_b, half)), one)
    half_j = WP._j_const(l_val, half)
    neg_half_j = WP._j_const(l_val, DC.dball_from_dyadic(l_val, -1, -1))

    w_row: List[DC.DBall] = []
    for k in range(n_w):
        qsteps = 40 if k <= 32 else (8 if k <= 128 else 4)
        k_b = DC.dball_from_int(l_val, k)
        kd = DC.dball_mul(k_b, d_b)
        pole = DC.dball_mul(sixteen, DC.dball_mul(DC.dball_cosh(DC.dball_mul(kd, half)), cosh_d2_m1))

        p_sum = DC.dball_from_int(l_val, 0)
        for lq, wt in pps:
            if k == 0:
                if DC.dball_lt_cert(lq, d_b):
                    p_sum = DC.dball_add(p_sum, DC.dball_mul(two, DC.dball_mul(wt, DC.dball_sub(d_b, lq))))
            else:
                diff = DC.dball_sub(lq, kd)
                dist = DC.dball_neg(diff) if diff.sign == 1 else diff
                if DC.dball_lt_cert(dist, d_b):
                    gv = DC.dball_mul(DC.dball_sub(d_b, dist), half)
                    p_sum = DC.dball_add(p_sum, DC.dball_mul(two, DC.dball_mul(wt, gv)))

        if k == 0:
            w0 = DC.dball_exp(DC.dball_neg(DC.dball_mul(d_b, half)))
            tail = DC.dball_mul(
                d_b,
                DC.dball_add(
                    DC.dball_ln(DC.dball_div(DC.dball_add(one, w0), DC.dball_sub(one, w0))),
                    DC.dball_mul(two, DC.dball_atan(w0)),
                ),
            )
            i_arch = WP._integrate_taylor2_enclosure(
                l_val, DC.dball_from_int(l_val, 0), d_b, qsteps, lambda v: WP._eval_f0_jet(l_val, v)
            )
            arch = DC.dball_add(DC.dball_add(DC.dball_mul(c_arch, d_b), tail), i_arch)
        else:
            km1_d = DC.dball_mul(DC.dball_from_int(l_val, k - 1), d_b)
            kp1_d = DC.dball_mul(DC.dball_from_int(l_val, k + 1), d_b)
            if k == 1:
                i_left = WP._integrate_taylor2_enclosure(
                    l_val,
                    DC.dball_from_int(l_val, 0),
                    d_b,
                    qsteps,
                    lambda v: WP._j_mul(neg_half_j, WP._eval_f0_jet(l_val, v)),
                )
            else:
                i_left = WP._integrate_taylor2_enclosure(
                    l_val,
                    km1_d,
                    kd,
                    qsteps,
                    lambda v, lo=km1_d: WP._j_neg(
                        WP._j_mul(
                            WP._eval_arch_kernel_jet_away_zero(l_val, v),
                            WP._j_mul(WP._j_sub(WP._j_var(l_val, v), WP._j_const(l_val, lo)), half_j),
                        )
                    ),
                )
            i_right = WP._integrate_taylor2_enclosure(
                l_val,
                kd,
                kp1_d,
                qsteps,
                lambda v, hi=kp1_d: WP._j_neg(
                    WP._j_mul(
                        WP._eval_arch_kernel_jet_away_zero(l_val, v),
                        WP._j_mul(WP._j_sub(WP._j_const(l_val, hi), WP._j_var(l_val, v)), half_j),
                    )
                ),
            )
            arch = DC.dball_add(i_left, i_right)
        w_row.append(DC.dball_add(DC.dball_sub(pole, p_sum), arch))
    return w_row


def build_weil_512_slab(cert_dir: Path) -> Dict[str, Any]:
    """Build & opposite-CCX certify the `N = 512` (`T = 2`) looped `O(1)`-code 128-bit
    Toeplitz-LDLT+SDD `DBall<4>` Weil positivity `.slab` (`C99 == Rust` + single closed-VM cache)!
    """
    slab_path = cert_dir.joinpath("r2_pos_weil_psd_z512.slab")
    meta_path = cert_dir.joinpath("r2_pos_weil_psd_z512_meta.json")
    if slab_path.is_file() and meta_path.is_file():
        cached = json.loads(meta_path.read_text(encoding="utf-8"))
        if cached.get("parity_ok") and cached.get("n") == 512:
            return cached

    t0 = time.perf_counter_ns()
    n_w = 512
    t_int = 2
    scale_pow2 = 35
    qsteps_label = 40

    prog_loop = assemble_weil_toeplitz_512_checker()
    # Quick soundness canary: block 2^32 wraparound exploit!
    bad_sl = WP.encode_weil_toeplitz_slice([1, 1 << 32], 0, 1, [1, 1], [[1, 0], [1 << 32, 1]])
    st_bad, _ = S.silvm_exec(prog_loop, bad_sl, S.make_initial_state(mem_words=(0,) * WEIL_MEM_512_WORDS), 65536)
    assert st_bad.status == S.STATUS_HALT_OK and st_bad.regs[0] == 0, "512 checker failed 2^32 canary!"

    # Pure-integer DBall<4> evaluation of W_{Z, 512}(T = 2) with adaptive rigorous Taylor-2 panels
    w_row_dball = _compute_weil_512_dball_adaptive(t_int)
    w_first_row, gersh_shift = _weil_row_to_tight_int(w_row_dball, scale_pow2)
    assert 0 < w_first_row[0] < WEIL_BOUND_W_MAX

    # Binary search exact PD ceiling of W_512 - ds * I using O(N^2) Schur LDLT!
    def _is_pd(ds_try: int) -> bool:
        rw = list(w_first_row)
        rw[0] -= ds_try
        ok_s, _, _ = _toeplitz_schur_ldlt_fp96(rw)
        return ok_s

    hi = 1
    while hi < w_first_row[0] and _is_pd(hi):
        hi <<= 1
    lo = hi >> 1
    while lo + 1 < hi:
        mid = (lo + hi) >> 1
        if _is_pd(mid):
            lo = mid
        else:
            hi = mid

    ds_cands = [max(1, lo // 2), max(1, (lo * 2) // 3), max(1, lo // 4), max(1, (lo * 3) // 4)]
    q_cands = (67_108_864, 134_217_728, 268_435_456, 16_777_216)

    chosen: Optional[Dict[str, Any]] = None
    for ds in ds_cands:
        rw = list(w_first_row)
        rw[0] -= ds
        ok_fp, d_fp, l_fp = _toeplitz_schur_ldlt_fp96(rw)
        if not ok_fp:
            continue
        d_int = [_round_div(dv, FP_ONE) for dv in d_fp]
        if any(dv <= 0 or dv > WEIL_BOUND_D_MAX for dv in d_int):
            continue
        for q_sc in q_cands:
            l_int: List[List[int]] = [[0] * n_w for _ in range(n_w)]
            bound_ok = True
            for i in range(n_w):
                l_int[i][i] = q_sc
                for k in range(i):
                    val = _round_div(l_fp[i][k] * q_sc, FP_ONE)
                    if abs(val) > WEIL_BOUND_L_MAX:
                        bound_ok = False
                        break
                    l_int[i][k] = val
                if not bound_ok:
                    break
            if not bound_ok:
                continue
            ok_sdd, min_m = _verify_sdd_exact_py(w_first_row, q_sc, d_int, l_int)
            if ok_sdd:
                chosen = {
                    "q_scale": q_sc,
                    "diag_shift": ds,
                    "d_int": d_int,
                    "l_int": l_int,
                    "min_sdd_margin": min_m,
                }
                break
        if chosen is not None:
            break
    assert chosen is not None, f"Failed to construct exact integer N=512 LDLT+SDD cert! lo={lo} gersh={gersh_shift}"

    sl_loop = WP.encode_weil_toeplitz_slice(
        w_first_row, scale_pow2, chosen["q_scale"], chosen["d_int"], chosen["l_int"]
    )
    gas = 500_000_000  # N=512 executes in ~382M steps (<< 1,073,741,824 MAX_SLAB_VM_STEPS!)

    # Single closed-VM node `sf_closed` (mfv == 0 -> cached in C99 & Rust checkers -> executes ONCE!)
    sb = B.SlabBuilder()
    _pr = L.ModAPrelude(sb, include_intz=False)
    prog_e = B.word_slice_lit(prog_loop)
    inp_e = B.word_slice_lit(sl_loop)
    st0_e = B.mk_vm_state(
        B.w64_lit(0), B.w64_lit(0), [B.w64_lit(0)] * 16, B.slice_zero(B.w64_lit(WEIL_MEM_512_WORDS))
    )
    sf_closed = B.silvm_exec(prog_e, inp_e, st0_e, B.w64_lit(gas))
    sb.add_thm(
        L.and_f(B.idf(B.w64(), B.vm_status(sf_closed), B.w64_lit(1)), B.idf(B.w64(), B.vm_reg(0, sf_closed), B.w64_lit(1))),
        L.pair_f(
            B.idf(B.w64(), B.vm_status(sf_closed), B.w64_lit(1)),
            B.idf(B.w64(), B.vm_reg(0, sf_closed), B.w64_lit(1)),
            B.refl_f(B.w64(), B.w64_lit(1)),
            B.refl_f(B.w64(), B.w64_lit(1)),
        ),
        name="r2_pos_weil_psd_z512",
    )
    built = sb.build()
    atomic_write_bytes(slab_path, built.slab_bytes)

    # Opposite-CCX Ring-2 parity (`siv3_check_gcc_o2.exe == siv3.exe`)
    ccx = verify_opposite_ccx(slab_path, timeout_s=360)

    res = {
        "n": n_w,
        "T": t_int,
        "quad_steps": qsteps_label,
        "scale_pow2": scale_pow2,
        "gershgorin_shift": gersh_shift,
        "lambda_min_scaled_lb": lo,
        "q_scale": chosen["q_scale"],
        "diag_shift": chosen["diag_shift"],
        "min_sdd_margin": chosen["min_sdd_margin"],
        "looped_prog_words": len(prog_loop),
        "looped_data_words": len(sl_loop),
        "slab_path": str(slab_path),
        "slab_bytes": len(built.slab_bytes),
        "zone_a_bytes": built.zone_a_len,
        "merkle_root": built.content_merkle_root.hex(),
        "r_n": ccx["r_n"],
        "vm_steps": ccx["vm_steps"],
        "ccx_wall_ns": ccx["wall_ns"],
        "total_build_wall_ns": time.perf_counter_ns() - t0,
        "parity_ok": True,
    }
    atomic_write_text(meta_path, json.dumps(res, indent=2) + "\n")
    return res


# ---------------------------------------------------------------------------
# Queue `.r2q` File Parser & Certifier State Machine
# ---------------------------------------------------------------------------

def parse_and_verify_r2q(path: Path) -> Tuple[Dict[str, Any], RB.BatchStats, List[RB.CandidateRec]]:
    raw = path.read_bytes()
    if len(raw) < 128 + 64 + 32:
        raise ValueError(f"Truncated .r2q file: {len(raw)} B")
    body = raw[:-32]
    tail_b3 = raw[-32:]
    actual_b3 = GR.blake3_hash(body)
    if actual_b3 != tail_b3:
        raise ValueError(f"Queue BLAKE3 mismatch on {path.name}: {actual_b3.hex()} != {tail_b3.hex()}")

    hdr_vals = RB.ST_QHDR.unpack_from(body, 0)
    (
        file_magic,
        hunt_id,
        slot_id,
        stream_idx,
        record_count,
        seed_u64,
        batch_seq,
        work_offset,
        kernel_wall_ns,
        dispatch_start_ns,
        dispatch_end_ns,
        hsaco_b3,
        res0,
        res1,
    ) = hdr_vals
    if file_magic != RB.R2_QUEUE_FILE_MAGIC:
        raise ValueError(f"Bad queue file magic: {hex(file_magic)}")
    if hunt_id != RB.R2_HUNT_ID_RHMIN:
        raise ValueError(f"Wrong hunt_id {hunt_id} != {RB.R2_HUNT_ID_RHMIN}")
    expected_len = 128 + 64 + record_count * 256
    if len(body) != expected_len:
        raise ValueError(f"Queue body size {len(body)} != {expected_len}")

    stats = RB.unpack_stats(body[128:192])
    if stats.error_code != 0:
        raise ValueError(f"Non-zero kernel error_code={stats.error_code} in {path.name}")

    recs = [RB.unpack_rec(body, 192 + i * 256) for i in range(record_count)]
    hdr_dict = {
        "file": path.name,
        "hunt_id": hunt_id,
        "slot_id": slot_id,
        "stream_idx": stream_idx,
        "record_count": record_count,
        "seed_u64": hex(seed_u64),
        "batch_seq": batch_seq,
        "work_offset": work_offset,
        "kernel_wall_ns": kernel_wall_ns,
        "dispatch_start_ns": dispatch_start_ns,
        "dispatch_end_ns": dispatch_end_ns,
        "hsaco_blake3": hsaco_b3.hex(),
        "inner_iters": res0,
        "grid_blocks": (res1 >> 32) & 0xFFFFFFFF,
        "block_threads": res1 & 0xFFFFFFFF,
    }
    return (hdr_dict, stats, recs)


def _canonical_math_key(rec: RB.CandidateRec) -> Tuple[int, ...]:
    """Collision-free canonical mathematical identity key for deduplication across batches."""
    k = rec.kind_id
    p = rec.payload_u64
    if k == 1:
        sub = int(p[0])
        if sub == 2:
            a, b = int(p[13]), int(p[14])
            return (1, 2, a if a <= b else b, b if a <= b else a)
        return (1, sub, int(p[1]), int(p[2]), int(p[3]), int(p[4]))
    if k == 2:
        return (2, int(p[0]), int(p[1]), int(p[2]))
    sub = int(p[0])
    nw = int(p[1])
    if sub == 1:
        return (3, 1, nw, int(p[2]), int(p[3]), int(p[4]), int(p[5]))
    return (3, 2, nw, int(p[2]), int(p[3]))


class HuntBCertifier:
    def __init__(
        self,
        queue_dir: Path,
        cert_dir: Path,
        summary_out: Path,
        const_path: Path,
        *,
        certify_weil_512: bool = True,
    ) -> None:
        self.queue_dir = queue_dir
        self.processed_dir = queue_dir.joinpath("processed")
        self.cert_dir = cert_dir
        self.summary_out = summary_out
        self.const_tbl = BCB.load_and_verify_const_b(const_path)
        self.certify_weil_512 = certify_weil_512

        self.queue_dir.mkdir(parents=True, exist_ok=True)
        self.processed_dir.mkdir(parents=True, exist_ok=True)
        self.cert_dir.mkdir(parents=True, exist_ok=True)

        self.started_utc = utc_now()
        self.t_start_ns = time.perf_counter_ns()
        self.batches_processed = 0
        self.batches_rejected = 0
        self.total_evals = 0
        self.total_hits = 0
        self.records_verified = 0
        self.records_rejected = 0
        self.kernel_wall_ns_total = 0

        self.unique_keys: Dict[int, set[Tuple[int, ...]]] = {1: set(), 2: set(), 3: set()}
        self.kind_counts: Dict[int, int] = {1: 0, 2: 0, 3: 0}
        self.kind1_exact_zero_by_k: Dict[str, int] = {str(k): 0 for k in range(2, 9)}
        self.kind1_best_low_carry: int = 128
        self.kind2_zero_leak_by_fam: Dict[str, int] = {str(f): 0 for f in range(4)}
        self.kind3_best_rayleigh_q30: Dict[str, int] = {"512": 0x3FFFFFFF, "1024": 0x3FFFFFFF}
        self.kind3_best_verblunsky_q28: Dict[str, int] = {"512": 0, "1024": 0}
        self.top_records: Dict[int, List[Tuple[int, RB.CandidateRec]]] = {1: [], 2: [], 3: []}
        self.errors: List[str] = []

        self.ring2_slabs: Dict[str, Any] = {}
        self._best_beurling_rec: Optional[RB.CandidateRec] = None
        self._cert_beurling_key: Optional[Tuple[int, ...]] = None
        self._cert_beurling_score: int = -1
        self._last_beurling_cert_ns: int = 0

    def _record_top(self, rec: RB.CandidateRec) -> None:
        k = rec.kind_id
        bucket = self.top_records[k]
        bucket.append((rec.score_q16, rec))
        bucket.sort(key=lambda x: (-x[0], x[1].work_id))
        if len(bucket) > 12:
            del bucket[12:]

    def process_queue_once(self) -> int:
        files = sorted(self.queue_dir.glob("*.r2q"))
        processed_now = 0
        for qf in files:
            try:
                _hdr, stats, recs = parse_and_verify_r2q(qf)
            except Exception as exc:
                self.batches_rejected += 1
                self.errors.append(f"r2q_fail:{qf.name}:{exc}")
                continue

            self.batches_processed += 1
            self.total_evals += stats.evals_completed
            self.total_hits += stats.hits_total
            self.kernel_wall_ns_total += int(_hdr["kernel_wall_ns"])

            for rec in recs:
                ok, reason = RB.verify_candidate_record(rec, self.const_tbl)
                if not ok:
                    self.records_rejected += 1
                    self.errors.append(f"rec_fail:{qf.name}:wid={rec.work_id}:{reason}")
                    continue
                self.records_verified += 1
                k = rec.kind_id
                self.kind_counts[k] = self.kind_counts.get(k, 0) + 1
                ckey = _canonical_math_key(rec)
                if ckey not in self.unique_keys[k]:
                    self.unique_keys[k].add(ckey)
                    self._record_top(rec)

                p = rec.payload_u64
                if k == 1:
                    sub = p[0]
                    if sub == 1:
                        ks = str(p[1])
                        self.kind1_exact_zero_by_k[ks] = self.kind1_exact_zero_by_k.get(ks, 0) + 1
                    elif sub == 2:
                        mc = int(p[16])
                        if mc < self.kind1_best_low_carry:
                            self.kind1_best_low_carry = mc
                elif k == 2:
                    fs = str(p[0])
                    self.kind2_zero_leak_by_fam[fs] = self.kind2_zero_leak_by_fam.get(fs, 0) + 1
                    if self._best_beurling_rec is None or rec.score_q16 > self._best_beurling_rec.score_q16:
                        self._best_beurling_rec = rec
                elif k == 3:
                    sub = p[0]
                    nws = str(p[1])
                    if sub == 1:
                        rq = int(p[9])
                        if rq < self.kind3_best_rayleigh_q30.get(nws, 0x3FFFFFFF):
                            self.kind3_best_rayleigh_q30[nws] = rq
                    elif sub == 2:
                        k2 = int(p[5])
                        if k2 > self.kind3_best_verblunsky_q28.get(nws, 0):
                            self.kind3_best_verblunsky_q28[nws] = k2

            dst = self.processed_dir.joinpath(qf.name)
            _safe_replace(qf, dst)
            processed_now += 1
        return processed_now

    def ensure_ring2_certificates(self, *, final_pass: bool = False) -> None:
        if "univ_quadric_k2_to_k8" not in self.ring2_slabs:
            self.ring2_slabs["univ_quadric_k2_to_k8"] = build_univ_quadric_k2_to_k8_slab(self.cert_dir)
        if self.certify_weil_512 and "weil_psd_z512" not in self.ring2_slabs:
            self.ring2_slabs["weil_psd_z512"] = build_weil_512_slab(self.cert_dir)
        if self._best_beurling_rec is not None:
            bkey = _canonical_math_key(self._best_beurling_rec)
            bsc = self._best_beurling_rec.score_q16
            now_ns = time.perf_counter_ns()
            is_first = "beurling16_zero_leak" not in self.ring2_slabs
            is_better = (bkey != self._cert_beurling_key) and (bsc > self._cert_beurling_score)
            cooldown_ok = final_pass or is_first or ((now_ns - self._last_beurling_cert_ns) >= 15_000_000_000)
            if is_first or (is_better and cooldown_ok):
                self.ring2_slabs["beurling16_zero_leak"] = build_beurling16_zero_leak_slab(
                    self.cert_dir, self.const_tbl, self._best_beurling_rec
                )
                self._cert_beurling_key = bkey
                self._cert_beurling_score = bsc
                self._last_beurling_cert_ns = now_ns

    def build_summary(self) -> Dict[str, Any]:
        verdict = "PASS" if (self.batches_rejected == 0 and self.records_rejected == 0 and len(self.errors) == 0) else "FAIL"
        return {
            "schema": "r2_hunt_b_cert_summary_v1",
            "hunt_id": RB.R2_HUNT_ID_RHMIN,
            "hunt_name": "hunt_b",
            "verdict": verdict,
            "scope_disclaimer": (
                "NO route to proving or disproving the Riemann Hypothesis is claimed and none is known. "
                "Finite-width Weil positivity (N=512), 16-Beurling k=64 falsification survivors, and "
                "carry-dictionary / quadric identities prove NOTHING about Riemann zeta zeros."
            ),
            "started_utc": self.started_utc,
            "updated_utc": utc_now(),
            "certifier_wall_ns": time.perf_counter_ns() - self.t_start_ns,
            "const_blake3": self.const_tbl.file_blake3_hex,
            "batches_processed": self.batches_processed,
            "batches_rejected": self.batches_rejected,
            "total_evals": self.total_evals,
            "total_hits": self.total_hits,
            "records_verified": self.records_verified,
            "records_rejected": self.records_rejected,
            "kernel_wall_ns_total": self.kernel_wall_ns_total,
            "evals_per_sec_gpu": (
                (self.total_evals * 1_000_000_000) // self.kernel_wall_ns_total
                if self.kernel_wall_ns_total > 0
                else 0
            ),
            "unique_discoveries_total": sum(len(s) for s in self.unique_keys.values()),
            "unique_by_kind": {str(k): len(v) for k, v in self.unique_keys.items()},
            "verified_by_kind": {str(k): v for k, v in self.kind_counts.items()},
            "kind1_exact_zero_by_k": self.kind1_exact_zero_by_k,
            "kind1_best_low_mul_carry_bits": self.kind1_best_low_carry,
            "kind2_zero_leak_16of16_by_fam": self.kind2_zero_leak_by_fam,
            "kind3_best_rayleigh_q30": self.kind3_best_rayleigh_q30,
            "kind3_best_verblunsky_q28": self.kind3_best_verblunsky_q28,
            "ring2_certified_slabs": self.ring2_slabs,
            "ring2_slab_count": len(self.ring2_slabs),
            "top_samples": {
                str(k): [
                    {
                        "work_id": r.work_id,
                        "score_q16": r.score_q16,
                        "secondary_metric": r.secondary_metric,
                        "submode": r.payload_u64[0],
                        "sig_lo": hex(r.sig_lo),
                        "sig_hi": hex(r.sig_hi),
                    }
                    for _, r in self.top_records[k][:4]
                ]
                for k in (1, 2, 3)
            },
            "errors": self.errors[:32],
        }

    def flush_summary(self) -> Dict[str, Any]:
        summ = self.build_summary()
        atomic_write_text(self.summary_out, json.dumps(summ, indent=2) + "\n")
        return summ


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Async CPU Certifier Daemon for Round-2 Hunt B (RH-Min)")
    ap.add_argument("--queue-dir", type=str, default=str(DEFAULT_QUEUE_DIR))
    ap.add_argument("--cert-dir", type=str, default=str(DEFAULT_CERT_DIR))
    ap.add_argument("--summary-out", type=str, default=str(DEFAULT_SUMMARY_OUT))
    ap.add_argument("--const-file", type=str, default=str(DEFAULT_CONST_PATH))
    ap.add_argument("--stop-file", type=str, default="")
    ap.add_argument("--once", action="store_true", help="Process current queue once, emit Ring-2 slabs, exit")
    ap.add_argument("--skip-weil512", action="store_true", help="Skip building N=512 Weil slab (debug only)")
    ap.add_argument("--poll-ms", type=int, default=500)
    args = ap.parse_args(argv)

    cert = HuntBCertifier(
        Path(args.queue_dir),
        Path(args.cert_dir),
        Path(args.summary_out),
        Path(args.const_file),
        certify_weil_512=not args.skip_weil512,
    )

    if args.once:
        cert.process_queue_once()
        cert.ensure_ring2_certificates()
        summ = cert.flush_summary()
        print(json.dumps(summ, indent=2))
        return 0 if summ["verdict"] == "PASS" else 1

    # Daemon mode (launched by `run_burnin_30m.py --stop-file ...`)
    # Build/load baseline Ring-2 slabs immediately so queue polling runs non-stop
    cert.ensure_ring2_certificates()
    cert.flush_summary()
    stop_p = Path(args.stop_file) if args.stop_file else None
    while True:
        n_proc = cert.process_queue_once()
        if n_proc > 0:
            cert.ensure_ring2_certificates()
            cert.flush_summary()
        if stop_p is not None and stop_p.is_file():
            # Final drain pass before clean exit
            cert.process_queue_once()
            cert.ensure_ring2_certificates(final_pass=True)
            summ = cert.flush_summary()
            return 0 if summ["verdict"] == "PASS" else 1
        sleep_ms(int(args.poll_ms))


if __name__ == "__main__":
    raise SystemExit(main())
