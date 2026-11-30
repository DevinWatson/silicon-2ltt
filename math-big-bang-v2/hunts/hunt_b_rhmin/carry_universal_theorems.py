r"""Frontier Hunt B — Objective B2 Promotion Engine: 100% Closed Universal Ring-2 Carry-Dictionary,
F_2[x] vs Z Frobenius, `qN = M^k + R` Path-Quadric, and `IM-CO-CEGIS` Coinductive Stream Theorems.

All emitted `.slab` artifacts satisfy:
  - `axiom_mask = 0x0000`, `caps = 0`, `0` dead `WORD_SLICE_LIT`s
  - `0` undischarged `OP_PI(dom=OP_PI)` step hypotheses
  - Opposite-L3-CCX parity (`siv3_check_gcc_o2.exe == siv3.exe`) with fresh 128-bit CSPRNG `--nonce`

100% Zero-Float Cert-Plane Compliant.
Scope Disclaimer: These universal algebraic and coinductive theorems certify exact structural
identities of carry-free F_2[x], carried Z, and `qN = M^k + R` path-quadrics; they do NOT constitute
a proof of the Riemann Hypothesis.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from bench import mod_a_lib as L  # noqa: E402
from hunts.hunt_b_rhmin import weil_highwidth as WH  # noqa: E402
from units import builder_v3 as B  # noqa: E402
from units import silvm_asm as S  # noqa: E402
from units.cegis import im_co_cegis as IM  # noqa: E402
from units.cegis import iw_cegis_eg as IW  # noqa: E402

Expr = B.Expr
ImportHandle = B.ImportHandle
HUNT_B_OUT_DIR: Path = Path(r"E:\math-big-bang-v2\hunts\hunt_b")


# ---------------------------------------------------------------------------
# Slab 1: Universal `Word64` Carry-Free F_2[x] Theorems (ALL 2^192 Triples!)
#   1. `w64_xor_self_zero`     : forall x, x ^ x = 0
#   2. `w64_xor_zero_r`        : forall x, x ^ 0 = x
#   3. `w64_xor_comm`          : forall x y, x ^ y = y ^ x
#   4. `w64_xor_assoc`         : forall x y z, (x ^ y) ^ z = x ^ (y ^ z)
#   5. `w64_shl_xor`           : forall x y s, shl(x ^ y, s) = shl(x, s) ^ shl(y, s)
#   6. `w64_clmul_lo_zero_r`   : forall a, clmul_lo(a, 0) = 0
#   7. `w64_clmul_lo_xor_right`: forall a b c, clmul_lo(a, b ^ c) = clmul_lo(a, b) ^ clmul_lo(a, c)
# ---------------------------------------------------------------------------

def _bool_xor_id(a: Expr, b: Expr) -> Expr:
    return L.bool_if(B.bool_t(), b, L.bool_not(b), a)


def build_w64_carry_free_theorems_slab(out_dir: Path) -> Dict[str, Any]:
    """Emit & opposite-CCX certify 7 closed universal `Word64` F_2[x] carry-free theorems."""
    out_dir.mkdir(parents=True, exist_ok=True)
    sb = B.SlabBuilder()
    pr = L.ModAPrelude(sb, include_intz=False)
    W = B.w64()
    BB = B.bool_t()
    z0 = B.w64_lit(0)
    z1 = B.w64_lit(1)

    def _w64_ext(a: Expr, b: Expr, bit_pf: Any) -> Expr:
        return B.ax_w64_ext(
            a,
            b,
            B.lam(
                "k",
                W,
                lambda k: B.lam(
                    "hk",
                    B.idf(BB, B.w64_lt(k, B.w64_lit(64)), B.true_v()),
                    lambda hk: bit_pf(k, hk),
                ),
            ),
        )

    # Helper Bool lemmas (proved by direct Bool.rec — tiny DAG!)
    b_xor_self = sb.add_import_def(
        B.pi("x", BB, lambda x: B.idf(BB, _bool_xor_id(x, x), B.false_v())),
        B.lam(
            "x",
            BB,
            lambda x: B.bool_rec(
                B.lam("u", BB, lambda u: B.idf(BB, _bool_xor_id(u, u), B.false_v())),
                B.refl_f(BB, B.false_v()),
                B.refl_f(BB, B.false_v()),
                x,
            ),
        ),
    )

    b_xor_false_r = sb.add_import_def(
        B.pi("x", BB, lambda x: B.idf(BB, _bool_xor_id(x, B.false_v()), x)),
        B.lam(
            "x",
            BB,
            lambda x: B.bool_rec(
                B.lam("u", BB, lambda u: B.idf(BB, _bool_xor_id(u, B.false_v()), u)),
                B.refl_f(BB, B.false_v()),
                B.refl_f(BB, B.true_v()),
                x,
            ),
        ),
    )

    b_xor_comm = sb.add_import_def(
        B.pis([("x", BB), ("y", BB)], lambda x, y: B.idf(BB, _bool_xor_id(x, y), _bool_xor_id(y, x))),
        B.lams(
            [("x", BB), ("y", BB)],
            lambda x, y: B.bool_rec(
                B.lam("u", BB, lambda u: B.idf(BB, _bool_xor_id(u, y), _bool_xor_id(y, u))),
                B.bool_rec(
                    B.lam("v", BB, lambda v: B.idf(BB, v, _bool_xor_id(v, B.false_v()))),
                    B.refl_f(BB, B.false_v()),
                    B.refl_f(BB, B.true_v()),
                    y,
                ),
                B.bool_rec(
                    B.lam("v", BB, lambda v: B.idf(BB, L.bool_not(v), _bool_xor_id(v, B.true_v()))),
                    B.refl_f(BB, B.true_v()),
                    B.refl_f(BB, B.false_v()),
                    y,
                ),
                x,
            ),
        ),
    )

    b_xor_assoc = sb.add_import_def(
        B.pis(
            [("x", BB), ("y", BB), ("z", BB)],
            lambda x, y, z: B.idf(BB, _bool_xor_id(_bool_xor_id(x, y), z), _bool_xor_id(x, _bool_xor_id(y, z))),
        ),
        B.lams(
            [("x", BB), ("y", BB), ("z", BB)],
            lambda x, y, z: B.bool_rec(
                B.lam(
                    "u",
                    BB,
                    lambda u: B.idf(BB, _bool_xor_id(_bool_xor_id(u, y), z), _bool_xor_id(u, _bool_xor_id(y, z))),
                ),
                B.refl_f(BB, _bool_xor_id(y, z)),
                B.bool_rec(
                    B.lam(
                        "v",
                        BB,
                        lambda v: B.idf(
                            BB, _bool_xor_id(L.bool_not(v), z), L.bool_not(_bool_xor_id(v, z))
                        ),
                    ),
                    B.refl_f(BB, L.bool_not(z)),
                    B.bool_rec(
                        B.lam("w", BB, lambda w: B.idf(BB, w, L.bool_not(L.bool_not(w)))),
                        B.refl_f(BB, B.false_v()),
                        B.refl_f(BB, B.true_v()),
                        z,
                    ),
                    y,
                ),
                x,
            ),
        ),
    )

    b_xor_cong = sb.add_import_def(
        B.pis(
            [("a1", BB), ("a2", BB), ("b1", BB), ("b2", BB)],
            lambda a1, a2, b1, b2: B.arrow(
                B.idf(BB, a1, a2),
                B.arrow(B.idf(BB, b1, b2), B.idf(BB, _bool_xor_id(a1, b1), _bool_xor_id(a2, b2))),
            ),
        ),
        B.lams(
            [("a1", BB), ("a2", BB), ("b1", BB), ("b2", BB)],
            lambda a1, a2, b1, b2: B.lam(
                "ha",
                B.idf(BB, a1, a2),
                lambda ha: B.lam(
                    "hb",
                    B.idf(BB, b1, b2),
                    lambda hb: pr.trans(
                        BB,
                        _bool_xor_id(a1, b1),
                        _bool_xor_id(a2, b1),
                        _bool_xor_id(a2, b2),
                        pr.cong(BB, BB, B.lam("u", BB, lambda u: _bool_xor_id(u, b1)), a1, a2, ha),
                        pr.cong(BB, BB, B.lam("v", BB, lambda v: _bool_xor_id(a2, v)), b1, b2, hb),
                    ),
                ),
            ),
        ),
    )

    # 1. `w64_xor_self_zero : forall x : Word64, x ^ x = 0`
    t_xor_self = B.pi("x", W, lambda x: B.idf(W, B.w64_xor(x, x), z0))
    d_xor_self = sb.add_import_def(
        t_xor_self,
        B.lam(
            "x",
            W,
            lambda x: _w64_ext(
                B.w64_xor(x, x),
                z0,
                lambda k, _hk: pr.trans(
                    BB,
                    B.w64_bit(B.w64_xor(x, x), k),
                    B.false_v(),
                    B.w64_bit(z0, k),
                    pr.trans(
                        BB,
                        B.w64_bit(B.w64_xor(x, x), k),
                        _bool_xor_id(B.w64_bit(x, k), B.w64_bit(x, k)),
                        B.false_v(),
                        B.ax_w64_xor_bit(x, x, k),
                        B.app(B.const(b_xor_self), B.w64_bit(x, k)),
                    ),
                    pr.sym(BB, B.w64_bit(z0, k), B.false_v(), B.app(B.const(pr.w64_bit_zero_false), k)),
                ),
            ),
        ),
    )
    sb.add_thm(t_xor_self, B.const(d_xor_self), name="w64_xor_self_zero")

    # 2. `w64_xor_zero_r : forall x : Word64, x ^ 0 = x`
    t_xor_z0r = B.pi("x", W, lambda x: B.idf(W, B.w64_xor(x, z0), x))
    d_xor_z0r = sb.add_import_def(
        t_xor_z0r,
        B.lam(
            "x",
            W,
            lambda x: _w64_ext(
                B.w64_xor(x, z0),
                x,
                lambda k, _hk: pr.trans(
                    BB,
                    B.w64_bit(B.w64_xor(x, z0), k),
                    _bool_xor_id(B.w64_bit(x, k), B.false_v()),
                    B.w64_bit(x, k),
                    pr.trans(
                        BB,
                        B.w64_bit(B.w64_xor(x, z0), k),
                        _bool_xor_id(B.w64_bit(x, k), B.w64_bit(z0, k)),
                        _bool_xor_id(B.w64_bit(x, k), B.false_v()),
                        B.ax_w64_xor_bit(x, z0, k),
                        pr.cong(
                            BB,
                            BB,
                            B.lam("v", BB, lambda v: _bool_xor_id(B.w64_bit(x, k), v)),
                            B.w64_bit(z0, k),
                            B.false_v(),
                            B.app(B.const(pr.w64_bit_zero_false), k),
                        ),
                    ),
                    B.app(B.const(b_xor_false_r), B.w64_bit(x, k)),
                ),
            ),
        ),
    )
    sb.add_thm(t_xor_z0r, B.const(d_xor_z0r), name="w64_xor_zero_r")

    # 3. `w64_xor_comm : forall x y : Word64, x ^ y = y ^ x`
    t_xor_comm = B.pis([("x", W), ("y", W)], lambda x, y: B.idf(W, B.w64_xor(x, y), B.w64_xor(y, x)))
    d_xor_comm = sb.add_import_def(
        t_xor_comm,
        B.lams(
            [("x", W), ("y", W)],
            lambda x, y: _w64_ext(
                B.w64_xor(x, y),
                B.w64_xor(y, x),
                lambda k, _hk: pr.trans(
                    BB,
                    B.w64_bit(B.w64_xor(x, y), k),
                    _bool_xor_id(B.w64_bit(y, k), B.w64_bit(x, k)),
                    B.w64_bit(B.w64_xor(y, x), k),
                    pr.trans(
                        BB,
                        B.w64_bit(B.w64_xor(x, y), k),
                        _bool_xor_id(B.w64_bit(x, k), B.w64_bit(y, k)),
                        _bool_xor_id(B.w64_bit(y, k), B.w64_bit(x, k)),
                        B.ax_w64_xor_bit(x, y, k),
                        B.app(B.const(b_xor_comm), B.w64_bit(x, k), B.w64_bit(y, k)),
                    ),
                    pr.sym(
                        BB,
                        B.w64_bit(B.w64_xor(y, x), k),
                        _bool_xor_id(B.w64_bit(y, k), B.w64_bit(x, k)),
                        B.ax_w64_xor_bit(y, x, k),
                    ),
                ),
            ),
        ),
    )
    sb.add_thm(t_xor_comm, B.const(d_xor_comm), name="w64_xor_comm")

    # 4. `w64_xor_assoc : forall x y z : Word64, (x ^ y) ^ z = x ^ (y ^ z)`
    t_xor_assoc = B.pis(
        [("x", W), ("y", W), ("z", W)],
        lambda x, y, z: B.idf(W, B.w64_xor(B.w64_xor(x, y), z), B.w64_xor(x, B.w64_xor(y, z))),
    )
    d_xor_assoc = sb.add_import_def(
        t_xor_assoc,
        B.lams(
            [("x", W), ("y", W), ("z", W)],
            lambda x, y, z: _w64_ext(
                B.w64_xor(B.w64_xor(x, y), z),
                B.w64_xor(x, B.w64_xor(y, z)),
                lambda k, _hk: pr.trans(
                    BB,
                    B.w64_bit(B.w64_xor(B.w64_xor(x, y), z), k),
                    _bool_xor_id(B.w64_bit(x, k), _bool_xor_id(B.w64_bit(y, k), B.w64_bit(z, k))),
                    B.w64_bit(B.w64_xor(x, B.w64_xor(y, z)), k),
                    pr.trans(
                        BB,
                        B.w64_bit(B.w64_xor(B.w64_xor(x, y), z), k),
                        _bool_xor_id(_bool_xor_id(B.w64_bit(x, k), B.w64_bit(y, k)), B.w64_bit(z, k)),
                        _bool_xor_id(B.w64_bit(x, k), _bool_xor_id(B.w64_bit(y, k), B.w64_bit(z, k))),
                        pr.trans(
                            BB,
                            B.w64_bit(B.w64_xor(B.w64_xor(x, y), z), k),
                            _bool_xor_id(B.w64_bit(B.w64_xor(x, y), k), B.w64_bit(z, k)),
                            _bool_xor_id(_bool_xor_id(B.w64_bit(x, k), B.w64_bit(y, k)), B.w64_bit(z, k)),
                            B.ax_w64_xor_bit(B.w64_xor(x, y), z, k),
                            pr.cong(
                                BB,
                                BB,
                                B.lam("u", BB, lambda u: _bool_xor_id(u, B.w64_bit(z, k))),
                                B.w64_bit(B.w64_xor(x, y), k),
                                _bool_xor_id(B.w64_bit(x, k), B.w64_bit(y, k)),
                                B.ax_w64_xor_bit(x, y, k),
                            ),
                        ),
                        B.app(B.const(b_xor_assoc), B.w64_bit(x, k), B.w64_bit(y, k), B.w64_bit(z, k)),
                    ),
                    pr.sym(
                        BB,
                        B.w64_bit(B.w64_xor(x, B.w64_xor(y, z)), k),
                        _bool_xor_id(B.w64_bit(x, k), _bool_xor_id(B.w64_bit(y, k), B.w64_bit(z, k))),
                        pr.trans(
                            BB,
                            B.w64_bit(B.w64_xor(x, B.w64_xor(y, z)), k),
                            _bool_xor_id(B.w64_bit(x, k), B.w64_bit(B.w64_xor(y, z), k)),
                            _bool_xor_id(B.w64_bit(x, k), _bool_xor_id(B.w64_bit(y, k), B.w64_bit(z, k))),
                            B.ax_w64_xor_bit(x, B.w64_xor(y, z), k),
                            pr.cong(
                                BB,
                                BB,
                                B.lam("v", BB, lambda v: _bool_xor_id(B.w64_bit(x, k), v)),
                                B.w64_bit(B.w64_xor(y, z), k),
                                _bool_xor_id(B.w64_bit(y, k), B.w64_bit(z, k)),
                                B.ax_w64_xor_bit(y, z, k),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )
    sb.add_thm(t_xor_assoc, B.const(d_xor_assoc), name="w64_xor_assoc")

    # Helper: `w64_xor_interchange : forall a b c d, (a ^ b) ^ (c ^ d) = (a ^ c) ^ (b ^ d)`
    b_inter = sb.add_import_def(
        B.pis(
            [("a", BB), ("b", BB), ("c", BB), ("d", BB)],
            lambda a, b, c, d: B.idf(
                BB, _bool_xor_id(_bool_xor_id(a, b), _bool_xor_id(c, d)), _bool_xor_id(_bool_xor_id(a, c), _bool_xor_id(b, d))
            ),
        ),
        B.lams(
            [("a", BB), ("b", BB), ("c", BB), ("d", BB)],
            lambda a, b, c, d: B.bool_rec(
                B.lam(
                    "u",
                    BB,
                    lambda u: B.idf(
                        BB,
                        _bool_xor_id(_bool_xor_id(u, b), _bool_xor_id(c, d)),
                        _bool_xor_id(_bool_xor_id(u, c), _bool_xor_id(b, d)),
                    ),
                ),
                pr.trans(
                    BB,
                    _bool_xor_id(b, _bool_xor_id(c, d)),
                    _bool_xor_id(_bool_xor_id(b, c), d),
                    _bool_xor_id(c, _bool_xor_id(b, d)),
                    pr.sym(BB, _bool_xor_id(_bool_xor_id(b, c), d), _bool_xor_id(b, _bool_xor_id(c, d)), B.app(B.const(b_xor_assoc), b, c, d)),
                    pr.trans(
                        BB,
                        _bool_xor_id(_bool_xor_id(b, c), d),
                        _bool_xor_id(_bool_xor_id(c, b), d),
                        _bool_xor_id(c, _bool_xor_id(b, d)),
                        pr.cong(BB, BB, B.lam("t", BB, lambda t: _bool_xor_id(t, d)), _bool_xor_id(b, c), _bool_xor_id(c, b), B.app(B.const(b_xor_comm), b, c)),
                        B.app(B.const(b_xor_assoc), c, b, d),
                    ),
                ),
                pr.trans(
                    BB,
                    _bool_xor_id(L.bool_not(b), _bool_xor_id(c, d)),
                    L.bool_not(_bool_xor_id(b, _bool_xor_id(c, d))),
                    _bool_xor_id(L.bool_not(c), _bool_xor_id(b, d)),
                    B.app(B.const(b_xor_assoc), B.true_v(), b, _bool_xor_id(c, d)),
                    pr.trans(
                        BB,
                        L.bool_not(_bool_xor_id(b, _bool_xor_id(c, d))),
                        L.bool_not(_bool_xor_id(c, _bool_xor_id(b, d))),
                        _bool_xor_id(L.bool_not(c), _bool_xor_id(b, d)),
                        pr.cong(
                            BB,
                            BB,
                            B.lam("t", BB, lambda t: L.bool_not(t)),
                            _bool_xor_id(b, _bool_xor_id(c, d)),
                            _bool_xor_id(c, _bool_xor_id(b, d)),
                            pr.trans(
                                BB,
                                _bool_xor_id(b, _bool_xor_id(c, d)),
                                _bool_xor_id(_bool_xor_id(b, c), d),
                                _bool_xor_id(c, _bool_xor_id(b, d)),
                                pr.sym(BB, _bool_xor_id(_bool_xor_id(b, c), d), _bool_xor_id(b, _bool_xor_id(c, d)), B.app(B.const(b_xor_assoc), b, c, d)),
                                pr.trans(
                                    BB,
                                    _bool_xor_id(_bool_xor_id(b, c), d),
                                    _bool_xor_id(_bool_xor_id(c, b), d),
                                    _bool_xor_id(c, _bool_xor_id(b, d)),
                                    pr.cong(BB, BB, B.lam("t", BB, lambda t: _bool_xor_id(t, d)), _bool_xor_id(b, c), _bool_xor_id(c, b), B.app(B.const(b_xor_comm), b, c)),
                                    B.app(B.const(b_xor_assoc), c, b, d),
                                ),
                            ),
                        ),
                        pr.sym(BB, _bool_xor_id(L.bool_not(c), _bool_xor_id(b, d)), L.bool_not(_bool_xor_id(c, _bool_xor_id(b, d))), B.app(B.const(b_xor_assoc), B.true_v(), c, _bool_xor_id(b, d))),
                    ),
                ),
                a,
            ),
        ),
    )

    d_xor_inter = sb.add_import_def(
        B.pis(
            [("a", W), ("b", W), ("c", W), ("d", W)],
            lambda a, b, c, d: B.idf(W, B.w64_xor(B.w64_xor(a, b), B.w64_xor(c, d)), B.w64_xor(B.w64_xor(a, c), B.w64_xor(b, d))),
        ),
        B.lams(
            [("a", W), ("b", W), ("c", W), ("d", W)],
            lambda a, b, c, d: _w64_ext(
                B.w64_xor(B.w64_xor(a, b), B.w64_xor(c, d)),
                B.w64_xor(B.w64_xor(a, c), B.w64_xor(b, d)),
                lambda k, _hk: pr.trans(
                    BB,
                    B.w64_bit(B.w64_xor(B.w64_xor(a, b), B.w64_xor(c, d)), k),
                    _bool_xor_id(_bool_xor_id(B.w64_bit(a, k), B.w64_bit(c, k)), _bool_xor_id(B.w64_bit(b, k), B.w64_bit(d, k))),
                    B.w64_bit(B.w64_xor(B.w64_xor(a, c), B.w64_xor(b, d)), k),
                    pr.trans(
                        BB,
                        B.w64_bit(B.w64_xor(B.w64_xor(a, b), B.w64_xor(c, d)), k),
                        _bool_xor_id(_bool_xor_id(B.w64_bit(a, k), B.w64_bit(b, k)), _bool_xor_id(B.w64_bit(c, k), B.w64_bit(d, k))),
                        _bool_xor_id(_bool_xor_id(B.w64_bit(a, k), B.w64_bit(c, k)), _bool_xor_id(B.w64_bit(b, k), B.w64_bit(d, k))),
                        pr.trans(
                            BB,
                            B.w64_bit(B.w64_xor(B.w64_xor(a, b), B.w64_xor(c, d)), k),
                            _bool_xor_id(B.w64_bit(B.w64_xor(a, b), k), B.w64_bit(B.w64_xor(c, d), k)),
                            _bool_xor_id(_bool_xor_id(B.w64_bit(a, k), B.w64_bit(b, k)), _bool_xor_id(B.w64_bit(c, k), B.w64_bit(d, k))),
                            B.ax_w64_xor_bit(B.w64_xor(a, b), B.w64_xor(c, d), k),
                            B.app(B.const(b_xor_cong), B.w64_bit(B.w64_xor(a, b), k), _bool_xor_id(B.w64_bit(a, k), B.w64_bit(b, k)), B.w64_bit(B.w64_xor(c, d), k), _bool_xor_id(B.w64_bit(c, k), B.w64_bit(d, k)), B.ax_w64_xor_bit(a, b, k), B.ax_w64_xor_bit(c, d, k)),
                        ),
                        B.app(B.const(b_inter), B.w64_bit(a, k), B.w64_bit(b, k), B.w64_bit(c, k), B.w64_bit(d, k)),
                    ),
                    pr.sym(
                        BB,
                        B.w64_bit(B.w64_xor(B.w64_xor(a, c), B.w64_xor(b, d)), k),
                        _bool_xor_id(_bool_xor_id(B.w64_bit(a, k), B.w64_bit(c, k)), _bool_xor_id(B.w64_bit(b, k), B.w64_bit(d, k))),
                        pr.trans(
                            BB,
                            B.w64_bit(B.w64_xor(B.w64_xor(a, c), B.w64_xor(b, d)), k),
                            _bool_xor_id(B.w64_bit(B.w64_xor(a, c), k), B.w64_bit(B.w64_xor(b, d), k)),
                            _bool_xor_id(_bool_xor_id(B.w64_bit(a, k), B.w64_bit(c, k)), _bool_xor_id(B.w64_bit(b, k), B.w64_bit(d, k))),
                            B.ax_w64_xor_bit(B.w64_xor(a, c), B.w64_xor(b, d), k),
                            B.app(B.const(b_xor_cong), B.w64_bit(B.w64_xor(a, c), k), _bool_xor_id(B.w64_bit(a, k), B.w64_bit(c, k)), B.w64_bit(B.w64_xor(b, d), k), _bool_xor_id(B.w64_bit(b, k), B.w64_bit(d, k)), B.ax_w64_xor_bit(a, c, k), B.ax_w64_xor_bit(b, d, k)),
                        ),
                    ),
                ),
            ),
        ),
    )

    # 5. `w64_shl_xor : forall x y s : Word64, shl(x ^ y, s) = shl(x, s) ^ shl(y, s)`
    t_shl_xor = B.pis(
        [("x", W), ("y", W), ("s", W)],
        lambda x, y, s: B.idf(W, B.w64_shl(B.w64_xor(x, y), s), B.w64_xor(B.w64_shl(x, s), B.w64_shl(y, s))),
    )

    def _shl_bit_rhs(v: Expr, s: Expr, k: Expr) -> Expr:
        return L.bool_if(
            BB,
            B.false_v(),
            L.bool_if(BB, B.w64_bit(v, B.w64_sub_lo(k, s, z0)), B.false_v(), B.w64_lt(k, s)),
            B.w64_lt(k, B.w64_lit(64)),
        )

    def _shl_xor_bit_pf(x: Expr, y: Expr, s: Expr, k: Expr, hk: Expr) -> Expr:
        # Both sides simplify via `ax_w64_shl_bit` and `hk : lt k 64 = true`, then case on `lt k s`!
        # Let's prove on inner `lt k s`:
        km = B.w64_sub_lo(k, s, z0)
        b_lt_ks = B.w64_lt(k, s)
        lhs_inner = L.bool_if(BB, B.w64_bit(B.w64_xor(x, y), km), B.false_v(), b_lt_ks)
        rhs_inner = _bool_xor_id(
            L.bool_if(BB, B.w64_bit(x, km), B.false_v(), b_lt_ks),
            L.bool_if(BB, B.w64_bit(y, km), B.false_v(), b_lt_ks),
        )
        h_lhs = pr.trans(
            BB,
            B.w64_bit(B.w64_shl(B.w64_xor(x, y), s), k),
            _shl_bit_rhs(B.w64_xor(x, y), s, k),
            lhs_inner,
            B.ax_w64_shl_bit(B.w64_xor(x, y), s, k),
            pr.cong(
                BB,
                BB,
                B.lam("u", BB, lambda u: L.bool_if(BB, B.false_v(), lhs_inner, u)),
                B.w64_lt(k, B.w64_lit(64)),
                B.true_v(),
                hk,
            ),
        )
        h_mid = pr.bool_cases_eq(
            b_lt_ks,
            B.idf(BB, lhs_inner, rhs_inner),
            lambda hf: pr.trans(
                BB,
                lhs_inner,
                _bool_xor_id(B.w64_bit(x, km), B.w64_bit(y, km)),
                rhs_inner,
                pr.trans(
                    BB,
                    lhs_inner,
                    B.w64_bit(B.w64_xor(x, y), km),
                    _bool_xor_id(B.w64_bit(x, km), B.w64_bit(y, km)),
                    pr.cong(
                        BB,
                        BB,
                        B.lam("u", BB, lambda u: L.bool_if(BB, B.w64_bit(B.w64_xor(x, y), km), B.false_v(), u)),
                        b_lt_ks,
                        B.false_v(),
                        hf,
                    ),
                    B.ax_w64_xor_bit(x, y, km),
                ),
                pr.sym(
                    BB,
                    rhs_inner,
                    _bool_xor_id(B.w64_bit(x, km), B.w64_bit(y, km)),
                    pr.cong(
                        BB,
                        BB,
                        B.lam(
                            "u",
                            BB,
                            lambda u: _bool_xor_id(
                                L.bool_if(BB, B.w64_bit(x, km), B.false_v(), u),
                                L.bool_if(BB, B.w64_bit(y, km), B.false_v(), u),
                            ),
                        ),
                        b_lt_ks,
                        B.false_v(),
                        hf,
                    ),
                ),
            ),
            lambda ht: pr.trans(
                BB,
                lhs_inner,
                B.false_v(),
                rhs_inner,
                pr.cong(
                    BB,
                    BB,
                    B.lam("u", BB, lambda u: L.bool_if(BB, B.w64_bit(B.w64_xor(x, y), km), B.false_v(), u)),
                    b_lt_ks,
                    B.true_v(),
                    ht,
                ),
                pr.sym(
                    BB,
                    rhs_inner,
                    B.false_v(),
                    pr.cong(
                        BB,
                        BB,
                        B.lam(
                            "u",
                            BB,
                            lambda u: _bool_xor_id(
                                L.bool_if(BB, B.w64_bit(x, km), B.false_v(), u),
                                L.bool_if(BB, B.w64_bit(y, km), B.false_v(), u),
                            ),
                        ),
                        b_lt_ks,
                        B.true_v(),
                        ht,
                    ),
                ),
            ),
        )
        h_sx = pr.trans(
            BB,
            B.w64_bit(B.w64_shl(x, s), k),
            _shl_bit_rhs(x, s, k),
            L.bool_if(BB, B.w64_bit(x, km), B.false_v(), b_lt_ks),
            B.ax_w64_shl_bit(x, s, k),
            pr.cong(
                BB,
                BB,
                B.lam("u", BB, lambda u: L.bool_if(BB, B.false_v(), L.bool_if(BB, B.w64_bit(x, km), B.false_v(), b_lt_ks), u)),
                B.w64_lt(k, B.w64_lit(64)),
                B.true_v(),
                hk,
            ),
        )
        h_sy = pr.trans(
            BB,
            B.w64_bit(B.w64_shl(y, s), k),
            _shl_bit_rhs(y, s, k),
            L.bool_if(BB, B.w64_bit(y, km), B.false_v(), b_lt_ks),
            B.ax_w64_shl_bit(y, s, k),
            pr.cong(
                BB,
                BB,
                B.lam("u", BB, lambda u: L.bool_if(BB, B.false_v(), L.bool_if(BB, B.w64_bit(y, km), B.false_v(), b_lt_ks), u)),
                B.w64_lt(k, B.w64_lit(64)),
                B.true_v(),
                hk,
            ),
        )
        h_rhs = pr.trans(
            BB,
            B.w64_bit(B.w64_xor(B.w64_shl(x, s), B.w64_shl(y, s)), k),
            _bool_xor_id(B.w64_bit(B.w64_shl(x, s), k), B.w64_bit(B.w64_shl(y, s), k)),
            rhs_inner,
            B.ax_w64_xor_bit(B.w64_shl(x, s), B.w64_shl(y, s), k),
            B.app(
                B.const(b_xor_cong),
                B.w64_bit(B.w64_shl(x, s), k),
                L.bool_if(BB, B.w64_bit(x, km), B.false_v(), b_lt_ks),
                B.w64_bit(B.w64_shl(y, s), k),
                L.bool_if(BB, B.w64_bit(y, km), B.false_v(), b_lt_ks),
                h_sx,
                h_sy,
            ),
        )
        return pr.trans(
            BB,
            B.w64_bit(B.w64_shl(B.w64_xor(x, y), s), k),
            rhs_inner,
            B.w64_bit(B.w64_xor(B.w64_shl(x, s), B.w64_shl(y, s)), k),
            pr.trans(BB, B.w64_bit(B.w64_shl(B.w64_xor(x, y), s), k), lhs_inner, rhs_inner, h_lhs, h_mid),
            pr.sym(BB, B.w64_bit(B.w64_xor(B.w64_shl(x, s), B.w64_shl(y, s)), k), rhs_inner, h_rhs),
        )

    d_shl_xor = sb.add_import_def(
        t_shl_xor,
        B.lams(
            [("x", W), ("y", W), ("s", W)],
            lambda x, y, s: _w64_ext(
                B.w64_shl(B.w64_xor(x, y), s),
                B.w64_xor(B.w64_shl(x, s), B.w64_shl(y, s)),
                lambda k, hk: _shl_xor_bit_pf(x, y, s, k, hk),
            ),
        ),
    )
    sb.add_thm(t_shl_xor, B.const(d_shl_xor), name="w64_shl_xor")

    # Helper: `w64_cmov_xor_r : forall m b c, cmov(m, b ^ c, 0) = cmov(m, b, 0) ^ cmov(m, c, 0)`
    d_cmov_xor = sb.add_import_def(
        B.pis(
            [("m", W), ("b", W), ("c", W)],
            lambda m, b, c: B.idf(W, B.w64_cmov(m, B.w64_xor(b, c), z0), B.w64_xor(B.w64_cmov(m, b, z0), B.w64_cmov(m, c, z0))),
        ),
        B.lams(
            [("m", W), ("b", W), ("c", W)],
            lambda m, b, c: pr.bool_cases_eq(
                B.w64_eq(m, z0),
                B.idf(W, B.w64_cmov(m, B.w64_xor(b, c), z0), B.w64_xor(B.w64_cmov(m, b, z0), B.w64_cmov(m, c, z0))),
                lambda hf: pr.trans(
                    W,
                    B.w64_cmov(m, B.w64_xor(b, c), z0),
                    B.w64_xor(b, c),
                    B.w64_xor(B.w64_cmov(m, b, z0), B.w64_cmov(m, c, z0)),
                    pr.trans(
                        W,
                        B.w64_cmov(m, B.w64_xor(b, c), z0),
                        L.bool_if(W, B.w64_xor(b, c), z0, B.w64_eq(m, z0)),
                        B.w64_xor(b, c),
                        B.ax_w64_cmov_spec(m, B.w64_xor(b, c), z0),
                        pr.cong(BB, W, B.lam("u", BB, lambda u: L.bool_if(W, B.w64_xor(b, c), z0, u)), B.w64_eq(m, z0), B.false_v(), hf),
                    ),
                    pr.sym(
                        W,
                        B.w64_xor(B.w64_cmov(m, b, z0), B.w64_cmov(m, c, z0)),
                        B.w64_xor(b, c),
                        pr.trans(
                            W,
                            B.w64_xor(B.w64_cmov(m, b, z0), B.w64_cmov(m, c, z0)),
                            B.w64_xor(b, B.w64_cmov(m, c, z0)),
                            B.w64_xor(b, c),
                            pr.cong(
                                W,
                                W,
                                B.lam("u", W, lambda u: B.w64_xor(u, B.w64_cmov(m, c, z0))),
                                B.w64_cmov(m, b, z0),
                                b,
                                pr.trans(
                                    W,
                                    B.w64_cmov(m, b, z0),
                                    L.bool_if(W, b, z0, B.w64_eq(m, z0)),
                                    b,
                                    B.ax_w64_cmov_spec(m, b, z0),
                                    pr.cong(BB, W, B.lam("u", BB, lambda u: L.bool_if(W, b, z0, u)), B.w64_eq(m, z0), B.false_v(), hf),
                                ),
                            ),
                            pr.cong(
                                W,
                                W,
                                B.lam("v", W, lambda v: B.w64_xor(b, v)),
                                B.w64_cmov(m, c, z0),
                                c,
                                pr.trans(
                                    W,
                                    B.w64_cmov(m, c, z0),
                                    L.bool_if(W, c, z0, B.w64_eq(m, z0)),
                                    c,
                                    B.ax_w64_cmov_spec(m, c, z0),
                                    pr.cong(BB, W, B.lam("u", BB, lambda u: L.bool_if(W, c, z0, u)), B.w64_eq(m, z0), B.false_v(), hf),
                                ),
                            ),
                        ),
                    ),
                ),
                lambda ht: pr.trans(
                    W,
                    B.w64_cmov(m, B.w64_xor(b, c), z0),
                    z0,
                    B.w64_xor(B.w64_cmov(m, b, z0), B.w64_cmov(m, c, z0)),
                    pr.trans(
                        W,
                        B.w64_cmov(m, B.w64_xor(b, c), z0),
                        L.bool_if(W, B.w64_xor(b, c), z0, B.w64_eq(m, z0)),
                        z0,
                        B.ax_w64_cmov_spec(m, B.w64_xor(b, c), z0),
                        pr.cong(BB, W, B.lam("u", BB, lambda u: L.bool_if(W, B.w64_xor(b, c), z0, u)), B.w64_eq(m, z0), B.true_v(), ht),
                    ),
                    pr.sym(
                        W,
                        B.w64_xor(B.w64_cmov(m, b, z0), B.w64_cmov(m, c, z0)),
                        z0,
                        pr.trans(
                            W,
                            B.w64_xor(B.w64_cmov(m, b, z0), B.w64_cmov(m, c, z0)),
                            B.w64_xor(z0, B.w64_cmov(m, c, z0)),
                            z0,
                            pr.cong(
                                W,
                                W,
                                B.lam("u", W, lambda u: B.w64_xor(u, B.w64_cmov(m, c, z0))),
                                B.w64_cmov(m, b, z0),
                                z0,
                                pr.trans(
                                    W,
                                    B.w64_cmov(m, b, z0),
                                    L.bool_if(W, b, z0, B.w64_eq(m, z0)),
                                    z0,
                                    B.ax_w64_cmov_spec(m, b, z0),
                                    pr.cong(BB, W, B.lam("u", BB, lambda u: L.bool_if(W, b, z0, u)), B.w64_eq(m, z0), B.true_v(), ht),
                                ),
                            ),
                            pr.cong(
                                W,
                                W,
                                B.lam("v", W, lambda v: B.w64_xor(z0, v)),
                                B.w64_cmov(m, c, z0),
                                z0,
                                pr.trans(
                                    W,
                                    B.w64_cmov(m, c, z0),
                                    L.bool_if(W, c, z0, B.w64_eq(m, z0)),
                                    z0,
                                    B.ax_w64_cmov_spec(m, c, z0),
                                    pr.cong(BB, W, B.lam("u", BB, lambda u: L.bool_if(W, c, z0, u)), B.w64_eq(m, z0), B.true_v(), ht),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )

    # Helper: `clmul_lo_unfold_nz : forall a y, eq(a,0)=false -> clmul_lo(a, y) = shl(clmul_lo(shr(a,1), y), 1) ^ cmov(and(a,1), y, 0)`
    def _clmul_step_rhs(a: Expr, y: Expr) -> Expr:
        return B.w64_xor(B.w64_shl(B.w64_clmul_lo(B.w64_shr(a, z1), y), z1), B.w64_cmov(B.w64_and(a, z1), y, z0))

    d_clmul_nz = sb.add_import_def(
        B.pis(
            [("a", W), ("y", W)],
            lambda a, y: B.arrow(
                B.idf(BB, B.w64_eq(a, z0), B.false_v()),
                B.idf(W, B.w64_clmul_lo(a, y), _clmul_step_rhs(a, y)),
            ),
        ),
        B.lams(
            [("a", W), ("y", W)],
            lambda a, y: B.lam(
                "hnz",
                B.idf(BB, B.w64_eq(a, z0), B.false_v()),
                lambda hnz: pr.trans(
                    W,
                    B.w64_clmul_lo(a, y),
                    L.bool_if(W, _clmul_step_rhs(a, y), z0, B.w64_eq(a, z0)),
                    _clmul_step_rhs(a, y),
                    B.ax_w64_clmul_lo_spec(a, y),
                    pr.cong(BB, W, B.lam("u", BB, lambda u: L.bool_if(W, _clmul_step_rhs(a, y), z0, u)), B.w64_eq(a, z0), B.false_v(), hnz),
                ),
            ),
        ),
    )

    # Helper: `w64_cmov_00 : forall m, cmov(m, 0, 0) = 0`
    d_cmov_00 = sb.add_import_def(
        B.pi("m", W, lambda m: B.idf(W, B.w64_cmov(m, z0, z0), z0)),
        B.lam(
            "m",
            W,
            lambda m: pr.trans(
                W,
                B.w64_cmov(m, z0, z0),
                L.bool_if(W, z0, z0, B.w64_eq(m, z0)),
                z0,
                B.ax_w64_cmov_spec(m, z0, z0),
                pr.bool_cases_eq(
                    B.w64_eq(m, z0),
                    B.idf(W, L.bool_if(W, z0, z0, B.w64_eq(m, z0)), z0),
                    lambda hf: pr.cong(BB, W, B.lam("u", BB, lambda u: L.bool_if(W, z0, z0, u)), B.w64_eq(m, z0), B.false_v(), hf),
                    lambda ht: pr.cong(BB, W, B.lam("u", BB, lambda u: L.bool_if(W, z0, z0, u)), B.w64_eq(m, z0), B.true_v(), ht),
                ),
            ),
        ),
    )

    # 6. `w64_clmul_lo_zero_r : forall a : Word64, clmul_lo(a, 0) = 0` (universal via `w64_bin_rec`!)
    t_clmul_z0r = B.pi("a", W, lambda a: B.idf(W, B.w64_clmul_lo(a, z0), z0))
    d_clmul_z0r = sb.add_import_def(
        t_clmul_z0r,
        B.lam(
            "a",
            W,
            lambda a: B.w64_bin_rec(
                B.lam("u", W, lambda u: B.idf(W, B.w64_clmul_lo(u, z0), z0)),
                B.refl_f(W, z0),
                B.lam(
                    "x",
                    W,
                    lambda x: B.lam(
                        "hnz",
                        B.idf(BB, B.w64_eq(x, z0), B.false_v()),
                        lambda hnz: B.lam(
                            "ih",
                            B.idf(W, B.w64_clmul_lo(B.w64_shr(x, z1), z0), z0),
                            lambda ih: pr.trans(
                                W,
                                B.w64_clmul_lo(x, z0),
                                _clmul_step_rhs(x, z0),
                                z0,
                                B.app(B.const(d_clmul_nz), x, z0, hnz),
                                pr.trans(
                                    W,
                                    _clmul_step_rhs(x, z0),
                                    B.w64_xor(z0, B.w64_cmov(B.w64_and(x, z1), z0, z0)),
                                    z0,
                                    pr.cong(
                                        W,
                                        W,
                                        B.lam("v", W, lambda v: B.w64_xor(B.w64_shl(v, z1), B.w64_cmov(B.w64_and(x, z1), z0, z0))),
                                        B.w64_clmul_lo(B.w64_shr(x, z1), z0),
                                        z0,
                                        ih,
                                    ),
                                    pr.cong(
                                        W,
                                        W,
                                        B.lam("v", W, lambda v: B.w64_xor(z0, v)),
                                        B.w64_cmov(B.w64_and(x, z1), z0, z0),
                                        z0,
                                        B.app(B.const(d_cmov_00), B.w64_and(x, z1)),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
                a,
            ),
        ),
    )
    sb.add_thm(t_clmul_z0r, B.const(d_clmul_z0r), name="w64_clmul_lo_zero_r")

    # 7. `w64_clmul_lo_xor_right : forall a b c : Word64, clmul_lo(a, b ^ c) = clmul_lo(a, b) ^ clmul_lo(a, c)`
    #    UNIVERSAL OVER ALL 2^192 WORD64 TRIPLES VIA `w64_bin_rec`!
    t_clmul_dist = B.pis(
        [("a", W), ("b", W), ("c", W)],
        lambda a, b, c: B.idf(
            W, B.w64_clmul_lo(a, B.w64_xor(b, c)), B.w64_xor(B.w64_clmul_lo(a, b), B.w64_clmul_lo(a, c))
        ),
    )

    def _clmul_dist_step(b: Expr, c: Expr, x: Expr, hnz: Expr, ih: Expr) -> Expr:
        hx = B.w64_shr(x, z1)
        m = B.w64_and(x, z1)
        s_bc = B.w64_shl(B.w64_clmul_lo(hx, B.w64_xor(b, c)), z1)
        s_b = B.w64_shl(B.w64_clmul_lo(hx, b), z1)
        s_c = B.w64_shl(B.w64_clmul_lo(hx, c), z1)
        t_bc = B.w64_cmov(m, B.w64_xor(b, c), z0)
        t_b = B.w64_cmov(m, b, z0)
        t_c = B.w64_cmov(m, c, z0)

        # s_bc = s_b ^ s_c
        h_s = pr.trans(
            W,
            s_bc,
            B.w64_shl(B.w64_xor(B.w64_clmul_lo(hx, b), B.w64_clmul_lo(hx, c)), z1),
            B.w64_xor(s_b, s_c),
            pr.cong(W, W, B.lam("v", W, lambda v: B.w64_shl(v, z1)), B.w64_clmul_lo(hx, B.w64_xor(b, c)), B.w64_xor(B.w64_clmul_lo(hx, b), B.w64_clmul_lo(hx, c)), ih),
            B.app(B.const(d_shl_xor), B.w64_clmul_lo(hx, b), B.w64_clmul_lo(hx, c), z1),
        )
        # t_bc = t_b ^ t_c
        h_t = B.app(B.const(d_cmov_xor), m, b, c)

        # s_bc ^ t_bc = (s_b ^ s_c) ^ (t_b ^ t_c) = (s_b ^ t_b) ^ (s_c ^ t_c)
        h_st = pr.trans(
            W,
            B.w64_xor(s_bc, t_bc),
            B.w64_xor(B.w64_xor(s_b, s_c), B.w64_xor(t_b, t_c)),
            B.w64_xor(B.w64_xor(s_b, t_b), B.w64_xor(s_c, t_c)),
            pr.trans(
                W,
                B.w64_xor(s_bc, t_bc),
                B.w64_xor(B.w64_xor(s_b, s_c), t_bc),
                B.w64_xor(B.w64_xor(s_b, s_c), B.w64_xor(t_b, t_c)),
                pr.cong(W, W, B.lam("u", W, lambda u: B.w64_xor(u, t_bc)), s_bc, B.w64_xor(s_b, s_c), h_s),
                pr.cong(W, W, B.lam("v", W, lambda v: B.w64_xor(B.w64_xor(s_b, s_c), v)), t_bc, B.w64_xor(t_b, t_c), h_t),
            ),
            B.app(B.const(d_xor_inter), s_b, s_c, t_b, t_c),
        )
        # Refold RHS: (s_b ^ t_b) ^ (s_c ^ t_c) = clmul_lo(x, b) ^ clmul_lo(x, c)
        h_refold = pr.trans(
            W,
            B.w64_xor(B.w64_xor(s_b, t_b), B.w64_xor(s_c, t_c)),
            B.w64_xor(B.w64_clmul_lo(x, b), B.w64_xor(s_c, t_c)),
            B.w64_xor(B.w64_clmul_lo(x, b), B.w64_clmul_lo(x, c)),
            pr.cong(
                W,
                W,
                B.lam("u", W, lambda u: B.w64_xor(u, B.w64_xor(s_c, t_c))),
                B.w64_xor(s_b, t_b),
                B.w64_clmul_lo(x, b),
                pr.sym(W, B.w64_clmul_lo(x, b), B.w64_xor(s_b, t_b), B.app(B.const(d_clmul_nz), x, b, hnz)),
            ),
            pr.cong(
                W,
                W,
                B.lam("v", W, lambda v: B.w64_xor(B.w64_clmul_lo(x, b), v)),
                B.w64_xor(s_c, t_c),
                B.w64_clmul_lo(x, c),
                pr.sym(W, B.w64_clmul_lo(x, c), B.w64_xor(s_c, t_c), B.app(B.const(d_clmul_nz), x, c, hnz)),
            ),
        )
        return pr.trans(
            W,
            B.w64_clmul_lo(x, B.w64_xor(b, c)),
            B.w64_xor(s_bc, t_bc),
            B.w64_xor(B.w64_clmul_lo(x, b), B.w64_clmul_lo(x, c)),
            B.app(B.const(d_clmul_nz), x, B.w64_xor(b, c), hnz),
            pr.trans(
                W,
                B.w64_xor(s_bc, t_bc),
                B.w64_xor(B.w64_xor(s_b, t_b), B.w64_xor(s_c, t_c)),
                B.w64_xor(B.w64_clmul_lo(x, b), B.w64_clmul_lo(x, c)),
                h_st,
                h_refold,
            ),
        )

    d_clmul_dist = sb.add_import_def(
        t_clmul_dist,
        B.lams(
            [("a", W), ("b", W), ("c", W)],
            lambda a, b, c: B.w64_bin_rec(
                B.lam(
                    "u",
                    W,
                    lambda u: B.idf(
                        W, B.w64_clmul_lo(u, B.w64_xor(b, c)), B.w64_xor(B.w64_clmul_lo(u, b), B.w64_clmul_lo(u, c))
                    ),
                ),
                B.trans_0 if False else pr.trans(
                    W,
                    B.w64_clmul_lo(z0, B.w64_xor(b, c)),
                    z0,
                    B.w64_xor(B.w64_clmul_lo(z0, b), B.w64_clmul_lo(z0, c)),
                    B.ax_w64_clmul_lo_spec(z0, B.w64_xor(b, c)),
                    pr.sym(
                        W,
                        B.w64_xor(B.w64_clmul_lo(z0, b), B.w64_clmul_lo(z0, c)),
                        z0,
                        pr.trans(
                            W,
                            B.w64_xor(B.w64_clmul_lo(z0, b), B.w64_clmul_lo(z0, c)),
                            B.w64_xor(z0, B.w64_clmul_lo(z0, c)),
                            z0,
                            pr.cong(W, W, B.lam("u", W, lambda u: B.w64_xor(u, B.w64_clmul_lo(z0, c))), B.w64_clmul_lo(z0, b), z0, B.ax_w64_clmul_lo_spec(z0, b)),
                            pr.cong(W, W, B.lam("v", W, lambda v: B.w64_xor(z0, v)), B.w64_clmul_lo(z0, c), z0, B.ax_w64_clmul_lo_spec(z0, c)),
                        ),
                    ),
                ),
                B.lam(
                    "x",
                    W,
                    lambda x: B.lam(
                        "hnz",
                        B.idf(BB, B.w64_eq(x, z0), B.false_v()),
                        lambda hnz: B.lam(
                            "ih",
                            B.idf(
                                W,
                                B.w64_clmul_lo(B.w64_shr(x, z1), B.w64_xor(b, c)),
                                B.w64_xor(B.w64_clmul_lo(B.w64_shr(x, z1), b), B.w64_clmul_lo(B.w64_shr(x, z1), c)),
                            ),
                            lambda ih: _clmul_dist_step(b, c, x, hnz, ih),
                        ),
                    ),
                ),
                a,
            ),
        ),
    )
    sb.add_thm(t_clmul_dist, B.const(d_clmul_dist), name="w64_clmul_lo_xor_right")

    built = sb.build()
    sp = out_dir.joinpath("univ_w64_f2_carry_free.slab")
    sp.write_bytes(built.slab_bytes)
    ccx = WH.verify_opposite_ccx(sp)
    return {
        "name": "univ_w64_f2_carry_free",
        "slab_path": str(sp),
        "merkle_root": built.content_merkle_root.hex(),
        "r_n": ccx["r_n"],
        "units": ccx["units"],
        "vm_steps": ccx["vm_steps"],
        "zone_a_bytes": built.zone_a_len,
        "theorems": [
            "w64_xor_self_zero",
            "w64_xor_zero_r",
            "w64_xor_comm",
            "w64_xor_assoc",
            "w64_shl_xor",
            "w64_clmul_lo_zero_r",
            "w64_clmul_lo_xor_right",
        ],
    }


# ---------------------------------------------------------------------------
# Slab 2: Universal `Nat` Carried-Z Frobenius Defect & `qN = M^k + R` Gaps (`k = 2, 3, 4`)
#   1. `nat_z_frobenius_defect`: forall a b : Nat, (a + b)^2 = (a^2 + b^2) + 2*a*b
#   2. `nat_quadric_step_k2`   : forall m : Nat, (m + 1)^2 = m^2 + (2*m + 1)
#   3. `nat_quadric_step_k3`   : forall m : Nat, (m + 1)^3 = m^3 + (3*m^2 + 3*m + 1)
#   4. `nat_quadric_step_k4`   : forall m : Nat, (m + 1)^4 = m^4 + (4*m^3 + 6*m^2 + 4*m + 1)
# ---------------------------------------------------------------------------

def build_nat_quadric_frob_theorems_slab(out_dir: Path) -> Dict[str, Any]:
    """Emit & opposite-CCX certify universal `Nat` carried-Z Frobenius defect & `qN = M^k + R` gaps."""
    out_dir.mkdir(parents=True, exist_ok=True)
    sb = B.SlabBuilder()
    pr = L.ModAPrelude(sb, include_intz=True)
    N = B.nat()
    add = pr.add
    mul = pr.mul

    def sq(x: Expr) -> Expr:
        return mul(x, x)

    def cube(x: Expr) -> Expr:
        return mul(x, sq(x))

    def pow4(x: Expr) -> Expr:
        return sq(sq(x))

    # Build algebraic normal-form helpers on Nat (all KIND_DEF, O(1) type lookup!)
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

    def _mul_cong(a1: Expr, a2: Expr, b1: Expr, b2: Expr, ha: Expr, hb: Expr) -> Expr:
        return pr.trans(
            N,
            mul(a1, b1),
            mul(a2, b1),
            mul(a2, b2),
            pr.cong(N, N, B.lam("u", N, lambda u: mul(u, b1)), a1, a2, ha),
            pr.cong(N, N, B.lam("v", N, lambda v: mul(a2, v)), b1, b2, hb),
        )

    # Helper: `nat_add_inter : forall a b c d, (a + b) + (c + d) = (a + c) + (b + d)`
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

    # Helper: `nat_double_eq : forall x, add x x = mul 2 x`
    d_two_mul = sb.add_import_def(
        B.pi("x", N, lambda x: B.idf(N, add(x, x), mul(B.nat_lit(2), x))),
        B.lam(
            "x",
            N,
            lambda x: pr.cong(
                N,
                N,
                B.lam("u", N, lambda u: add(x, u)),
                x,
                add(x, B.zero()),
                pr.sym(N, add(x, B.zero()), x, B.app(B.const(pr.nat_add_zero_r), x)),
            ),
        ),
    )

    # Helper: `nat_mul_one_r : forall x, mul x 1 = x`
    d_mul_1r = sb.add_import_def(
        B.pi("x", N, lambda x: B.idf(N, mul(x, B.nat_lit(1)), x)),
        B.lam(
            "x",
            N,
            lambda x: pr.trans(
                N,
                mul(x, B.nat_lit(1)),
                mul(B.nat_lit(1), x),
                x,
                _mc(x, B.nat_lit(1)),
                B.app(B.const(pr.nat_add_zero_r), x),
            ),
        ),
    )

    # 1. `nat_z_frobenius_defect : forall a b : Nat, (a + b)^2 = (a^2 + b^2) + 2*a*b`
    t_frob_z = B.pis(
        [("a", N), ("b", N)],
        lambda a, b: B.idf(N, sq(add(a, b)), add(add(sq(a), sq(b)), mul(B.nat_lit(2), mul(a, b)))),
    )
    d_frob_z = sb.add_import_def(
        t_frob_z,
        B.lams(
            [("a", N), ("b", N)],
            lambda a, b: pr.trans(
                N,
                sq(add(a, b)),
                add(add(sq(a), mul(a, b)), add(mul(b, a), sq(b))),
                add(add(sq(a), sq(b)), mul(B.nat_lit(2), mul(a, b))),
                pr.trans(
                    N,
                    sq(add(a, b)),
                    add(mul(a, add(a, b)), mul(b, add(a, b))),
                    add(add(sq(a), mul(a, b)), add(mul(b, a), sq(b))),
                    _dr(a, b, add(a, b)),
                    _add_cong(mul(a, add(a, b)), add(sq(a), mul(a, b)), mul(b, add(a, b)), add(mul(b, a), sq(b)), _dl(a, a, b), _dl(b, a, b)),
                ),
                pr.trans(
                    N,
                    add(add(sq(a), mul(a, b)), add(mul(b, a), sq(b))),
                    add(add(sq(a), mul(a, b)), add(sq(b), mul(a, b))),
                    add(add(sq(a), sq(b)), mul(B.nat_lit(2), mul(a, b))),
                    pr.cong(
                        N,
                        N,
                        B.lam("v", N, lambda v: add(add(sq(a), mul(a, b)), v)),
                        add(mul(b, a), sq(b)),
                        add(sq(b), mul(a, b)),
                        pr.trans(
                            N,
                            add(mul(b, a), sq(b)),
                            add(mul(a, b), sq(b)),
                            add(sq(b), mul(a, b)),
                            pr.cong(N, N, B.lam("u", N, lambda u: add(u, sq(b))), mul(b, a), mul(a, b), _mc(b, a)),
                            _ac(mul(a, b), sq(b)),
                        ),
                    ),
                    pr.trans(
                        N,
                        add(add(sq(a), mul(a, b)), add(sq(b), mul(a, b))),
                        add(add(sq(a), sq(b)), add(mul(a, b), mul(a, b))),
                        add(add(sq(a), sq(b)), mul(B.nat_lit(2), mul(a, b))),
                        B.app(B.const(d_add_inter), sq(a), mul(a, b), sq(b), mul(a, b)),
                        pr.cong(
                            N,
                            N,
                            B.lam("v", N, lambda v: add(add(sq(a), sq(b)), v)),
                            add(mul(a, b), mul(a, b)),
                            mul(B.nat_lit(2), mul(a, b)),
                            B.app(B.const(d_two_mul), mul(a, b)),
                        ),
                    ),
                ),
            ),
        ),
    )
    sb.add_thm(t_frob_z, B.const(d_frob_z), name="nat_z_frobenius_defect")

    # 2. `nat_quadric_step_k2 : forall m : Nat, (m + 1)^2 = m^2 + (2*m + 1)`
    t_k2 = B.pi("m", N, lambda m: B.idf(N, sq(add(m, B.nat_lit(1))), add(sq(m), add(mul(B.nat_lit(2), m), B.nat_lit(1)))))
    d_k2 = sb.add_import_def(
        t_k2,
        B.lam(
            "m",
            N,
            lambda m: pr.trans(
                N,
                sq(add(m, B.nat_lit(1))),
                add(add(sq(m), B.nat_lit(1)), mul(B.nat_lit(2), m)),
                add(sq(m), add(mul(B.nat_lit(2), m), B.nat_lit(1))),
                pr.trans(
                    N,
                    sq(add(m, B.nat_lit(1))),
                    add(add(sq(m), sq(B.nat_lit(1))), mul(B.nat_lit(2), mul(m, B.nat_lit(1)))),
                    add(add(sq(m), B.nat_lit(1)), mul(B.nat_lit(2), m)),
                    B.app(B.const(d_frob_z), m, B.nat_lit(1)),
                    pr.cong(
                        N,
                        N,
                        B.lam("v", N, lambda v: add(add(sq(m), B.nat_lit(1)), mul(B.nat_lit(2), v))),
                        mul(m, B.nat_lit(1)),
                        m,
                        B.app(B.const(d_mul_1r), m),
                    ),
                ),
                pr.trans(
                    N,
                    add(add(sq(m), B.nat_lit(1)), mul(B.nat_lit(2), m)),
                    add(sq(m), add(B.nat_lit(1), mul(B.nat_lit(2), m))),
                    add(sq(m), add(mul(B.nat_lit(2), m), B.nat_lit(1))),
                    _aa(sq(m), B.nat_lit(1), mul(B.nat_lit(2), m)),
                    pr.cong(N, N, B.lam("v", N, lambda v: add(sq(m), v)), add(B.nat_lit(1), mul(B.nat_lit(2), m)), add(mul(B.nat_lit(2), m), B.nat_lit(1)), _ac(B.nat_lit(1), mul(B.nat_lit(2), m))),
                ),
            ),
        ),
    )
    sb.add_thm(t_k2, B.const(d_k2), name="nat_quadric_step_k2")

    # Helper: `nat_k_mul_combine : forall c1 c2 x, c1*x + c2*x = (c1 + c2)*x` (immediate sym of distrib_r!)
    # 3. `nat_quadric_step_k3 : forall m : Nat, (m + 1)^3 = m^3 + (3*m^2 + (3*m + 1))`
    def _gap_k3(m: Expr) -> Expr:
        return add(mul(B.nat_lit(3), sq(m)), add(mul(B.nat_lit(3), m), B.nat_lit(1)))

    t_k3 = B.pi("m", N, lambda m: B.idf(N, cube(add(m, B.nat_lit(1))), add(cube(m), _gap_k3(m))))

    def _pf_k3(m: Expr) -> Expr:
        mp1 = add(m, B.nat_lit(1))
        g2 = add(mul(B.nat_lit(2), m), B.nat_lit(1))
        # (m+1)^3 = (m+1) * (m^2 + (2m + 1))
        h1 = pr.cong(N, N, B.lam("u", N, lambda u: mul(mp1, u)), sq(mp1), add(sq(m), g2), B.app(B.const(d_k2), m))
        # = m*(m^2 + g2) + 1*(m^2 + g2)
        h2 = _dr(m, B.nat_lit(1), add(sq(m), g2))
        # m*(m^2 + (2m + 1)) = m^3 + (2*m^2 + m)
        h_m_part = pr.trans(
            N,
            mul(m, add(sq(m), g2)),
            add(cube(m), mul(m, g2)),
            add(cube(m), add(mul(B.nat_lit(2), sq(m)), m)),
            _dl(m, sq(m), g2),
            pr.cong(
                N,
                N,
                B.lam("v", N, lambda v: add(cube(m), v)),
                mul(m, g2),
                add(mul(B.nat_lit(2), sq(m)), m),
                pr.trans(
                    N,
                    mul(m, g2),
                    add(mul(m, mul(B.nat_lit(2), m)), mul(m, B.nat_lit(1))),
                    add(mul(B.nat_lit(2), sq(m)), m),
                    _dl(m, mul(B.nat_lit(2), m), B.nat_lit(1)),
                    _add_cong(
                        mul(m, mul(B.nat_lit(2), m)),
                        mul(B.nat_lit(2), sq(m)),
                        mul(m, B.nat_lit(1)),
                        m,
                        pr.trans(
                            N,
                            mul(m, mul(B.nat_lit(2), m)),
                            mul(mul(m, B.nat_lit(2)), m),
                            mul(B.nat_lit(2), sq(m)),
                            pr.sym(N, mul(mul(m, B.nat_lit(2)), m), mul(m, mul(B.nat_lit(2), m)), _ma(m, B.nat_lit(2), m)),
                            pr.trans(
                                N,
                                mul(mul(m, B.nat_lit(2)), m),
                                mul(mul(B.nat_lit(2), m), m),
                                mul(B.nat_lit(2), sq(m)),
                                pr.cong(N, N, B.lam("u", N, lambda u: mul(u, m)), mul(m, B.nat_lit(2)), mul(B.nat_lit(2), m), _mc(m, B.nat_lit(2))),
                                _ma(B.nat_lit(2), m, m),
                            ),
                        ),
                        B.app(B.const(d_mul_1r), m),
                    ),
                ),
            ),
        )
        # 1 * (m^2 + g2) = m^2 + g2
        h_1_part = B.app(B.const(pr.nat_add_zero_r), add(sq(m), g2))
        # Combine: (m^3 + (2m^2 + m)) + (m^2 + (2m + 1)) = m^3 + ((2m^2 + m) + (m^2 + (2m + 1)))
        # And (2m^2 + m) + (m^2 + (2m + 1)) = (2m^2 + m^2) + (m + (2m + 1)) = 3m^2 + (3m + 1)!
        # Note: mul(3, x) = add(x, mul(2, x)) definitionally in Nat.rec!
        h_2m2_p_m2 = pr.trans(
            N,
            add(mul(B.nat_lit(2), sq(m)), sq(m)),
            add(sq(m), mul(B.nat_lit(2), sq(m))),
            mul(B.nat_lit(3), sq(m)),
            _ac(mul(B.nat_lit(2), sq(m)), sq(m)),
            B.refl_f(N, mul(B.nat_lit(3), sq(m))),
        )
        h_m_p_2m1 = pr.trans(
            N,
            add(m, add(mul(B.nat_lit(2), m), B.nat_lit(1))),
            add(add(m, mul(B.nat_lit(2), m)), B.nat_lit(1)),
            add(mul(B.nat_lit(3), m), B.nat_lit(1)),
            pr.sym(N, add(add(m, mul(B.nat_lit(2), m)), B.nat_lit(1)), add(m, add(mul(B.nat_lit(2), m), B.nat_lit(1))), _aa(m, mul(B.nat_lit(2), m), B.nat_lit(1))),
            B.refl_f(N, add(mul(B.nat_lit(3), m), B.nat_lit(1))),
        )
        h_tail = pr.trans(
            N,
            add(add(mul(B.nat_lit(2), sq(m)), m), add(sq(m), g2)),
            add(add(mul(B.nat_lit(2), sq(m)), sq(m)), add(m, g2)),
            _gap_k3(m),
            B.app(B.const(d_add_inter), mul(B.nat_lit(2), sq(m)), m, sq(m), g2),
            _add_cong(add(mul(B.nat_lit(2), sq(m)), sq(m)), mul(B.nat_lit(3), sq(m)), add(m, g2), add(mul(B.nat_lit(3), m), B.nat_lit(1)), h_2m2_p_m2, h_m_p_2m1),
        )
        h3 = _add_cong(mul(m, add(sq(m), g2)), add(cube(m), add(mul(B.nat_lit(2), sq(m)), m)), mul(B.nat_lit(1), add(sq(m), g2)), add(sq(m), g2), h_m_part, h_1_part)
        h4 = pr.trans(
            N,
            add(add(cube(m), add(mul(B.nat_lit(2), sq(m)), m)), add(sq(m), g2)),
            add(cube(m), add(add(mul(B.nat_lit(2), sq(m)), m), add(sq(m), g2))),
            add(cube(m), _gap_k3(m)),
            _aa(cube(m), add(mul(B.nat_lit(2), sq(m)), m), add(sq(m), g2)),
            pr.cong(N, N, B.lam("v", N, lambda v: add(cube(m), v)), add(add(mul(B.nat_lit(2), sq(m)), m), add(sq(m), g2)), _gap_k3(m), h_tail),
        )
        return pr.trans(
            N,
            cube(mp1),
            add(mul(m, add(sq(m), g2)), mul(B.nat_lit(1), add(sq(m), g2))),
            add(cube(m), _gap_k3(m)),
            pr.trans(N, cube(mp1), mul(mp1, add(sq(m), g2)), add(mul(m, add(sq(m), g2)), mul(B.nat_lit(1), add(sq(m), g2))), h1, h2),
            pr.trans(N, add(mul(m, add(sq(m), g2)), mul(B.nat_lit(1), add(sq(m), g2))), add(add(cube(m), add(mul(B.nat_lit(2), sq(m)), m)), add(sq(m), g2)), add(cube(m), _gap_k3(m)), h3, h4),
        )

    d_k3 = sb.add_import_def(t_k3, B.lam("m", N, _pf_k3))
    sb.add_thm(t_k3, B.const(d_k3), name="nat_quadric_step_k3")

    # 4. `nat_quadric_step_k4 : forall m : Nat, (m + 1)^4 = m^4 + (4*m^3 + (6*m^2 + (4*m + 1)))`
    #    Clever 2-step derivation: `(m+1)^4 = ((m+1)^2)^2 = (m^2 + (2m + 1))^2` via `d_frob_z`!!
    def _gap_k4(m: Expr) -> Expr:
        return add(mul(B.nat_lit(4), cube(m)), add(mul(B.nat_lit(6), sq(m)), add(mul(B.nat_lit(4), m), B.nat_lit(1))))

    t_k4 = B.pi("m", N, lambda m: B.idf(N, pow4(add(m, B.nat_lit(1))), add(pow4(m), _gap_k4(m))))

    def _pf_k4(m: Expr) -> Expr:
        mp1 = add(m, B.nat_lit(1))
        g2 = add(mul(B.nat_lit(2), m), B.nat_lit(1))
        # Step 1: ((m+1)^2)^2 = (m^2 + g2)^2 = (m^4 + g2^2) + 2*(m^2 * g2)
        h1 = pr.trans(
            N,
            pow4(mp1),
            sq(add(sq(m), g2)),
            add(add(pow4(m), sq(g2)), mul(B.nat_lit(2), mul(sq(m), g2))),
            pr.cong(N, N, B.lam("u", N, lambda u: sq(u)), sq(mp1), add(sq(m), g2), B.app(B.const(d_k2), m)),
            B.app(B.const(d_frob_z), sq(m), g2),
        )
        # Step 2: g2^2 = (2m + 1)^2 = (4*m^2 + 1) + 4*m = 4*m^2 + (4*m + 1)
        h_2m_sq = pr.trans(
            N,
            sq(mul(B.nat_lit(2), m)),
            mul(B.nat_lit(2), mul(m, mul(B.nat_lit(2), m))),
            mul(B.nat_lit(4), sq(m)),
            _ma(B.nat_lit(2), m, mul(B.nat_lit(2), m)),
            pr.trans(
                N,
                mul(B.nat_lit(2), mul(m, mul(B.nat_lit(2), m))),
                mul(B.nat_lit(2), mul(B.nat_lit(2), sq(m))),
                mul(B.nat_lit(4), sq(m)),
                pr.cong(
                    N,
                    N,
                    B.lam("v", N, lambda v: mul(B.nat_lit(2), v)),
                    mul(m, mul(B.nat_lit(2), m)),
                    mul(B.nat_lit(2), sq(m)),
                    pr.trans(
                        N,
                        mul(m, mul(B.nat_lit(2), m)),
                        mul(mul(m, B.nat_lit(2)), m),
                        mul(B.nat_lit(2), sq(m)),
                        pr.sym(N, mul(mul(m, B.nat_lit(2)), m), mul(m, mul(B.nat_lit(2), m)), _ma(m, B.nat_lit(2), m)),
                        pr.trans(
                            N,
                            mul(mul(m, B.nat_lit(2)), m),
                            mul(mul(B.nat_lit(2), m), m),
                            mul(B.nat_lit(2), sq(m)),
                            pr.cong(N, N, B.lam("u", N, lambda u: mul(u, m)), mul(m, B.nat_lit(2)), mul(B.nat_lit(2), m), _mc(m, B.nat_lit(2))),
                            _ma(B.nat_lit(2), m, m),
                        ),
                    ),
                ),
                pr.sym(N, mul(mul(B.nat_lit(2), B.nat_lit(2)), sq(m)), mul(B.nat_lit(2), mul(B.nat_lit(2), sq(m))), _ma(B.nat_lit(2), B.nat_lit(2), sq(m))),
            ),
        )
        h_2_2m = pr.trans(
            N,
            mul(B.nat_lit(2), mul(mul(B.nat_lit(2), m), B.nat_lit(1))),
            mul(B.nat_lit(2), mul(B.nat_lit(2), m)),
            mul(B.nat_lit(4), m),
            pr.cong(N, N, B.lam("v", N, lambda v: mul(B.nat_lit(2), v)), mul(mul(B.nat_lit(2), m), B.nat_lit(1)), mul(B.nat_lit(2), m), B.app(B.const(d_mul_1r), mul(B.nat_lit(2), m))),
            pr.sym(N, mul(mul(B.nat_lit(2), B.nat_lit(2)), m), mul(B.nat_lit(2), mul(B.nat_lit(2), m)), _ma(B.nat_lit(2), B.nat_lit(2), m)),
        )
        h_g2_sq = pr.trans(
            N,
            sq(g2),
            add(add(mul(B.nat_lit(4), sq(m)), B.nat_lit(1)), mul(B.nat_lit(4), m)),
            add(mul(B.nat_lit(4), sq(m)), add(mul(B.nat_lit(4), m), B.nat_lit(1))),
            pr.trans(
                N,
                sq(g2),
                add(add(sq(mul(B.nat_lit(2), m)), B.nat_lit(1)), mul(B.nat_lit(2), mul(mul(B.nat_lit(2), m), B.nat_lit(1)))),
                add(add(mul(B.nat_lit(4), sq(m)), B.nat_lit(1)), mul(B.nat_lit(4), m)),
                B.app(B.const(d_frob_z), mul(B.nat_lit(2), m), B.nat_lit(1)),
                _add_cong(
                    add(sq(mul(B.nat_lit(2), m)), B.nat_lit(1)),
                    add(mul(B.nat_lit(4), sq(m)), B.nat_lit(1)),
                    mul(B.nat_lit(2), mul(mul(B.nat_lit(2), m), B.nat_lit(1))),
                    mul(B.nat_lit(4), m),
                    pr.cong(N, N, B.lam("u", N, lambda u: add(u, B.nat_lit(1))), sq(mul(B.nat_lit(2), m)), mul(B.nat_lit(4), sq(m)), h_2m_sq),
                    h_2_2m,
                ),
            ),
            pr.trans(
                N,
                add(add(mul(B.nat_lit(4), sq(m)), B.nat_lit(1)), mul(B.nat_lit(4), m)),
                add(mul(B.nat_lit(4), sq(m)), add(B.nat_lit(1), mul(B.nat_lit(4), m))),
                add(mul(B.nat_lit(4), sq(m)), add(mul(B.nat_lit(4), m), B.nat_lit(1))),
                _aa(mul(B.nat_lit(4), sq(m)), B.nat_lit(1), mul(B.nat_lit(4), m)),
                pr.cong(N, N, B.lam("v", N, lambda v: add(mul(B.nat_lit(4), sq(m)), v)), add(B.nat_lit(1), mul(B.nat_lit(4), m)), add(mul(B.nat_lit(4), m), B.nat_lit(1)), _ac(B.nat_lit(1), mul(B.nat_lit(4), m))),
            ),
        )
        # Step 3: 2 * (m^2 * (2m + 1)) = 4*m^3 + 2*m^2
        h_m2_2m = pr.trans(
            N,
            mul(sq(m), mul(B.nat_lit(2), m)),
            mul(mul(sq(m), B.nat_lit(2)), m),
            mul(B.nat_lit(2), cube(m)),
            pr.sym(N, mul(mul(sq(m), B.nat_lit(2)), m), mul(sq(m), mul(B.nat_lit(2), m)), _ma(sq(m), B.nat_lit(2), m)),
            pr.trans(
                N,
                mul(mul(sq(m), B.nat_lit(2)), m),
                mul(mul(B.nat_lit(2), sq(m)), m),
                mul(B.nat_lit(2), cube(m)),
                pr.cong(N, N, B.lam("u", N, lambda u: mul(u, m)), mul(sq(m), B.nat_lit(2)), mul(B.nat_lit(2), sq(m)), _mc(sq(m), B.nat_lit(2))),
                pr.trans(
                    N,
                    mul(mul(B.nat_lit(2), sq(m)), m),
                    mul(B.nat_lit(2), mul(sq(m), m)),
                    mul(B.nat_lit(2), cube(m)),
                    _ma(B.nat_lit(2), sq(m), m),
                    pr.cong(N, N, B.lam("v", N, lambda v: mul(B.nat_lit(2), v)), mul(sq(m), m), cube(m), _mc(sq(m), m)),
                ),
            ),
        )
        h_cross = pr.trans(
            N,
            mul(B.nat_lit(2), mul(sq(m), g2)),
            mul(B.nat_lit(2), add(mul(B.nat_lit(2), cube(m)), sq(m))),
            add(mul(B.nat_lit(4), cube(m)), mul(B.nat_lit(2), sq(m))),
            pr.cong(
                N,
                N,
                B.lam("v", N, lambda v: mul(B.nat_lit(2), v)),
                mul(sq(m), g2),
                add(mul(B.nat_lit(2), cube(m)), sq(m)),
                pr.trans(
                    N,
                    mul(sq(m), g2),
                    add(mul(sq(m), mul(B.nat_lit(2), m)), mul(sq(m), B.nat_lit(1))),
                    add(mul(B.nat_lit(2), cube(m)), sq(m)),
                    _dl(sq(m), mul(B.nat_lit(2), m), B.nat_lit(1)),
                    _add_cong(mul(sq(m), mul(B.nat_lit(2), m)), mul(B.nat_lit(2), cube(m)), mul(sq(m), B.nat_lit(1)), sq(m), h_m2_2m, B.app(B.const(d_mul_1r), sq(m))),
                ),
            ),
            pr.trans(
                N,
                mul(B.nat_lit(2), add(mul(B.nat_lit(2), cube(m)), sq(m))),
                add(mul(B.nat_lit(2), mul(B.nat_lit(2), cube(m))), mul(B.nat_lit(2), sq(m))),
                add(mul(B.nat_lit(4), cube(m)), mul(B.nat_lit(2), sq(m))),
                _dl(B.nat_lit(2), mul(B.nat_lit(2), cube(m)), sq(m)),
                pr.cong(
                    N,
                    N,
                    B.lam("u", N, lambda u: add(u, mul(B.nat_lit(2), sq(m)))),
                    mul(B.nat_lit(2), mul(B.nat_lit(2), cube(m))),
                    mul(B.nat_lit(4), cube(m)),
                    pr.sym(N, mul(mul(B.nat_lit(2), B.nat_lit(2)), cube(m)), mul(B.nat_lit(2), mul(B.nat_lit(2), cube(m))), _ma(B.nat_lit(2), B.nat_lit(2), cube(m))),
                ),
            ),
        )
        # Step 4: Combine (m^4 + (4m^2 + (4m + 1))) + (4m^3 + 2m^2) = m^4 + (4m^3 + (6m^2 + (4m + 1)))
        tail_a = add(mul(B.nat_lit(4), sq(m)), add(mul(B.nat_lit(4), m), B.nat_lit(1)))
        tail_b = add(mul(B.nat_lit(4), cube(m)), mul(B.nat_lit(2), sq(m)))
        # tail_a + tail_b = tail_b + tail_a = 4m^3 + (2m^2 + (4m^2 + (4m+1))) = 4m^3 + (6m^2 + (4m+1))
        h_2p4 = pr.sym(N, mul(B.nat_lit(6), sq(m)), add(mul(B.nat_lit(2), sq(m)), mul(B.nat_lit(4), sq(m))), _dr(B.nat_lit(2), B.nat_lit(4), sq(m)))
        h_combine_tails = pr.trans(
            N,
            add(tail_a, tail_b),
            add(tail_b, tail_a),
            _gap_k4(m),
            _ac(tail_a, tail_b),
            pr.trans(
                N,
                add(tail_b, tail_a),
                add(mul(B.nat_lit(4), cube(m)), add(mul(B.nat_lit(2), sq(m)), tail_a)),
                _gap_k4(m),
                _aa(mul(B.nat_lit(4), cube(m)), mul(B.nat_lit(2), sq(m)), tail_a),
                pr.cong(
                    N,
                    N,
                    B.lam("v", N, lambda v: add(mul(B.nat_lit(4), cube(m)), v)),
                    add(mul(B.nat_lit(2), sq(m)), tail_a),
                    add(mul(B.nat_lit(6), sq(m)), add(mul(B.nat_lit(4), m), B.nat_lit(1))),
                    pr.trans(
                        N,
                        add(mul(B.nat_lit(2), sq(m)), tail_a),
                        add(add(mul(B.nat_lit(2), sq(m)), mul(B.nat_lit(4), sq(m))), add(mul(B.nat_lit(4), m), B.nat_lit(1))),
                        add(mul(B.nat_lit(6), sq(m)), add(mul(B.nat_lit(4), m), B.nat_lit(1))),
                        pr.sym(N, add(add(mul(B.nat_lit(2), sq(m)), mul(B.nat_lit(4), sq(m))), add(mul(B.nat_lit(4), m), B.nat_lit(1))), add(mul(B.nat_lit(2), sq(m)), tail_a), _aa(mul(B.nat_lit(2), sq(m)), mul(B.nat_lit(4), sq(m)), add(mul(B.nat_lit(4), m), B.nat_lit(1)))),
                        pr.cong(N, N, B.lam("u", N, lambda u: add(u, add(mul(B.nat_lit(4), m), B.nat_lit(1)))), add(mul(B.nat_lit(2), sq(m)), mul(B.nat_lit(4), sq(m))), mul(B.nat_lit(6), sq(m)), h_2p4),
                    ),
                ),
            ),
        )
        h_sub = _add_cong(
            add(pow4(m), sq(g2)),
            add(pow4(m), tail_a),
            mul(B.nat_lit(2), mul(sq(m), g2)),
            tail_b,
            pr.cong(N, N, B.lam("v", N, lambda v: add(pow4(m), v)), sq(g2), tail_a, h_g2_sq),
            h_cross,
        )
        return pr.trans(
            N,
            pow4(mp1),
            add(add(pow4(m), tail_a), tail_b),
            add(pow4(m), _gap_k4(m)),
            pr.trans(N, pow4(mp1), add(add(pow4(m), sq(g2)), mul(B.nat_lit(2), mul(sq(m), g2))), add(add(pow4(m), tail_a), tail_b), h1, h_sub),
            pr.trans(
                N,
                add(add(pow4(m), tail_a), tail_b),
                add(pow4(m), add(tail_a, tail_b)),
                add(pow4(m), _gap_k4(m)),
                _aa(pow4(m), tail_a, tail_b),
                pr.cong(N, N, B.lam("v", N, lambda v: add(pow4(m), v)), add(tail_a, tail_b), _gap_k4(m), h_combine_tails),
            ),
        )

    d_k4 = sb.add_import_def(t_k4, B.lam("m", N, _pf_k4))
    sb.add_thm(t_k4, B.const(d_k4), name="nat_quadric_step_k4")

    built = sb.build()
    sp = out_dir.joinpath("univ_nat_z_quadric_frob.slab")
    sp.write_bytes(built.slab_bytes)
    ccx = WH.verify_opposite_ccx(sp)
    return {
        "name": "univ_nat_z_quadric_frob",
        "slab_path": str(sp),
        "merkle_root": built.content_merkle_root.hex(),
        "r_n": ccx["r_n"],
        "units": ccx["units"],
        "vm_steps": ccx["vm_steps"],
        "zone_a_bytes": built.zone_a_len,
        "theorems": [
            "nat_z_frobenius_defect",
            "nat_quadric_step_k2",
            "nat_quadric_step_k3",
            "nat_quadric_step_k4",
        ],
    }


# ---------------------------------------------------------------------------
# Slab 3: Closed Ring-2 `IM-CO-CEGIS` Coinductive 2-Adic Carry-Save Bisimulation (`IMBISIM1`)
# ---------------------------------------------------------------------------

def build_im_carry_save_bisim_slab(out_dir: Path) -> Dict[str, Any]:
    """Emit & opposite-CCX certify a closed Ring-2 `IM-CO-CEGIS` LSB 2-adic carry-save vs carry-free
    bisimulation frontier (`c_0 = 0`, `r = 2`, `B = 1`, states `carries = (0, 1)`).

    Every transition `(q, d1, d2, q_next)` obeys exact 2-adic carried addition `d1 + c_q = d2 + 2*c_{q_next}`:
      - State 0 (`c = 0`): `(0, 0, 0, 0)`, `(0, 1, 1, 0)`, `(0, 2, 0, 1)` (carry generated!)
      - State 1 (`c = 1`): `(1, 0, 1, 0)` (carry absorbed!), `(1, 1, 0, 1)` (carry propagated!), `(1, 2, 1, 1)`
    """
    out_dir.mkdir(parents=True, exist_ok=True)
    frontier = IM.BisimFrontier(
        mode=IM.MODE_LSB,
        r=2,
        B=1,
        carries=(0, 1),
        transitions=(
            (0, 0, 0, 0),
            (0, 1, 1, 0),
            (0, 2, 0, 1),
            (1, 0, 1, 0),
            (1, 1, 0, 1),
            (1, 2, 1, 1),
        ),
    )
    ok_ref, reason = IM.check_bisim_frontier_ref(frontier)
    assert ok_ref, f"Carry-save frontier failed ref check: {reason}"

    prog_w = IM.assemble_im_bisim_checker(enforce_c0=True, swap_mode=False)
    inp_w = IM.encode_bisim_frontier(frontier)
    st_chk, steps_chk = S.silvm_exec(prog_w, inp_w, S.make_initial_state(mem_words=(0,) * 80), 50_000)
    assert st_chk.status == S.STATUS_HALT_OK and st_chk.regs[0] == 1, f"IMBISIM1 SilVM failed: {st_chk}"

    sb = B.SlabBuilder()
    _pr = L.ModAPrelude(sb, include_intz=False)
    prog_e = B.word_slice_lit(prog_w)
    inp_e = B.word_slice_lit(inp_w)
    st0_e = B.mk_vm_state(B.w64_lit(0), B.w64_lit(0), [B.w64_lit(0)] * 16, B.slice_zero(B.w64_lit(80)))
    spec_def = sb.add_import_def(
        B.arrow(B.word_slice(), B.arrow(B.w64(), B.sort_f(0))),
        B.lam(
            "inp",
            B.word_slice(),
            lambda inp: B.lam(
                "g",
                B.w64(),
                lambda g: (
                    lambda sf: L.and_f(
                        B.idf(B.w64(), B.vm_status(sf), B.w64_lit(1)),
                        B.idf(B.w64(), B.vm_reg(0, sf), B.w64_lit(1)),
                    )
                )(B.silvm_exec(prog_e, inp, st0_e, g)),
            ),
        ),
    )
    sf = B.silvm_exec(prog_e, inp_e, st0_e, B.w64_lit(50_000))
    sb.add_thm(
        B.app(B.const(spec_def), inp_e, B.w64_lit(50_000)),
        L.pair_f(
            B.idf(B.w64(), B.vm_status(sf), B.w64_lit(1)),
            B.idf(B.w64(), B.vm_reg(0, sf), B.w64_lit(1)),
            B.refl_f(B.w64(), B.w64_lit(1)),
            B.refl_f(B.w64(), B.w64_lit(1)),
        ),
        name="im_cocegis_2adic_carry_save_bisim",
    )
    built = sb.build()
    sp = out_dir.joinpath("im_cocegis_2adic_carry_save.slab")
    sp.write_bytes(built.slab_bytes)
    ccx = WH.verify_opposite_ccx(sp)
    return {
        "name": "im_cocegis_2adic_carry_save",
        "slab_path": str(sp),
        "merkle_root": built.content_merkle_root.hex(),
        "r_n": ccx["r_n"],
        "units": ccx["units"],
        "vm_steps": ccx["vm_steps"],
        "zone_a_bytes": built.zone_a_len,
        "states": len(frontier.carries),
        "transitions": len(frontier.transitions),
        "theorems": ["im_cocegis_2adic_carry_save_bisim"],
    }


def build_all_promoted_carry_theorems(out_dir: Path = HUNT_B_OUT_DIR) -> Dict[str, Any]:
    s1 = build_w64_carry_free_theorems_slab(out_dir)
    s2 = build_nat_quadric_frob_theorems_slab(out_dir)
    s3 = build_im_carry_save_bisim_slab(out_dir)
    print(
        f"[B2-PROMOTE] PASS 12 universal/coinductive Ring-2 C99==Rust theorems across 3 slabs: "
        f"w64={s1['units']} items ({s1['r_n'][:16]}..), "
        f"nat={s2['units']} items ({s2['r_n'][:16]}..), "
        f"im={s3['units']} item ({s3['r_n'][:16]}..)"
    )
    return {
        "total_theorems": s1["units"] + s2["units"] + s3["units"],
        "slabs": [s1, s2, s3],
    }


if __name__ == "__main__":
    build_all_promoted_carry_theorems()
