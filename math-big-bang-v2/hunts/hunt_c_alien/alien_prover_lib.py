"""Universal Infinite-Theorem Prover Combinators for Hunt C (`[VERIFIED_TRUE_ALIEN]`).

Builds 100% closed, non-vacuous Module-A (`caps = 0`, `axiom_mask = 0x0000`) and
Module-B Cubical (`caps = 1`, `axiom_mask = 0x0000`) `.slab` proof slabs directly
from discovered `[VERIFIED_TRUE_ALIEN]` finite structures, and verifies every slab
on opposite L3 CCXs (`C99 == Rust` bit-exact `R_N` parity with fresh 128-bit CSPRNG
nonce, `0` dead `WORD_SLICE_LIT`s, `0` undischarged `OP_PI(dom=OP_PI)` hypotheses).

HARD CERT-PLANE LAWS:
  * Strictly ZERO floats, ZERO `/`, ZERO dynamic `**`, ZERO `eval`/`getattr`.
  * NEVER imports `atlas.posthoc_tags`, `proposers.train`, or `tests.oracles`.
  * Pure silicon: every theorem is checked by dual-vendor opposite-CCX verifiers.
"""

from __future__ import annotations

import ctypes
import os
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Sequence, Set, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from units.cubical import builder_cubical as C  # noqa: E402
from units.cubical import cubical_goldens as CG  # noqa: E402

B = C.B
M = C.M
MC = C.MC

Expr = C.Expr
ImportHandle = C.ImportHandle

C99_MOD_A_BIN: Path = Path(r"E:\math-big-bang-v2\bin\c99\siv3_check_gcc_o2.exe")
RUST_MOD_A_BIN: Path = Path(r"E:\math-big-bang-v2\cargo-target\release\siv3.exe")
C99_MOD_B_BIN: Path = Path(r"E:\math-big-bang-v2\bin\c99_b\siv3_cubical_gcc_o2.exe")
RUST_MOD_B_BIN: Path = Path(r"E:\math-big-bang-v2\cargo-target-cubical\release\siv3-cubical.exe")

MASK32: int = (1 << 32) - 1
MASK64: int = (1 << 64) - 1

BIT2_TY: Expr = B.prod(B.bool_t(), B.bool_t())
BIT3_TY: Expr = B.prod(B.bool_t(), BIT2_TY)


def lam_const(dom: Expr, body: Expr) -> Expr:
    return B.lam("_", dom, lambda _: body)


def bool_if(res_ty: Expr, on_false: Expr, on_true: Expr, b: Expr) -> Expr:
    return B.bool_rec(lam_const(B.bool_t(), res_ty), on_false, on_true, b)


def bool_not(b: Expr) -> Expr:
    return bool_if(B.bool_t(), B.true_v(), B.false_v(), b)


def bool_and(a: Expr, b: Expr) -> Expr:
    return bool_if(B.bool_t(), B.false_v(), b, a)


def bool_xor(a: Expr, b: Expr) -> Expr:
    return bool_if(B.bool_t(), b, bool_not(b), a)


def bool_eq(a: Expr, b: Expr) -> Expr:
    return bool_if(B.bool_t(), bool_not(b), b, a)


class MiniModAPrelude:
    """Minimal 7-import Module-A prelude (`d_transport`, `d_trans`, `d_cong`, Bool neq, `nat_add`, `w64_of_nat`)."""

    def __init__(self, sb: Any) -> None:
        self.sb = sb
        self.d_transport = sb.add_import_def(
            B.pi(
                "A",
                B.sort_f(0),
                lambda a: B.pi(
                    "P",
                    B.arrow(a, B.sort_f(0)),
                    lambda p: B.pis(
                        [("x", a), ("y", a)],
                        lambda x, y: B.arrow(B.idf(a, x, y), B.arrow(B.app(p, x), B.app(p, y))),
                    ),
                ),
            ),
            B.lam(
                "A",
                B.sort_f(0),
                lambda a: B.lam(
                    "P",
                    B.arrow(a, B.sort_f(0)),
                    lambda p: B.lams(
                        [("x", a), ("y", a)],
                        lambda x, y: B.lam(
                            "eq",
                            B.idf(a, x, y),
                            lambda eq: B.lam(
                                "px",
                                B.app(p, x),
                                lambda px: B.j_f(
                                    a,
                                    x,
                                    B.lam("yv", a, lambda yv: lam_const(B.idf(a, x, yv), B.app(p, yv))),
                                    px,
                                    y,
                                    eq,
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        self.d_trans = sb.add_import_def(
            B.pi(
                "A",
                B.sort_f(0),
                lambda a: B.pis(
                    [("x", a), ("y", a), ("z", a)],
                    lambda x, y, z: B.arrow(B.idf(a, x, y), B.arrow(B.idf(a, y, z), B.idf(a, x, z))),
                ),
            ),
            B.lam(
                "A",
                B.sort_f(0),
                lambda a: B.lams(
                    [("x", a), ("y", a), ("z", a)],
                    lambda x, y, z: B.lam(
                        "p",
                        B.idf(a, x, y),
                        lambda p: B.lam(
                            "q",
                            B.idf(a, y, z),
                            lambda q: B.j_f(
                                a,
                                y,
                                B.lam("zv", a, lambda zv: lam_const(B.idf(a, y, zv), B.idf(a, x, zv))),
                                p,
                                z,
                                q,
                            ),
                        ),
                    ),
                ),
            ),
        )
        self.d_cong = sb.add_import_def(
            B.pis(
                [("A", B.sort_f(0)), ("B", B.sort_f(0))],
                lambda a, b: B.pi(
                    "f",
                    B.arrow(a, b),
                    lambda f: B.pis(
                        [("x", a), ("y", a)],
                        lambda x, y: B.arrow(B.idf(a, x, y), B.idf(b, B.app(f, x), B.app(f, y))),
                    ),
                ),
            ),
            B.lams(
                [("A", B.sort_f(0)), ("B", B.sort_f(0))],
                lambda a, b: B.lam(
                    "f",
                    B.arrow(a, b),
                    lambda f: B.lams(
                        [("x", a), ("y", a)],
                        lambda x, y: B.lam(
                            "p",
                            B.idf(a, x, y),
                            lambda p: B.j_f(
                                a,
                                x,
                                B.lam("yv", a, lambda yv: lam_const(B.idf(a, x, yv), B.idf(b, B.app(f, x), B.app(f, yv)))),
                                B.refl_f(b, B.app(f, x)),
                                y,
                                p,
                            ),
                        ),
                    ),
                ),
            ),
        )
        self.d_true_ne_false = sb.add_import_def(
            B.arrow(B.idf(B.bool_t(), B.true_v(), B.false_v()), B.empty()),
            B.lam(
                "h",
                B.idf(B.bool_t(), B.true_v(), B.false_v()),
                lambda h: B.app(
                    B.const(self.d_transport),
                    B.bool_t(),
                    B.lam("b", B.bool_t(), lambda b: bool_if(B.sort_f(0), B.empty(), B.unit(), b)),
                    B.true_v(),
                    B.false_v(),
                    h,
                    B.tt(),
                ),
            ),
        )
        self.d_false_ne_true = sb.add_import_def(
            B.arrow(B.idf(B.bool_t(), B.false_v(), B.true_v()), B.empty()),
            B.lam(
                "h",
                B.idf(B.bool_t(), B.false_v(), B.true_v()),
                lambda h: B.app(
                    B.const(self.d_transport),
                    B.bool_t(),
                    B.lam("b", B.bool_t(), lambda b: bool_if(B.sort_f(0), B.unit(), B.empty(), b)),
                    B.false_v(),
                    B.true_v(),
                    h,
                    B.tt(),
                ),
            ),
        )
        self.nat_add = sb.add_import_def(
            B.arrow(B.nat(), B.arrow(B.nat(), B.nat())),
            B.lam(
                "a",
                B.nat(),
                lambda a: B.lam(
                    "b",
                    B.nat(),
                    lambda b: B.nat_rec(
                        lam_const(B.nat(), B.nat()),
                        b,
                        B.lam("_", B.nat(), lambda _: B.lam("acc", B.nat(), lambda acc: B.succ(acc))),
                        a,
                    ),
                ),
            ),
        )
        self.w64_of_nat = sb.add_import_def(
            B.arrow(B.nat(), B.w64()),
            B.lam(
                "n",
                B.nat(),
                lambda n: B.nat_rec(
                    lam_const(B.nat(), B.w64()),
                    B.w64_lit(0),
                    B.lam(
                        "_",
                        B.nat(),
                        lambda _: B.lam("acc", B.w64(), lambda acc: B.w64_add_lo(acc, B.w64_lit(1), B.w64_lit(0))),
                    ),
                    n,
                ),
            ),
        )

    def trans(self, ty: Expr, x: Expr, y: Expr, z: Expr, p: Expr, q: Expr) -> Expr:
        return B.app(B.const(self.d_trans), ty, x, y, z, p, q)

    def cong(self, ty_a: Expr, ty_b: Expr, fn: Expr, x: Expr, y: Expr, p: Expr) -> Expr:
        return B.app(B.const(self.d_cong), ty_a, ty_b, fn, x, y, p)

    def true_ne_false(self, h: Expr) -> Expr:
        return B.app(B.const(self.d_true_ne_false), h)

    def false_ne_true(self, h: Expr) -> Expr:
        return B.app(B.const(self.d_false_ne_true), h)

    def add(self, a: Expr, b: Expr) -> Expr:
        return B.app(B.const(self.nat_add), a, b)

    def w64_nat(self, n: Expr) -> Expr:
        return B.app(B.const(self.w64_of_nat), n)


# ---------------------------------------------------------------------------
# Opposite-CCX Verification & Anti-Vacuity Structural Slab Auditor
# ---------------------------------------------------------------------------

def _discover_l3_ccx_masks() -> Tuple[int, int]:
    n_cpu = os.cpu_count() or 2
    if n_cpu >= 16:
        return (0x00FF, 0xFF00)
    half = max(1, n_cpu >> 1)
    m0 = (1 << half) - 1
    m1 = ((1 << n_cpu) - 1) ^ m0
    if m1 == 0:
        m1 = m0
    return (m0, m1)


def audit_built_slab(
    built: Any,
    items_raw: Sequence[Any],
    *,
    expected_caps: int,
) -> Dict[str, Any]:
    """Audit compiled DAGs for zero axioms, zero dead `WORD_SLICE_LIT`s, and zero free `OP_PI(dom=OP_PI)`."""
    dead_slices = 0
    free_pi_hyp_items = 0
    nonzero_axiom_items = 0
    caps_mismatch_items = 0
    item_summaries: List[Dict[str, Any]] = []
    empty_inline_ref = M.TermRef.inline_prim(M.OPCODE_TO_INLINE_PRIM[M.OP_EMPTY])

    for idx, (minfo, mspec) in enumerate(zip(built.items, items_raw)):
        if mspec.axiom_mask != 0:
            nonzero_axiom_items += 1
        if mspec.caps != expected_caps:
            caps_mismatch_items += 1

        nodes = mspec.nodes
        reachable: Set[int] = set()
        stack: List[int] = [mspec.type_root, mspec.body_root]
        while stack:
            cur = stack.pop()
            if cur in reachable or not (0 <= cur < len(nodes)):
                continue
            reachable.add(cur)
            for ch in nodes[cur].children:
                if ch.tag == M.REF_LOCAL:
                    stack.append(ch.val)

        for ni, nd in enumerate(nodes):
            if nd.op == M.OP_WORD_SLICE_LIT and ni not in reachable:
                dead_slices += 1

        has_free_prop_hyp = False
        cur_idx = mspec.type_root
        while 0 <= cur_idx < len(nodes) and nodes[cur_idx].op == M.OP_PI:
            dom_ref = nodes[cur_idx].children[0]
            cod_ref = nodes[cur_idx].children[1]
            if dom_ref.tag == M.REF_LOCAL:
                d_idx = dom_ref.val
                d_op = nodes[d_idx].op
                is_refutation = (cod_ref == empty_inline_ref) or (
                    cod_ref.tag == M.REF_LOCAL and nodes[cod_ref.val].op == M.OP_EMPTY
                )
                if d_op == M.OP_PI:
                    inner = d_idx
                    while 0 <= inner < len(nodes) and nodes[inner].op == M.OP_PI:
                        ic = nodes[inner].children[1]
                        if ic.tag == M.REF_LOCAL:
                            inner = ic.val
                        else:
                            inner = -1
                            break
                    if 0 <= inner < len(nodes) and nodes[inner].op in (M.OP_IDF, M.OP_EQS, MC.OP_PATH):
                        has_free_prop_hyp = True
                elif d_op in (M.OP_IDF, M.OP_EQS, MC.OP_PATH) and not is_refutation:
                    has_free_prop_hyp = True
            if cod_ref.tag == M.REF_LOCAL:
                cur_idx = cod_ref.val
            else:
                break

        if has_free_prop_hyp:
            free_pi_hyp_items += 1

        item_summaries.append(
            {
                "item_idx": idx,
                "name": minfo.name,
                "claim_cid": minfo.cid.hex(),
                "proof_cid": minfo.proof_cid.hex() if minfo.proof_cid is not None else "",
                "node_count": minfo.node_count,
                "caps": mspec.caps,
                "axiom_mask": mspec.axiom_mask,
                "has_free_prop_hyp": has_free_prop_hyp,
            }
        )

    return {
        "ok": (
            dead_slices == 0
            and free_pi_hyp_items == 0
            and nonzero_axiom_items == 0
            and caps_mismatch_items == 0
        ),
        "dead_slices": dead_slices,
        "free_prop_hyp_items": free_pi_hyp_items,
        "nonzero_axiom_items": nonzero_axiom_items,
        "caps_mismatch_items": caps_mismatch_items,
        "units": item_summaries,
    }


def verify_slab_opposite_ccx(slab_path: Path, *, module: str) -> Dict[str, Any]:
    """Verify `.slab` on opposite L3 CCXs with fresh 128-bit CSPRNG nonce (`C99 == Rust`)."""
    assert module in ("A", "B")
    c99_bin = C99_MOD_A_BIN if module == "A" else C99_MOD_B_BIN
    rust_bin = RUST_MOD_A_BIN if module == "A" else RUST_MOD_B_BIN
    nonce = os.urandom(16).hex()
    ccx0, ccx1 = _discover_l3_ccx_masks()
    k32 = ctypes.windll.kernel32 if os.name == "nt" else None

    def _launch(binary: Path, mask: int, pass_ccx_flag: bool) -> subprocess.Popen[str]:
        cmd = [str(binary), "verify", str(slab_path), "--nonce", nonce]
        if pass_ccx_flag:
            cmd.extend(["--ccx", f"0x{mask:04x}"])
        p = subprocess.Popen(
            cmd,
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
    pa = _launch(c99_bin, ccx0, pass_ccx_flag=False)
    pb = _launch(rust_bin, ccx1, pass_ccx_flag=(module == "B"))
    out_a, err_a = pa.communicate(timeout=240)
    out_b, err_b = pb.communicate(timeout=240)
    wall_ns = time.perf_counter_ns() - t0
    sa = out_a.strip()
    sb = out_b.strip()
    ok = pa.returncode == 0 and pb.returncode == 0 and sa == sb and sa.startswith("OK ")
    assert ok, (
        f"Opposite-CCX Module-{module} parity failed for {slab_path.name}: "
        f"C99=({pa.returncode}, {sa!r}, {err_a!r}) Rust=({pb.returncode}, {sb!r}, {err_b!r})"
    )
    parts = sa.split()
    raw_bytes = slab_path.read_bytes()
    return {
        "file": slab_path.name,
        "slab_path": str(slab_path),
        "module": module,
        "slab_bytes": len(raw_bytes),
        "slab_blake3": M.blake3_hash(raw_bytes).hex(),
        "nonce": nonce,
        "ccx_c99": f"0x{ccx0:04x}",
        "ccx_rust": f"0x{ccx1:04x}",
        "c99_bin": c99_bin.name,
        "rust_bin": rust_bin.name,
        "r_n": parts[1],
        "item_count": int(parts[2]),
        "vm_steps": int(parts[3]),
        "parity_exact": True,
        "wall_ns": wall_ns,
    }


# ---------------------------------------------------------------------------
# Bit2 / Bit3 / Packed-24b Word64 Encodings & Exhaustive Eliminators
# ---------------------------------------------------------------------------

def bool_lit(v: int) -> Expr:
    return B.true_v() if (v & 1) else B.false_v()


def bit2_lit(v: int) -> Expr:
    return B.pair(BIT2_TY, bool_lit(v & 1), bool_lit((v >> 1) & 1))


def bit3_lit(v: int) -> Expr:
    return B.pair(BIT3_TY, bool_lit(v & 1), bit2_lit((v >> 1) & 3))


def bit2_rec(motive_fn: Callable[[Expr], Expr], branches_4: Sequence[Expr], x: Expr) -> Expr:
    assert len(branches_4) == 4
    b0 = B.fst(x)
    b1 = B.snd(x)

    def _on_b0(b0_val: int) -> Expr:
        b0_e = bool_lit(b0_val)
        mot1 = B.lam("b1", B.bool_t(), lambda bb1: motive_fn(B.pair(BIT2_TY, b0_e, bb1)))
        return B.bool_rec(mot1, branches_4[b0_val], branches_4[b0_val + 2], b1)

    mot0 = B.lam("b0", B.bool_t(), lambda bb0: motive_fn(B.pair(BIT2_TY, bb0, b1)))
    return B.bool_rec(mot0, _on_b0(0), _on_b0(1), b0)


def bit3_rec(motive_fn: Callable[[Expr], Expr], branches_8: Sequence[Expr], x: Expr) -> Expr:
    assert len(branches_8) == 8
    b0 = B.fst(x)
    b1 = B.fst(B.snd(x))
    b2 = B.snd(B.snd(x))

    def _on_b0_b1(v0: int, v1: int) -> Expr:
        e0 = bool_lit(v0)
        e1 = bool_lit(v1)
        mot2 = B.lam("b2", B.bool_t(), lambda bb2: motive_fn(B.pair(BIT3_TY, e0, B.pair(BIT2_TY, e1, bb2))))
        return B.bool_rec(mot2, branches_8[v0 + 2 * v1], branches_8[v0 + 2 * v1 + 4], b2)

    def _on_b0(v0: int) -> Expr:
        e0 = bool_lit(v0)
        mot1 = B.lam("b1", B.bool_t(), lambda bb1: motive_fn(B.pair(BIT3_TY, e0, B.pair(BIT2_TY, bb1, b2))))
        return B.bool_rec(mot1, _on_b0_b1(v0, 0), _on_b0_b1(v0, 1), b1)

    mot0 = B.lam("b0", B.bool_t(), lambda bb0: motive_fn(B.pair(BIT3_TY, bb0, B.pair(BIT2_TY, b1, b2))))
    return B.bool_rec(mot0, _on_b0(0), _on_b0(1), b0)


def bit3_lookup(res_ty: Expr, vals_8: Sequence[Expr], x: Expr) -> Expr:
    return bit3_rec(lambda _: res_ty, vals_8, x)


def bit3_fn_from_table(tbl8: Sequence[int]) -> Expr:
    assert len(tbl8) == 8
    return B.lam("x", BIT3_TY, lambda x: bit3_lookup(BIT3_TY, [bit3_lit(int(v)) for v in tbl8], x))


def bit3_to_w64_fn() -> Expr:
    return B.lam(
        "x",
        BIT3_TY,
        lambda x: B.w64_or(
            bool_if(B.w64(), B.w64_lit(0), B.w64_lit(1), B.fst(x)),
            B.w64_or(
                bool_if(B.w64(), B.w64_lit(0), B.w64_lit(2), B.fst(B.snd(x))),
                bool_if(B.w64(), B.w64_lit(0), B.w64_lit(4), B.snd(B.snd(x))),
            ),
        ),
    )


def w64_to_bit3_fn() -> Expr:
    return B.lam(
        "w",
        B.w64(),
        lambda w: B.pair(
            BIT3_TY,
            B.w64_eq(B.w64_and(w, B.w64_lit(1)), B.w64_lit(1)),
            B.pair(
                BIT2_TY,
                B.w64_eq(B.w64_and(B.w64_shr(w, B.w64_lit(1)), B.w64_lit(1)), B.w64_lit(1)),
                B.w64_eq(B.w64_and(B.w64_shr(w, B.w64_lit(2)), B.w64_lit(1)), B.w64_lit(1)),
            ),
        ),
    )


def packed_w64_fn_from_table8(tbl8: Sequence[int]) -> Expr:
    assert len(tbl8) == 8
    packed = 0
    for i, v in enumerate(tbl8):
        packed |= (int(v) & 7) << (3 * i)
    return B.lam(
        "w",
        B.w64(),
        lambda w: B.w64_and(
            B.w64_shr(B.w64_lit(packed), B.w64_mul_lo(w, B.w64_lit(3))),
            B.w64_lit(7),
        ),
    )


def bit3_popcount_nat_fn() -> Expr:
    return B.lam("x", BIT3_TY, lambda x: bit3_lookup(B.nat(), [B.nat_lit(v.bit_count()) for v in range(8)], x))


def bit3_popcount_b2_fn() -> Expr:
    return B.lam("x", BIT3_TY, lambda x: bit3_lookup(BIT2_TY, [bit2_lit(v.bit_count()) for v in range(8)], x))


def _find_non_affine_witness_3bit(tbl8: Sequence[int]) -> Optional[Tuple[int, int]]:
    f0 = int(tbl8[0])
    for a in range(1, 8):
        for b in range(a + 1, 8):
            if (int(tbl8[a ^ b]) ^ f0) != (int(tbl8[a]) ^ int(tbl8[b])):
                return (a, b)
    return None


def _perm_order(tbl8: Sequence[int]) -> int:
    if sorted(int(v) for v in tbl8) != list(range(8)):
        return 0
    cur = list(range(8))
    for k in range(1, 100):
        cur = [int(tbl8[v]) for v in cur]
        if cur == list(range(8)):
            return k
    return 0


def _perm_inverse(tbl8: Sequence[int]) -> Tuple[int, ...]:
    assert sorted(int(v) for v in tbl8) == list(range(8))
    inv = [0] * 8
    for i, v in enumerate(tbl8):
        inv[int(v)] = i
    return tuple(inv)


# ---------------------------------------------------------------------------
# Family 1 (Module A, caps=0): 2D Space-Time Universal CA Mass Conservation
# ---------------------------------------------------------------------------

def build_mod_a_ca_mass_conservation(
    tbl8: Sequence[int],
    slab_name: str,
    out_path: Path,
) -> Dict[str, Any]:
    """Prove `∀ (t : Nat) (cfg : Nat -> Word64) (n : Nat), total_mass t cfg n = total_mass 0 cfg n` + non-affinity!"""
    assert len(tbl8) == 8
    for v in range(8):
        assert int(tbl8[v]).bit_count() == v.bit_count()

    sb = B.SlabBuilder()
    pre = MiniModAPrelude(sb)
    cfg_ty = B.arrow(B.nat(), B.w64())

    imp_to_w = sb.add_import_def(B.arrow(BIT3_TY, B.w64()), bit3_to_w64_fn())
    imp_w_to_b3 = sb.add_import_def(B.arrow(B.w64(), BIT3_TY), w64_to_bit3_fn())
    imp_fp = sb.add_import_def(B.arrow(B.w64(), B.w64()), packed_w64_fn_from_table8(tbl8))
    imp_f = sb.add_import_def(
        B.arrow(B.w64(), B.w64()),
        B.lam("w", B.w64(), lambda w: B.app(B.const(imp_fp), B.app(B.const(imp_to_w), B.app(B.const(imp_w_to_b3), w)))),
    )
    imp_pop3 = sb.add_import_def(B.arrow(BIT3_TY, B.nat()), bit3_popcount_nat_fn())
    imp_pop = sb.add_import_def(
        B.arrow(B.w64(), B.nat()),
        B.lam("w", B.w64(), lambda w: B.app(B.const(imp_pop3), B.app(B.const(imp_w_to_b3), w))),
    )
    imp_pop_b3 = sb.add_import_def(
        B.pi("x", BIT3_TY, lambda x: B.idf(B.nat(), B.app(B.const(imp_pop), B.app(B.const(imp_fp), B.app(B.const(imp_to_w), x))), B.app(B.const(imp_pop3), x))),
        B.lam(
            "x",
            BIT3_TY,
            lambda x: bit3_rec(
                lambda xv: B.idf(B.nat(), B.app(B.const(imp_pop), B.app(B.const(imp_fp), B.app(B.const(imp_to_w), xv))), B.app(B.const(imp_pop3), xv)),
                [B.refl_f(B.nat(), B.nat_lit(v.bit_count())) for v in range(8)],
                x,
            ),
        ),
    )
    imp_pop_w = sb.add_import_def(
        B.pi("w", B.w64(), lambda w: B.idf(B.nat(), B.app(B.const(imp_pop), B.app(B.const(imp_f), w)), B.app(B.const(imp_pop), w))),
        B.lam("w", B.w64(), lambda w: B.app(B.const(imp_pop_b3), B.app(B.const(imp_w_to_b3), w))),
    )
    imp_iter_w = sb.add_import_def(
        B.arrow(B.nat(), B.arrow(B.w64(), B.w64())),
        B.lam(
            "t",
            B.nat(),
            lambda t: B.lam(
                "w",
                B.w64(),
                lambda w: B.nat_rec(
                    lam_const(B.nat(), B.w64()),
                    w,
                    B.lam("_", B.nat(), lambda _: B.lam("acc", B.w64(), lambda acc: B.app(B.const(imp_f), acc))),
                    t,
                ),
            ),
        ),
    )
    imp_pop_iter = sb.add_import_def(
        B.pi("t", B.nat(), lambda t: B.pi("w", B.w64(), lambda w: B.idf(B.nat(), B.app(B.const(imp_pop), B.app(B.const(imp_iter_w), t, w)), B.app(B.const(imp_pop), w)))),
        B.lam(
            "t",
            B.nat(),
            lambda t: B.lam(
                "w",
                B.w64(),
                lambda w: B.nat_rec(
                    B.lam("k", B.nat(), lambda k: B.idf(B.nat(), B.app(B.const(imp_pop), B.app(B.const(imp_iter_w), k, w)), B.app(B.const(imp_pop), w))),
                    B.refl_f(B.nat(), B.app(B.const(imp_pop), w)),
                    B.lam(
                        "k",
                        B.nat(),
                        lambda k: B.lam(
                            "ih",
                            B.idf(B.nat(), B.app(B.const(imp_pop), B.app(B.const(imp_iter_w), k, w)), B.app(B.const(imp_pop), w)),
                            lambda ih: pre.trans(
                                B.nat(),
                                B.app(B.const(imp_pop), B.app(B.const(imp_f), B.app(B.const(imp_iter_w), k, w))),
                                B.app(B.const(imp_pop), B.app(B.const(imp_iter_w), k, w)),
                                B.app(B.const(imp_pop), w),
                                B.app(B.const(imp_pop_w), B.app(B.const(imp_iter_w), k, w)),
                                ih,
                            ),
                        ),
                    ),
                    t,
                ),
            ),
        ),
    )
    imp_mass_t = sb.add_import_def(
        B.arrow(B.nat(), B.arrow(cfg_ty, B.arrow(B.nat(), B.nat()))),
        B.lam(
            "t",
            B.nat(),
            lambda t: B.lam(
                "cfg",
                cfg_ty,
                lambda cfg: B.lam(
                    "n",
                    B.nat(),
                    lambda n: B.nat_rec(
                        lam_const(B.nat(), B.nat()),
                        B.zero(),
                        B.lam(
                            "k",
                            B.nat(),
                            lambda k: B.lam(
                                "acc",
                                B.nat(),
                                lambda acc: pre.add(B.app(B.const(imp_pop), B.app(B.const(imp_iter_w), t, B.app(cfg, k))), acc),
                            ),
                        ),
                        n,
                    ),
                ),
            ),
        ),
    )

    # Item 0: Local arbitrary-time single-cell conservation `∀ t w, pop (iter t w) = pop w`
    sb.add_thm(
        B.pi("t", B.nat(), lambda t: B.pi("w", B.w64(), lambda w: B.idf(B.nat(), B.app(B.const(imp_pop), B.app(B.const(imp_iter_w), t, w)), B.app(B.const(imp_pop), w)))),
        B.const(imp_pop_iter),
        name=f"{slab_name}_cell_forall_t_mass_conservation",
    )

    # Item 1: Full 2D space-time infinite-lattice conservation `∀ t cfg n, total_mass t cfg n = total_mass 0 cfg n`
    sb.add_thm(
        B.pi(
            "t",
            B.nat(),
            lambda t: B.pi(
                "cfg",
                cfg_ty,
                lambda cfg: B.pi(
                    "n",
                    B.nat(),
                    lambda n: B.idf(
                        B.nat(),
                        B.app(B.const(imp_mass_t), t, cfg, n),
                        B.app(B.const(imp_mass_t), B.zero(), cfg, n),
                    ),
                ),
            ),
        ),
        B.lam(
            "t",
            B.nat(),
            lambda t: B.lam(
                "cfg",
                cfg_ty,
                lambda cfg: B.lam(
                    "n",
                    B.nat(),
                    lambda n: B.nat_rec(
                        B.lam("m", B.nat(), lambda m: B.idf(B.nat(), B.app(B.const(imp_mass_t), t, cfg, m), B.app(B.const(imp_mass_t), B.zero(), cfg, m))),
                        B.refl_f(B.nat(), B.zero()),
                        B.lam(
                            "k",
                            B.nat(),
                            lambda k: B.lam(
                                "ih",
                                B.idf(B.nat(), B.app(B.const(imp_mass_t), t, cfg, k), B.app(B.const(imp_mass_t), B.zero(), cfg, k)),
                                lambda ih: pre.trans(
                                    B.nat(),
                                    pre.add(B.app(B.const(imp_pop), B.app(B.const(imp_iter_w), t, B.app(cfg, k))), B.app(B.const(imp_mass_t), t, cfg, k)),
                                    pre.add(B.app(B.const(imp_pop), B.app(cfg, k)), B.app(B.const(imp_mass_t), t, cfg, k)),
                                    pre.add(B.app(B.const(imp_pop), B.app(cfg, k)), B.app(B.const(imp_mass_t), B.zero(), cfg, k)),
                                    pre.cong(
                                        B.nat(),
                                        B.nat(),
                                        B.lam("a", B.nat(), lambda a: pre.add(a, B.app(B.const(imp_mass_t), t, cfg, k))),
                                        B.app(B.const(imp_pop), B.app(B.const(imp_iter_w), t, B.app(cfg, k))),
                                        B.app(B.const(imp_pop), B.app(cfg, k)),
                                        B.app(B.const(imp_pop_iter), t, B.app(cfg, k)),
                                    ),
                                    pre.cong(
                                        B.nat(),
                                        B.nat(),
                                        B.lam("b", B.nat(), lambda b: pre.add(B.app(B.const(imp_pop), B.app(cfg, k)), b)),
                                        B.app(B.const(imp_mass_t), t, cfg, k),
                                        B.app(B.const(imp_mass_t), B.zero(), cfg, k),
                                        ih,
                                    ),
                                ),
                            ),
                        ),
                        n,
                    ),
                ),
            ),
        ),
        name=f"{slab_name}_spacetime_2d_mass_conservation",
    )

    # Item 2: Constructive non-affinity witness over GF(2)^3
    na_wit = _find_non_affine_witness_3bit(tbl8)
    if na_wit is not None:
        a_w, b_w = na_wit
        lhs = B.w64_xor(B.app(B.const(imp_fp), B.w64_lit(a_w ^ b_w)), B.app(B.const(imp_fp), B.w64_lit(0)))
        rhs = B.w64_xor(B.app(B.const(imp_fp), B.w64_lit(a_w)), B.app(B.const(imp_fp), B.w64_lit(b_w)))
        sb.add_thm(
            B.arrow(B.idf(B.w64(), lhs, rhs), B.empty()),
            B.lam(
                "h",
                B.idf(B.w64(), lhs, rhs),
                lambda h: pre.false_ne_true(
                    pre.cong(B.w64(), B.bool_t(), B.lam("z", B.w64(), lambda z: B.w64_eq(z, rhs)), lhs, rhs, h)
                ),
            ),
            name=f"{slab_name}_non_affine_gf2_witness",
        )

    built = sb.build()
    audit = audit_built_slab(built, sb._items, expected_caps=0)
    assert audit["ok"], f"Audit failed for {slab_name}: {audit}"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_bytes(built.slab_bytes)
    par = verify_slab_opposite_ccx(out_path, module="A")
    return {
        "theorem_id": slab_name,
        "family": "MOD_A_CA_SPACETIME_MASS_CONSERVATION",
        "table": [int(v) for v in tbl8],
        "non_affine_witness": list(na_wit) if na_wit is not None else None,
        "merkle_root": built.content_merkle_root.hex(),
        "audit": audit,
        "verification": par,
    }


# ---------------------------------------------------------------------------
# Family 2 (Module A, caps=0): Universal Order-d Iteration Periodicity
# ---------------------------------------------------------------------------

def build_mod_a_order_d_periodicity(
    tbl8: Sequence[int],
    slab_name: str,
    out_path: Path,
) -> Dict[str, Any]:
    """Prove `∀ (n : Nat) (x : Bit3), iter_f (d * n) (to_w x) = to_w x` + exact order + non-affinity."""
    order_d = _perm_order(tbl8)
    assert order_d >= 2

    sb = B.SlabBuilder()
    pre = MiniModAPrelude(sb)
    imp_to_w = sb.add_import_def(B.arrow(BIT3_TY, B.w64()), bit3_to_w64_fn())
    imp_fw = sb.add_import_def(B.arrow(B.w64(), B.w64()), packed_w64_fn_from_table8(tbl8))

    def apply_d(w: Expr) -> Expr:
        cur = w
        for _ in range(order_d):
            cur = B.app(B.const(imp_fw), cur)
        return cur

    imp_iter = sb.add_import_def(
        B.arrow(B.nat(), B.arrow(B.w64(), B.w64())),
        B.lam(
            "k",
            B.nat(),
            lambda k: B.lam(
                "w",
                B.w64(),
                lambda w: B.nat_rec(
                    lam_const(B.nat(), B.w64()),
                    w,
                    B.lam("_", B.nat(), lambda _: B.lam("acc", B.w64(), lambda acc: B.app(B.const(imp_fw), acc))),
                    k,
                ),
            ),
        ),
    )

    def _succ_d(e: Expr) -> Expr:
        cur = e
        for _ in range(order_d):
            cur = B.succ(cur)
        return cur

    imp_mul_d = sb.add_import_def(
        B.arrow(B.nat(), B.nat()),
        B.lam(
            "n",
            B.nat(),
            lambda n: B.nat_rec(
                lam_const(B.nat(), B.nat()),
                B.zero(),
                B.lam("_", B.nat(), lambda _: B.lam("acc", B.nat(), _succ_d)),
                n,
            ),
        ),
    )

    imp_one_period = sb.add_import_def(
        B.pi("x", BIT3_TY, lambda x: B.idf(B.w64(), apply_d(B.app(B.const(imp_to_w), x)), B.app(B.const(imp_to_w), x))),
        B.lam(
            "x",
            BIT3_TY,
            lambda x: bit3_rec(
                lambda xv: B.idf(B.w64(), apply_d(B.app(B.const(imp_to_w), xv)), B.app(B.const(imp_to_w), xv)),
                [B.refl_f(B.w64(), B.w64_lit(v)) for v in range(8)],
                x,
            ),
        ),
    )

    sb.add_thm(
        B.pi("x", BIT3_TY, lambda x: B.idf(B.w64(), apply_d(B.app(B.const(imp_to_w), x)), B.app(B.const(imp_to_w), x))),
        B.const(imp_one_period),
        name=f"{slab_name}_order_{order_d}_closure",
    )

    def _iter_pf(n: Expr, x: Expr) -> Expr:
        wx = B.app(B.const(imp_to_w), x)
        mot = B.lam(
            "m",
            B.nat(),
            lambda m: B.idf(B.w64(), B.app(B.const(imp_iter), B.app(B.const(imp_mul_d), m), wx), wx),
        )
        base = B.refl_f(B.w64(), wx)
        step = B.lam(
            "m",
            B.nat(),
            lambda m: B.lam(
                "ih",
                B.app(mot, m),
                lambda ih: pre.trans(
                    B.w64(),
                    apply_d(B.app(B.const(imp_iter), B.app(B.const(imp_mul_d), m), wx)),
                    apply_d(wx),
                    wx,
                    pre.cong(
                        B.w64(),
                        B.w64(),
                        B.lam("y", B.w64(), apply_d),
                        B.app(B.const(imp_iter), B.app(B.const(imp_mul_d), m), wx),
                        wx,
                        ih,
                    ),
                    B.app(B.const(imp_one_period), x),
                ),
            ),
        )
        return B.nat_rec(mot, base, step, n)

    sb.add_thm(
        B.pi(
            "n",
            B.nat(),
            lambda n: B.pi(
                "x",
                BIT3_TY,
                lambda x: B.idf(B.w64(), B.app(B.const(imp_iter), B.app(B.const(imp_mul_d), n), B.app(B.const(imp_to_w), x)), B.app(B.const(imp_to_w), x)),
            ),
        ),
        B.lam("n", B.nat(), lambda n: B.lam("x", BIT3_TY, lambda x: _iter_pf(n, x))),
        name=f"{slab_name}_forall_n_order_{order_d}_periodicity",
    )

    for k_div in range(1, order_d):
        if order_d % k_div != 0:
            continue
        moved = -1
        for v in range(8):
            cur_v = v
            for _ in range(k_div):
                cur_v = int(tbl8[cur_v])
            if cur_v != v:
                moved = v
                break
        assert moved >= 0
        lhs_k = B.app(B.const(imp_iter), B.nat_lit(k_div), B.w64_lit(moved))
        rhs_k = B.w64_lit(moved)
        sb.add_thm(
            B.arrow(B.idf(B.w64(), lhs_k, rhs_k), B.empty()),
            B.lam(
                "h",
                B.idf(B.w64(), lhs_k, rhs_k),
                lambda h: pre.false_ne_true(
                    pre.cong(B.w64(), B.bool_t(), B.lam("z", B.w64(), lambda z: B.w64_eq(z, rhs_k)), lhs_k, rhs_k, h)
                ),
            ),
            name=f"{slab_name}_not_order_{k_div}_witness",
        )

    na_wit = _find_non_affine_witness_3bit(tbl8)
    if na_wit is not None:
        a_w, b_w = na_wit
        lhs = B.w64_xor(B.app(B.const(imp_fw), B.w64_lit(a_w ^ b_w)), B.app(B.const(imp_fw), B.w64_lit(0)))
        rhs = B.w64_xor(B.app(B.const(imp_fw), B.w64_lit(a_w)), B.app(B.const(imp_fw), B.w64_lit(b_w)))
        sb.add_thm(
            B.arrow(B.idf(B.w64(), lhs, rhs), B.empty()),
            B.lam(
                "h",
                B.idf(B.w64(), lhs, rhs),
                lambda h: pre.false_ne_true(
                    pre.cong(B.w64(), B.bool_t(), B.lam("z", B.w64(), lambda z: B.w64_eq(z, rhs)), lhs, rhs, h)
                ),
            ),
            name=f"{slab_name}_non_affine_gf2_witness",
        )

    built = sb.build()
    audit = audit_built_slab(built, sb._items, expected_caps=0)
    assert audit["ok"], f"Audit failed for {slab_name}: {audit}"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_bytes(built.slab_bytes)
    par = verify_slab_opposite_ccx(out_path, module="A")
    return {
        "theorem_id": slab_name,
        "family": "MOD_A_ORDER_D_ITERATION_PERIODICITY",
        "order_d": order_d,
        "table": [int(v) for v in tbl8],
        "non_affine_witness": list(na_wit) if na_wit is not None else None,
        "merkle_root": built.content_merkle_root.hex(),
        "audit": audit,
        "verification": par,
    }


# ---------------------------------------------------------------------------
# Family 3 (Module B Cubical, caps=1): Constructive `Equiv Bit3 Bit3`, `ua`, & S^1 Cover
# ---------------------------------------------------------------------------

def build_cubical_bit3_equiv_and_ua(
    tbl8: Sequence[int],
    slab_name: str,
    out_path: Path,
) -> Dict[str, Any]:
    """Prove constructive `Equiv Bit3 Bit3`, univalence path `ua`, `∀ x, transp ua x = f x`, & `S^1` monodromy!"""
    order_d = _perm_order(tbl8)
    assert order_d >= 2
    inv8 = _perm_inverse(tbl8)
    moved_x = next(v for v in range(8) if int(tbl8[v]) != v)

    sb = C.CubicalSlabBuilder(slab_caps=MC.CAP_CUBICAL_I, default_item_caps=MC.CAP_CUBICAL_I)
    imp_to_w = sb.add_import_def(B.arrow(BIT3_TY, B.w64()), bit3_to_w64_fn())
    imp_w_to_b3 = sb.add_import_def(B.arrow(B.w64(), BIT3_TY), w64_to_bit3_fn())
    imp_fp = sb.add_import_def(B.arrow(B.w64(), B.w64()), packed_w64_fn_from_table8(tbl8))
    imp_gp = sb.add_import_def(B.arrow(B.w64(), B.w64()), packed_w64_fn_from_table8(inv8))
    imp_f = sb.add_import_def(
        B.arrow(BIT3_TY, BIT3_TY),
        C.clam("x", BIT3_TY, lambda x: B.app(B.const(imp_w_to_b3), B.app(B.const(imp_fp), B.app(B.const(imp_to_w), x)))),
    )
    imp_g = sb.add_import_def(
        B.arrow(BIT3_TY, BIT3_TY),
        C.clam("x", BIT3_TY, lambda x: B.app(B.const(imp_w_to_b3), B.app(B.const(imp_gp), B.app(B.const(imp_to_w), x)))),
    )
    f_c = lambda x: B.app(B.const(imp_f), x)
    g_c = lambda x: B.app(B.const(imp_g), x)

    imp_fg = sb.add_import_def(
        C.cpi("x", BIT3_TY, lambda x: C.path_const(BIT3_TY, f_c(g_c(x)), x)),
        C.clam(
            "x",
            BIT3_TY,
            lambda x: bit3_rec(
                lambda xv: C.path_const(BIT3_TY, f_c(g_c(xv)), xv),
                [C.refl_path(BIT3_TY, bit3_lit(v)) for v in range(8)],
                x,
            ),
        ),
    )

    imp_fib_contrs: List[ImportHandle] = []
    for a_int in range(8):
        a_lit = bit3_lit(a_int)
        fty_a = C.fiber(BIT3_TY, BIT3_TY, B.const(imp_f), a_lit)
        ctr_a = B.pair(fty_a, bit3_lit(inv8[a_int]), C.refl_path(BIT3_TY, a_lit))
        br_imps: List[ImportHandle] = []
        for t_int in range(8):
            t_lit = bit3_lit(t_int)
            b_ty = C.cpi(
                "p",
                C.path_const(BIT3_TY, f_c(t_lit), a_lit),
                lambda p, fty_a=fty_a, ctr_a=ctr_a, t_lit=t_lit: C.path_const(fty_a, ctr_a, B.pair(fty_a, t_lit, p)),
            )
            b_bd = C.clam(
                "p",
                C.path_const(BIT3_TY, f_c(t_lit), a_lit),
                lambda p, fty_a=fty_a, a_lit=a_lit: C.plam(
                    "r",
                    fty_a,
                    lambda r: B.pair(
                        fty_a,
                        g_c(C.papp(p, C.irev(r))),
                        C.plam(
                            "k",
                            BIT3_TY,
                            lambda k: C.hcomp(
                                BIT3_TY,
                                C.for_(C.for_(C.feq0(k), C.feq1(k)), C.for_(C.feq0(r), C.feq1(r))),
                                "s",
                                lambda s: C.sys_(
                                    BIT3_TY,
                                    (
                                        (C.feq0(k), C.papp(B.app(B.const(imp_fg), C.papp(p, C.irev(r))), C.irev(s))),
                                        (C.feq1(k), a_lit),
                                        (C.feq0(r), a_lit),
                                        (C.feq1(r), C.papp(p, k)),
                                    ),
                                ),
                                C.papp(p, C.imax(C.irev(r), k)),
                            ),
                        ),
                    ),
                ),
            )
            br_imps.append(sb.add_import_def(b_ty, b_bd))
        mot_t = lambda tv, a_lit=a_lit, fty_a=fty_a, ctr_a=ctr_a: C.cpi(
            "p",
            C.path_const(BIT3_TY, f_c(tv), a_lit),
            lambda p: C.path_const(fty_a, ctr_a, B.pair(fty_a, tv, p)),
        )
        contr_body = B.pair(
            C.is_contr(fty_a),
            ctr_a,
            C.clam(
                "fib",
                fty_a,
                lambda fib, mot_t=mot_t, br_imps=br_imps: B.app(
                    bit3_rec(mot_t, [B.const(h) for h in br_imps], B.fst(fib)),
                    B.snd(fib),
                ),
            ),
        )
        imp_fib_contrs.append(sb.add_import_def(C.is_contr(fty_a), contr_body))

    imp_eqv = sb.add_import_def(
        C.equiv(BIT3_TY, BIT3_TY),
        B.pair(
            C.equiv(BIT3_TY, BIT3_TY),
            B.const(imp_f),
            C.clam(
                "a",
                BIT3_TY,
                lambda a: bit3_rec(
                    lambda av: C.is_contr(C.fiber(BIT3_TY, BIT3_TY, B.const(imp_f), av)),
                    [B.const(h) for h in imp_fib_contrs],
                    a,
                ),
            ),
        ),
    )
    imp_ua = sb.add_import_def(
        C.path_const(B.sort_f(0), BIT3_TY, BIT3_TY),
        C.ua(0, BIT3_TY, BIT3_TY, B.const(imp_eqv)),
    )

    # Item 0: Constructive HoTT Equivalence `Equiv Bit3 Bit3`
    sb.add_thm(C.equiv(BIT3_TY, BIT3_TY), B.const(imp_eqv), name=f"{slab_name}_cubical_equiv")

    # Item 1: Constructive Univalence transport computation `∀ x : Bit3, Path Bit3 (transp (i. ua @ i) f0 x) (f x)`
    sb.add_thm(
        C.cpi("x", BIT3_TY, lambda x: C.path_const(BIT3_TY, C.transp("i", lambda i: C.papp(B.const(imp_ua), i), C.f0(), x), f_c(x))),
        C.clam(
            "x",
            BIT3_TY,
            lambda x: bit3_rec(
                lambda xv: C.path_const(BIT3_TY, C.transp("i", lambda i: C.papp(B.const(imp_ua), i), C.f0(), xv), f_c(xv)),
                [C.refl_path(BIT3_TY, bit3_lit(int(tbl8[v]))) for v in range(8)],
                x,
            ),
        ),
        name=f"{slab_name}_ua_transport_computes_f",
    )

    # Item 2: Alien S^1 Mapping-Torus Cover -> constructive proof `Path (Path S^1 base base) loop refl -> Empty`
    s1 = C.s1_type()
    base = C.s1_base()
    loop = C.s1_loop()
    cover_body = C.clam(
        "x",
        s1,
        lambda x: C.po_rec(
            C.clam("_", s1, B.sort_f(0)),
            C.clam("_", B.unit(), BIT3_TY),
            C.clam("_", B.unit(), BIT3_TY),
            C.clam(
                "b",
                B.bool_t(),
                lambda b: B.bool_rec(
                    C.clam("_", B.bool_t(), C.path_const(B.sort_f(0), BIT3_TY, BIT3_TY)),
                    B.const(imp_ua),
                    C.refl_path(B.sort_f(0), BIT3_TY),
                    b,
                ),
            ),
            x,
        ),
    )
    imp_cov = sb.add_import_def(B.arrow(s1, B.sort_f(0)), cover_body)
    imp_is_moved = sb.add_import_def(
        B.arrow(BIT3_TY, B.sort_f(0)),
        C.clam("z", BIT3_TY, lambda z: bit3_lookup(B.sort_f(0), [B.empty() if v == moved_x else B.unit() for v in range(8)], z)),
    )
    loop_ty = C.path_const(s1, base, base)

    def _decode(p: Expr) -> Expr:
        return C.transp("i", lambda i: B.app(B.const(imp_cov), C.papp(p, i)), C.f0(), bit3_lit(moved_x))

    sb.add_thm(
        B.arrow(C.path_const(loop_ty, loop, C.refl_path(s1, base)), B.empty()),
        C.clam(
            "h",
            C.path_const(loop_ty, loop, C.refl_path(s1, base)),
            lambda h: C.transp("i", lambda i: B.app(B.const(imp_is_moved), _decode(C.papp(h, i))), C.f0(), B.tt()),
        ),
        name=f"{slab_name}_alien_s1_monodromy_nontrivial",
    )

    built = sb.build()
    audit = audit_built_slab(built, sb._items, expected_caps=MC.CAP_CUBICAL_I)
    assert audit["ok"], f"Audit failed for {slab_name}: {audit}"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_bytes(built.slab_bytes)
    par = verify_slab_opposite_ccx(out_path, module="B")
    return {
        "theorem_id": slab_name,
        "family": "CUBICAL_UNIVALENCE_UA_MONODROMY",
        "order_d": order_d,
        "moved_point": moved_x,
        "table": [int(v) for v in tbl8],
        "inverse_table": [int(v) for v in inv8],
        "merkle_root": built.content_merkle_root.hex(),
        "audit": audit,
        "verification": par,
    }


# ---------------------------------------------------------------------------
# Family 4 (Module B Cubical, caps=1): `SetQuot` Conservation Descent (`∀ n w`)
# ---------------------------------------------------------------------------

def _bit2_is_set(imp_bset: ImportHandle) -> Expr:
    bt = B.bool_t()
    return C.clam(
        "x",
        BIT2_TY,
        lambda x: C.clam(
            "y",
            BIT2_TY,
            lambda y: C.clam(
                "p",
                C.path_const(BIT2_TY, x, y),
                lambda p: C.clam(
                    "q",
                    C.path_const(BIT2_TY, x, y),
                    lambda q: C.plam(
                        "r",
                        C.path_const(BIT2_TY, x, y),
                        lambda r: C.plam(
                            "s",
                            BIT2_TY,
                            lambda s: B.pair(
                                BIT2_TY,
                                C.papp(
                                    C.papp(
                                        B.app(
                                            B.const(imp_bset),
                                            B.fst(x),
                                            B.fst(y),
                                            C.plam("k", bt, lambda k: B.fst(C.papp(p, k))),
                                            C.plam("k", bt, lambda k: B.fst(C.papp(q, k))),
                                        ),
                                        r,
                                    ),
                                    s,
                                ),
                                C.papp(
                                    C.papp(
                                        B.app(
                                            B.const(imp_bset),
                                            B.snd(x),
                                            B.snd(y),
                                            C.plam("k", bt, lambda k: B.snd(C.papp(p, k))),
                                            C.plam("k", bt, lambda k: B.snd(C.papp(q, k))),
                                        ),
                                        r,
                                    ),
                                    s,
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )


def build_cubical_setquot_conservation(
    tbl8: Sequence[int],
    slab_name: str,
    out_path: Path,
) -> Dict[str, Any]:
    """Prove `∀ (n : Nat) (w : Word64), Path Q (qmk Q (iter n w)) (qmk Q w)` & `SetQuot.rec` observable descent!"""
    assert len(tbl8) == 8
    for v in range(8):
        assert int(tbl8[v]).bit_count() == v.bit_count()

    sb = C.CubicalSlabBuilder(slab_caps=MC.CAP_CUBICAL_I, default_item_caps=MC.CAP_CUBICAL_I)
    imp_bset = sb.add_import_def(C.is_set(B.bool_t()), CG.bool_is_set())
    imp_b2set = sb.add_import_def(C.is_set(BIT2_TY), _bit2_is_set(imp_bset))
    imp_to_w = sb.add_import_def(B.arrow(BIT3_TY, B.w64()), bit3_to_w64_fn())
    imp_w_to_b3 = sb.add_import_def(B.arrow(B.w64(), BIT3_TY), w64_to_bit3_fn())
    imp_fp = sb.add_import_def(B.arrow(B.w64(), B.w64()), packed_w64_fn_from_table8(tbl8))
    imp_fw = sb.add_import_def(
        B.arrow(B.w64(), B.w64()),
        C.clam("w", B.w64(), lambda w: B.app(B.const(imp_fp), B.app(B.const(imp_to_w), B.app(B.const(imp_w_to_b3), w)))),
    )
    imp_pop2_b3 = sb.add_import_def(B.arrow(BIT3_TY, BIT2_TY), bit3_popcount_b2_fn())
    imp_pop2_w = sb.add_import_def(
        B.arrow(B.w64(), BIT2_TY),
        C.clam("w", B.w64(), lambda w: B.app(B.const(imp_pop2_b3), B.app(B.const(imp_w_to_b3), w))),
    )
    imp_iter = sb.add_import_def(
        B.arrow(B.nat(), B.arrow(B.w64(), B.w64())),
        C.clam(
            "n",
            B.nat(),
            lambda n: C.clam(
                "w",
                B.w64(),
                lambda w: B.nat_rec(
                    C.clam("_", B.nat(), B.w64()),
                    w,
                    C.clam("_", B.nat(), lambda _: C.clam("acc", B.w64(), lambda acc: B.app(B.const(imp_fw), acc))),
                    n,
                ),
            ),
        ),
    )
    rel = C.clam(
        "u",
        B.w64(),
        lambda u: C.clam(
            "v",
            B.w64(),
            lambda v: C.path_const(BIT2_TY, B.app(B.const(imp_pop2_w), u), B.app(B.const(imp_pop2_w), v)),
        ),
    )
    imp_qt = sb.add_import_def(B.sort_f(0), C.setquot(B.w64(), rel))
    qt = B.const(imp_qt)

    imp_pop_inv_b3 = sb.add_import_def(
        C.cpi("x", BIT3_TY, lambda x: C.path_const(BIT2_TY, B.app(B.const(imp_pop2_w), B.app(B.const(imp_fp), B.app(B.const(imp_to_w), x))), B.app(B.const(imp_pop2_b3), x))),
        C.clam(
            "x",
            BIT3_TY,
            lambda x: bit3_rec(
                lambda xv: C.path_const(BIT2_TY, B.app(B.const(imp_pop2_w), B.app(B.const(imp_fp), B.app(B.const(imp_to_w), xv))), B.app(B.const(imp_pop2_b3), xv)),
                [C.refl_path(BIT2_TY, bit2_lit(v.bit_count())) for v in range(8)],
                x,
            ),
        ),
    )
    imp_step_q = sb.add_import_def(
        C.cpi("w", B.w64(), lambda w: C.path_const(qt, C.qmk(qt, B.app(B.const(imp_fw), w)), C.qmk(qt, w))),
        C.clam(
            "w",
            B.w64(),
            lambda w: C.plam(
                "i",
                qt,
                lambda i: C.qeq(qt, B.app(B.const(imp_fw), w), w, B.app(B.const(imp_pop_inv_b3), B.app(B.const(imp_w_to_b3), w)), i),
            ),
        ),
    )
    imp_iter_q = sb.add_import_def(
        C.cpi("n", B.nat(), lambda n: C.cpi("w", B.w64(), lambda w: C.path_const(qt, C.qmk(qt, B.app(B.const(imp_iter), n, w)), C.qmk(qt, w)))),
        C.clam(
            "n",
            B.nat(),
            lambda n: C.clam(
                "w",
                B.w64(),
                lambda w: B.nat_rec(
                    C.clam("k", B.nat(), lambda k: C.path_const(qt, C.qmk(qt, B.app(B.const(imp_iter), k, w)), C.qmk(qt, w))),
                    C.refl_path(qt, C.qmk(qt, w)),
                    C.clam(
                        "k",
                        B.nat(),
                        lambda k: C.clam(
                            "ih",
                            C.path_const(qt, C.qmk(qt, B.app(B.const(imp_iter), k, w)), C.qmk(qt, w)),
                            lambda ih: C.comp_path(
                                qt,
                                C.qmk(qt, B.app(B.const(imp_fw), B.app(B.const(imp_iter), k, w))),
                                C.qmk(qt, B.app(B.const(imp_iter), k, w)),
                                C.qmk(qt, w),
                                B.app(B.const(imp_step_q), B.app(B.const(imp_iter), k, w)),
                                ih,
                            ),
                        ),
                    ),
                    n,
                ),
            ),
        ),
    )

    # Item 0: 1-step quotient invariance
    sb.add_thm(
        C.cpi("w", B.w64(), lambda w: C.path_const(qt, C.qmk(qt, B.app(B.const(imp_fw), w)), C.qmk(qt, w))),
        B.const(imp_step_q),
        name=f"{slab_name}_setquot_step_invariance",
    )

    # Item 1: Universal arbitrary-n-step quotient invariance
    sb.add_thm(
        C.cpi("n", B.nat(), lambda n: C.cpi("w", B.w64(), lambda w: C.path_const(qt, C.qmk(qt, B.app(B.const(imp_iter), n, w)), C.qmk(qt, w)))),
        B.const(imp_iter_q),
        name=f"{slab_name}_setquot_forall_n_invariance",
    )

    # Item 2: Quotient observable `q_wt : Q -> Bit2` via `SetQuot.rec` + universal conservation
    q_wt_body = C.clam(
        "q",
        qt,
        lambda q: C.setquot_rec(
            C.clam("_", qt, BIT2_TY),
            C.clam("_", qt, B.const(imp_b2set)),
            B.const(imp_pop2_w),
            C.clam(
                "a",
                B.w64(),
                lambda a: C.clam(
                    "b",
                    B.w64(),
                    lambda b: C.clam(
                        "r",
                        C.path_const(BIT2_TY, B.app(B.const(imp_pop2_w), a), B.app(B.const(imp_pop2_w), b)),
                        lambda r: r,
                    ),
                ),
            ),
            q,
        ),
    )
    imp_qwt = sb.add_import_def(B.arrow(qt, BIT2_TY), q_wt_body)
    sb.add_thm(
        C.cpi(
            "n",
            B.nat(),
            lambda n: C.cpi(
                "w",
                B.w64(),
                lambda w: C.path_const(
                    BIT2_TY,
                    B.app(B.const(imp_qwt), C.qmk(qt, B.app(B.const(imp_iter), n, w))),
                    B.app(B.const(imp_pop2_w), w),
                ),
            ),
        ),
        C.clam(
            "n",
            B.nat(),
            lambda n: C.clam(
                "w",
                B.w64(),
                lambda w: C.plam(
                    "i",
                    BIT2_TY,
                    lambda i: B.app(B.const(imp_qwt), C.papp(B.app(B.const(imp_iter_q), n, w), i)),
                ),
            ),
        ),
        name=f"{slab_name}_setquot_observable_forall_n",
    )

    built = sb.build()
    audit = audit_built_slab(built, sb._items, expected_caps=MC.CAP_CUBICAL_I)
    assert audit["ok"], f"Audit failed for {slab_name}: {audit}"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_bytes(built.slab_bytes)
    par = verify_slab_opposite_ccx(out_path, module="B")
    return {
        "theorem_id": slab_name,
        "family": "CUBICAL_SETQUOT_CONSERVATION_DESCENT",
        "table": [int(v) for v in tbl8],
        "merkle_root": built.content_merkle_root.hex(),
        "audit": audit,
        "verification": par,
    }


# ---------------------------------------------------------------------------
# Family 5 (Module B Cubical, caps=1): Coinductive `Stream` `IM.bisim` on `Bit3`
# ---------------------------------------------------------------------------

def _fin_idx_type(period: int) -> Tuple[Expr, Callable[[int], Expr], Callable[[Callable[[Expr], Expr], Sequence[Expr], Expr], Expr]]:
    if period == 2:
        return (
            B.bool_t(),
            lambda k: bool_lit(k),
            lambda mot, brs, x: B.bool_rec(B.lam("b", B.bool_t(), mot), brs[0], brs[1], x),
        )
    if period <= 4:
        def _rec4(mot: Callable[[Expr], Expr], brs: Sequence[Expr], x: Expr) -> Expr:
            padded = list(brs) + [brs[0]] * (4 - len(brs))
            return bit2_rec(mot, padded, x)
        return (BIT2_TY, lambda k: bit2_lit(k % period), _rec4)
    if period <= 8:
        def _rec8(mot: Callable[[Expr], Expr], brs: Sequence[Expr], x: Expr) -> Expr:
            padded = list(brs) + [brs[0]] * (8 - len(brs))
            return bit3_rec(mot, padded, x)
        return (BIT3_TY, lambda k: bit3_lit(k % period), _rec8)
    raise ValueError(f"Unsupported small cycle period={period}; expected 2..8")


def build_cubical_stream_bisim_bit3(
    tbl8: Sequence[int],
    seed_x: int,
    slab_name: str,
    out_path: Path,
) -> Dict[str, Any]:
    """Prove `Path (Stream Word64) (orbit_stream seed_x) (cycle_stream 0)` via guarded `IM.bisim`!"""
    orbit: List[int] = [int(seed_x)]
    while True:
        nxt = int(tbl8[orbit[-1]])
        if nxt == orbit[0]:
            break
        assert nxt not in orbit
        orbit.append(nxt)
    period = len(orbit)
    assert 2 <= period <= 8

    sb = C.CubicalSlabBuilder(slab_caps=MC.CAP_CUBICAL_I, default_item_caps=MC.CAP_CUBICAL_I)
    imp_st = sb.add_import_def(B.sort_f(0), C.stream_type(B.w64()))
    st_ty = B.const(imp_st)
    fin_ty, fin_lit, fin_rec = _fin_idx_type(period)
    cap_n = 2 if period == 2 else (4 if period <= 4 else 8)
    orbit_pad = [orbit[k % period] for k in range(cap_n)]
    next_pad = [(k + 1) % period for k in range(cap_n)]

    imp_f = sb.add_import_def(B.arrow(B.w64(), B.w64()), packed_w64_fn_from_table8(tbl8))
    imp_cyc_val = sb.add_import_def(
        B.arrow(fin_ty, B.w64()),
        C.clam("k", fin_ty, lambda k: fin_rec(lambda _: B.w64(), [B.w64_lit(v) for v in orbit_pad], k)),
    )
    imp_cyc_next = sb.add_import_def(
        B.arrow(fin_ty, fin_ty),
        C.clam("k", fin_ty, lambda k: fin_rec(lambda _: fin_ty, [fin_lit(nv) for nv in next_pad], k)),
    )
    imp_orb = sb.add_import_def(
        B.arrow(B.w64(), st_ty),
        C.clam(
            "s0",
            B.w64(),
            lambda s0: C.im_corec(
                st_ty,
                C.clam("_", B.unit(), B.w64()),
                C.clam("_", B.unit(), lambda _: C.clam("s", B.w64(), lambda s: s)),
                C.clam("_", B.unit(), lambda _: C.clam("s", B.w64(), lambda s: C.clam("_", B.unit(), B.app(B.const(imp_f), s)))),
                s0,
            ),
        ),
    )
    imp_cyc = sb.add_import_def(
        B.arrow(fin_ty, st_ty),
        C.clam(
            "k0",
            fin_ty,
            lambda k0: C.im_corec(
                st_ty,
                C.clam("_", B.unit(), fin_ty),
                C.clam("_", B.unit(), lambda _: C.clam("k", fin_ty, lambda k: B.app(B.const(imp_cyc_val), k))),
                C.clam("_", B.unit(), lambda _: C.clam("k", fin_ty, lambda k: C.clam("_", B.unit(), B.app(B.const(imp_cyc_next), k)))),
                k0,
            ),
        ),
    )
    imp_step_match = sb.add_import_def(
        C.cpi(
            "k",
            fin_ty,
            lambda k: C.path_const(
                B.w64(),
                B.app(B.const(imp_f), B.app(B.const(imp_cyc_val), k)),
                B.app(B.const(imp_cyc_val), B.app(B.const(imp_cyc_next), k)),
            ),
        ),
        C.clam(
            "k",
            fin_ty,
            lambda k: fin_rec(
                lambda kv: C.path_const(
                    B.w64(),
                    B.app(B.const(imp_f), B.app(B.const(imp_cyc_val), kv)),
                    B.app(B.const(imp_cyc_val), B.app(B.const(imp_cyc_next), kv)),
                ),
                [C.refl_path(B.w64(), B.w64_lit(orbit[next_pad[i]])) for i in range(cap_n)],
                k,
            ),
        ),
    )

    def rel_body(x: Expr, y: Expr) -> Expr:
        return B.sigma(
            "k",
            fin_ty,
            lambda k: B.prod(
                C.path_const(st_ty, x, B.app(B.const(imp_orb), B.app(B.const(imp_cyc_val), k))),
                C.path_const(st_ty, y, B.app(B.const(imp_cyc), k)),
            ),
        )

    rel = C.clam("_", B.unit(), lambda _: C.clam("x", st_ty, lambda x: C.clam("y", st_ty, lambda y: rel_body(x, y))))

    def _mk_bh(x: Expr, y: Expr, r: Expr) -> Expr:
        k = B.fst(r)
        px = B.fst(B.snd(r))
        py = B.snd(B.snd(r))
        h_px = C.plam("i", B.w64(), lambda i: C.im_head(C.papp(px, i)))
        h_py_inv = C.plam("i", B.w64(), lambda i: C.im_head(C.papp(py, C.irev(i))))
        return C.comp_path(B.w64(), C.im_head(x), B.app(B.const(imp_cyc_val), k), C.im_head(y), h_px, h_py_inv)

    bh = C.clam("_", B.unit(), lambda _: C.clam("x", st_ty, lambda x: C.clam("y", st_ty, lambda y: C.clam("r", rel_body(x, y), lambda r: _mk_bh(x, y, r)))))

    def _mk_bt(x: Expr, y: Expr, r: Expr) -> Expr:
        k = B.fst(r)
        nk = B.app(B.const(imp_cyc_next), k)
        px = B.fst(B.snd(r))
        py = B.snd(B.snd(r))
        tx_raw = B.app(C.im_tail(x), B.tt())
        tx_tr = C.transp("_", st_ty, C.f0(), tx_raw)
        ty_raw = B.app(C.im_tail(y), B.tt())
        p_tx1 = C.comp_path(
            st_ty,
            tx_tr,
            tx_raw,
            B.app(B.const(imp_orb), B.app(B.const(imp_f), B.app(B.const(imp_cyc_val), k))),
            CG.transp_const_path(st_ty, tx_raw),
            C.plam("i", st_ty, lambda i: B.app(C.im_tail(C.papp(px, i)), B.tt())),
        )
        p_tx2 = C.comp_path(
            st_ty,
            tx_tr,
            B.app(B.const(imp_orb), B.app(B.const(imp_f), B.app(B.const(imp_cyc_val), k))),
            B.app(B.const(imp_orb), B.app(B.const(imp_cyc_val), nk)),
            p_tx1,
            C.plam("i", st_ty, lambda i: B.app(B.const(imp_orb), C.papp(B.app(B.const(imp_step_match), k), i))),
        )
        p_ty = C.plam("i", st_ty, lambda i: B.app(C.im_tail(C.papp(py, i)), B.tt()))
        return B.pair(
            rel_body(tx_tr, ty_raw),
            nk,
            B.pair(
                B.prod(
                    C.path_const(st_ty, tx_tr, B.app(B.const(imp_orb), B.app(B.const(imp_cyc_val), nk))),
                    C.path_const(st_ty, ty_raw, B.app(B.const(imp_cyc), nk)),
                ),
                p_tx2,
                p_ty,
            ),
        )

    bt_term = C.clam(
        "_",
        B.unit(),
        lambda _: C.clam(
            "x",
            st_ty,
            lambda x: C.clam(
                "y",
                st_ty,
                lambda y: C.clam("r", rel_body(x, y), lambda r: C.clam("_", B.unit(), lambda _: _mk_bt(x, y, r))),
            ),
        ),
    )

    x0 = B.app(B.const(imp_orb), B.w64_lit(orbit[0]))
    y0 = B.app(B.const(imp_cyc), fin_lit(0))
    r0 = B.pair(
        rel_body(x0, y0),
        fin_lit(0),
        B.pair(
            B.prod(C.path_const(st_ty, x0, x0), C.path_const(st_ty, y0, y0)),
            C.refl_path(st_ty, x0),
            C.refl_path(st_ty, y0),
        ),
    )
    sb.add_thm(
        C.path_const(st_ty, x0, y0),
        C.im_bisim(st_ty, rel, bh, bt_term, x0, y0, r0),
        name=f"{slab_name}_im_bisim_orbit_cycle_p{period}",
    )

    built = sb.build()
    audit = audit_built_slab(built, sb._items, expected_caps=MC.CAP_CUBICAL_I)
    assert audit["ok"], f"Audit failed for {slab_name}: {audit}"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_bytes(built.slab_bytes)
    par = verify_slab_opposite_ccx(out_path, module="B")
    return {
        "theorem_id": slab_name,
        "family": "CUBICAL_STREAM_IM_BISIM_BIT3",
        "period": period,
        "orbit": orbit,
        "table": [int(v) for v in tbl8],
        "merkle_root": built.content_merkle_root.hex(),
        "audit": audit,
        "verification": par,
    }


# ---------------------------------------------------------------------------
# Family 6 (Module A & Module B): Exact Unclamped `bb3_genesis.hip` `PL_DYADIC`
# ---------------------------------------------------------------------------

def pack_i32_pair(x0: int, x1: int) -> int:
    return ((x0 & MASK32) << 32) | (x1 & MASK32)


def _i32_sign_bit(x_w64: Expr) -> Expr:
    return B.w64_lt(B.w64_lit(0x7FFFFFFF), B.w64_and(x_w64, B.w64_lit(MASK32)))


def _w64_i32_lt_const(x_u32: Expr, thr: int) -> Expr:
    bias = 1 << 31
    x_biased = B.w64_and(B.w64_add_lo(x_u32, B.w64_lit(bias), B.w64_lit(0)), B.w64_lit(MASK32))
    t_biased = (thr + bias) & MASK32
    return B.w64_lt(x_biased, B.w64_lit(t_biased))


def _w64_i32_asr(x_u32: Expr, sr: int) -> Expr:
    """Branch-free exact two's-complement 32-bit arithmetic right shift `x >> sr`."""
    x32 = B.w64_and(x_u32, B.w64_lit(MASK32))
    if sr == 0:
        return x32
    x64 = B.w64_add_lo(B.w64_xor(x32, B.w64_lit(1 << 31)), B.w64_lit((-1 << 31) & MASK64), B.w64_lit(0))
    asr64 = B.w64_add_lo(
        B.w64_shr(B.w64_xor(x64, B.w64_lit(1 << 63)), B.w64_lit(sr)),
        B.w64_lit((-(1 << (63 - sr))) & MASK64),
        B.w64_lit(0),
    )
    return B.w64_and(asr64, B.w64_lit(MASK32))


def _w64_i32_mul_asr_add(x_u32: Expr, a_coeff: int, sr: int, b_coeff: int) -> Expr:
    """Branch-free exact two's-complement `((a_coeff * x_i32) >> sr) + b_coeff`."""
    x32 = B.w64_and(x_u32, B.w64_lit(MASK32))
    x_i64 = B.w64_add_lo(B.w64_xor(x32, B.w64_lit(1 << 31)), B.w64_lit((-1 << 31) & MASK64), B.w64_lit(0))
    prod64 = B.w64_mul_lo(x_i64, B.w64_lit(a_coeff & MASK64))
    if sr == 0:
        shifted64 = prod64
    else:
        shifted64 = B.w64_add_lo(
            B.w64_shr(B.w64_xor(prod64, B.w64_lit(1 << 63)), B.w64_lit(sr)),
            B.w64_lit((-(1 << (63 - sr))) & MASK64),
            B.w64_lit(0),
        )
    res = B.w64_add_lo(shifted64, B.w64_lit(b_coeff & MASK64), B.w64_lit(0))
    return B.w64_and(res, B.w64_lit(MASK32))


def eval_pl_dyadic_genesis_py(
    x0: int,
    x1: int,
    *,
    ap: int,
    an: int,
    sr: int,
    bp: int,
    bn: int,
    th: int,
    cc: int,
) -> Tuple[int, int]:
    """Exact bit-for-bit `bb3_genesis.hip` lines 1868-1869 2D `PL_DYADIC` transition (UNCLAMPED!)."""
    nx0 = (((x0 * ap) >> sr) + bp) if x0 >= th else (((x0 * an) >> sr) + bn)
    nx1 = ((x1 * cc) >> sr) ^ (nx0 >> 1)
    return (nx0, nx1)


def build_pl_dyadic_genesis_step_expr(
    *,
    ap: int,
    an: int,
    sr: int,
    bp: int,
    bn: int,
    th: int,
    cc: int,
) -> Expr:
    """Exact Module-A/B `Word64 -> Word64` lambda matching `bb3_genesis.hip` lines 1868-1869 (UNCLAMPED!)."""

    def _body(st: Expr) -> Expr:
        x0_e = B.w64_and(B.w64_shr(st, B.w64_lit(32)), B.w64_lit(MASK32))
        x1_e = B.w64_and(st, B.w64_lit(MASK32))
        return B.app(
            B.lam(
                "x0",
                B.w64(),
                lambda x0: B.app(
                    B.lam(
                        "nx0",
                        B.w64(),
                        lambda n0: B.w64_or(
                            B.w64_shl(n0, B.w64_lit(32)),
                            B.w64_xor(
                                _w64_i32_mul_asr_add(x1_e, cc, sr, 0),
                                _w64_i32_asr(n0, 1),
                            ),
                        ),
                    ),
                    bool_if(
                        B.w64(),
                        _w64_i32_mul_asr_add(x0, ap, sr, bp),
                        _w64_i32_mul_asr_add(x0, an, sr, bn),
                        _w64_i32_lt_const(x0, th),
                    ),
                ),
            ),
            x0_e,
        )

    return B.lam("st", B.w64(), _body)


def _packed_i8_pair_table8_expr(states_pad: Sequence[Tuple[int, int]]) -> Expr:
    """Zero-branch O(1) lookup `Word64 (0..7) -> packed (i32 x0 << 32 | i32 x1)` for `x0, x1 in [-128, 127]`."""
    assert len(states_pad) <= 8
    pack_x0 = 0
    pack_x1 = 0
    for idx, (a, b) in enumerate(states_pad):
        assert -128 <= a <= 127 and -128 <= b <= 127
        pack_x0 |= (a & 0xFF) << (8 * idx)
        pack_x1 |= (b & 0xFF) << (8 * idx)

    def _sext8_to_u32(b8: Expr) -> Expr:
        return B.w64_and(
            B.w64_add_lo(B.w64_xor(b8, B.w64_lit(0x80)), B.w64_lit((-0x80) & MASK64), B.w64_lit(0)),
            B.w64_lit(MASK32),
        )

    def _body(k: Expr) -> Expr:
        sh = B.w64_shl(k, B.w64_lit(3))
        b0 = B.w64_and(B.w64_shr(B.w64_lit(pack_x0), sh), B.w64_lit(0xFF))
        b1 = B.w64_and(B.w64_shr(B.w64_lit(pack_x1), sh), B.w64_lit(0xFF))
        return B.w64_or(B.w64_shl(_sext8_to_u32(b0), B.w64_lit(32)), _sext8_to_u32(b1))

    return B.lam("k", B.w64(), _body)


def _fin_to_w64_fn(period: int) -> Expr:
    if period == 2:
        return B.lam("k", B.bool_t(), lambda k: bool_if(B.w64(), B.w64_lit(0), B.w64_lit(1), k))
    if period <= 4:
        return B.lam(
            "k",
            BIT2_TY,
            lambda k: B.w64_or(
                bool_if(B.w64(), B.w64_lit(0), B.w64_lit(1), B.fst(k)),
                bool_if(B.w64(), B.w64_lit(0), B.w64_lit(2), B.snd(k)),
            ),
        )
    return bit3_to_w64_fn()


def build_cubical_pl_dyadic_stream_bisim(
    params: Dict[str, int],
    cycle_states: Sequence[Tuple[int, int]],
    slab_name: str,
    out_path: Path,
) -> Dict[str, Any]:
    """Prove `Path (Stream Word64) (orbit_stream s0) (cycle_stream 0)` via guarded `IM.bisim` for unclamped PL_DYADIC!"""
    period = len(cycle_states)
    assert 2 <= period <= 8
    for idx in range(period):
        nx = eval_pl_dyadic_genesis_py(cycle_states[idx][0], cycle_states[idx][1], **params)
        assert nx == cycle_states[(idx + 1) % period], f"Cycle mismatch at {idx}: {nx} != {cycle_states[(idx + 1) % period]}"

    packed = [pack_i32_pair(a, b) for a, b in cycle_states]
    sb = C.CubicalSlabBuilder(slab_caps=MC.CAP_CUBICAL_I, default_item_caps=MC.CAP_CUBICAL_I)
    imp_st = sb.add_import_def(B.sort_f(0), C.stream_type(B.w64()))
    st_ty = B.const(imp_st)
    states_pad8 = [cycle_states[k % period] for k in range(8)]
    next_pad8 = [(k + 1) % period for k in range(8)]

    imp_step = sb.add_import_def(B.arrow(B.w64(), B.w64()), build_pl_dyadic_genesis_step_expr(**params))
    imp_to_w = sb.add_import_def(B.arrow(BIT3_TY, B.w64()), bit3_to_w64_fn())
    imp_w_to_b3 = sb.add_import_def(B.arrow(B.w64(), BIT3_TY), w64_to_bit3_fn())
    imp_cv_raw = sb.add_import_def(B.arrow(B.w64(), B.w64()), _packed_i8_pair_table8_expr(states_pad8))
    imp_cn_raw = sb.add_import_def(B.arrow(B.w64(), B.w64()), packed_w64_fn_from_table8(next_pad8))
    imp_cyc_val = sb.add_import_def(
        B.arrow(B.w64(), B.w64()),
        C.clam("k", B.w64(), lambda k: B.app(B.const(imp_cv_raw), B.app(B.const(imp_to_w), B.app(B.const(imp_w_to_b3), k)))),
    )
    imp_cyc_next = sb.add_import_def(
        B.arrow(B.w64(), B.w64()),
        C.clam("k", B.w64(), lambda k: B.app(B.const(imp_cn_raw), B.app(B.const(imp_to_w), B.app(B.const(imp_w_to_b3), k)))),
    )
    imp_orb = sb.add_import_def(
        B.arrow(B.w64(), st_ty),
        C.clam(
            "s0",
            B.w64(),
            lambda s0: C.im_corec(
                st_ty,
                C.clam("_", B.unit(), B.w64()),
                C.clam("_", B.unit(), lambda _: C.clam("s", B.w64(), lambda s: s)),
                C.clam("_", B.unit(), lambda _: C.clam("s", B.w64(), lambda s: C.clam("_", B.unit(), B.app(B.const(imp_step), s)))),
                s0,
            ),
        ),
    )
    imp_cyc = sb.add_import_def(
        B.arrow(B.w64(), st_ty),
        C.clam(
            "k0",
            B.w64(),
            lambda k0: C.im_corec(
                st_ty,
                C.clam("_", B.unit(), B.w64()),
                C.clam("_", B.unit(), lambda _: C.clam("k", B.w64(), lambda k: B.app(B.const(imp_cyc_val), k))),
                C.clam("_", B.unit(), lambda _: C.clam("k", B.w64(), lambda k: C.clam("_", B.unit(), B.app(B.const(imp_cyc_next), k)))),
                k0,
            ),
        ),
    )
    imp_step_match_b3 = sb.add_import_def(
        C.cpi(
            "x",
            BIT3_TY,
            lambda x: C.path_const(
                B.w64(),
                B.app(B.const(imp_step), B.app(B.const(imp_cv_raw), B.app(B.const(imp_to_w), x))),
                B.app(B.const(imp_cyc_val), B.app(B.const(imp_cn_raw), B.app(B.const(imp_to_w), x))),
            ),
        ),
        C.clam(
            "x",
            BIT3_TY,
            lambda x: bit3_rec(
                lambda xv: C.path_const(
                    B.w64(),
                    B.app(B.const(imp_step), B.app(B.const(imp_cv_raw), B.app(B.const(imp_to_w), xv))),
                    B.app(B.const(imp_cyc_val), B.app(B.const(imp_cn_raw), B.app(B.const(imp_to_w), xv))),
                ),
                [C.refl_path(B.w64(), B.w64_lit(packed[next_pad8[i]])) for i in range(8)],
                x,
            ),
        ),
    )
    imp_step_match = sb.add_import_def(
        C.cpi(
            "k",
            B.w64(),
            lambda k: C.path_const(
                B.w64(),
                B.app(B.const(imp_step), B.app(B.const(imp_cyc_val), k)),
                B.app(B.const(imp_cyc_val), B.app(B.const(imp_cyc_next), k)),
            ),
        ),
        C.clam("k", B.w64(), lambda k: B.app(B.const(imp_step_match_b3), B.app(B.const(imp_w_to_b3), k))),
    )

    def rel_body(x: Expr, y: Expr) -> Expr:
        return B.sigma(
            "k",
            B.w64(),
            lambda k: B.prod(
                C.path_const(st_ty, x, B.app(B.const(imp_orb), B.app(B.const(imp_cyc_val), k))),
                C.path_const(st_ty, y, B.app(B.const(imp_cyc), k)),
            ),
        )

    rel = C.clam("_", B.unit(), lambda _: C.clam("x", st_ty, lambda x: C.clam("y", st_ty, lambda y: rel_body(x, y))))

    def _mk_bh(x: Expr, y: Expr, r: Expr) -> Expr:
        k = B.fst(r)
        px = B.fst(B.snd(r))
        py = B.snd(B.snd(r))
        h_px = C.plam("i", B.w64(), lambda i: C.im_head(C.papp(px, i)))
        h_py_inv = C.plam("i", B.w64(), lambda i: C.im_head(C.papp(py, C.irev(i))))
        return C.comp_path(B.w64(), C.im_head(x), B.app(B.const(imp_cyc_val), k), C.im_head(y), h_px, h_py_inv)

    bh = C.clam("_", B.unit(), lambda _: C.clam("x", st_ty, lambda x: C.clam("y", st_ty, lambda y: C.clam("r", rel_body(x, y), lambda r: _mk_bh(x, y, r)))))

    def _mk_bt(x: Expr, y: Expr, r: Expr) -> Expr:
        k = B.fst(r)
        nk = B.app(B.const(imp_cyc_next), k)
        px = B.fst(B.snd(r))
        py = B.snd(B.snd(r))
        tx_raw = B.app(C.im_tail(x), B.tt())
        tx_tr = C.transp("_", st_ty, C.f0(), tx_raw)
        ty_raw = B.app(C.im_tail(y), B.tt())
        p_tx1 = C.comp_path(
            st_ty,
            tx_tr,
            tx_raw,
            B.app(B.const(imp_orb), B.app(B.const(imp_step), B.app(B.const(imp_cyc_val), k))),
            CG.transp_const_path(st_ty, tx_raw),
            C.plam("i", st_ty, lambda i: B.app(C.im_tail(C.papp(px, i)), B.tt())),
        )
        p_tx2 = C.comp_path(
            st_ty,
            tx_tr,
            B.app(B.const(imp_orb), B.app(B.const(imp_step), B.app(B.const(imp_cyc_val), k))),
            B.app(B.const(imp_orb), B.app(B.const(imp_cyc_val), nk)),
            p_tx1,
            C.plam("i", st_ty, lambda i: B.app(B.const(imp_orb), C.papp(B.app(B.const(imp_step_match), k), i))),
        )
        p_ty = C.plam("i", st_ty, lambda i: B.app(C.im_tail(C.papp(py, i)), B.tt()))
        return B.pair(
            rel_body(tx_tr, ty_raw),
            nk,
            B.pair(
                B.prod(
                    C.path_const(st_ty, tx_tr, B.app(B.const(imp_orb), B.app(B.const(imp_cyc_val), nk))),
                    C.path_const(st_ty, ty_raw, B.app(B.const(imp_cyc), nk)),
                ),
                p_tx2,
                p_ty,
            ),
        )

    bt_term = C.clam(
        "_",
        B.unit(),
        lambda _: C.clam(
            "x",
            st_ty,
            lambda x: C.clam(
                "y",
                st_ty,
                lambda y: C.clam("r", rel_body(x, y), lambda r: C.clam("_", B.unit(), lambda _: _mk_bt(x, y, r))),
            ),
        ),
    )

    x0 = B.app(B.const(imp_orb), B.w64_lit(packed[0]))
    y0 = B.app(B.const(imp_cyc), B.w64_lit(0))
    r0 = B.pair(
        rel_body(x0, y0),
        B.w64_lit(0),
        B.pair(
            B.prod(C.path_const(st_ty, x0, x0), C.path_const(st_ty, y0, y0)),
            C.refl_path(st_ty, x0),
            C.refl_path(st_ty, y0),
        ),
    )
    sb.add_thm(
        C.path_const(st_ty, x0, y0),
        C.im_bisim(st_ty, rel, bh, bt_term, x0, y0, r0),
        name=f"{slab_name}_pl_dyadic_im_bisim_p{period}",
    )

    built = sb.build()
    audit = audit_built_slab(built, sb._items, expected_caps=MC.CAP_CUBICAL_I)
    assert audit["ok"], f"Audit failed for {slab_name}: {audit}"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_bytes(built.slab_bytes)
    par = verify_slab_opposite_ccx(out_path, module="B")
    return {
        "theorem_id": slab_name,
        "family": "CUBICAL_PL_DYADIC_STREAM_IM_BISIM",
        "period": period,
        "params": dict(params),
        "cycle_states": [list(s) for s in cycle_states],
        "merkle_root": built.content_merkle_root.hex(),
        "audit": audit,
        "verification": par,
    }


def build_mod_a_pl_dyadic_forall_n_bounded(
    params: Dict[str, int],
    cycle_states: Sequence[Tuple[int, int]],
    box_bound: int,
    slab_name: str,
    out_path: Path,
) -> Dict[str, Any]:
    """Prove `∀ n : Nat, iter n s0 = cyc_val (cyc_idx n)` & `∀ n : Nat, in_box (iter n s0) = true` (UNCLAMPED!)."""
    period = len(cycle_states)
    assert 2 <= period <= 8
    for idx in range(period):
        nx = eval_pl_dyadic_genesis_py(cycle_states[idx][0], cycle_states[idx][1], **params)
        assert nx == cycle_states[(idx + 1) % period]
        assert -box_bound <= cycle_states[idx][0] <= box_bound
        assert -box_bound <= cycle_states[idx][1] <= box_bound

    packed = [pack_i32_pair(a, b) for a, b in cycle_states]
    sb = B.SlabBuilder()
    pre = MiniModAPrelude(sb)
    states_pad8 = [cycle_states[k % period] for k in range(8)]
    next_pad8 = [(k + 1) % period for k in range(8)]

    imp_step = sb.add_import_def(B.arrow(B.w64(), B.w64()), build_pl_dyadic_genesis_step_expr(**params))
    imp_to_w = sb.add_import_def(B.arrow(BIT3_TY, B.w64()), bit3_to_w64_fn())
    imp_w_to_b3 = sb.add_import_def(B.arrow(B.w64(), BIT3_TY), w64_to_bit3_fn())
    imp_cv_raw = sb.add_import_def(B.arrow(B.w64(), B.w64()), _packed_i8_pair_table8_expr(states_pad8))
    imp_cn_raw = sb.add_import_def(B.arrow(B.w64(), B.w64()), packed_w64_fn_from_table8(next_pad8))
    imp_cyc_val = sb.add_import_def(
        B.arrow(B.w64(), B.w64()),
        B.lam("k", B.w64(), lambda k: B.app(B.const(imp_cv_raw), B.app(B.const(imp_to_w), B.app(B.const(imp_w_to_b3), k)))),
    )
    imp_cyc_next = sb.add_import_def(
        B.arrow(B.w64(), B.w64()),
        B.lam("k", B.w64(), lambda k: B.app(B.const(imp_cn_raw), B.app(B.const(imp_to_w), B.app(B.const(imp_w_to_b3), k)))),
    )
    imp_cyc_idx = sb.add_import_def(
        B.arrow(B.nat(), B.w64()),
        B.lam(
            "n",
            B.nat(),
            lambda n: B.nat_rec(
                lam_const(B.nat(), B.w64()),
                B.w64_lit(0),
                B.lam("_", B.nat(), lambda _: B.lam("k", B.w64(), lambda k: B.app(B.const(imp_cyc_next), k))),
                n,
            ),
        ),
    )
    imp_iter = sb.add_import_def(
        B.arrow(B.nat(), B.arrow(B.w64(), B.w64())),
        B.lam(
            "n",
            B.nat(),
            lambda n: B.lam(
                "s0",
                B.w64(),
                lambda s0: B.nat_rec(
                    lam_const(B.nat(), B.w64()),
                    s0,
                    B.lam("_", B.nat(), lambda _: B.lam("acc", B.w64(), lambda acc: B.app(B.const(imp_step), acc))),
                    n,
                ),
            ),
        ),
    )
    imp_in_box = sb.add_import_def(
        B.arrow(B.w64(), B.bool_t()),
        B.lam(
            "st",
            B.w64(),
            lambda st: bool_and(
                B.w64_lt(
                    B.w64_and(B.w64_add_lo(B.w64_shr(st, B.w64_lit(32)), B.w64_lit(box_bound), B.w64_lit(0)), B.w64_lit(MASK32)),
                    B.w64_lit(2 * box_bound + 1),
                ),
                B.w64_lt(
                    B.w64_and(B.w64_add_lo(B.w64_and(st, B.w64_lit(MASK32)), B.w64_lit(box_bound), B.w64_lit(0)), B.w64_lit(MASK32)),
                    B.w64_lit(2 * box_bound + 1),
                ),
            ),
        ),
    )
    imp_step_match_b3 = sb.add_import_def(
        B.pi(
            "x",
            BIT3_TY,
            lambda x: B.idf(
                B.w64(),
                B.app(B.const(imp_step), B.app(B.const(imp_cv_raw), B.app(B.const(imp_to_w), x))),
                B.app(B.const(imp_cyc_val), B.app(B.const(imp_cn_raw), B.app(B.const(imp_to_w), x))),
            ),
        ),
        B.lam(
            "x",
            BIT3_TY,
            lambda x: bit3_rec(
                lambda xv: B.idf(
                    B.w64(),
                    B.app(B.const(imp_step), B.app(B.const(imp_cv_raw), B.app(B.const(imp_to_w), xv))),
                    B.app(B.const(imp_cyc_val), B.app(B.const(imp_cn_raw), B.app(B.const(imp_to_w), xv))),
                ),
                [B.refl_f(B.w64(), B.w64_lit(packed[next_pad8[i]])) for i in range(8)],
                x,
            ),
        ),
    )
    imp_step_match = sb.add_import_def(
        B.pi(
            "k",
            B.w64(),
            lambda k: B.idf(
                B.w64(),
                B.app(B.const(imp_step), B.app(B.const(imp_cyc_val), k)),
                B.app(B.const(imp_cyc_val), B.app(B.const(imp_cyc_next), k)),
            ),
        ),
        B.lam("k", B.w64(), lambda k: B.app(B.const(imp_step_match_b3), B.app(B.const(imp_w_to_b3), k))),
    )
    imp_cyc_boxed_b3 = sb.add_import_def(
        B.pi("x", BIT3_TY, lambda x: B.idf(B.bool_t(), B.app(B.const(imp_in_box), B.app(B.const(imp_cv_raw), B.app(B.const(imp_to_w), x))), B.true_v())),
        B.lam(
            "x",
            BIT3_TY,
            lambda x: bit3_rec(
                lambda xv: B.idf(B.bool_t(), B.app(B.const(imp_in_box), B.app(B.const(imp_cv_raw), B.app(B.const(imp_to_w), xv))), B.true_v()),
                [B.refl_f(B.bool_t(), B.true_v()) for _ in range(8)],
                x,
            ),
        ),
    )
    imp_cyc_boxed = sb.add_import_def(
        B.pi("k", B.w64(), lambda k: B.idf(B.bool_t(), B.app(B.const(imp_in_box), B.app(B.const(imp_cyc_val), k)), B.true_v())),
        B.lam("k", B.w64(), lambda k: B.app(B.const(imp_cyc_boxed_b3), B.app(B.const(imp_w_to_b3), k))),
    )

    s0_e = B.w64_lit(packed[0])

    def _orb_pf(n: Expr) -> Expr:
        mot = B.lam(
            "m",
            B.nat(),
            lambda m: B.idf(
                B.w64(),
                B.app(B.const(imp_iter), m, s0_e),
                B.app(B.const(imp_cyc_val), B.app(B.const(imp_cyc_idx), m)),
            ),
        )
        base = B.refl_f(B.w64(), s0_e)

        def _step(m: Expr, ih: Expr) -> Expr:
            k_m = B.app(B.const(imp_cyc_idx), m)
            return pre.trans(
                B.w64(),
                B.app(B.const(imp_step), B.app(B.const(imp_iter), m, s0_e)),
                B.app(B.const(imp_step), B.app(B.const(imp_cyc_val), k_m)),
                B.app(B.const(imp_cyc_val), B.app(B.const(imp_cyc_next), k_m)),
                pre.cong(
                    B.w64(),
                    B.w64(),
                    B.const(imp_step),
                    B.app(B.const(imp_iter), m, s0_e),
                    B.app(B.const(imp_cyc_val), k_m),
                    ih,
                ),
                B.app(B.const(imp_step_match), k_m),
            )

        return B.nat_rec(mot, base, B.lam("m", B.nat(), lambda m: B.lam("ih", B.app(mot, m), lambda ih: _step(m, ih))), n)

    imp_orb_eq = sb.add_import_def(
        B.pi(
            "n",
            B.nat(),
            lambda n: B.idf(
                B.w64(),
                B.app(B.const(imp_iter), n, s0_e),
                B.app(B.const(imp_cyc_val), B.app(B.const(imp_cyc_idx), n)),
            ),
        ),
        B.lam("n", B.nat(), _orb_pf),
    )
    sb.add_thm(
        B.pi(
            "n",
            B.nat(),
            lambda n: B.idf(
                B.w64(),
                B.app(B.const(imp_iter), n, s0_e),
                B.app(B.const(imp_cyc_val), B.app(B.const(imp_cyc_idx), n)),
            ),
        ),
        B.const(imp_orb_eq),
        name=f"{slab_name}_forall_n_exact_orbit",
    )
    sb.add_thm(
        B.pi("n", B.nat(), lambda n: B.idf(B.bool_t(), B.app(B.const(imp_in_box), B.app(B.const(imp_iter), n, s0_e)), B.true_v())),
        B.lam(
            "n",
            B.nat(),
            lambda n: pre.trans(
                B.bool_t(),
                B.app(B.const(imp_in_box), B.app(B.const(imp_iter), n, s0_e)),
                B.app(B.const(imp_in_box), B.app(B.const(imp_cyc_val), B.app(B.const(imp_cyc_idx), n))),
                B.true_v(),
                pre.cong(
                    B.w64(),
                    B.bool_t(),
                    B.const(imp_in_box),
                    B.app(B.const(imp_iter), n, s0_e),
                    B.app(B.const(imp_cyc_val), B.app(B.const(imp_cyc_idx), n)),
                    B.app(B.const(imp_orb_eq), n),
                ),
                B.app(B.const(imp_cyc_boxed), B.app(B.const(imp_cyc_idx), n)),
            ),
        ),
        name=f"{slab_name}_forall_n_global_boundedness",
    )

    built = sb.build()
    audit = audit_built_slab(built, sb._items, expected_caps=0)
    assert audit["ok"], f"Audit failed for {slab_name}: {audit}"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_bytes(built.slab_bytes)
    par = verify_slab_opposite_ccx(out_path, module="A")
    return {
        "theorem_id": slab_name,
        "family": "MOD_A_PL_DYADIC_FORALL_N_BOUNDED",
        "period": period,
        "box_bound": box_bound,
        "params": dict(params),
        "cycle_states": [list(s) for s in cycle_states],
        "merkle_root": built.content_merkle_root.hex(),
        "audit": audit,
        "verification": par,
    }


# ---------------------------------------------------------------------------
# Family 7 (Module A, caps=0): Multi-Op Non-Classical `TypedStruct:S1` (`n=4`)
# ---------------------------------------------------------------------------

def build_mod_a_multiop_band_monoid_n4(
    op0_tbl: Sequence[int],
    op1_tbl: Sequence[int],
    op2_tbl: Sequence[int],
    slab_name: str,
    out_path: Path,
) -> Dict[str, Any]:
    """Prove full universal equational theory of a 4-element multi-op alien algebra `(op0, op1, op2)`!"""
    assert len(op0_tbl) == 4 and len(op1_tbl) == 16 and len(op2_tbl) == 16
    u0 = [int(v) for v in op0_tbl]
    b1 = [int(v) for v in op1_tbl]
    b2 = [int(v) for v in op2_tbl]

    sb = B.SlabBuilder()
    pre = MiniModAPrelude(sb)

    imp_b2_to_w = sb.add_import_def(
        B.arrow(BIT2_TY, B.w64()),
        B.lam(
            "x",
            BIT2_TY,
            lambda x: B.w64_or(
                bool_if(B.w64(), B.w64_lit(0), B.w64_lit(1), B.fst(x)),
                bool_if(B.w64(), B.w64_lit(0), B.w64_lit(2), B.snd(x)),
            ),
        ),
    )
    p0 = sum((v & 3) << (2 * i) for i, v in enumerate(u0))
    p1 = sum((v & 3) << (2 * i) for i, v in enumerate(b1))
    p2 = sum((v & 3) << (2 * i) for i, v in enumerate(b2))

    imp_u0 = sb.add_import_def(
        B.arrow(B.w64(), B.w64()),
        B.lam("a", B.w64(), lambda a: B.w64_and(B.w64_shr(B.w64_lit(p0), B.w64_shl(a, B.w64_lit(1))), B.w64_lit(3))),
    )
    imp_op1 = sb.add_import_def(
        B.arrow(B.w64(), B.arrow(B.w64(), B.w64())),
        B.lam(
            "a",
            B.w64(),
            lambda a: B.lam(
                "b",
                B.w64(),
                lambda b: B.w64_and(
                    B.w64_shr(B.w64_lit(p1), B.w64_shl(B.w64_or(B.w64_shl(a, B.w64_lit(2)), b), B.w64_lit(1))),
                    B.w64_lit(3),
                ),
            ),
        ),
    )
    imp_op2 = sb.add_import_def(
        B.arrow(B.w64(), B.arrow(B.w64(), B.w64())),
        B.lam(
            "a",
            B.w64(),
            lambda a: B.lam(
                "b",
                B.w64(),
                lambda b: B.w64_and(
                    B.w64_shr(B.w64_lit(p2), B.w64_shl(B.w64_or(B.w64_shl(a, B.w64_lit(2)), b), B.w64_lit(1))),
                    B.w64_lit(3),
                ),
            ),
        ),
    )
    f0 = lambda a: B.app(B.const(imp_u0), a)
    f1 = lambda a, b: B.app(B.const(imp_op1), a, b)
    f2 = lambda a, b: B.app(B.const(imp_op2), a, b)
    to_w = lambda x: B.app(B.const(imp_b2_to_w), x)

    laws_proved: List[str] = []

    # 1. Unary involution `∀ x, op0(op0(x)) = x` + universal `∀ n x, iter_u0 (2*n) x = x`
    if all(u0[u0[x]] == x for x in range(4)):
        imp_u0_inv = sb.add_import_def(
            B.pi("x", BIT2_TY, lambda x: B.idf(B.w64(), f0(f0(to_w(x))), to_w(x))),
            B.lam(
                "x",
                BIT2_TY,
                lambda x: bit2_rec(
                    lambda xv: B.idf(B.w64(), f0(f0(to_w(xv))), to_w(xv)),
                    [B.refl_f(B.w64(), B.w64_lit(v)) for v in range(4)],
                    x,
                ),
            ),
        )
        sb.add_thm(
            B.pi("x", BIT2_TY, lambda x: B.idf(B.w64(), f0(f0(to_w(x))), to_w(x))),
            B.const(imp_u0_inv),
            name=f"{slab_name}_op0_involution",
        )
        laws_proved.append("forall x, op0(op0(x)) = x")

    # 2. `op1` Idempotence `∀ x, x * x = x`
    if all(b1[4 * x + x] == x for x in range(4)):
        sb.add_thm(
            B.pi("x", BIT2_TY, lambda x: B.idf(B.w64(), f1(to_w(x), to_w(x)), to_w(x))),
            B.lam(
                "x",
                BIT2_TY,
                lambda x: bit2_rec(
                    lambda xv: B.idf(B.w64(), f1(to_w(xv), to_w(xv)), to_w(xv)),
                    [B.refl_f(B.w64(), B.w64_lit(v)) for v in range(4)],
                    x,
                ),
            ),
            name=f"{slab_name}_op1_idempotent",
        )
        laws_proved.append("forall x, op1(x,x) = x")

    # 3. `op1` Two-Sided Identity `∀ x, e * x = x /\ x * e = x`
    for e_cand in range(4):
        if all(b1[4 * e_cand + x] == x and b1[4 * x + e_cand] == x for x in range(4)):
            sb.add_thm(
                B.pi(
                    "x",
                    BIT2_TY,
                    lambda x, ec=e_cand: B.prod(
                        B.idf(B.w64(), f1(B.w64_lit(ec), to_w(x)), to_w(x)),
                        B.idf(B.w64(), f1(to_w(x), B.w64_lit(ec)), to_w(x)),
                    ),
                ),
                B.lam(
                    "x",
                    BIT2_TY,
                    lambda x, ec=e_cand: bit2_rec(
                        lambda xv: B.prod(
                            B.idf(B.w64(), f1(B.w64_lit(ec), to_w(xv)), to_w(xv)),
                            B.idf(B.w64(), f1(to_w(xv), B.w64_lit(ec)), to_w(xv)),
                        ),
                        [
                            B.pair(
                                B.prod(B.idf(B.w64(), B.w64_lit(v), B.w64_lit(v)), B.idf(B.w64(), B.w64_lit(v), B.w64_lit(v))),
                                B.refl_f(B.w64(), B.w64_lit(v)),
                                B.refl_f(B.w64(), B.w64_lit(v)),
                            )
                            for v in range(4)
                        ],
                        x,
                    ),
                ),
                name=f"{slab_name}_op1_unit_{e_cand}",
            )
            laws_proved.append(f"forall x, op1({e_cand},x) = x /\\ op1(x,{e_cand}) = x")
            break

    # 4. `op1` Associativity `∀ x y z, (x * y) * z = x * (y * z)` (split 4 helper DEFs over x for O(1) arena!)
    if all(b1[4 * b1[4 * a + b] + c] == b1[4 * a + b1[4 * b + c]] for a in range(4) for b in range(4) for c in range(4)):
        assoc_x_imps: List[ImportHandle] = []
        for a in range(4):
            a_w = B.w64_lit(a)
            ty_a = B.pi("y", BIT2_TY, lambda y, a_w=a_w: B.pi("z", BIT2_TY, lambda z: B.idf(B.w64(), f1(f1(a_w, to_w(y)), to_w(z)), f1(a_w, f1(to_w(y), to_w(z))))))
            bd_a = B.lam(
                "y",
                BIT2_TY,
                lambda y, a=a, a_w=a_w: B.lam(
                    "z",
                    BIT2_TY,
                    lambda z: bit2_rec(
                        lambda yv: B.idf(B.w64(), f1(f1(a_w, to_w(yv)), to_w(z)), f1(a_w, f1(to_w(yv), to_w(z)))),
                        [
                            bit2_rec(
                                lambda zv, b=b: B.idf(B.w64(), f1(f1(a_w, B.w64_lit(b)), to_w(zv)), f1(a_w, f1(B.w64_lit(b), to_w(zv)))),
                                [B.refl_f(B.w64(), B.w64_lit(b1[4 * b1[4 * a + b] + c])) for c in range(4)],
                                z,
                            )
                            for b in range(4)
                        ],
                        y,
                    ),
                ),
            )
            assoc_x_imps.append(sb.add_import_def(ty_a, bd_a))
        sb.add_thm(
            B.pi("x", BIT2_TY, lambda x: B.pi("y", BIT2_TY, lambda y: B.pi("z", BIT2_TY, lambda z: B.idf(B.w64(), f1(f1(to_w(x), to_w(y)), to_w(z)), f1(to_w(x), f1(to_w(y), to_w(z))))))),
            B.lam(
                "x",
                BIT2_TY,
                lambda x: bit2_rec(
                    lambda xv: B.pi("y", BIT2_TY, lambda y: B.pi("z", BIT2_TY, lambda z: B.idf(B.w64(), f1(f1(to_w(xv), to_w(y)), to_w(z)), f1(to_w(xv), f1(to_w(y), to_w(z)))))),
                    [B.const(h) for h in assoc_x_imps],
                    x,
                ),
            ),
            name=f"{slab_name}_op1_associative",
        )
        laws_proved.append("forall x y z, op1(op1(x,y),z) = op1(x,op1(y,z))")

    # 5. `op1` Left Self-Distributivity `∀ x y z, x * (y * z) = (x * y) * (x * z)`
    if all(b1[4 * a + b1[4 * b + c]] == b1[4 * b1[4 * a + b] + b1[4 * a + c]] for a in range(4) for b in range(4) for c in range(4)):
        lsd_x_imps: List[ImportHandle] = []
        for a in range(4):
            a_w = B.w64_lit(a)
            ty_a = B.pi("y", BIT2_TY, lambda y, a_w=a_w: B.pi("z", BIT2_TY, lambda z: B.idf(B.w64(), f1(a_w, f1(to_w(y), to_w(z))), f1(f1(a_w, to_w(y)), f1(a_w, to_w(z))))))
            bd_a = B.lam(
                "y",
                BIT2_TY,
                lambda y, a=a, a_w=a_w: B.lam(
                    "z",
                    BIT2_TY,
                    lambda z: bit2_rec(
                        lambda yv: B.idf(B.w64(), f1(a_w, f1(to_w(yv), to_w(z))), f1(f1(a_w, to_w(yv)), f1(a_w, to_w(z)))),
                        [
                            bit2_rec(
                                lambda zv, b=b: B.idf(B.w64(), f1(a_w, f1(B.w64_lit(b), to_w(zv))), f1(f1(a_w, B.w64_lit(b)), f1(a_w, to_w(zv)))),
                                [B.refl_f(B.w64(), B.w64_lit(b1[4 * a + b1[4 * b + c]])) for c in range(4)],
                                z,
                            )
                            for b in range(4)
                        ],
                        y,
                    ),
                ),
            )
            lsd_x_imps.append(sb.add_import_def(ty_a, bd_a))
        sb.add_thm(
            B.pi("x", BIT2_TY, lambda x: B.pi("y", BIT2_TY, lambda y: B.pi("z", BIT2_TY, lambda z: B.idf(B.w64(), f1(to_w(x), f1(to_w(y), to_w(z))), f1(f1(to_w(x), to_w(y)), f1(to_w(x), to_w(z))))))),
            B.lam(
                "x",
                BIT2_TY,
                lambda x: bit2_rec(
                    lambda xv: B.pi("y", BIT2_TY, lambda y: B.pi("z", BIT2_TY, lambda z: B.idf(B.w64(), f1(to_w(xv), f1(to_w(y), to_w(z))), f1(f1(to_w(xv), to_w(y)), f1(to_w(xv), to_w(z)))))),
                    [B.const(h) for h in lsd_x_imps],
                    x,
                ),
            ),
            name=f"{slab_name}_op1_left_self_distributive",
        )
        laws_proved.append("forall x y z, op1(x,op1(y,z)) = op1(op1(x,y),op1(x,z))")

    # 6. `op1` Non-Commutativity constructive witness
    nc_pair = next(((a, b) for a in range(4) for b in range(4) if b1[4 * a + b] != b1[4 * b + a]), None)
    if nc_pair is not None:
        a, b = nc_pair
        lhs = f1(B.w64_lit(a), B.w64_lit(b))
        rhs = f1(B.w64_lit(b), B.w64_lit(a))
        sb.add_thm(
            B.arrow(B.idf(B.w64(), lhs, rhs), B.empty()),
            B.lam("h", B.idf(B.w64(), lhs, rhs), lambda h: pre.false_ne_true(pre.cong(B.w64(), B.bool_t(), B.lam("z", B.w64(), lambda z: B.w64_eq(z, rhs)), lhs, rhs, h))),
            name=f"{slab_name}_op1_non_commutative_witness",
        )
        laws_proved.append(f"op1({a},{b}) != op1({b},{a})")

    # 7. `op2` Universal Infinite Left-Power Periodicity `∀ (n : Nat) (x : Bit2), lpow2 (d*n + r) x = lpow2 r x`
    def _lpow2(k: int, x: int) -> int:
        cur = x
        for _ in range(k):
            cur = b2[4 * cur + x]
        return cur

    pow_r, pow_d = 0, 0
    for r_try in range(0, 6):
        for d_try in range(1, 7):
            if all(_lpow2(r_try + d_try, x) == _lpow2(r_try, x) for x in range(4)):
                pow_r, pow_d = r_try, d_try
                break
        if pow_d > 0:
            break
    assert pow_d >= 1

    imp_lpow2 = sb.add_import_def(
        B.arrow(B.nat(), B.arrow(B.w64(), B.w64())),
        B.lam(
            "k",
            B.nat(),
            lambda k: B.lam(
                "w",
                B.w64(),
                lambda w: B.nat_rec(
                    lam_const(B.nat(), B.w64()),
                    w,
                    B.lam("_", B.nat(), lambda _: B.lam("acc", B.w64(), lambda acc: f2(acc, w))),
                    k,
                ),
            ),
        ),
    )

    def _succ_d(e: Expr) -> Expr:
        cur = e
        for _ in range(pow_d):
            cur = B.succ(cur)
        return cur

    imp_mul_d = sb.add_import_def(
        B.arrow(B.nat(), B.nat()),
        B.lam("n", B.nat(), lambda n: B.nat_rec(lam_const(B.nat(), B.nat()), B.zero(), B.lam("_", B.nat(), lambda _: B.lam("acc", B.nat(), _succ_d)), n)),
    )

    def _step_d_w(acc: Expr, w: Expr) -> Expr:
        cur = acc
        for _ in range(pow_d):
            cur = f2(cur, w)
        return cur

    imp_pow_step = sb.add_import_def(
        B.pi("x", BIT2_TY, lambda x: B.idf(B.w64(), _step_d_w(B.app(B.const(imp_lpow2), B.nat_lit(pow_r), to_w(x)), to_w(x)), B.app(B.const(imp_lpow2), B.nat_lit(pow_r), to_w(x)))),
        B.lam(
            "x",
            BIT2_TY,
            lambda x: bit2_rec(
                lambda xv: B.idf(B.w64(), _step_d_w(B.app(B.const(imp_lpow2), B.nat_lit(pow_r), to_w(xv)), to_w(xv)), B.app(B.const(imp_lpow2), B.nat_lit(pow_r), to_w(xv))),
                [B.refl_f(B.w64(), B.w64_lit(_lpow2(pow_r, v))) for v in range(4)],
                x,
            ),
        ),
    )

    def _pf_pow(n: Expr, x: Expr) -> Expr:
        wx = to_w(x)
        mot = B.lam("m", B.nat(), lambda m: B.idf(B.w64(), B.app(B.const(imp_lpow2), pre.add(B.app(B.const(imp_mul_d), m), B.nat_lit(pow_r)), wx), B.app(B.const(imp_lpow2), B.nat_lit(pow_r), wx)))
        base = B.refl_f(B.w64(), B.app(B.const(imp_lpow2), B.nat_lit(pow_r), wx))
        step = B.lam(
            "m",
            B.nat(),
            lambda m: B.lam(
                "ih",
                B.app(mot, m),
                lambda ih: pre.trans(
                    B.w64(),
                    _step_d_w(B.app(B.const(imp_lpow2), pre.add(B.app(B.const(imp_mul_d), m), B.nat_lit(pow_r)), wx), wx),
                    _step_d_w(B.app(B.const(imp_lpow2), B.nat_lit(pow_r), wx), wx),
                    B.app(B.const(imp_lpow2), B.nat_lit(pow_r), wx),
                    pre.cong(B.w64(), B.w64(), B.lam("y", B.w64(), lambda y: _step_d_w(y, wx)), B.app(B.const(imp_lpow2), pre.add(B.app(B.const(imp_mul_d), m), B.nat_lit(pow_r)), wx), B.app(B.const(imp_lpow2), B.nat_lit(pow_r), wx), ih),
                    B.app(B.const(imp_pow_step), x),
                ),
            ),
        )
        return B.nat_rec(mot, base, step, n)

    sb.add_thm(
        B.pi("n", B.nat(), lambda n: B.pi("x", BIT2_TY, lambda x: B.idf(B.w64(), B.app(B.const(imp_lpow2), pre.add(B.app(B.const(imp_mul_d), n), B.nat_lit(pow_r)), to_w(x)), B.app(B.const(imp_lpow2), B.nat_lit(pow_r), to_w(x))))),
        B.lam("n", B.nat(), lambda n: B.lam("x", BIT2_TY, lambda x: _pf_pow(n, x))),
        name=f"{slab_name}_op2_forall_n_x_power_period_{pow_d}_pre_{pow_r}",
    )
    laws_proved.append(f"forall n x, lpow2({pow_d}*n+{pow_r}, x) = lpow2({pow_r}, x)")

    # 8. `op2` Non-Associativity witness
    na_tr = next(((a, b, c) for a in range(4) for b in range(4) for c in range(4) if b2[4 * b2[4 * a + b] + c] != b2[4 * a + b2[4 * b + c]]), None)
    if na_tr is not None:
        a, b, c = na_tr
        lhs = f2(f2(B.w64_lit(a), B.w64_lit(b)), B.w64_lit(c))
        rhs = f2(B.w64_lit(a), f2(B.w64_lit(b), B.w64_lit(c)))
        sb.add_thm(
            B.arrow(B.idf(B.w64(), lhs, rhs), B.empty()),
            B.lam("h", B.idf(B.w64(), lhs, rhs), lambda h: pre.false_ne_true(pre.cong(B.w64(), B.bool_t(), B.lam("z", B.w64(), lambda z: B.w64_eq(z, rhs)), lhs, rhs, h))),
            name=f"{slab_name}_op2_non_associative_witness",
        )
        laws_proved.append(f"op2 non-associative at ({a},{b},{c})")

    built = sb.build()
    audit = audit_built_slab(built, sb._items, expected_caps=0)
    assert audit["ok"], f"Audit failed for {slab_name}: {audit}"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_bytes(built.slab_bytes)
    par = verify_slab_opposite_ccx(out_path, module="A")
    return {
        "theorem_id": slab_name,
        "family": "MOD_A_MULTIOP_NONCLASSICAL_BAND_MONOID_N4",
        "laws_proved": laws_proved,
        "pow_preperiod": pow_r,
        "pow_period": pow_d,
        "non_comm_op1_witness": list(nc_pair) if nc_pair is not None else None,
        "non_assoc_op2_witness": list(na_tr) if na_tr is not None else None,
        "merkle_root": built.content_merkle_root.hex(),
        "audit": audit,
        "verification": par,
    }
